import EPL.Infer
import EPL.Surface.Generalise
import EPL.Surface.Syntax

/-!
# Lowering

`lowerProgram` translates a surface `Program` to a core signature and a core
`Source` term, or reports the first problem with a typed `LowerError`.

* **Data.** The prelude declares `Bool`, `Db`, `AnyDb` and `Draft`
  (declarations 0 to 3, as the core requires), `List` and `Pair`; user data
  declarations follow, then entities, in order. A data type with a field that
  holds a db is affine. Pairs, lists, strings,
  `::` and `if` are sugar for the prelude's constructors.
* **Names.** Term variables become de Bruijn indices, constructors `CtorRef`s,
  type names `Ty.con`s (checked against their arity), type variables rigid
  levels, and each `_` in an annotation a hole with a fresh name.
* **Bindings.** The bindings of a block (and the top level) may refer to each
  other in any order; they are sorted so that each comes after those it uses.
  Mutual recursion is rejected. A binding that mentions itself becomes a `fix`.
  A binding with any annotation (`{a}` binders, an annotated parameter, or a
  result type) becomes an explicit `let` whose signature is its head:
  `let f {a} (x : a) y : R = e` has signature `forall a. a -> _ -> R`. A
  binding without one is a monomorphic `let`, except that in a program with a
  db a function without `{...}` works at every version: inference finds its
  signature (see `EPL.Surface.Generalise`).
* **Patterns.** Matches with nested patterns, wildcards and variables are
  compiled to nested core matches on one constructor at a time (a decision
  tree), splitting on the leftmost column whose first row is a constructor.
  An arm that no input reaches is rejected. A constructor no row covers is left
  out, so the core match is partial (and `evaluate` rejects the program); the
  lowering records where, for the error message.
* **The db.** A program that declares an entity gets a db, `db0 : Db v0`.
  Queries become folds over an entity's rows, `Person { ... }` and
  `p.age := e` the core's drafts, and `persist` and `andThen` its operators.
* **Columns.** The core reads a column of a given entity type, but `p.age`
  only names the column. If one entity has such a column, it is that one.
  Otherwise the entity is found from `p`'s type, which only inference knows:
  the first undecided read is lowered to a *probe*, a term that inference
  rejects right there with `p`'s type in the error, and the program is lowered
  again with the answer (see `Choices`, `Lowering.decide`).
* **Signatures.** In a program with a db, a signature need not say what a
  function reads, or how a callback takes its db:
  - an arrow inside a parameter's type written without an effect has the
    signature's implicit effect variable `e`, so
    `map {a b} (f : a -> b) (xs : List a) : List b` works for callbacks that
    read and for ones that do not;
  - the function's own arrows have the effect that its definition needs: a
    hole, made `pure` if inference says that nothing determines it;
  - if a callback takes a db without saying how, it and the function's own
    unmarked db parameters have the implicit mode variable `m`.
* **Origins.** Alongside the term, lowering builds an `Origin` tree of the same
  shape that records each core node's source span, so an `InferError`'s path
  leads to a span.
-/

namespace EPL.Surface

/-! ## Origins -/

/-- Where the type of a core binder's variable is, given the binder node's
inferred type and its children's. -/
inductive BinderTy where
  /-- A lambda: the domain of the node's (function) type. -/
  | domain
  /-- A let: the type of its right-hand side, child 0. -/
  | rhs
  /-- A `fix`, or a match branch's field (a leaf of the branch's node, see
  `Scope.branch`): the node's own type. -/
  | self
  deriving Repr, DecidableEq, Inhabited

/-- What a core node is in the source, for tools such as hover. -/
structure OriginInfo where
  /-- The node is the value of the surface expression at this span. -/
  expr : Option Span := none
  /-- The node is a use of this name, a value (`"val"`), a constructor
  (`"ctor"`) or an infix operator (`"op"`), written at the node's span. -/
  use : Option (String × String) := none
  /-- The binder id of the value a `"val"` use refers to. -/
  useBinder : Option Nat := none
  /-- The node binds the variable with this id (see `Scope.ids`). -/
  binder : Option (Nat × BinderTy) := none
  /-- The node is part of a probe (see `Scope.probe`): inference rejects it
  here if it knows the subject's type (`true`), or does not (`false`). -/
  probe : Option Bool := none
  /-- The node is the `let` of a definition whose signature may be found by
  inference: its number (see `LowerState.definitions`), and the binders its
  open signature has. -/
  definition : Option (Nat × OpenBinders) := none
  deriving Repr, Inhabited

/-- A core term's source spans: one node per core node, with a child per core
child (see `ExprStep.child`), the type variables in scope by name, and what
the node is in the source. -/
inductive Origin where
  | node (span : Span) (tyVars : List (String × Nat)) (children : List Origin)
      (info : OriginInfo := {})
  deriving Repr, Inhabited

def Origin.span : Origin → Span
  | .node span .. => span

def Origin.tyVars : Origin → List (String × Nat)
  | .node _ tyVars .. => tyVars

def Origin.children : Origin → List Origin
  | .node _ _ children _ => children

def Origin.info : Origin → OriginInfo
  | .node _ _ _ info => info

def Origin.mapInfo (f : OriginInfo → OriginInfo) : Origin → Origin
  | .node span tyVars children info => .node span tyVars children (f info)

/-- The child a step goes to, in `Origin.node`'s list: a match's scrutinee is
child 0 and branch `i` is child `i + 1` (whose last child is the body, see
`Scope.branch`). -/
def _root_.EPL.ExprStep.child : ExprStep → Nat
  | .lambdaBody | .appFunction | .letRhs | .fixBody | .matchScrutinee => 0
  | .appArgument | .letBody => 1
  | .matchBranch index => index + 1

/-- The origin of the node at `path`. -/
def Origin.locate : Origin → List ExprStep → Origin
  | origin, [] => origin
  | origin@(.node _ _ children _), step :: path =>
      match children[step.child]?, step with
      | some branch, .matchBranch _ => (branch.children.getLast?.getD branch).locate path
      | some child, _ => child.locate path
      | none, _ => origin

/-- The definitions (see `OriginInfo.definition`) that the node at `path` is
part of: in the right-hand side, or the `let` itself. -/
def Origin.definitionsAt : Origin → List ExprStep → List Nat
  | origin, [] => (origin.info.definition.map (·.1)).toList
  | origin@(.node _ _ children _), step :: path =>
      let here := if step = .letRhs then (origin.info.definition.map (·.1)).toList else []
      here ++ match children[step.child]?, step with
        | some branch, .matchBranch _ =>
            (branch.children.getLast?.getD branch).definitionsAt path
        | some child, _ => child.definitionsAt path
        | none, _ => []

/-! ## Errors -/

inductive LowerErrorReason where
  | unboundVariable (name : String)
  | unknownConstructor (name : String)
  | unknownType (name : String)
  | unboundTypeVariable (name : String)
  /-- A type applied to the wrong number of arguments. -/
  | typeArity (name : String) (expected actual : Nat)
  /-- A constructor pattern with the wrong number of fields. -/
  | patternArity (name : String) (expected actual : Nat)
  /-- Constructor `ctor` where the other patterns are of type `type`. -/
  | foreignPattern (ctor type : String)
  /-- `name` is used as an entity type, but is not one. -/
  | unknownEntity (name : String)
  /-- No entity (or not `entity`, if given) has a column `column`. -/
  | unknownColumn (column : String) (entity : Option String)
  /-- `row.column` where several entities have the column, and the type of
  `row` is not known at that point. -/
  | ambiguousColumn (column : String) (entities : List String)
  /-- `Entity { ... }` leaves out these columns. -/
  | missingColumns (entity : String) (columns : List String)
  /-- A column declared, or given a value, twice. -/
  | duplicateColumn (column : String)
  /-- A column named `id`, which every entity has already. -/
  | reservedColumn
  /-- A column of a type that holds a db. -/
  | affineColumn (column : String)
  /-- A column of a function type. -/
  | functionColumn (column : String)
  /-- The column's type is a data type whose values are not plain data
  (`Ty.Storable`): it has, however deep, a field with a function or a draft, or
  a constructor with type variables of its own. -/
  | unstorableColumn (column : String)
  /-- A field of constructor `ctor` that holds a db is not its last field: given
  that field alone, the constructor would be a function that holds a db, and
  functions may be called twice. -/
  | dbFieldNotLast (ctor : String)
  /-- `db.Entity.name`, where `name` is not a query. -/
  | unknownQuery (name : String)
  /-- `_` or `?a` in a data declaration. -/
  | holeInDeclaration
  | duplicateType (name : String)
  | duplicateConstructor (name : String)
  | duplicateTypeParameter (name : String)
  | duplicatePatternVariable (name : String)
  /-- `C {t ...}` in a pattern names `actual` type variables, but the
  constructor has `expected` of its own. -/
  | ctorTyVarArity (name : String) (expected actual : Nat)
  /-- A pattern binds the type variable `name` twice. -/
  | duplicatePatternTypeVariable (name : String)
  /-- Two top-level bindings of the same name. -/
  | duplicateBinding (name : String)
  /-- These bindings refer to each other in a cycle. -/
  | mutualRecursion (names : List String)
  /-- A pattern binding whose right-hand side mentions these of its names. -/
  | recursivePattern (names : List String)
  /-- No input reaches this match arm: earlier arms cover it. -/
  | redundantArm
  /-- Unreachable: lowering always has enough fuel. -/
  | tooDeep
  deriving DecidableEq, Repr

structure LowerError where
  span : Span
  reason : LowerErrorReason
  deriving DecidableEq, Repr

/-! ## Declarations -/

/-- A declared type: its name, parameter count, and constructors' names and
field counts. -/
structure TypeInfo where
  name : String
  params : Nat
  ctors : List (String × Nat)
  /-- Each constructor's own (existential) type variables, by name. -/
  ctorTyVars : List (List String) := []
  /-- Holds a db, so its values may be used only once. -/
  affine : Bool := false
  /-- An entity type's columns, in order; `none` for a data type. -/
  columns : Option (List String) := none
  deriving Repr, Inhabited

/-- The declared types; type `con i` is entry `i`. -/
structure Globals where
  types : List TypeInfo
  deriving Repr, Inhabited

/-- The program declares an entity, so it gets a db. -/
def Globals.hasDb (globals : Globals) : Bool := globals.types.any (·.columns.isSome)

/-- The entity types with a column `column` (every one, for `id`). -/
def Globals.entitiesWith (globals : Globals) (column : String) : List DeclId :=
  globals.types.zipIdx.filterMap fun (info, id) =>
    info.columns.bind fun columns =>
      if column == "id" || columns.contains column then some id else none

/-- The column types name a value that holds a db. -/
def Globals.isAffine (globals : Globals) : Ty → Bool
  | .con _ name _ => globals.types.any fun info => info.name == name && info.affine
  | _ => false

def Globals.findType (globals : Globals) (name : String) : Option (Nat × TypeInfo) :=
  (globals.types.zipIdx.find? (·.1.name == name)).map fun (info, id) => (id, info)

/-- A constructor's reference and field count. -/
def Globals.findCtor (globals : Globals) (name : String) : Option (CtorRef × Nat) :=
  globals.types.zipIdx.findSome? fun (info, type) =>
    (info.ctors.zipIdx.find? (·.1.1 == name)).map fun ((_, arity), index) => (⟨type, index⟩, arity)

def Globals.typeName (globals : Globals) (type : Nat) : String :=
  ((globals.types[type]?).map (·.name)).getD s!"#{type}"

def Globals.ctorName (globals : Globals) (ref : CtorRef) : String :=
  ((globals.types[ref.type]?).bind (·.ctors[ref.index]?) |>.map (·.1)).getD s!"#{ref.type}.{ref.index}"

private def noSpan : Span := default

/-- `type Bool = True | False`, `type AnyDb = MkAnyDb {v} (Db v)`,
`type List a = Nil | Cons a (List a)`, `type Pair a b = Pair a b`, and the
built-in `Db v` and `Draft v`, which have no constructors. The core fixes the
numbers of the first four (`Signature.HasBool`, `Signature.HasDb`). -/
def preludeDecls : List DataDecl :=
  [{ span := noSpan, name := "Bool", params := [],
     ctors := [{ span := noSpan, name := "True", fields := [] }, { span := noSpan, name := "False", fields := [] }] },
   { span := noSpan, name := "Db", params := ["v"], ctors := [] },
   { span := noSpan, name := "AnyDb", params := [],
     ctors := [{ span := noSpan, name := "MkAnyDb", existentials := ["v"],
                 fields := [.con noSpan "Db" [.var noSpan "v"]] }] },
   { span := noSpan, name := "Draft", params := ["v"], ctors := [] },
   { span := noSpan, name := "List", params := ["a"],
     ctors := [{ span := noSpan, name := "Nil", fields := [] },
      { span := noSpan, name := "Cons",
        fields := [.var noSpan "a", .con noSpan "List" [.var noSpan "a"]] }] },
   { span := noSpan, name := "Pair", params := ["a", "b"],
     ctors := [{ span := noSpan, name := "Pair", fields := [.var noSpan "a", .var noSpan "b"] }] }]

def trueRef : CtorRef := ⟨0, 0⟩
def falseRef : CtorRef := ⟨0, 1⟩
def nilRef : CtorRef := ⟨4, 0⟩
def consRef : CtorRef := ⟨4, 1⟩
def pairRef : CtorRef := ⟨5, 0⟩
def pairType : Nat := 5

def primOf : String → Option PrimTy
  | "Int" => some .int
  | "Char" => some .char
  | "Unit" => some .unit
  | _ => none

/-! ## Types -/

/-- How to lower the parts of a type that depend on where it is written. The
`Bool`s say whether the arrow is inside a parameter's type. -/
structure TyLowering (m : Type → Type) (V : Type) where
  var : Span → String → m (EPL.Ty V)
  /-- `_` is `none`. -/
  hole : Span → Option String → m (EPL.Ty V)
  /-- The effect of an arrow written without one. -/
  effect : Bool → m (EPL.Eff V)
  /-- The mode of an arrow that takes a db without saying how. -/
  mode : EPL.Mode V
  /-- In an entity's columns: the version that entity types leave out. -/
  version : Option (EPL.Ty V) := none

section
variable {m : Type → Type} [Monad m] [MonadExcept LowerError m] {V : Type}
  (globals : Globals) (how : TyLowering m V)

mutual
/-- Lower a type that is part of a parameter's type if `inParam`. -/
def lowerTyWith (inParam : Bool) : Ty → m (EPL.Ty V)
  | .hole span => how.hole span none
  | .namedHole span name => how.hole span (some name)
  | .var span name => how.var span name
  | .unit _ => pure (.prim .unit)
  | .pair _ fst snd => do
      pure (.app (.app (.con pairType) (← lowerTyWith inParam fst)) (← lowerTyWith inParam snd))
  | .arrow _ own domain effect codomain => do
      let mode := if own then .own else if globals.isAffine domain then how.mode else .borrow
      pure (.arrow (← lowerTyWith true domain) mode (← lowerEffect inParam effect)
        (← lowerTyWith inParam codomain))
  | .con span name args => do
      let lowered ← lowerTysWith inParam args
      match primOf name with
      | some prim =>
          if args.isEmpty then pure (.prim prim)
          else throw ⟨span, .typeArity name 0 args.length⟩
      | none =>
          match globals.findType name with
          | some (id, info) =>
              match how.version, info.columns with
              | some version, some _ =>
                  if args.isEmpty then pure (.app (.con id) version)
                  else throw ⟨span, .typeArity name 0 args.length⟩
              | _, _ =>
                  if info.params = args.length then pure (EPL.Ty.apps (.con id) lowered)
                  else throw ⟨span, .typeArity name info.params args.length⟩
          | none => throw ⟨span, .unknownType name⟩

def lowerEffect (inParam : Bool) : Effect → m (EPL.Eff V)
  | .unwritten => how.effect inParam
  | .pure => pure .pure
  | .reads version => do pure (.reads (← lowerTyWith inParam version))

def lowerTysWith (inParam : Bool) : List Ty → m (List (EPL.Ty V))
  | [] => pure []
  | ty :: rest => do pure ((← lowerTyWith inParam ty) :: (← lowerTysWith inParam rest))
end
end

mutual
/-- Some arrow of the type satisfies `p`, which gets whether the arrow is
inside a parameter's type. -/
def Ty.anyArrow (p : Bool → Bool → Ty → Effect → Bool) (inParam : Bool) : Ty → Bool
  | .hole _ | .namedHole .. | .var .. | .unit _ => false
  | .pair _ fst snd => fst.anyArrow p inParam || snd.anyArrow p inParam
  | .arrow _ own domain effect codomain =>
      p inParam own domain effect || domain.anyArrow p true || codomain.anyArrow p inParam
  | .con _ _ args => Ty.anyArrowList p inParam args

def Ty.anyArrowList (p : Bool → Bool → Ty → Effect → Bool) (inParam : Bool) : List Ty → Bool
  | [] => false
  | ty :: rest => ty.anyArrow p inParam || Ty.anyArrowList p inParam rest
end

/-- The first name that occurs twice. -/
def firstDuplicate : List String → Option String
  | [] => none
  | name :: rest => if name ∈ rest then some name else firstDuplicate rest

/-- Which data types hold a db: `Db`, and every type with a field that is one
of them. Each round finds at least one more, so `decls.length` rounds do. -/
def affineTypes (decls : List DataDecl) : List String :=
  let holds (affine : List String) : Ty → Bool
    | .con _ name _ => affine.contains name
    | _ => false
  (List.range decls.length).foldl (init := ["Db"]) fun affine _ =>
    affine ++ (decls.filter fun decl =>
      !affine.contains decl.name && decl.ctors.any (·.fields.any (holds affine))).map (·.name)

/-- Check the declarations and build their signature. -/
def lowerDecls (decls : List DataDecl) (entities : List EntityDecl) :
    Except LowerError (Globals × Signature) := do
  let names := decls.map (fun decl => (decl.name, decl.span)) ++
    entities.map (fun entity => (entity.name, entity.span))
  for (name, span) in names, index in [0:names.length] do
    if (primOf name).isSome || (names.take index).any (·.1 == name) then
      throw ⟨span, .duplicateType name⟩
  let ctors := decls.flatMap (·.ctors)
  for ctor in ctors, index in [0:ctors.length] do
    if (ctors.take index).any (·.name == ctor.name) then
      throw ⟨ctor.span, .duplicateConstructor ctor.name⟩
  let affine := affineTypes decls
  let dataInfo (decl : DataDecl) : TypeInfo :=
    { name := decl.name
      params := decl.params.length
      ctors := decl.ctors.map fun ctor => (ctor.name, ctor.fields.length)
      ctorTyVars := decl.ctors.map (·.existentials)
      affine := affine.contains decl.name }
  let entityInfo (entity : EntityDecl) : TypeInfo :=
    { name := entity.name
      params := 1
      ctors := []
      columns := some (entity.columns.map (·.1)) }
  let globals : Globals := ⟨decls.map dataInfo ++ entities.map entityInfo⟩
  let noHole (span : Span) (_ : Option String) : Except LowerError SemTy :=
    throw ⟨span, .holeInDeclaration⟩
  let sig ← decls.mapM fun decl => do
    if let some name := firstDuplicate decl.params then
      throw ⟨decl.span, .duplicateTypeParameter name⟩
    let ctors ← decl.ctors.mapM fun ctor => do
      -- The data type's parameters are `bvar 0, ...`, then the constructor's
      -- own variables.
      let vars := decl.params ++ ctor.existentials
      if let some name := firstDuplicate vars then
        throw ⟨ctor.span, .duplicateTypeParameter name⟩
      let var (span : Span) (name : String) : Except LowerError SemTy :=
        match vars.idxOf? name with
        | some index => pure (.bvar index)
        | none => throw ⟨span, .unboundTypeVariable name⟩
      -- A declaration has no implicit variables: a function in a field is pure
      -- and borrows its argument unless it says otherwise.
      let how : TyLowering (Except LowerError) Empty :=
        { var, hole := noHole, effect := fun _ => pure .pure, mode := .borrow }
      if let some field := ctor.fields.dropLast.find? globals.isAffine then
        throw ⟨field.span, .dbFieldNotLast ctor.name⟩
      pure (⟨ctor.existentials.length, ← ctor.fields.mapM (lowerTyWith globals how false)⟩ :
        EPL.CtorDecl)
    pure (.data ⟨decl.params.length, ctors, affine.contains decl.name⟩ : EPL.Decl)
  let tables ← entities.mapM fun entity => do
    let how : TyLowering (Except LowerError) Empty :=
      { var := fun span name => throw ⟨span, .unboundTypeVariable name⟩, hole := noHole,
        effect := fun _ => pure .pure, mode := .borrow, version := some (.bvar 0) }
    for (column, span, ty) in entity.columns, index in [0:entity.columns.length] do
      if column == "id" then throw ⟨span, .reservedColumn⟩
      if (entity.columns.take index).any (·.1 == column) then
        throw ⟨span, .duplicateColumn column⟩
      if globals.isAffine ty then throw ⟨ty.span, .affineColumn column⟩
      if ty.anyArrow (fun _ _ _ _ => true) false then throw ⟨ty.span, .functionColumn column⟩
    pure (.entity ⟨← entity.columns.mapM fun (_, _, ty) => lowerTyWith globals how false ty⟩ :
      EPL.Decl)
  let sig := sig ++ tables
  for (entity, table) in entities.zip tables do
    if let .entity table := table then
      for ((column, _, ty), core) in entity.columns.zip table.columns do
        unless core.Storable sig do throw ⟨ty.span, .unstorableColumn column⟩
  pure (globals, sig)

/-! ## Scopes -/

/-- What is in scope at a point of the source. Term variables are recorded by
de Bruijn *level* (`depth` binders are in scope), so names can alias a value
bound elsewhere (a pattern variable is the matched subterm). -/
structure Scope where
  depth : Nat := 0
  vars : List (String × Nat) := []
  /-- The rigid depth. -/
  k : Nat := 0
  /-- Type variables in scope, by rigid level, innermost first. -/
  tyVars : List (String × Nat) := []
  /-- The rigid levels of hidden types in scope that no name refers to (a
  constructor's own type variables in a match arm whose pattern does not bind
  them), with the constructor declaration's names. Only for display. -/
  hiddenTyVars : List (String × Nat) := []
  /-- The id of the binder at each level (see `OriginInfo.binder`). -/
  ids : Array Nat := #[]
  /-- Where each type variable in scope is bound, and by what. -/
  tyVarDefs : List (String × Span × String) := []
  deriving Inhabited

/-- Enter the term binder with id `id`, naming it `name` (`none` for an
anonymous one). -/
def Scope.bind (scope : Scope) (name : Option String) (id : Nat) : Scope :=
  { scope with
    depth := scope.depth + 1
    vars := match name with
      | some name => (name, scope.depth) :: scope.vars
      | none => scope.vars
    ids := scope.ids.push id }

/-- The binder id of the variable at `level`. -/
def Scope.idAt (scope : Scope) (level : Nat) : Nat := scope.ids.getD level 0

/-- Make `name` refer to the variable at `level`. -/
def Scope.alias (scope : Scope) (name : String) (level : Nat) : Scope :=
  { scope with vars := (name, level) :: scope.vars }

/-- The variable at `level`, as a term. -/
def Scope.varAt (scope : Scope) (level : Nat) : Source := .var (scope.depth - 1 - level)

/-- Enter `names` as type variables at the next rigid levels. -/
def Scope.enterTyVars (scope : Scope) (names : List String) : Scope :=
  { scope with
    k := scope.k + names.length
    tyVars := (names.zipIdx.map fun (name, i) => (name, scope.k + i)).reverse ++ scope.tyVars }

/-- Enter a constructor's own type variables as hidden types at the next rigid
levels, named `names` for display only. -/
def Scope.enterHidden (scope : Scope) (names : List String) : Scope :=
  { scope with
    k := scope.k + names.length
    hiddenTyVars := (names.zipIdx.map fun (name, i) => (name, scope.k + i)).reverse ++
      scope.hiddenTyVars }

/-- A name for every rigid level in scope, for messages and hover: the type
variables' own names, then the hidden types', primed until they differ from
every other name shown. -/
def Scope.displayTyVars (scope : Scope) : List (String × Nat) :=
  let prime (taken : List String) (name : String) : String :=
    (List.range (taken.length + 1)).foldl
      (fun name _ => if name ∈ taken then name ++ "'" else name) name
  scope.tyVars ++ scope.hiddenTyVars.foldl (init := []) fun shown (name, level) =>
    shown ++ [(prime (scope.tyVars.map (·.1) ++ shown.map (·.1)) name, level)]

/-- Record that `owner` binds the type variables `names` at `spans`. -/
def Scope.defineTyVars (scope : Scope) (names : List String) (spans : List Span)
    (owner : String) : Scope :=
  { scope with tyVarDefs := (names.zip spans).reverse.map (fun (name, span) => (name, span, owner)) ++
      scope.tyVarDefs }

def Scope.origin (scope : Scope) (span : Span) (children : List Origin)
    (info : OriginInfo := {}) : Origin :=
  .node span scope.displayTyVars children info

/-- A core term and its origins. -/
abbrev Lowered := Source × Origin

def Scope.leaf (scope : Scope) (span : Span) (expr : Source) : Lowered :=
  (expr, scope.origin span [])

def Scope.app (scope : Scope) (span : Span) (function argument : Lowered) : Lowered :=
  (.call function.1 argument.1, scope.origin span [function.2, argument.2])

def Scope.apps (scope : Scope) (span : Span) (head : Lowered) (args : List Lowered) : Lowered :=
  args.foldl (scope.app span) head

/-- A lambda binding the variable with id `id`. -/
def Scope.lambda (scope : Scope) (span : Span) (ann : Option Template) (id : Nat)
    (body : Lowered) (own : Bool := false) : Lowered :=
  (.lambda ann (if own then .own else .borrow) body.1, scope.origin span [body.2] { binder := some (id, .domain) })

/-- A match branch for constructor `ref` whose pattern binds the variables with
ids `fieldIds`, one per field, located at `fieldSpan`. Like inference's
`TypeTree`, its origin is a node of its own with a leaf per field, then the
body. -/
def Scope.branch (scope : Scope) (ref : CtorRef) (fieldSpan : Span) (fieldIds : List Nat)
    (body : Lowered) : EPL.Pattern × Lowered :=
  (⟨ref, fieldIds.length⟩, body.1,
    scope.origin body.2.span (fieldIds.map (fun id =>
      scope.origin fieldSpan [] { binder := some (id, .self) }) ++ [body.2]))

/-- `[a, b, ...]` as `Cons a (Cons b ... Nil)`. -/
def Scope.list (scope : Scope) (span : Span) (items : List Lowered) : Lowered :=
  items.foldr (init := scope.leaf span (.ctor nilRef)) fun item rest =>
    scope.apps span (scope.leaf span (.ctor consRef)) [item, rest]

/-- `if cond then yes else no`. -/
def Scope.ite (scope : Scope) (span : Span) (cond yes no : Lowered) : Lowered :=
  let yes := scope.branch trueRef span [] yes
  let no := scope.branch falseRef span [] no
  (.match cond.1 [(yes.1, yes.2.1), (no.1, no.2.1)],
    scope.origin span [cond.2, yes.2.2, no.2.2])

/-- A type that no term has. -/
def probeTy : Template := .app (.prim .unit) (.prim .unit)

/-- A term that inference always rejects, to learn the type of `subject`
(see `Lowering.decide`): `(fun (x : probeTy) => ()) subject ()`. If the type is
known when inference gets here, the inner application is a mismatch that says
what it is. Otherwise the inner one is accepted and the outer one is not,
since `()` is not a function. -/
def Scope.probe (scope : Scope) (span : Span) (subject : Lowered) : Lowered :=
  let function : Lowered := (.lambda (some probeTy) .borrow (.lit .unit),
    scope.origin span [scope.origin span []])
  let inner : Lowered := (.call function.1 subject.1,
    scope.origin span [function.2, subject.2] { probe := some true })
  (.call inner.1 (.lit .unit), scope.origin span [inner.2, scope.origin span []]
    { probe := some false })

/-! ## The lowering monad -/

/-- What earlier rounds of lowering and inference decided. -/
structure Choices where
  /-- The entity types of the reads whose column several entities have, in
  the order they are lowered (which is the order they are inferred). -/
  entities : List DeclId := []
  /-- The effect holes of signatures whose functions read nothing. -/
  pureEffects : List String := []
  /-- Find signatures for definitions without `{...}` (see
  `EPL.Surface.Generalise`); otherwise each has one type. -/
  generalise : Bool := true
  /-- What is known about those definitions, by number (see
  `LowerState.definitions`), the latest first. -/
  definitions : List (Nat × Generalised) := []
  deriving Repr, Inhabited

/-- A value name the source defines: where, where it can be used, and the
core binder it stands for. -/
structure NameInfo where
  name : String
  span : Span
  /-- Where the name can be used. -/
  scope : Span
  /-- The id of its core binder (see `Scope.ids`). -/
  binder : Nat
  /-- The type variables of a polymorphic `let`, and those in scope at its
  right-hand side, by rigid level. -/
  tyParams : List String := []
  tyVars : List (String × Nat) := []
  /-- A top-level `let`. -/
  topLevel : Bool := false
  /-- Defined by a `let` (not a parameter or a match's pattern). -/
  binding : Bool := false
  deriving Repr, Inhabited

/-- What a name that is not a value refers to. -/
inductive OccurrenceKind where
  | type
  | ctor
  /-- A type variable that `owner` binds. -/
  | tyVar (owner : String)
  /-- An infix operator in a pattern, standing for constructor `ctor`. -/
  | op (ctor : String)
  deriving Repr, Inhabited

/-- A type, type variable, constructor name or operator in the source, other than in a
data declaration and other than a constructor in an expression (whose node
records it). -/
structure Occurrence where
  name : String
  span : Span
  kind : OccurrenceKind
  isDef : Bool := false
  /-- Where a definition can be used. -/
  scope : Span := span
  deriving Repr, Inhabited

/-- The span of `name` written at the start of `span`. -/
def nameSpanAt (span : Span) (name : String) : Span :=
  ⟨span.start, ⟨span.start.line, span.start.col + name.length⟩⟩

/-- Lowering reads the declarations, counts the fresh hole names and binder
ids it has made, and collects the uncovered cases and the names the source
defines. -/
structure LowerState where
  /-- The number of fresh holes made so far. -/
  holes : Nat := 0
  /-- Each constructor a match leaves out, with where the value it misses is
  matched: the scrutinee, or the pattern whose field it is. -/
  uncovered : Array (Span × String) := #[]
  /-- The number of binder ids handed out (see `Scope.ids`). -/
  binders : Nat := 0
  /-- The value names the source defines. -/
  names : Array NameInfo := #[]
  /-- The other names the source mentions (see `Occurrence`). -/
  occurrences : Array Occurrence := #[]
  /-- See `Choices`. -/
  choices : Choices := {}
  /-- The number of reads so far whose column several entities have. -/
  sharedReads : Nat := 0
  /-- The column of the first read that `choices` does not decide, where it is
  written, and the entities that have it. -/
  probe : Option (String × Span × List DeclId) := none
  /-- The holes made for effects. -/
  effectHoles : List String := []
  /-- The number of definitions so far whose signature may be found by
  inference. What earlier rounds decided never changes this order. -/
  definitions : Nat := 0

abbrev M := ReaderT Globals (StateT LowerState (Except LowerError))

def freshBinder : M Nat :=
  modifyGet fun state => (state.binders, { state with binders := state.binders + 1 })

def recordName (info : NameInfo) : M Unit :=
  modify fun state => { state with names := state.names.push info }

def recordOccurrence (occurrence : Occurrence) : M Unit :=
  modify fun state => { state with occurrences := state.occurrences.push occurrence }

mutual
/-- Record the type names and type variables of an annotation. -/
def recordTyNames (scope : Scope) : Ty → M Unit
  | .hole _ | .namedHole _ _ | .unit _ => pure ()
  | .var span name => do
      if let some (_, owner) := scope.tyVarDefs.lookup name then
        recordOccurrence { name, span, kind := .tyVar owner }
  | .con span name args => do
      recordOccurrence { name, span := nameSpanAt span name, kind := .type }
      recordTyNamesList scope args
  | .pair _ fst snd => do
      recordTyNames scope fst
      recordTyNames scope snd
  | .arrow _ _ domain effect codomain => do
      recordTyNames scope domain
      recordEffectNames scope effect
      recordTyNames scope codomain

def recordEffectNames (scope : Scope) : Effect → M Unit
  | .unwritten | .pure => pure ()
  | .reads version => recordTyNames scope version

def recordTyNamesList (scope : Scope) : List Ty → M Unit
  | [] => pure ()
  | ty :: rest => do
      recordTyNames scope ty
      recordTyNamesList scope rest
end

def findCtor (span : Span) (name : String) : M (CtorRef × Nat) := do
  match (← read).findCtor name with
  | some found => pure found
  | none => throw ⟨span, .unknownConstructor name⟩

/-- A hole no source annotation can name (source names start with a letter). -/
def freshHole : M Template := do
  let index ← modifyGet fun state => (state.holes, { state with holes := state.holes + 1 })
  pure (.var s!"_{index}")

/-- A hole for an effect that inference works out: `pure` without a db, or if
an earlier round found that nothing determines it. -/
def freshEffect : M (EPL.Eff String) := do
  unless (← read).hasDb do return .pure
  let index ← modifyGet fun state => (state.holes, { state with holes := state.holes + 1 })
  let name := s!"_{index}"
  if (← get).choices.pureEffects.contains name then return .pure
  modify fun state => { state with effectHoles := name :: state.effectHoles }
  return .var name

/-- The rigid levels of a signature's implicit effect and mode variables, if
it has them (see the module's **Signatures**). -/
structure Implicit where
  effect : Option Nat := none
  mode : Option Nat := none
  deriving Inhabited

/-- Lower an annotation in `scope`: its type variables must be in scope. It is
the type of a parameter if `inParam`. Outside signatures (`implicit` is
`none`) nothing is generalised, so what is not written is inferred. -/
def lowerTemplate (scope : Scope) (ty : Ty) (implicit : Option Implicit := none)
    (inParam : Bool := false) : M Template := do
  recordTyNames scope ty
  let var (span : Span) (name : String) : M Template :=
    match scope.tyVars.lookup name with
    | some level => pure (.rigid level)
    | none => throw ⟨span, .unboundTypeVariable name⟩
  let hole (_ : Span) : Option String → M Template
    | some name => pure (.var name)
    | none => freshHole
  let effect (inParam : Bool) : M (EPL.Eff String) :=
    match implicit.bind (·.effect), inParam with
    | some level, true => pure (.rigid level)
    | _, _ => freshEffect
  let mode : EPL.Mode String := match implicit with
    | none => .var "_mode"
    | some implicit => (implicit.mode.map .rigid).getD .borrow
  lowerTyWith (← read) { var, hole, effect, mode } inParam ty

/-- A signature: its parameters, and the type after them. -/
structure Head where
  params : List ValueParam
  result : Option Ty

/-- Some arrow of the signature satisfies `p` (see `Ty.anyArrow`). -/
def Head.anyArrow (head : Head) (p : Bool → Bool → Ty → Effect → Bool) : Bool :=
  head.params.any (fun param => param.ann.any (·.anyArrow p true)) ||
    head.result.any (·.anyArrow p false)

/-- Whether the signature needs an implicit effect variable, for a callback
that does not say what it reads, and an implicit mode variable, for one that
takes a db without saying how. -/
def Head.implicits (globals : Globals) (head : Head) : Bool × Bool :=
  if !globals.hasDb then (false, false) else
    (head.anyArrow fun inParam _ _ effect => inParam && effect matches .unwritten,
      head.anyArrow fun inParam own domain _ => inParam && !own && globals.isAffine domain)

/-- A function head's signature: `param_1 -> ... -> result`, with a fresh hole
for each missing annotation. Only the call with the last argument runs the
body, so only the last arrow can read. -/
def headTemplate (scope : Scope) (implicit : Implicit) (head : Head) : M Template := do
  let globals ← read
  let domains ← head.params.mapM fun param => do
    let domain ← match param.ann with
      | some ann => lowerTemplate scope ann implicit true
      | none => freshHole
    let mode : EPL.Mode String := if param.own then .own
      else if param.ann.any globals.isAffine then (implicit.mode.map .rigid).getD .borrow
      else .borrow
    pure (domain, mode)
  let effect ← if head.params.isEmpty then pure .pure else freshEffect
  let codomain ← match head.result with
    | some ann => lowerTemplate scope ann implicit
    | none => freshHole
  let rec arrows : List (Template × EPL.Mode String) → Template
    | [] => codomain
    | [(domain, mode)] => .arrow domain mode effect codomain
    | (domain, mode) :: rest => .arrow domain mode .pure (arrows rest)
  pure (arrows domains)

/-! ## Entities -/

/-- The entity type `name`: its number and columns. -/
def findEntity (span : Span) (name : String) : M (DeclId × List String) := do
  match (← read).findType name with
  | some (id, { columns := some columns, .. }) => pure (id, columns)
  | _ => throw ⟨span, .unknownEntity name⟩

/-- `subject.column`, or what `use` makes of it: apply the operator that `op`
gives for the subject's entity type and the column's number (`none` for `id`)
to the subject. A column that several entities have is looked up in `Choices`;
the first one not decided there becomes a probe. -/
def onColumn (scope : Scope) (span : Span) (subject : Lowered) (column : String)
    (columnSpan : Span) (op : DeclId → Option ColumnIndex → DbOp) : M Lowered := do
  let globals ← read
  let candidates := globals.entitiesWith column
  let chosen ← match candidates with
    | [] => throw ⟨columnSpan, .unknownColumn column none⟩
    | [entity] => pure (some entity)
    | _ => do
        let index := (← get).sharedReads
        modify fun state => { state with sharedReads := index + 1 }
        pure (← get).choices.entities[index]?
  match chosen with
  | none =>
      modify fun state =>
        { state with probe := state.probe <|> some (column, columnSpan, candidates) }
      pure (scope.probe subject.2.span subject)
  | some entity =>
      let columns := ((globals.types[entity]?).bind (·.columns)).getD []
      let head : Lowered := (.primOp (.db (op entity (columns.idxOf? column))),
        scope.origin columnSpan [] { use := some (column, "op") })
      pure (scope.app span head subject)

/-- The queries `db.Entity.name`. -/
inductive Query where
  /-- `fold init step`: `step row acc` for each row, first to last. -/
  | fold
  /-- The rows, as a list. -/
  | all
  /-- The number of rows. -/
  | count
  /-- `filter keep`: the rows that `keep` accepts. -/
  | filter
  /-- `map f`: `f row` for each row. -/
  | map

def Query.ofName : String → Option Query
  | "fold" => some .fold | "all" => some .all | "count" => some .count
  | "filter" => some .filter | "map" => some .map
  | _ => none

/-- Which argument of the query is a function of a row. -/
def Query.rowArg : Query → Option Nat
  | .fold => some 1
  | .filter | .map => some 0
  | .all | .count => none

/-- An anonymous lambda. -/
def anonymous (scope : Scope) (span : Span) (body : Scope → Nat → M Lowered) : M Lowered := do
  let id ← freshBinder
  pure (scope.lambda span none id (← body (scope.bind none id) scope.depth))

/-- A query as a fold over the rows of `entity`, on the db that `db` lowers to
in the scope it is used in. A fold goes from the first row to the last and a
list is built from its end, so the ones that return a list fold up the
function that puts the rows found so far before a given list. `callback` is
the level of the query's function argument, for the queries that have one. -/
def lowerQuery (scope : Scope) (span : Span) (entity : DeclId) (db : Scope → M Lowered)
    (callback : Nat) (query : Query) : M Lowered := do
  let var (scope : Scope) (level : Nat) : Lowered := (scope.varAt level, scope.origin span [])
  let fold ← do
    pure (scope.app span (scope.leaf span (.primOp (.db (.fold entity)))) (← db scope))
  /- `fold db (fun t => t) (fun row found => ...) []`, where `step` gets the row,
  the rows found so far, and a way to add an element after them. -/
  let collect (step : Scope → Lowered → Lowered → (Scope → Lowered → Lowered) → M Lowered) :
      M Lowered := do
    let same ← anonymous scope span fun scope tail => pure (var scope tail)
    let id ← freshBinder
    let step ← anonymous scope span fun scope row => anonymous scope span fun scope found =>
      step scope (var scope row) (var scope found) fun scope item =>
        -- `fun tail => found (item :: tail)`, where `item` is a variable's level.
        let inner := scope.bind none id
        scope.lambda span none id (inner.app span (var inner found)
          (inner.apps span (inner.leaf span (.ctor consRef))
            [(item.1.shift 0 1, item.2), var inner scope.depth]))
    pure (scope.apps span fold [same, step, scope.leaf span (.ctor nilRef)])
  match query with
  | .fold => pure fold
  | .count => do
      let step ← anonymous scope span fun scope _ => anonymous scope span fun scope count =>
        pure (scope.apps span (scope.leaf span (.primOp .intAdd))
          [var scope count, scope.leaf span (.lit (.int 1))])
      pure (scope.apps span fold [scope.leaf span (.lit (.int 0)), step])
  | .all => collect fun scope row _ add => pure (add scope row)
  | .filter =>
      collect fun scope row found add => pure (scope.ite span (scope.app span (var scope callback) row)
        (add scope row) found)
  | .map => collect fun scope row _ add => do
      -- Bound first, so that it is read now, not when the list is built.
      let id ← freshBinder
      let inner := scope.bind none id
      let value := scope.app span (var scope callback) row
      -- `add` refers to `found` by level, so it works in the inner scope too.
      let body := add inner (var inner scope.depth)
      pure (.letIn none value.1 body.1, scope.origin span [value.2, body.2])

/-! ## Pattern matching -/

/-- A pattern with its constructors resolved and its sugar removed. -/
inductive RPat where
  /-- Matches anything, binding it to `name` if given. -/
  | any (name : Option (String × Span))
  /-- `tyVars` names the constructor's own type variables, if the pattern binds
  them. -/
  | ctor (span : Span) (name : String) (ref : CtorRef) (tyVars : List (String × Span))
      (args : List RPat)
  deriving Repr, Inhabited

mutual
def RPat.ctorCount : RPat → Nat
  | .any _ => 0
  | .ctor _ _ _ _ args => RPat.ctorCountList args + 1

def RPat.ctorCountList : List RPat → Nat
  | [] => 0
  | pattern :: rest => pattern.ctorCount + RPat.ctorCountList rest
end

mutual
def resolvePattern : Pattern → M RPat
  | .wildcard _ => pure (.any none)
  | .var span name => pure (.any (some (name, span)))
  | .ctor span name tyVars args => do
      let (ref, arity) ← findCtor span name
      if args.length ≠ arity then throw ⟨span, .patternArity name arity args.length⟩
      let own := (((← read).types[ref.type]?).bind (·.ctorTyVars[ref.index]?)).getD []
      if !tyVars.isEmpty && tyVars.length ≠ own.length then
        throw ⟨span, .ctorTyVarArity name own.length tyVars.length⟩
      recordOccurrence { name, span := nameSpanAt span name, kind := .ctor }
      pure (.ctor span name ref tyVars (← resolvePatterns args))
  | .pair span fst snd => do
      pure (.ctor span "Pair" pairRef [] [← resolvePattern fst, ← resolvePattern snd])
  | .cons span opSpan head tail => do
      recordOccurrence { name := BinOp.cons.describe, span := opSpan, kind := .op "Cons" }
      pure (.ctor span "Cons" consRef [] [← resolvePattern head, ← resolvePattern tail])
  | .list span items => do
      let items ← resolvePatterns items
      pure (items.foldr (init := .ctor span "Nil" nilRef [] []) fun item rest =>
        .ctor span "Cons" consRef [] [item, rest])

def resolvePatterns : List Pattern → M (List RPat)
  | [] => pure []
  | pattern :: rest => do pure ((← resolvePattern pattern) :: (← resolvePatterns rest))
end

/-- A row of the pattern matrix: one pattern per column, the names already
bound (to levels), and the arm it leads to. -/
structure Row where
  pats : List RPat
  aliases : List ((String × Span) × Nat)
  /-- The type variables bound so far (`MkPack {t} ...`), to rigid levels. -/
  tyAliases : List ((String × Span) × Nat) := []
  arm : Nat
  deriving Inhabited

/-- The first column holding a constructor pattern, its span and constructor. -/
def firstCtor : List RPat → Nat → Option (Nat × Span × CtorRef)
  | [], _ => none
  | .any _ :: rest, column => firstCtor rest (column + 1)
  | .ctor span _ ref _ _ :: _, column => some (column, span, ref)

/-- The span of the first pattern for constructor `ref` in `column` of `rows`. -/
def ctorSpan (column : Nat) (ref : CtorRef) (rows : List Row) : Option Span :=
  rows.findSome? fun row => match row.pats[column]? with
    | some (RPat.ctor span _ other _ _) => if other = ref then some span else none
    | _ => none

/-- The rows that match constructor `index` (with `arity` fields) of `type` in
`column`, whose value is the variable at `level`: its fields replace the
column. The constructor's own type variables are the rigid levels from `rigid`
on; a pattern that names them (`MkPack {t} ...`) binds its names to them. -/
def specialize (column type index arity level rigid : Nat) : List Row → M (List Row)
  | [] => pure []
  | row :: rows => do
      let rest ← specialize column type index arity level rigid rows
      let others := row.pats.eraseIdx column
      match row.pats[column]? with
      | some (.any name) =>
          let aliases := match name with
            | some name => (name, level) :: row.aliases
            | none => row.aliases
          pure ({ row with pats := List.replicate arity (.any none) ++ others, aliases } :: rest)
      | some (.ctor span name ref tyVars args) =>
          if ref.type ≠ type then
            throw ⟨span, .foreignPattern name ((← read).typeName type)⟩
          else if ref.index = index then
            let tyAliases := (tyVars.zipIdx.map fun (tyVar, i) => (tyVar, rigid + i)) ++
              row.tyAliases
            pure ({ row with pats := args ++ others, tyAliases } :: rest)
          else pure rest
      | none => pure rest

/-- Compile the rows, whose columns are the variables at the levels `columns`
(with spans to blame), to a decision tree. `leaf arm scope` lowers an arm's
body once its pattern variables are in `scope`. Returns `none` if no row
matches, and the arms reached. The fuel (constructor patterns plus one)
suffices: every split removes a constructor pattern of the first row. -/
def compile (leaf : Nat → Scope → M Lowered) (armScope : Nat → Span) (span : Span) :
    Nat → Scope → List (Nat × Span) → List Row → M (Option Lowered × List Nat)
  | 0, _, _, _ => throw ⟨span, .tooDeep⟩
  | _ + 1, _, _, [] => pure (none, [])
  | fuel + 1, scope, columns, row :: rows =>
      match firstCtor row.pats 0 with
      | none => do
          let bound := (row.pats.zip columns).filterMap fun
            | (.any (some name), (level, _)) => some (name, level)
            | _ => none
          let names := row.aliases ++ bound
          -- The type variables the patterns name, as ordinary type variables.
          let tyAliases : List ((String × Span) × Nat) := row.tyAliases
          for ((tyVar, tyVarSpan), _) in tyAliases do
            recordOccurrence { name := tyVar, span := tyVarSpan, kind := .tyVar "this pattern",
                               isDef := true, scope := armScope row.arm }
          let tyNames : List String :=
            tyAliases.map fun (bound : (String × Span) × Nat) => bound.1.1
          let tySpans : List Span := tyAliases.map fun (bound : (String × Span) × Nat) => bound.1.2
          let tyLevels : List Nat := tyAliases.map fun (bound : (String × Span) × Nat) => bound.2
          let scope := { scope with tyVars := tyNames.zip tyLevels ++ scope.tyVars }
          let scope := scope.defineTyVars tyNames tySpans "this pattern"
          -- A pattern variable's type is shown with the arm's type variable names.
          for ((name, nameSpan), level) in names do
            recordName { name := name, span := nameSpan, scope := armScope row.arm,
                         binder := scope.idAt level, tyVars := scope.displayTyVars }
          let scope := names.foldl (fun scope ((name, _), level) =>
            scope.alias name level) scope
          pure (some (← leaf row.arm scope), [row.arm])
      | some (column, patSpan, ref) => do
          let some info := (← read).types[ref.type]? | throw ⟨span, .tooDeep⟩
          let (level, levelSpan) := columns.getD column (0, span)
          let others := columns.eraseIdx column
          let results ← info.ctors.zipIdx.mapM fun ((name, arity), index) => do
            let specialized ← specialize column ref.type index arity level scope.k (row :: rows)
            if specialized.isEmpty then
              modify fun state => { state with uncovered := state.uncovered.push (levelSpan, name) }
            -- A field's value is located at its constructor's pattern.
            let fieldSpan := (ctorSpan column ⟨ref.type, index⟩ (row :: rows)).getD patSpan
            let fields := (List.range arity).map fun i => (scope.depth + i, fieldSpan)
            let fieldIds ← (List.range arity).mapM fun _ => freshBinder
            -- The core checks the branch one rigid level deeper per type
            -- variable of the constructor's own. They are hidden types, unless a
            -- pattern names them (see `specialize`).
            let deeper := scope.enterHidden (info.ctorTyVars.getD index [])
            let inner := fieldIds.foldl (fun scope id => scope.bind none id) deeper
            let (tree, reached) ←
              compile leaf armScope span fuel inner (fields ++ others) specialized
            let branch := tree.map (deeper.branch ⟨ref.type, index⟩ fieldSpan fieldIds)
            pure (branch, reached)
          let branches := results.filterMap (·.1)
          pure (some (.match (scope.varAt level) (branches.map fun (pattern, body) => (pattern, body.1)),
              scope.origin patSpan (scope.origin levelSpan [] :: branches.map (·.2.2))),
            results.flatMap (·.2))

/-- Match the variables at the levels `columns` against `rows` (one per arm,
one pattern per column), checking that every arm is reachable. An arm's
pattern variables can be used in `armScope arm`. -/
def compileMatch (scope : Scope) (span : Span) (columns : List (Nat × Span))
    (rows : List (List Pattern)) (armScope : Nat → Span) (leaf : Nat → Scope → M Lowered) :
    M Lowered := do
  for row in rows do
    if let some name := firstDuplicate (Pattern.varsList row) then
      throw ⟨((row.head?.map (·.span)).getD span), .duplicatePatternVariable name⟩
    if let some name := firstDuplicate (Pattern.tyVarsList row) then
      throw ⟨((row.head?.map (·.span)).getD span), .duplicatePatternTypeVariable name⟩
  let resolved ← rows.mapM resolvePatterns
  let fuel := (resolved.map RPat.ctorCountList).sum + 1
  let (tree, reached) ← compile leaf armScope span fuel scope columns
    (resolved.zipIdx.map fun (pats, arm) => { pats, aliases := [], arm })
  for row in rows, arm in [0:rows.length] do
    unless reached.contains arm do
      throw ⟨((row.head?.map (·.span)).getD span), .redundantArm⟩
  match tree with
  | some tree => pure tree
  | none => throw ⟨span, .tooDeep⟩

/-! ## Bindings -/

/-- A cycle among `pending` bindings (each paired with the block names it
uses), starting from the first. -/
def findCycle (pending : List (Binding × List String)) : Nat → List String → String →
    List String
  | 0, path, _ => path
  | fuel + 1, path, current =>
      if current ∈ path then (path.dropWhile (· ≠ current)) else
      let next := (pending.find? (current ∈ ·.1.names)).bind fun (_, uses) =>
        uses.find? fun name => pending.any (name ∈ ·.1.names)
      match next with
      | some next => findCycle pending fuel (path ++ [current]) next
      | none => path ++ [current]

/-- Order a block's bindings so that each comes after the bindings it uses
(keeping the source order where it is free). With repeated names (allowed
except at top level) bindings are taken in source order, each seeing the
earlier ones. -/
def sortBindings (topLevel : Bool) (bindings : List (Binding × Expr)) :
    Except LowerError (List (Binding × Expr)) := do
  let names := bindings.flatMap (·.1.names)
  if let some name := firstDuplicate names then
    if topLevel then
      let span := ((bindings.find? (name ∈ ·.1.names |> decide)).map (·.1.span)).getD default
      let span := ((bindings.reverse.find? (name ∈ ·.1.names |> decide)).map (·.1.span)).getD span
      throw ⟨span, .duplicateBinding name⟩
    else return bindings
  let entries := bindings.map fun (binding, rhs) =>
    ((binding, rhs), ((binding.rhsFreeVars rhs.freeVars).filter fun name =>
      name ∈ names && name ∉ binding.names).eraseDups)
  let rec go : Nat → List String → List ((Binding × Expr) × List String) →
      Except LowerError (List (Binding × Expr))
    | _, _, [] => pure []
    | 0, _, _ => pure [] -- unreachable: each step emits one binding
    | fuel + 1, done, pending =>
        match pending.find? (fun (_, uses) => uses.all (· ∈ done)) with
        | some entry@((binding, _), _) => do
            let rest ← go fuel (done ++ binding.names)
              (pending.filter fun other => other.1.1.span != entry.1.1.span ||
                other.1.1.names != entry.1.1.names)
            pure (entry.1 :: rest)
        | none =>
            let blocked := pending.map fun ((binding, _), uses) =>
              (binding, uses.filter (· ∉ done))
            let span := (blocked.head?.map (·.1.span)).getD default
            let start := ((blocked.head?.bind (·.1.names.head?))).getD ""
            throw ⟨span, .mutualRecursion (findCycle blocked (blocked.length + 1) [] start)⟩
  go (entries.length + 1) [] entries

/-! ## Expressions -/

/-- `f a b` as `f` and its arguments followed by `args`, each with the span of
the application to it. -/
def Expr.spine (args : List (Span × Expr)) : Expr → Expr × List (Span × Expr)
  | .app span function argument => function.spine ((span, argument) :: args)
  | head => (head, args)

mutual
/-- Lower an expression in `scope`. The fuel bounds the depth of the
recursion; `Expr.size` is enough. -/
def lowerExpr : Nat → Scope → Expr → M Lowered
  | 0, _, expr => throw ⟨expr.span, .tooDeep⟩
  | fuel + 1, scope, expr => do
    let lowered ← (match expr with
    | .int span value => pure (scope.leaf span (.lit (.int value)))
    | .char span value => pure (scope.leaf span (.lit (.char value)))
    | .unit span => pure (scope.leaf span (.lit .unit))
    | .string span value =>
        pure (scope.list span (value.toList.map fun char => scope.leaf span (.lit (.char char))))
    | .var span name =>
        match scope.vars.lookup name with
        | some level => pure (scope.varAt level,
            scope.origin span [] { use := some (name, "val"), useBinder := some (scope.idAt level) })
        | none => do
            -- The db operators are ordinary names, which a program can redefine.
            let hasDb := (← read).hasDb
            let op := if !hasDb then none else match name with
              | "persist" => some DbOp.persist
              | "andThen" => some DbOp.andThen
              | _ => none
            match op with
            | some op => pure (.primOp (.db op),
                scope.origin span [] { use := some (name, "op") })
            | none => throw ⟨span, .unboundVariable name⟩
    | .ctor span name => do
        let (ref, _) ← findCtor span name
        pure (.ctor ref, scope.origin span [] { use := some (name, "ctor") })
    | .binOp span op opSpan left right => do
        let left ← lowerExpr fuel scope left
        let right ← lowerExpr fuel scope right
        let head : Source := match op with
          | .add => .primOp .intAdd
          | .sub => .primOp .intSub
          | .lt => .primOp .intLt
          | .cons => .ctor consRef
        let head := (head, scope.origin opSpan [] { use := some (op.describe, "op") })
        pure (scope.apps span head [left, right])
    | .pair span fst snd => do
        let fst ← lowerExpr fuel scope fst
        let snd ← lowerExpr fuel scope snd
        pure (scope.apps span (scope.leaf span (.ctor pairRef)) [fst, snd])
    | .list span items => do
        pure (scope.list span (← items.mapM (lowerExpr fuel scope)))
    | .field span subject column columnSpan => do
        let subject ← lowerExpr fuel scope subject
        onColumn scope span subject column columnSpan fun entity index =>
          match index with
          | some index => .field entity index
          | none => .id entity
    | .assign span subject column columnSpan value => do
        if column == "id" then throw ⟨columnSpan, .reservedColumn⟩
        let subject ← lowerExpr fuel scope subject
        let change ← onColumn scope span subject column columnSpan fun entity index =>
          .assign entity (index.getD 0)
        pure (scope.app span change (← lowerExpr fuel scope value))
    | .newRow span name nameSpan columns => do
        let (entity, declared) ← findEntity nameSpan name
        recordOccurrence { name, span := nameSpan, kind := .type }
        if let some column := firstDuplicate (columns.map (·.1)) then
          throw ⟨nameSpan, .duplicateColumn column⟩
        for (column, columnSpan, _) in columns do
          unless declared.contains column do
            throw ⟨columnSpan, .unknownColumn column (some name)⟩
        let missing := declared.filter fun column => !columns.any (·.1 == column)
        unless missing.isEmpty do throw ⟨nameSpan, .missingColumns name missing⟩
        -- The core takes the values in the order the columns are declared.
        let values ← declared.filterMapM fun column =>
          (columns.find? (·.1 == column)).mapM fun (_, _, value) => lowerExpr fuel scope value
        pure (scope.apps span (scope.leaf nameSpan (.primOp (.db (.insert entity)))) values)
    | .query .. => lowerQueryCall fuel scope expr []
    | .app span function argument => do
        if let (query@(.query ..), args) := expr.spine [] then
          return ← lowerQueryCall fuel scope query args
        let function ← lowerExpr fuel scope function
        let argument ← lowerExpr fuel scope argument
        pure (scope.app span function argument)
    | .lambda span param body => do
        let ann ← match param.ann, param.row with
          | some ann, _ => some <$> lowerTemplate scope ann
          | none, some row => do
              let (entity, _) ← findEntity param.span row
              pure (some (.app (.con entity) (← freshHole)))
          | none, none => pure none
        let own := param.own
        let id ← freshBinder
        match param.pattern with
        | .var nameSpan name =>
            recordName { name := name, span := nameSpan, scope := span, binder := id }
            pure (scope.lambda span ann id (← lowerExpr fuel (scope.bind name id) body) own)
        | .wildcard _ => 
            pure (scope.lambda span ann id (← lowerExpr fuel (scope.bind none id) body) own)
        | pattern => do
            let body ← compileMatch (scope.bind none id) span [(scope.depth, param.span)]
              [[pattern]] (fun _ => span) fun _ scope => lowerExpr fuel scope body
            pure (scope.lambda span ann id body own)
    | .ite span cond thenBranch elseBranch => do
        let cond ← lowerExpr fuel scope cond
        let thenBranch ← lowerExpr fuel scope thenBranch
        let elseBranch ← lowerExpr fuel scope elseBranch
        pure (scope.ite span cond thenBranch elseBranch)
    | .match span scrutinee arms => do
        let rows := arms.map fun (pattern, _) => [pattern]
        let leaf (arm : Nat) (scope : Scope) : M Lowered :=
          lowerExpr fuel scope (arms[arm]!).2
        let armScope (arm : Nat) : Span :=
          ((arms[arm]?).map fun (pattern, body) => pattern.span.union body.span).getD span
        match scrutinee with
        | .var varSpan name =>
            match scope.vars.lookup name with
            | some level => compileMatch scope span [(level, varSpan)] rows armScope leaf
            | none => throw ⟨varSpan, .unboundVariable name⟩
        | _ =>
            let lowered ← lowerExpr fuel scope scrutinee
            let id ← freshBinder
            let tree ← compileMatch (scope.bind none id) span [(scope.depth, scrutinee.span)] rows
              armScope leaf
            pure (.letIn none lowered.1 tree.1,
              scope.origin span [lowered.2, tree.2] { binder := some (id, .rhs) })
    | .letIn span bindings body => do
        let sorted ← liftExcept (sortBindings false bindings)
        lowerChain fuel scope span false sorted body : M Lowered)
    pure (lowered.1, lowered.2.mapInfo ({ · with expr := some expr.span }))

/-- Lower the query `query` (an `Expr.query`) applied to `args`, each with the
span of the application to it. -/
def lowerQueryCall : Nat → Scope → Expr → List (Span × Expr) → M Lowered
  | 0, _, query, _ => throw ⟨query.span, .tooDeep⟩
  | fuel + 1, scope, query, args => do
    let .query span db entity entitySpan method methodSpan := query
      | throw ⟨query.span, .tooDeep⟩
    let (id, _) ← findEntity entitySpan entity
    recordOccurrence { name := entity, span := entitySpan, kind := .type }
    let some query := Query.ofName method | throw ⟨methodSpan, .unknownQuery method⟩
    let db (scope : Scope) : M Lowered := lowerExpr fuel scope db
    -- A lambda given for a row's callback gets a row of this entity.
    let args := args.zipIdx.map fun ((argSpan, arg), index) =>
      match arg with
      | .lambda lambdaSpan param body =>
          if query.rowArg = some index ∧ param.ann.isNone then
            (argSpan, Expr.lambda lambdaSpan { param with row := some entity } body)
          else (argSpan, arg)
      | _ => (argSpan, arg)
    let applyTo (scope : Scope) (head : Lowered) (args : List (Span × Expr)) : M Lowered :=
      args.foldlM (init := head) fun head (argSpan, arg) => do
        pure (scope.app argSpan head (← lowerExpr fuel scope arg))
    match query with
    | .fold | .all | .count => do
        applyTo scope (← lowerQuery scope span id db 0 query) args
    | .filter | .map =>
        match args with
        | [] => anonymous scope span fun scope callback =>
            lowerQuery scope span id db callback query
        | (argSpan, callback) :: rest => do
            -- `let callback = ... in fold ...`, so it is evaluated once.
            let callback ← lowerExpr fuel scope callback
            let binder ← freshBinder
            let inner := scope.bind none binder
            let body ← lowerQuery inner argSpan id db scope.depth query
            let call : Lowered := (.letIn none callback.1 body.1,
              scope.origin argSpan [callback.2, body.2])
            applyTo scope call rest

/-- Lower `let b1 = e1 in ... let bn = en in body`, in this order: the
bindings of a block that spans `block` (at top level if `topLevel`). -/
def lowerChain : Nat → Scope → Span → Bool → List (Binding × Expr) → Expr → M Lowered
  | 0, _, _, _, _, body => throw ⟨body.span, .tooDeep⟩
  | fuel + 1, scope, _, _, [], body => lowerExpr fuel scope body
  | fuel + 1, scope, block, topLevel, (binding, rhs) :: rest, body =>
    match binding.target with
    | .named name tyParams params nameSpan => do
        let binders := tyParams ++ ((binding.ann.map (·.binders)).getD [])
        if let some name := firstDuplicate binders then
          throw ⟨binding.span, .duplicateTypeParameter name⟩
        let inner := (scope.enterTyVars binders).defineTyVars binders
          (binding.tyParamSpans ++ ((binding.ann.map (·.binderSpans)).getD [])) name
        let isFunction := !params.isEmpty || rhs matches .lambda ..
        let annotated := !binders.isEmpty || params.any (·.ann.isSome) || binding.ann.isSome
        let head : Head := ⟨params, binding.ann.map (·.body)⟩
        let globals ← read
        let (effects, modes) := if annotated then head.implicits globals else (false, false)
        -- A function without `{...}`: which definition it is, and what is known.
        let choices := (← get).choices
        let definition ← if globals.hasDb && choices.generalise && isFunction && binders.isEmpty
          then some <$> modifyGet fun state =>
            (state.definitions, { state with definitions := state.definitions + 1 })
          else pure none
        let known : Option Generalised := definition.bind fun id => choices.definitions.lookup id
        let openBinders : OpenBinders := ⟨inner.k, effects.toNat, modes.toNat⟩
        -- Its version binders, and the names of its implicit effect binders.
        let (versions, effectNames) : Nat × List String := match definition, known with
          | none, _ | _, some .mono => (0, if effects then ["e"] else [])
          | _, some (.signature found _) => (found.versions, found.effects)
          | _, _ => (1, if effects then ["e"] else [])
        let modeCount := match known with
          | some (.signature found _) => found.modes
          | _ => modes.toNat
        let isOpen := definition.isSome && known.all (· matches .retry)
        let firstVersion := inner.k
        let inner := inner.enterHidden (List.replicate versions (if isOpen then "_" else "v"))
        let implicit : Implicit :=
          { effect := if effects then some inner.k else none
            mode := if modes then some (inner.k + effectNames.length) else none }
        let inner := (inner.enterHidden effectNames).enterHidden (List.replicate modeCount "m")
        let written ← if annotated then some <$> headTemplate inner implicit head else pure none
        let template : Option Template := match known with
          | some (.signature found _) => some (found.bodyAt firstVersion)
          | _ => if isOpen then written.or (some (.var "_open")) else written
        let versionNames := if isOpen then [] else (List.range versions).filterMap fun i =>
          (inner.displayTyVars.find? (·.2 == firstVersion + i)).map (·.1)
        let recursive := name ∈ binding.rhsFreeVars rhs.freeVars
        let letId ← freshBinder
        let selfId ← freshBinder
        recordName { name := name, span := nameSpan, scope := block, binder := letId,
                     tyParams := binders ++ versionNames, tyVars := inner.displayTyVars, topLevel := topLevel,
                     binding := true }
        for (tyVar, span) in binders.zip
            (binding.tyParamSpans ++ ((binding.ann.map (·.binderSpans)).getD [])) do
          recordOccurrence { name := tyVar, span, kind := .tyVar name, isDef := true,
                             scope := binding.span.union rhs.span }
        let selfScope := if recursive then inner.bind name selfId else inner
        let params ← params.mapM fun param => do
          let id ← freshBinder
          if let some paramName := param.name then
            recordName { name := paramName, span := param.nameSpan,
                         scope := binding.span.union rhs.span, binder := id }
          -- Inference checks a definition before it looks at the signature, but
          -- `p.name` may need the parameter's type (see `onColumn`), so the
          -- parameter repeats its annotation.
          let ann ← if globals.hasDb then
              param.ann.mapM fun ann => lowerTemplate inner ann (some implicit) true
            else pure none
          pure (param, id, ann)
        let paramScope := params.foldl (fun scope (param, id, _) => scope.bind param.name id)
          selfScope
        let body' ← lowerExpr fuel paramScope rhs
        let lambdas := params.foldr (init := body') fun (param, id, ann) body =>
          inner.lambda param.span ann id body param.own
        let rhs' : Lowered := if recursive then
            (.fix none lambdas.1, inner.origin binding.span [lambdas.2]
              { binder := some (selfId, .self) })
          else lambdas
        let rest' ← lowerChain fuel (scope.bind name letId) block topLevel rest body
        -- An error at the let itself concerns its signature: name its binders.
        pure (.letIn (template.map
            (⟨binders.length + versions, effectNames.length, modeCount, ·⟩)) rhs'.1 rest'.1,
          inner.origin binding.span [rhs'.2, rest'.2]
            { binder := some (letId, .rhs), definition := definition.map (·, openBinders) })
    | .pattern pattern => do
        let free := rhs.freeVars
        let recursive := pattern.vars.filter (· ∈ free)
        unless recursive.isEmpty do
          throw ⟨binding.span, .recursivePattern recursive⟩
        let binders := (binding.ann.map (·.binders)).getD []
        if let some name := firstDuplicate binders then
          throw ⟨binding.span, .duplicateTypeParameter name⟩
        let binderSpans := (binding.ann.map (·.binderSpans)).getD []
        let inner := (scope.enterTyVars binders).defineTyVars binders binderSpans "this let"
        let (effects, modes) := Head.implicits (← read) ⟨[], binding.ann.map (·.body)⟩
        let implicit : Implicit :=
          { effect := if effects then some inner.k else none
            mode := if modes then some (inner.k + effects.toNat) else none }
        let inner := (inner.enterHidden (if effects then ["e"] else [])).enterHidden
          (if modes then ["m"] else [])
        for (tyVar, span) in binders.zip binderSpans do
          recordOccurrence { name := tyVar, span, kind := .tyVar "this let", isDef := true,
                             scope := binding.span.union rhs.span }
        let template ← binding.ann.mapM fun ann => lowerTemplate inner ann.body implicit
        let rhs' ← lowerExpr fuel inner rhs
        let id ← freshBinder
        let named := (← get).names.size
        let tree ← compileMatch (scope.bind none id) binding.span [(scope.depth, binding.span)]
          [[pattern]] (fun _ => block) fun _ scope => lowerChain fuel scope block topLevel rest body
        -- The pattern's variables are the first names recorded, before the body's.
        let vars := pattern.vars.length
        modify fun state => { state with names := state.names.mapIdx fun index info =>
          if named ≤ index ∧ index < named + vars then { info with binding := true } else info }
        pure (.letIn (template.map (⟨binders.length, effects.toNat, modes.toNat, ·⟩)) rhs'.1 tree.1,
          inner.origin binding.span [rhs'.2, tree.2] { binder := some (id, .rhs) })
end

/-! ## Programs -/

/-- A lowered program. -/
structure Lowering where
  globals : Globals
  sig : Signature
  term : Source
  origin : Origin
  /-- The span of the program's final expression. -/
  body : Span
  /-- The constructors that matches leave out, in the order found (see
  `LowerState.uncovered`). The program is exhaustive exactly when this is
  empty. -/
  uncovered : List (Span × String)
  /-- The value names the program defines. -/
  names : List NameInfo
  /-- The other names it mentions outside data declarations. -/
  occurrences : List Occurrence
  /-- The data declarations, the prelude's first: type `con i` is entry `i`. -/
  decls : List DataDecl
  /-- The entity declarations, numbered after the data declarations. -/
  entities : List EntityDecl
  /-- What this lowering was given (see `Choices`). -/
  choices : Choices
  /-- The holes standing for effects in signatures. -/
  effectHoles : List String
  /-- The read that this lowering probes, if any (see `LowerState.probe`). -/
  probe : Option (String × Span × List DeclId)
  /-- Doc comments, by the position of the name they document (filled in from
  the comments, which lowering does not see). -/
  docs : List (Pos × String) := []

/-- The program gets a db: its term has one free variable, `db0 : !Db v0`, with
`v0` rigid level 0 (`programCtx`). -/
def Lowering.hasDb (lowering : Lowering) : Bool := lowering.globals.hasDb

/-- The type variables in scope in the whole program, for display. -/
def Lowering.rootTyVars (lowering : Lowering) : List (String × Nat) :=
  if lowering.hasDb then [("v0", 0)] else []

def lowerProgram (program : Program) (choices : Choices := {}) : Except LowerError Lowering := do
  let (globals, sig) ← lowerDecls (preludeDecls ++ program.decls) program.entities
  let sorted ← sortBindings true program.bindings
  let fuel := 2 * (Expr.sizeBindings program.bindings + program.body.size) + 8
  -- Top-level names can be used anywhere.
  let everywhere : Span := ⟨⟨1, 1⟩, ⟨1000000000, 1⟩⟩
  let lower : M Lowered := do
    let scope : Scope ← if globals.hasDb then do
        pure ((({} : Scope).enterTyVars ["v0"]).bind "db0" (← freshBinder))
      else pure {}
    lowerChain fuel scope everywhere true sorted program.body
  let ((term, origin), state) ← lower.run globals |>.run { choices }
  pure { globals, sig, term, origin, body := program.body.span
         uncovered := state.uncovered.toList, names := state.names.toList
         occurrences := state.occurrences.toList, decls := preludeDecls ++ program.decls
         entities := program.entities, choices, effectHoles := state.effectHoles
         probe := state.probe }

end EPL.Surface
