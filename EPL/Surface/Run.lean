import EPL.Theorems
import EPL.Surface.Parse
import EPL.Surface.Lower

/-!
# Running surface programs

`check` lexes, parses, lowers and infers a program; `run` also evaluates it
with the core's proof-carrying `evaluate`. Both stop at the first error, which
`Error.render` prints with its source position. Inference errors are located
by following their path through the lowering's `Origin` tree.

A program that declares an entity gets a db, `db0`, which starts with no rows
(`inferProgram`, `InferenceResult.startProgram`). Lowering and inference then
take turns until lowering has nothing left to ask (`Lowering.decide`).
-/

namespace EPL.Surface

inductive Error where
  | lex (error : LexError)
  | parse (error : ParseError)
  | lower (error : LowerError)
  /-- Inference rejected the program at `span`, with type variables `tyVars` in
  scope there. -/
  | infer (globals : Globals) (span : Span) (tyVars : List (String × Nat)) (error : InferError)
  /-- The expression at `span`, of type `ty`, is applied to an argument but is
  not a function. -/
  | notAFunction (globals : Globals) (span : Span) (tyVars : List (String × Nat)) (ty : InfTy)
  /-- The program is well typed but a match at `span` does not cover the
  constructor `ctor`. -/
  | notExhaustive (span : Span) (ctor : String)
  /-- The core rejects a match that the lowering did not record as partial.
  Not expected to happen. -/
  | notExhaustiveUnlocated
  /-- A doc comment at `span` documents nothing. -/
  | misplacedDoc (span : Span)
  /-- The program is well typed but uses a db at `span` where it is not
  live (see `AffineErrorReason`). -/
  | notAffine (span : Span) (reason : AffineErrorReason)
  /-- `subject.column` at `span`, where the subject has type `ty`, which is not
  an entity type with that column. -/
  | noColumn (globals : Globals) (span : Span) (tyVars : List (String × Nat)) (ty : InfTy)
      (column : String)
  /-- The lowered signature of a program with a db does not declare `Db`. Not
  expected to happen. -/
  | noDb
  /-- Evaluation stopped at a term that is not a value. The theorem that this
  never happens to a program with a db (`program_no_stale_reads`) is not proved
  yet, so it is checked. Not expected to happen. -/
  | stuck
  deriving Repr

/-! ## Doc comments

A run of doc comments documents the name it comes before (ordinary comments
may come in between), as in FHM: the names a `let` defines, the type after
`type`, the constructor after `|`, or the constructor it is directly before
(a type's first). A doc comment before anything else is an error, so it
cannot silently document nothing. -/

/-- A token or a comment, in source order. -/
inductive Lexeme where
  | tok (t : Tok)
  | comment (c : Comment)

def Lexeme.start : Lexeme → Pos
  | .tok t => t.span.start
  | .comment c => c.span.start

/-- Where each doc comment is, its text, and where the names it may document
start. -/
def docCandidates (tokens : Array Tok) (comments : Array Comment) :
    List (Span × String × List Pos) :=
  let before (a b : Lexeme) : Bool :=
    a.start.line < b.start.line || (a.start.line == b.start.line && a.start.col < b.start.col)
  let lexemes := ((tokens.map Lexeme.tok) ++ (comments.map Lexeme.comment)).qsort before
  let isDoc : Lexeme → Bool
    | .comment c => c.doc.isSome
    | _ => false
  let isComment : Lexeme → Bool
    | .comment _ => true
    | _ => false
  let rec go (fuel : Nat) (rest : List Lexeme) : List (Span × String × List Pos) :=
    match fuel, rest with
    | 0, _ | _, [] => []
    | fuel + 1, .comment { span, doc := some text } :: rest =>
        let more := rest.takeWhile isDoc
        let text := "\n".intercalate (text :: more.filterMap fun
          | .comment c => c.doc
          | _ => none)
        let after := (rest.drop more.length).dropWhile isComment
        let targets := match after with
          | .tok { token := .keyword .let, .. } :: header =>
              (header.takeWhile fun
                | .tok { token := .punct .eq, .. } => false
                | _ => true).filterMap fun
                | .tok { token := .ident .., span } => some span.start
                | _ => none
          | .tok { token := .keyword .type, .. } :: next :: _
          | .tok { token := .keyword .entity, .. } :: next :: _
          | .tok { token := .punct .pipe, .. } :: next :: _ => [next.start]
          | next :: _ => [next.start]
          | [] => []
        (span, text, targets) :: go fuel (rest.drop more.length)
    | fuel + 1, _ :: rest => go fuel rest
  go (lexemes.size + 1) lexemes.toList

/-- Attach the doc comments to the names they document. -/
def Lowering.attachDocs (lowering : Lowering) (tokens : Array Tok) (comments : Array Comment) :
    Except Error Lowering := do
  let user := lowering.decls.drop preludeDecls.length
  let defined : List Pos :=
    (lowering.names.filter (·.binding)).map (·.span.start) ++
      user.map (·.nameSpan.start) ++ user.flatMap (fun decl => decl.ctors.map (·.span.start)) ++
      lowering.entities.flatMap fun entity =>
        entity.nameSpan.start :: entity.columns.map fun (_, span, _) => span.start
  let mut docs := []
  for (span, text, targets) in docCandidates tokens comments do
    let documented := targets.filter (· ∈ defined)
    if documented.isEmpty then throw (.misplacedDoc span)
    docs := docs ++ documented.map (·, text)
  pure { lowering with docs }

/-- The subterm at `path`, if it is there. -/
def _root_.EPL.Expr.at? {A : Type} : EPL.Expr A → List ExprStep → Option (EPL.Expr A)
  | expr, [] => some expr
  | .lambda _ _ body, .lambdaBody :: path
  | .app body _ _ _, .appFunction :: path
  | .app _ body _ _, .appArgument :: path
  | .letIn _ body _, .letRhs :: path
  | .letIn _ _ body, .letBody :: path
  | .fix _ body, .fixBody :: path
  | .match body _, .matchScrutinee :: path => body.at? path
  | .match _ branches, .matchBranch index :: path =>
      (branches[index]?).bind fun (_, body) => body.at? path
  | _, _ => none

/-- Locate an inference error. The program's undetermined type is reported at
its final expression. An application's mismatch is reported at its argument,
as one between the argument's type and the parameter's, or at its function if
that is not a function at all. -/
def Lowering.inferError (lowering : Lowering) (error : InferError) : Error :=
  let origin := lowering.origin.locate error.path
  let at_ (index : Nat) := (origin.children[index]?).getD origin
  match error.reason, lowering.term.at? error.path with
  | .undeterminedType _, _ => .infer lowering.globals lowering.body [] error
  -- Inference unified the function's type `actual` with `argument -> ?result`.
  | .mismatch (.arrow argument _ _ _) (.arrow parameter _ _ _) cause, some (.app ..) =>
      let cause := match cause with
        | .clash left right => .clash right left
        | cause => cause
      let arg := at_ 1
      .infer lowering.globals arg.span arg.tyVars
        ⟨error.path ++ [.appArgument], .mismatch parameter argument cause⟩
  | .mismatch (.arrow ..) (.var _) _, some (.app ..) =>
      .infer lowering.globals origin.span origin.tyVars error
  | .mismatch (.arrow ..) actual _, some (.app ..) =>
      let function := at_ 0
      .notAFunction lowering.globals function.span function.tyVars actual
  | _, _ => .infer lowering.globals origin.span origin.tyVars error

/-- The error for a well-typed program whose matches are not all exhaustive. -/
def Lowering.notExhaustive (lowering : Lowering) : Error :=
  match lowering.uncovered with
  | (span, ctor) :: _ => .notExhaustive span ctor
  | [] => .notExhaustiveUnlocated

/-- Locate an affinity error. -/
def Lowering.affineError (lowering : Lowering) (error : AffineError) : Error :=
  .notAffine (lowering.origin.locate error.path).span error.reason

/-- What inference's rejection says about a question that the lowering asked:
the choices for the next round, or the error if the answer is no use. `none`
if the rejection has nothing to do with one.

* A probe (see `Scope.probe`) is rejected with its subject's type, or because
  that type is not known yet.
* The open signature of a definition is rejected with what inference found out
  about it (see `EPL.Surface.Generalise`). If a definition does not check with
  the signature found for it, it gets another, or none.
* If nothing determines the effect holes of any other signature, its function
  reads nothing: they are `pure`. -/
def Lowering.decide (lowering : Lowering) (error : InferError) : Option (Except Error Choices) :=
  let origin := lowering.origin.locate error.path
  let known := lowering.choices.definitions
  let learn (id : Nat) (now : Generalised) : Option (Except Error Choices) :=
    some (.ok { lowering.choices with
      definitions := (id, now) :: known.filter (·.1 != id) })
  -- The latest signature found for a definition that the error is in.
  let enclosing := lowering.origin.definitionsAt error.path
  let suspect := known.find? fun (id, state) => enclosing.contains id && state matches .signature ..
  match suspect, origin.info.definition, error.reason with
  | some (id, .signature found shared), _, _ =>
      learn id (if shared || !found.effects.contains "e" then .mono else .retry)
  | _, some (id, binders), .ambiguousSignature _ ty free =>
      let isOpen := match known.lookup id with
        | none => some false
        | some .retry => some true
        | _ => none
      match isOpen with
      | some shared => learn id (match generalise lowering.sig binders shared ty free with
          | some found => .signature found shared
          | none => .mono)
      | none => none
  | _, _, _ =>
  match origin.info.probe, lowering.probe, error.reason with
  | some true, some (column, _, candidates), .mismatch (.arrow subject _ _ _) _ _ =>
      match subject.head?.filter candidates.contains with
      | some entity => some (.ok { lowering.choices with
          entities := lowering.choices.entities ++ [entity] })
      | none => some (.error (.noColumn lowering.globals origin.span origin.tyVars subject column))
  | some false, some (column, span, candidates), _ =>
      some (.error (.lower ⟨span,
        .ambiguousColumn column (candidates.map lowering.globals.typeName)⟩))
  | _, _, .ambiguousSignature holes _ _ =>
      match holes.filter lowering.effectHoles.contains with
      | [] => none
      | effects => some (.ok { lowering.choices with
          pureEffects := lowering.choices.pureEffects ++ effects })
  | _, _, _ => none

/-- Infer the lowered program, with its db if it has one. -/
def Lowering.infer (lowering : Lowering) : Except InferError (InferenceResult × TypeTree) :=
  if lowering.hasDb then inferIn lowering.sig 1 programCtx lowering.term
  else inferWithTypes lowering.sig lowering.term

/-- How the program's free variables may be used: it owns its db. -/
def Lowering.usages (lowering : Lowering) : List Usage :=
  if lowering.hasDb then [.affine (.owned false)] else []

/-- Lex, parse, lower and infer a program. Every round decides one more read,
or finds out more about one more signature. `generalise`: see `Choices`. -/
def elaborate (source : String) (generalise : Bool := true) : Except Error (Lowering × InferenceResult × TypeTree) := do
  let (tokens, comments) ← (lexWithComments source).mapError .lex
  let program ← (parseProgram tokens).mapError .parse
  let rec go : Nat → Choices → Except Error (Lowering × InferenceResult × TypeTree)
    | 0, _ => throw (.lower ⟨program.body.span, .tooDeep⟩)
    | fuel + 1, choices => do
        let lowering ← (lowerProgram program choices).mapError .lower
        let lowering ← lowering.attachDocs tokens comments
        match lowering.infer with
        | .ok result => pure (lowering, result)
        | .error error =>
            match lowering.decide error with
            | some (.ok choices) => go fuel choices
            | some (.error error) => throw error
            | none => throw (lowering.inferError error)
  -- The match compiler can copy an arm, and so the reads in it.
  go (tokens.size * tokens.size + 8) { generalise }

/-- `elaborate`, and check that the program's matches are exhaustive and its
use of dbs affine. Also returns the type of every core node (see `TypeTree`).

If a program with a db is rejected with signatures found for its definitions,
but accepted without, it is accepted: finding them never costs a program. -/
def checkWithTypes (source : String) : Except Error (Lowering × InferenceResult × TypeTree) :=
  let check (generalise : Bool) : Except Error (Lowering × InferenceResult × TypeTree) := do
    let (lowering, result, types) ← elaborate source generalise
    unless lowering.uncovered.isEmpty do throw lowering.notExhaustive
    let _ ← (checkAffine lowering.sig lowering.usages result.elaboration).mapError
      lowering.affineError
    pure (lowering, result, types)
  match check true with
  | .ok result => .ok result
  | .error error => match check false with
    | .ok result => .ok result
    | .error _ => .error error

/-- `checkWithTypes` without the types of the nodes. -/
def check (source : String) : Except Error (Lowering × InferenceResult) := do
  let (lowering, result, _) ← checkWithTypes source
  pure (lowering, result)

/-- What running a program gives. -/
structure RunResult where
  lowering : Lowering
  /-- `none` if fuel ran out. -/
  value : Option Elab
  ty : SemTy
  /-- The database when evaluation stopped. -/
  store : DbStore SemTy

/-- Check a program and run it for at most `fuel` steps, in the core's
`evaluate`, or `evaluateProgram` for one with a db, which starts with no rows.
Both prove what they return: a value, or a term that can still step. -/
def run (source : String) (fuel : Nat := 100000) : Except Error RunResult := do
  let (lowering, _) ← checkWithTypes source
  let located : EvalError → Error
    | .rejected error => lowering.inferError error
    | .notExhaustive => lowering.notExhaustive
    | .notAffine error => lowering.affineError error
    | .noDb => .noDb
  if lowering.hasDb then
    let ⟨result, outcome⟩ ← (evaluateProgram lowering.sig lowering.term fuel).mapError located
    if outcome.value?.any (!Eval.isValue ·) then throw .stuck
    pure { lowering, value := outcome.value?, ty := result.ty, store := outcome.store }
  else
    let ⟨result, outcome⟩ ← (evaluate lowering.sig lowering.term fuel).mapError located
    pure { lowering, value := outcome.value?, ty := result.ty, store := outcome.store }

/-! ## Printing -/

def parens (cond : Bool) (text : String) : String := if cond then s!"({text})" else text

mutual
/-- A type, at precedence `prec` (0: anywhere, 1: function position or arrow
domain, 2: argument). -/
def showTy (globals : Globals) (var : V → String) (rigid : Nat → String) :
    Nat → EPL.Ty V → String
  | _, .prim .int => "Int"
  | _, .prim .char => "Char"
  | _, .prim .unit => "Unit"
  | prec, .arrow domain mode effect codomain =>
      -- A mode not decided yet prints as borrowed: unless something decides
      -- it, it will be. A mode variable `m` prints as `!m `: owned if `m` is.
      let own := match mode with
        | .own => "!"
        | .rigid level => s!"!{rigid level} "
        | .bvar index => s!"!#{index} "
        | .borrow | .var _ => ""
      parens (prec ≥ 1)
        s!"{own}{showTy globals var rigid 1 domain} {showArrow globals var rigid effect} \
          {showTy globals var rigid 0 codomain}"
  -- `pairType`, written out: a pattern needs the literal.
  | _, .app (.app (.con 5) fst) snd =>
      s!"({showTy globals var rigid 0 fst}, {showTy globals var rigid 0 snd})"
  | prec, .app function argument =>
      parens (prec ≥ 2)
        s!"{showTy globals var rigid 1 function} {showTy globals var rigid 2 argument}"
  | _, .con id => globals.typeName id
  | _, .bvar index => s!"#{index}"
  | _, .rigid level => rigid level
  | _, .var v => var v

/-- An arrow with effect `effect`: `->` if it is pure, `->{e}` otherwise. An
effect not inferred yet prints as `->` too: unless something decides it, it
will be pure. -/
def showArrow (globals : Globals) (var : V → String) (rigid : Nat → String) :
    EPL.Eff V → String
  | .pure => "->"
  | .reads version => s!"->\{{showTy globals var rigid 0 version}}"
  | .bvar index => s!"->\{#{index}}"
  -- Nothing constrains it (see `FoundSignature.effects`).
  | .rigid level => if (rigid level).startsWith "_" then "->" else s!"->\{{rigid level}}"
  | .var _ => "->"
end

/-- The name of rigid level `level` among `tyVars`. -/
def rigidName (tyVars : List (String × Nat)) (level : Nat) : String :=
  ((tyVars.find? (·.2 == level)).map (·.1)).getD s!"'{level}"

def showSemTy (globals : Globals) (ty : SemTy) (tyVars : List (String × Nat) := []) : String :=
  showTy globals Empty.elim (rigidName tyVars) 0 ty

/-- The program's type. -/
def Lowering.showProgramTy (lowering : Lowering) (ty : SemTy) : String :=
  showSemTy lowering.globals ty lowering.rootTyVars

def showInfTy (globals : Globals) (tyVars : List (String × Nat)) (ty : InfTy) : String :=
  showTy globals (fun id => s!"?{id}") (rigidName tyVars) 0 ty

/-- An effect: `pure`, a version, or an effect variable. -/
def showInfEff (globals : Globals) (tyVars : List (String × Nat)) : InfEff → String
  | .pure => "pure"
  | .reads version => showInfTy globals tyVars version
  | .bvar index => s!"#{index}"
  | .rigid level => rigidName tyVars level
  | .var id => s!"?{id}"

/-- What a function of this mode does with its argument. -/
def showInfMode : InfMode → String
  | .borrow => "borrows its argument"
  | .own => "owns its argument (`!`)"
  | .rigid level => s!"takes its argument at mode variable `'{level}`"
  | .bvar index => s!"takes its argument at mode variable `#{index}`"
  | .var id => s!"takes its argument in an unknown mode `?{id}`"

/-- A printed value, with what printing it inside another value needs. -/
inductive Shown where
  | atom (text : String)
  /-- An application, parenthesized as an argument. -/
  | compound (text : String)
  | char (value : Char)
  /-- A complete list. -/
  | list (items : List String)
  /-- A complete nonempty list of characters. -/
  | string (value : String)

def Shown.text : Shown → String
  | .atom text | .compound text => text
  | .char value => toString (repr value)
  | .list items => "[" ++ ", ".intercalate items ++ "]"
  | .string value => toString (repr value)

def Shown.arg : Shown → String
  | .compound text => s!"({text})"
  | shown => shown.text

/-- The number of arguments that make a db operator a draft. -/
def draftArity (globals : Globals) : DbOp → Option Nat
  | .assign .. | .andThen => some 2
  | .insert entity => some (((globals.types[entity]?).bind (·.columns)).getD []).length
  | .field .. | .id _ | .fold _ | .persist => none

/-- Print the head of an application spine applied to `args`. Partial
applications and functions print as `<function>`, and a row as its entity type
and id. -/
def showValueAux (globals : Globals) : Elab → List Shown → Shown
  | .app function argument _ _, args =>
      showValueAux globals function (showValueAux globals argument [] :: args)
  | .ctor ref, args =>
      let arity := ((globals.types[ref.type]?).bind (·.ctors[ref.index]?) |>.map (·.2)).getD 0
      if args.length ≠ arity then .atom "<function>"
      else if ref = nilRef then .list []
      else if ref = consRef then
        match args with
        | [.char char, .list []] => .string (String.singleton char)
        | [.char char, .string rest] => .string (String.singleton char ++ rest)
        | [head, .list items] => .list (head.text :: items)
        | [head, .string rest] => .list (head.text :: rest.toList.map fun char => toString (repr char))
        | _ => .compound (" :: ".intercalate (args.map Shown.arg))
      else if ref = pairRef then .atom ("(" ++ ", ".intercalate (args.map Shown.text) ++ ")")
      else if args.isEmpty then .atom (globals.ctorName ref)
      else .compound (" ".intercalate (globals.ctorName ref :: args.map Shown.arg))
  | .lit (.int value), [] => .atom (toString value)
  | .lit (.char value), [] => .char value
  | .lit .unit, [] => .atom "()"
  | .versioned (.entity entity row _), [] => .atom s!"{globals.typeName entity}#{row}"
  | .versioned (.db _), [] => .atom "<db>"
  | .primOp (.db op), args =>
      .atom (if draftArity globals op = some args.length then "<draft>" else "<function>")
  | _, _ => .atom "<function>"

def showValue (globals : Globals) (value : Elab) : String :=
  (showValueAux globals value []).text

/-- The rows of every table, as `Person#0 { name = "Ann", age = 30 }`. -/
def showTables (globals : Globals) (store : DbStore SemTy) : List String :=
  globals.types.zipIdx.flatMap fun (info, id) =>
    match info.columns with
    | none => []
    | some columns => ((store.rows[id]?).getD []).zipIdx.map fun (row, index) =>
        let values := (columns.zip row).map fun (column, value) =>
          s!"{column} = {showValue globals value}"
        s!"{info.name}#{index} \{ {", ".intercalate values} }"

/-! ## Symbols

Editor tools learn types from the lowering's `Origin` tree and inference's
`TypeTree`, which both have a node per core node: a node's type is the one at
the same path. A binder's type comes from its node's (see `BinderTy`), and a
name the source defines has its binder's type. -/

/-- A span of the source with its type, for hover and go-to-definition. -/
structure Symbol where
  name : String
  /-- `"val"` for a value, `"ctor"` for a constructor, `"op"` for an infix
  operator, `"type"` for a type, `"param"` for a type variable, `"expr"` for an
  expression. -/
  kind : String
  /-- The type; a type's declaration; for a type variable, what binds it. -/
  ty : String
  span : Span
  /-- Where a definition can be used; a use's own span. -/
  scope : Span
  /-- A definition, rather than a use or an expression. -/
  isDef : Bool
  doc : Option String := none
  /-- A constructor's type declaration. -/
  declaration : Option String := none
  /-- The binder id a value use refers to (see `OriginInfo.useBinder`). -/
  binder : Option Nat := none
  deriving Repr, Inhabited

def _root_.EPL.TypeTree.ty : TypeTree → InfTy
  | .node ty _ => ty

def _root_.EPL.TypeTree.children : TypeTree → List TypeTree
  | .node _ children => children

/-- What a node says about the program: a binder's type, or a symbol. -/
inductive NodeFact where
  | binder (id : Nat) (ty : InfTy) (tyVars : List (String × Nat))
  | symbol (symbol : Symbol)

/-- The type of the variable a binder node binds, given the node's type and
its children's. -/
def BinderTy.of (types : TypeTree) : BinderTy → Option InfTy
  | .domain => match types.ty with
      | .arrow param _ _ _ => some param
      | _ => none
  | .rhs => types.children.head?.map TypeTree.ty
  | .self => some types.ty

mutual
/-- The facts of the nodes of `origin`, whose types are `types`, added to
`facts`; `none` if the two trees differ in shape. -/
def nodeFacts (globals : Globals) (facts : Array NodeFact) :
    Origin → TypeTree → Option (Array NodeFact)
  | .node span tyVars children info, types => do
      let shown := showInfTy globals tyVars types.ty
      let facts := match info.binder.bind fun (id, how) => (how.of types).map (id, ·) with
        | some (id, ty) => facts.push (.binder id ty tyVars)
        | none => facts
      let facts := match info.use with
        | some (name, kind) =>
            facts.push (.symbol { name, kind, ty := shown, span, scope := span, isDef := false,
                                  binder := info.useBinder })
        | none => facts
      let facts := match info.expr with
        | some span => facts.push (.symbol { name := "expression", kind := "expr", ty := shown,
                                             span, scope := span, isDef := false })
        | none => facts
      nodeFactsList globals facts children types.children

def nodeFactsList (globals : Globals) (facts : Array NodeFact) :
    List Origin → List TypeTree → Option (Array NodeFact)
  | [], [] => some facts
  | origin :: origins, types :: rest => do
      nodeFactsList globals (← nodeFacts globals facts origin types) origins rest
  | _, _ => none
end

/-- `{a b} ` for a polymorphic let's type variables. -/
def tyParamsPrefix : List String → String
  | [] => ""
  | names => "{" ++ " ".intercalate names ++ "} "

mutual
/-- A type as written, at precedence `prec` (as for `showTy`). -/
def Ty.render : Nat → Ty → String
  | _, .hole _ => "_"
  | _, .namedHole _ name => s!"?{name}"
  | _, .var _ name => name
  | _, .unit _ => "Unit"
  | _, .pair _ fst snd => s!"({fst.render 0}, {snd.render 0})"
  | prec, .arrow _ own domain effect codomain =>
      parens (prec ≥ 1)
        s!"{if own then "!" else ""}{domain.render 1} {effect.render} {codomain.render 0}"
  | _, .con _ name [] => name
  | prec, .con _ name args => parens (prec ≥ 2) (" ".intercalate (name :: Ty.renderArgs args))

def Effect.render : Effect → String
  | .unwritten => "->"
  | .pure => "->{}"
  | .reads version => s!"->\{{version.render 0}}"

def Ty.renderArgs : List Ty → List String
  | [] => []
  | ty :: rest => ty.render 2 :: Ty.renderArgs rest
end

/-- `{s t}`, if the constructor has type variables of its own. -/
def CtorDecl.existentialsText (ctor : CtorDecl) : List String :=
  if ctor.existentials.isEmpty then [] else ["{" ++ " ".intercalate ctor.existentials ++ "}"]

/-- `type Maybe a =` and a line `  | C fields` per constructor. -/
def DataDecl.declaration (decl : DataDecl) : String :=
  if decl.ctors.isEmpty then s!"type {" ".intercalate (decl.name :: decl.params)}  -- built in" else
  "\n".intercalate (s!"type {" ".intercalate (decl.name :: decl.params)} =" ::
    decl.ctors.map fun ctor =>
      "  | " ++ " ".intercalate (ctor.name :: ctor.existentialsText ++ ctor.fields.map (·.render 2)))

/-- A constructor's type: `{a} a -> Maybe a`; its own type variables come after
the data type's parameters, as in `{a s} s -> (s -> a) -> Pack a`. -/
def DataDecl.ctorTy (decl : DataDecl) (ctor : CtorDecl) : String :=
  let result := " ".intercalate (decl.name :: decl.params)
  tyParamsPrefix (decl.params ++ ctor.existentials) ++
    " -> ".intercalate (ctor.fields.map (·.render 1) ++ [result])

/-- `entity Person {` and a line `  name : String,` per column. -/
def EntityDecl.declaration (entity : EntityDecl) : String :=
  "\n".intercalate (s!"entity {entity.name} \{" ::
    entity.columns.map (fun (name, _, ty) => s!"  {name} : {ty.render 0},") ++ ["}"])

/-- What hover shows for a type: its declaration. -/
def Lowering.typeInfo (lowering : Lowering) (name : String) : String × Option String :=
  if (primOf name).isSome then (s!"type {name}  -- built in", none)
  else match lowering.decls.find? (·.name == name) with
    | some decl => (decl.declaration, lowering.docs.lookup decl.nameSpan.start)
    | none => match lowering.entities.find? (·.name == name) with
      | some entity => (entity.declaration, lowering.docs.lookup entity.nameSpan.start)
      | none => (name, none)

/-- A constructor's declaring type and declaration. -/
def Lowering.ctorDecl? (lowering : Lowering) (name : String) : Option (DataDecl × CtorDecl) :=
  lowering.decls.findSome? fun decl => (decl.ctors.find? (·.name == name)).map (decl, ·)

/-- Top-level names can be used anywhere. -/
def everywhere : Span := ⟨⟨1, 1⟩, ⟨1000000000, 1⟩⟩

mutual
/-- The type names and type variables in a type that the declaration `owner`
mentions. -/
def tyUses (lowering : Lowering) (owner : String) : Ty → List Symbol
  | .hole _ | .namedHole _ _ | .unit _ => []
  | .var span name =>
      [{ name, kind := "param", ty := s!"type variable (of {owner})", span, scope := span,
         isDef := false }]
  | .con span name args =>
      let (ty, doc) := lowering.typeInfo name
      let span := nameSpanAt span name
      { name, kind := "type", ty, span, scope := span, isDef := false, doc } ::
        tyUsesList lowering owner args
  | .pair _ fst snd => tyUses lowering owner fst ++ tyUses lowering owner snd
  | .arrow _ _ domain effect codomain =>
      tyUses lowering owner domain ++ effectUses lowering owner effect ++
        tyUses lowering owner codomain

def effectUses (lowering : Lowering) (owner : String) : Effect → List Symbol
  | .unwritten | .pure => []
  | .reads version => tyUses lowering owner version

def tyUsesList (lowering : Lowering) (owner : String) : List Ty → List Symbol
  | [] => []
  | ty :: rest => tyUses lowering owner ty ++ tyUsesList lowering owner rest
end

/-- The symbols of the program's entity declarations. -/
def Lowering.entitySymbols (lowering : Lowering) : List Symbol :=
  lowering.entities.flatMap fun entity =>
    let (declaration, doc) := lowering.typeInfo entity.name
    { name := entity.name, kind := "type", ty := declaration, span := entity.nameSpan,
      scope := everywhere, isDef := true, doc } ::
    entity.columns.flatMap fun (name, span, ty) =>
      { name, kind := "op", ty := ty.render 0, span, scope := span, isDef := true,
        doc := lowering.docs.lookup span.start } :: tyUses lowering entity.name ty

/-- The symbols of the program's data declarations. -/
def Lowering.declSymbols (lowering : Lowering) : List Symbol :=
  (lowering.decls.drop preludeDecls.length).flatMap fun decl =>
    let (declaration, doc) := lowering.typeInfo decl.name
    { name := decl.name, kind := "type", ty := declaration, span := decl.nameSpan,
      scope := everywhere, isDef := true, doc } ::
    (decl.params.zip decl.paramSpans).map (fun (name, span) =>
      { name, kind := "param", ty := s!"type variable (of {decl.name})", span,
        scope := decl.span, isDef := true }) ++
    decl.ctors.flatMap fun ctor =>
      let span := nameSpanAt ctor.span ctor.name
      { name := ctor.name, kind := "ctor", ty := decl.ctorTy ctor, span, scope := everywhere,
        isDef := true, doc := lowering.docs.lookup span.start, declaration } ::
      (ctor.existentials.zip ctor.existentialSpans).map (fun (name, span) =>
        { name, kind := "param", ty := s!"type variable (of {ctor.name})", span,
          scope := ctor.span, isDef := true }) ++
      tyUsesList lowering decl.name ctor.fields

/-- The symbol of a type, type variable or constructor in a pattern. -/
def Lowering.occurrenceSymbol (lowering : Lowering) (occurrence : Occurrence) : Symbol :=
  let base : Symbol :=
    { name := occurrence.name, kind := "type", ty := "", span := occurrence.span,
      scope := occurrence.scope, isDef := occurrence.isDef }
  match occurrence.kind with
  | .type =>
      let (ty, doc) := lowering.typeInfo occurrence.name
      { base with ty, doc }
  | .ctor => { base with kind := "ctor" }
  | .tyVar owner => { base with kind := "param", ty := s!"type variable (of {owner})" }
  | .op ctor =>
      { base with kind := "op", ty := ((lowering.ctorDecl? ctor).map fun (decl, ctor) =>
                                        decl.ctorTy ctor).getD "" }

/-- Fill in a constructor's declaration and doc, and its type if missing. -/
def Lowering.withCtorInfo (lowering : Lowering) (symbol : Symbol) : Symbol :=
  match lowering.ctorDecl? symbol.name with
  | some (decl, ctor) =>
      { symbol with
        ty := if symbol.ty.isEmpty then decl.ctorTy ctor else symbol.ty
        declaration := some decl.declaration
        doc := lowering.docs.lookup (nameSpanAt ctor.span ctor.name).start }
  | none => symbol

/-- The symbols of a checked program: each name it defines or uses, with its
type and doc, and each expression. Arm bodies that the match compiler copies
yield the same symbol more than once; only the first is kept. Without values
or expressions if the trees differ in shape, which is not expected. -/
def Lowering.symbols (lowering : Lowering) (types : TypeTree) : Array Symbol := Id.run do
  let facts := (nodeFacts lowering.globals #[] lowering.origin types).getD #[]
  let binders : Std.HashMap Nat (InfTy × List (String × Nat)) :=
    facts.foldl (init := {}) fun binders fact => match fact with
      | .binder id ty tyVars => binders.insert id (ty, tyVars)
      | .symbol _ => binders
  let docOf (binder : Nat) : Option String :=
    (lowering.names.find? (·.binder == binder)).bind fun name =>
      lowering.docs.lookup name.span.start
  let defs := lowering.names.filterMap fun name =>
    (binders.get? name.binder).map fun (ty, tyVars) => ({
      name := name.name, kind := "val",
      ty := tyParamsPrefix name.tyParams ++ showInfTy lowering.globals (name.tyVars ++ tyVars) ty,
      span := name.span, scope := name.scope, isDef := true,
      doc := lowering.docs.lookup name.span.start } : Symbol)
  let uses := facts.filterMap fun
    | .symbol symbol => some { symbol with doc := symbol.binder.bind docOf }
    | .binder .. => none
  let others := lowering.declSymbols ++ lowering.entitySymbols ++ lowering.occurrences.map lowering.occurrenceSymbol
  let all := (defs.toArray ++ uses ++ others.toArray).map fun symbol =>
    if symbol.kind == "ctor" then lowering.withCtorInfo symbol else symbol
  let mut seen : Std.HashSet (String × String × Nat × Nat × Nat × Nat × Bool) := {}
  let mut symbols := #[]
  for symbol in all do
    let key := (symbol.kind, symbol.name, symbol.span.start.line, symbol.span.start.col,
      symbol.span.stop.line, symbol.span.stop.col, symbol.isDef)
    unless seen.contains key do
      seen := seen.insert key
      symbols := symbols.push symbol
  return symbols

/-- The top-level bindings and their types, in source order. -/
def Lowering.bindingTypes (lowering : Lowering) (symbols : Array Symbol) :
    List (String × String) :=
  let before (a b : NameInfo) : Bool :=
    a.span.start.line < b.span.start.line ||
      (a.span.start.line == b.span.start.line && a.span.start.col < b.span.start.col)
  let topLevel := (lowering.names.filter (·.topLevel)).mergeSort before
  topLevel.filterMap fun name =>
    (symbols.find? fun symbol => symbol.isDef && symbol.span == name.span).map fun symbol =>
      (name.name, symbol.ty)

/-! ## Error messages -/

def Keyword.describe : Keyword → String
  | .let => "let" | .in => "in" | .match => "match" | .with => "with"
  | .if => "if" | .then => "then" | .else => "else" | .type => "type" | .entity => "entity"

def Punct.describe : Punct → String
  | .lparen => "(" | .rparen => ")" | .lbrace => "{" | .rbrace => "}"
  | .lbrack => "[" | .rbrack => "]" | .comma => "," | .colon => ":"
  | .eq => "=" | .pipe => "|" | .arrow => "->" | .backslash => "\\"
  | .underscore => "_" | .dot => "." | .bang => "!" | .assign => ":="

def quote [Repr α] (value : α) : String := toString (repr value)

def Token.describe : Token → String
  | .ident name _ => s!"`{name}`"
  | .namedHole name => s!"`?{name}`"
  | .keyword kw => s!"`{kw.describe}`"
  | .int value => s!"`{value}`"
  | .char value => s!"`{quote value}`"
  | .string value => s!"`{quote value}`"
  | .op o => s!"`{o.describe}`"
  | .punct p => s!"`{p.describe}`"

def Expected.describe : Expected → String
  | .token tok => tok.describe
  | .expression => "an expression"
  | .pattern => "a pattern"
  | .type => "a type"
  | .parameter => "a parameter"
  | .typeName => "a type name"
  | .constructorName => "a constructor name"
  | .typeParameter => "a type parameter"
  | .entityName => "an entity name"
  | .columnName => "a column name"
  | .method => "a query, such as `all` or `filter`"
  | .endOfInput => "the end of the input"

def LexErrorReason.describe : LexErrorReason → String
  | .tab => "tabs are not allowed"
  | .unexpectedChar char => s!"unexpected character {quote char}"
  | .unterminatedComment => "unterminated block comment"
  | .unterminatedChar => "unterminated character literal"
  | .unterminatedString => "unterminated string literal"
  | .badEscape => "unknown escape sequence"

def ParseErrorReason.describe : ParseErrorReason → String
  | .expected what (some found) => s!"expected {what.describe}, found {found.describe}"
  | .expected what none => s!"expected {what.describe}, found the end of the input"
  | .infixChain => "operators do not chain: add parentheses"
  | .assignTarget => "only a column can be changed: write `row.column := value`"
  | .offside col => s!"this must be indented past column {col}"
  | .tooDeep => "the program is nested too deeply"

def LowerErrorReason.describe : LowerErrorReason → String
  | .unboundVariable name => s!"unbound variable `{name}`"
  | .unknownConstructor name => s!"unknown constructor `{name}`"
  | .unknownType name => s!"unknown type `{name}`"
  | .unboundTypeVariable name => s!"type variable `{name}` is not in scope"
  | .typeArity name expected actual =>
      s!"`{name}` takes {expected} type argument(s), but is given {actual}"
  | .patternArity name expected actual =>
      s!"`{name}` has {expected} field(s), but the pattern has {actual}"
  | .foreignPattern ctor type => s!"`{ctor}` is not a constructor of `{type}`"
  | .unknownEntity name => s!"`{name}` is not an entity type"
  | .unknownColumn column none => s!"no entity has a column `{column}`"
  | .unknownColumn column (some entity) => s!"`{entity}` has no column `{column}`"
  | .ambiguousColumn column entities =>
      s!"several entities have `{column}` ({", ".intercalate entities}), and the type of this row \
        is not known here; annotate it, e.g. `(row : {entities.headD ""} _)`"
  | .missingColumns entity columns =>
      s!"this `{entity}` has no value for {", ".intercalate (columns.map fun name => s!"`{name}`")}"
  | .duplicateColumn column => s!"column `{column}` is given twice"
  | .reservedColumn => "every row has an `id` already, which cannot be declared or changed"
  | .affineColumn column => s!"column `{column}` cannot hold a db"
  | .functionColumn column => s!"column `{column}` cannot hold a function"
  | .unstorableColumn column =>
      s!"column `{column}` cannot be stored: values of its type can hold a function, a draft or a \
        value of a hidden type"
  | .dbFieldNotLast ctor =>
      s!"this field holds a db, so it must be the last field of `{ctor}`: otherwise `{ctor}` with \
        only this field would be a function that holds a db, and functions may be called twice"
  | .unknownQuery name =>
      s!"unknown query `{name}`: there are `fold`, `all`, `count`, `filter` and `map`"
  | .holeInDeclaration => "data declarations cannot have type holes"
  | .duplicateType name => s!"type `{name}` is already declared"
  | .duplicateConstructor name => s!"constructor `{name}` is already declared"
  | .duplicateTypeParameter name => s!"type parameter `{name}` is bound twice"
  | .duplicatePatternVariable name => s!"`{name}` is bound twice in this pattern"
  | .ctorTyVarArity name 0 _ => s!"`{name}` has no type variables of its own to name"
  | .ctorTyVarArity name expected actual =>
      s!"`{name}` has {expected} type variable(s) of its own, but the pattern names {actual}"
  | .duplicatePatternTypeVariable name => s!"type variable `{name}` is bound twice in this pattern"
  | .duplicateBinding name => s!"`{name}` is defined twice"
  | .mutualRecursion names =>
      s!"mutual recursion is not supported: {", ".intercalate names}"
  | .recursivePattern names =>
      s!"a pattern binding cannot be recursive: {", ".intercalate names}"
  | .redundantArm => "this arm is unreachable"
  | .tooDeep => "the program is nested too deeply"

/-- A hole's name as written: fresh names stand for `_`. -/
def holeName (name : String) : String :=
  if name.startsWith "_" then "_" else s!"?{name}"

def _root_.EPL.UnifyError.describe (showTy : InfTy → String) (showEff : InfEff → String) :
    UnifyError → String
  | .clash left right => s!"`{showTy left}` is not `{showTy right}`"
  | .occurs id ty => s!"`?{id}` would be the infinite type `{showTy ty}`"
  | .escape id ty => s!"`?{id}` cannot be `{showTy ty}`: a type variable would escape its scope"
  | .effectClash left right => s!"`{showEff left}` is not `{showEff right}`"
  | .modeClash left right =>
      s!"one function {showInfMode left}, the other {showInfMode right}"
  | .effectOccurs id effect => s!"`?{id}` would be the infinite effect `{showEff effect}`"
  | .effectEscape id effect =>
      s!"`?{id}` cannot be `{showEff effect}`: a variable would escape its scope"
  | .modeEscape id _ =>
      s!"the mode `?{id}` cannot be a mode variable of an inner definition: it would escape its scope"
  | .outOfFuel => "unification ran out of fuel"

def _root_.EPL.InferErrorReason.describe (showTy : InfTy → String) (showEff : InfEff → String) :
    InferErrorReason → String
  | .unboundVar => "unbound variable"
  | .unknownCtor => "unknown constructor"
  | .noBool => "comparisons need `Bool`"
  | .unknownDbOp => "this database operation needs `Db`, and an entity type that has the column"
  | .elaborationOnly => "a source program cannot contain notes or versioned values"
  | .readWithoutDb effect =>
      s!"this reads `{showEff effect}`, but there is no db for it here"
  | .readInRecursion effect =>
      s!"this reads `{showEff effect}` while a recursive definition is being worked out, so every \
        recursive use would read again, even after a write; read inside a function, or before the \
        definition"
  | .effectMismatch expected actual _ =>
      s!"this reads `{showEff actual}` through a db from outside the function, \
        but the function already reads `{showEff expected}`; a function reads at most one version"
  | .cannotLend ty =>
      s!"this function borrows its argument, but `{showTy ty}` is not a db variable, \
        so it cannot be lent (mark the parameter `!` to take it)"
  | .ambiguousRead => "which db this reads through is not determined; annotate the version"
  | .undeterminedOwned ty =>
      s!"nothing determines what `{showTy ty}` is here, so whether it is a db that may only be used \
        once is not known; annotate it"
  | .affineInstantiation ty =>
      s!"a type variable cannot be `{showTy ty}`: values of that type may only be used once"
  | .givesOuter ty =>
      s!"this function may take its argument (it has `!` or a mode variable), but this \
        `{showTy ty}` comes from outside the enclosing function, which may be called more than \
        once, so it can only be lent"
  | .cannotPassAtMode ty =>
      s!"this function takes its argument at a mode variable, so the argument may only be lent, \
        but this `{showTy ty}` is not a db variable of the enclosing function"
  | .unwrittenOwn ty =>
      s!"this function must take its `{showTy ty}` (`!`), since it is used where a function \
        that takes its argument is expected; mark the parameter `!`"
  | .ownNotAffine domain _ =>
      s!"only a db can be taken with `!` or at a mode variable; `{showTy domain}` can be copied"
  | .affineFix ty =>
      s!"a recursive definition cannot be a `{showTy ty}`: values of that type may only be used once"
  | .confusedBinder => "this annotation uses a type variable as an effect, or an effect as a type"
  | .illScopedAnnotation => "this annotation mentions a type variable that is not in scope"
  | .emptyMatch => "a match needs an arm"
  | .unknownType => "unknown type in a pattern"
  | .foreignPattern => "this pattern's type differs from the others'"
  | .patternArity => "this pattern binds a different number of variables than its constructor has fields"
  | .mismatch expected actual (.clash left right) =>
      -- The cause only adds something if it is about parts of the types.
      if left = actual ∧ right = expected then
        s!"type mismatch: expected `{showTy expected}`, found `{showTy actual}`"
      else
        s!"type mismatch: expected `{showTy expected}`, found `{showTy actual}` \
          ({(UnifyError.clash left right).describe showTy showEff})"
  | .mismatch expected actual cause =>
      s!"type mismatch: expected `{showTy expected}`, found `{showTy actual}` \
        ({cause.describe showTy showEff})"
  | .ambiguousSignature holes _ _ =>
      s!"the definition does not determine {", ".intercalate (holes.map holeName)} in its signature"
  | .undeterminedType ty => s!"the program's type `{showTy ty}` is not determined"
  | .undeterminedAnnotation ty => s!"this binder's type `{showTy ty}` is not determined"

def Error.span : Error → Option Span
  | .lex error => some ⟨error.pos, error.pos⟩
  | .parse error => some error.span
  | .lower error => some error.span
  | .infer _ span .. | .notAFunction _ span .. => some span
  | .notExhaustive span _ => some span
  | .notExhaustiveUnlocated => none
  | .misplacedDoc span => some span
  | .notAffine span _ => some span
  | .noColumn _ span .. => some span
  | .noDb | .stuck => none

def _root_.EPL.AffineErrorReason.describe : AffineErrorReason → String
  | .consumedTwice => "this db has already been used up (given to a function that takes it)"
  | .consumeBorrowed =>
      "this function only borrows this db, so it cannot give it away \
        (mark the parameter `!` to take it)"
  | .consumeAtMode =>
      "this function may only have been lent this db (it takes it at a mode variable), \
        so it cannot give it away"
  | .passBorrowed =>
      "this function only borrows this db, but passes it to a function that may take it \
        (mark the parameter `!` to take it)"
  | .passAtOtherMode =>
      "this db is passed at a different mode variable than the one it was taken at"
  | .lendConsumed => "this db is lent here, but it has already been used up"
  | .readConsumed => "this reads through a db that has already been used up by now; read it before the write"
  | .malformed => "this elaboration is malformed (not expected to happen)"

/-- The type mentions rows, or anything else, of some version. -/
def mentionsVersion (globals : Globals) : EPL.Ty V → Bool
  | .app function argument => mentionsVersion globals function || mentionsVersion globals argument
  | .arrow domain _ _ codomain => mentionsVersion globals domain || mentionsVersion globals codomain
  -- An entity type, `Db` or `Draft`: each is always applied to its version.
  | .con id => id == 1 || id == 3 || (globals.types[id]?).any (·.columns.isSome)
  | _ => false

def Error.message : Error → String
  | .lex error => error.reason.describe
  | .parse error => error.reason.describe
  | .lower error => error.reason.describe
  | .infer globals _ tyVars error =>
      let text := error.reason.describe (showInfTy globals tyVars) (showInfEff globals tyVars)
      match error.reason with
      | .mismatch _ _ (.escape _ ty) =>
          if mentionsVersion globals ty then
            s!"this result has type `{showInfTy globals tyVars ty}`, but the version in it only \
              exists where its db was opened, so rows cannot be returned from there; return their \
              columns instead"
          else text
      | _ => text
  | .notAFunction globals _ tyVars ty =>
      s!"this is applied to an argument, but its type `{showInfTy globals tyVars ty}` \
        is not a function type"
  | .notExhaustive _ ctor => s!"this match does not cover the case `{ctor}`"
  | .notExhaustiveUnlocated => "a match does not cover every case"
  | .misplacedDoc _ => "a doc comment must come before a `let`, a `type`, an `entity`, a constructor or a column"
  | .noColumn globals _ tyVars ty column =>
      s!"a `{showInfTy globals tyVars ty}` has no column `{column}`"
  | .noDb => "the program has a db, but its signature does not declare `Db`: this is a bug in EPL"
  | .stuck => "evaluation got stuck: this is a bug in EPL"
  | .notAffine _ reason => reason.describe

/-- `line:col: message` -/
def Error.render (error : Error) : String :=
  match error.span with
  | some span => s!"{span.start.line}:{span.start.col}: {error.message}"
  | none => error.message

/-- `value : type`, `<running> : type` if fuel ran out, or the error. -/
def runToString (source : String) (fuel : Nat := 100000) : String :=
  match run source fuel with
  | .ok { lowering, value, ty, .. } =>
      let value := (value.map (showValue lowering.globals)).getD "<running>"
      s!"{value} : {lowering.showProgramTy ty}"
  | .error error => error.render

/-- The program's type, or the error. -/
def checkToString (source : String) : String :=
  match check source with
  | .ok (lowering, result) => lowering.showProgramTy result.ty
  | .error error => error.render

end EPL.Surface
