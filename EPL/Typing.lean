import EPL.Syntax

/-!
# Declarative typing

`TypingWith sig Det k ctx locals eff src elab ty`: at rigid depth `k`, in
`ctx`, source `src` has type `ty`, evaluating it reads `eff`, and `elab` is
`src` with every implicit type filled in (lambda parameter types, `fix` types,
`let` types, and explicit lets' completed schemes, recorded at the let's own
rigid depth, i.e. in `PolyAnn` form) and the notes on applications written
(`Expr.app`). See `TypingWith` for `locals` and `eff`.

The relation is parametric in a side condition `Det` on explicit lets, which
gives two instances from one set of rules:

* `Typing := TypingWith sig (no condition)`;
* `Elaborates := TypingWith sig (Determined sig)`, where `Determined` says a
  polymorphic signature's holes are fixed by its definition and context alone.

(`Determined` must mention `Typing` negatively, so it cannot be one more
premise of a single inductive definition.)

There are no scoping premises on contexts or source annotations: theorems
assume `ctx.WF k` and `eff.WF k`, and a source annotation with an
out-of-scope variable matches no well-formed type.
-/

namespace EPL

/-- The type of a literal. -/
def PrimLit.ty : PrimLit → Ty V
  | .unit => .prim .unit
  | .int _ => .prim .int
  | .char _ => .prim .char

/-! ## Built-in declarations

A few declarations are fixed by convention, at fixed positions of the
signature: `Bool` at 0, and for programs that use a database, `Db` at 1,
`AnyDb` at 2 and `Draft` at 3. Operators that need them are typed only in
signatures that follow the convention. -/

/-- By convention, declaration 0 of a signature is `Bool`, with constructors
`True | False` in that order. -/
def boolDecl : DataDecl := ⟨0, [.plain [], .plain []], false⟩

/-- The type `Bool`: declaration 0, by convention (see `boolDecl`). -/
def Ty.bool : Ty V := .con 0

/-- The signature follows the `Bool` convention: declaration 0 is `boolDecl`. -/
def Signature.HasBool (sig : Signature) : Prop := sig[0]? = some (.data boolDecl)

/-- `Signature.HasBool` is decidable. -/
instance (sig : Signature) : Decidable sig.HasBool := by
  unfold Signature.HasBool; exact inferInstance

/-- `Db v`, by convention declaration 1: affine, one parameter (the
version), no constructors, so only evaluation makes one. -/
def dbDecl : DataDecl := ⟨1, [], true⟩

/-- The type `Db version` (see `dbDecl`). -/
def Ty.db (version : Ty V) : Ty V := .app (.con 1) version

/-- `AnyDb = MkAnyDb {w} (Db w)`, by convention declaration 2: what a write
returns, a db at a fresh version. Affine, since its field is. -/
def anyDbDecl : DataDecl := ⟨0, [⟨1, [Ty.db (.bvar 0)]⟩], true⟩

/-- The type `AnyDb` (see `anyDbDecl`). -/
def Ty.anyDb : Ty V := .con 2

/-- `Draft v`, by convention declaration 3: changes to the db at version `v`,
not yet persisted (see `DbOp`). Not affine (a draft can be persisted, or
extended, more than once), and no constructors: only the db operations make
one. -/
def draftDecl : DataDecl := ⟨1, [], false⟩

/-- The type `Draft version` (see `draftDecl`). -/
def Ty.draft (version : Ty V) : Ty V := .app (.con 3) version

/-- The signature follows the db convention: declarations 1, 2 and 3 are
`dbDecl`, `anyDbDecl` and `draftDecl`. -/
def Signature.HasDb (sig : Signature) : Prop :=
  sig[1]? = some (.data dbDecl) ∧ sig[2]? = some (.data anyDbDecl) ∧
    sig[3]? = some (.data draftDecl)

/-- `Signature.HasDb` is decidable. -/
instance (sig : Signature) : Decidable sig.HasDb := by
  unfold Signature.HasDb; exact inferInstance

/-! ## Affine types -/

/-- Apply `head` to `args` in order: `Ty.apps (.con 3) [a, b]` is `Pair a b`
if `Pair` is declaration 3. -/
def Ty.apps (head : Ty V) (args : List (Ty V)) : Ty V := args.foldl .app head

/-- The declared type that `ty` applies: `some id` for `con id` applied to
any arguments, `none` for anything else. -/
def Ty.head? : Ty V → Option DeclId
  | .con id => some id
  | .app function _ => function.head?
  | _ => none

/-- Declaration `id` is an affine data type. -/
def Signature.isAffine (sig : Signature) (id : DeclId) : Bool :=
  match sig[id]? with
  | some (.data decl) => decl.affine
  | _ => false

/-- An affine type: a declared affine data type (`DataDecl.affine`), applied
to any arguments, such as `Db v` or `AnyDb`. Values of an affine type may be
used at most once.

Built-in types, arrows and entities are never affine; a closure cannot hold
an affine value. Nor is a type variable: no rule ever instantiates one with
an affine type (`Scheme.InstanceIn`), otherwise
`dup : forall a. a -> Pair a a` would copy a `Db`. -/
def Ty.Affine (sig : Signature) (ty : Ty V) : Prop :=
  (ty.head?.map sig.isAffine) = some true

/-- `Ty.Affine` is decidable. -/
instance (sig : Signature) (ty : Ty V) : Decidable (ty.Affine sig) :=
  inferInstanceAs (Decidable (_ = some true))

/-- The mode is `borrow`. -/
def Mode.IsBorrow : Mode V → Prop
  | .borrow => True
  | _ => False

/-- `Mode.IsBorrow` is decidable. -/
instance : (mode : Mode V) → Decidable mode.IsBorrow
  | .borrow => isTrue trivial
  | .own | .bvar _ | .rigid _ | .var _ => isFalse id

/-- The kind rule for modes: a function type owns its argument, or takes it
at a mode variable, only if the argument is affine. Any other argument can be
copied, so how the function takes it makes no difference, and `!Int -> Int`
is ruled out: only borrowing arrows take non-affine arguments. A type
variable is never affine (see `Ty.Affine`), so `forall a. !a -> a` is ruled
out too. Required of every type that typing chooses (lambda parameters,
`fix` binders, explicit lets' schemes, instantiations). -/
def Ty.ModesOk (sig : Signature) : Ty V → Prop
  | .arrow domain mode _ codomain =>
      (mode.IsBorrow ∨ domain.Affine sig) ∧ domain.ModesOk sig ∧ codomain.ModesOk sig
  | .app function argument => function.ModesOk sig ∧ argument.ModesOk sig
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => True

/-- `Ty.ModesOk` is decidable, by recursion on the type. -/
def Ty.decModesOk (sig : Signature) : (ty : Ty V) → Decidable (ty.ModesOk sig)
  | .arrow domain mode _ codomain =>
      have := Ty.decModesOk sig domain
      have := Ty.decModesOk sig codomain
      decidable_of_iff ((mode.IsBorrow ∨ domain.Affine sig) ∧ domain.ModesOk sig ∧
        codomain.ModesOk sig) (by simp [Ty.ModesOk])
  | .app function argument =>
      have := Ty.decModesOk sig function
      have := Ty.decModesOk sig argument
      decidable_of_iff (function.ModesOk sig ∧ argument.ModesOk sig) (by simp [Ty.ModesOk])
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => isTrue (by simp [Ty.ModesOk])

instance (sig : Signature) (ty : Ty V) : Decidable (ty.ModesOk sig) := Ty.decModesOk sig ty

/-- `ty` is an instance of `scheme` by type arguments that are well formed at
depth `k`, not affine and `ModesOk`, and effect and mode arguments well
formed at depth `k`. Every rule that instantiates type variables (scheme
binders, data parameters, a constructor's own variables) uses this, which is
the whole kind restriction on affine types. -/
def Scheme.InstanceIn (sig : Signature) (k : Nat) (scheme : Scheme V) (ty : Ty V) : Prop :=
  ∃ (args : List (Ty V)) (effects : List (Eff V)) (modes : List (Mode V)),
    args.length = scheme.arity ∧ effects.length = scheme.effects ∧
    modes.length = scheme.modes ∧
    (∀ arg ∈ args, arg.WF k ∧ ¬ arg.Affine sig ∧ arg.ModesOk sig) ∧
    (∀ effect ∈ effects, effect.WF k) ∧ (∀ mode ∈ modes, mode.WF k) ∧
    scheme.inst args effects modes = ty

/-- `domain_1 -> ... -> domain_n -> codomain`, every arrow pure, each domain
borrowed. -/
def Ty.arrows (domains : List (Ty V)) (codomain : Ty V) : Ty V :=
  domains.foldr (fun domain rest => .arrow domain .borrow .pure rest) codomain

/-- The mode a constructor takes a field of type `ty` in: owned if the field
is affine, so `MkAnyDb` takes its `Db`, but borrowed otherwise, so `Just`
can be passed to `map`. -/
def Ty.fieldMode (sig : Signature) (ty : Ty V) : Mode V :=
  if ty.Affine sig then .own else .borrow

/-! ## Declarations -/

/-- Declared type `type` applied to its own parameters. -/
def DataDecl.selfTy (decl : DataDecl) (type : DeclId) : SemTy :=
  Ty.apps (.con type) ((List.range decl.params).map .bvar)

/-- `forall params existentials. field_1 -> ... -> field_n -> T params`, every
arrow pure, the affine fields owned (`Ty.fieldMode`): the constructor's own
variables are binders of its scheme like the parameters, they just do not
occur in the result. -/
def DataDecl.ctorScheme (sig : Signature) (decl : DataDecl) (type : DeclId) (ctor : CtorDecl) :
    Scheme Empty :=
  ⟨decl.params + ctor.existentials, 0, 0,
    ctor.fields.foldr (fun field rest => .arrow field (field.fieldMode sig) .pure rest)
      (decl.selfTy type)⟩

/-- Every field type mentions only the declaration's parameters and its
constructor's own variables. -/
def DataDecl.WF (decl : DataDecl) : Prop :=
  ∀ ctor ∈ decl.ctors, ∀ field ∈ ctor.fields,
    field.Scoped 0 (decl.params + ctor.existentials) 0 0

/-- `DataDecl.WF` is decidable. -/
instance (decl : DataDecl) : Decidable decl.WF :=
  inferInstanceAs (Decidable (∀ ctor ∈ decl.ctors, ∀ field ∈ ctor.fields, _))

/-- A declaration that is not affine has no affine fields: otherwise using a
`Box = MkBox (Db v)` twice would give two `Db v`s. (A field whose type is a
parameter is never affine, because parameters are never instantiated with
affine types.) And every field type follows the kind rule for modes
(`Ty.ModesOk`). -/
def DataDecl.AffineClosed (sig : Signature) (decl : DataDecl) : Prop :=
  (decl.affine = false → ∀ ctor ∈ decl.ctors, ∀ field ∈ ctor.fields, ¬ field.Affine sig) ∧
    ∀ ctor ∈ decl.ctors, ∀ field ∈ ctor.fields, field.ModesOk sig

/-- `DataDecl.AffineClosed` is decidable. -/
instance (sig : Signature) (decl : DataDecl) : Decidable (decl.AffineClosed sig) :=
  inferInstanceAs (Decidable ((_ → _) ∧ _))

/-- Data declaration `type`; `none` if the signature does not declare it, it
is an entity, or it is not well formed (`WF`) or not `AffineClosed`. (The
check is per declaration, so an ill-formed declaration cannot take away
`Bool`'s constructors, which the comparison operators produce.) -/
def Signature.data? (sig : Signature) (type : DeclId) : Option DataDecl :=
  match sig[type]? with
  | some (.data decl) => if decl.WF ∧ decl.AffineClosed sig then some decl else none
  | _ => none

/-- Every column mentions only the version (`bvar 0`), none is affine (an
entity is not affine, so it cannot hold a `Db`), and every column type
follows the kind rule for modes (`Ty.ModesOk`). -/
def EntityDecl.WF (sig : Signature) (decl : EntityDecl) : Prop :=
  ∀ column ∈ decl.columns, column.Scoped 0 1 0 0 ∧ ¬ column.Affine sig ∧ column.ModesOk sig

/-- `EntityDecl.WF` is decidable. -/
instance (sig : Signature) (decl : EntityDecl) : Decidable (decl.WF sig) :=
  inferInstanceAs (Decidable (∀ column ∈ decl.columns, _))

/-- Entity declaration `entity`; `none` if the signature does not declare
it, it is a data type, or it is not well formed. -/
def Signature.entity? (sig : Signature) (entity : DeclId) : Option EntityDecl :=
  match sig[entity]? with
  | some (.entity decl) => if decl.WF sig then some decl else none
  | _ => none

/-- The scheme of a constructor; `none` if `Signature.data?` has no
declaration for its type or the declaration has no such constructor. -/
def Signature.ctorScheme (sig : Signature) (ref : CtorRef) : Option (Scheme Empty) := do
  let decl ← sig.data? ref.type
  let ctor ← decl.ctors[ref.index]?
  some (decl.ctorScheme sig ref.type ctor)

/-- Column `column` of entity type `entity`, with the version as `bvar 0`. -/
def Signature.column? (sig : Signature) (entity : DeclId) (column : ColumnIndex) :
    Option SemTy := do
  let decl ← sig.entity? entity
  decl.columns[column]?

/-- Entity type `entity` at version `version`. -/
def Ty.entity (entity : DeclId) (version : Ty V) : Ty V := .app (.con entity) version

/-! ## Operators -/

/-- The scheme of a database operation (see `DbOp` for what each does); `none`
if the signature does not follow the db convention (`Signature.HasDb`) or
does not declare the entity (and column). In every scheme, `bvar 0` is the
version `v`, and `->{v}` is an arrow with effect `reads v`. Arrows are
borrowed unless marked `!`.

* `field E i : forall v. E v ->{v} column_i v`;
* `id E : forall v. E v -> Int`;
* `fold E : forall v r. Db v -> r ->{v} (E v ->{v} r ->{v} r) ->{v} r`. The
  db is lent, and every arrow after it reads `v`: a partial application
  `fold db` still holds the db, so calling it must need `db` live. (User
  functions get this from typing: a lend of an outer db inside a lambda
  puts its version on that lambda's arrow. A primitive's scheme has to say
  so itself.) A pure callback fits too: a lambda's arrow may have any
  effect its body allows;
* `assign E i : forall v. E v -> column_i v -> Draft v`;
* `insert E : forall v. column_0 v -> ... -> column_n v -> Draft v`;
* `andThen : forall v. Draft v -> Draft v -> Draft v`;
* `persist : forall v. Draft v -> !Db v -> AnyDb`. -/
def DbOp.scheme (sig : Signature) (op : DbOp) : Option (Scheme Empty) :=
  if sig.HasDb then
    let v : SemTy := .bvar 0
    let readsV : SemEff := .reads v
    match op with
    | .field entity column =>
        (sig.column? entity column).map fun columnTy =>
          ⟨1, 0, 0, .arrow (Ty.entity entity v) .borrow readsV columnTy⟩
    | .id entity =>
        (sig.entity? entity).map fun _ =>
          ⟨1, 0, 0, .arrow (Ty.entity entity v) .borrow .pure (.prim .int)⟩
    | .fold entity =>
        let r : SemTy := .bvar 1
        (sig.entity? entity).map fun _ =>
          ⟨2, 0, 0, .arrow (Ty.db v) .borrow .pure
            (.arrow r .borrow readsV
              (.arrow (.arrow (Ty.entity entity v) .borrow readsV (.arrow r .borrow readsV r))
                .borrow readsV r))⟩
    | .assign entity column =>
        (sig.column? entity column).map fun columnTy =>
          ⟨1, 0, 0, Ty.arrows [Ty.entity entity v, columnTy] (Ty.draft v)⟩
    | .insert entity =>
        (sig.entity? entity).map fun decl => ⟨1, 0, 0, Ty.arrows decl.columns (Ty.draft v)⟩
    | .andThen => some ⟨1, 0, 0, Ty.arrows [Ty.draft v, Ty.draft v] (Ty.draft v)⟩
    | .persist =>
        some ⟨1, 0, 0, .arrow (Ty.draft v) .borrow .pure (.arrow (Ty.db v) .own .pure .anyDb)⟩
  else none

/-- The scheme of an operator; `none` for a comparison if the signature has
no `Bool`, and for a db operation as `DbOp.scheme` says. -/
def PrimOp.scheme (sig : Signature) : PrimOp → Option (Scheme Empty)
  | .intAdd | .intSub => some (.mono (Ty.arrows [.prim .int, .prim .int] (.prim .int)))
  | .intLt =>
      if sig.HasBool then some (.mono (Ty.arrows [.prim .int, .prim .int] .bool)) else none
  | .charLt =>
      if sig.HasBool then some (.mono (Ty.arrows [.prim .char, .prim .char] .bool)) else none
  | .db op => op.scheme sig

/-! ## Effects -/

/-- What a match branch for `ctor` adds to the context, on a scrutinee of
type `T args` and with `hidden` for the constructor's own variables: its
fields, each instantiated at `args ++ hidden`, the last field innermost (it is
`var 0`; see `Pattern`). -/
def CtorDecl.fieldCtx (ctor : CtorDecl) (args hidden : List SemTy) : Ctx Empty :=
  (ctor.fields.map fun field => .mono (field.instantiate (args ++ hidden) [] [])).reverse

/-- Variable `index` is the db that reads of `version` go through: it is the
innermost of the first `locals` variables (those bound in the current
function body) that has type `Db version`. Innermost, so that the choice is
deterministic: two variables of one version only arise from moving one into
the other (`let db = db0`), and then the newer one is the live one. -/
def Ctx.Catches (ctx : Ctx Empty) (locals : Nat) (version : SemTy) (index : Nat) : Prop :=
  index < locals ∧ ctx[index]? = some (.mono (Ty.db version)) ∧
    ∀ other < index, ctx[other]? ≠ some (.mono (Ty.db version))

/-- `CallEffect ctx locals eff effect via`: a call whose function has effect
`effect`, in a function body that reads `eff`, gets the note `via` (see
`Via`):

* a pure call reads nothing;
* a call that reads a version with a db variable of that version bound in
  the current function body reads through that db, and is noted with it,
  for `Affine` to check that the db is live when the call happens;
* any other call is a read of the enclosing function: its effect must be
  `eff`, and the caller supplies the db. -/
inductive CallEffect (ctx : Ctx Empty) (locals : Nat) (eff : SemEff) :
    SemEff → Via Elab → Prop

  | pure : CallEffect ctx locals eff .pure .pure

  | caught :
      ctx.Catches locals version index →
      CallEffect ctx locals eff (.reads version) (.db (.var index))

  | ambient :
      eff ≠ .pure →
      (∀ version index, eff = .reads version → ¬ ctx.Catches locals version index) →
      CallEffect ctx locals eff eff .caller

/-! ## Typing -/

/-- `scheme` completes the written annotation `ann` at depth `k`. -/
structure PolyAnn.Completes (sig : Signature) (k : Nat) (ann : PolyAnn Template)
    (scheme : Scheme Empty) : Prop where
  arity_eq : scheme.arity = ann.arity
  effects_eq : scheme.effects = ann.effects
  modes_eq : scheme.modes = ann.modes
  wf : scheme.WF k
  modes_ok : scheme.body.ModesOk sig
  body_matches : ann.body.Matches (scheme.skolemize k)

/-- The type of a side condition on explicit polymorphic lets: a predicate on
the depth, context, number of locals, effect, written annotation, right-hand
side and completed scheme. `TypingWith` takes one as its `Det` parameter and
checks it only in `letPoly`, as one extra premise. So a `LetCondition` says
how strict typing is about explicit lets. `Typing` uses the condition that
always holds; `Elaborates` uses `Determined`, which requires the annotation's
holes to have exactly one valid filling. `Determined` is defined in terms of
`Typing`, which is why it is a parameter rather than a premise written into
the rules. -/
abbrev LetCondition :=
  Nat → Ctx Empty → Nat → SemEff → PolyAnn Template → Source → Scheme Empty → Prop

/-- `TypingWith sig Det k ctx locals eff src elab ty`: at rigid depth `k`
(rigid levels below `k` in scope), in `ctx` (entry `i` types `var i`), source
`src` has type `ty`, evaluating it reads `eff`, and `elab` is `src` with
every implicit type filled in and the notes on applications written.

`eff` is not part of the type: values never have effects, only evaluating
an expression does. In `fun p => p.name`, the body `p.name` has type
`String` and reads `v` (when `p : Person v`); the lambda puts that on its
arrow, `Person v ->{v} String`, and the lambda itself reads nothing.
`let n = p.name in ...` gives `n : String`, with no effect: the read
happened while the right-hand side was evaluated, under the enclosing
`eff`. `eff` is `pure`, a version, or an effect variable (the caller's
effect, in an effect-polymorphic function).

`locals` is how many of `ctx`'s innermost entries were bound in the current
function body (since the innermost enclosing lambda). A read is answered
by a db variable of its version among the locals, if there is one
(`CallEffect`); otherwise it is a read of the whole function body, so it must
be `eff`, and it ends up on the arrow of the enclosing lambda.

`Det` is a side condition on explicit lets: see `Typing` and `Elaborates`
for the two instances. Every rule elaborates to the same shape of node as
its source. -/
inductive TypingWith (sig : Signature) (Det : LetCondition) :
    Nat → Ctx Empty → Nat → SemEff → Source → Elab → SemTy → Prop

  /-- A literal has its built-in type. -/
  | lit :
      TypingWith sig Det k ctx locals eff (.lit literal) (.lit literal) literal.ty

  /-- An operator has any instance of its scheme (`PrimOp.scheme`), by type
  arguments well formed at depth `k` and not affine. -/
  | primOp :
      op.scheme sig = some scheme →
      scheme.InstanceIn sig k ty →
      TypingWith sig Det k ctx locals eff (.primOp op) (.primOp op) ty

  /-- A constructor has any instance of its scheme from the signature, by type
  arguments well formed at depth `k` and not affine. -/
  | ctor :
      sig.ctorScheme ref = some scheme →
      scheme.InstanceIn sig k ty →
      TypingWith sig Det k ctx locals eff (.ctor ref) (.ctor ref) ty

  /-- A variable has any instance of its scheme in the context, by type
  arguments well formed at depth `k` and not affine. -/
  | var :
      ctx[index]? = some scheme →
      scheme.InstanceIn sig k ty →
      TypingWith sig Det k ctx locals eff (.var index) (.var index) ty

  /-- `fun x => body : paramTy ->{bodyEff} bodyTy`, for some well-formed
  `paramTy` that completes the annotation (if any), taking `x` in `mode`:
  the `written` one, or, if nothing was written (`borrow`), a mode variable
  in scope, so that the lambda fits a signature such as
  `forall m. (!m Db v -> T) -> !m Db v -> T`. An arrow that does not borrow
  needs an affine `paramTy` (`Ty.ModesOk`). The body is a new function body:
  only `x` is local, and what it reads, `bodyEff`, goes on the arrow. The
  lambda itself reads nothing, so `eff` is unconstrained. The elaboration
  records `paramTy` and `mode`. -/
  | lambda :
      paramTy.WF k →
      paramTy.ModesOk sig →
      bodyEff.WF k →
      mode.WF k →
      (mode = written ∨ (written = .borrow ∧ ∃ level, mode = .rigid level)) →
      (mode.IsBorrow ∨ paramTy.Affine sig) →
      Template.MatchesOpt param paramTy →
      TypingWith sig Det k (.mono paramTy :: ctx) 1 bodyEff body bodyElab bodyTy →
      TypingWith sig Det k ctx locals eff (.lambda param written body)
        (.lambda (some paramTy) mode bodyElab) (.arrow paramTy mode bodyEff bodyTy)

  /-- Application, the argument given rather than lent: the function owns
  it, or it is not affine. An affine variable from outside the current
  function body cannot be given away (the function may be called twice), only
  lent (`appLent`). `Affine` would reject it anyway; ruling it out here means
  that a function of unknown type applied to such a db must borrow it, so
  there is a least typing. The call's note `via` is as `CallEffect` says. -/
  | app :
      TypingWith sig Det k ctx locals eff function functionElab
        (.arrow domain mode effect resultTy) →
      TypingWith sig Det k ctx locals eff argument argumentElab domain →
      (mode = .own ∨ ¬ domain.Affine sig) →
      (∀ index, argument = .var index → domain.Affine sig → index < locals) →
      CallEffect ctx locals eff effect via →
      TypingWith sig Det k ctx locals eff (.app function argument .own .pure)
        (.app functionElab argumentElab .own via) resultTy

  /-- Application with a lent db: the function borrows a `Db version`, and
  the argument is a variable of that type, noted `lent`. A local variable
  must be live during the call, which `Affine` checks. A variable from
  outside the current function body is not captured: lending it reads
  `version`, which must then be `eff`, so the enclosing lambda's arrow says
  so. -/
  | appLent :
      TypingWith sig Det k ctx locals eff function functionElab
        (.arrow (Ty.db version) .borrow effect resultTy) →
      (Ty.db version : SemTy).Affine sig →
      ctx[index]? = some (.mono (Ty.db version)) →
      (locals ≤ index → eff = .reads version) →
      CallEffect ctx locals eff effect via →
      TypingWith sig Det k ctx locals eff (.app function (.var index) .own .pure)
        (.app functionElab (.var index) .borrow via) resultTy

  /-- Application at a mode variable: the function takes a `Db version` at
  mode variable `m` (it is a parameter of a function whose signature has
  `m`, like `f` in `apply f db = f db`), and the argument is a db variable
  of the current function body, noted `rigid m`. Whether it is lent or given
  is up to `m`, so `Affine` treats it as both: it must be live during the
  call, and cannot be used after it. A variable from outside the current
  function body could only be lent, so it cannot be passed at `m`. -/
  | appAt :
      TypingWith sig Det k ctx locals eff function functionElab
        (.arrow (Ty.db version) (.rigid level) effect resultTy) →
      (Ty.db version : SemTy).Affine sig →
      ctx[index]? = some (.mono (Ty.db version)) →
      index < locals →
      CallEffect ctx locals eff effect via →
      TypingWith sig Det k ctx locals eff (.app function (.var index) .own .pure)
        (.app functionElab (.var index) (.rigid level) via) resultTy

  /-- Unannotated `let`: no generalization, so `body` sees the right-hand side
  at its one (mono)type. The binder is local. The elaboration records the
  type as a scheme without binders (`Affine` needs to know whether the
  binder is affine). -/
  | letMono :
      TypingWith sig Det k ctx locals eff rhs rhsElab rhsTy →
      TypingWith sig Det k (.mono rhsTy :: ctx) (locals + 1) eff body bodyElab bodyTy →
      TypingWith sig Det k ctx locals eff (.letIn none rhs body)
        (.letIn (some ⟨0, 0, 0, rhsTy⟩) rhsElab bodyElab) bodyTy

  /-- `let x : forall as. T = rhs in body`: complete the annotation to
  `scheme`, check `rhs` against its generic instance (binders as the fresh
  rigid levels `k, ..., k + depth - 1`), check the side condition `Det`, and
  give `body` the scheme. The elaboration records the scheme in `PolyAnn`
  form. -/
  | letPoly :
      ann.Completes sig k scheme →
      TypingWith sig Det (k + scheme.depth) ctx locals eff rhs rhsElab (scheme.skolemize k) →
      Det k ctx locals eff ann rhs scheme →
      TypingWith sig Det k (scheme :: ctx) (locals + 1) eff body bodyElab bodyTy →
      TypingWith sig Det k ctx locals eff (.letIn (some ann) rhs body)
        (.letIn (some ⟨scheme.arity, scheme.effects, scheme.modes, scheme.skolemize k⟩) rhsElab
          bodyElab)
        bodyTy

  /-- `fix self => body : selfTy`, for some well-formed `selfTy` that completes
  the annotation (if any), if `body : selfTy` assuming `self : selfTy`.
  `selfTy` is not affine: `self` stands for the whole `fix`, so each use of it
  would be another copy. The elaboration records `selfTy`.

  Evaluating the body must read nothing, so it is checked like the body of a
  pure function, with only `self` local. A recursive function reads inside its
  lambda, whose arrow says so. But in
  `fix f => let n = db.P.count in fun x => if x < 1 then n else f (x - 1)`
  every recursive call counts again, maybe after `db` was used up, and `f`'s
  type `Int -> Int` would not say that it reads. -/
  | fix :
      selfTy.WF k →
      selfTy.ModesOk sig →
      ¬ selfTy.Affine sig →
      Template.MatchesOpt self selfTy →
      TypingWith sig Det k (.mono selfTy :: ctx) 1 .pure body bodyElab selfTy →
      TypingWith sig Det k ctx locals eff (.fix self body) (.fix (some selfTy) bodyElab) selfTy

  /-- A match on a value of type `T args`: there is at least one branch; every
  pattern is a constructor of `T` and binds one variable per field; and the
  branch for a constructor with fields `f_1 ... f_n` has type `resultTy` with
  `f_1 ... f_n` added to the context (`CtorDecl.fieldCtx`) as locals. The
  match need not be exhaustive. The elaboration keeps the patterns and
  elaborates each branch body.

  A constructor's own (existential) variables become fresh rigid levels
  `k, ..., k + existentials - 1`, and its branch is checked at that depth, as
  `letPoly` checks its right-hand side: the branch must work whatever types
  the value was built with. `resultTy` is shared by all branches and must be
  well formed at the outer depth `k`, so it cannot mention a branch's fresh
  levels: this is the escape check. `eff` is the outer one, so what a branch
  reads cannot mention them either: reads of a db bound by the pattern
  (`MkAnyDb db1`) must go through it. A branch's depth is not recorded in the
  elaboration; it follows from the pattern and the signature. -/
  | «match» :
      -- (1) The scrutinee has type `T args`: data type number `type`, applied
      --     to some type arguments (none for Bool). The rule needs `type` to find the
      --     declaration and `args` to fill in its parameters in the field types.
      TypingWith sig Det k ctx locals eff scrutinee scrutineeElab (Ty.apps (.con type) args) →

      -- (2) `type` names a declared, well-formed data type; call it `decl`.
      sig.data? type = some decl →

      -- (3) It's fully applied: one argument per parameter (0 for Bool, 1 for List).
      args.length = decl.params →

      -- No argument is affine, as wherever type variables are instantiated
      -- (`Scheme.InstanceIn`): a branch of `match (xs : List (Db v))` would get
      -- a db out of a list that can be matched again.
      (∀ arg ∈ args, ¬ arg.Affine sig) →

      -- (4) At least one branch. With none, nothing would constrain `resultTy`.
      branches ≠ [] →

      -- (5) Every pattern is a constructor of this same type `T` (not of some
      --     other type), and that constructor exists.
      (∀ pattern ∈ branches.map (·.1),
        pattern.ctor.type = type ∧ pattern.ctor.index < decl.ctors.length) →

      -- (6) Every pattern binds one variable per field of its constructor.
      (∀ pattern ∈ branches.map (·.1), ∀ ctor, decl.ctors[pattern.ctor.index]? = some ctor →
        pattern.binders = ctor.fields.length) →

      -- (7) Elaboration keeps the patterns as they are, in the same order; only
      --     the branch bodies get elaborated.
      branchesElab.map (·.1) = branches.map (·.1) →

      -- (8) Each branch body is typed. Indexing by `i` pairs the i-th source branch
      --     with the i-th elaborated one.
      (∀ (i : Nat) pattern body bodyElab ctor,
        branches[i]? = some (pattern, body) →            -- source branch i
        branchesElab[i]? = some (pattern, bodyElab) →    -- elaborated branch i
        decl.ctors[pattern.ctor.index]? = some ctor →    -- the constructor the pattern names
        -- Checked one depth level deeper per existential, so the
        -- constructor's own variables are the fresh levels k, ..., k+e-1
        TypingWith sig Det (k + ctor.existentials)
          -- with the fields in the context, each field's parameters replaced
          -- by `args` and its existentials by the fresh rigid levels
          (ctor.fieldCtx args (rigidBlock k ctor.existentials) ++ ctx)
          (locals + ctor.fields.length) eff body bodyElab resultTy) →

      -- (9) The escape check: the match's type only mentions levels < k,
      --     so it can't mention any branch's fresh levels.
      resultTy.WF k →

      -- Conclusion: the whole match has type `resultTy` at depth k.
      TypingWith sig Det k ctx locals eff (.match scrutinee branches)
        (.match scrutineeElab branchesElab) resultTy

/-- Ordinary typing (each derivation also determines an elaboration). -/
abbrev Typing (sig : Signature) := TypingWith sig fun _ _ _ _ _ _ _ => True

/-- A polymorphic signature's holes are determined by its definition and
context: no other completion lets the right-hand side check. Later uses could
not tell apart completions that mention the scheme's own binders. A signature
without binders is an ordinary partial annotation, which later uses may
determine. -/
def Determined (sig : Signature) : LetCondition := fun k ctx locals eff ann rhs scheme =>
  scheme.depth = 0 ∨
    ∀ other otherElab, ann.Completes sig k other →
      Typing sig (k + other.depth) ctx locals eff rhs otherElab (other.skolemize k) →
        other = scheme

/-- Typing in which every implicit type the elaboration records is
determined. Inference accepts exactly the programs with a unique elaboration.
Not every typable program elaborates: in
`let f : forall a. _ -> a -> a = fun z y => y in f True True`
the `_` could be `a` or `Bool`. -/
abbrev Elaborates (sig : Signature) := TypingWith sig (Determined sig)

/-! ## Runtime typing -/

/-- A lent argument at runtime: a variable of type `Db version` (if not
local, lending it reads `version`, which must be `eff`, as in
`TypingWith.appLent`), or, once evaluation has substituted it, the db
itself. A lent db needs no condition on `eff` here: if it was lent from
outside a lambda, the lambda's arrow says so (`RuntimeTyping.lambda`). -/
inductive Lendable (k : Nat) (ctx : Ctx Empty) (locals : Nat) (eff : SemEff) :
    Elab → SemTy → Prop

  | var :
      ctx[index]? = some (.mono (Ty.db version)) →
      (locals ≤ index → eff = .reads version) →
      Lendable k ctx locals eff (.var index) version

  | db :
      tag < k →
      Lendable k ctx locals eff (.versioned (.db tag)) (.rigid tag)

/-- `RuntimeVia k ctx eff effect via`: at runtime, the note `via` is right for
a call whose function has effect `effect`, in a function body that reads
`eff`. `CallEffect` chooses the note; this checks it. -/
inductive RuntimeVia (k : Nat) (ctx : Ctx Empty) (eff : SemEff) :
    SemEff → Via Elab → Prop

  /-- The call is pure, whatever its note says: the calls `f x` in the body of
  `map : (a ->{e} b) -> ...` are noted `caller`, and then with the note of the
  call of `map` (`Expr.answer`), also where `map` is used with `e` as
  `pure`. -/
  | pure : RuntimeVia k ctx eff .pure via

  /-- The call reads what the function body reads. -/
  | caller : RuntimeVia k ctx eff eff .caller

  /-- The call reads the version of this db variable. -/
  | var :
      ctx[index]? = some (.mono (Ty.db version)) →
      RuntimeVia k ctx eff (.reads version) (.db (.var index))

  /-- The call reads the version of this db, once evaluation has substituted
  it for the variable. -/
  | db :
      tag < k →
      RuntimeVia k ctx eff (.reads (.rigid tag)) (.db (.versioned (.db tag)))

mutual
/-- The versions of the dbs (values, not variables) that running the
expression lends to a function (or passes at a mode variable, which may
lend). Not counted: what is inside nested lambdas, which lend only when they
are called; what is inside a `fix`, which lends nothing
(`RuntimeTyping.fix`); and a db lent to an operator, `fold db`, which is a
value until its other arguments come, and those arrows say what it reads. -/
def Expr.lentTags : Expr A → List VersionTag
  | .app (.primOp _) (.versioned (.db _)) .borrow _ => []
  | .app function (.versioned (.db tag)) .borrow _ => tag :: function.lentTags
  | .app function (.versioned (.db tag)) (.rigid _) _ => tag :: function.lentTags
  | .app function argument _ _ => function.lentTags ++ argument.lentTags
  | .letIn _ rhs body => rhs.lentTags ++ body.lentTags
  | .match scrutinee branches => scrutinee.lentTags ++ Expr.lentTagsBranches branches
  | .lit _ | .primOp _ | .ctor _ | .var _ | .lambda .. | .fix .. | .versioned _ => []

/-- `Expr.lentTags` of every branch body. -/
def Expr.lentTagsBranches : List (Pattern × Expr A) → List VersionTag
  | [] => []
  | (_, body) :: rest => body.lentTags ++ Expr.lentTagsBranches rest
end

/-- Typing of running programs: elaborated programs in which evaluation has
substituted values for variables. Its one `let` rule asks the right-hand side
to have every instance of the bound scheme, at every extension of the rigid
context (Kripke style), so depth weakening and value substitution need no
type-level reasoning. The step from `TypingWith` is where the generic
skolem check of `letPoly` is turned into this form, by one type-substitution
lemma (`RuntimeTyping.substRigids`). A monomorphic let is the case
`depth = 0`.

The annotations are those of the elaboration, and evaluation ignores them;
since a polymorphic definition is annotated once and used at many types, an
annotation need not be the type itself. All that matters is that it says
correctly whether the binder is affine, which is what `Affine` reads off it.

Effects are as in `TypingWith`, except that the notes are checked rather
than chosen (`RuntimeVia`). A versioned value's tag is a rigid level (see
`Versioned`). -/
inductive RuntimeTyping (sig : Signature) :
    Nat → Ctx Empty → Nat → SemEff → Elab → SemTy → Prop

  /-- A literal has its built-in type. -/
  | lit :
      RuntimeTyping sig k ctx locals eff (.lit literal) literal.ty

  /-- An operator has any instance of its scheme, by type arguments well
  formed at depth `k` and not affine. -/
  | primOp :
      op.scheme sig = some scheme →
      scheme.InstanceIn sig k ty →
      RuntimeTyping sig k ctx locals eff (.primOp op) ty

  /-- A constructor has any instance of its scheme from the signature, by type
  arguments well formed at depth `k` and not affine. -/
  | ctor :
      sig.ctorScheme ref = some scheme →
      scheme.InstanceIn sig k ty →
      RuntimeTyping sig k ctx locals eff (.ctor ref) ty

  /-- A variable has any instance of its scheme in the context, by type
  arguments well formed at depth `k` and not affine. -/
  | var :
      ctx[index]? = some scheme →
      scheme.InstanceIn sig k ty →
      RuntimeTyping sig k ctx locals eff (.var index) ty

  /-- `fun x => body : paramTy ->{bodyEff} bodyTy`, for any well-formed
  `paramTy`, `bodyEff` and `mode`. If the body lends a db of version `v` (a
  db from outside the lambda, which evaluation has substituted), the lambda
  must read `v`, as `Lendable.var` required of the variable the db replaced.
  So after a write, a closure holding the old db cannot be called: that needs
  a live db of `v`, and there is none.

  The `recorded` mode, like the annotation, is the elaboration's, which a
  polymorphic definition shares between its uses: a lambda recorded at a
  mode variable is used at every mode. Only a lambda that owns its parameter
  (`!`) must keep owning it, since its body may consume it. -/
  | lambda :
      paramTy.WF k →
      paramTy.ModesOk sig →
      bodyEff.WF k →
      mode.WF k →
      (mode.IsBorrow ∨ paramTy.Affine sig) →
      (recorded = .own → mode = .own) →
      (ann.Affine sig ↔ paramTy.Affine sig) →
      (∀ tag ∈ body.lentTags, bodyEff = .reads (.rigid tag)) →
      RuntimeTyping sig k (.mono paramTy :: ctx) 1 bodyEff body bodyTy →
      RuntimeTyping sig k ctx locals eff (.lambda (some ann) recorded body)
        (.arrow paramTy mode bodyEff bodyTy)

  /-- Application, the argument given: noted `own`, or noted at a mode
  variable that this use of the function owns. -/
  | app :
      RuntimeTyping sig k ctx locals eff function (.arrow domain mode effect resultTy) →
      RuntimeTyping sig k ctx locals eff argument domain →
      (mode = .own ∨ ¬ domain.Affine sig) →
      (passing = .own ∨ ∃ level, passing = .rigid level) →
      RuntimeVia k ctx eff effect via →
      RuntimeTyping sig k ctx locals eff (.app function argument passing via) resultTy

  /-- Application with a lent db (`Lendable`): noted `borrow`, or noted at a
  mode variable, which this use of the function borrows or takes at a mode
  variable. -/
  | appLent :
      RuntimeTyping sig k ctx locals eff function
        (.arrow (Ty.db argVersion) mode effect resultTy) →
      (mode.IsBorrow ∨ ∃ level, mode = .rigid level) →
      (passing = .borrow ∨ ∃ level, passing = .rigid level) →
      (Ty.db argVersion : SemTy).Affine sig →
      Lendable k ctx locals eff argument argVersion →
      RuntimeVia k ctx eff effect via →
      RuntimeTyping sig k ctx locals eff (.app function argument passing via) resultTy

  /-- `let x = rhs in body`, with `x : scheme` in `body`, if `rhs` has every
  instance of `scheme` at every depth `k' ≥ k`. -/
  | letIn :
      scheme.WF k →
      (ann.body.Affine sig ↔ scheme.body.Affine sig) →
      (∀ k', k ≤ k' → ∀ ty, scheme.InstanceIn sig k' ty →
        RuntimeTyping sig k' ctx locals eff rhs ty) →
      RuntimeTyping sig k (scheme :: ctx) (locals + 1) eff body bodyTy →
      RuntimeTyping sig k ctx locals eff (.letIn (some ann) rhs body) bodyTy

  /-- `fix self => body : selfTy`, for any well-formed `selfTy` that is not
  affine, if `body : selfTy` assuming `self : selfTy`. As in `TypingWith`,
  evaluating the body reads nothing, and it lends no db either. -/
  | fix :
      selfTy.WF k →
      selfTy.ModesOk sig →
      ¬ selfTy.Affine sig →
      ¬ ann.Affine sig →
      body.lentTags = [] →
      RuntimeTyping sig k (.mono selfTy :: ctx) 1 .pure body selfTy →
      RuntimeTyping sig k ctx locals eff (.fix (some ann) body) selfTy

  /-- A match on a value of type `T args`, as in `TypingWith`: at least one
  branch, every pattern a constructor of `T` binding one variable per field,
  and each branch of type `resultTy` with its constructor's fields in the
  context. Like `letIn`, a branch is typed Kripke style: for every choice
  `hidden` of the constructor's own variables (well formed, not affine and
  `ModesOk`, as for any instantiation), at every depth `k' ≥ k`. `resultTy` is fixed
  before `hidden` is chosen, so it cannot depend on it: that order of
  quantifiers is this rule's escape check. `TypingWith`'s fresh rigid levels
  are turned into this form by the same type substitution as for
  `letPoly`. -/
  | «match» :
      RuntimeTyping sig k ctx locals eff scrutinee (Ty.apps (.con type) args) →
      sig.data? type = some decl →
      args.length = decl.params →
      branches ≠ [] →
      (∀ pattern ∈ branches.map (·.1),
        pattern.ctor.type = type ∧ pattern.ctor.index < decl.ctors.length) →
      (∀ pattern ∈ branches.map (·.1), ∀ ctor, decl.ctors[pattern.ctor.index]? = some ctor →
        pattern.binders = ctor.fields.length) →
      (∀ pattern body ctor, (pattern, body) ∈ branches →
        decl.ctors[pattern.ctor.index]? = some ctor →
        ∀ k', k ≤ k' → ∀ hidden : List SemTy, hidden.length = ctor.existentials →
          (∀ ty ∈ hidden, ty.WF k' ∧ ¬ ty.Affine sig ∧ ty.ModesOk sig) →
          RuntimeTyping sig k' (ctor.fieldCtx args hidden ++ ctx)
            (locals + ctor.fields.length) eff body resultTy) →
      RuntimeTyping sig k ctx locals eff (.match scrutinee branches) resultTy

  /-- An entity read at version `tag`. -/
  | entity :
      (sig.entity? entity).isSome →
      tag < k →
      RuntimeTyping sig k ctx locals eff (.versioned (.entity entity row tag))
        (Ty.entity entity (.rigid tag))

  /-- The db at version `tag`. -/
  | db :
      tag < k →
      RuntimeTyping sig k ctx locals eff (.versioned (.db tag)) (Ty.db (.rigid tag))

/-! ## Exhaustiveness

Separate from typing, as in FHM: a well-typed match may be partial, and
progress holds for programs that are well typed *and* exhaustive. -/

/-- Every type that a match's patterns name has each of its constructors
covered by some pattern. (With typing, a match's patterns name exactly one
type, which typing also requires to be the scrutinee's.) -/
def Signature.Covers (sig : Signature) (patterns : List CtorRef) : Prop :=
  ∀ pattern ∈ patterns, ∀ decl, sig[pattern.type]? = some (.data decl) →
    ∀ index < decl.ctors.length, ⟨pattern.type, index⟩ ∈ patterns

/-- Every match inside the expression covers its type (`Signature.Covers`). -/
inductive Exhaustive {A : Type} (sig : Signature) : Expr A → Prop

  | lit : Exhaustive sig (.lit literal)

  | primOp : Exhaustive sig (.primOp op)

  | ctor : Exhaustive sig (.ctor ref)

  | var : Exhaustive sig (.var index)

  | lambda : Exhaustive sig body → Exhaustive sig (.lambda param mode body)

  | app : Exhaustive sig function → Exhaustive sig argument →
      (∀ db, via = .db db → Exhaustive sig db) →
      Exhaustive sig (.app function argument lent via)

  | letIn : Exhaustive sig rhs → Exhaustive sig body → Exhaustive sig (.letIn ann rhs body)

  | fix : Exhaustive sig body → Exhaustive sig (.fix self body)

  /-- The patterns cover their type, and the scrutinee and every branch body
  are exhaustive. -/
  | «match» :
      Exhaustive sig scrutinee →
      (∀ branch ∈ branches, Exhaustive sig branch.2) →
      sig.Covers (branches.map (·.1.ctor)) →
      Exhaustive sig (.match scrutinee branches)

  | versioned : Exhaustive sig (.versioned value)

/-- `Signature.Covers`, as a check. -/
def Signature.covers (sig : Signature) (patterns : List CtorRef) : Bool :=
  patterns.all fun pattern =>
    match sig[pattern.type]? with
    | some (.data decl) =>
        (List.range decl.ctors.length).all fun index => patterns.contains ⟨pattern.type, index⟩
    | _ => true

mutual
/-- `Exhaustive`, as a check. -/
def Expr.exhaustive (sig : Signature) : Expr A → Bool
  | .lit _ | .primOp _ | .ctor _ | .var _ | .versioned _ => true
  | .lambda _ _ body | .fix _ body => body.exhaustive sig
  | .app function argument _ .pure | .app function argument _ .caller =>
      function.exhaustive sig && argument.exhaustive sig
  | .app function argument _ (.db db) =>
      function.exhaustive sig && argument.exhaustive sig && db.exhaustive sig
  | .letIn _ rhs body => rhs.exhaustive sig && body.exhaustive sig
  | .match scrutinee branches =>
      scrutinee.exhaustive sig && Expr.exhaustiveBranches sig branches &&
        sig.covers (branches.map (·.1.ctor))

/-- `Expr.exhaustive` on every branch body. -/
def Expr.exhaustiveBranches (sig : Signature) : List (Pattern × Expr A) → Bool
  | [] => true
  | (_, body) :: rest => body.exhaustive sig && Expr.exhaustiveBranches sig rest
end

end EPL
