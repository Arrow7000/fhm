import Mathlib.Data.List.Dedup

/-!
# EPL syntax

One type syntax `Ty V`, parametric in what its flexible variables are:

* `SemTy := Ty Empty` — declarative types. Metavariable-free by construction.
* `InfTy := Ty Nat` — inference types; `var id` is metavariable `?id`.
* `Template := Ty String` — partial annotations; `var name` is a named hole.
  The surface `_` is sugar for a hole with a fresh name.

A function type carries an *effect* (`Eff V`): what calling it reads. Effects
are their own syntax, mutually defined with types (an effect may name a
version, which is a type), with their own variables, so that a type never
contains an effect except on an arrow.

Type and effect variables come in two further kinds, both natural numbers:

* `bvar i` — bound by the enclosing `Scheme` (de Bruijn index). Occurs only in
  scheme bodies: in contexts and in data declarations. A scheme binds types
  and effects separately, so `Ty.bvar 0` and `Eff.bvar 0` are different
  binders.
* `rigid l` — a skolem/type or effect variable in scope, by *level*: the
  binders of the written schemes enclosing a source position are levels
  `0, 1, ...`, outermost first, types and effects alike (a scheme's type
  binders first, then its effect binders). Source annotations always refer
  to variables by level, so no source term is ever re-indexed.

Every operation on types that replaces variables is an instance of the one
traversal `Ty.subst`, whose laws (`Ty.subst_subst`, `Ty.subst_congr`,
`Ty.scoped_subst` in `EPL.Spec.Syntax`) are the whole type-level library.
-/

namespace EPL

/-! ## Names

Everything in the core is named by number: declarations by their position in
the signature, columns by their position in an entity declaration, rows by
their position in the store. These aliases say which number is which. -/

/-- A declaration of the signature, by position: type `Ty.con id` is
declaration `id`. -/
abbrev DeclId := Nat

/-- A column of an entity declaration, by position. -/
abbrev ColumnIndex := Nat

/-- A row of an entity type in the store, by position. -/
abbrev RowId := Nat

/-- A version of the database at runtime: a rigid level (see `Versioned`). -/
abbrev VersionTag := Nat

/-- The built-in types: `Unit`, `Int`, `Char`. (`Bool` is not built in; it is
declaration 0 of the signature, see `boolDecl`.) -/
inductive PrimTy where
  | unit
  | int
  | char
  deriving DecidableEq, Repr

/-- How a function takes its argument. Only matters for affine arguments
(see `Ty.Affine`): any other argument can be copied anyway. -/
inductive Mode where
  /-- The function borrows its argument: the caller keeps it, and it stays
  usable after the call. The default; written `x : T`. -/
  | borrow
  /-- The function takes ownership of its argument and may consume it, as
  `persist` takes its db. Written `x : !T`. -/
  | own
  deriving DecidableEq, Repr

mutual
/-- Types, parametric in the flexible variables `V` (see `SemTy`, `InfTy`,
`Template`). For how declared types like `List Int` are written, see
`CtorRef`. -/
inductive Ty (V : Type) where
  /-- A built-in type: `Unit`, `Int` or `Char`. -/
  | prim (name : PrimTy)
  /-- The function type `domain ->{effect} codomain`: it takes its argument
  as `mode` says, and calling it reads what `effect` says. -/
  | arrow (domain : Ty V) (mode : Mode) (effect : Eff V) (codomain : Ty V)
  /-- Declared type number `id` of the program's signature, unapplied: if
  `List` is declaration 1, then `List` is `.con 1` and `List Int` is
  `.app (.con 1) (.prim .int)`. -/
  | con (id : DeclId)
  /-- Type application: `T a b` is `.app (.app T a) b`. Kinds are not checked:
  an ill-kinded application is a type without values. -/
  | app (function argument : Ty V)
  /-- Type binder `index` of the enclosing `Scheme`, or parameter `index` of
  the enclosing declaration. Occurs only in scheme bodies and field types. -/
  | bvar (index : Nat)
  /-- A type variable in scope (a skolem), by level: the outermost enclosing
  written binder is `rigid 0`. -/
  | rigid (level : Nat)
  /-- A flexible variable: none in `SemTy`, a metavariable `?v` in `InfTy`, a
  named hole in `Template`. -/
  | var (v : V)
  deriving DecidableEq, Repr

/-- Effects: what calling a function reads. There are no effect rows: at
most one db is live per version, so a call reads nothing or one version. -/
inductive Eff (V : Type) where
  /-- Reads nothing. -/
  | pure
  /-- Reads the db of `version` (a type: a version is a type variable, see
  `Ty.db`). -/
  | reads (version : Ty V)
  /-- Effect binder `index` of the enclosing `Scheme`, such as the effect
  `e` of `map : forall a b e. (a ->{e} b) -> List a ->{e} List b`. -/
  | bvar (index : Nat)
  /-- An effect variable in scope, by level, like `Ty.rigid`. -/
  | rigid (level : Nat)
  /-- A flexible effect variable: a metavariable in `InfEff`, a named hole
  in `TemplateEff`. -/
  | var (v : V)
  deriving DecidableEq, Repr
end

/-- Declarative types: no flexible variables, by construction. -/
abbrev SemTy := Ty Empty
/-- Types during inference: `var id` is metavariable `?id`. -/
abbrev InfTy := Ty Nat
/-- Partial type annotations, as written: `var name` is a named hole (the
surface `_` is a hole with a fresh name). -/
abbrev Template := Ty String

/-- Declarative effects. -/
abbrev SemEff := Eff Empty
/-- Effects during inference. -/
abbrev InfEff := Eff Nat
/-- Partial effect annotations. -/
abbrev TemplateEff := Eff String

/-! ## The one substitution -/

/-- What to put in place of each kind of variable: type variables become
types, effect variables become effects. -/
structure Ty.Subst (V W : Type) where
  bvar : Nat → Ty W
  rigid : Nat → Ty W
  var : V → Ty W
  effBvar : Nat → Eff W
  effRigid : Nat → Eff W
  effVar : V → Eff W

mutual
/-- Replace every variable as `σ` says. Every other variable-replacing
operation on types is an instance of this one. -/
def Ty.subst (σ : Ty.Subst V W) : Ty V → Ty W
  | .prim name => .prim name
  | .arrow domain mode effect codomain =>
      .arrow (domain.subst σ) mode (effect.subst σ) (codomain.subst σ)
  | .con id => .con id
  | .app function argument => .app (function.subst σ) (argument.subst σ)
  | .bvar index => σ.bvar index
  | .rigid level => σ.rigid level
  | .var v => σ.var v

/-- `Ty.subst` on an effect. -/
def Eff.subst (σ : Ty.Subst V W) : Eff V → Eff W
  | .pure => .pure
  | .reads version => .reads (version.subst σ)
  | .bvar index => σ.effBvar index
  | .rigid level => σ.effRigid level
  | .var v => σ.effVar v
end

/-- The substitution that leaves every variable as it is. -/
def Ty.Subst.id : Ty.Subst V V := ⟨.bvar, .rigid, .var, .bvar, .rigid, .var⟩

/-- First `σ`, then `τ`. -/
def Ty.Subst.comp (σ : Ty.Subst U V) (τ : Ty.Subst V W) : Ty.Subst U W :=
  ⟨fun i => (σ.bvar i).subst τ, fun l => (σ.rigid l).subst τ, fun v => (σ.var v).subst τ,
    fun i => (σ.effBvar i).subst τ, fun l => (σ.effRigid l).subst τ,
    fun v => (σ.effVar v).subst τ⟩

/-- The substitution that replaces flexible variables only. -/
def Ty.Subst.ofVars (f : V → Ty W) (g : V → Eff W) : Ty.Subst V W :=
  ⟨.bvar, .rigid, f, .bvar, .rigid, g⟩

/-- Replace flexible variables (monadic bind): type variables by `f`,
effect variables by `g`. -/
def Ty.bind (ty : Ty V) (f : V → Ty W) (g : V → Eff W) : Ty W :=
  ty.subst (.ofVars f g)

/-- `Ty.bind` on an effect. -/
def Eff.bind (effect : Eff V) (f : V → Ty W) (g : V → Eff W) : Eff W :=
  effect.subst (.ofVars f g)

/-- A semantic type, seen at any variable type. -/
def Ty.lift (ty : SemTy) : Ty V :=
  ty.bind Empty.elim Empty.elim

/-- A semantic effect, seen at any variable type. -/
def Eff.lift (effect : SemEff) : Eff V :=
  effect.bind Empty.elim Empty.elim

/-- The substitution that replaces scheme-bound variables: type binder `i`
by `args[i]`, effect binder `i` by `effects[i]`. -/
def Ty.Subst.instantiate (args : List (Ty V)) (effects : List (Eff V)) : Ty.Subst V V :=
  ⟨fun i => args.getD i (.bvar i), .rigid, .var,
    fun i => effects.getD i (.bvar i), .rigid, .var⟩

/-- Replace scheme-bound variables (see `Ty.Subst.instantiate`). -/
def Ty.instantiate (args : List (Ty V)) (effects : List (Eff V)) (ty : Ty V) : Ty V :=
  ty.subst (.instantiate args effects)

/-- The substitution that replaces rigid variables: type levels by `f`,
effect levels by `g`. -/
def Ty.Subst.rigids (f : Nat → Ty V) (g : Nat → Eff V) : Ty.Subst V V :=
  ⟨.bvar, f, .var, .bvar, g, .var⟩

/-- Replace rigid variables (type substitution). -/
def Ty.substRigids (f : Nat → Ty V) (g : Nat → Eff V) (ty : Ty V) : Ty V :=
  ty.subst (.rigids f g)

/-- Turn the levels of a scheme opened at depth `k` back into its binders:
type levels `k, ..., k+n-1` into `bvar 0, ..., bvar (n-1)`, and effect
levels `k+n, ..., k+n+m-1` into effect binders `0, ..., m-1`. -/
def Ty.closeRigids (k n m : Nat) (ty : Ty V) : Ty V :=
  ty.substRigids (fun l => if k ≤ l ∧ l < k + n then .bvar (l - k) else .rigid l)
    (fun l => if k + n ≤ l ∧ l < k + n + m then .bvar (l - k - n) else .rigid l)

/-- The type levels `k, ..., k+n-1`. -/
def rigidBlock (k n : Nat) : List (Ty V) :=
  (List.range n).map fun i => .rigid (k + i)

/-- The effect levels `k, ..., k+n-1`. -/
def effRigidBlock (k n : Nat) : List (Eff V) :=
  (List.range n).map fun i => .rigid (k + i)

mutual
/-- The flexible variables of a type, types and effects alike, in order,
with repetition. -/
def Ty.vars : Ty V → List V
  | .prim _ | .con _ | .bvar _ | .rigid _ => []
  | .arrow domain _ effect codomain => domain.vars ++ effect.vars ++ codomain.vars
  | .app function argument => function.vars ++ argument.vars
  | .var v => [v]

/-- `Ty.vars` of an effect. -/
def Eff.vars : Eff V → List V
  | .pure | .bvar _ | .rigid _ => []
  | .reads version => version.vars
  | .var v => [v]
end

mutual
/-- The number of nodes. A termination measure for unification. -/
def Ty.size : Ty V → Nat
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => 1
  | .arrow domain _ effect codomain => domain.size + effect.size + codomain.size + 1
  | .app function argument => function.size + argument.size + 1

/-- `Ty.size` of an effect. -/
def Eff.size : Eff V → Nat
  | .pure | .bvar _ | .rigid _ | .var _ => 1
  | .reads version => version.size + 1
end

mutual
/-- The type, if it has no flexible variables. -/
def Ty.ground : Ty V → Option SemTy
  | .prim name => some (.prim name)
  | .arrow domain mode effect codomain => do
      some (.arrow (← domain.ground) mode (← effect.ground) (← codomain.ground))
  | .con id => some (.con id)
  | .app function argument => do some (.app (← function.ground) (← argument.ground))
  | .bvar index => some (.bvar index)
  | .rigid level => some (.rigid level)
  | .var _ => none

/-- The effect, if it has no flexible variables. -/
def Eff.ground : Eff V → Option SemEff
  | .pure => some .pure
  | .reads version => do some (.reads (← version.ground))
  | .bvar index => some (.bvar index)
  | .rigid level => some (.rigid level)
  | .var _ => none
end

/-! ## Scope -/

mutual
/-- Rigid levels are below `rigids`, bound type indices below `binders`,
bound effect indices below `effects`. Flexible variables are unconstrained. -/
def Ty.Scoped (rigids binders effects : Nat) : Ty V → Prop
  | .prim _ | .con _ | .var _ => True
  | .arrow domain _ effect codomain =>
      domain.Scoped rigids binders effects ∧ effect.Scoped rigids binders effects ∧
        codomain.Scoped rigids binders effects
  | .app function argument =>
      function.Scoped rigids binders effects ∧ argument.Scoped rigids binders effects
  | .bvar index => index < binders
  | .rigid level => level < rigids

/-- `Ty.Scoped` for an effect. -/
def Eff.Scoped (rigids binders effects : Nat) : Eff V → Prop
  | .pure | .var _ => True
  | .reads version => version.Scoped rigids binders effects
  | .bvar index => index < effects
  | .rigid level => level < rigids
end

mutual
/-- `Ty.Scoped` is decidable, by recursion on the type. -/
def Ty.decScoped (rigids binders effects : Nat) :
    (ty : Ty V) → Decidable (ty.Scoped rigids binders effects)
  | .prim _ | .con _ | .var _ => isTrue (by simp [Ty.Scoped])
  | .arrow domain _ effect codomain =>
      have := Ty.decScoped rigids binders effects domain
      have := Eff.decScoped rigids binders effects effect
      have := Ty.decScoped rigids binders effects codomain
      decidable_of_iff (domain.Scoped rigids binders effects ∧
        effect.Scoped rigids binders effects ∧ codomain.Scoped rigids binders effects)
        (by simp [Ty.Scoped])
  | .app function argument =>
      have := Ty.decScoped rigids binders effects function
      have := Ty.decScoped rigids binders effects argument
      decidable_of_iff (function.Scoped rigids binders effects ∧
        argument.Scoped rigids binders effects) (by simp [Ty.Scoped])
  | .bvar index => decidable_of_iff (index < binders) (by simp [Ty.Scoped])
  | .rigid level => decidable_of_iff (level < rigids) (by simp [Ty.Scoped])

/-- `Eff.Scoped` is decidable. -/
def Eff.decScoped (rigids binders effects : Nat) :
    (effect : Eff V) → Decidable (effect.Scoped rigids binders effects)
  | .pure | .var _ => isTrue (by simp [Eff.Scoped])
  | .reads version =>
      have := Ty.decScoped rigids binders effects version
      decidable_of_iff (version.Scoped rigids binders effects) (by simp [Eff.Scoped])
  | .bvar index => decidable_of_iff (index < effects) (by simp [Eff.Scoped])
  | .rigid level => decidable_of_iff (level < rigids) (by simp [Eff.Scoped])
end

instance (rigids binders effects : Nat) (ty : Ty V) :
    Decidable (ty.Scoped rigids binders effects) := Ty.decScoped rigids binders effects ty

instance (rigids binders effects : Nat) (effect : Eff V) :
    Decidable (effect.Scoped rigids binders effects) :=
  Eff.decScoped rigids binders effects effect

/-- A type at rigid depth `k`: rigid levels below `k`, no bound variables. -/
abbrev Ty.WF (k : Nat) (ty : Ty V) : Prop := ty.Scoped k 0 0

/-- An effect at rigid depth `k`. -/
abbrev Eff.WF (k : Nat) (effect : Eff V) : Prop := effect.Scoped k 0 0

/-! ## Schemes -/

/-- `forall (arity type binders) (effects effect binders). body`; the body
names its type binders `Ty.bvar 0 ... Ty.bvar (arity - 1)` and its effect
binders `Eff.bvar 0 ... Eff.bvar (effects - 1)`. -/
structure Scheme (V : Type) where
  arity : Nat
  effects : Nat
  body : Ty V
  deriving DecidableEq, Repr

/-- A type as a scheme with no binders. -/
def Scheme.mono (ty : Ty V) : Scheme V := ⟨0, 0, ty⟩

/-- The instance at `args` and `effects`: type binder `i` becomes
`args[i]`, effect binder `i` becomes `effects[i]`. -/
def Scheme.inst (scheme : Scheme V) (args : List (Ty V)) (effects : List (Eff V)) : Ty V :=
  scheme.body.instantiate args effects

/-- How many rigid levels opening the scheme takes: one per binder. -/
def Scheme.depth (scheme : Scheme V) : Nat := scheme.arity + scheme.effects

/-- The generic instance at rigid depth `k`: type binders become levels
`k, ..., k + arity - 1`, effect binders the levels after them. -/
def Scheme.skolemize (scheme : Scheme V) (k : Nat) : Ty V :=
  scheme.inst (rigidBlock k scheme.arity) (effRigidBlock (k + scheme.arity) scheme.effects)

/-- `Ty.bind` on the body: replace flexible variables. -/
def Scheme.bind (scheme : Scheme V) (f : V → Ty W) (g : V → Eff W) : Scheme W :=
  ⟨scheme.arity, scheme.effects, scheme.body.bind f g⟩

/-- `Ty.lift` on the body: a semantic scheme, seen at any variable type. -/
def Scheme.lift (scheme : Scheme Empty) : Scheme V :=
  ⟨scheme.arity, scheme.effects, scheme.body.lift⟩

/-- `Ty.substRigids` on the body: replace rigid variables. -/
def Scheme.substRigids (f : Nat → Ty V) (g : Nat → Eff V) (scheme : Scheme V) : Scheme V :=
  ⟨scheme.arity, scheme.effects, scheme.body.substRigids f g⟩

/-- A scheme at rigid depth `k`: rigid levels below `k`, bound indices below
the binder counts. -/
abbrev Scheme.WF (k : Nat) (scheme : Scheme V) : Prop :=
  scheme.body.Scoped k scheme.arity scheme.effects

/-- `ty` is an instance of `scheme` by arguments well-formed at depth `k`. -/
def Scheme.Instance (k : Nat) (scheme : Scheme V) (ty : Ty V) : Prop :=
  ∃ (args : List (Ty V)) (effects : List (Eff V)),
    args.length = scheme.arity ∧ effects.length = scheme.effects ∧
    (∀ arg ∈ args, arg.WF k) ∧ (∀ effect ∈ effects, effect.WF k) ∧
    scheme.inst args effects = ty

/-- A typing context: entry `i` is the scheme of term variable `var i`, so the
innermost binder comes first. -/
abbrev Ctx (V : Type) := List (Scheme V)

/-- Every scheme in the context is well formed at depth `k`. -/
def Ctx.WF (k : Nat) (ctx : Ctx V) : Prop := ∀ scheme ∈ ctx, scheme.WF k

/-! ## Templates -/

/-- Some assignment of types and effects to the holes completes the template
to `ty`. Holes with the same name get the same type (or effect). -/
def Template.Matches (template : Template) (ty : SemTy) : Prop :=
  ∃ (holes : String → SemTy) (effectHoles : String → SemEff),
    template.bind holes effectHoles = ty

/-- An optional annotation; `none` matches every type. -/
def Template.MatchesOpt : Option Template → SemTy → Prop
  | none, _ => True
  | some template, ty => template.Matches ty

/-! ## Declarations -/

/-- A constructor declaration: `existentials` type variables of its own, and
its field types. In a field type, `bvar 0 ... bvar (params - 1)` are the data
type's parameters and `bvar params ... bvar (params + existentials - 1)` are
the constructor's own variables. A field type has no effect binders: an arrow
in a field is pure or reads a version it names.

The constructor's own variables do not occur in the type it constructs, so
they are *existential*: building a value may pick any types for them, and a
match that takes the value apart learns only that there are some such types
(see the `match` rule of `TypingWith`). In
`type AnyDb = MkAnyDb {w} (Db w)`, with `Db` declaration `d`, `MkAnyDb` is
`⟨1, [.app (.con d) (.bvar 0)]⟩` and has the scheme `forall w. !Db w -> AnyDb`. -/
structure CtorDecl where
  existentials : Nat
  fields : List SemTy
  deriving DecidableEq, Repr

/-- A constructor without variables of its own. -/
def CtorDecl.plain (fields : List SemTy) : CtorDecl := ⟨0, fields⟩

/-- A data type with `params` type parameters and its constructors. Field
types may name any declared type, so recursion and mutual recursion are
allowed.

If `List` is declaration 1, `data List a = Nil | Cons a (List a)` is
`⟨1, [.plain [], .plain [.bvar 0, .app (.con 1) (.bvar 0)]], false⟩`. See
`CtorRef` for more.

`affine`: its values may be used at most once (`Db`, and `AnyDb`, whose field
is a `Db`). Affine types never instantiate type variables, and a declaration
that is not affine has no affine fields (see `Ty.Affine` and
`Signature.data?`). The surface infers it. -/
structure DataDecl where
  params : Nat
  ctors : List CtorDecl
  affine : Bool
  deriving DecidableEq, Repr

/-- An entity type of the database schema, such as `Person`. It has one type
parameter, its version (`Person v`), and no constructors: entities come from
the db, and every value of `Person v` is a row of the `Person` table as it
is at version `v`.

`columns` are the types of its columns, plain values and links to other
entities alike, with the version as `bvar 0`: for
`entity Person { name : String, spouse : Person }`, the columns are
`[String, Person (bvar 0)]`. Columns are named by position (`ColumnIndex`),
like constructors and fields; the surface resolves names. A column is not a
field: a field is fixed when its value is built, while a column can change
from one version to the next, so reading one needs the db (`DbOp.field`). -/
structure EntityDecl where
  columns : List SemTy
  deriving DecidableEq, Repr

/-- A declaration of the signature: a data type or an entity type. -/
inductive Decl where
  | data (decl : DataDecl)
  | entity (decl : EntityDecl)
  deriving DecidableEq, Repr

/-- A program's declarations: type `con i` is declaration `i`. -/
abbrev Signature := List Decl

/-- A resolved constructor name: constructor number `index` of declared type
`type`. Used both to build values (`Expr.ctor`) and as a match pattern
(`Expr.match`). Names are resolved before the core, so a constructor always
says which type it belongs to.

A constructor names a *value*. A *type* is named by its declaration's number,
`Ty.con`, applied to arguments with `Ty.app`. A worked example: the signature

```
[ .data ⟨0, [.plain [], .plain []], false⟩,     -- 0: data Bool     = True | False
  .data ⟨1, [.plain [],
       .plain [.bvar 0, .app (.con 1) (.bvar 0)]], false⟩,
                                                -- 1: data List a = Nil | Cons a (List a)
  .data ⟨1, [.plain [], .plain [.bvar 0]], false⟩, -- 2: data Maybe a  = Nothing | Just a
  .data ⟨2, [.plain [.bvar 0, .bvar 1]], false⟩,   -- 3: data Pair a b = MkPair a b
  .data ⟨1, [⟨1, [.bvar 1, .arrow (.bvar 1) .borrow .pure (.bvar 0)]⟩], false⟩ ]
                                                -- 4: data Pack a = MkPack {s} s (s -> a)
```

declares these types:

| written            | `Ty`                                              |
|--------------------|---------------------------------------------------|
| `Bool`             | `.con 0`                                          |
| `List Int`         | `.app (.con 1) (.prim .int)`                      |
| `List (List Bool)` | `.app (.con 1) (.app (.con 1) (.con 0))`          |
| `Maybe a`          | `.app (.con 2) (.rigid 0)` (`a` at level 0)       |
| `Pair Int Char`    | `.app (.app (.con 3) (.prim .int)) (.prim .char)` |

and these constructors (numbered from 0 in declaration order;
`Signature.ctorScheme` gives the schemes):

| written  | `CtorRef` | scheme                            |
|----------|-----------|-----------------------------------|
| `True`   | `⟨0, 0⟩`  | `Bool`                            |
| `False`  | `⟨0, 1⟩`  | `Bool`                            |
| `Nil`    | `⟨1, 0⟩`  | `forall a. List a`                |
| `Cons`   | `⟨1, 1⟩`  | `forall a. a -> List a -> List a` |
| `Just`   | `⟨2, 1⟩`  | `forall a. a -> Maybe a`          |
| `MkPair` | `⟨3, 0⟩`  | `forall a b. a -> b -> Pair a b`  |
| `MkPack` | `⟨4, 0⟩`  | `forall a s. s -> (s -> a) -> Pack a` |

So `Cons 3 Nil : List Int` is
`.app (.app (.ctor ⟨1, 1⟩) (.lit (.int 3))) (.ctor ⟨1, 0⟩)` (each `.app`
with the notes `false none`, see `Expr.app`), and
`match xs with | Nil => a | Cons h t => b` is
`.match xs [(⟨⟨1, 0⟩, 0⟩, a), (⟨⟨1, 1⟩, 2⟩, b)]` (see `Pattern`).

By convention declaration 0 is always `Bool` (`boolDecl`); the comparison
operators rely on it. -/
structure CtorRef where
  type : DeclId
  index : Nat
  deriving DecidableEq, Repr

/-- A match branch's pattern: the constructor it matches, and how many
variables it binds, which typing requires to be one per field. In the branch
body the fields are the innermost variables, the last field `var 0`: in
`(⟨⟨1, 1⟩, 2⟩, b)`, for `Cons h t => b`, `h` is `var 1` and `t` is `var 0` in
`b`. (Stored, rather than looked up in the signature, so that shifting and
substitution need no signature.) -/
structure Pattern where
  ctor : CtorRef
  binders : Nat
  deriving DecidableEq, Repr

/-! ## Expressions -/

/-- Literals of the built-in types: `()`, integers, characters. -/
inductive PrimLit where
  | unit
  | int (value : Int)
  | char (value : Char)
  deriving DecidableEq, Repr

/-- The database operations. In their types (`DbOp.scheme`), `v` is the
version and `E` an entity type.

Reading:
* `field E i : E v ->{v} column_i v`: read column `i` of an entity, `p.name`.
  It reads the db, so the call has effect `v`.
* `id E : E v -> Int`: an entity's row id, `p.id`. Needs no db, and ids may
  be compared across versions ("the same row?").
* `fold E : Db v -> r ->{v} (E v ->{v} r ->{v} r) ->{v} r`: go through every
  row of `E`, the entry point of every query. Folding is the general way to
  go through rows: `all`, `map`, `filter` and `find` are library functions
  over it (`db.Person.all` is `fold db [] Cons`), so the core needs no
  built-in `List`.

Writing: a write is a *draft* of changes, built without the db, then
persisted in one go.
* `assign E i : E v -> column_i v -> Draft v`: set column `i` of a row.
* `insert E : column_0 v -> ... -> column_n v -> Draft v`: add a row.
* `andThen : Draft v -> Draft v -> Draft v`: both drafts, in order (a later
  assignment to the same column wins).
* `persist : Draft v -> !Db v -> AnyDb`: apply the draft, consuming the db,
  and get the db at a fresh version. -/
inductive DbOp where
  | field (entity : DeclId) (column : ColumnIndex)
  | id (entity : DeclId)
  | fold (entity : DeclId)
  | assign (entity : DeclId) (column : ColumnIndex)
  | insert (entity : DeclId)
  | andThen
  | persist
  deriving DecidableEq, Repr

/-- Built-in operators, all curried. The arithmetic ones are binary, and the
comparisons return `Bool` (declaration 0). -/
inductive PrimOp where
  /-- E.g. `1 + 2`. -/
  | intAdd
  /-- E.g. `1 - 2`. -/
  | intSub
  /-- E.g. `1 < 2`. -/
  | intLt
  /-- E.g. `'a' < 'b'`. -/
  | charLt
  /-- A database operation (see `DbOp`). -/
  | db (op : DbOp)
  deriving DecidableEq, Repr

/-- Versioned values: entities and dbs, the values that belong to a version
of the database. Source programs cannot write them; evaluation creates them
(a program gets its first db as an argument, and its entities by reading).
A tag is the version, as a rigid level (see `RuntimeTyping`). -/
inductive Versioned where
  /-- Row `row` of entity type `entity`, as read at version `tag`. -/
  | entity (entity : DeclId) (row : RowId) (tag : VersionTag)
  /-- The db at version `tag`. -/
  | db (tag : VersionTag)
  deriving DecidableEq, Repr

/-- A polymorphic let's annotation `forall (arity type binders) (effects
effect binders). body`. Unlike a `Scheme`, the body names its binders by
rigid level: at depth `k` the type binders are `rigid k, ...,
rigid (k + arity - 1)` and the effect binders the levels after them. -/
structure PolyAnn (A : Type) where
  arity : Nat
  effects : Nat
  body : A
  deriving DecidableEq, Repr

/-- Map the body, keeping the binder counts. -/
def PolyAnn.map (f : A → B) (ann : PolyAnn A) : PolyAnn B := ⟨ann.arity, ann.effects, f ann.body⟩

/-- Expressions, parametric in the annotation type `A`:
* `Source := Expr Template` — what the programmer wrote;
* `Elab := Expr SemTy` — the same program with every implicit type filled in
  (every annotation is `some`) and the notes on applications written;
* `RuntimeExpr := Expr Empty` — after erasure (every annotation is `none`).

`Expr` is a nested inductive (a match holds a `List` of branches, an
application an `Option` db), so every recursive function on it comes with a
companion on branch lists, defined in the same `mutual` block. -/
inductive Expr (A : Type) where
  /-- A literal: `()`, an integer or a character. -/
  | lit (literal : PrimLit)
  /-- A built-in operator, unapplied: `x + y` is
  `.app (.app (.primOp .intAdd) x ..) y ..`. -/
  | primOp (op : PrimOp)
  /-- A data constructor, unapplied: it takes its fields by `.app`, like
  `Ty.con` takes its arguments by `Ty.app`. See `CtorRef`. -/
  | ctor (ref : CtorRef)
  /-- A term variable, by de Bruijn index: `var 0` is the innermost binder. -/
  | var (index : Nat)
  /-- `fun x => body`, with `param` the optional type annotation on `x`, and
  `mode` how the function takes `x` (`own` written `x : !T`). In `body`, `x`
  is `var 0`. -/
  | lambda (param : Option A) (mode : Mode) (body : Expr A)
  /-- Application `function argument`, with two notes that typing writes for
  `Affine`, which reads them off the elaborated program instead of
  recomputing types (a source program has `false` and `none`):
  * `lent`: the argument is only lent to the function, not given: it is a
    db variable, and the function borrows it (mode `borrow`). The argument
    is then a variable, or, during evaluation, the db it stood for.
  * `via`: the call reads (its function's effect is a version), and
    `some db` is the db it reads through, the innermost db variable of that
    version bound in the current function body; `Affine` checks that `db`
    has not been consumed when the call happens. `none` if the call reads
    nothing, or reads through a db from outside the current function body
    (then the read is an effect of the function, see `TypingWith`). The db
    is a variable, or, during evaluation, the db it stood for. -/
  | app (function argument : Expr A) (lent : Bool) (via : Option (Expr A))
  /-- `let x = rhs in body` (not recursive: `x` is `var 0` in `body` only).
  `none`: a monomorphic let. `some ann`: a let with an explicit scheme; its
  right-hand side is one rigid depth level per binder deeper. -/
  | letIn (ann : Option (PolyAnn A)) (rhs body : Expr A)
  /-- `fix self => body`, monomorphic recursion: in `body`, `self` is `var 0`
  and stands for the whole `fix`. `self` annotates the recursive binder, as
  `param` does a lambda's. -/
  | fix (self : Option A) (body : Expr A)
  /-- `match scrutinee with | pattern => body | ...`. Each branch's pattern
  names the constructor it matches and binds its fields (see `Pattern`); the
  first branch whose pattern is the scrutinee's constructor is taken. Matches
  may be partial (see `Exhaustive`). -/
  | «match» (scrutinee : Expr A) (branches : List (Pattern × Expr A))
  /-- An entity or a db, created by evaluation (see `Versioned`). -/
  | versioned (value : Versioned)
  deriving Repr

/-- A plain application, without notes: what source programs write. -/
abbrev Expr.call (function argument : Expr A) : Expr A := .app function argument false none

/-- Structural induction on `Expr`, with a hypothesis for an application's
`via` db and for every branch body of a `match` (the generated `Expr.rec`
has separate motives for the nested `Option` and `List`). It is the default
eliminator, so a plain `induction expr` uses it; `@[elab_as_elim]` lets it
be applied directly as a term. -/
@[elab_as_elim, induction_eliminator]
theorem Expr.induction {A : Type} {motive : Expr A → Prop}
    (lit : ∀ literal, motive (.lit literal))
    (primOp : ∀ op, motive (.primOp op))
    (ctor : ∀ ref, motive (.ctor ref))
    (var : ∀ index, motive (.var index))
    (lambda : ∀ param mode body, motive body → motive (.lambda param mode body))
    (app : ∀ function argument lent via, motive function → motive argument →
      (∀ db, via = some db → motive db) → motive (.app function argument lent via))
    (letIn : ∀ ann rhs body, motive rhs → motive body → motive (.letIn ann rhs body))
    (fix : ∀ self body, motive body → motive (.fix self body))
    («match» : ∀ scrutinee branches, motive scrutinee →
      (∀ branch ∈ branches, motive branch.2) → motive (.match scrutinee branches))
    (versioned : ∀ value, motive (.versioned value))
    (expr : Expr A) : motive expr :=
  Expr.rec (motive_1 := motive)
    (motive_2 := fun via => ∀ db, via = some db → motive db)
    (motive_3 := fun branches => ∀ branch ∈ branches, motive branch.2)
    (motive_4 := fun branch => motive branch.2)
    lit primOp ctor var lambda app letIn fix «match» versioned
    (fun _ h => nomatch h)
    (fun db hdb _ h => by cases h; exact hdb)
    (fun _ mem => nomatch mem)
    (fun _ _ head tail branch mem => by
      cases mem with
      | head => exact head
      | tail _ mem => exact tail branch mem)
    (fun _ _ body => body)
    expr

/-- Programs as written: annotations are partial (`Template`s). -/
abbrev Source := Expr Template
/-- Elaborated programs: every annotation present and complete. -/
abbrev Elab := Expr SemTy
/-- Erased programs, what evaluation runs: no annotations at all. -/
abbrev RuntimeExpr := Expr Empty

mutual
/-- Decidable equality (`deriving` does not handle nested inductives). -/
def Expr.decEq [DecidableEq A] : (x y : Expr A) → Decidable (x = y)
  | .lit l, .lit l' =>
      if h : l = l' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .primOp o, .primOp o' =>
      if h : o = o' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ctor r, .ctor r' =>
      if h : r = r' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .var i, .var i' =>
      if h : i = i' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .lambda p m b, .lambda p' m' b' =>
      if hp : p = p' then
        if hm : m = m' then
          match Expr.decEq b b' with
          | isTrue hb => isTrue (hp ▸ hm ▸ hb ▸ rfl)
          | isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
        else isFalse (by intro e; cases e; exact hm rfl)
      else isFalse (by intro e; cases e; exact hp rfl)
  | .app f a l v, .app f' a' l' v' =>
      if hl : l = l' then
        match Expr.decEq f f', Expr.decEq a a', Expr.decEqOpt v v' with
        | isTrue hf, isTrue ha, isTrue hv => isTrue (hf ▸ ha ▸ hl ▸ hv ▸ rfl)
        | isFalse hf, _, _ => isFalse (by intro e; cases e; exact hf rfl)
        | _, isFalse ha, _ => isFalse (by intro e; cases e; exact ha rfl)
        | _, _, isFalse hv => isFalse (by intro e; cases e; exact hv rfl)
      else isFalse (by intro e; cases e; exact hl rfl)
  | .letIn n r b, .letIn n' r' b' =>
      if hn : n = n' then
        match Expr.decEq r r', Expr.decEq b b' with
        | isTrue hr, isTrue hb => isTrue (hn ▸ hr ▸ hb ▸ rfl)
        | isFalse hr, _ => isFalse (by intro e; cases e; exact hr rfl)
        | _, isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
      else isFalse (by intro e; cases e; exact hn rfl)
  | .fix s b, .fix s' b' =>
      if hs : s = s' then
        match Expr.decEq b b' with
        | isTrue hb => isTrue (hs ▸ hb ▸ rfl)
        | isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
      else isFalse (by intro e; cases e; exact hs rfl)
  | .match s bs, .match s' bs' =>
      match Expr.decEq s s', Expr.decEqBranches bs bs' with
      | isTrue hs, isTrue hb => isTrue (hs ▸ hb ▸ rfl)
      | isFalse hs, _ => isFalse (by intro e; cases e; exact hs rfl)
      | _, isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
  | .versioned v, .versioned v' =>
      if h : v = v' then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .lit .., .primOp .. | .lit .., .ctor .. | .lit .., .var .. | .lit .., .lambda ..
  | .lit .., .app .. | .lit .., .letIn .. | .lit .., .fix .. | .lit .., .match ..
  | .lit .., .versioned .. | .primOp .., .lit .. | .primOp .., .ctor .. | .primOp .., .var ..
  | .primOp .., .lambda .. | .primOp .., .app .. | .primOp .., .letIn .. | .primOp .., .fix ..
  | .primOp .., .match .. | .primOp .., .versioned .. | .ctor .., .lit ..
  | .ctor .., .primOp .. | .ctor .., .var .. | .ctor .., .lambda .. | .ctor .., .app ..
  | .ctor .., .letIn .. | .ctor .., .fix .. | .ctor .., .match .. | .ctor .., .versioned ..
  | .var .., .lit .. | .var .., .primOp .. | .var .., .ctor .. | .var .., .lambda ..
  | .var .., .app .. | .var .., .letIn .. | .var .., .fix .. | .var .., .match ..
  | .var .., .versioned .. | .lambda .., .lit .. | .lambda .., .primOp ..
  | .lambda .., .ctor .. | .lambda .., .var .. | .lambda .., .app .. | .lambda .., .letIn ..
  | .lambda .., .fix .. | .lambda .., .match .. | .lambda .., .versioned .. | .app .., .lit ..
  | .app .., .primOp .. | .app .., .ctor .. | .app .., .var .. | .app .., .lambda ..
  | .app .., .letIn .. | .app .., .fix .. | .app .., .match .. | .app .., .versioned ..
  | .letIn .., .lit .. | .letIn .., .primOp .. | .letIn .., .ctor .. | .letIn .., .var ..
  | .letIn .., .lambda .. | .letIn .., .app .. | .letIn .., .fix .. | .letIn .., .match ..
  | .letIn .., .versioned .. | .fix .., .lit .. | .fix .., .primOp .. | .fix .., .ctor ..
  | .fix .., .var .. | .fix .., .lambda .. | .fix .., .app .. | .fix .., .letIn ..
  | .fix .., .match .. | .fix .., .versioned .. | .match .., .lit .. | .match .., .primOp ..
  | .match .., .ctor .. | .match .., .var .. | .match .., .lambda .. | .match .., .app ..
  | .match .., .letIn .. | .match .., .fix .. | .match .., .versioned ..
  | .versioned .., .lit .. | .versioned .., .primOp .. | .versioned .., .ctor ..
  | .versioned .., .var .. | .versioned .., .lambda .. | .versioned .., .app ..
  | .versioned .., .letIn .. | .versioned .., .fix .. | .versioned .., .match .. =>
      isFalse (by intro e; cases e)

/-- Decidable equality of optional `via` dbs. -/
def Expr.decEqOpt [DecidableEq A] : (x y : Option (Expr A)) → Decidable (x = y)
  | none, none => isTrue rfl
  | some d, some d' =>
      match Expr.decEq d d' with
      | isTrue hd => isTrue (hd ▸ rfl)
      | isFalse hd => isFalse (by intro e; cases e; exact hd rfl)
  | none, some _ | some _, none => isFalse (by intro e; cases e)

/-- Decidable equality of branch lists. -/
def Expr.decEqBranches [DecidableEq A] :
    (x y : List (Pattern × Expr A)) → Decidable (x = y)
  | [], [] => isTrue rfl
  | (p, b) :: bs, (p', b') :: bs' =>
      if hp : p = p' then
        match Expr.decEq b b', Expr.decEqBranches bs bs' with
        | isTrue hb, isTrue hbs => isTrue (hp ▸ hb ▸ hbs ▸ rfl)
        | isFalse hb, _ => isFalse (by intro e; cases e; exact hb rfl)
        | _, isFalse hbs => isFalse (by intro e; cases e; exact hbs rfl)
      else isFalse (by intro e; cases e; exact hp rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
end

instance [DecidableEq A] : DecidableEq (Expr A) := Expr.decEq

mutual
/-- Map every annotation. -/
def Expr.mapAnn (f : A → B) : Expr A → Expr B
  | .lit literal => .lit literal
  | .primOp op => .primOp op
  | .ctor ref => .ctor ref
  | .var index => .var index
  | .lambda param mode body => .lambda (param.map f) mode (body.mapAnn f)
  | .app function argument lent none =>
      .app (function.mapAnn f) (argument.mapAnn f) lent none
  | .app function argument lent (some db) =>
      .app (function.mapAnn f) (argument.mapAnn f) lent (some (db.mapAnn f))
  | .letIn ann rhs body => .letIn (ann.map (PolyAnn.map f)) (rhs.mapAnn f) (body.mapAnn f)
  | .fix self body => .fix (self.map f) (body.mapAnn f)
  | .match scrutinee branches => .match (scrutinee.mapAnn f) (Expr.mapAnnBranches f branches)
  | .versioned value => .versioned value

/-- `Expr.mapAnn` on every branch body. -/
def Expr.mapAnnBranches (f : A → B) : List (Pattern × Expr A) → List (Pattern × Expr B)
  | [] => []
  | (pattern, body) :: rest => (pattern, body.mapAnn f) :: Expr.mapAnnBranches f rest
end

mutual
/-- Map every annotation, failing if any annotation fails. -/
def Expr.traverseAnn (f : A → Option B) : Expr A → Option (Expr B)
  | .lit literal => some (.lit literal)
  | .primOp op => some (.primOp op)
  | .ctor ref => some (.ctor ref)
  | .var index => some (.var index)
  | .lambda none mode body => do some (.lambda none mode (← body.traverseAnn f))
  | .lambda (some param) mode body => do
      some (.lambda (some (← f param)) mode (← body.traverseAnn f))
  | .app function argument lent none => do
      some (.app (← function.traverseAnn f) (← argument.traverseAnn f) lent none)
  | .app function argument lent (some db) => do
      some (.app (← function.traverseAnn f) (← argument.traverseAnn f) lent
        (some (← db.traverseAnn f)))
  | .letIn none rhs body => do
      some (.letIn none (← rhs.traverseAnn f) (← body.traverseAnn f))
  | .letIn (some ann) rhs body => do
      some (.letIn (some ⟨ann.arity, ann.effects, ← f ann.body⟩) (← rhs.traverseAnn f)
        (← body.traverseAnn f))
  | .fix none body => do some (.fix none (← body.traverseAnn f))
  | .fix (some self) body => do some (.fix (some (← f self)) (← body.traverseAnn f))
  | .match scrutinee branches => do
      some (.match (← scrutinee.traverseAnn f) (← Expr.traverseAnnBranches f branches))
  | .versioned value => some (.versioned value)

/-- `Expr.traverseAnn` on every branch body. -/
def Expr.traverseAnnBranches (f : A → Option B) :
    List (Pattern × Expr A) → Option (List (Pattern × Expr B))
  | [] => some []
  | (pattern, body) :: rest => do
      some ((pattern, ← body.traverseAnn f) :: (← Expr.traverseAnnBranches f rest))
end

mutual
/-- Every annotation of an expression, in order. -/
def Expr.anns : Expr A → List A
  | .lit _ | .primOp _ | .ctor _ | .var _ | .versioned _ => []
  | .lambda none _ body => body.anns
  | .lambda (some param) _ body => param :: body.anns
  | .app function argument _ none => function.anns ++ argument.anns
  | .app function argument _ (some db) => function.anns ++ argument.anns ++ db.anns
  | .letIn none rhs body => rhs.anns ++ body.anns
  | .letIn (some ann) rhs body => ann.body :: (rhs.anns ++ body.anns)
  | .fix none body => body.anns
  | .fix (some self) body => self :: body.anns
  | .match scrutinee branches => scrutinee.anns ++ Expr.annsBranches branches

/-- Every annotation of the branch bodies, in order. -/
def Expr.annsBranches : List (Pattern × Expr A) → List A
  | [] => []
  | (_, body) :: rest => body.anns ++ Expr.annsBranches rest
end

mutual
/-- Forget every annotation. A source program and its elaboration erase to the
same runtime expression, up to the notes on applications, which erasure
keeps. -/
def Expr.erase : Expr A → RuntimeExpr
  | .lit literal => .lit literal
  | .primOp op => .primOp op
  | .ctor ref => .ctor ref
  | .var index => .var index
  | .lambda _ mode body => .lambda none mode body.erase
  | .app function argument lent none => .app function.erase argument.erase lent none
  | .app function argument lent (some db) =>
      .app function.erase argument.erase lent (some db.erase)
  | .letIn _ rhs body => .letIn none rhs.erase body.erase
  | .fix _ body => .fix none body.erase
  | .match scrutinee branches => .match scrutinee.erase (Expr.eraseBranches branches)
  | .versioned value => .versioned value

/-- `Expr.erase` on every branch body. -/
def Expr.eraseBranches : List (Pattern × Expr A) → List (Pattern × RuntimeExpr)
  | [] => []
  | (pattern, body) :: rest => (pattern, body.erase) :: Expr.eraseBranches rest
end

mutual
/-- Add `amount` to every term variable at or above `cutoff`. -/
def Expr.shift (cutoff amount : Nat) : Expr A → Expr A
  | .lit literal => .lit literal
  | .primOp op => .primOp op
  | .ctor ref => .ctor ref
  | .var index => .var (if cutoff ≤ index then index + amount else index)
  | .lambda param mode body => .lambda param mode (body.shift (cutoff + 1) amount)
  | .app function argument lent none =>
      .app (function.shift cutoff amount) (argument.shift cutoff amount) lent none
  | .app function argument lent (some db) =>
      .app (function.shift cutoff amount) (argument.shift cutoff amount) lent
        (some (db.shift cutoff amount))
  | .letIn ann rhs body => .letIn ann (rhs.shift cutoff amount) (body.shift (cutoff + 1) amount)
  | .fix self body => .fix self (body.shift (cutoff + 1) amount)
  | .match scrutinee branches =>
      .match (scrutinee.shift cutoff amount) (Expr.shiftBranches cutoff amount branches)
  | .versioned value => .versioned value

/-- `Expr.shift` on every branch body, under its pattern's binders. -/
def Expr.shiftBranches (cutoff amount : Nat) :
    List (Pattern × Expr A) → List (Pattern × Expr A)
  | [] => []
  | (pattern, body) :: rest =>
      (pattern, body.shift (cutoff + pattern.binders) amount) ::
        Expr.shiftBranches cutoff amount rest
end

mutual
/-- Replace term variable `depth` by `value` (whose free variables are relative
to the outside of `depth` binders) and close the gap. -/
def Expr.substAt : Expr A → Nat → Expr A → Expr A
  | .lit literal, _, _ => .lit literal
  | .primOp op, _, _ => .primOp op
  | .ctor ref, _, _ => .ctor ref
  | .var index, depth, value =>
      if index < depth then .var index
      else if index = depth then value.shift 0 depth
      else .var (index - 1)
  | .lambda param mode body, depth, value =>
      .lambda param mode (body.substAt (depth + 1) value)
  | .app function argument lent none, depth, value =>
      .app (function.substAt depth value) (argument.substAt depth value) lent none
  | .app function argument lent (some db), depth, value =>
      .app (function.substAt depth value) (argument.substAt depth value) lent
        (some (db.substAt depth value))
  | .letIn ann rhs body, depth, value =>
      .letIn ann (rhs.substAt depth value) (body.substAt (depth + 1) value)
  | .fix self body, depth, value => .fix self (body.substAt (depth + 1) value)
  | .match scrutinee branches, depth, value =>
      .match (scrutinee.substAt depth value) (Expr.substAtBranches branches depth value)
  | .versioned value', _, _ => .versioned value'

/-- `Expr.substAt` on every branch body, under its pattern's binders. -/
def Expr.substAtBranches :
    List (Pattern × Expr A) → Nat → Expr A → List (Pattern × Expr A)
  | [], _, _ => []
  | (pattern, body) :: rest, depth, value =>
      (pattern, body.substAt (depth + pattern.binders) value) ::
        Expr.substAtBranches rest depth value
end

/-- Replace the innermost bound variable `var 0` by `value`: `body[value/x]`
for the body of a binder `x`, as in beta reduction. -/
def Expr.subst1 (body value : Expr A) : Expr A := body.substAt 0 value

/-- Replace the innermost `values.length` bound variables by `values`, the
last value for `var 0`: a match branch's body with its fields filled in. Each
value's free variables are relative to the outside of all those binders. -/
def Expr.substMany (body : Expr A) : List (Expr A) → Expr A
  | [] => body
  | value :: rest => (body.substAt rest.length value).substMany rest

/-- The head of an application spine and its arguments, in order (the notes
on the applications are dropped). -/
def Expr.spine : Expr A → Expr A × List (Expr A)
  | .app function argument _ _ =>
      let headArgs := function.spine
      (headArgs.1, headArgs.2 ++ [argument])
  | expr => (expr, [])

/-- Apply `head` to `args` in order, without notes: `head a b c`. Inverse of
`Expr.spine` on note-free spines. -/
def Expr.apps (head : Expr A) (args : List (Expr A)) : Expr A :=
  args.foldl .call head

/-- The body of the first branch whose pattern is for constructor `ref`. -/
def Expr.findBranch (ref : CtorRef) (branches : List (Pattern × Expr A)) : Option (Expr A) :=
  (branches.find? (·.1.ctor == ref)).map (·.2)

end EPL
