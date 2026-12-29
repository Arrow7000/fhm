# EPL kernel contract

EPL is a cleanroom, explicitly polymorphic research language. It does not
import the FHM language or inference stack. `lake build EPL` checks every
definition, proof and test; nothing is assumed beyond Lean's three standard
axioms, which the build verifies for the headline theorems. The design of its
database, dbs as values with a version in their type, is in
[docs/versioned-db.md](../docs/versioned-db.md); this file is about how the
language and its proofs are set up.

## The language

- Contexts contain rank-1 type schemes; variable uses instantiate them
  implicitly.
- An unannotated `let` is monomorphic.
- A polymorphic `let` writes its exact `forall` prefix. Written schemes never
  acquire inferred binders.
- `fix` binds its recursive binder monomorphically. There are no recursive
  binding groups, no implicit generalisation and no polymorphic recursion.
- Annotations on lambda parameters and `fix` binders are optional, and any
  annotation may be partial: it may contain named holes. Holes with the same
  name within one annotation stand for the same type. The surface `_` is a
  hole with a fresh name.
- Inference returns a program's *least* typing: every omitted binder type and
  every hole must be determined, but an effect that nothing constrains is
  `pure`, and a mode `borrow` (`IsLeastTyping`). Unknowns
  introduced only to instantiate a scheme are not part of the elaboration and
  need not be determined (a use of `forall a. Int` is accepted).

## Types

There is one type syntax, `Ty V`, parametric in what its flexible variables
are:

| Type | Flexible variables | Used for |
|---|---|---|
| `SemTy = Ty Empty` | none | declarative types |
| `InfTy = Ty Nat` | metavariables `?id` | inference |
| `Template = Ty String` | named holes | source annotations |

An arrow `Ty.arrow domain mode effect codomain` says how the function takes its
argument (`Mode`: borrowed, owned, or at a mode variable) and what calling it
reads (`Eff`: nothing, a version, or an effect variable). Modes and effects have
variables of the same kinds as types, and one `Ty.Subst` acts on all three.

Two further kinds of variable are natural numbers at every `V`:

- `bvar i` is bound by the enclosing `Scheme` (de Bruijn index). It occurs
  only in scheme bodies: in contexts and in data declarations.
- `rigid l` is a type variable in scope, named by *level*: the binders of
  the written schemes enclosing a source position are levels `0, 1, ...`,
  outermost first.

Source annotations name type variables by level, so no source term is ever
re-indexed, and checking a scheme with `n` binders at depth `k` uses the
levels `k, ..., k + n - 1` with no freshness side conditions.

Every operation that replaces variables (`bind`, `lift`, `instantiate`,
`substRigids`, `closeRigids`) is an instance of one traversal, `Ty.subst`.
It is not capture-avoiding; the lemmas that commute a substitution with
`instantiate` ask for images without bound variables.

## Data types

A program is a `Signature` (a list of data and entity declarations) and an expression; the
signature is a parameter of every judgment and of evaluation. Declaration
`i` is the type constructor `Ty.con i`. Types are applied with binary
`Ty.app`, and kinds are not checked: an ill-kinded type such as `Bool Int`
is a type without values. A declaration lists its constructors (`CtorDecl`):
each has some type variables of its own (`existentials`) and field types over
the declaration's parameters, the constructor's own variables (`bvar`s, in
that order) and any declared types, so recursive and mutually recursive types
are allowed. A declaration is well formed (`DataDecl.WF`) when every field
type mentions only those variables; the constants of an ill-formed
declaration have no type.

A constructor's own variables do not occur in the type it builds, so they are
existential: `type AnyDb = MkAnyDb {w} (Db w)` gives
`MkAnyDb : forall w. Db w -> AnyDb`. Building a value may pick any type for
`w`; a match on it learns only that there is one.

Constructors are named by `CtorRef ⟨type, index⟩`; names are resolved
before the core, so a constructor always says which type it belongs to. A
constructor `C_i : forall params existentials_i. fields_i -> T params` is an expression
(`Expr.ctor`) applied to its fields by ordinary application, like `Ty.con` is
applied by `Ty.app`. It is first class, and typing treats it like a variable
with a closed scheme.

`match scrutinee [(pattern, body), ...]` lists branches with explicit
patterns: a constructor and a number of binders, one per field, the last
field innermost (`Cons h t => b` binds `h` as `var 1` and `t` as `var 0`).
The count is stored so that shifting and substitution need no signature.
Typing requires at least one branch, every pattern a constructor of the
scrutinee's type `T args` binding one variable per field, and each body of
type `r` with `fields_i[args, existentials]` added to the context. A branch
is not a function of its fields: no closure per arm, and a branch's type is
the match's. Matches may be partial
and may repeat a pattern; the first matching branch is taken. A match with no
branches is not typable: its type would be unconstrained.

A constructor's own variables become fresh rigid levels
`k, ..., k + existentials - 1` for its branch, which is checked at that depth
(as `letPoly` checks its right-hand side), and the result type `r` must be
well formed at the outer depth `k`. That premise is the escape check: no
branch can return a value whose type mentions its hidden types. In inference,
`r` is a metavariable at level `k`, and Rémy levels already forbid solving it
(or any metavariable of the context) to a type that mentions a deeper level.
The typing of running programs takes a branch Kripke style, for every choice of
the hidden types at every deeper depth; the fresh levels are turned into that
form by the same type substitution as for `letPoly`.

Exhaustiveness is separate from typing, as in FHM: `Exhaustive sig e` says
every match in `e` covers every constructor of the type its patterns name.
Progress assumes both typing and exhaustiveness.

Evaluation does not consult the signature. A constructor applied to values
is a value, and a match whose scrutinee is a constructor value steps to the
first branch for that constructor, with the fields substituted for its
pattern's variables (`Expr.substMany`).

## Declarative typing

`TypingWith sig Det k ctx locals eff src elab ty`: at rigid depth `k`, in `ctx`,
in a function body that reads `eff` and has bound the first `locals`
variables, source `src` has type `ty`, and `elab` is `src` with every implicit
type filled in and a note on each application: how the argument is passed, and
which db the call reads through. Expressions are parametric in their
annotations: `Source = Expr Template` and `Elab = Expr SemTy`.
The relation takes a side condition `Det` on explicit lets, which gives two
judgments from one set of rules:

- `Typing` imposes no condition.
- `Elaborates` imposes `Determined`: no other completion of a polymorphic
  signature's holes lets its right-hand side check. Later uses could not
  tell apart completions that mention the scheme's own binders, so
  `let f : forall a. _ -> a -> a = fun z y => y in f True True` is typable
  but does not elaborate. A signature without binders is an ordinary partial
  annotation, which later uses may determine.

An explicit let checks its right-hand side once, generically, at the fresh
levels, and binds exactly the completed scheme in its body. There are no
scoping premises on source annotations: an annotation with an out-of-scope
variable matches no well-formed type.

`Affine` is separate from typing, like `Exhaustive`: an elaboration uses each db
at most once, and lends or reads through it only while it is live.

## Running programs

Evaluation runs the elaboration, against a `DbStore` that holds the current
state of the database only, and never looks at annotations or notes. Reading a
row of a version that is not current is *stuck*, so "never gets stuck" includes
"never reads stale data".

Two judgments type running programs. `RuntimeTyping` is about types only: its
single `let` rule asks the right-hand side to have every instance of the bound
scheme at every deeper rigid depth, so weakening and value substitution need no
type-level reasoning. `Owned` (`Spec/Owned.lean`) is the invariant that the
safety proof carries: the same, plus what the code holds, that is, how each
variable may still be used and whether the current db has been used up.

## Inference

Inference state is a dense table `MStore = List MEntry`: entry `i` holds
`?i`'s sort (type, effect or mode), its level and, once solved, its solution. Solutions mention only
unsolved metavariables, so resolving a type is one lookup per metavariable.
The table's length is the allocation frontier.

Metavariables carry Rémy-style levels (as in OCaml): a metavariable at
level `L` may only be solved to a type whose rigid variables are below `L`,
and binding it lowers the metavariables of its solution to `L`. This is the
whole rigid-escape check.

Unification is Robinson's algorithm with the table as its solved form. It
recurses structurally on fuel that is internal and proved sufficient, so
`decide` evaluates it and `MStore.unify` takes no fuel argument.

`inferAt` recurses structurally on the source. For an explicit let with `n`
binders at depth `k` it allocates the annotation's holes at level `k + n`,
infers the right-hand side at depth `k + n`, unifies, and then requires
every metavariable left in the completed scheme to be at level `k` or
below. A hole still at an inner level could equally have been one of the
scheme's own binders, so the signature is ambiguous. Other unknowns created
inside the right-hand side are kept and may be determined by later code.

Whether an argument is lent, and which db a call reads through, may depend on
types that are only known later. So `inferAt` records each application as a
`PendingCall`, decided as soon as the types make the answer certain: at every
explicit let, for the calls of its right-hand side, and at the end
(`decideCalls`).

`inferIn` runs `inferAt`, decides the calls that are left, and from then on
solves nothing: it checks that nothing is ambiguous, that no type variable
stands for an affine type, and that only dbs are owned; gives effects and modes
that nothing constrains their defaults; and accepts if the program's type and
every annotation are ground. `infer` is `inferIn` for a closed program, and
`inferProgram` for one that gets a db.

Inference stops at the first error. An `InferError` is a reason and the path
from the program's root to the expression it concerns; reasons carry only
what the source does not show, such as the two types of a mismatch and the
`UnifyError` (clash, occurs check or escape) inside them. Error values are not
part of the specification: the theorems say only when inference fails, and
which error it reports is unconstrained.

## Theorems

| Theorem | Statement |
|---|---|
| `infer_eq_ok_iff`, `inferProgram_eq_ok_iff` | inference returns a result exactly when it is the program's least typing and nothing was found ambiguous |
| `infer_eq_ok_iff_of_noAffine` | without affine types (so without dbs), and with every signature that has binders written out, nothing is ambiguous: inference accepts exactly the programs with a least typing |
| `infer_complete`, `inferProgram_complete` | inference accepts every program with a least typing whose signatures are `Settled` and that is not `Ambiguous`: if it reports an ambiguity, there is one |
| `infer_eq_error_iff` | inference rejects exactly the programs without a least typing, and those in which it finds something ambiguous (`IsAmbiguity`) |
| `infer_type_safety` | an accepted, exhaustive, affine closed program never gets stuck |
| `program_no_stale_reads` | the same for a program with a db, against any well-formed store: every read sees current data |
| `evaluate`, `evaluateProgram` | infer, check and run; returns a typed value or a typed term that can still step, or why it did not run |
| `inferIn_ok`, `inferIn_error` | the same as the first two, for any context |
| `inferAt_spec` | a successful run is sound and principal; after a failed one, the program has no typing, or the holes of a signature are not `Settled` |
| `decideCalls_spec` | deciding calls loses no typing |
| `MStore.unify_sound`, `MStore.unify_complete` | the result's models are exactly the input's models that equate the two types (also for effects and modes) |
| `checkAffine_iff`, `Expr.exhaustive_iff` | the checks decide the relations |
| `infer_run_erase`, `program_run_erase` | what inference fills in does not affect what a program computes |
| `TypingWith.owned` | an affine elaboration is `Owned` |
| `Config.step`, `Config.progress` | every step keeps a safe configuration, and a safe configuration is a value or can step |
| `Eval.step?_sound`, `Eval.step?_complete`, `Eval.Step.deterministic` | the executable evaluator is the step relation |

## How the proofs are organised

A *valuation* gives every metavariable a semantic type, effect or mode. It
*models* a store when it gives each allocated metavariable something of its sort
that is well formed at its level, and satisfies every solution. Each store operation is
specified by how it changes the set of models, and `inferAt_spec` is one
induction on the source proving `InferSpec`:

- on success, `InferPost`: the store stays safe and only grows, levels only
  decrease, every model of the result that makes the pending calls right
  (`Pending.Ok`) is a model of the input under which the program elaborates as
  inferred (soundness), and every typing under a model of the input is the
  inferred one under some such extension of that model (principality); and every
  model of the result at all is a loose typing (`LooseTyping`), one that writes
  down what must hold of the dbs instead of requiring it;
- on failure, the program has no typing under any model of the input, or
  only ones in which the holes of a signature are not `Settled`.

An ambiguity is reported when deciding the calls stops too early. The models of
the store are then a set of loose typings that disagree about every call that
is still undecided (`contested_models`), which is what `Settled` and `Ambiguous`
are about.

On the runtime side, `Config` holds all along a run: the store is well formed,
the program is `Owned` at the current version, and its links are to rows that
exist.

| File | Contents |
|---|---|
| `Syntax.lean` | types, effects, modes, schemes, templates, declarations, expressions |
| `Typing.lean` | `TypingWith`, `Typing`, `Elaborates`, `RuntimeTyping`, `Exhaustive` |
| `Affine.lean`, `AffineCheck.lean` | the relation `Affine`, and its check |
| `Runtime.lean` | the store, values, the step relation, the executable evaluator |
| `Programs.lean` | where programs start, and well-formed stores |
| `Unify.lean` | the metavariable store and unification |
| `Infer.lean` | `inferAt`, deciding calls, `inferIn`, `infer` and `inferProgram` |
| `Least.lean` | the order on typings, `IsLeastTyping`, `IsAmbiguity` |
| `Show.lean` | printing elaborations with their notes |
| `Spec/Syntax.lean` | laws of `Ty.subst` and its instances |
| `Spec/Types.lean` | applied types, affinity and modes under substitution, instances of schemes, declarations |
| `Spec/Eval.lean` | the evaluator agrees with the step relation |
| `Spec/Affine.lean` | the affinity check decides `Affine` |
| `Spec/Exhaustive.lean` | the exhaustiveness check, and preservation of exhaustiveness |
| `Spec/Owned.lean`, `Spec/OwnedSubst.lean` | the invariant `Owned`; moving values, substitution and calls |
| `Spec/Declarative.lean` | regularity; an affine elaboration is `Owned` |
| `Spec/Safety.lean`, `Spec/Start.lean` | configurations: they step to configurations, never get stuck, and checked programs start in one |
| `Spec/Models.lean` | valuations, models and store invariants |
| `Spec/Unify.lean` | unification is sound, complete, safe and anchored |
| `Spec/Store.lean` | allocation and instantiation |
| `Spec/Pending.lean` | what pending calls ask, and that deciding them loses nothing |
| `Spec/Ambiguous.lean`, `Spec/AmbiguousTests.lean` | loose typings; when a program is ambiguous, without mentioning inference; examples |
| `Spec/Contested.lean` | what inference is stuck on is really open |
| `Spec/InferSpec.lean` | the `InferPre`/`InferPost`/`InferSpec` contract |
| `Spec/InferLet.lean`, `Spec/Infer.lean` | the explicit-let case, and `inferAt_spec` |
| `Spec/Least.lean`, `Spec/Resolve.lean` | the order on typings; the end of inference |
| `Spec/Erase.lean` | types, modes and notes do not affect evaluation |
| `Theorems.lean` | the headline theorems, `evaluate` and `evaluateProgram` |
| `Tests.lean`, `DbTests.lean` | executable checks |

## Surface language

`EPL/Surface/` is an unverified front end (`lake build EPLSurface`) with
FHM's syntax: `type` declarations (a constructor names its own type variables
like a function head does: `type Pack a = MkPack {s} s (s -> a)`; a pattern may
name them for its arm, `MkPack {t} x f`, and otherwise they cannot be named
there), top-level `let`s and a final expression,
function heads `let f {a} (x : a) y : R = ...`, `_` and `?a` holes, `\x -> e`,
`if`, `+ - < ::`, pairs, lists, strings (`List Char`) and `match` with nested
patterns. It stops at the first error, reported as a typed error with a
source span. `runToString` runs a program end to end through `evaluate`.

Lowering (`Lower.lean`) produces the core term and signature:

- The prelude declares `Bool`, `Db`, `AnyDb` and `Draft` (declarations 0 to 3), `List` and `Pair`; the sugar
  denotes their constructors.
- The bindings of a block may come in any order and are sorted by use. A
  binding that mentions itself becomes a `fix`; mutual recursion is rejected.
- A binding with any annotation becomes an explicit `let` whose signature is
  its head (missing parts are fresh holes); one without is a monomorphic `let`.
  In a program with a db, a function without `{...}` gets the signature that
  inference finds for it, so it works at every version
  (`Surface/Generalise.lean`).
- Matches compile to nested core matches on one constructor at a time.
  Constructor patterns are checked against their arity, and unreachable arms
  are rejected. A case no arm covers is left out of the core match, so
  `evaluate` rejects the program as not exhaustive; the lowering records the
  constructor and where it is missed, for the error message.
- An `Origin` tree of the core term's shape records each node's source span,
  so an `InferError`'s path leads to the source. A mismatch at an application
  is reported at its argument (parameter type against argument type), or at
  its function if that is not a function.
- Each `Origin` node also records what the core node is in the source: the
  value of a surface expression, a use of a name or an infix operator, or the
  binder of a variable. Lowering lists every name the source defines with the
  binder it stands for, and the type names, type variables, pattern
  constructors and pattern `::`s it mentions.

Types for editors come from inference itself: `inferWithTypes` also returns a
`TypeTree`, the type of every core node in the term's shape
(`infer` is its first half). A
node's type is the one at the same path in the `TypeTree` as its `Origin`, so
`Lowering.symbols` gives each defined name its binder's type, and each use and
expression its own. Spans stay out of the core term. Types and constructors
show their declaration, and type variables what binds them.

Doc comments (`--- text` or `/-- text -/`) are FHM's: a run of them documents
the `let`, type or constructor it comes before, and one before anything else
is an error. The lexer keeps comments aside, and `frontEnd` attaches each doc
comment to the names it documents, for hover at the definition and its uses.

The `epl` executable (`lake build epl`) runs a file (`epl [run] [--fuel N]
file.epl`, printing each top-level binding's type and the program's, then its
value, as `fhm run` does), checks it (`epl check`), or prints editor JSON
(`epl diagnose`, the shape `fhm diagnose` prints: the first error, symbols
with types and docs, and tokens). The editor extension in `editors/vscode`
highlights `.epl` files, shows their first error, shows types and docs on
hover, goes to definitions, and runs files (`EPL: Run File`).
`EPL/examples/playground.epl` is a tour.

| File | Contents |
|---|---|
| `Surface/Syntax.lean` | the surface AST, with spans |
| `Surface/Lex.lean` | the lexer, and comments with their doc text |
| `Surface/Parse.lean` | the parser (recursive descent, FHM's layout rules) |
| `Surface/Generalise.lean` | signatures for functions that have none |
| `Surface/Lower.lean` | name resolution, binding order, pattern compilation, origins |
| `Surface/Run.lean` | the pipeline, symbols for editors, printing of types, values and errors |
| `Surface/Main.lean` | the `epl` executable |
| `Surface/Tests.lean` | whole-program tests, including one per error kind |
| `Surface/DbTests.lean` | the same for programs with a db |
