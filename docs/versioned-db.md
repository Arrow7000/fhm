# Versioned database values: design notes

Exploration notes (started 2026-11-20). Nothing here is implemented yet
except where marked (see Plan).

## Goal

```
import db0 from Schema                          -- db0 : Db v0
let car = db0.Car.find(pred)                    -- car : Car v0
let (MkAnyDb {v1} db1) = persist newCar db0     -- db0 is consumed; db1 : Db v1
let other = db1.Car.find(pred2)                 -- other : Car v1
car == other                                    -- type error: Car v0 vs Car v1
```

- A database value is **affine**: a mutation consumes it and returns a new
  one. Reads do not consume it.
- Entities carry the **version** of the db they were read from. Entities of
  different versions have different types, so they cannot be compared. This
  removes the reference-vs-value equality question: within one version, two
  entities with the same id are equal in every respect, so `==` can be
  implemented as an id comparison. Across versions, the only meaningful
  questions are "same row?", asked explicitly with `a.id == b.id`, and
  comparisons of primitive fields (`a.name == b.name`), which carry no
  version.
- Columns and links (`.name` vs `.wife`) are not distinguished, in either
  the surface or the core language.

## Decisions so far

1. **Versions are brands, not counts.** What matters is _which_ snapshot an
   entity came from, not how many writes happened. Counting (`v(n+1)`) breaks
   on conditional writes (`if c then persist db x else db`), loops, helpers
   whose number of writes changes, and two independent dbs (both `v(0)`), and
   needs arithmetic in unification. A version is just a type variable:
   `Db v`, `Person v` are ordinary phantom type parameters, and comparability
   is ordinary type equality. This already works in EPL today.
2. **A mutation mints a fresh brand via an existential constructor.**
   `type AnyDb = MkAnyDb {w} (Db w)`, `persist : {v t} Draft t -> Db v -> AnyDb`
   (rank 1). Matching on `MkAnyDb db` introduces `w` as a fresh rigid type
   variable; the match's result type must not mention it (escape check).
   `let (MkAnyDb {w} db1) = e in rest` is a bind whose continuation must
   work for every version. This avoids both
   rank-n types and impredicativity (`AnyDb` is an ordinary type, so it can
   instantiate `foldr`'s `b`).
3. **Entities of a consumed db can't be read.** Field access on a
   `Person v` requires a live `Db v` in scope: `p0.name` is sugar for a read
   through `db0`. After `let! db1 = persist db0 ...`, there is no live
   `Db v0`, so `p0.name` is an error (with a quick fix: read it before the
   write). This rejects "time travel" queries such as
   `p0.friends.filter(.firstname == p1.firstname)` without any dependency
   analysis. An entity value is just `(id, brand)`, so `.id` needs no db and
   works anywhere: `p0.id == p1.id` is the explicit cross-version identity
   check. Primitive results (`String`, `Int`, ...) are unbranded and survive.
4. **Hoisting.** `p0.name` _means_ "the name as of v0", so reading it before
   the write is its correct implementation. Start with the consistent error
   plus an editor quick fix; implicit hoisting can come later as sugar (it
   breaks down at lambdas and function boundaries).
5. **Backend: current state only.** As-of queries (system-versioned tables,
   Datomic-style) would let v0 entities live forever, but Postgres has no
   built-in support and history across schema changes is painful. A possible
   later upgrade: if a program's db values are one `REPEATABLE READ`
   transaction, the runtime could keep undo images of its own writes and
   answer as-of-v0 queries itself. The error in (3) would then turn into a
   feature without breaking any program.

## Background

- **Existentials, Haskell-style.** `data T = forall w. C (F w)`: the payload
  is fully usable after a match; only _which type_ `w` is stays hidden.
  Unlike Lean's `∃` in `Prop` (no eliminating into data at all, forced by
  proof irrelevance), anything whose type doesn't mention `w` can be
  returned. The constructor's type is rank 1 (`C : {w} F w -> T`); the rank-2
  part is built into the `match` typing rule (Läufer & Odersky 1994).
- **The escape check** in the declarative rules is a scoping condition: the
  branch is typed one rigid level deeper, and the result type must be well
  formed at the outer level. In inference, Rémy levels already reject
  outer metavariables being solved to inner rigids (EPL does this today for
  annotations: "a type variable would escape its scope").
- **Impredicative** = instantiating a type variable with a quantified type.
  Hindley–Milner is predicative; wrapping the quantifier in a data type
  keeps it that way.
- **Precedents:** `runST` (Launchbury & Peyton Jones 1994), GhostCell
  (invariant brands), Ghosts of Departed Proofs; Wadler's `let!` in "Linear
  types can change the world!" (1990) and Odersky's "Observers for linear
  types" (1992) for read-only use of a linear value; Rust's `&'a Db` with
  `Person<'a>` (a borrow plus a projection; lifetimes give liveness, not
  distinctness, because of subtyping); Clean's uniqueness types (threading
  style: `usize :: *{#e} -> (Int, *{#e})`).

## Reads and closures (discussion 2026-11-23..26)

Why reads need a live db: an entity value is just `(id, brand)`, and `.name`
reads the backend's _current_ state. After a write the backend is at v1, so
a read through a v0 entity would return v1 data labelled v0 (mislabelled
data). Time travel is the related case of a v0 query that depends on v1 data,
which could only be answered by hoisting into the past information known
only in the future. Both are ruled out by the same check: no v0 read runs
after the write.
Columns and links stay indistinguishable for users, so this holds for every
field.

Agreed so far:

- **Affinity.** `Db` (and any declaration with a field mentioning an affine
  type, e.g. `AnyDb`) is affine. Affine types never instantiate type
  variables (otherwise `dup db0`); this is a kind restriction and belongs in
  `Typing`. How values are used (at most once, nothing after a consume) is a
  separate `Affine` relation, like `Exhaustive`.
- **Implicit db.** Reads through an entity need "the `Db v` of the entity's
  version"; users don't pass the db for them. Resolution is by brand: every
  db value has its own version, so the choice is always unique, and a
  consumed one is rejected by `Affine`. No type classes needed.
- **Borrowed by default, owned when marked** (2026-11-27). A `Db v`
  parameter is borrowed: the function may start queries with it and pass
  it on to borrowing functions, but not write through it, return it or
  store it. Writers mark the parameter as owned, `!Db v`, which moves the
  argument into the call. Reads are far more common than writes, so the
  common case needs no syntax. Precedents: Swift's `borrowing`/`consuming`
  parameters (borrowing by default), Hylo's default borrow and `sink`;
  Rust is the reverse (moves by default, `&` borrows).
- `let!` sugar dropped: `let (MkAnyDb {w} db1) = persist db0 draft` already
  works.
- Rejected: a separate `Query v a` monad (the whole language compiles to
  queries anyway); Rust-style `&Db` borrows and lifetimes. (A borrowed db
  used inside a lambda becomes that lambda's effect, see below, so borrows
  never need lifetimes.)

The problem is code that runs later: a closure that reads, created before a
write and called after it.

```
let getName = p => p.name             -- a closure holding db0
let fs = [p => p.name, p => p.email]
let friendCount = (n : String) => db.Person.find(.name == n).friends.length
let! db1 = persist db0 draft
getName p0; (head fs) p0; friendCount "Ann"   -- all stale reads
```

Options weighed: forbid capturing the db (rejects `people.map(p => p.name)`);
borrow rules plus second-class parameters (works, rejects some programs);
resolve "the live db" dynamically at call time (unsound unless types say
which version a closure needs); effects on arrows.

**Direction: effects on arrows.** `A ->{v} B`: calling the function reads
version v, so a live `Db v` must exist at the call. Holding a `Person v0`
needs nothing; _using_ it does. Because only one db is live at a time, an
effect is just "pure" or "reads version v" (no rows, no handlers). Writes are
not effects: they consume the db. To keep annotations away from users, an
arrow written without an effect means _the effect of the caller_ (Frank,
Lindley/McBride/McLaughlin 2017), so `map {a b} (f : a -> b) (xs : List a)`
is effect-polymorphic with no syntax; unannotated code has effects inferred.

What this covers:

- `people.map(p => p.name)`: `map` takes on the callback's effect `{v0}`;
  fine while `db0` is live.
- `getName`, `friendCount`, `fs`: their types carry `{v0}`
  (`fs : List (Person v0 ->{v0} String)` is monomorphic, so no
  impredicativity), and calling them after the write is a type error ("read
  it before the write").
- Named version-polymorphic functions, `{v} Person v ->{v} String`, work at
  whichever version is live where they are called.
- `let n = db0.Person.count()`: `n : Int` has no effectful arrow, so it
  runs right there. The Haskell-style rule (a `let` whose right-hand side is
  a lambda defers the implicit parameter, otherwise it is resolved at once)
  is not needed: the type says it.
- Higher-order writes, `update p0 (p => p.name) db0` where `update` writes
  and then calls its callback: the call has effect `{v0}` (the callback's,
  by the caller's-effect convention), and its arguments are evaluated, so
  `db0` is moved into the call, before the call itself happens. At that
  point `db0` is no longer live, so the call is rejected. No extra rule:
  liveness is checked at the call, and passing an argument is a move.

Effects make borrow lifetimes, second-class parameters and separate
implicit-parameter schemes unnecessary. Still not covered: a callback meant to run at
a version created inside the callee (`f : {w} Person w ->{w} String`) needs
rank-2 types; rare, and avoidable by returning data instead.

Settled 2026-11-27: the liveness check lives in `Affine`, which reads each
effect point off the elaborated term (typing first, affinity on top of it);
effects that nothing constrains default to pure. Syntax comes after the
type system is settled. The consolidated design is in the next section.

## The design, part by part (2026-11-27)

The guarantee: **a well-typed, affine-checked program never reads stale
data.** Every read of a `v` entity happens while the backend is at `v`.
Below, each part comes with the program it rules out (why it's necessary).
The argument after the list is why the parts together are enough.

Types (`Typing`):

1. **Versions are rigid type variables** (done). `Db v`, `Person v`; a
   write returns `AnyDb = MkAnyDb {w} (Db w)`, and matching on it gives a
   fresh `w`. _Rules out:_ comparing `car0 == car1`, or mixing versions
   in one query.
2. **Affine types can't instantiate type variables.** A type is affine if it
   is `Db v` or a declared type with a field of affine type (`AnyDb`). The
   rule is decidable from the declarations. _Rules out:_ `dup db0`,
   `[db0, db0]`, `id db0`. _Cost:_ generic tuples can't hold a db; declare
   a wrapper type (`MkAnyDb {w} (Db w) a`).
3. **Effects on arrows.** `A ->{e} B`, where `e` is `pure` or a version `v`
   ("calling this reads `v`"). Since there is only ever one db (part 11),
   an effect is a single version, not a set or row. Effects are their own
   small syntax (pure, reads a version, or an effect variable), so a type
   never contains an effect except on an arrow; schemes bind effect
   variables separately from type variables. _Rules out:_ `getName`, `fs`,
   `friendCount` called after a write.
4. **Effects of expressions, and discharge.** Effects exist so that reads
   which run _later_ (inside a lambda) are checked where the lambda is
   _called_. Reads that run right where their db is in scope are checked
   there instead. An expression's effect is what evaluating it reads and
   is not served from inside it:

   - a field read `p.f` with `p : Person v` has effect `v`;
   - a call has the callee's arrow effect;
   - a lambda is pure, and its body's effect goes on its arrow;
   - a binder of type `Db v` (a lambda parameter, `let`, or match field)
     **discharges** `v`: the reads in its scope are served by that db, so
     they don't propagate outwards.

   Like `try`/`catch`: the db binder's scope is the `try`, and the binder
   catches the reads in its scope that aren't under a lambda; `Affine` then
   checks each of those against the db's liveness (part 10). For example
   `main (db0 : !Db v0) = let n = p0.name; let (MkAnyDb {v1} db1) =
   persist d db0; p1.name` has a _pure_ arrow: the `v0` read is caught by
   `db0`, the `v1` read by `db1`. _Rules out:_ nothing on its own. It is
   what makes the rest typable: without it `main` would read both `v0`
   and `v1`, which one effect can't say, and `v1` would escape through
   the effect.

5. **Version generalisation.** A `let` whose right-hand side is a lambda
   is generalised over its free version and effect variables (not over
   ordinary types, which stay explicit). `let getName = p => p.name` gets
   `{v} Person v ->{v} String` and works before and after a write. This
   is much simpler than generalising types: versions are phantom and
   erase (no dictionaries), levels already say which variables are local,
   and always generalising keeps the elaboration unique. It needs inference
   to know which variables are versions (decided in step 3a). `fs` stays
   monomorphic: list elements are never polymorphic. _Needed for
   usability only_: users shouldn't have to think about versions.
   _Built 2026-12-28 in the surface, not in the typing rules_: a function
   without `{...}` gets the signature that inference finds for it, and the
   core checks it like a written one. So the core's `let` rules, and the
   theorems about them, are unchanged. If the definition doesn't check at
   that signature it keeps one type, as before.
6. **Caller's-effect convention + inference** (Frank). An unannotated arrow
   in a signature gets the function's own effect variable, so `map` is
   effect-polymorphic with no syntax. Effects of lambdas are inferred by
   unification. An effect that nothing constrains defaults to `pure`; any
   choice would behave the same, because effects erase. _Needed for
   usability only_, not soundness: users never write effects.
7. **Entities are schema types.** Field access is a primitive with effect
   `v`, for columns and links alike; `.id` is pure. Starting a query from
   the db (`db0.Person.all`) is a **borrowing use** of `db0`, as is passing
   it to a borrowed `Db v` parameter: it needs `db0` live but doesn't
   consume it. Inside a lambda, a borrowing use of an outer db is not a
   capture; it puts `v` on the lambda's arrow, like a read
   (`byName (db : Db v) = n => db.Person.find(.name == n)` has the inner
   type `String ->{v} Person v`). _Rules out:_ nothing; without it no
   query could start, and query helpers couldn't name their version.

Affinity (`Affine`, over the elaborated term, like `Exhaustive`):

8. **At most once.** A variable of affine type is consumed at most once:
   passed as an argument, returned, put in a constructor, or matched on.
   Match arms are alternatives, so each arm may consume it. _Rules out:_
   `persist a db0; persist b db0`.
9. **No capture.** Lambdas and `fix` can't mention an affine variable from
   outside, except for borrowing uses (part 7), which become effects.
   _Rules out:_ `let f = d => persist d db0` called twice. _Consequence:_
   an owned `!Db` parameter comes **last**. `d => db => persist d db`
   captures nothing, while `db => d => ...` would capture `db`. With that,
   partial application never stores a db in a closure. Borrowed
   parameters can go anywhere: partially applying one only yields a `{v}`
   arrow. (Rust has no currying; a closure that moves a value in becomes
   `FnOnce`, recorded in its type. Single-use arrows couldn't go through
   `map` and friends, so we take the ordering rule instead.)
10. **Liveness at effect points.** Every place where an effect `v` is
   discharged (a read, an effectful call, an observing use) must have its
   `Db v` binder not yet consumed. "Not yet" follows the runtime's
   evaluation order: a call's arguments are evaluated (owned ones moved)
   before the call happens, and a borrowed argument must stay live for the
   whole call. _Rules out:_ `p0.name` after the write, and
   `f (persist d db0) p0.name`. It also rules out `update p0 (p => p.name) db0`,
   because `db0` is moved in before the call's effect point.

Program:

11. **One db.** A program receives one `Db v0` (`v0` rigid) and gets
    others only from writes. Two databases would make effects sets of
    versions; that is out of scope.

Semantics (for the theorem):

12. **A versioned store.** A runtime configuration is a store (current tag
    plus rows) and an expression. An entity value is `(id, tag)`. A field
    read whose tag isn't the store's current tag is _stuck_. `persist`
    updates the rows, mints a new tag and returns
    `MkAnyDb (db newTag)`. Type safety (no stuck states) then **is** "no
    stale reads".

Why the parts are enough (sketch of the theorem):

- Reads happen only at effect points (12).
- By (3), (4) and (7), every effect point is either discharged by a `Db v` binder
  in the same function body, or recorded on the enclosing arrow.
- Arrows carry their effect through every use (types), so a recorded
  effect becomes an effect point of whoever calls the function. By
  induction, every read is accounted for at some discharging binder.
- (10) makes that binder live at that moment.
- Invariant: a live `Db v` has the store's current tag.
  - Writes consume the old db (8), and the new one has the new tag (12).
  - Nothing duplicates a db: not by use (8), not in closures (9), and not
    hidden in polymorphic containers (2).
- So every read sees the current tag.

Deliberately not needed: rank-n types, impredicativity, borrow lifetimes,
second-class parameters, implicit parameters or type classes, a query or
transaction monad.

Known costs:

- A callback meant to run at a version created inside the callee needs
  rank 2; return data instead.
- A function that takes `Db v` and hands back the same `Db v` can't also
  run a `v`-reading callback (refinable later).
- Owned dbs come last in parameter lists, and dbs can't go in generic
  tuples.

The one fiddly proof point: `infer_unique` ("an accepted program has
exactly one elaboration") must become "exactly one, up to effects nothing
constrains, which are `pure`". The heaviest proof work is preservation for
`Affine` (a substitution lemma for consumed and live variables) and the
store invariant.

## Core representation (3b–3d, written 2026-11-27, revised 2026-12-10)

How the parts above become core definitions. Statements first, then
inference and proofs for all of 3a–3d together. Revised after review: effects
got their own syntax, ownership moved onto the arrow, entities became their
own kind of declaration, the write became drafts and `persist`, and the
markers became notes on applications.

### Types (3b)

- `Ty.arrow domain mode effect codomain` (in `EPL/Syntax.lean`):
  - `mode : Mode` is `borrow`, `own`, or a mode variable: whether the
    function takes ownership of its argument. `persist`'s db parameter is
    `own`, written `!Db v` in the surface. Modes have their own variables,
    like effects: `Mode.bvar` (a scheme's mode binders), `Mode.rigid` (mode
    variables in scope, by level) and `Mode.var` (metavariables and holes).
    During inference an unknown function applied to something gets a mode
    metavariable, and one that nothing decides becomes `borrow`.
  - **Mode polymorphism** (decided 2026-12-18): a scheme can bind modes, so
    `apply f db = f db` has the type
    `forall m. (!m Db v -> T) -> !m Db v -> T` and consumes `db` exactly
    when `f` does. `!m T` is "taken at `m`": owned if `m` is. Inside
    `apply`, `db` is taken at the rigid mode `m`, so the body must work
    both ways: it may lend `db` or pass it on at `m` (the call `f db` is
    noted `⟨at m⟩`), but not consume it outright. Surface convention, for
    later: every unwritten mode on an affine parameter in a signature is the
    signature's one implicit mode binder, callbacks and the function's own
    parameters alike. For a function without callbacks that is the same as
    "nothing written = borrow": a body that works for every `m` is exactly
    one that works when it borrows, and callers default `m` to `borrow`.
  - **The kind rule for modes** (`Ty.ModesOk`, decided 2026-12-18): an
    arrow that owns its argument, or takes it at a mode variable, has an
    affine domain. `!Int -> Int` and `forall a. !a -> a` are ruled out.
    Inference rejects them with `ownNotAffine`, and uses the rule to fix
    the mode of any arrow whose domain is known not to be affine to
    `borrow`.
  - `effect : Eff V` is `pure`, `reads version` (a version is a type), or an
    effect variable. `Eff` is defined together with `Ty`, with its own
    variables: `Eff.bvar` (a scheme's effect binders, separate from its type
    binders), `Eff.rigid` (effect variables in scope, by level) and
    `Eff.var` (metavariables and holes). So `List pure` can't be written.
- Schemes bind `arity` types, `effects` effects and `modes` modes. Opening
  one at depth `k` gives its type binders levels `k, ...`, its effect
  binders the levels after them, then its mode binders: all three share the
  level counter, so typing still has one depth `k`.
- Built-in declarations by convention, like `Bool` at 0
  (`Signature.HasDb`): `Db` (1) is affine with one parameter and no
  constructors; `AnyDb = MkAnyDb {w} (Db w)` (2) is affine; `Draft` (3) is
  not affine, with one parameter and no constructors. The db operations are
  typed only in signatures that follow the convention.
- A signature entry is `Decl.data` (parameters, constructors, `affine`) or
  `Decl.entity` (columns). An entity type has one parameter, its version,
  and no constructors; its columns mention the version as `bvar 0`
  (`.name : String`, `.spouse : Person v`; columns and links alike) and are
  not affine. Columns are numbered, like constructors and fields.
- Constructor schemes own their affine fields (`MkAnyDb : {w} !Db w -> AnyDb`)
  and borrow the rest, so `map Just xs` still works. Constructor and
  operator arrows are pure unless their scheme says otherwise.
- Numbers that name things have aliases: `DeclId`, `ColumnIndex`, `RowId`,
  `VersionTag`.

### Typing (3b)

`TypingWith sig Det k ctx locals eff src elab ty` (in `EPL/Typing.lean`),
with two new indices:

- `locals : Nat`: how many of `ctx`'s innermost entries were bound in the
  current function body. A lambda's body starts at 1 (its parameter); a
  `let`, a `fix` binder or a match's fields add to it.
- `eff : SemEff`: what evaluating the expression reads, other than through
  a local db. Not part of the type: values never have effects, evaluating
  does. A lambda's body's `eff` goes on its arrow.

**Notes on applications.** `Expr.app function argument passing via`: typing
writes two notes that `Affine` reads (a source program has `.own` and
`.pure`):

- `via : Via` says which db the call reads through:
  - `.pure`: none, the call reads nothing;
  - `.db (var i)`: the call reads version `v` (its function's effect is
    `reads v`) and variable `i` is the innermost local `Db v`;
  - `.caller`: the call reads, but there is no local `Db v`. The read is then
    a read of the whole function body (`v = eff`), and whoever calls the
    function supplies the db.
- `passing : SemMode` says how the argument is passed:
  - `.own`: given (also for every argument that is not affine);
  - `.borrow`: lent. The function borrows a `Db u` argument, which must be
    a variable. If that variable is not local, lending it reads `u`
    (`eff = reads u`); it is not a capture. An affine variable that is not
    local can only be lent, never given away;
  - `.rigid m`: the function takes a `Db u` at mode variable `m`, and the
    argument is a local db variable (`TypingWith.appAt`). It is lent or
    given as `m` turns out to be, so `Affine` treats it as both.

`Expr.showNotes` (in `EPL/Show.lean`) prints an elaborated program with its
notes, as `p.age⟨via db0⟩`, `⟨via caller⟩`, `⟨lent⟩` and `⟨at m⟩`.

"Innermost" makes the choice deterministic: only `let db = db0` gives two
variables of the same version, and the newer one is the live one.

A lambda's mode is written in the source: `fun (x : !T) => ...` owns `x`.
Without `!`, the lambda borrows `x` or takes it at a mode variable in scope,
whichever its use needs (so `apply`'s `fun f => fun db => f db` fits its
signature), but never owns it: a lambda without `!` where an owning one is
expected is rejected (`unwrittenOwn`). The elaboration records the mode.

Rules: a lambda is typed with `locals = 1` and its body's effect `e` goes
on its arrow (`paramTy ->{e} bodyTy`); the lambda itself has any `eff`.
`let`, `fix` and `match` keep `eff` and add their binders to `locals`. A
match's `eff` must be well formed at the outer depth, like its type (the
escape check). Reads come from applying operators (3d), so the rules
themselves need no read case.

### Affinity (3c)

`Affine sig before elab after` (in `EPL/Affine.lean`), over the elaborated
term, like `Exhaustive`. `before`/`after` give each variable a `Usage`:
`unrestricted` (not affine), or `affine` with an `Access`: `borrowed`
(kept live from outside the current function body: a borrowed parameter,
or any affine variable from outside the body), `owned consumed` (bound in
the body, consumed or not yet), or `atMode m consumed` (a parameter taken
at mode variable `m`: it may be lent, or passed on once at `m`, but not
consumed outright). It knows which variables are affine from the
recorded parameter and `let` types (an unannotated `let` now elaborates
with its type, `some ⟨0, 0, 0, ty⟩`) and the constructors' field types, and
checks, in evaluation order (function, then argument, then the call; a
let's right-hand side, then its body; a match's scrutinee, then one arm):

- an owned affine variable is _consumed_ at most once: as an argument that
  isn't lent, as a let's right-hand side, as a match scrutinee, or as a
  result; a borrowed one never;
- a call's `via` db and a lent db are live when the call happens;
- a lambda or `fix` body sees every affine variable from outside as
  borrowed (lending one there became an effect);
- arms are alternatives: each may consume what the match hasn't.

### Operators and store (3d)

- `PrimOp.db op` with `DbOp.scheme sig` (`v` the version):
  - `field E i : {v} E v ->{v} col_i[v]` (read a column or link);
  - `id E : {v} E v -> Int` (the row id; compare across versions);
  - `fold E : {v r} Db v -> r ->{v} (E v ->{v} r ->{v} r) ->{v} r`
    (the entry point: go through the rows; `all`, `map`, `find`, ... are
    library functions over it). Every arrow after the lent db reads `v`,
    because the partial application `fold db` holds the db; a user lambda
    gets this from typing, an operator's scheme has to say it;
  - drafts: `assign E i : {v} E v -> col_i[v] -> Draft v`,
    `insert E : {v} col_0[v] -> ... -> col_n[v] -> Draft v`,
    `andThen : {v} Draft v -> Draft v -> Draft v`;
  - `persist : {v} Draft v -> !Db v -> AnyDb` (the write).
- Versioned values `Versioned.entity E row tag` and `Versioned.db tag`
  (`Expr.versioned`). A **tag is a rigid level**: entity
  `E row l : E (rigid l)`, `db l : Db (rigid l)`. A `persist` mints the next
  level, so runtime depth grows by one per write.
- `DbStore` (in `EPL/Runtime.lean`): current tag, fresh tag, rows per
  entity (column values; a read re-tags the links it returns).
  `Step : Store → Expr → Store → Expr → Prop`, run on the elaborated
  program; only `persist` changes the store.
  - A `field` read steps only if the entity's tag is current, and
    otherwise is **stuck**. So does `fold`, for its db.
  - Calling a function replaces each `.caller` note in its body (outside
    nested lambdas) with the call's own note (`Expr.answer`): the reads that
    the body left to its caller now go through the caller's db, as a Koka
    handler answers the operations of the code it runs.
  - A draft builder applied to values is a value (the draft); `persist`
    with the current db applies it, moves `current` to a fresh tag and
    returns `MkAnyDb (db fresh)`.
- Headline theorem: a program that elaborates at type
  `Db (rigid 0) ->{own, pure} T`, is `Affine` and exhaustive, applied to
  `db 0` with a store at tag 0, never gets stuck. So every read sees
  current data.

### Proof plan for no stale reads (proposed 2026-12-10)

`program_no_stale_reads` (in `EPL/Theorems.lean`): a whole program
(`inferProgram`, its db `var 0 : !Db v0`) that is accepted, exhaustive and
`Affine`, run against a well-formed store at version 0, never gets stuck.

1. **Start.** Elaborates → `RuntimeTyping` of the elaboration, and
   substituting the db value `db 0` for `var 0` keeps it typed.
2. **Preservation.** Each step keeps the term typed, at a depth that grows by
   one per `persist` (the fresh version is a new rigid level). New cases:
   `fold`, `persist`, field reads (the store is well formed), and beta
   answering the body's reads (`Expr.answer`).
3. **Progress**, which needs one invariant beyond typing, **runtime
   affinity**: `Affine` extended to db *values*. The db at the current
   version may be consumed once, and lent or read through only before that;
   a db at an old version occurs only inside closures, and only lent. With
   it, every read, query or write that is about to happen goes through the
   current db: a read `p.age` at the top of the term has effect `v`, the
   program body reads nothing, so the call is noted `via db`, and runtime
   affinity makes that db the current one.

What this needed in the definitions (2026-12-15):

- **Evaluation runs the elaborated program** (`Eval.Step` over any
  `Expr A`, ignoring annotations). Runtime affinity has to know which binders
  are affine, which only the annotations say; `RuntimeTyping` requires that
  they say it correctly.
- **A closure holding an old db cannot be called.** A lambda whose body
  lends a db value of version `v` (it was a db from outside the lambda when
  typed) must read `v` (`RuntimeTyping.lambda`). After a write, calling it
  needs a live db of `v`, and there is none.

What stating the theorems exactly needed (2026-12-28):

- **A recursive definition reads only inside functions** (`TypingWith.fix`).
  `let f = let c = db.P.count in \x -> if x < 1 then c else f (x - 1)`
  counted again at every recursive call, also after `db` was used up, and `f`'s
  type `Int -> Int` didn't say that it reads: a stale read that every check
  accepted. Now it is an error (`readInRecursion`).
- **Matching is instantiating**: a type argument of a matched value is never
  affine, so no db can be taken out of a `Maybe (Db v)`.
- **A stored function's db moves with its version** (`Expr.retag`): a function
  in a column that lends a db reads the version it was read at.
- **The store's functions are checked too**: a well-formed store's values are
  exhaustive and affine, and its links point to rows that exist.
- **Completeness has an exception**: a program with a least typing is accepted,
  unless inference finds a read or a signature ambiguous
  (`InferErrorReason.IsAmbiguity`).
- **`fix` is never at an affine type.** Unfolding puts a copy of the whole
  `fix` at each use of its binder.

### Deferred, all usability rather than soundness

- Inference: effects that nothing constrains default to pure;
  `infer_unique` becomes "unique up to those".
- A draft can't yet link a row it inserts.

## Plan

1. **Existential type variables in constructors** (done 2026-11-23, proved):
   `type Pack a = MkPack {s} s (s -> a)`. Matching on such a constructor makes
   its variables fresh rigids one level deeper, and the result must be well
   formed at the outer level. A pattern may name the hidden types,
   `MkPack {t} x f`; otherwise they can't be named in the arm (messages and
   hover show the declaration's name, primed if it is taken).
2. **Match arms bind their fields** (done 2026-11-23, proved): a pattern is
   a constructor plus a binder count, not a function of the fields.
Each of the following steps writes the declarative rules for review, then
inference and proofs, before the next starts. Surface syntax comes last.

3a. **Affine types** (rules written 2026-11-27, for review): a declaration
    flag `affine`; a type is affine if its head is an affine declaration;
    every instantiation of type variables (`Scheme.InstanceIn`) uses
    non-affine types; a non-affine declaration has no affine fields
    (`DataDecl.AffineClosed`, checked by `Signature.data?`). `List (Db v)`
    is not itself affine, but has no values, since `Cons` can't be
    instantiated at `Db v`.
3b. **Effects in `Typing`.** Arrows with effects, expression effects with
    discharge, version generalisation (and so how versions are told apart
    from types), defaulting to pure.
3c. **`Affine`.** At most once, no capture, borrowed and owned parameters,
    liveness at effect points.
3d. **Db primitives and the versioned store.** Entity types and field
    reads, queries, `persist`; the no-stale-reads theorem.
4. **Surface syntax** (written 2026-12-28, for review). See the next section.

## Surface syntax

A tour is in [`EPL/examples/database.epl`](../EPL/examples/database.epl);
`EPL/Surface/Lower.lean` says how each form is lowered.

| written | means |
|---|---|
| `entity Person { name : T, boss : Maybe Person }` | a table; links leave out the version |
| `db0` | the program's db, `!Db v0`, if it declares an entity |
| `p.name`, `p.id` | read a column or link; the row id |
| `db.Person.all`, `.count`, `.filter f`, `.map f`, `.fold init step` | queries, all folds in the core |
| `Person { name = e, ... }` | the draft of a new row |
| `p.name := e` | the draft of a change |
| `andThen d1 d2`, `persist d db` | join drafts; write one, using up `db` |
| `!Db v -> T`, `(db : !Db v)`, `!db` | the function takes its db |
| `A ->{v} B`, `A ->{} B` | calling it reads version `v`; reads nothing |

What a signature leaves out:

- a callback's effect is the signature's one implicit effect variable, `e`;
- the function's own effect is inferred from its definition;
- if a callback takes a db without `!`, it and the function's own unmarked dbs
  share one implicit mode variable, `m`.

If several entities have a column `name`, `p.name` needs the type of `p` to be
known from the code before it (a query's callback knows its row's type);
otherwise it is an error that asks for an annotation.
