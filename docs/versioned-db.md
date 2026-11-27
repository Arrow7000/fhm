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
   an effect is a single type, not a set or row. So an effect can be
   represented as a `Ty`: a new constant `pure`, or the version itself.
   Effect variables, schemes, unification, levels and the escape check
   then all carry over unchanged. _Rules out:_ `getName`, `fs`,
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
    (`DataDecl.AffineClosed`, checked by `Signature.decl?`). `List (Db v)`
    is not itself affine, but has no values, since `Cons` can't be
    instantiated at `Db v`.
3b. **Effects in `Typing`.** Arrows with effects, expression effects with
    discharge, version generalisation (and so how versions are told apart
    from types), defaulting to pure.
3c. **`Affine`.** At most once, no capture, borrowed and owned parameters,
    liveness at effect points.
3d. **Db primitives and the versioned store.** Entity types and field
    reads, queries, `persist`; the no-stale-reads theorem.
4. **Surface syntax.**
