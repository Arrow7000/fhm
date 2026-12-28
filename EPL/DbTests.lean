import EPL.AffineCheck
import EPL.Runtime
import EPL.Show

/-!
# Database tests

Core programs that use a database: how inference writes the notes, every
rejection that effects, ownership and affinity add, and evaluation through
the versioned store. The surface has no db syntax yet, so the programs are
core terms, built with the helpers below.

The signature follows the conventions (`Bool`, `Db`, `AnyDb`, `Draft` at
0–3) and declares one entity, `Person { age : Int }`, at 4, and `Maybe a =
Nothing | Just a` at 5. A program gets
its db as the parameter of an explicit `main : forall v. !Db v -> T`.
-/

namespace EPL.DbTests

def sig : Signature :=
  [.data boolDecl, .data dbDecl, .data anyDbDecl, .data draftDecl, .entity ⟨[.prim .int]⟩,
    .data ⟨1, [.plain [], .plain [.bvar 0]], false⟩]

/-! ## Building programs -/

def app (function argument : Source) : Source := .call function argument
def apps (function : Source) (args : List Source) : Source := args.foldl app function
def lam (body : Source) : Source := .lambda none .borrow body
/-- `fun (x : type) => body`. -/
def lamAt (type : Template) (body : Source) : Source := .lambda (some type) .borrow body
/-- `fun (x : !type) => body`. -/
def lamOwnAt (type : Template) (body : Source) : Source := .lambda (some type) .own body
def lamOwn (body : Source) : Source := .lambda none .own body
def int (n : Int) : Source := .lit (.int n)
def plus (left right : Source) : Source := apps (.primOp .intAdd) [left, right]

/-- `p.age`. -/
def age (p : Source) : Source := app (.primOp (.db (.field 4 0))) p
/-- `fold db init step` over the people. -/
def foldPeople (db init step : Source) : Source := apps (.primOp (.db (.fold 4))) [db, init, step]
/-- A draft that inserts a person of age `n`. -/
def insertAge (n : Int) : Source := app (.primOp (.db (.insert 4))) (int n)
/-- `persist draft db`. -/
def persist (draft db : Source) : Source := apps (.primOp (.db .persist)) [draft, db]

def intT : Template := .prim .int
def arrow (domain codomain : Template) : Template := .arrow domain .borrow .pure codomain
def arrowOwn (domain codomain : Template) : Template := .arrow domain .own .pure codomain
def personT (version : Template) : Template := Ty.entity 4 version

/-- `let main : forall v. !Db v -> T = rhs in 0`: the db program `rhs`, with
`v` at level 0. -/
def main (resultTy : Template) (rhs : Source) : Source :=
  .letIn (some ⟨1, 0, 0, arrowOwn (Ty.db (.rigid 0)) resultTy⟩) rhs (int 0)

/-- `let pick : forall a. Unit -> a = fix self => fun u => self u in body`: a
value of any type, for programs that are only type-checked. -/
def withPick (body : Source) : Source :=
  .letIn (some ⟨1, 0, 0, arrow (.prim .unit) (.rigid 0)⟩) (.fix none (lam (app (.var 1) (.var 0))))
    body

/-! ## Checking -/

/-- Why inference rejects a program. -/
def rejection (src : Source) : Option InferErrorReason :=
  match infer sig src with
  | .error error => some error.reason
  | .ok _ => none

/-- Why the affinity check rejects an accepted program. -/
def affineRejection (src : Source) : Option AffineErrorReason :=
  match infer sig src with
  | .ok result =>
      match checkAffine sig [] result.elaboration with
      | .error error => some error.reason
      | .ok _ => none
  | .error _ => none

/-- Accepted by inference and by the affinity check. -/
def accepted (src : Source) : Bool :=
  match infer sig src with
  | .ok result => (checkAffine sig [] result.elaboration).toBool
  | .error _ => false

mutual
/-- The notes of every application, in evaluation order: `(passing, via)`,
the db given as its variable. -/
def notes : Elab → List (SemMode × Via Nat)
  | .lambda _ _ body | .fix _ body => notes body
  | .app function argument passing via =>
      notes function ++ notes argument ++
        [(passing, via.map fun | .var index => index | _ => 0)]
  | .letIn _ rhs body => notes rhs ++ notes body
  | .match scrutinee branches => notes scrutinee ++ notesBranches branches
  | _ => []

def notesBranches : List (Pattern × Elab) → List (SemMode × Via Nat)
  | [] => []
  | (_, body) :: rest => notes body ++ notesBranches rest
end

/-- The notes of an accepted program's elaboration. -/
def notesOf (src : Source) : Option (List (SemMode × Via Nat)) :=
  (infer sig src).toOption.map (notes ·.elaboration)

/-! ## Reading -/

/-- `main db = fold db 0 (fun p acc => acc + p.age)`: the sum of the ages. -/
def total : Source :=
  main intT (lamOwn (foldPeople (.var 0) (int 0) (lam (lam (plus (.var 0) (age (.var 1)))))))

#guard accepted total
-- In evaluation order: `fold db` lends the db; `+ acc` is pure; `p.age`
-- reads, but inside the callback, with no db of its own, so its caller
-- supplies one; `(fold db) 0` and `(...) step` read through `db`,
-- which is variable 0 in `main`'s body.
#guard notesOf total =
  some [(.borrow, .pure), (.own, .db 0), (.own, .pure), (.own, .caller), (.own, .pure),
    (.own, .db 0)]

/-- A function that reads through a db from outside its body:
`main db = let sumFrom n = fold db n (fun p acc => acc) in sumFrom 1`. The
inner function lends `db`, which is not its own, so it reads `v`. -/
def outerLend : Source :=
  main intT (lamOwn (.letIn none
    (lam (foldPeople (.var 1) (.var 0) (lam (lam (.var 0)))))
    (app (.var 0) (int 1))))

#guard accepted outerLend
-- `fold db` lends the outer db (the inner function reads `v`, so the reads
-- inside it go through its caller's db), and
-- the call `sumFrom 1` reads `v` through `db`, which is variable 1 in `main`'s
-- body under the `let`.
#guard notesOf outerLend =
  some [(.borrow, .pure), (.own, .caller), (.own, .caller), (.own, .db 1)]

/-! ## Writing -/

/-- `main db = persist (insert 40) db`. -/
def addPerson : Source := main (.con 2) (lamOwn (persist (insertAge 40) (.var 0)))

#guard accepted addPerson

/-- Persisting twice through the same db. -/
def persistTwice : Source :=
  main (.con 2) (lamOwn (.letIn none (persist (insertAge 1) (.var 0))
    (persist (insertAge 2) (.var 1))))

#guard affineRejection persistTwice = some .consumedTwice

/-- A function that only borrows its db cannot persist through it:
`let f : forall v. Db v -> AnyDb = fun db => persist (insert 1) db`. -/
def persistBorrowed : Source :=
  .letIn (some ⟨1, 0, 0, arrow (Ty.db (.rigid 0)) (.con 2)⟩) (lam (persist (insertAge 1) (.var 0)))
    (int 0)

#guard affineRejection persistBorrowed = some .consumeBorrowed

/-- Lending the db after persisting it: `main db = let a = persist (insert 1)
db in fold db 0 (fun p acc => acc)`. -/
def foldAfterPersist : Source :=
  main intT (lamOwn (.letIn none (persist (insertAge 1) (.var 0))
    (foldPeople (.var 1) (int 0) (lam (lam (.var 0))))))

#guard affineRejection foldAfterPersist = some .lendConsumed

/-- Reading an entity after persisting its db (time travel):
`main db = let p = fold db (pick ()) (fun p acc => p) in let a = persist
(insert 1) db in p.age`. -/
def readAfterPersist : Source :=
  withPick (main intT (lamOwn
    (.letIn none (foldPeople (.var 0) (app (.var 1) (.lit .unit)) (lam (lam (.var 1))))
      (.letIn none (persist (insertAge 1) (.var 1)) (age (.var 1))))))

#guard affineRejection readAfterPersist = some .readConsumed

-- The same read before the write is fine.
#guard accepted (withPick (main intT (lamOwn
    (.letIn none (foldPeople (.var 0) (app (.var 1) (.lit .unit)) (lam (lam (.var 1))))
      (age (.var 0))))))

/-! ## Rejected by inference -/

-- A read with no db for it: `let f : forall v. Person v -> Int = fun p =>
-- p.age`. The arrow is written pure, and `f` has no db of `v`.
#guard rejection (.letIn (some ⟨1, 0, 0, arrow (personT (.rigid 0)) intT⟩) (lam (age (.var 0))) (int 0)) =
  some (.readWithoutDb (.reads (.rigid 0)))

-- Reading two versions: `let f : forall v w. Person v -> Person w ->{v} Int
-- = fun p q => p.age + q.age`.
#guard rejection (.letIn
    (some ⟨2, 0, 0, arrow (personT (.rigid 0))
      (.arrow (personT (.rigid 1)) .borrow (.reads (.rigid 0)) intT)⟩)
    (lam (lam (plus (age (.var 1)) (age (.var 0))))) (int 0)) =
  some (.effectMismatch (.reads (.rigid 0)) (.reads (.rigid 1))
    (.clash (.rigid 1) (.rigid 0)))

-- A borrowed `AnyDb` cannot be lent on: only a db variable can.
-- `main db = g (MkAnyDb db)` with `g : AnyDb -> Int` borrowing.
#guard rejection (.letIn (some ⟨0, 0, 0, arrow (.con 2) intT⟩) (lam (int 0))
    (main intT (lamOwn (app (.var 1) (app (.ctor ⟨2, 0⟩) (.var 0)))))) =
  some (.cannotLend (.con 2))

-- Which db a read goes through is unknown: in `main db = (pick ()).age`, the
-- entity's version is not determined, and it could be `db`'s.
#guard rejection (withPick (main intT (lamOwn (age (app (.var 1) (.lit .unit)))))) =
  some .ambiguousRead

-- A db cannot instantiate a type variable: `id db`.
#guard rejection (.letIn (some ⟨1, 0, 0, arrow (.rigid 0) (.rigid 0)⟩) (lam (.var 0))
    (main (Ty.db (.rigid 0)) (lamOwn (app (.var 1) (.var 0))))) =
  some (.affineInstantiation (Ty.db (.rigid 0)))

-- `Bool` is not an entity type.
#guard rejection (app (.primOp (.db (.field 0 0))) (.ctor ⟨0, 0⟩)) = some .unknownDbOp

-- A recursive db: `fix db => db` at type `Db Int`.
#guard rejection (.fix (some (Ty.db intT)) (.var 0)) = some (.affineFix (Ty.db (.prim .int)))

-- `let f : forall v. !Db v -> Unit -> AnyDb = fun db => fun u => persist
-- (insert 1) db`: the inner function would consume a db from outside it, and
-- it could be called twice.
#guard rejection (.letIn (some ⟨1, 0, 0, arrowOwn (Ty.db (.rigid 0)) (arrow (.prim .unit) (.con 2))⟩)
    (lamOwn (lam (persist (insertAge 1) (.var 1)))) (int 0)) =
  some (.givesOuter (Ty.db (.rigid 0)))

-- A function that owns its db where one that borrows it is expected.
#guard (match rejection (.letIn (some ⟨0, 0, 0, arrow (arrow (Ty.db intT) intT) intT⟩) (lam (int 0))
    (app (.var 0) (lamOwn (int 0)))) with
  | some (.mismatch _ _ cause) => some cause
  | _ => none) = some (.modeClash .borrow .own)

-- An effect binder used as a type: `forall (effect e). e -> e`.
#guard rejection (.letIn (some ⟨0, 1, 0, arrow (.rigid 0) (.rigid 0)⟩) (lam (.var 0)) (int 0)) =
  some .confusedBinder

-- Source programs cannot contain versioned values.
#guard rejection (.versioned (.db 0)) = some .elaborationOnly

/-! ## Inferred modes

A function whose type is not known yet is applied through an arrow whose mode
is a metavariable. -/

/-- The type of an accepted program. -/
def tyOf (src : Source) : Option SemTy := (infer sig src).toOption.map (·.ty)

-- Nothing decides the mode: it is `borrow`, and the db is lent.
-- `fun (db : !Db Int) (f : _ -> Int) => 1 + f db`, with `f`'s type inferred.
-- The db is from outside the inner function, so lending it is a read of that.
#guard tyOf (lamOwnAt (Ty.db intT) (lam (plus (int 1) (app (.var 0) (.var 1))))) =
  some (.arrow (Ty.db (.prim .int)) .own .pure
    (.arrow (.arrow (Ty.db (.prim .int)) .borrow .pure (.prim .int)) .borrow
      (.reads (.prim .int)) (.prim .int)))

-- `fun f => fun (db : !Db Int) => 1 + f db`: the db is local, so either mode
-- would do, and it is `borrow`.
#guard tyOf (lam (lamOwnAt (Ty.db intT) (plus (int 1) (app (.var 1) (.var 0))))) =
  some (.arrow (.arrow (Ty.db (.prim .int)) .borrow .pure (.prim .int)) .borrow .pure
    (.arrow (Ty.db (.prim .int)) .own .pure (.prim .int)))

-- `fun f => fun (db : !Db Int) => 1 + f (MkAnyDb db)`: that argument cannot be
-- lent, so `f` must own it.
#guard tyOf (lam (lamOwnAt (Ty.db intT)
    (plus (int 1) (app (.var 1) (app (.ctor ⟨2, 0⟩) (.var 0)))))) =
  some (.arrow (.arrow (.con 2) .own .pure (.prim .int)) .borrow .pure
    (.arrow (Ty.db (.prim .int)) .own .pure (.prim .int)))

-- A call decides a hole: `let f : forall v. Person v -> _ = fun p =>
-- fun (u : Unit) => p.age`, where `_` must be `Unit ->{v} Int`.
#guard (infer sig (.letIn (some ⟨1, 0, 0, arrow (personT (.rigid 0)) (.var "hole")⟩)
    (lam (lamAt (.prim .unit) (age (.var 1)))) (int 0))).toOption.map (·.elaboration.anns.head?) =
  some (some (.arrow (Ty.entity 4 (.rigid 0)) .borrow .pure
    (.arrow (.prim .unit) .borrow (.reads (.rigid 0)) (.prim .int))))

/-! ## Evaluation -/

/-- A store at version 0 with two people, aged 30 and 12. -/
def store : DbStore SemTy := ⟨0, 1, [[], [], [], [], [[.lit (.int 30)], [.lit (.int 12)]], []]⟩

/-- Run `main` applied to the db at the store's current version. -/
def runMain (src : Source) : Option (DbStore SemTy × Elab) :=
  match infer sig src with
  | .ok ⟨.letIn _ rhs _, _⟩ =>
      some (Eval.run 1000 store (.app rhs (.versioned (.db store.current)) .own .pure))
  | _ => none

#guard (runMain total).map (·.2) = some (.lit (.int 42))
#guard (runMain outerLend).map (·.2) = some (.lit (.int 1))

-- Persisting moves the store to version 1, with the new row, and returns the
-- db at it.
#guard (runMain addPerson).map (·.2) =
  some (.app (.ctor ⟨2, 0⟩) (.versioned (.db 1)) .own .pure)
#guard (runMain addPerson).map (·.1.current) = some 1
#guard (runMain addPerson).map (·.1.rows) =
  some [[], [], [], [], [[.lit (.int 30)], [.lit (.int 12)], [.lit (.int 40)]], []]

/-- The store after one write. -/
def storeAfterWrite : DbStore SemTy := { store with current := 1, fresh := 2 }

/-- Reading person 0 as of version `tag`. -/
def readAge (tag : VersionTag) : Elab :=
  .app (.primOp (.db (.field 4 0))) (.versioned (.entity 4 0 tag)) .own .pure

-- A read at the current version steps; a read at an older one is stuck.
#guard (Eval.step? storeAfterWrite (readAge 1)).map (·.2) = some (.lit (.int 30))
#guard (Eval.step? storeAfterWrite (readAge 0)).map (·.2) = none

/-! ## Whole programs

A whole program gets its db as `var 0`, `db : !Db v0` (`inferProgram`), and
runs with it substituted by the db at the store's current version. -/

/-- `fold db 0 (fun p acc => acc + p.age)` as a whole program. -/
def totalProgram : Source := foldPeople (.var 0) (int 0) (lam (lam (plus (.var 0) (age (.var 1)))))

#guard (inferProgram sig totalProgram).toOption.map (·.ty) = some (.prim .int)
#guard ((inferProgram sig totalProgram).toOption.map fun result =>
    (checkAffine sig [.affine (.owned false)] result.elaboration).toBool) = some true

/-- Run a whole program on `store`. -/
def runProgram (src : Source) : Option (DbStore SemTy × Elab) :=
  (inferProgram sig src).toOption.map fun result =>
    Eval.run 1000 store (result.elaboration.subst1 (.versioned (.db store.current)))

#guard (runProgram totalProgram).map (·.2) = some (.lit (.int 42))

-- A program that writes, then reads through the new db: `match persist
-- (insert 40) db with MkAnyDb db1 -> fold db1 0 (fun p acc => acc + p.age)`.
-- The match's type must not mention `db1`'s version, and does not.
def writeThenRead : Source :=
  .match (persist (insertAge 40) (.var 0))
    [(⟨⟨2, 0⟩, 1⟩, foldPeople (.var 0) (int 0) (lam (lam (plus (.var 0) (age (.var 1))))))]

#guard (inferProgram sig writeThenRead).toOption.map (·.ty) = some (.prim .int)
#guard (runProgram writeThenRead).map (·.2) = some (.lit (.int 82))
#guard (runProgram writeThenRead).map (·.1.current) = some 1

/-! ## A db that is consumed by the call it pays for

In all of these, `db0 : !Db v0` is the program's db and `p0 : Person v0` its
last person. -/

/-- `match fold db0 Nothing (fun p acc => Just p) with
| Nothing => 0
| Just p0 => body`. In `body`, `p0` is `var 0` and `db0` is `var 1`. -/
def withLast (body : Source) : Source :=
  .match (foldPeople (.var 0) (.ctor ⟨5, 0⟩) (lam (lam (app (.ctor ⟨5, 1⟩) (.var 1)))))
    [(⟨⟨5, 0⟩, 0⟩, int 0), (⟨⟨5, 1⟩, 1⟩, body)]

/-- `let f : forall v1 (and effects). ty = rhs in body`, inside `withLast`. In
`body`, `f` is `var 0`, `p0` is `var 1` and `db0` is `var 2`; `v0` is level 0
and `v1` level 1. -/
def letHelper (ty : Template) (rhs body : Source) (effects : Nat := 0) : Source :=
  withLast (.letIn (some ⟨1, effects, 0, ty⟩) rhs body)

/-- Why the affinity check rejects a whole program that inference accepts;
`some none` if it does not. -/
def programAffinity (src : Source) : Option (Option AffineErrorReason) :=
  (inferProgram sig src).toOption.map fun result =>
    match checkAffine sig [.affine (.owned false)] result.elaboration with
    | .error error => some error.reason
    | .ok _ => none

def v0 : Template := .rigid 0
def v1 : Template := .rigid 1

-- `f : forall v1. !Db v1 ->{v1} Int`, called as `f db0`: the argument is
-- evaluated first, which consumes `db0`; then the call needs it live.
#guard programAffinity (letHelper (.arrow (Ty.db v1) .own (.reads v1) intT) (lamOwn (int 0))
    (app (.var 0) (.var 2))) = some (some .readConsumed)

-- The same with `f` borrowing its db is fine.
#guard programAffinity (letHelper (.arrow (Ty.db v1) .borrow (.reads v1) intT) (lam (int 0))
    (app (.var 0) (.var 2))) = some none

/-- `update p f db = persist (assign p.age (f p)) db`, at `forall v1 e.
Person v1 -> (Person v1 ->{e} Int) -> !Db v1 ->{e} AnyDb`, called as
`update p0 (fun p => p.age) db0`. -/
def updateCall : Source :=
  letHelper (effects := 1)
    (arrow (personT v1) (arrow (.arrow (personT v1) .borrow (.rigid 2) intT)
      (.arrow (Ty.db v1) .own (.rigid 2) (.con 2))))
    (lam (lam (lamOwn (persist
      (apps (.primOp (.db (.assign 4 0))) [.var 2, app (.var 1) (.var 2)]) (.var 0)))))
    (.match (apps (.var 0) [.var 1, lam (age (.var 0)), .var 2]) [(⟨⟨2, 0⟩, 1⟩, int 0)])

#guard programAffinity updateCall = some (some .readConsumed)

/-- `main : forall v1. !Db v1 ->{v0} Int = fun db => p0.age`, called as
`main db0`. `main`'s own db has version `v1`, so it cannot answer the read of
`v0`; calling `main` at `v1 := v0` does not change that. -/
def mainReadsOuter : Source :=
  letHelper (.arrow (Ty.db v1) .own (.reads v0) intT) (lamOwn (age (.var 1)))
    (app (.var 0) (.var 2))

#guard programAffinity mainReadsOuter = some (some .readConsumed)

/-- `main : !Db v0 -> Int = fun db => p0.age`, called as `main db0`: now
`main`'s own db answers the read, so its arrow is pure. -/
def mainAtVersion : Source :=
  withLast (.letIn (some ⟨0, 0, 0, arrowOwn (Ty.db v0) intT⟩) (lamOwn (age (.var 1)))
    (app (.var 0) (.var 2)))

/-- `main : forall v1. Person v1 -> !Db v1 -> Int = fun p db => p.age`, called
as `main p0 db0`: polymorphic, and its own db answers the read. -/
def mainPolymorphic : Source :=
  letHelper (arrow (personT v1) (arrowOwn (Ty.db v1) intT)) (lam (lamOwn (age (.var 1))))
    (apps (.var 0) [.var 1, .var 2])

#guard programAffinity mainAtVersion = some none
#guard programAffinity mainPolymorphic = some none
#guard (runProgram mainAtVersion).map (·.2) = some (.lit (.int 12))
#guard (runProgram mainPolymorphic).map (·.2) = some (.lit (.int 12))

/-! ## The notes, printed -/

def names : ShowNames where
  type := fun
    | 0 => "Bool" | 1 => "Db" | 2 => "AnyDb" | 3 => "Draft" | 4 => "Person" | _ => "Maybe"
  ctor := fun
    | ⟨5, 0⟩ => "Nothing" | ⟨5, 1⟩ => "Just" | ⟨2, _⟩ => "MkAnyDb"
    | ⟨0, 0⟩ => "True" | _ => "False"
  column := fun _ _ => "age"

/-- A whole program's elaboration, printed with its notes. -/
def showProgram (src : Source) : String :=
  match inferProgram sig src with
  | .ok result => result.elaboration.showNotes sig names 1 ["db0"]
  | .error error => reprStr error

/-- The whole program while it runs, after `steps` steps. -/
def showAfter (steps : Nat) (src : Source) : String :=
  match inferProgram sig src with
  | .ok result =>
      let (_, expr) := Eval.run steps store
        (result.elaboration.subst1 (.versioned (.db store.current)))
      expr.showNotes sig names 1
  | .error error => reprStr error

/-- `let ageNextYear : forall v1. Person v1 ->{v1} Int = fun p => p.age + 1 in
ageNextYear p0`. -/
def helperCall : Source :=
  letHelper (.arrow (personT v1) .borrow (.reads v1) intT) (lam (plus (age (.var 0)) (int 1)))
    (app (.var 0) (.var 1))

-- Just before the helper is called: the call reads through the db, and the
-- read in the helper's body is left to the caller.
#guard showAfter 7 helperCall =
  "(fun (p0 : Person v1) => p0.age⟨via caller⟩ + 1) Person#1@v0⟨via db@v0⟩"

-- Just after. Notes are for checking: evaluation leaves them as they are.
#guard showAfter 8 helperCall = "Person#1@v0.age⟨via caller⟩ + 1"

#guard showAfter 100 helperCall = "13"

/-! ## Mode variables -/

/-- `domain -> codomain`, pure, taking `domain` in `mode`. -/
def arrowAt (mode : Mode String) (domain codomain : Template) : Template :=
  .arrow domain mode .pure codomain

/-- `!m Db v0 -> Int`, with `m` by default the mode binder at level 1 (the
first binder of a `let` inside `withLast`). -/
def dbFun (mode : Mode String := .rigid 1) : Template := arrowAt mode (Ty.db v0) intT

/-- `let apply : forall m. (!m Db v0 -> Int) -> !m Db v0 -> Int = fun f db =>
f db in body`, inside `withLast`: `apply` consumes its db exactly when `f`
does. In `body`, `apply` is `var 0`, `p0` is `var 1` and `db0` is `var 2`. -/
def withApply (body : Source) : Source :=
  withLast (.letIn (some ⟨0, 0, 1, arrow dbFun dbFun⟩) (lam (lam (app (.var 1) (.var 0)))) body)

/-- `apply (fun db => 7) db0 + p0.age`: the callback borrows, so `apply` does,
and `db0` is still there for the read. -/
def lendingCall : Source := withApply (plus (apps (.var 0) [lam (int 7), .var 2]) (age (.var 1)))

/-- `fun (db : !Db v0) => match persist (insert 40) db with MkAnyDb db1 -> 1`. -/
def takeDb : Source :=
  lamOwnAt (Ty.db v0) (.match (persist (insertAge 40) (.var 0)) [(⟨⟨2, 0⟩, 1⟩, int 1)])

/-- `apply takeDb db0`: the callback owns its db, so `apply` takes `db0`. -/
def givingCall : Source := withApply (apps (.var 0) [takeDb, .var 2])

-- Inside `apply`, `f db` is passed at `m`; the borrowing call lends `db0`,
-- the owning one gives it.
#guard showProgram lendingCall =
  "match fold Person db0⟨lent⟩ Nothing⟨via db0⟩ (fun (p1 : Person v0) => " ++
  "fun (x2 : Maybe (Person v0)) => Just p1)⟨via db0⟩ with\n| Nothing => 0\n" ++
  "| Just x1 => let f2 : forall v1. (!v1 Db v0 -> Int) -> !v1 Db v0 -> Int =\n" ++
  "      fun (f2 : !v1 Db v0 -> Int) => fun (db3 : !v1 Db v0) => f2 db3⟨at v1⟩\n" ++
  "  in f2 (fun (db3 : Db v0) => 7) db0⟨lent⟩ + x1.age⟨via db0⟩"
#guard programAffinity lendingCall = some none
#guard (runProgram lendingCall).map (·.2) = some (.lit (.int 19))
#guard programAffinity givingCall = some none
#guard (runProgram givingCall).map (·.2) = some (.lit (.int 1))
-- After giving `db0` away, `p0` cannot be read.
#guard programAffinity (withApply (plus (apps (.var 0) [takeDb, .var 2]) (age (.var 1)))) =
  some (some .readConsumed)

/-- `let f : forall m. ty = rhs in 0`, inside `withLast`, with `modes` mode
binders from level 1. -/
def letModes (ty : Template) (rhs : Source) (modes : Nat := 1) : Source :=
  withLast (.letIn (some ⟨0, 0, modes, ty⟩) rhs (int 0))

-- A db taken at `m` may have been lent by the caller, so it cannot be given
-- away outright...
#guard programAffinity (letModes dbFun
    (lam (.match (persist (insertAge 1) (.var 0)) [(⟨⟨2, 0⟩, 1⟩, int 1)]))) =
  some (some .consumeAtMode)
-- ...a borrowed db cannot be passed at `m`, which may be `own`...
#guard programAffinity (letModes (arrow dbFun (arrow (Ty.db v0) intT))
    (lam (lam (app (.var 1) (.var 0))))) = some (some .passBorrowed)
-- ...nor a db taken at one mode variable at another...
#guard programAffinity (letModes (arrow dbFun (dbFun (.rigid 2)))
    (lam (lam (app (.var 1) (.var 0)))) (modes := 2)) = some (some .passAtOtherMode)
-- ...and passing it at `m` may consume it, so only once.
#guard programAffinity (letModes (arrow dbFun dbFun)
    (lam (lam (plus (app (.var 1) (.var 0)) (app (.var 1) (.var 0)))))) =
  some (some .consumedTwice)

/-- The reason an accepted-or-not whole program is rejected by inference. -/
def programRejection (src : Source) : Option InferErrorReason :=
  match inferProgram sig src with
  | .error error => some error.reason
  | .ok _ => none

-- Passing at `m` may only lend, so the argument must be a db variable:
-- `f ((fun (d : !Db v0) => d) db)` is rejected.
#guard programRejection (letModes (arrow dbFun (arrowOwn (Ty.db v0) intT))
    (lam (lamOwn (app (.var 1) (app (lamOwnAt (Ty.db v0) (.var 0)) (.var 0)))))) =
  some (.cannotPassAtMode (Ty.db (.rigid 0)))
-- A lambda without `!` where one that owns its argument is expected.
#guard programRejection (withLast (.letIn (some ⟨0, 0, 0, arrow (arrowOwn (Ty.db v0) intT) intT⟩)
    (lam (int 0)) (app (.var 0) (lam (int 1))))) =
  some (.unwrittenOwn (Ty.db (.rigid 0)))
-- The kind rule: only a db can be owned, whether the lambda is used or not.
#guard rejection (lamOwnAt intT (int 1)) = some (.ownNotAffine (.prim .int) .own)
#guard rejection (app (lamOwnAt intT (.var 0)) (int 3)) = some (.ownNotAffine (.prim .int) .own)
-- A mode variable cannot escape its `let`: `f`'s mode `?h` is outside, and
-- cannot become `apply`'s `m`.
#guard match programRejection (withLast (lamAt (dbFun (.var "h"))
    (.letIn (some ⟨0, 0, 1, arrow dbFun dbFun⟩)
      (lam (.match (.ctor ⟨0, 0⟩) [(⟨⟨0, 0⟩, 0⟩, .var 0), (⟨⟨0, 1⟩, 0⟩, .var 1)])) (int 0)))) with
  | some (.mismatch _ _ (.modeEscape _ (.rigid 1))) => true
  | _ => false

/-! ## Dbs behind type variables -/

-- Only a variable with one type can be lent. `let d : forall a. Db _ = db0 in
-- let use : Db v0 -> Unit = ... in use d`: `d` has a type binder.
#guard programRejection
  (.letIn (some ⟨1, 0, 0, Ty.db (.var "h")⟩) (.var 0)
    (.letIn (some ⟨0, 0, 0, arrow (Ty.db (.rigid 0)) (.prim .unit)⟩) (lam (.lit .unit))
      (app (.var 0) (.var 1)))) = some (.cannotLend (Ty.db (.rigid 0)))

-- `fun (x : Maybe (Db v0)) => match x with ...`: matching would get a db out of
-- a value that can be matched again.
#guard programRejection
  (lamAt (.app (.con 5) (Ty.db (.rigid 0)))
    (.match (.var 0) [(⟨⟨5, 0⟩, 0⟩, int 0), (⟨⟨5, 1⟩, 1⟩, int 1)])) =
  some (.affineInstantiation (Ty.db (.rigid 0)))

-- `fun (x : !_) => ()`: `x` must be affine, but nothing says what it is.
#guard match programRejection (lamOwn (.lit .unit)) with
  | some (.undeterminedOwned (.var _)) => true
  | _ => false
-- Applied to the db, it is known.
#guard programRejection (app (lamOwn (.lit .unit)) (.var 0)) = none

end EPL.DbTests
