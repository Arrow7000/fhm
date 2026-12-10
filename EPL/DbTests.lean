import EPL.AffineCheck
import EPL.Runtime

/-!
# Database tests

Core programs that use a database: how inference writes the notes, every
rejection that effects, ownership and affinity add, and evaluation through
the versioned store. The surface has no db syntax yet, so the programs are
core terms, built with the helpers below.

The signature follows the conventions (`Bool`, `Db`, `AnyDb`, `Draft` at
0–3) and declares one entity, `Person { age : Int }`, at 4. A program gets
its db as the parameter of an explicit `main : forall v. !Db v -> T`.
-/

namespace EPL.DbTests

def sig : Signature :=
  [.data boolDecl, .data dbDecl, .data anyDbDecl, .data draftDecl, .entity ⟨[.prim .int]⟩]

/-! ## Building programs -/

def app (function argument : Source) : Source := .call function argument
def apps (function : Source) (args : List Source) : Source := args.foldl app function
def lam (body : Source) : Source := .lambda none .borrow body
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
  .letIn (some ⟨1, 0, arrowOwn (Ty.db (.rigid 0)) resultTy⟩) rhs (int 0)

/-- `let pick : forall a. Unit -> a = fix self => fun u => self u in body`: a
value of any type, for programs that are only type-checked. -/
def withPick (body : Source) : Source :=
  .letIn (some ⟨1, 0, arrow (.prim .unit) (.rigid 0)⟩) (.fix none (lam (app (.var 1) (.var 0))))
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
/-- The notes of every application, in evaluation order: `(lent, via)`. -/
def notes : Elab → List (Bool × Option Nat)
  | .lambda _ _ body | .fix _ body => notes body
  | .app function argument lent via =>
      notes function ++ notes argument ++
        [(lent, match via with | some (.var index) => some index | _ => none)]
  | .letIn _ rhs body => notes rhs ++ notes body
  | .match scrutinee branches => notes scrutinee ++ notesBranches branches
  | _ => []

def notesBranches : List (Pattern × Elab) → List (Bool × Option Nat)
  | [] => []
  | (_, body) :: rest => notes body ++ notesBranches rest
end

/-- The notes of an accepted program's elaboration. -/
def notesOf (src : Source) : Option (List (Bool × Option Nat)) :=
  (infer sig src).toOption.map (notes ·.elaboration)

/-! ## Reading -/

/-- `main db = fold db 0 (fun p acc => acc + p.age)`: the sum of the ages. -/
def total : Source :=
  main intT (lamOwn (foldPeople (.var 0) (int 0) (lam (lam (plus (.var 0) (age (.var 1)))))))

#guard accepted total
-- In evaluation order: `fold db` lends the db; `+ acc` is pure; `p.age`
-- reads, but inside the callback, with no db of its own, so it is a read of
-- the callback (no note); `(fold db) 0` and `(...) step` read through `db`,
-- which is variable 0 in `main`'s body.
#guard notesOf total =
  some [(true, none), (false, some 0), (false, none), (false, none), (false, none),
    (false, some 0)]

/-- A function that reads through a db from outside its body:
`main db = let sumFrom n = fold db n (fun p acc => acc) in sumFrom 1`. The
inner function lends `db`, which is not its own, so it reads `v`. -/
def outerLend : Source :=
  main intT (lamOwn (.letIn none
    (lam (foldPeople (.var 1) (.var 0) (lam (lam (.var 0)))))
    (app (.var 0) (int 1))))

#guard accepted outerLend
-- `fold db` lends the outer db (no `via`: the inner function reads `v`), and
-- the call `sumFrom 1` reads `v` through `db`, which is variable 1 in `main`'s
-- body under the `let`.
#guard notesOf outerLend =
  some [(true, none), (false, none), (false, none), (false, some 1)]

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
  .letIn (some ⟨1, 0, arrow (Ty.db (.rigid 0)) (.con 2)⟩) (lam (persist (insertAge 1) (.var 0)))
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
#guard rejection (.letIn (some ⟨1, 0, arrow (personT (.rigid 0)) intT⟩) (lam (age (.var 0))) (int 0)) =
  some (.readWithoutDb (.reads (.rigid 0)))

-- Reading two versions: `let f : forall v w. Person v -> Person w ->{v} Int
-- = fun p q => p.age + q.age`.
#guard rejection (.letIn
    (some ⟨2, 0, arrow (personT (.rigid 0))
      (.arrow (personT (.rigid 1)) .borrow (.reads (.rigid 0)) intT)⟩)
    (lam (lam (plus (age (.var 1)) (age (.var 0))))) (int 0)) =
  some (.effectMismatch (.reads (.rigid 0)) (.reads (.rigid 1))
    (.clash (.rigid 1) (.rigid 0)))

-- A borrowed `AnyDb` cannot be lent on: only a db variable can.
-- `main db = g (MkAnyDb db)` with `g : AnyDb -> Int` borrowing.
#guard rejection (.letIn (some ⟨0, 0, arrow (.con 2) intT⟩) (lam (int 0))
    (main intT (lamOwn (app (.var 1) (app (.ctor ⟨2, 0⟩) (.var 0)))))) =
  some (.cannotLend (.con 2))

-- Which db a read goes through is unknown: in `main db = (pick ()).age`, the
-- entity's version is not determined, and it could be `db`'s.
#guard rejection (withPick (main intT (lamOwn (age (app (.var 1) (.lit .unit)))))) =
  some .ambiguousRead

-- A db cannot instantiate a type variable: `id db`.
#guard rejection (.letIn (some ⟨1, 0, arrow (.rigid 0) (.rigid 0)⟩) (lam (.var 0))
    (main (Ty.db (.rigid 0)) (lamOwn (app (.var 1) (.var 0))))) =
  some (.affineInstantiation (Ty.db (.rigid 0)))

-- `Bool` is not an entity type.
#guard rejection (app (.primOp (.db (.field 0 0))) (.ctor ⟨0, 0⟩)) = some .unknownDbOp

-- Source programs cannot contain versioned values.
#guard rejection (.versioned (.db 0)) = some .elaborationOnly

/-! ## Evaluation -/

/-- A store at version 0 with two people, aged 30 and 12. -/
def store : DbStore := ⟨0, 1, [[], [], [], [], [[.lit (.int 30)], [.lit (.int 12)]]]⟩

/-- Run `main` applied to the db at the store's current version. -/
def runMain (src : Source) : Option (DbStore × RuntimeExpr) :=
  match infer sig src with
  | .ok ⟨.letIn _ rhs _, _⟩ =>
      some (Eval.run 1000 store (.app rhs.erase (.versioned (.db store.current)) false none))
  | _ => none

#guard (runMain total).map (·.2) = some (.lit (.int 42))
#guard (runMain outerLend).map (·.2) = some (.lit (.int 1))

-- Persisting moves the store to version 1, with the new row, and returns the
-- db at it.
#guard (runMain addPerson).map (·.2) =
  some (.app (.ctor ⟨2, 0⟩) (.versioned (.db 1)) false none)
#guard (runMain addPerson).map (·.1.current) = some 1
#guard (runMain addPerson).map (·.1.rows) =
  some [[], [], [], [], [[.lit (.int 30)], [.lit (.int 12)], [.lit (.int 40)]]]

/-- The store after one write. -/
def storeAfterWrite : DbStore := { store with current := 1, fresh := 2 }

/-- Reading person 0 as of version `tag`. -/
def readAge (tag : VersionTag) : RuntimeExpr :=
  .app (.primOp (.db (.field 4 0))) (.versioned (.entity 4 0 tag)) false none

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
def runProgram (src : Source) : Option (DbStore × RuntimeExpr) :=
  (inferProgram sig src).toOption.map fun result =>
    Eval.run 1000 store (result.elaboration.erase.subst1 (.versioned (.db store.current)))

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

end EPL.DbTests

