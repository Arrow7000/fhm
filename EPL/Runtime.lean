import Mathlib.Logic.Relation
import EPL.Typing

/-!
# Runtime: strict left-to-right evaluation

Evaluation runs any `Expr A` and never looks at its annotations: a program
runs the same elaborated (`Elab`) or erased (`ErasedExpr`). The theorems are
about running the elaboration, since its annotations say which variables are
affine, which the no-stale-reads proof has to track.

Evaluation does not consult the signature: a constructor applied to values
is a value however many fields it has (an over-applied constructor is ill
typed), and a match dispatches on the constructor's name alone.

Evaluation carries a `DbStore`: the database as the backend sees it, its
*current* state only. Versions are tags (rigid levels, see `Versioned`); a
`persist` mints a fresh one. A read through an entity whose tag is not the
current one is **stuck**: it would see data from another version. That no
well-typed, affine program gets stuck is the no-stale-reads theorem.
-/

namespace EPL

/-- The database during evaluation, for programs `Expr A`: only its current
state. -/
structure DbStore (A : Type) where
  /-- The current version. -/
  current : VersionTag
  /-- The version the next `persist` mints; every tag in use is below it. -/
  fresh : VersionTag
  /-- `rows[entity][row]` is that row's column values. Links are stored as
  entity values. Tags inside a stored value are irrelevant: a read re-tags
  them (`Expr.retag`). -/
  rows : List (List (List (Expr A)))

/-- A store with no rows, at version 0. -/
def DbStore.empty : DbStore A := ⟨0, 1, []⟩

/-- Column `column` of row `row` of entity type `entity`. -/
def DbStore.column? (store : DbStore A) (entity : DeclId) (row : RowId) (column : ColumnIndex) :
    Option (Expr A) := do
  let row ← (← store.rows[entity]?)[row]?
  row[column]?

/-- The number of rows of entity type `entity`. -/
def DbStore.count (store : DbStore A) (entity : DeclId) : Nat :=
  (store.rows[entity]?.map List.length).getD 0

/-- The store with column `column` of row `row` set to `value` (same
version: a draft is applied in one go, then the version moves on). -/
def DbStore.set (store : DbStore A) (entity : DeclId) (row : RowId) (column : ColumnIndex)
    (value : Expr A) : DbStore A :=
  { store with rows := store.rows.modify entity fun rows => rows.modify row (·.set column value) }

/-- The store with a new row of entity type `entity` (same version). -/
def DbStore.insert (store : DbStore A) (entity : DeclId) (values : List (Expr A)) : DbStore A :=
  let rows := if entity < store.rows.length then store.rows
    else store.rows ++ List.replicate (entity + 1 - store.rows.length) []
  { store with rows := rows.modify entity (· ++ [values]) }

/-- The store after the changes of a draft value (see `DbOp`): a spine of
`assign`, `insert` and `andThen`. `none` if it is not a draft, or assigns a
column that does not exist. -/
def DbStore.applyDraft (store : DbStore A) : Expr A → Option (DbStore A)
  | .app (.app (.primOp (.db (.assign entity column))) (.versioned (.entity entity' row _)) _ _)
      value _ _ =>
      if entity = entity' ∧ (store.column? entity row column).isSome then
        some (store.set entity row column value)
      else none
  | .app (.app (.primOp (.db .andThen)) first _ _) second _ _ => do
      (← store.applyDraft first).applyDraft second
  | draft =>
      match draft.spine with
      | (.primOp (.db (.insert entity)), values) => some (store.insert entity values)
      | _ => none

/-- Persist a draft: apply it, and move to the fresh version. -/
def DbStore.persist (store : DbStore A) (draft : Expr A) : Option (DbStore A) := do
  let store' ← store.applyDraft draft
  some { store' with current := store.fresh, fresh := store.fresh + 1 }

mutual
/-- Give every entity and db value inside the expression the tag `tag`: a
value read from the store belongs to the version it was read at. (A stored
value holds a db only inside a function that lends it; the function then
reads the version it was read at, through the db of whoever calls it.) -/
def Expr.retag (tag : VersionTag) : Expr A → Expr A
  | .versioned (.entity entity row _) => .versioned (.entity entity row tag)
  | .versioned (.db _) => .versioned (.db tag)
  | .lit literal => .lit literal
  | .primOp op => .primOp op
  | .ctor ref => .ctor ref
  | .var index => .var index
  | .lambda param mode body => .lambda param mode (body.retag tag)
  | .app function argument lent .pure =>
      .app (function.retag tag) (argument.retag tag) lent .pure
  | .app function argument lent .caller =>
      .app (function.retag tag) (argument.retag tag) lent .caller
  | .app function argument lent (.db db) =>
      .app (function.retag tag) (argument.retag tag) lent (.db (db.retag tag))
  | .letIn ann rhs body => .letIn ann (rhs.retag tag) (body.retag tag)
  | .fix self body => .fix self (body.retag tag)
  | .match scrutinee branches => .match (scrutinee.retag tag) (Expr.retagBranches tag branches)

/-- `Expr.retag` on every branch body. -/
def Expr.retagBranches (tag : VersionTag) :
    List (Pattern × Expr A) → List (Pattern × Expr A)
  | [] => []
  | (pattern, body) :: rest => (pattern, body.retag tag) :: Expr.retagBranches tag rest
end

/-- The note, moved under `amount` more binders. -/
def Via.shift (amount : Nat) : Via (Expr A) → Via (Expr A)
  | .pure => .pure
  | .caller => .caller
  | .db expr => .db (expr.shift 0 amount)

mutual
/-- `Expr.answer via body`: the body of a function that is being called, where
the call itself has the note `via`. Every read that the body leaves to its
caller (a call noted `Via.caller`) gets the call's own note:

* if the call reads through a db, so do those reads;
* if the call leaves its read to *its* caller, so do they;
* if the call is pure, they turned out to read nothing (the function's effect
  was a variable that this use made `pure`).

Other notes stay as they are, and so do the bodies of nested lambdas: their
calls run later, and whoever calls the lambda answers them. -/
def Expr.answer : Via (Expr A) → Expr A → Expr A
  | via, .app function argument lent .caller =>
      .app (function.answer via) (argument.answer via) lent via
  | via, .app function argument lent .pure =>
      .app (function.answer via) (argument.answer via) lent .pure
  | via, .app function argument lent (.db db) =>
      .app (function.answer via) (argument.answer via) lent (.db db)
  | via, .letIn ann rhs body => .letIn ann (rhs.answer via) (body.answer (via.shift 1))
  | via, .fix self body => .fix self (body.answer (via.shift 1))
  | via, .match scrutinee branches =>
      .match (scrutinee.answer via) (Expr.answerBranches via branches)
  | _, .lit literal => .lit literal
  | _, .primOp op => .primOp op
  | _, .ctor ref => .ctor ref
  | _, .var index => .var index
  | _, .lambda param mode body => .lambda param mode body
  | _, .versioned value => .versioned value

/-- `Expr.answer` on every branch body, under its pattern's binders. -/
def Expr.answerBranches : Via (Expr A) → List (Pattern × Expr A) → List (Pattern × Expr A)
  | _, [] => []
  | via, (pattern, body) :: rest =>
      (pattern, body.answer (via.shift pattern.binders)) :: Expr.answerBranches via rest
end

/-- What calling `fun x => body` on `argument` runs, where the call has the
note `via`: the body with its reads answered, then the argument for `x`. In
that order, so that only the body's own calls are answered, not those inside
the argument. -/
def Expr.call1 (body argument : Expr A) (via : Via (Expr A)) : Expr A :=
  (body.answer (via.shift 1)).subst1 argument

namespace Eval

/-- `True` or `False`, following the `Bool` convention of `PrimOp.scheme`. -/
def boolValue (value : Bool) : Expr A :=
  .ctor ⟨0, if value then 0 else 1⟩

end Eval

/-- A binary operator on literal operands; `none` on operands of the wrong
kind, and for the db operations (see `Eval.Step`). -/
def PrimOp.eval : PrimOp → PrimLit → PrimLit → Option (Expr A)
  | .intAdd, .int left, .int right => some (.lit (.int (left + right)))
  | .intSub, .int left, .int right => some (.lit (.int (left - right)))
  | .intLt, .int left, .int right => some (Eval.boolValue (decide (left < right)))
  | .charLt, .char left, .char right => some (Eval.boolValue (decide (left < right)))
  | _, _, _ => none

/-- How many operands an operator takes before it computes; `none` for the
draft builders (`assign`, `insert`, `andThen`), which never compute: applied
to values, they are a draft, a value that `persist` reads. -/
def PrimOp.arity : PrimOp → Option Nat
  | .intAdd | .intSub | .intLt | .charLt => some 2
  | .db (.field ..) | .db (.id _) => some 1
  | .db (.fold _) => some 3
  | .db .persist => some 2
  | .db (.assign ..) | .db (.insert _) | .db .andThen => none

namespace Eval

/-- Fully evaluated expressions. -/
inductive Value : Expr A → Prop

  /-- A literal. -/
  | lit : Value (.lit literal)

  /-- A function. -/
  | lambda : Value (.lambda param mode body)

  /-- An operator applied to fewer values than it takes (none, for the bare
  operator). -/
  | primOp :
      expr.spine = (.primOp op, operands) →
      op.arity = some arity →
      operands.length < arity →
      (∀ operand ∈ operands, Value operand) →
      Value expr

  /-- A draft builder applied to values: a draft (or a function that makes
  one, if it has fewer operands than its type says). -/
  | draft :
      expr.spine = (.primOp op, operands) →
      op.arity = none →
      (∀ operand ∈ operands, Value operand) →
      Value expr

  /-- A constructor applied to values: a data value if it has all its fields,
  a function if it has fewer. -/
  | ctor :
      expr.spine = (.ctor ref, fields) →
      (∀ field ∈ fields, Value field) →
      Value expr

  /-- An entity or a db. -/
  | versioned : Value (.versioned value)

/-- Fold `function` over the entities `entity 0, ..., entity (count - 1)` at
version `tag`, starting from `init`: `function e_(n-1) (... (function e_0
init))`. The callback's calls read version `tag`, through the db at it. -/
def foldRows (entity : DeclId) (tag : VersionTag) (count : Nat) (function init : Expr A) :
    Expr A :=
  let via := .db (.versioned (.db tag))
  (List.range count).foldl
    (fun acc row => .app (.app function (.versioned (.entity entity row tag)) .own via) acc
      .own via)
    init

/-- One step of strict, left-to-right evaluation, with the store before and
after. Only `persist` changes the store. The notes on applications (see
`Expr.app`) do not decide which steps are possible; a step only carries them
along, so that the proofs can follow which db each read goes through. -/
inductive Step : DbStore A → Expr A → DbStore A → Expr A → Prop

  /-- Apply a function to a value. The reads that the body leaves to its
  caller get this call's note (`Expr.answer`). -/
  | beta :
      Value argument →
      Step store (.app (.lambda param mode body) argument lent via) store
        (body.call1 argument via)

  /-- Evaluate the function first. -/
  | appFunction :
      Step store function store' function' →
      Step store (.app function argument lent via) store' (.app function' argument lent via)

  /-- Then the argument. -/
  | appArgument :
      Value function →
      Step store argument store' argument' →
      Step store (.app function argument lent via) store' (.app function argument' lent via)

  /-- Apply a binary operator to both operands. -/
  | primOp :
      op.eval left right = some result →
      Step store (.app (.app (.primOp op) (.lit left) lent via) (.lit right) lent' via')
        store result

  /-- Read a column of an entity, **only at the current version**. The value
  belongs to that version. -/
  | field :
      tag = store.current →
      store.column? entity row column = some value →
      Step store
        (.app (.primOp (.db (.field entity column))) (.versioned (.entity entity row tag))
          lent via)
        store (value.retag tag)

  /-- An entity's row id; any version. -/
  | id :
      Step store
        (.app (.primOp (.db (.id entity))) (.versioned (.entity entity row tag)) lent via)
        store (.lit (.int row))

  /-- Fold over the rows of an entity type through the lent current db. -/
  | fold :
      tag = store.current →
      Value init →
      Value function →
      Step store
        (.app (.app (.app (.primOp (.db (.fold entity))) (.versioned (.db tag)) lent₁ via₁)
          init lent₂ via₂) function lent₃ via₃)
        store (foldRows entity tag (store.count entity) function init)

  /-- Persist a draft through the current db, which is consumed: the store
  moves to the fresh version, and the result is the db at it,
  `MkAnyDb (db fresh)`. -/
  | persist :
      tag = store.current →
      Value draft →
      store.persist draft = some store' →
      Step store
        (.app (.app (.primOp (.db .persist)) draft lent via) (.versioned (.db tag)) lent' via')
        store' (.app (.ctor ⟨2, 0⟩) (.versioned (.db store.fresh)) .own .pure)

  /-- Evaluate the scrutinee. Branches are not evaluated. -/
  | matchScrutinee :
      Step store scrutinee store' scrutinee' →
      Step store (.match scrutinee branches) store' (.match scrutinee' branches)

  /-- A constructor value meets a match: the first branch for that
  constructor, with the fields substituted for its pattern's variables. -/
  | matchCtor :
      Value scrutinee →
      scrutinee.spine = (.ctor ref, fields) →
      Expr.findBranch ref branches = some body →
      Step store (.match scrutinee branches) store (body.substMany fields)

  /-- Evaluate a let's right-hand side. -/
  | letRhs :
      Step store rhs store' rhs' →
      Step store (.letIn ann rhs body) store' (.letIn ann rhs' body)

  /-- Substitute a let's value into its body. -/
  | letValue :
      Value rhs →
      Step store (.letIn ann rhs body) store (body.subst1 rhs)

  /-- Unfold recursion once. -/
  | fixUnfold :
      Step store (.fix self body) store (body.subst1 (.fix self body))

/-- Any number of steps. -/
abbrev Steps : DbStore A × Expr A → DbStore A × Expr A → Prop :=
  Relation.ReflTransGen fun before after => Step before.1 before.2 after.1 after.2

/-! ## Executable evaluator -/

/-- `Value`, as a check. -/
def isValue : Expr A → Bool
  | .lit _ | .lambda .. | .ctor _ | .primOp _ | .versioned _ => true
  | .app function argument _ _ =>
      isValue function && isValue argument &&
        match function.spine with
        | (.ctor _, _) => true
        | (.primOp op, operands) =>
            match op.arity with
            | some arity => operands.length + 1 < arity
            | none => true
        | _ => false
  | _ => false

/-- Contract an application of a value to a value, if it is a redex. -/
def reduceApp (store : DbStore A) (via : Via (Expr A)) :
    Expr A → Expr A → Option (DbStore A × Expr A)
  | .lambda _ _ body, argument => some (store, body.call1 argument via)
  | .app (.primOp op) (.lit left) _ _, .lit right => (op.eval left right).map (store, ·)
  | .primOp (.db (.field entity column)), .versioned (.entity entity' row tag) =>
      if entity = entity' ∧ tag = store.current then
        (store.column? entity row column).map fun value => (store, value.retag tag)
      else none
  | .primOp (.db (.id entity)), .versioned (.entity entity' row _) =>
      if entity = entity' then some (store, .lit (.int row)) else none
  | .app (.app (.primOp (.db (.fold entity))) (.versioned (.db tag)) _ _) init _ _, function =>
      if tag = store.current then
        some (store, foldRows entity tag (store.count entity) function init)
      else none
  | .app (.primOp (.db .persist)) draft _ _, .versioned (.db tag) =>
      if tag = store.current then
        (store.persist draft).map fun store' =>
          (store', .app (.ctor ⟨2, 0⟩) (.versioned (.db store.fresh)) .own .pure)
      else none
  | _, _ => none

/-- Contract a match on a value, if it has a branch for the value's
constructor. -/
def reduceMatch (scrutinee : Expr A) (branches : List (Pattern × Expr A)) :
    Option (Expr A) :=
  match scrutinee.spine with
  | (.ctor ref, fields) => (Expr.findBranch ref branches).map (·.substMany fields)
  | _ => none

/-- One step; `none` exactly when there is no `Step` successor. -/
def step? (store : DbStore A) : Expr A → Option (DbStore A × Expr A)
  | .app function argument lent via =>
      match step? store function with
      | some (store', function') => some (store', .app function' argument lent via)
      | none =>
          if isValue function then
            match step? store argument with
            | some (store', argument') => some (store', .app function argument' lent via)
            | none => if isValue argument then reduceApp store via function argument else none
          else none
  | .match scrutinee branches =>
      match step? store scrutinee with
      | some (store', scrutinee') => some (store', .match scrutinee' branches)
      | none =>
          if isValue scrutinee then (reduceMatch scrutinee branches).map (store, ·) else none
  | .letIn ann rhs body =>
      match step? store rhs with
      | some (store', rhs') => some (store', .letIn ann rhs' body)
      | none => if isValue rhs then some (store, body.subst1 rhs) else none
  | .fix self body => some (store, body.subst1 (.fix self body))
  | _ => none

/-- Up to `fuel` steps, stopping early where no step applies. (Fuel because
`fix` admits divergence.) -/
def run : Nat → DbStore A → Expr A → DbStore A × Expr A
  | 0, store, expr => (store, expr)
  | fuel + 1, store, expr =>
      match step? store expr with
      | some (store', next) => run fuel store' next
      | none => (store, expr)

end Eval
end EPL
