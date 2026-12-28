import EPL.Infer
import EPL.Runtime
import EPL.AffineCheck

/-!
# Programs as they start

What a checked program runs from, and what is asked of the database it is run
against.
-/

namespace EPL

mutual
/-- The rows that the expression holds: each entity value's type and row id. -/
def Expr.entityRows : Expr A → List (DeclId × RowId)
  | .versioned (.entity entity row _) => [(entity, row)]
  | .lit _ | .primOp _ | .ctor _ | .var _ | .versioned (.db _) => []
  | .lambda _ _ body | .fix _ body => body.entityRows
  | .app function argument _ _ => function.entityRows ++ argument.entityRows
  | .letIn _ rhs body => rhs.entityRows ++ body.entityRows
  | .match scrutinee branches => scrutinee.entityRows ++ Expr.entityRowsBranches branches

/-- `Expr.entityRows` of every branch body. -/
def Expr.entityRowsBranches : List (Pattern × Expr A) → List (DeclId × RowId)
  | [] => []
  | (_, body) :: rest => body.entityRows ++ Expr.entityRowsBranches rest
end

/-- `value` can be stored in a column of type `column` (its version `bvar 0`):

* it is a value, with exhaustive matches and affine use of dbs in the
  functions it holds, and it holds no db;
* its links are to rows that exist;
* it has the column's type at whatever version it is read
  (`Expr.retag`). -/
structure DbStore.ColumnValue (sig : Signature) (store : DbStore SemTy) (column : SemTy)
    (value : Elab) : Prop where
  isValue : Eval.Value value
  exhaustive : Exhaustive sig value
  affine : Affine sig [] value []
  links : ∀ entity row, (entity, row) ∈ value.entityRows → row < store.count entity
  typed : ∀ k tag, tag < k →
    RuntimeTyping sig k [] 0 .pure (value.retag tag) (column.instantiate [.rigid tag] [] [])

/-- A well-formed store for `sig`: rows only of entity types that `sig`
declares, each with a value for each of its columns
(`DbStore.ColumnValue`). -/
def DbStore.WF (sig : Signature) (store : DbStore SemTy) : Prop :=
  ∀ (entity : DeclId) (rows : List (List Elab)), store.rows[entity]? = some rows → rows ≠ [] →
    ∃ decl, sig.entity? entity = some decl ∧
      ∀ row ∈ rows, List.Forall₂ (store.ColumnValue sig) decl.columns row

/-- Where an accepted program without a db starts: its elaboration, with an
empty store. -/
def InferenceResult.start (result : InferenceResult) : DbStore SemTy × Elab :=
  (.empty, result.elaboration)

/-- Where a whole program starts: its elaboration, with its db the
db at the store's current version. -/
def InferenceResult.startProgram (result : InferenceResult) (store : DbStore SemTy) :
    DbStore SemTy × Elab :=
  (store, result.elaboration.subst1 (.versioned (.db store.current)))

end EPL
