import EPL.Runtime
import EPL.AffineCheck

/-!
# EPL: the headline theorems

**Statements only, for now.** Effects, ownership, affinity and the versioned
store changed every definition the proofs in `EPL.Spec` are about; the
proofs are being redone, and until they are, every theorem here is `sorry`.
The axiom guards at the end come back with the proofs.

* `infer_sound`: inference returns an elaboration.
* `infer_least`, `infer_eq_ok_iff`: inference accepts exactly the programs
  with a *least* typing, and returns it. Least, not unique: an effect that
  nothing constrains could be anything, and inference makes it `pure`
  (effects erase, so any choice runs the same). `Expr.EffectLe` is the order:
  the same program and types, with some effects lowered to `pure`.
* `infer_type_safety`: an accepted closed program whose matches are
  exhaustive and whose use of dbs is `Affine` never gets stuck.
* `program_no_stale_reads`: the same for a whole program, which gets its db
  (`inferProgram`) and runs against a well-formed store: it never gets
  stuck, so in particular it never reads through an entity of a version that
  is no longer current (that read would be stuck).
* `evaluate`: infer, check, and run, returning a typed value or a typed term
  that can still step.
-/

namespace EPL

/-! ## Lowering effects -/

mutual
/-- `left` is `right` with some of its effects lowered to `pure`. -/
inductive Ty.EffectLe : SemTy → SemTy → Prop
  | prim : Ty.EffectLe (.prim name) (.prim name)
  | arrow :
      Ty.EffectLe domain domain' →
      Eff.EffectLe effect effect' →
      Ty.EffectLe codomain codomain' →
      Ty.EffectLe (.arrow domain mode effect codomain) (.arrow domain' mode effect' codomain')
  | con : Ty.EffectLe (.con decl) (.con decl)
  | app :
      Ty.EffectLe function function' →
      Ty.EffectLe argument argument' →
      Ty.EffectLe (.app function argument) (.app function' argument')
  | bvar : Ty.EffectLe (.bvar index) (.bvar index)
  | rigid : Ty.EffectLe (.rigid level) (.rigid level)

/-- `pure` is below every effect; any other effect only below itself. -/
inductive Eff.EffectLe : SemEff → SemEff → Prop
  | pure : Eff.EffectLe .pure effect
  | refl : Eff.EffectLe effect effect
end

/-- `Ty.EffectLe` on optional annotations. -/
def Ty.EffectLeOpt : Option SemTy → Option SemTy → Prop
  | none, none => True
  | some left, some right => left.EffectLe right
  | _, _ => False

mutual
/-- `left` is `right` with some effects lowered to `pure`: the same program,
with the same annotations except for effects, and the same notes, except that
a call that `left` makes pure may read through a db in `right`. -/
def Expr.EffectLe : Elab → Elab → Prop
  | .lit literal, .lit literal' => literal = literal'
  | .primOp op, .primOp op' => op = op'
  | .ctor ref, .ctor ref' => ref = ref'
  | .var index, .var index' => index = index'
  | .versioned value, .versioned value' => value = value'
  | .lambda param mode body, .lambda param' mode' body' =>
      Ty.EffectLeOpt param param' ∧ mode = mode' ∧ Expr.EffectLe body body'
  | .app function argument lent via, .app function' argument' lent' via' =>
      Expr.EffectLe function function' ∧ Expr.EffectLe argument argument' ∧ lent = lent' ∧
        (via = .pure ∨ via = via')
  | .letIn ann rhs body, .letIn ann' rhs' body' =>
      (match ann, ann' with
        | none, none => True
        | some ann, some ann' =>
            ann.arity = ann'.arity ∧ ann.effects = ann'.effects ∧ ann.body.EffectLe ann'.body
        | _, _ => False) ∧
        Expr.EffectLe rhs rhs' ∧ Expr.EffectLe body body'
  | .fix self body, .fix self' body' => Ty.EffectLeOpt self self' ∧ Expr.EffectLe body body'
  | .match scrutinee branches, .match scrutinee' branches' =>
      Expr.EffectLe scrutinee scrutinee' ∧ Expr.EffectLeBranches branches branches'
  | _, _ => False

/-- `Expr.EffectLe` on branch lists: the same patterns, bodies related. -/
def Expr.EffectLeBranches : List (Pattern × Elab) → List (Pattern × Elab) → Prop
  | [], [] => True
  | (pattern, body) :: rest, (pattern', body') :: rest' =>
      pattern = pattern' ∧ Expr.EffectLe body body' ∧ Expr.EffectLeBranches rest rest'
  | _, _ => False
end

/-! ## Inference -/

/-- An accepted program elaborates, as the whole program (no db, depth 0,
reading nothing). -/
theorem infer_sound {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) :
    Elaborates sig 0 [] 0 .pure src result.elaboration result.ty := by
  sorry

/-- An accepted program's elaboration and type are the least: every typing of
the program is them, with some effects raised from `pure`. -/
theorem infer_least {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result)
    (typing : Typing sig 0 [] 0 .pure src elaboration ty) :
    result.elaboration.EffectLe elaboration ∧ result.ty.EffectLe ty := by
  sorry

/-- **Soundness and completeness.** `infer` accepts exactly the programs that
elaborate with a least typing, and returns that typing. -/
theorem infer_eq_ok_iff {sig : Signature} {src : Source} {result : InferenceResult} :
    infer sig src = .ok result ↔
      Elaborates sig 0 [] 0 .pure src result.elaboration result.ty ∧
        ∀ elaboration ty, Typing sig 0 [] 0 .pure src elaboration ty →
          result.elaboration.EffectLe elaboration ∧ result.ty.EffectLe ty := by
  sorry

/-! ## Checks -/

/-- The affinity check decides the relation. -/
theorem checkAffine_sound {sig : Signature} {usages after : List Usage} {expr : Elab}
    (checked : checkAffine sig usages expr = .ok after) : Affine sig usages expr after := by
  sorry

/-- The exhaustiveness check decides the relation. -/
theorem Expr.exhaustive_iff' {sig : Signature} {expr : Expr A} :
    expr.exhaustive sig = true ↔ Exhaustive sig expr := by
  sorry

/-! ## Accepted programs run safely -/

/-- Where an accepted program starts: its elaboration, with an empty store. -/
def InferenceResult.start (result : InferenceResult) : DbStore SemTy × Elab :=
  (.empty, result.elaboration)

/-- Every term an accepted program reaches is typed at its type, at some
depth (each `persist` adds a version, so the depth grows). -/
theorem infer_steps_typed {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result)
    (steps : Eval.Steps result.start (store, expr)) :
    ∃ k, RuntimeTyping sig k [] 0 .pure expr result.ty := by
  sorry

/-- **Type safety, and no stale reads.** An accepted program whose matches are
exhaustive and whose use of dbs is affine never gets stuck. A read through an
entity of a version that is not current would be stuck (`Eval.Step.field`),
so every read sees current data. -/
theorem infer_type_safety {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) (exhaustive : Exhaustive sig src)
    (affine : Affine sig [] result.elaboration after)
    (steps : Eval.Steps result.start (store, expr)) :
    Eval.Value expr ∨ ∃ store' next, Eval.Step store expr store' next := by
  sorry

/-! ## Whole programs: no stale reads -/

/-- A well-formed store for `sig`: every entity type's rows have its columns,
each a value of the column's type at whatever version it is read
(`Expr.retag`), and the rows of data types are empty. -/
def DbStore.WF (sig : Signature) (store : DbStore SemTy) : Prop :=
  ∀ (entity : DeclId) (rows : List (List Elab)), store.rows[entity]? = some rows →
    rows = [] ∨
      ∃ decl, sig.entity? entity = some decl ∧
        ∀ row ∈ rows, row.length = decl.columns.length ∧
          ∀ (index : Nat) (value : Elab) (column : SemTy),
            row[index]? = some value → decl.columns[index]? = some column →
              Eval.Value value ∧
                ∀ k tag, tag < k →
                  RuntimeTyping sig k [] 0 .pure (value.retag tag)
                    (column.instantiate [.rigid tag] [] [])

/-- Where a whole program starts: its elaboration, with its db the
db at the store's current version. -/
def InferenceResult.startProgram (result : InferenceResult) (store : DbStore SemTy) :
    DbStore SemTy × Elab :=
  (store, result.elaboration.subst1 (.versioned (.db store.current)))

/-- **No stale reads.** A whole program that is accepted, exhaustive and
affine (its db owned), run against a well-formed store at version 0, never
gets stuck. A read through an entity of a version that is not current would be
stuck (`Eval.Step.field`), as would a query or a write through an old db; so
every read sees current data. -/
theorem program_no_stale_reads {sig : Signature} {src : Source} {result : InferenceResult}
    {store₀ store : DbStore SemTy} {expr : Elab} {after : List Usage}
    (accepted : inferProgram sig src = .ok result) (exhaustive : Exhaustive sig src)
    (affine : Affine sig [.affine (.owned false)] result.elaboration after)
    (storeWF : store₀.WF sig) (initial : store₀.current = 0 ∧ store₀.fresh = 1)
    (steps : Eval.Steps (result.startProgram store₀) (store, expr)) :
    Eval.Value expr ∨ ∃ store' next, Eval.Step store expr store' next := by
  sorry

/-! ## The evaluator -/

/-- `Eval.run` takes steps. -/
theorem Eval.run_steps' (fuel : Nat) (store : DbStore SemTy) (expr : Elab) :
    Eval.Steps (store, expr) (Eval.run fuel store expr) := by
  sorry

/-- `Eval.step?` finds only steps. -/
theorem Eval.step?_sound' {store : DbStore SemTy} {expr : Elab} {next : DbStore SemTy × Elab}
    (found : Eval.step? store expr = some next) : Eval.Step store expr next.1 next.2 := by
  sorry

/-- `Eval.step?` finds every step. -/
theorem Eval.step?_complete' {store store' : DbStore SemTy} {expr next : Elab}
    (step : Eval.Step store expr store' next) : Eval.step? store expr = some (store', next) := by
  sorry

/-! ## A proof-carrying pipeline -/

/-- The result of running a program of type `ty` from `start` with bounded
fuel, carrying its own evidence. -/
inductive Eval.Outcome (sig : Signature) (start : DbStore SemTy × Elab) (ty : SemTy) : Type
  /-- Evaluation finished at a value. -/
  | value (store : DbStore SemTy) (result : Elab)
      (steps : Eval.Steps start (store, result))
      (isValue : Eval.Value result)
      (typed : ∃ k, RuntimeTyping sig k [] 0 .pure result ty)
  /-- Fuel ran out at a typed term that can still step. -/
  | running (store : DbStore SemTy) (current : Elab) (next : DbStore SemTy × Elab)
      (steps : Eval.Steps start (store, current))
      (typed : ∃ k, RuntimeTyping sig k [] 0 .pure current ty)
      (step : Eval.Step store current next.1 next.2)

/-- The final value, or `none` if fuel ran out. -/
def Eval.Outcome.value? : Eval.Outcome sig start ty → Option Elab
  | .value _ result .. => some result
  | .running .. => none

/-- Why `evaluate` did not run a program. -/
inductive EvalError where
  /-- Inference rejected the program. -/
  | rejected (error : InferError)
  /-- The program is accepted, but one of its matches is not exhaustive. -/
  | notExhaustive
  /-- The program is accepted, but uses a db where it is not live. -/
  | notAffine (error : AffineError)
  deriving DecidableEq, Repr

/-- Infer `src`, check that its matches are exhaustive and its use of dbs is
affine, then run its elaboration for at most `fuel` steps. Programs that pass
cannot get stuck, by construction of `Eval.Outcome`. -/
def evaluate (sig : Signature) (src : Source) (fuel : Nat) :
    Except EvalError ((result : InferenceResult) × Eval.Outcome sig result.start result.ty) :=
  match accepted : infer sig src with
  | .error error => .error (.rejected error)
  | .ok result =>
      if exhaustive : src.exhaustive sig = true then
        match checked : checkAffine sig [] result.elaboration with
        | .error error => .error (.notAffine error)
        | .ok _ =>
            let final := Eval.run fuel result.start.1 result.start.2
            have steps := Eval.run_steps' fuel result.start.1 result.start.2
            .ok ⟨result,
              match stepped : Eval.step? final.1 final.2 with
              | some next =>
                  .running final.1 final.2 next steps (infer_steps_typed accepted steps)
                    (Eval.step?_sound' stepped)
              | none =>
                  .value final.1 final.2 steps
                    (by
                      rcases infer_type_safety accepted (Expr.exhaustive_iff'.mp exhaustive)
                        (checkAffine_sound checked) steps with value | ⟨store', next, step⟩
                      · exact value
                      · rw [Eval.step?_complete' step] at stepped
                        exact Option.noConfusion stepped)
                    (infer_steps_typed accepted steps)⟩
      else .error .notExhaustive

end EPL
