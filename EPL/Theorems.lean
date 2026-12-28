import EPL.Least
import EPL.Programs

/-!
# EPL: the headline theorems

**Statements only, for now.** Effects, ownership, affinity and the versioned
store changed every definition the proofs in `EPL.Spec` are about; the
proofs are being redone, and until they are, most theorems here are `sorry`.
The axiom guards at the end come back with the proofs.

There are two kinds of program: closed ones (`infer`), and whole programs that
get a db (`inferProgram`). For each:

* `infer_eq_ok_iff`, `infer_eq_error_iff`: inference accepts exactly the
  programs that have a least typing (`IsLeastTyping`), and returns it, except
  that it may report that something is ambiguous (`IsAmbiguity`).
* `infer_type_safety`: an accepted closed program whose matches are
  exhaustive never gets stuck.
* `program_no_stale_reads`: the same for a whole program that also uses its db
  affinely (`Affine`), against any well-formed store (`DbStore.WF`). A read
  through an entity of a version that is no longer current would be stuck, so
  it never happens.
* `evaluate`, `evaluateProgram`: infer, check, and run, returning a typed value
  or a typed term that can still step.
-/

namespace EPL

/-! ## Inference -/

/-- **Soundness and completeness.** `infer` returns `result` exactly if it is
the program's least typing and inference finds nothing ambiguous. -/
theorem infer_eq_ok_iff {sig : Signature} {src : Source} {result : InferenceResult} :
    infer sig src = .ok result ↔
      IsLeastTyping sig 0 [] src result ∧
        ∀ error, infer sig src = .error error → ¬ error.reason.IsAmbiguity := by
  sorry

/-- `infer` rejects exactly the programs that have no least typing, and those
in which it finds something ambiguous. So any other error, such as a type
mismatch, is never a false alarm. Which error it reports is not specified. -/
theorem infer_eq_error_iff {sig : Signature} {src : Source} :
    (∃ error, infer sig src = .error error) ↔
      (¬ ∃ result, IsLeastTyping sig 0 [] src result) ∨
        ∃ error, infer sig src = .error error ∧ error.reason.IsAmbiguity := by
  constructor
  · rintro ⟨error, rejected⟩
    by_cases least : ∃ result, IsLeastTyping sig 0 [] src result
    · obtain ⟨result, least⟩ := least
      refine .inr (by_contra fun none => ?_)
      have accepted := infer_eq_ok_iff.mpr ⟨least, fun error rejected ambiguous =>
        none ⟨error, rejected, ambiguous⟩⟩
      rw [rejected] at accepted
      cases accepted
    · exact .inl least
  · rintro (none | ⟨error, rejected, -⟩)
    · cases run : infer sig src with
      | error error => exact ⟨error, rfl⟩
      | ok result => exact (none ⟨result, (infer_eq_ok_iff.mp run).1⟩).elim
    · exact ⟨error, rejected⟩

/-- An accepted program elaborates, as the whole program (no db, depth 0,
reading nothing). -/
theorem infer_sound {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) :
    Elaborates sig 0 [] 0 .pure src result.elaboration result.ty :=
  (infer_eq_ok_iff.mp accepted).1.1

/-- An accepted program's elaboration and type are the least: every typing of
the program is them, with some effects and modes raised. -/
theorem infer_least {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result)
    (typing : Typing sig 0 [] 0 .pure src elaboration ty) :
    result.elaboration.Le elaboration ∧ result.ty.Le ty :=
  (infer_eq_ok_iff.mp accepted).1.2 elaboration ty typing

/-- An accepted program is typed at the inferred elaboration and type. -/
theorem infer_typing {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) :
    Typing sig 0 [] 0 .pure src result.elaboration result.ty := by
  sorry

/-- The inferred type is closed. -/
theorem infer_ty_wf {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) : result.ty.WF 0 := by
  sorry

/-- `infer_eq_ok_iff` for a whole program: `src` with its db the variable 0, at
version `rigid 0` (`programCtx`). -/
theorem inferProgram_eq_ok_iff {sig : Signature} {src : Source} {result : InferenceResult} :
    inferProgram sig src = .ok result ↔
      IsLeastTyping sig 1 programCtx src result ∧
        ∀ error, inferProgram sig src = .error error → ¬ error.reason.IsAmbiguity := by
  sorry

/-! ## Checks -/

/-- The affinity check accepts only what the relation allows. -/
theorem checkAffine_sound {sig : Signature} {usages after : List Usage} {expr : Elab}
    (checked : checkAffine sig usages expr = .ok after) : Affine sig usages expr after := by
  sorry

/-- The exhaustiveness check decides the relation. -/
theorem Expr.exhaustive_iff' {sig : Signature} {expr : Expr A} :
    expr.exhaustive sig = true ↔ Exhaustive sig expr := by
  sorry

/-! ## Accepted programs run safely -/

/-- An accepted program's elaboration is typed as a running program. -/
theorem infer_runtimeTyping {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) :
    RuntimeTyping sig 0 [] 0 .pure result.elaboration result.ty := by
  sorry

/-- Every term an accepted program reaches has its type. -/
theorem infer_steps_typed {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result)
    (steps : Eval.Steps result.start (store, expr)) :
    RuntimeTyping sig 0 [] 0 .pure expr result.ty := by
  sorry

/-- **Type safety.** An accepted program whose matches are exhaustive never
gets stuck. (It has no db, so it need not be `Affine`.) -/
theorem infer_type_safety {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) (exhaustive : Exhaustive sig src)
    (steps : Eval.Steps result.start (store, expr)) :
    Eval.Value expr ∨ ∃ store' next, Eval.Step store expr store' next := by
  sorry

/-! ## Whole programs: no stale reads -/

/-- Every term a whole program reaches has its type, at some depth: each
`persist` adds a version, so the depth grows. -/
theorem program_steps_typed {sig : Signature} {src : Source} {result : InferenceResult}
    {store₀ store : DbStore SemTy} {expr : Elab}
    (hasDb : sig.HasDb) (accepted : inferProgram sig src = .ok result)
    (storeWF : store₀.WF sig) (initial : store₀.current = 0 ∧ store₀.fresh = 1)
    (steps : Eval.Steps (result.startProgram store₀) (store, expr)) :
    ∃ k, RuntimeTyping sig k [] 0 .pure expr result.ty := by
  sorry

/-- **No stale reads.** A whole program that is accepted, exhaustive and
affine (its db owned), run against a well-formed store at version 0, never
gets stuck. A read through an entity of a version that is not current would be
stuck (`Eval.Step.field`), as would a query or a write through an old db; so
every read sees current data. -/
theorem program_no_stale_reads {sig : Signature} {src : Source} {result : InferenceResult}
    {store₀ store : DbStore SemTy} {expr : Elab} {after : List Usage}
    (hasDb : sig.HasDb) (accepted : inferProgram sig src = .ok result)
    (exhaustive : Exhaustive sig src)
    (affine : Affine sig [.affine (.owned false)] result.elaboration after)
    (storeWF : store₀.WF sig) (initial : store₀.current = 0 ∧ store₀.fresh = 1)
    (steps : Eval.Steps (result.startProgram store₀) (store, expr)) :
    Eval.Value expr ∨ ∃ store' next, Eval.Step store expr store' next := by
  sorry

/-- The empty store is well formed, so the two theorems above apply to a
program that starts with no rows. -/
theorem DbStore.wf_empty {sig : Signature} : (DbStore.empty : DbStore SemTy).WF sig := by
  intro entity rows found
  simp [DbStore.empty] at found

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

/-- The database when evaluation stopped. -/
def Eval.Outcome.store : Eval.Outcome sig start ty → DbStore SemTy
  | .value store .. | .running store .. => store

/-- Why `evaluate` did not run a program. -/
inductive EvalError where
  /-- Inference rejected the program. -/
  | rejected (error : InferError)
  /-- The program is accepted, but one of its matches is not exhaustive. -/
  | notExhaustive
  /-- The program is accepted, but uses a db where it is not live. -/
  | notAffine (error : AffineError)
  /-- A whole program, but its signature does not declare `Db`, `AnyDb` and
  `Draft` (`Signature.HasDb`). -/
  | noDb
  deriving DecidableEq, Repr

/-- Run `start` for at most `fuel` steps, given that whatever it reaches is
typed and not stuck. -/
def Eval.outcome {sig : Signature} (fuel : Nat) (start : DbStore SemTy × Elab) (ty : SemTy)
    (typed : ∀ store expr, Eval.Steps start (store, expr) →
      ∃ k, RuntimeTyping sig k [] 0 .pure expr ty)
    (safe : ∀ store expr, Eval.Steps start (store, expr) →
      Eval.Value expr ∨ ∃ store' next, Eval.Step store expr store' next) :
    Eval.Outcome sig start ty :=
  let final := Eval.run fuel start.1 start.2
  have steps := Eval.run_steps' fuel start.1 start.2
  match stepped : Eval.step? final.1 final.2 with
  | some next =>
      .running final.1 final.2 next steps (typed _ _ steps) (Eval.step?_sound' stepped)
  | none =>
      .value final.1 final.2 steps
        (by
          rcases safe _ _ steps with value | ⟨store', next, step⟩
          · exact value
          · rw [Eval.step?_complete' step] at stepped
            exact Option.noConfusion stepped)
        (typed _ _ steps)

/-- Infer `src`, check that its matches are exhaustive and its use of dbs is
affine, then run its elaboration for at most `fuel` steps. Programs that pass
cannot get stuck, by construction of `Eval.Outcome`. -/
def evaluate (sig : Signature) (src : Source) (fuel : Nat) :
    Except EvalError ((result : InferenceResult) × Eval.Outcome sig result.start result.ty) :=
  match accepted : infer sig src with
  | .error error => .error (.rejected error)
  | .ok result =>
      if exhaustive : src.exhaustive sig = true then
        match checkAffine sig [] result.elaboration with
        | .error error => .error (.notAffine error)
        | .ok _ =>
            .ok ⟨result, Eval.outcome fuel result.start result.ty
              (fun _ _ steps => ⟨0, infer_steps_typed accepted steps⟩)
              (fun _ _ steps =>
                infer_type_safety accepted (Expr.exhaustive_iff'.mp exhaustive) steps)⟩
      else .error .notExhaustive

/-- `evaluate` for a whole program, which gets its db, starting with no rows. -/
def evaluateProgram (sig : Signature) (src : Source) (fuel : Nat) :
    Except EvalError
      ((result : InferenceResult) × Eval.Outcome sig (result.startProgram .empty) result.ty) :=
  if hasDb : sig.HasDb then
    match accepted : inferProgram sig src with
    | .error error => .error (.rejected error)
    | .ok result =>
        if exhaustive : src.exhaustive sig = true then
          match checked : checkAffine sig [.affine (.owned false)] result.elaboration with
          | .error error => .error (.notAffine error)
          | .ok _ =>
              .ok ⟨result, Eval.outcome fuel (result.startProgram .empty) result.ty
                (fun _ _ steps =>
                  program_steps_typed hasDb accepted DbStore.wf_empty ⟨rfl, rfl⟩ steps)
                (fun _ _ steps => program_no_stale_reads hasDb accepted
                  (Expr.exhaustive_iff'.mp exhaustive) (checkAffine_sound checked)
                  DbStore.wf_empty ⟨rfl, rfl⟩ steps)⟩
        else .error .notExhaustive
  else .error .noDb

end EPL
