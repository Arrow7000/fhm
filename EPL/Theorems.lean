import EPL.Spec.Affine
import EPL.Spec.Erase
import EPL.Spec.Resolve
import EPL.Spec.Start

/-!
# EPL: the headline theorems

There are two kinds of program: closed ones (`infer`), and whole programs that
get a db (`inferProgram`). For each:

* `infer_eq_ok_iff`, `infer_eq_error_iff`: inference accepts exactly the
  programs that have a least typing (`IsLeastTyping`), and returns it, except
  that it may report that something is ambiguous (`IsAmbiguity`).
* `infer_eq_ok_iff_of_noAffine`: without dbs, and with every signature that has
  binders written out in full, nothing is ever ambiguous, so there is no
  exception.
* `infer_complete`, `inferProgram_complete`: in general, when inference reports
  an ambiguity, the types really leave something open. `Settled` and
  `Ambiguous` say what that means without mentioning inference.
* `infer_type_safety`: an accepted closed program whose matches are
  exhaustive and whose use of dbs is `Affine` never gets stuck.
* `program_no_stale_reads`: the same for a whole program, which owns its db,
  against any well-formed store (`DbStore.WF`). A read
  through an entity of a version that is no longer current would be stuck, so
  it never happens.
* `infer_run_erase`, `program_run_erase`: an accepted program computes what the
  program as written computes. Types, modes and notes do not affect it.
* `checkAffine_iff` (in `EPL.Spec.Affine`): the check of how dbs are used accepts
  exactly what `Affine` allows.
* `evaluate`, `evaluateProgram`: infer, check, and run, returning a typed value
  or a typed term that can still step.

The proofs are in `EPL.Spec`: `EPL.Spec.Resolve` for inference, and
`EPL.Spec.Safety` for evaluation, with the invariant `Owned`
(`EPL.Spec.Owned`).
-/

namespace EPL

/-! ## Inference -/

private theorem Ctx.wf_nil {k : Nat} : Ctx.WF k ([] : Ctx Empty) := by simp [Ctx.WF]

private theorem Ctx.modesOk_nil {sig : Signature} : Ctx.ModesOk sig ([] : Ctx Empty) := by
  simp [Ctx.ModesOk]

private theorem programCtx_wf : programCtx.WF 1 := by
  intro scheme mem
  simp only [programCtx, List.mem_singleton] at mem
  subst mem
  simp [Scheme.WF, Scheme.mono, Ty.db, Ty.Scoped]

private theorem programCtx_modesOk {sig : Signature} : Ctx.ModesOk sig programCtx := by
  intro scheme mem
  simp only [programCtx, List.mem_singleton] at mem
  subst mem
  simp [Scheme.mono, Ty.db, Ty.ModesOk]

/-- `infer_eq_ok_iff`, for any context. -/
private theorem inferIn_eq_ok_iff {sig : Signature} {k : Nat} {ctx : Ctx Empty} {src : Source}
    {result : InferenceResult} (ctxWF : ctx.WF k) (ctxOk : ctx.ModesOk sig) :
    (inferIn sig k ctx src).map Prod.fst = .ok result ↔
      IsLeastTyping sig k ctx src result ∧
        ∀ error, (inferIn sig k ctx src).map Prod.fst = .error error →
          ¬ error.reason.IsAmbiguity := by
  cases run : inferIn sig k ctx src with
  | ok found =>
      obtain ⟨found, types⟩ := found
      have least := inferIn_ok ctxWF ctxOk run
      constructor
      · intro equal
        cases equal
        exact ⟨least, fun error rejected => by cases rejected⟩
      · rintro ⟨least', -⟩
        rw [least'.unique least]
        rfl
  | error error =>
      constructor
      · intro equal
        cases equal
      · rintro ⟨least, clear⟩
        exact (inferIn_error ctxWF ctxOk run least fun h => absurd h (clear error rfl)).elim

/-- **Soundness and completeness.** `infer` returns `result` exactly if it is
the program's least typing and inference finds nothing ambiguous. -/
theorem infer_eq_ok_iff {sig : Signature} {src : Source} {result : InferenceResult} :
    infer sig src = .ok result ↔
      IsLeastTyping sig 0 [] src result ∧
        ∀ error, infer sig src = .error error → ¬ error.reason.IsAmbiguity :=
  inferIn_eq_ok_iff Ctx.wf_nil Ctx.modesOk_nil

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

/-- A program with a least typing is accepted, if no error could be an
ambiguity. -/
private theorem inferIn_complete {sig : Signature} {k : Nat} {ctx : Ctx Empty} {src : Source}
    {result : InferenceResult} (ctxWF : ctx.WF k) (ctxOk : ctx.ModesOk sig)
    (least : IsLeastTyping sig k ctx src result)
    (clear : (sig.NoAffine ∧ src.signaturesComplete = true) ∨
      (TypingWith sig (Settled sig) k ctx ctx.length .pure src result.elaboration result.ty ∧
        ¬ Ambiguous sig k ctx src result)) :
    (inferIn sig k ctx src).map Prod.fst = .ok result := by
  cases run : inferIn sig k ctx src with
  | error error => exact (inferIn_error ctxWF ctxOk run least fun _ => clear).elim
  | ok found =>
      obtain ⟨found, types⟩ := found
      rw [least.unique (inferIn_ok ctxWF ctxOk run)]
      rfl

/-- **Without dbs, nothing is ambiguous.** In a signature without affine types,
`infer` accepts exactly the programs that have a least typing, as long as
signatures with binders are written out in full
(`Expr.signaturesComplete`). -/
theorem infer_eq_ok_iff_of_noAffine {sig : Signature} {src : Source} {result : InferenceResult}
    (noAffine : sig.NoAffine) (complete : src.signaturesComplete = true) :
    infer sig src = .ok result ↔ IsLeastTyping sig 0 [] src result :=
  ⟨fun accepted => (infer_eq_ok_iff.mp accepted).1, fun least =>
    inferIn_complete Ctx.wf_nil Ctx.modesOk_nil least (.inl ⟨noAffine, complete⟩)⟩

/-- **An ambiguity is a real one.** `infer` accepts every program that has a
least typing, if the holes of its signatures are settled by their definitions
(`Settled`) and it is not `Ambiguous`. Neither mentions inference. So when it
says that something is ambiguous, the types really leave it open. -/
theorem infer_complete {sig : Signature} {src : Source} {result : InferenceResult}
    (least : IsLeastTyping sig 0 [] src result)
    (settled : TypingWith sig (Settled sig) 0 [] 0 .pure src result.elaboration result.ty)
    (unambiguous : ¬ Ambiguous sig 0 [] src result) : infer sig src = .ok result :=
  inferIn_complete Ctx.wf_nil Ctx.modesOk_nil least (.inr ⟨settled, unambiguous⟩)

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
    Typing sig 0 [] 0 .pure src result.elaboration result.ty :=
  (infer_sound accepted).typing

/-- The inferred type is closed. -/
theorem infer_ty_wf {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) : result.ty.WF 0 :=
  TypingWith.regular Ctx.wf_nil (infer_sound accepted)

/-- `infer_eq_ok_iff` for a whole program: `src` with its db the variable 0, at
version `rigid 0` (`programCtx`). -/
theorem inferProgram_eq_ok_iff {sig : Signature} {src : Source} {result : InferenceResult} :
    inferProgram sig src = .ok result ↔
      IsLeastTyping sig 1 programCtx src result ∧
        ∀ error, inferProgram sig src = .error error → ¬ error.reason.IsAmbiguity :=
  inferIn_eq_ok_iff programCtx_wf programCtx_modesOk

/-- `infer_complete` for a whole program. -/
theorem inferProgram_complete {sig : Signature} {src : Source} {result : InferenceResult}
    (least : IsLeastTyping sig 1 programCtx src result)
    (settled : TypingWith sig (Settled sig) 1 programCtx 1 .pure src result.elaboration result.ty)
    (unambiguous : ¬ Ambiguous sig 1 programCtx src result) :
    inferProgram sig src = .ok result :=
  inferIn_complete programCtx_wf programCtx_modesOk least (.inr ⟨settled, unambiguous⟩)

/-! ## Accepted programs run safely -/

/-- The empty store is well formed: the theorems about stores apply to a program
that starts with no rows. -/
theorem DbStore.wf_empty {sig : Signature} : (DbStore.empty : DbStore SemTy).WF sig := by
  intro entity rows found
  simp [DbStore.empty] at found

private theorem Config.typed (config : Config sig k ty store expr) :
    RuntimeTyping sig k [] .pure expr ty := by
  obtain ⟨_, _, owned⟩ := config.owned
  exact owned.runtimeTyping

/-- Every term an accepted program reaches has its type. (At some depth: one
rigid level per version of the db, see `RuntimeTyping`.) -/
theorem infer_steps_typed {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) (exhaustive : Exhaustive sig src)
    (affine : Affine sig [] result.elaboration after)
    (steps : Eval.Steps result.start (store, expr)) :
    ∃ k, RuntimeTyping sig k [] .pure expr result.ty := by
  obtain ⟨k, -, config⟩ := (Config.start (infer_sound accepted) exhaustive affine
    DbStore.wf_empty ⟨rfl, rfl⟩).steps steps
  exact ⟨k, config.typed⟩

/-- **Type safety.** An accepted program whose matches are exhaustive and whose
use of dbs is affine never gets stuck. -/
theorem infer_type_safety {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) (exhaustive : Exhaustive sig src)
    (affine : Affine sig [] result.elaboration after)
    (steps : Eval.Steps result.start (store, expr)) :
    Eval.Value expr ∨ ∃ store' next, Eval.Step store expr store' next := by
  obtain ⟨_, -, config⟩ := (Config.start (infer_sound accepted) exhaustive affine
    DbStore.wf_empty ⟨rfl, rfl⟩).steps steps
  exact config.progress

/-! ## Whole programs: no stale reads -/

/-- Every term a whole program reaches has its type, at some depth: each
`persist` adds a version, so the depth grows. -/
theorem program_steps_typed {sig : Signature} {src : Source} {result : InferenceResult}
    {store₀ store : DbStore SemTy} {expr : Elab} {after : List Usage}
    (hasDb : sig.HasDb) (accepted : inferProgram sig src = .ok result)
    (exhaustive : Exhaustive sig src)
    (affine : Affine sig [.affine (.owned false)] result.elaboration after)
    (storeWF : store₀.WF sig) (initial : store₀.current = 0 ∧ store₀.fresh = 1)
    (steps : Eval.Steps (result.startProgram store₀) (store, expr)) :
    ∃ k, RuntimeTyping sig k [] .pure expr result.ty := by
  obtain ⟨k, -, config⟩ := (Config.startProgram hasDb (inferProgram_eq_ok_iff.mp accepted).1.1
    exhaustive affine storeWF initial).steps steps
  exact ⟨k, config.typed⟩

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
  obtain ⟨_, -, config⟩ := (Config.startProgram hasDb (inferProgram_eq_ok_iff.mp accepted).1.1
    exhaustive affine storeWF initial).steps steps
  exact config.progress

/-! ## Types do not affect running -/

/-- What inference fills in does not affect what a program computes: running
its elaboration, then erasing, is running the program as written, erased. -/
theorem infer_run_erase {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : infer sig src = .ok result) (fuel : Nat) :
    Eval.eraseState (Eval.run fuel result.start.1 result.start.2) =
      Eval.run fuel .empty src.erase := by
  rw [← (infer_sound accepted).erase, InferenceResult.start, ← Eval.run_erase,
    DbStore.erase_empty]

/-- `infer_run_erase` for a whole program, whose db (variable 0) is the db at
the store's current version. -/
theorem program_run_erase {sig : Signature} {src : Source} {result : InferenceResult}
    (accepted : inferProgram sig src = .ok result) (store : DbStore SemTy) (fuel : Nat) :
    Eval.eraseState
        (Eval.run fuel (result.startProgram store).1 (result.startProgram store).2) =
      Eval.run fuel store.erase (src.erase.subst1 (.versioned (.db store.current))) := by
  rw [← (inferProgram_eq_ok_iff.mp accepted).1.1.erase, InferenceResult.startProgram,
    ← Eval.run_erase, Expr.erase_subst1]
  rfl

/-! ## A proof-carrying pipeline -/

/-- The result of running a program of type `ty` from `start` with bounded
fuel, carrying its own evidence. -/
inductive Eval.Outcome (sig : Signature) (start : DbStore SemTy × Elab) (ty : SemTy) : Type
  /-- Evaluation finished at a value. -/
  | value (store : DbStore SemTy) (result : Elab)
      (steps : Eval.Steps start (store, result))
      (isValue : Eval.Value result)
      (typed : ∃ k, RuntimeTyping sig k [] .pure result ty)
  /-- Fuel ran out at a typed term that can still step. -/
  | running (store : DbStore SemTy) (current : Elab) (next : DbStore SemTy × Elab)
      (steps : Eval.Steps start (store, current))
      (typed : ∃ k, RuntimeTyping sig k [] .pure current ty)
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
      ∃ k, RuntimeTyping sig k [] .pure expr ty)
    (safe : ∀ store expr, Eval.Steps start (store, expr) →
      Eval.Value expr ∨ ∃ store' next, Eval.Step store expr store' next) :
    Eval.Outcome sig start ty :=
  let final := Eval.run fuel start.1 start.2
  have steps := Eval.run_steps fuel start.1 start.2
  match stepped : Eval.step? final.1 final.2 with
  | some next =>
      .running final.1 final.2 next steps (typed _ _ steps) (Eval.step?_sound stepped)
  | none =>
      .value final.1 final.2 steps
        (by
          rcases safe _ _ steps with value | ⟨store', next, step⟩
          · exact value
          · rw [Eval.step?_complete step] at stepped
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
        match checked : checkAffine sig [] result.elaboration with
        | .error error => .error (.notAffine error)
        | .ok _ =>
            .ok ⟨result, Eval.outcome fuel result.start result.ty
              (fun _ _ steps => infer_steps_typed accepted (Expr.exhaustive_iff.mp exhaustive)
                (checkAffine_sound checked) steps)
              (fun _ _ steps =>
                infer_type_safety accepted (Expr.exhaustive_iff.mp exhaustive)
                  (checkAffine_sound checked) steps)⟩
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
                  program_steps_typed hasDb accepted (Expr.exhaustive_iff.mp exhaustive)
                    (checkAffine_sound checked) DbStore.wf_empty ⟨rfl, rfl⟩ steps)
                (fun _ _ steps => program_no_stale_reads hasDb accepted
                  (Expr.exhaustive_iff.mp exhaustive) (checkAffine_sound checked)
                  DbStore.wf_empty ⟨rfl, rfl⟩ steps)⟩
        else .error .notExhaustive
  else .error .noDb

/-! ## Axioms

The build fails if a headline theorem comes to depend on anything but Lean's
three standard axioms. -/

/-- info: 'EPL.infer_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms infer_eq_ok_iff

/-- info: 'EPL.infer_eq_ok_iff_of_noAffine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms infer_eq_ok_iff_of_noAffine

/-- info: 'EPL.infer_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms infer_complete

/-- info: 'EPL.inferProgram_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inferProgram_complete

/-- info: 'EPL.infer_eq_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms infer_eq_error_iff

/-- info: 'EPL.inferProgram_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inferProgram_eq_ok_iff

/-- info: 'EPL.infer_type_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms infer_type_safety

/-- info: 'EPL.program_steps_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_steps_typed

/-- info: 'EPL.program_no_stale_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_no_stale_reads

/-- info: 'EPL.checkAffine_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkAffine_iff

/-- info: 'EPL.infer_run_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms infer_run_erase

/-- info: 'EPL.program_run_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_run_erase

/-- info: 'EPL.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evaluate

/-- info: 'EPL.evaluateProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evaluateProgram

end EPL
