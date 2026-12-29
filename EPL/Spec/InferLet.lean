import EPL.Spec.Contested

/-!
# Inference of an explicit let

The one case of `inferAt_spec` that is not about one rule at a time: the
right-hand side is checked generically, one block of rigid levels deeper, its
calls are decided as far as possible, and the annotation's holes must then be
determined.

* `RhsChecked` — what checking the right-hand side against the annotation
  establishes (`rhsChecked`): the same sound/principal pair as `InferPost`,
  for the *completed annotation*, plus what the store keeps.
* What follows from the completed annotation's metavariables all being outer:
  the completion is well formed (`RhsChecked.completes`), the bound scheme
  realizes as the completed scheme (`RhsChecked.realize_scheme`), and the
  completion is `Determined` (`RhsChecked.determined`).
-/

namespace EPL

/-! ## Later states of the store -/

/-- `later` has every metavariable of `store`, with the same sort. -/
private structure Keeps (store later : MStore) : Prop where
  length : store.length ≤ later.length
  sorts : ∀ id < store.length, later.sortOf id = store.sortOf id

private theorem Keeps.trans {first second third : MStore} (one : Keeps first second)
    (two : Keeps second third) : Keeps first third :=
  ⟨one.length.trans two.length, fun id h =>
    (two.sorts id (Nat.lt_of_lt_of_le h one.length)).trans (one.sorts id h)⟩

private theorem Keeps.of_solves {store later : MStore} (solves : store.Solves later) :
    Keeps store later :=
  ⟨Nat.le_of_eq solves.length.symm, fun id _ => solves.sorts id⟩

private theorem Keeps.sortOf {store later : MStore} (keeps : Keeps store later) {id : Nat}
    {sort : MSort} (found : store.sortOf id = some sort) : later.sortOf id = some sort :=
  (keeps.sorts id (MStore.lt_length_of_sortOf found)).trans found

private theorem Keeps.ty {store later : MStore} (keeps : Keeps store later) {ty : InfTy}
    (good : ty.Allocated store ∧ ty.WellSorted store) :
    ty.Allocated later ∧ ty.WellSorted later :=
  ⟨fun id h => Nat.lt_of_lt_of_le (good.1 id h) keeps.length,
    fun id h => keeps.sortOf (good.2.1 id h), fun id h => keeps.sortOf (good.2.2.1 id h),
    fun id h => keeps.sortOf (good.2.2.2 id h)⟩

private theorem Keeps.eff {store later : MStore} (keeps : Keeps store later) {effect : InfEff}
    (good : effect.Allocated store ∧ effect.WellSorted store) :
    effect.Allocated later ∧ effect.WellSorted later :=
  ⟨fun id h => Nat.lt_of_lt_of_le (good.1 id h) keeps.length,
    fun id h => keeps.sortOf (good.2.1 id h), fun id h => keeps.sortOf (good.2.2.1 id h),
    fun id h => keeps.sortOf (good.2.2.2 id h)⟩

private theorem Keeps.mode {store later : MStore} (keeps : Keeps store later) {mode : InfMode}
    (good : mode.Allocated store ∧ mode.WellSorted store) :
    mode.Allocated later ∧ mode.WellSorted later :=
  ⟨fun id h => Nat.lt_of_lt_of_le (good.1 id h) keeps.length,
    fun id h => keeps.sortOf (good.2 id h)⟩

private theorem Keeps.call {sig : Signature} {store later : MStore} (keeps : Keeps store later)
    {call : PendingCall} (good : call.InStore sig store) : call.InStore sig later := by
  obtain ⟨⟨ma, ms, mk⟩, ⟨ea, es, ek⟩, argumentTy, locals, eff, lendable, localsDb⟩ := good
  exact ⟨⟨(keeps.mode ⟨ma, ms⟩).1, (keeps.mode ⟨ma, ms⟩).2, mk⟩,
    ⟨(keeps.eff ⟨ea, es⟩).1, (keeps.eff ⟨ea, es⟩).2, ek⟩, keeps.ty argumentTy,
    fun ty mem => keeps.ty (locals ty mem), keeps.eff eff, lendable, localsDb⟩

private theorem Keeps.lambda {store later : MStore} (keeps : Keeps store later)
    {lambda : PendingLambda} (good : lambda.InStore store) : lambda.InStore later :=
  ⟨keeps.mode good.mode, keeps.ty good.paramTy, good.written⟩

private theorem settled_later {sig : Signature} {store later : MStore} {call : PendingCall}
    (settled : call.Settled sig store)
    (models : ∀ valuation, later.Models valuation → store.Models valuation) :
    call.Settled sig later :=
  ⟨fun decided valuation m => settled.argument decided valuation (models valuation m),
    fun via found valuation m => settled.via via found valuation (models valuation m)⟩

/-! ## Calls that differ only in what has been decided -/

private theorem sameCall_inStore {sig : Signature} {store : MStore} {before after : PendingCall}
    (same : before.SameCall after) (good : before.InStore sig store) :
    after.InStore sig store := by
  rw [← same]
  exact ⟨good.mode, good.effect, good.argumentTy, good.locals, good.eff, good.lendable,
                good.localsDb⟩

private theorem sameCall_realize {before after : PendingCall} (same : before.SameCall after)
    (valuation : Valuation) : before.realize valuation = after.realize valuation := by
  rw [← same]
  rfl

private theorem callsOk_same {sig : Signature} {valuation : Valuation}
    {calls calls' : List PendingCall} (same : List.Forall₂ PendingCall.SameCall calls calls')
    (notes : List Note) :
    CallsOk sig valuation calls notes ↔ CallsOk sig valuation calls' notes := by
  unfold CallsOk
  induction same generalizing notes with
  | nil => rfl
  | cons head _ ih =>
      cases notes with
      | nil => simp
      | cons note notes =>
          simp only [List.forall₂_cons, sameCall_realize head valuation, ih]

private theorem inStore_of_same {sig : Signature} {store : MStore}
    {calls calls' : List PendingCall} (same : List.Forall₂ PendingCall.SameCall calls calls')
    (good : ∀ call ∈ calls, call.InStore sig store) :
    ∀ call ∈ calls', call.InStore sig store := by
  induction same with
  | nil => simp
  | cons head _ ih =>
      rw [List.forall_mem_cons] at good ⊢
      exact ⟨sameCall_inStore head good.1, ih good.2⟩

/-! ## What is pending, under agreeing valuations -/

private theorem pendingOk_congr {sig : Signature} {store : MStore} {pending : Pending}
    {notes : List Note} {first second : Valuation}
    (calls : ∀ call ∈ pending.calls, call.InStore sig store)
    (types : ∀ types ∈ pending.types, ∀ ty ∈ types.types, ty.Allocated store)
    (lambdas : ∀ lambda ∈ pending.lambdas, lambda.InStore store)
    (agree : Agree store.length first second) (ok : pending.Ok sig first notes) :
    pending.Ok sig second notes := by
  have ty : ∀ {ty : InfTy}, ty.Allocated store → ty.realize first = ty.realize second :=
    fun h => Ty.realize_congr h agree
  refine ⟨?_, ?_, ?_⟩
  · have same : ∀ call ∈ pending.calls, call.realize first = call.realize second := by
      intro call mem
      have good := calls call mem
      have localTys : call.locals.map (·.map (·.realize first)) =
          call.locals.map (·.map (·.realize second)) := by
        apply List.map_congr_left
        intro entry found
        cases entry with
        | none => rfl
        | some entry => exact congrArg some (ty (good.locals entry found).1)
      simp only [PendingCall.realize, Mode.realize_congr good.mode.1 agree,
        Eff.realize_congr good.effect.1 agree, Eff.realize_congr good.eff.1 agree,
        ty good.argumentTy.1, localTys]
    have callsOk := ok.calls
    unfold CallsOk at callsOk ⊢
    clear calls ok
    revert same
    generalize pending.calls = list at callsOk ⊢
    induction callsOk with
    | nil => exact fun _ => .nil
    | cons head _ ih =>
        intro same
        rw [List.forall_mem_cons] at same
        exact .cons (same.1 ▸ head) (ih same.2)
  · intro pendingTypes mem entry found
    rw [← ty (types pendingTypes mem entry found)]
    exact ok.types pendingTypes mem entry found
  · intro lambda mem
    have good := lambdas lambda mem
    unfold PendingLambda.Ok
    rw [← Mode.realize_congr good.mode.1 agree, ← ty good.paramTy.1]
    exact ok.lambdas lambda mem

/-! ## The pending items of an explicit let -/

/-- What an explicit let leaves pending: the annotation's check, then the
right-hand side's items, then the body's. -/
private def letPending (completed : InfTy) (rhs body : Pending) : Pending :=
  ⟨[], [⟨[], .annotation, [completed]⟩], []⟩ ++ rhs.under .letRhs ++ body.under .letBody

private theorem forall₂_append_split {α β : Type} {R : α → β → Prop} {left right : List α}
    {images : List β} (all : List.Forall₂ R (left ++ right) images) :
    ∃ first second, images = first ++ second ∧ List.Forall₂ R left first ∧
      List.Forall₂ R right second := by
  induction left generalizing images with
  | nil => exact ⟨[], images, rfl, .nil, all⟩
  | cons head tail ih =>
      cases all with
      | cons one rest =>
          obtain ⟨first, second, rfl, firstAll, secondAll⟩ := ih rest
          exact ⟨_ :: first, second, rfl, .cons one firstAll, secondAll⟩

private theorem forall₂_map_under {sig : Signature} {valuation : Valuation} {step : ExprStep}
    {calls : List PendingCall} {notes : List Note} :
    List.Forall₂ (fun call note => (PendingCall.realize call valuation).Ok sig note)
        (calls.map (.under step)) notes ↔ CallsOk sig valuation calls notes := by
  rw [List.forall₂_map_left_iff]
  rfl

private theorem letPending_split {sig : Signature} {valuation : Valuation} {completed : InfTy}
    {rhs body : Pending} {notes : List Note}
    (ok : (letPending completed rhs body).Ok sig valuation notes) :
    (completed.realize valuation).ModesOk sig ∧
      ∃ first second, notes = first ++ second ∧ rhs.Ok sig valuation first ∧
        body.Ok sig valuation second := by
  have calls : List.Forall₂ (fun call note => (PendingCall.realize call valuation).Ok sig note)
      (rhs.calls.map (.under .letRhs) ++ body.calls.map (.under .letBody)) notes := ok.calls
  have types : ∀ types ∈ (⟨[], .annotation, [completed]⟩ : PendingTypes) ::
      (rhs.types.map (.under .letRhs) ++ body.types.map (.under .letBody)),
      types.Ok sig valuation := ok.types
  have lambdas : ∀ lambda ∈ rhs.lambdas.map (PendingLambda.under .letRhs) ++
      body.lambdas.map (PendingLambda.under .letBody), lambda.Ok sig valuation := ok.lambdas
  rw [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_map] at types
  rw [List.forall_mem_append, List.forall_mem_map, List.forall_mem_map] at lambdas
  obtain ⟨first, second, split, firstAll, secondAll⟩ := forall₂_append_split calls
  exact ⟨(types.1 completed (List.mem_singleton.mpr rfl)).1, first, second, split,
    ⟨forall₂_map_under.mp firstAll, types.2.1, lambdas.1⟩,
    ⟨forall₂_map_under.mp secondAll, types.2.2, lambdas.2⟩⟩

private theorem letPending_join {sig : Signature} {valuation : Valuation} {completed : InfTy}
    {rhs body : Pending} {first second : List Note}
    (annotation : (completed.realize valuation).ModesOk sig)
    (rhsOk : rhs.Ok sig valuation first) (bodyOk : body.Ok sig valuation second) :
    (letPending completed rhs body).Ok sig valuation (first ++ second) := by
  refine ⟨?_, ?_, ?_⟩
  · show List.Forall₂ (fun call note => (PendingCall.realize call valuation).Ok sig note)
      (rhs.calls.map (.under .letRhs) ++ body.calls.map (.under .letBody)) (first ++ second)
    exact List.rel_append (forall₂_map_under.mpr rhsOk.calls) (forall₂_map_under.mpr bodyOk.calls)
  · show ∀ types ∈ (⟨[], .annotation, [completed]⟩ : PendingTypes) ::
      (rhs.types.map (.under .letRhs) ++ body.types.map (.under .letBody)),
      types.Ok sig valuation
    rw [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
      List.forall_mem_map]
    refine ⟨fun ty mem => ?_, rhsOk.types, bodyOk.types⟩
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨annotation, fun h => absurd rfl h⟩
  · show ∀ lambda ∈ rhs.lambdas.map (PendingLambda.under .letRhs) ++
        body.lambdas.map (PendingLambda.under .letBody),
      lambda.Ok sig valuation
    rw [List.forall_mem_append, List.forall_mem_map, List.forall_mem_map]
    exact ⟨rhsOk.lambdas, bodyOk.lambdas⟩

/-! ## The elaboration of an explicit let -/

private theorem counts_mapAnn (f : InfTy → SemTy) (expr : Expr InfTy) :
    (expr.mapAnn f).callCount = expr.callCount ∧
      (expr.mapAnn f).lambdaCount = expr.lambdaCount := by
  induction expr using Expr.induction with
  | lit | primOp | ctor | var | versioned =>
      simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount]
  | lambda _ _ _ ih => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, ih]
  | app _ _ _ via function argument _ =>
      cases via <;> simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, function, argument]
  | letIn _ _ _ rhs body => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, rhs, body]
  | fix _ _ ih => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, ih]
  | «match» scrutinee branches ih each =>
      have rest : Expr.callCountBranches (Expr.mapAnnBranches f branches) =
            Expr.callCountBranches branches ∧
          Expr.lambdaCountBranches (Expr.mapAnnBranches f branches) =
            Expr.lambdaCountBranches branches := by
        clear ih
        induction branches with
        | nil => exact ⟨rfl, rfl⟩
        | cons branch branches next =>
            obtain ⟨pattern, body⟩ := branch
            rw [List.forall_mem_cons] at each
            obtain ⟨tailCalls, tailLambdas⟩ := next each.2
            simp only [Expr.mapAnnBranches, Expr.callCountBranches, Expr.lambdaCountBranches,
              each.1.1, each.1.2, tailCalls, tailLambdas, and_self]
      simp only [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, ih.1, ih.2, rest.1, rest.2,
        and_self]

private theorem letIn_realize {rhs body result : Inferred} {arity effects modes : Nat}
    {completed : InfTy} {valuation : Valuation} {first second : List Note}
    (elaboration : result.elaboration = .letIn (some ⟨arity, effects, modes, completed⟩)
      rhs.elaboration body.elaboration)
    (lambdas : result.pending.lambdas =
      rhs.pending.lambdas.map (PendingLambda.under .letRhs) ++
        body.pending.lambdas.map (PendingLambda.under .letBody))
    (calls : first.length = rhs.elaboration.callCount)
    (count : rhs.pending.lambdas.length = rhs.elaboration.lambdaCount) :
    result.realize valuation (first ++ second) =
      .letIn (some ⟨arity, effects, modes, completed.realize valuation⟩)
        (rhs.realize valuation first) (body.realize valuation second) := by
  have modesEq : result.pending.lambdas.map (·.mode.realize valuation) =
      rhs.pending.lambdas.map (·.mode.realize valuation) ++
        body.pending.lambdas.map (·.mode.realize valuation) := by
    rw [lambdas, List.map_append, List.map_map, List.map_map]
    rfl
  have callsEq : (rhs.elaboration.realize valuation).callCount = first.length :=
    (counts_mapAnn _ _).1.trans calls.symm
  have lambdasEq : (rhs.elaboration.realize valuation).lambdaCount =
      (rhs.pending.lambdas.map (·.mode.realize valuation)).length := by
    rw [List.length_map, count]
    exact (counts_mapAnn _ _).2
  have shape : result.elaboration.realize valuation =
      .letIn (some ⟨arity, effects, modes, completed.realize valuation⟩)
        (rhs.elaboration.realize valuation) (body.elaboration.realize valuation) := by
    rw [elaboration]
    simp [Expr.realize, Expr.mapAnn, PolyAnn.map]
  unfold Inferred.realize
  rw [shape, modesEq, Expr.fill, callsEq, lambdasEq, List.take_left, List.drop_left,
    List.take_left, List.drop_left]

/-! ## Sorts and variables -/

mutual
private theorem sub_vars (ty : Ty V) :
    (∀ id ∈ ty.typeVars, id ∈ ty.vars) ∧ (∀ id ∈ ty.effectVars, id ∈ ty.vars) ∧
      (∀ id ∈ ty.modeVars, id ∈ ty.vars) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ => simp [Ty.typeVars, Ty.effectVars, Ty.modeVars]
  | var v => simp [Ty.typeVars, Ty.effectVars, Ty.modeVars, Ty.vars]
  | arrow domain mode effect codomain =>
      obtain ⟨d1, d2, d3⟩ := sub_vars domain
      obtain ⟨e1, e2, e3⟩ := subEff_vars effect
      obtain ⟨c1, c2, c3⟩ := sub_vars codomain
      simp only [Ty.typeVars, Ty.effectVars, Ty.modeVars, Ty.vars, List.mem_append]
      refine ⟨fun i h => ?_, fun i h => ?_, fun i h => ?_⟩
      · rcases h with (h | h) | h
        exacts [.inl (.inl (.inl (d1 i h))), .inl (.inr (e1 i h)), .inr (c1 i h)]
      · rcases h with (h | h) | h
        exacts [.inl (.inl (.inl (d2 i h))), .inl (.inr (e2 i h)), .inr (c2 i h)]
      · rcases h with ((h | h) | h) | h
        exacts [.inl (.inl (.inl (d3 i h))), .inl (.inl (.inr h)), .inl (.inr (e3 i h)),
          .inr (c3 i h)]
  | app function argument =>
      obtain ⟨f1, f2, f3⟩ := sub_vars function
      obtain ⟨a1, a2, a3⟩ := sub_vars argument
      simp only [Ty.typeVars, Ty.effectVars, Ty.modeVars, Ty.vars, List.mem_append]
      exact ⟨fun i h => h.imp (f1 i) (a1 i), fun i h => h.imp (f2 i) (a2 i),
        fun i h => h.imp (f3 i) (a3 i)⟩

private theorem subEff_vars (effect : Eff V) :
    (∀ id ∈ effect.typeVars, id ∈ effect.vars) ∧
      (∀ id ∈ effect.effectVars, id ∈ effect.vars) ∧
      (∀ id ∈ effect.modeVars, id ∈ effect.vars) := by
  cases effect with
  | pure | bvar _ | rigid _ => simp [Eff.typeVars, Eff.effectVars, Eff.modeVars]
  | var v => simp [Eff.typeVars, Eff.effectVars, Eff.modeVars, Eff.vars]
  | reads version => exact sub_vars version
end

/-! ## Closing rigid variables -/

mutual
private theorem typeVars_close (k n m p : Nat) (ty : Ty V) :
    (ty.closeRigids k n m p).typeVars = ty.typeVars ∧
      (ty.closeRigids k n m p).effectVars = ty.effectVars ∧
      (ty.closeRigids k n m p).modeVars = ty.modeVars := by
  cases ty with
  | prim _ | con _ | bvar _ | var _ => exact ⟨rfl, rfl, rfl⟩
  | rigid level =>
      by_cases h : k ≤ level ∧ level < k + n <;>
        simp [Ty.closeRigids, Ty.substRigids, Ty.Subst.rigids, Ty.subst, Ty.typeVars,
          Ty.effectVars, Ty.modeVars, h]
  | arrow domain mode effect codomain =>
      obtain ⟨d1, d2, d3⟩ := typeVars_close k n m p domain
      obtain ⟨e1, e2, e3⟩ := typeVarsEff_close k n m p effect
      obtain ⟨c1, c2, c3⟩ := typeVars_close k n m p codomain
      have modeVars := Ty.Mode.vars_closeRigids k n m p mode
      refine ⟨?_, ?_, ?_⟩
      · change (domain.closeRigids k n m p).typeVars ++ (effect.closeRigids k n m p).typeVars ++
          (codomain.closeRigids k n m p).typeVars = _
        rw [d1, e1, c1]
        rfl
      · change (domain.closeRigids k n m p).effectVars ++
          (effect.closeRigids k n m p).effectVars ++
          (codomain.closeRigids k n m p).effectVars = _
        rw [d2, e2, c2]
        rfl
      · change (domain.closeRigids k n m p).modeVars ++ (mode.closeRigids k n m p).vars ++
          (effect.closeRigids k n m p).modeVars ++ (codomain.closeRigids k n m p).modeVars = _
        rw [d3, modeVars, e3, c3]
        rfl
  | app function argument =>
      obtain ⟨f1, f2, f3⟩ := typeVars_close k n m p function
      obtain ⟨a1, a2, a3⟩ := typeVars_close k n m p argument
      refine ⟨?_, ?_, ?_⟩
      · change (function.closeRigids k n m p).typeVars ++
          (argument.closeRigids k n m p).typeVars = _
        rw [f1, a1]
        rfl
      · change (function.closeRigids k n m p).effectVars ++
          (argument.closeRigids k n m p).effectVars = _
        rw [f2, a2]
        rfl
      · change (function.closeRigids k n m p).modeVars ++
          (argument.closeRigids k n m p).modeVars = _
        rw [f3, a3]
        rfl

private theorem typeVarsEff_close (k n m p : Nat) (effect : Eff V) :
    (effect.closeRigids k n m p).typeVars = effect.typeVars ∧
      (effect.closeRigids k n m p).effectVars = effect.effectVars ∧
      (effect.closeRigids k n m p).modeVars = effect.modeVars := by
  cases effect with
  | pure | bvar _ | var _ => exact ⟨rfl, rfl, rfl⟩
  | rigid level =>
      by_cases h : k + n ≤ level ∧ level < k + n + m <;>
        simp [Eff.closeRigids, Eff.substRigids, Ty.Subst.rigids, Eff.subst, Eff.typeVars,
          Eff.effectVars, Eff.modeVars, h]
  | reads version => exact typeVars_close k n m p version
end

private theorem closeRigids_good {store : MStore} {ty : InfTy} (k n m p : Nat)
    (good : ty.Allocated store ∧ ty.WellSorted store) :
    (ty.closeRigids k n m p).Allocated store ∧ (ty.closeRigids k n m p).WellSorted store := by
  obtain ⟨types, effects, modes⟩ := typeVars_close k n m p ty
  unfold Ty.Allocated Ty.WellSorted
  rw [Ty.vars_closeRigids, types, effects, modes]
  exact good

private theorem modesOk_close {sig : Signature} {ty : SemTy} {inner : Nat} (k n m p : Nat)
    (wf : ty.WF inner) (ok : ty.ModesOk sig) : (ty.closeRigids k n m p).ModesOk sig := by
  refine Ty.modesOk_substRigids wf ?_ ?_ ok
  · intro l _
    split <;> simp [Ty.Affine, Ty.head?]
  · intro l _
    split <;> simp [Ty.ModesOk]

private theorem solution_mono {solution : SSolution} {low high : Nat} (wf : solution.WF low)
    (le : low ≤ high) : solution.WF high := by
  cases solution with
  | type ty => exact Ty.Scoped.mono wf le (le_refl _) (le_refl _) (le_refl _)
  | effect effect => exact Ty.Eff.Scoped.mono wf le (le_refl _) (le_refl _) (le_refl _)
  | mode mode => exact Ty.Mode.Scoped.mono wf le (le_refl _)

private theorem images_wf {store : MStore} {valuation : Valuation} {ty : InfTy} {level : Nat}
    (models : store.Models valuation) (allocated : ty.Allocated store)
    (levels : ty.LevelBounded store level) : ∀ id ∈ ty.vars, (valuation id).WF level :=
  fun id mem => solution_mono (MStore.Models.image_wf models (allocated id mem)) (levels id mem)

/-! ## Allocating the annotation -/

private theorem allocate_extends (store : MStore) (level : Nat) (template : Template) :
    let later := (store.allocate level template).2
    Keeps store later ∧ (∀ id < store.length, later.levelOf id = store.levelOf id) ∧
      (∀ id, store.length ≤ id → later.levelOf id ≤ level) ∧
      (∀ valuation, later.Models valuation → store.Models valuation) ∧
      (store.Safe → later.Safe) ∧
      (∀ start bound, bound < level → store.Anchored start bound → later.Anchored start bound) := by
  simp only [MStore.allocate_snd]
  have before : ∀ {id}, id < store.length → ∀ (first second : List MEntry),
      id < (store ++ first).length ∧ id < (store ++ first ++ second).length := by
    intro id h first second
    simp only [List.length_append]
    omega
  refine ⟨⟨by simp only [List.length_append]; omega, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro id h
    rw [MStore.sortOf_append_left _ (before h _ _).2, MStore.sortOf_append_left _ (before h _ []).1,
      MStore.sortOf_append_left _ h]
  · intro id h
    rw [MStore.levelOf_append_left _ (before h _ _).2,
      MStore.levelOf_append_left _ (before h _ []).1, MStore.levelOf_append_left _ h]
  · intro id h
    simp only [MStore.append_unsolved_levelOf]
    have zero : store.levelOf id = 0 := by
      simp [MStore.levelOf, List.getElem?_eq_none h]
    split_ifs <;> omega
  · intro valuation models
    have unsolved : ∀ (count : Nat) (sort : MSort),
        ∀ entry ∈ List.replicate count (⟨sort, level, none⟩ : MEntry), entry.solution = none := by
      intro count sort entry mem
      rw [List.eq_of_mem_replicate mem]
    exact MStore.Models.of_append (MStore.Models.of_append
      (MStore.Models.of_append models (unsolved _ _)) (unsolved _ _)) (unsolved _ _)
  · intro safe
    exact MStore.append_unsolved_safe
      (MStore.append_unsolved_safe (MStore.append_unsolved_safe safe))
  · intro start bound below anchored
    exact ((anchored.append_unsolved below).append_unsolved below).append_unsolved below

/-! ## The right-hand side -/

/-- The depth at which an explicit let's right-hand side is checked. -/
private abbrev innerDepth (k : Nat) (ann : PolyAnn Template) : Nat :=
  k + ann.arity + ann.effects + ann.modes

private theorem InferPre.allocate_inner (pre : InferPre k ctx locals eff store)
    (ann : PolyAnn Template) :
    InferPre (innerDepth k ann) ctx locals eff
      (store.allocate (innerDepth k ann) ann.body).2 := by
  have deep : InferPre (innerDepth k ann) ctx locals eff store :=
    pre.deeper (by unfold innerDepth; omega)
  obtain ⟨keeps, levels, -, -, safe, -⟩ :=
    allocate_extends store (innerDepth k ann) ann.body
  exact deep.extend (safe pre.safe) keeps.length (fun id h => Nat.le_of_eq (levels id h))
    keeps.sorts

private theorem mapError_ok {ε ε' α : Type} (f : ε → ε') (a : α) :
    (Except.ok a : Except ε α).mapError f = .ok a := rfl

private theorem mapError_error {ε ε' α : Type} (f : ε → ε') (e : ε) :
    (Except.error e : Except ε α).mapError f = .error (f e) := rfl

/-- Unfolding of `inferAt` on an explicit let. -/
private theorem inferAt_letPoly (sig : Signature) (k : Nat) (ctx : Ctx Nat) (locals : Nat)
    (eff : InfEff) (ann : PolyAnn Template) (rhs body : Source) (store : MStore) :
    inferAt sig k ctx locals eff (.letIn (some ann) rhs body) store = (do
      let inner := innerDepth k ann
      if ¬ ann.body.WF inner then throw (.here .illScopedAnnotation)
      let annTy := (store.allocate inner ann.body).1
      let rhsResult ← (inferAt sig inner ctx locals eff rhs
        (store.allocate inner ann.body).2).mapError (.under .letRhs)
      let unified ← rhsResult.store.unifyAt [] rhsResult.ty annTy
      let decided ← (decideCalls sig rhsResult.pending.calls unified).mapError (.under .letRhs)
      let solved := PendingLambda.applyKindRule sig decided.2 rhsResult.pending.lambdas
      let completed := solved.apply annTy
      if ¬ completed.vars.all (solved.levelOf · ≤ k) then
        throw (.here (.ambiguousSignature (solved.ambiguousHoles ann.body store.length k)
          completed (completed.vars.dedup.filter (solved.levelOf · > k))))
      let scheme : Scheme Nat :=
        ⟨ann.arity, ann.effects, ann.modes,
          completed.closeRigids k ann.arity ann.effects ann.modes⟩
      if ¬ scheme.WF k then throw (.here .confusedBinder)
      let bodyResult ← (inferAt sig k (scheme :: ctx) (locals + 1) eff body solved).mapError
        (.under .letBody)
      pure ⟨bodyResult.ty,
        .letIn (some ⟨ann.arity, ann.effects, ann.modes, completed⟩) rhsResult.elaboration
          bodyResult.elaboration,
        bodyResult.store, .node bodyResult.ty [rhsResult.types, bodyResult.types],
        ⟨[], [⟨[], .annotation, [completed]⟩], []⟩ ++
          ({ rhsResult.pending with calls := decided.1 } : Pending).under .letRhs ++
          bodyResult.pending.under .letBody⟩) := by
  simp only [inferAt]

/-- The outcome of checking an explicit let's right-hand side against its
annotation: `pending` is what it leaves pending, `completed` the annotation
resolved through `later`, the store after deciding what can be decided. -/
private structure RhsChecked (sig : Signature) (k : Nat) (ctx : Ctx Nat) (locals : Nat)
    (eff : InfEff) (ann : PolyAnn Template) (rhs : Source) (store : MStore)
    (rhsResult : Inferred) (pending : Pending) (completed : InfTy) (later : MStore) : Prop where
  safe : later.Safe
  keeps : Keeps store later
  levels : ∀ id < store.length, later.levelOf id ≤ store.levelOf id
  completedWF : completed.WF (innerDepth k ann)
  completedGood : completed.Allocated later ∧ completed.WellSorted later
  completedLevels : completed.LevelBounded later (innerDepth k ann)
  anns : ∀ a ∈ rhsResult.elaboration.anns, a.Allocated later ∧ a.WellSorted later
  calls : ∀ call ∈ pending.calls, call.InStore sig later
  settled : ∀ call ∈ pending.calls, call.Settled sig later
  types : ∀ types ∈ pending.types, ∀ ty ∈ types.types, ty.Allocated later ∧ ty.WellSorted later
  lambdas : ∀ lambda ∈ pending.lambdas, lambda.InStore later
  lambdaModes : pending.lambdas = rhsResult.pending.lambdas
  callCount : pending.calls.length = rhsResult.elaboration.callCount
  lambdaCount : rhsResult.pending.lambdas.length = rhsResult.elaboration.lambdaCount
  anchored : ∀ start level, level < k → start ≤ store.length →
    store.Anchored start level → later.Anchored start level
  /-- With at least one binder, everything the right-hand side allocated
  started above `k`. -/
  anchoredSelf : k < innerDepth k ann → later.Anchored store.length k
  sound : ∀ valuation, later.Models valuation →
    store.Models valuation ∧ ann.body.Matches (completed.realize valuation) ∧
      ∀ notes, (ctx.realize valuation).ModesOk sig → pending.Ok sig valuation notes →
        Elaborates sig (innerDepth k ann) (ctx.realize valuation) locals
          (eff.realize valuation) rhs (rhsResult.realize valuation notes)
          (completed.realize valuation)
  completedOpen : completed.AllOpen later
  loose : ∀ valuation, later.Models valuation → ∀ notes, notes.length = pending.calls.length →
    ann.Fits k (completed.realize valuation) ∧
      LooseTyping sig (innerDepth k ann) (ctx.realize valuation) locals (eff.realize valuation)
        rhs (rhsResult.realize valuation notes) (pending.checks valuation notes)
        (completed.realize valuation)
  /-- The models of the store where deciding stopped are a contested set of loose
  typings of the right-hand side, and every later model is one of them. -/
  contested : ∃ decided : MStore,
    (∀ valuation, later.Models valuation → decided.Models valuation) ∧
    (∀ valuation, decided.Models valuation → ∀ notes, notes.length = pending.calls.length →
      Contested sig (pending.checks valuation notes) (pending.Family decided)) ∧
    ∀ checks, pending.Family decided checks → ∃ ctx' eff' annTy rhsElab, ann.Fits k annTy ∧
      LooseTyping sig (innerDepth k ann) ctx' locals eff' rhs rhsElab checks annTy
  principal : ∀ valuation, store.Models valuation → (ctx.realize valuation).ModesOk sig →
    ∀ elaboration ty, ann.body.Matches ty → ty.WF (innerDepth k ann) →
      Typing sig (innerDepth k ann) (ctx.realize valuation) locals (eff.realize valuation) rhs
        elaboration ty →
      ∃ extended notes, later.Models extended ∧ Agree store.length valuation extended ∧
        pending.Ok sig extended notes ∧ rhsResult.realize extended notes = elaboration ∧
        completed.realize extended = ty

/-- A typing of the right-hand side against the annotation is a model of the
store that unification makes, with the pending items right. -/
private theorem rhs_typed {sig : Signature} {ann : PolyAnn Template} {rhsResult : Inferred}
    (pre : InferPre k ctx locals eff store) (annWF : ann.body.WF (innerDepth k ann))
    (rhsPost : InferPost sig (innerDepth k ann) ctx locals eff rhs
      (store.allocate (innerDepth k ann) ann.body).2 rhsResult)
    {valuation : Valuation} (models : store.Models valuation)
    (ctxOk : (ctx.realize valuation).ModesOk sig) {elaboration : Elab} {ty : SemTy}
    (fits : ann.body.Matches ty) (wf : ty.WF (innerDepth k ann))
    (typing : Typing sig (innerDepth k ann) (ctx.realize valuation) locals (eff.realize valuation)
      rhs elaboration ty) :
    ∃ extended notes, rhsResult.store.Models extended ∧ Agree store.length valuation extended ∧
      rhsResult.pending.Ok sig extended notes ∧
      rhsResult.realize extended notes = elaboration ∧ rhsResult.ty.realize extended = ty ∧
      (store.allocate (innerDepth k ann) ann.body).1.realize extended = ty ∧
      ∃ result, rhsResult.store.unify rhsResult.ty
        (store.allocate (innerDepth k ann) ann.body).1 = .ok result ∧ result.Models extended := by
  obtain ⟨-, annTyAllocated, -, annTySorted⟩ := MStore.allocate_wf (store := store) annWF
  obtain ⟨first, firstModels, firstAgree, firstAnnTy⟩ :=
    MStore.allocate_principal pre.safe models fits wf
  have ctxEq : ctx.realize valuation = ctx.realize first :=
    Ctx.realize_congr pre.ctxAllocated firstAgree
  have effEq : eff.realize valuation = eff.realize first :=
    Eff.realize_congr pre.effAllocated firstAgree
  rw [ctxEq] at typing ctxOk
  rw [effEq] at typing
  obtain ⟨extended, notes, extendedModels, agree, ok, elabEq, tyEq⟩ :=
    rhsPost.principal first firstModels ctxOk elaboration ty typing
  have annTyEq : (store.allocate (innerDepth k ann) ann.body).1.realize extended = ty := by
    rw [← Ty.realize_congr annTyAllocated agree, firstAnnTy]
  have keeps : Keeps (store.allocate (innerDepth k ann) ann.body).2 rhsResult.store :=
    ⟨rhsPost.grows, rhsPost.sorts⟩
  have annTyGood := keeps.ty ⟨annTyAllocated, annTySorted⟩
  have base := (allocate_extends store (innerDepth k ann) ann.body).1.length
  refine ⟨extended, notes, extendedModels, fun id h => ?_, ok, elabEq, tyEq, annTyEq, ?_⟩
  · exact (firstAgree id h).trans (agree id (Nat.lt_of_lt_of_le h base))
  · exact MStore.unify_complete rhsPost.safe rhsPost.tyAllocated annTyGood.1 rhsPost.tySorted
      annTyGood.2 extendedModels (tyEq.trans annTyEq.symm)

private theorem rhsChecked {sig : Signature} {ann : PolyAnn Template} {rhsResult : Inferred}
    {unified : MStore} {decided : List PendingCall × MStore}
    (pre : InferPre k ctx locals eff store) (annWF : ann.body.WF (innerDepth k ann))
    (rhsPost : InferPost sig (innerDepth k ann) ctx locals eff rhs
      (store.allocate (innerDepth k ann) ann.body).2 rhsResult)
    (unifies : rhsResult.store.unify rhsResult.ty
      (store.allocate (innerDepth k ann) ann.body).1 = .ok unified)
    (decides : decideCalls sig rhsResult.pending.calls unified = .ok decided) :
    RhsChecked sig k ctx locals eff ann rhs store rhsResult
      { rhsResult.pending with calls := decided.1 }
      ((PendingLambda.applyKindRule sig decided.2 rhsResult.pending.lambdas).apply
        (store.allocate (innerDepth k ann) ann.body).1)
      (PendingLambda.applyKindRule sig decided.2 rhsResult.pending.lambdas) := by
  obtain ⟨annTyWF, annTyAllocated, annTyFresh, annTySorted⟩ :=
    MStore.allocate_wf (store := store) annWF
  obtain ⟨keeps₁, levels₁, fresh₁, models₁, -, anchored₁⟩ :=
    allocate_extends store (innerDepth k ann) ann.body
  have keepsRhs : Keeps (store.allocate (innerDepth k ann) ann.body).2 rhsResult.store :=
    ⟨rhsPost.grows, rhsPost.sorts⟩
  have annTyRhs := keepsRhs.ty ⟨annTyAllocated, annTySorted⟩
  have unifiedSafe : unified.Safe := MStore.unify_safe rhsPost.safe rhsPost.tyAllocated
    annTyRhs.1 rhsPost.tySorted annTyRhs.2 unifies
  have keepsUnify : Keeps rhsResult.store unified :=
    ⟨Nat.le_of_eq (MStore.unify_length unifies).symm, fun id _ => MStore.unify_sortOf unifies id⟩
  have callsUnified : ∀ call ∈ rhsResult.pending.calls, call.InStore sig unified :=
    fun call mem => keepsUnify.call (rhsPost.callsInStore call mem)
  have settledUnified : ∀ call ∈ rhsResult.pending.calls, call.Settled sig unified :=
    fun call mem => settled_later (rhsPost.callsSettled call mem)
      (fun valuation models => (MStore.unify_sound unifies models).1)
  have decideSpec := decideCalls_spec unifiedSafe callsUnified settledUnified
  rw [decides] at decideSpec
  obtain ⟨calls, decidedStore⟩ := decided
  obtain ⟨solves, same, settled, keepsModels⟩ := decideSpec
  have lambdasDecided : ∀ lambda ∈ rhsResult.pending.lambdas, lambda.InStore decidedStore :=
    fun lambda mem => (keepsUnify.trans (.of_solves solves)).lambda
      (rhsPost.lambdasInStore lambda mem)
  obtain ⟨kindSolves, kindModels⟩ := applyKindRule_spec (sig := sig) solves.safe lambdasDecided
  dsimp only
  generalize laterEq : PendingLambda.applyKindRule sig decidedStore rhsResult.pending.lambdas =
    later at kindSolves kindModels ⊢
  have keepsLater : Keeps rhsResult.store later :=
    (keepsUnify.trans (.of_solves solves)).trans (.of_solves kindSolves)
  have keeps : Keeps store later := (keeps₁.trans keepsRhs).trans keepsLater
  have levelsLater : ∀ id, later.levelOf id ≤ rhsResult.store.levelOf id := fun id =>
    (kindSolves.levels id).trans ((solves.levels id).trans (MStore.unify_levelOf_le unifies id))
  have modelsUnified : ∀ valuation, later.Models valuation → unified.Models valuation :=
    fun valuation models => solves.models valuation (kindSolves.models valuation models)
  have annTyLater := keepsLater.ty annTyRhs
  have annTyLevels : (store.allocate (innerDepth k ann) ann.body).1.LevelBounded later
      (innerDepth k ann) := by
    intro id mem
    have allocated := annTyAllocated id mem
    exact (levelsLater id).trans
      ((rhsPost.levels id allocated).trans (fresh₁ id (annTyFresh id mem)))
  obtain ⟨completedWF, completedLevels⟩ := MStore.apply_wf kindSolves.safe annTyWF annTyLevels
  -- Every model of the store where deciding stopped is a loose typing.
  have looseAt : ∀ valuation, decidedStore.Models valuation → ∀ notes,
      notes.length = calls.length →
      ann.Fits k ((store.allocate (innerDepth k ann) ann.body).1.realize valuation) ∧
        LooseTyping sig (innerDepth k ann) (ctx.realize valuation) locals (eff.realize valuation)
          rhs (rhsResult.realize valuation notes)
          (Pending.checks { rhsResult.pending with calls } valuation notes)
          ((store.allocate (innerDepth k ann) ann.body).1.realize valuation) := by
    intro valuation models notes length
    have unifiedModels := solves.models valuation models
    obtain ⟨rhsModels, tyEq⟩ := MStore.unify_sound unifies unifiedModels
    have annTyDecided := (keepsUnify.trans (.of_solves solves)).ty annTyRhs
    have annTyBounded : (store.allocate (innerDepth k ann) ann.body).1.LevelBounded decidedStore
        (innerDepth k ann) := by
      intro id mem
      have allocated := annTyAllocated id mem
      exact ((solves.levels id).trans (MStore.unify_levelOf_le unifies id)).trans
        ((rhsPost.levels id allocated).trans (fresh₁ id (annTyFresh id mem)))
    refine ⟨⟨MStore.allocate_sound _ _ _ _, Ty.realize_wf annTyWF
      (images_wf models annTyDecided.1 annTyBounded)⟩, ?_⟩
    have typed := rhsPost.loose valuation rhsModels notes (length.trans same.length_eq.symm)
    rw [tyEq] at typed
    have checksEq : Pending.checks { rhsResult.pending with calls } valuation notes =
        rhsResult.pending.checks valuation notes := by
      have : calls.map (·.realize valuation) =
          rhsResult.pending.calls.map (·.realize valuation) := by
        have go : ∀ {before after : List PendingCall},
            List.Forall₂ PendingCall.SameCall before after →
              after.map (·.realize valuation) = before.map (·.realize valuation) := by
          intro before after h
          induction h with
          | nil => rfl
          | cons head _ ih => rw [List.map_cons, List.map_cons, ih, sameCall_realize head]
        exact go same
      simp only [Pending.checks, this]
    rw [checksEq]
    exact typed
  refine
    { safe := kindSolves.safe
      keeps := keeps
      levels := ?_
      completedWF := completedWF
      completedGood := ⟨MStore.apply_allocated kindSolves.safe annTyLater.1,
        MStore.apply_wellSorted kindSolves.safe annTyLater.2⟩
      completedLevels := completedLevels
      anns := fun a mem => keepsLater.ty
        ⟨rhsPost.annsAllocated a mem, rhsPost.annsSorted a mem⟩
      calls := fun call mem => keepsLater.call
        (inStore_of_same same (fun other found => rhsPost.callsInStore other found) call mem)
      settled := fun call mem => settled_later (settled call mem) kindSolves.models
      types := fun types found ty mem => keepsLater.ty (rhsPost.typesInStore types found ty mem)
      lambdas := fun lambda mem => keepsLater.lambda (rhsPost.lambdasInStore lambda mem)
      lambdaModes := rfl
      callCount := same.length_eq.symm.trans rhsPost.callCount
      lambdaCount := rhsPost.lambdaCount
      anchored := ?_
      anchoredSelf := ?_
      sound := ?_
      completedOpen := MStore.open_apply kindSolves.safe annTyLater.2
      loose := fun valuation models notes length => by
        rw [MStore.Models.realize_apply models]
        exact looseAt valuation (kindSolves.models valuation models) notes length
      contested := ⟨decidedStore, kindSolves.models, fun valuation models notes length =>
        contested_models solves.safe
          (inStore_of_same same (fun call mem => (Keeps.of_solves solves).call
            (callsUnified call mem)))
          settled (decideCalls_stuck decides) models length, ?_⟩
      principal := ?_ }
  · intro id h
    exact (levelsLater id).trans
      ((rhsPost.levels id (Nat.lt_of_lt_of_le h keeps₁.length)).trans (Nat.le_of_eq (levels₁ id h)))
  · intro start level below startLe anchored
    have inner : level < innerDepth k ann := by unfold innerDepth; omega
    have rhsAnchored := rhsPost.anchored start level inner (startLe.trans keeps₁.length)
      (anchored₁ start level inner anchored)
    exact kindSolves.anchored _ _ (solves.anchored _ _ (MStore.unify_anchored rhsAnchored
      rhsPost.safe rhsPost.tyAllocated annTyRhs.1 rhsPost.tySorted annTyRhs.2 unifies))
  · intro inner
    have rhsAnchored := rhsPost.anchored store.length k inner keeps₁.length
      (anchored₁ store.length k inner (MStore.Anchored.of_length store k))
    exact kindSolves.anchored _ _ (solves.anchored _ _ (MStore.unify_anchored rhsAnchored
      rhsPost.safe rhsPost.tyAllocated annTyRhs.1 rhsPost.tySorted annTyRhs.2 unifies))
  · intro valuation models
    obtain ⟨rhsModels, tyEq⟩ := MStore.unify_sound unifies (modelsUnified valuation models)
    obtain ⟨allocatedModels, elaborates⟩ := rhsPost.sound valuation rhsModels
    have completedEq : (later.apply (store.allocate (innerDepth k ann) ann.body).1).realize
        valuation = (store.allocate (innerDepth k ann) ann.body).1.realize valuation :=
      MStore.Models.realize_apply models _
    refine ⟨models₁ valuation allocatedModels, ?_, fun notes ctxOk ok => ?_⟩
    · rw [completedEq]
      exact MStore.allocate_sound _ _ _ _
    · rw [completedEq, ← tyEq]
      exact elaborates notes ctxOk ⟨(callsOk_same same notes).mpr ok.calls, ok.types, ok.lambdas⟩
  · rintro _ ⟨valuation, notes, models, length, rfl⟩
    obtain ⟨fits, typed⟩ := looseAt valuation models notes length
    exact ⟨_, _, _, _, fits, typed⟩
  · intro valuation models ctxOk elaboration ty fits wf typing
    obtain ⟨extended, notes, rhsModels, agree, ok, elabEq, -, annTyEq, result, ran,
      resultModels⟩ := rhs_typed pre annWF rhsPost models ctxOk fits wf typing
    rw [unifies] at ran
    cases ran
    have decidedModels := keepsModels extended notes resultModels ok.calls
    have laterModels := kindModels extended decidedModels ok.lambdas
    refine ⟨extended, notes, laterModels, agree,
      ⟨(callsOk_same same notes).mp ok.calls, ok.types, ok.lambdas⟩, elabEq, ?_⟩
    rw [MStore.Models.realize_apply laterModels, annTyEq]

/-! ## The completed annotation -/

namespace RhsChecked

variable {sig : Signature} {ann : PolyAnn Template} {rhsResult : Inferred} {pending : Pending}
  {completed : InfTy} {later : MStore}

/-- When the completed annotation's metavariables are all outer, the scheme
bound in the body realizes as the completed scheme. -/
private theorem realize_scheme
    (checked : RhsChecked sig k ctx locals eff ann rhs store rhsResult pending completed later)
    (outer : completed.LevelBounded later k) {valuation : Valuation}
    (models : later.Models valuation) :
    (⟨ann.arity, ann.effects, ann.modes,
        completed.closeRigids k ann.arity ann.effects ann.modes⟩ : Scheme Nat).realize valuation =
      ⟨ann.arity, ann.effects, ann.modes,
        (completed.realize valuation).closeRigids k ann.arity ann.effects ann.modes⟩ :=
  Scheme.realize_closeRigids (images_wf models checked.completedGood.1 outer)

/-- The completed annotation, closed, completes the annotation, and reopening
it gives the completed annotation back. -/
private theorem completes
    (checked : RhsChecked sig k ctx locals eff ann rhs store rhsResult pending completed later)
    (outer : completed.LevelBounded later k)
    (wf : (⟨ann.arity, ann.effects, ann.modes,
      completed.closeRigids k ann.arity ann.effects ann.modes⟩ : Scheme Nat).WF k)
    {valuation : Valuation} (models : later.Models valuation)
    (modesOk : (completed.realize valuation).ModesOk sig) :
    ann.Completes sig k ⟨ann.arity, ann.effects, ann.modes,
        (completed.realize valuation).closeRigids k ann.arity ann.effects ann.modes⟩ ∧
      (⟨ann.arity, ann.effects, ann.modes,
        (completed.realize valuation).closeRigids k ann.arity ann.effects ann.modes⟩ :
          Scheme Empty).skolemize k = completed.realize valuation := by
  have tyWF : (completed.realize valuation).WF (innerDepth k ann) :=
    Ty.realize_wf checked.completedWF
      (images_wf models checked.completedGood.1 checked.completedLevels)
  have reopened := Scheme.skolemize_closeRigids (k := k) (n := ann.arity) (m := ann.effects)
    (p := ann.modes) tyWF
  refine ⟨⟨rfl, rfl, rfl, ?_, modesOk_close _ _ _ _ tyWF modesOk, ?_⟩, reopened⟩
  · have images := images_wf models checked.completedGood.1 outer
    have closed : ((completed.closeRigids k ann.arity ann.effects ann.modes).realize
        valuation).Scoped k ann.arity ann.effects ann.modes := by
      refine Ty.scoped_bind wf ?_ ?_ ?_ <;> intro id mem
      · rw [(typeVars_close _ _ _ _ _).1] at mem
        exact Ty.Scoped.mono (images id (by
          exact (sub_vars _).1 _ mem)).tyOf (le_refl _) (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _)
      · rw [(typeVars_close _ _ _ _ _).2.1] at mem
        exact Ty.Eff.Scoped.mono (images id (by
          exact (sub_vars _).2.1 _ mem)).effOf (le_refl _) (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _)
      · rw [(typeVars_close _ _ _ _ _).2.2] at mem
        exact Ty.Mode.Scoped.mono (images id (by
          exact (sub_vars _).2.2 _ mem)).modeOf (le_refl _) (Nat.zero_le _)
    have same := congrArg Scheme.body (checked.realize_scheme outer models)
    change (completed.closeRigids k ann.arity ann.effects ann.modes).realize valuation =
      (completed.realize valuation).closeRigids k ann.arity ann.effects ann.modes at same
    rw [same] at closed
    exact closed
  · rw [reopened]
    exact (checked.sound valuation models).2.1

/-- When the completed annotation's metavariables are all outer, the
completion is determined: another one would be a realization of the completed
annotation that agrees on everything outer. -/
private theorem determined
    (checked : RhsChecked sig k ctx locals eff ann rhs store rhsResult pending completed later)
    (outer : completed.LevelBounded later k) {valuation : Valuation}
    (models : later.Models valuation) (ctxOk : (ctx.realize valuation).ModesOk sig) :
    Determined sig k (ctx.realize valuation) locals (eff.realize valuation) ann rhs
      ⟨ann.arity, ann.effects, ann.modes,
        (completed.realize valuation).closeRigids k ann.arity ann.effects ann.modes⟩ := by
  by_cases zero : ann.arity + ann.effects + ann.modes = 0
  · exact .inl zero
  · refine .inr fun other otherElab completes typing => ?_
    have depth : k + other.depth = innerDepth k ann := by
      simp only [Scheme.depth, completes.arity_eq, completes.effects_eq, completes.modes_eq,
        innerDepth]
      omega
    have skolemWF : (other.skolemize k).WF (innerDepth k ann) :=
      depth ▸ Scheme.skolemize_wf completes.wf
    obtain ⟨extended, -, extendedModels, agree, -, -, completedEq⟩ :=
      checked.principal valuation (checked.sound valuation models).1 ctxOk otherElab
        (other.skolemize k) completes.body_matches skolemWF (depth ▸ typing)
    have anchored : later.Anchored store.length k :=
      checked.anchoredSelf (by unfold innerDepth; omega)
    have outerAgree := MStore.Anchored.agree checked.safe anchored models extendedModels agree
    have realized : completed.realize valuation = other.skolemize k := by
      rw [← completedEq]
      exact Ty.bind_congr
        (fun id mem => congrArg SSolution.tyOf (outerAgree id
          (checked.completedGood.1 id ((sub_vars _).1 _ mem))
          (outer id ((sub_vars _).1 _ mem))))
        (fun id mem => congrArg SSolution.effOf (outerAgree id
          (checked.completedGood.1 id ((sub_vars _).2.1 _ mem))
          (outer id ((sub_vars _).2.1 _ mem))))
        (fun id mem => congrArg SSolution.modeOf (outerAgree id
          (checked.completedGood.1 id ((sub_vars _).2.2 _ mem))
          (outer id ((sub_vars _).2.2 _ mem))))
    have closed := Scheme.closeRigids_skolemize completes.wf
    rw [← realized, completes.arity_eq, completes.effects_eq, completes.modes_eq] at closed
    obtain ⟨arity, effects, modes, body⟩ := other
    obtain ⟨arityEq, effectsEq, modesEq, -, -, -⟩ := completes
    simp only at arityEq effectsEq modesEq closed ⊢
    rw [arityEq, effectsEq, modesEq, closed]

end RhsChecked

/-! ## The case -/

/-- An annotation written out in full stays so. -/
private theorem written_vars {store later : MStore} {level : Nat} {template : Template}
    (written : template.vars = []) : (later.apply (store.allocate level template).1).vars = [] := by
  have closed : ∀ {A B : Type} (f : A → Ty B) (g : A → Eff B) (h : A → Mode B) (ty : Ty A),
      ty.vars = [] → (ty.bind f g h).vars = [] := by
    intro A B f g h ty none
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w mem
    have absurd' : ∀ v, v ∉ ty.vars := by simp [none]
    rcases Ty.mem_vars_bind.mp mem with ⟨v, inside, -⟩ | ⟨v, inside, -⟩ | ⟨v, inside, -⟩
    · exact absurd' v ((sub_vars ty).1 v inside)
    · exact absurd' v ((sub_vars ty).2.1 v inside)
    · exact absurd' v ((sub_vars ty).2.2 v inside)
  exact closed _ _ _ _ (closed _ _ _ _ written)

/-- The explicit-let case of `inferAt_spec`, given the specification of the
right-hand side and of the body. -/
theorem inferAt_letPoly_spec {sig : Signature} {ann : PolyAnn Template} {rhs body : Source}
    (rhsSpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff rhs store)
    (bodySpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff body store)
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.letIn (some ann) rhs body) store := by
  have unfold := inferAt_letPoly sig k ctx locals eff ann rhs body store
  dsimp only at unfold
  by_cases annWF : ann.body.WF (innerDepth k ann)
  case neg =>
    have run : inferAt sig k ctx locals eff (.letIn (some ann) rhs body) store =
        .error (.here .illScopedAnnotation) := by
      rw [unfold, if_pos annWF]
      rfl
    unfold InferSpec
    rw [run]
    refine .of_none fun valuation _ _ elaboration ty typing => ?_
    cases typing with
    | letPoly completes rhsTyping det bodyTyping =>
        rename_i rhsElab scheme bodyElab
        have depth : k + scheme.depth = innerDepth k ann := by
          simp only [Scheme.depth, completes.arity_eq, completes.effects_eq, completes.modes_eq,
            innerDepth]
          omega
        exact annWF (Template.Matches.wf completes.body_matches
          (depth ▸ Scheme.skolemize_wf completes.wf))
  rw [if_neg (not_not.mpr annWF)] at unfold
  have rhsRun := rhsSpec (InferPre.allocate_inner pre ann)
  unfold InferSpec at rhsRun
  -- A typing of the whole let types the right-hand side against the annotation.
  have typed : ∀ (Det : LetCondition) valuation elaboration ty,
      TypingWith sig Det k (ctx.realize valuation) locals (eff.realize valuation)
        (.letIn (some ann) rhs body) elaboration ty →
      ∃ (scheme : Scheme Empty) (rhsElab bodyElab : Elab), ann.Completes sig k scheme ∧
        (scheme.skolemize k).WF (innerDepth k ann) ∧
        TypingWith sig Det (innerDepth k ann) (ctx.realize valuation) locals
          (eff.realize valuation) rhs rhsElab (scheme.skolemize k) ∧
        Det k (ctx.realize valuation) locals (eff.realize valuation) ann rhs scheme ∧
        TypingWith sig Det k (scheme :: ctx.realize valuation) (locals + 1) (eff.realize valuation) body
          bodyElab ty ∧
        elaboration = .letIn (some ⟨scheme.arity, scheme.effects, scheme.modes,
          scheme.skolemize k⟩) rhsElab bodyElab := by
    intro Det valuation elaboration ty typing
    cases typing with
    | letPoly completes rhsTyping det bodyTyping =>
        rename_i rhsElab scheme bodyElab
        have depth : k + scheme.depth = innerDepth k ann := by
          simp only [Scheme.depth, completes.arity_eq, completes.effects_eq, completes.modes_eq,
            innerDepth]
          omega
        exact ⟨scheme, rhsElab, bodyElab, completes,
          depth ▸ Scheme.skolemize_wf completes.wf, depth ▸ rhsTyping, det, bodyTyping, rfl⟩
  cases rhsEq : inferAt sig (innerDepth k ann) ctx locals eff rhs
      (store.allocate (innerDepth k ann) ann.body).2 with
  | error rhsError =>
    rw [rhsEq] at rhsRun unfold
    have run : inferAt sig k ctx locals eff (.letIn (some ann) rhs body) store =
        .error (.under .letRhs rhsError) := by
      rw [unfold]
      rfl
    unfold InferSpec
    rw [run]
    refine fun Det strict valuation models ctxOk elaboration ty typing => ?_
    have none := rhsRun Det fun h => (strict h).imp_left fun complete => by
      simp only [Expr.signaturesComplete, Bool.and_eq_true] at complete
      tauto
    obtain ⟨scheme, rhsElab, bodyElab, completes, skolemWF, rhsTyping, -, -, -⟩ :=
      typed Det valuation elaboration ty typing
    obtain ⟨first, firstModels, agree, -⟩ :=
      MStore.allocate_principal pre.safe models completes.body_matches skolemWF
    rw [Ctx.realize_congr pre.ctxAllocated agree,
      Eff.realize_congr pre.effAllocated agree] at rhsTyping
    rw [Ctx.realize_congr pre.ctxAllocated agree] at ctxOk
    exact none first firstModels ctxOk _ _ rhsTyping
  | ok rhsResult =>
    rw [rhsEq] at rhsRun unfold
    have rhsPost : InferPost sig (innerDepth k ann) ctx locals eff rhs
        (store.allocate (innerDepth k ann) ann.body).2 rhsResult := rhsRun
    cases unifies : rhsResult.store.unify rhsResult.ty
        (store.allocate (innerDepth k ann) ann.body).1 with
    | error cause =>
      have run : inferAt sig k ctx locals eff (.letIn (some ann) rhs body) store =
          .error ⟨[], .mismatch
            (rhsResult.store.apply (store.allocate (innerDepth k ann) ann.body).1)
            (rhsResult.store.apply rhsResult.ty) cause⟩ := by
        rw [unfold]
        simp only [MStore.unifyAt, unifies, mapError_ok, mapError_error, Bind.bind, Except.bind,
          pure, Except.pure]
      unfold InferSpec
      rw [run]
      refine .of_none fun valuation models ctxOk elaboration ty typing => ?_
      obtain ⟨scheme, rhsElab, bodyElab, completes, skolemWF, rhsTyping, -, -, -⟩ :=
        typed _ valuation elaboration ty typing
      obtain ⟨_, _, -, -, -, -, -, -, result, ran, -⟩ :=
        rhs_typed pre annWF rhsPost models ctxOk completes.body_matches skolemWF rhsTyping
      rw [unifies] at ran
      cases ran
    | ok unified =>
      cases decides : decideCalls sig rhsResult.pending.calls unified with
      | error decideError =>
        have run : inferAt sig k ctx locals eff (.letIn (some ann) rhs body) store =
            .error (.under .letRhs decideError) := by
          rw [unfold]
          simp only [MStore.unifyAt, unifies, decides, mapError_ok, mapError_error, Bind.bind,
            Except.bind, pure, Except.pure]
        unfold InferSpec
        rw [run]
        refine .of_none fun valuation models ctxOk elaboration ty typing => ?_
        obtain ⟨scheme, rhsElab, bodyElab, completes, skolemWF, rhsTyping, -, -, -⟩ :=
          typed _ valuation elaboration ty typing
        obtain ⟨extended, notes, -, -, ok, -, -, -, result, ran, resultModels⟩ :=
          rhs_typed pre annWF rhsPost models ctxOk completes.body_matches skolemWF rhsTyping
        rw [unifies] at ran
        cases ran
        obtain ⟨-, annTyAllocated, -, annTySorted⟩ := MStore.allocate_wf (store := store) annWF
        have keepsRhs : Keeps (store.allocate (innerDepth k ann) ann.body).2 rhsResult.store :=
          ⟨rhsPost.grows, rhsPost.sorts⟩
        have annTyRhs := keepsRhs.ty ⟨annTyAllocated, annTySorted⟩
        have keepsUnify : Keeps rhsResult.store unified :=
          ⟨Nat.le_of_eq (MStore.unify_length unifies).symm,
            fun id _ => MStore.unify_sortOf unifies id⟩
        have spec := decideCalls_spec (sig := sig) (calls := rhsResult.pending.calls)
          (MStore.unify_safe rhsPost.safe rhsPost.tyAllocated annTyRhs.1 rhsPost.tySorted
            annTyRhs.2 unifies)
          (fun call mem => keepsUnify.call (rhsPost.callsInStore call mem))
          (fun call mem => settled_later (rhsPost.callsSettled call mem)
            (fun valuation models => (MStore.unify_sound unifies models).1))
        rw [decides] at spec
        exact spec extended notes resultModels ok.calls
      | ok decided =>
        have checked := rhsChecked pre annWF rhsPost unifies decides
        simp only [MStore.unifyAt, unifies, decides, mapError_ok, Bind.bind, Except.bind, pure,
          Except.pure] at unfold
        have written := written_vars (store := store) (level := innerDepth k ann)
          (template := ann.body)
          (later := PendingLambda.applyKindRule sig decided.2 rhsResult.pending.lambdas)
        generalize PendingLambda.applyKindRule sig decided.2 rhsResult.pending.lambdas = later
          at checked unfold written
        generalize ({ rhsResult.pending with calls := decided.1 } : Pending) = pending
          at checked unfold
        generalize later.apply (store.allocate (innerDepth k ann) ann.body).1 = completed
          at checked unfold written
        have levelIff : completed.vars.all (later.levelOf · ≤ k) = true ↔
            completed.LevelBounded later k := by
          rw [List.all_eq_true]
          simp [Ty.LevelBounded]
        by_cases outer : completed.LevelBounded later k
        case neg =>
          have run : inferAt sig k ctx locals eff (.letIn (some ann) rhs body) store =
              .error (.here (.ambiguousSignature (later.ambiguousHoles ann.body store.length k)
                completed (completed.vars.dedup.filter (later.levelOf · > k)))) := by
            rw [unfold, if_pos (mt levelIff.mp outer)]
          unfold InferSpec
          rw [run]
          -- An annotation without binders is at the outer level, and one without
          -- holes has no metavariables.
          have binders : ann.arity + ann.effects + ann.modes ≠ 0 := by
            intro none
            apply outer
            have levels := checked.completedLevels
            rwa [show innerDepth k ann = k by unfold innerDepth; omega] at levels
          have holes : ann.body.vars ≠ [] := by
            intro none
            apply outer
            intro id mem
            rw [written none] at mem
            cases mem
          refine fun Det strict valuation models ctxOk elaboration ty typing => ?_
          obtain ⟨scheme, rhsElab, bodyElab, completes, skolemWF, rhsTyping, det, -, -⟩ :=
            typed Det valuation elaboration ty typing
          rcases strict trivial with complete | settles
          · rw [Expr.signaturesComplete, decide_eq_false binders,
              List.isEmpty_eq_false_iff.mpr holes] at complete
            cases complete
          rcases settles _ _ _ _ _ _ _ det with none | settled
          · apply binders
            rw [← completes.arity_eq, ← completes.effects_eq, ← completes.modes_eq]
            exact none
          apply settled
          obtain ⟨extended, notes, laterModels, agree, ok, elabEq, completedEq⟩ :=
            checked.principal valuation models ctxOk rhsElab (scheme.skolemize k)
              completes.body_matches skolemWF (TypingWith.plain rhsTyping)
          -- Some hole is still open: give it another value.
          obtain ⟨id, inside, above⟩ : ∃ id ∈ completed.vars, ¬ later.levelOf id ≤ k := by
            simpa [Ty.LevelBounded] using outer
          obtain ⟨other, otherModels, differs, others⟩ :=
            Ty.exists_other checked.safe laterModels checked.completedOpen inside
          have outerAgree := MStore.Models.agree_of_unsolved (level := k) checked.safe laterModels
            otherModels fun m _ l1 l2 l3 below =>
              (others m l1 l2 l3 fun same => above (same ▸ below)).symm
          have length : notes.length = pending.calls.length := ok.calls.length_eq.symm
          have ctxEq := Ctx.realize_congr pre.ctxAllocated agree
          have effEq := Eff.realize_congr pre.effAllocated agree
          have ctxOther : ctx.realize extended = ctx.realize other :=
            Ctx.realize_congr_vars fun scheme mem id inside => outerAgree id
              (Nat.lt_of_lt_of_le (pre.ctxAllocated scheme mem id inside) checked.keeps.length)
              ((checked.levels id (pre.ctxAllocated scheme mem id inside)).trans
                (pre.ctxLevels scheme mem id inside))
          have effOther : eff.realize extended = eff.realize other :=
            Eff.realize_congr_vars fun id inside => outerAgree id
              (Nat.lt_of_lt_of_le (pre.effAllocated id inside) checked.keeps.length)
              ((checked.levels id (pre.effAllocated id inside)).trans (pre.effLevels id inside))
          obtain ⟨decidedStore, back, contested, family⟩ := checked.contested
          obtain ⟨-, right⟩ := checked.loose extended laterModels notes length
          obtain ⟨otherFits, otherTyped⟩ := checked.loose other otherModels notes length
          rw [← ctxEq, ← effEq, completedEq] at right
          rw [← ctxOther, ← effOther, ← ctxEq, ← effEq] at otherTyped
          exact ⟨pending.Family decidedStore, _, _, family, right, Pending.checks_hold ok,
            contested extended (back _ laterModels) notes length, _, _, _,
            ⟨other, notes, back _ otherModels, length, rfl⟩, otherFits, otherTyped,
            completedEq ▸ differs⟩
        rw [if_neg (not_not.mpr (levelIff.mpr outer))] at unfold
        -- A typing of the whole let is a model in which the bound scheme is
        -- its completion.
        have solved : ∀ (Det : LetCondition) valuation, store.Models valuation →
            (ctx.realize valuation).ModesOk sig → ∀ elaboration ty,
            TypingWith sig Det k (ctx.realize valuation) locals (eff.realize valuation)
              (.letIn (some ann) rhs body) elaboration ty →
            ∃ (scheme : Scheme Empty) (rhsElab bodyElab : Elab) (extended : Valuation)
              (notes : List Note), ann.Completes sig k scheme ∧ later.Models extended ∧
              Agree store.length valuation extended ∧ pending.Ok sig extended notes ∧
              rhsResult.realize extended notes = rhsElab ∧
              completed.realize extended = scheme.skolemize k ∧
              (⟨ann.arity, ann.effects, ann.modes,
                completed.closeRigids k ann.arity ann.effects ann.modes⟩ : Scheme Nat).realize
                  extended = scheme ∧
              TypingWith sig Det k (scheme :: ctx.realize valuation) (locals + 1)
                (eff.realize valuation) body bodyElab ty ∧
              elaboration = .letIn (some ⟨scheme.arity, scheme.effects, scheme.modes,
                scheme.skolemize k⟩) rhsElab bodyElab := by
          intro Det valuation models ctxOk elaboration ty typing
          obtain ⟨scheme, rhsElab, bodyElab, completes, skolemWF, rhsTyping, -, bodyTyping, shape⟩ :=
            typed _ valuation elaboration ty typing
          obtain ⟨extended, notes, laterModels, agree, ok, elabEq, completedEq⟩ :=
            checked.principal valuation models ctxOk rhsElab (scheme.skolemize k)
              completes.body_matches skolemWF (TypingWith.plain rhsTyping)
          have schemeEq : (⟨ann.arity, ann.effects, ann.modes,
              completed.closeRigids k ann.arity ann.effects ann.modes⟩ : Scheme Nat).realize
                extended = scheme := by
            have closed := Scheme.closeRigids_skolemize completes.wf
            rw [completes.arity_eq, completes.effects_eq, completes.modes_eq,
              ← completedEq] at closed
            rw [checked.realize_scheme outer laterModels, closed]
            obtain ⟨arity, effects, modes, schemeBody⟩ := scheme
            obtain ⟨arityEq, effectsEq, modesEq, -, -, -⟩ := completes
            simp only at arityEq effectsEq modesEq ⊢
            rw [arityEq, effectsEq, modesEq]
          exact ⟨scheme, rhsElab, bodyElab, extended, notes, completes, laterModels, agree, ok,
            elabEq, completedEq, schemeEq, bodyTyping, shape⟩
        by_cases schemeWF : (⟨ann.arity, ann.effects, ann.modes,
            completed.closeRigids k ann.arity ann.effects ann.modes⟩ : Scheme Nat).WF k
        case neg =>
          have run : inferAt sig k ctx locals eff (.letIn (some ann) rhs body) store =
              .error (.here .confusedBinder) := by
            rw [unfold, if_pos schemeWF]
          unfold InferSpec
          rw [run]
          refine .of_none fun valuation models ctxOk elaboration ty typing => ?_
          obtain ⟨scheme, _, _, extended, _, completes, -, -, -, -, -, schemeEq, -, -⟩ :=
            solved _ valuation models ctxOk elaboration ty typing
          have realized := congrArg Scheme.body schemeEq
          change (completed.closeRigids k ann.arity ann.effects ann.modes).realize extended =
            scheme.body at realized
          have wf : scheme.body.Scoped k scheme.arity scheme.effects scheme.modes := completes.wf
          rw [completes.arity_eq, completes.effects_eq, completes.modes_eq, ← realized] at wf
          exact schemeWF (Ty.scoped_of_bind wf).1
        rw [if_neg (not_not.mpr schemeWF)] at unfold
        have bodyPre : InferPre k
            ((⟨ann.arity, ann.effects, ann.modes,
              completed.closeRigids k ann.arity ann.effects ann.modes⟩ : Scheme Nat) :: ctx)
            (locals + 1) eff later := by
          have extended := pre.extend checked.safe checked.keeps.length checked.levels
            checked.keeps.sorts
          have closed := closeRigids_good k ann.arity ann.effects ann.modes checked.completedGood
          refine extended.cons schemeWF closed.1 ?_ closed.2
            (Nat.succ_le_succ pre.locals_le) extended.effWF extended.effAllocated
            extended.effLevels extended.effSorted
          intro id mem
          rw [Ty.vars_closeRigids] at mem
          exact outer id mem
        have bodyRun := bodySpec bodyPre
        unfold InferSpec at bodyRun
        cases bodyEq : inferAt sig k
            ((⟨ann.arity, ann.effects, ann.modes,
              completed.closeRigids k ann.arity ann.effects ann.modes⟩ : Scheme Nat) :: ctx)
            (locals + 1) eff body later with
        | error bodyError =>
          rw [bodyEq] at bodyRun unfold
          have run : inferAt sig k ctx locals eff (.letIn (some ann) rhs body) store =
              .error (.under .letBody bodyError) := by
            rw [unfold]
            rfl
          unfold InferSpec
          rw [run]
          refine fun Det strict valuation models ctxOk elaboration ty typing => ?_
          have none := bodyRun Det fun h => (strict h).imp_left fun complete => by
            simp only [Expr.signaturesComplete, Bool.and_eq_true] at complete
            tauto
          obtain ⟨scheme, _, bodyElab, extended, _, completes, laterModels, agree, -, -, -,
            schemeEq, bodyTyping, -⟩ := solved _ valuation models ctxOk elaboration ty typing
          have ctxEq := Ctx.realize_congr pre.ctxAllocated agree
          have effEq := Eff.realize_congr pre.effAllocated agree
          rw [ctxEq, effEq, ← schemeEq] at bodyTyping
          refine none extended laterModels ?_ bodyElab ty bodyTyping
          rw [Ctx.realize_cons, schemeEq, ← ctxEq]
          exact List.forall_mem_cons.mpr ⟨completes.modes_ok, ctxOk⟩
        | ok bodyResult =>
          rw [bodyEq] at bodyRun unfold
          have bodyPost : InferPost sig k
              ((⟨ann.arity, ann.effects, ann.modes,
                completed.closeRigids k ann.arity ann.effects ann.modes⟩ : Scheme Nat) :: ctx)
              (locals + 1) eff body later bodyResult := bodyRun
          have run : inferAt sig k ctx locals eff (.letIn (some ann) rhs body) store =
              .ok ⟨bodyResult.ty,
                .letIn (some ⟨ann.arity, ann.effects, ann.modes, completed⟩)
                  rhsResult.elaboration bodyResult.elaboration,
                bodyResult.store, .node bodyResult.ty [rhsResult.types, bodyResult.types],
                letPending completed pending bodyResult.pending⟩ := by
            rw [unfold]
            rfl
          unfold InferSpec
          rw [run]
          have keepsBody : Keeps later bodyResult.store := ⟨bodyPost.grows, bodyPost.sorts⟩
          have keeps := checked.keeps.trans keepsBody
          have modelsBack : ∀ valuation, bodyResult.store.Models valuation →
              later.Models valuation := fun valuation models =>
            (bodyPost.sound valuation models).1
          have completedFinal := keepsBody.ty checked.completedGood
          have anns : ∀ a ∈ completed ::
              (rhsResult.elaboration.anns ++ bodyResult.elaboration.anns),
              a.Allocated bodyResult.store ∧ a.WellSorted bodyResult.store := by
            rw [List.forall_mem_cons, List.forall_mem_append]
            exact ⟨completedFinal, fun a mem => keepsBody.ty (checked.anns a mem),
              fun a mem => ⟨bodyPost.annsAllocated a mem, bodyPost.annsSorted a mem⟩⟩
          refine
            { safe := bodyPost.safe
              grows := keeps.length
              levels := fun id h => (bodyPost.levels id
                (Nat.lt_of_lt_of_le h checked.keeps.length)).trans (checked.levels id h)
              sorts := keeps.sorts
              tyWF := bodyPost.tyWF
              tyAllocated := bodyPost.tyAllocated
              tyLevels := bodyPost.tyLevels
              tySorted := bodyPost.tySorted
              annsAllocated := fun a mem => (anns a mem).1
              annsSorted := fun a mem => (anns a mem).2
              callsInStore := ?_
              callsSettled := ?_
              typesInStore := ?_
              lambdasInStore := ?_
              callCount := ?_
              lambdaCount := ?_
              anchored := fun start level below startLe anchored =>
                bodyPost.anchored start level below (startLe.trans checked.keeps.length)
                  (checked.anchored start level below startLe anchored)
              sound := ?_
              loose := ?_
              principal := ?_ }
          · show ∀ call ∈ pending.calls.map (PendingCall.under .letRhs) ++
              bodyResult.pending.calls.map (PendingCall.under .letBody), call.InStore sig bodyResult.store
            rw [List.forall_mem_append, List.forall_mem_map, List.forall_mem_map]
            refine ⟨fun call mem => ?_, fun call mem => ?_⟩
            · have good := keepsBody.call (checked.calls call mem)
              exact ⟨good.mode, good.effect, good.argumentTy, good.locals, good.eff, good.lendable,
                good.localsDb⟩
            · have good := bodyPost.callsInStore call mem
              exact ⟨good.mode, good.effect, good.argumentTy, good.locals, good.eff, good.lendable,
                good.localsDb⟩
          · show ∀ call ∈ pending.calls.map (PendingCall.under .letRhs) ++
              bodyResult.pending.calls.map (PendingCall.under .letBody), call.Settled sig bodyResult.store
            rw [List.forall_mem_append, List.forall_mem_map, List.forall_mem_map]
            refine ⟨fun call mem => ?_, fun call mem => ?_⟩
            · have settled := settled_later (checked.settled call mem) modelsBack
              exact ⟨settled.argument, settled.via⟩
            · have settled := bodyPost.callsSettled call mem
              exact ⟨settled.argument, settled.via⟩
          · show ∀ types ∈ (⟨[], .annotation, [completed]⟩ : PendingTypes) ::
              (pending.types.map (PendingTypes.under .letRhs) ++
                bodyResult.pending.types.map (PendingTypes.under .letBody)),
              ∀ ty ∈ types.types,
                ty.Allocated bodyResult.store ∧ ty.WellSorted bodyResult.store
            rw [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
              List.forall_mem_map]
            refine ⟨fun ty mem => ?_, fun types found ty mem => ?_, bodyPost.typesInStore⟩
            · obtain rfl := List.mem_singleton.mp mem
              exact completedFinal
            · exact keepsBody.ty (checked.types types found ty mem)
          · show ∀ lambda ∈ pending.lambdas.map (PendingLambda.under .letRhs) ++
              bodyResult.pending.lambdas.map (PendingLambda.under .letBody),
              lambda.InStore bodyResult.store
            rw [List.forall_mem_append, List.forall_mem_map, List.forall_mem_map]
            refine ⟨fun lambda mem => ?_, fun lambda mem => ?_⟩
            · have good := keepsBody.lambda (checked.lambdas lambda mem)
              exact ⟨good.mode, good.paramTy, good.written⟩
            · have good := bodyPost.lambdasInStore lambda mem
              exact ⟨good.mode, good.paramTy, good.written⟩
          · show (pending.calls.map (PendingCall.under .letRhs) ++
              bodyResult.pending.calls.map (PendingCall.under .letBody)).length =
                rhsResult.elaboration.callCount + bodyResult.elaboration.callCount
            rw [List.length_append, List.length_map, List.length_map, checked.callCount,
              bodyPost.callCount]
          · show (pending.lambdas.map (PendingLambda.under .letRhs) ++
              bodyResult.pending.lambdas.map (PendingLambda.under .letBody)).length =
                rhsResult.elaboration.lambdaCount + bodyResult.elaboration.lambdaCount
            rw [List.length_append, List.length_map, List.length_map, checked.lambdaModes,
              checked.lambdaCount, bodyPost.lambdaCount]
          · intro valuation models
            have laterModels := modelsBack valuation models
            obtain ⟨storeModels, -, rhsElaborates⟩ := checked.sound valuation laterModels
            refine ⟨storeModels, fun notes ctxOk ok => ?_⟩
            obtain ⟨annotation, first, second, rfl, rhsOk, bodyOk⟩ := letPending_split ok
            obtain ⟨completes, reopened⟩ :=
              checked.completes outer schemeWF laterModels annotation
            have firstLength : first.length = rhsResult.elaboration.callCount :=
              rhsOk.calls.length_eq.symm.trans checked.callCount
            have bodyElaborates := (bodyPost.sound valuation models).2 second (by
              rw [Ctx.realize_cons, checked.realize_scheme outer laterModels]
              exact List.forall_mem_cons.mpr ⟨completes.modes_ok, ctxOk⟩) bodyOk
            rw [Ctx.realize_cons, checked.realize_scheme outer laterModels] at bodyElaborates
            have rhsTyping := rhsElaborates first ctxOk rhsOk
            rw [← reopened] at rhsTyping
            have depth : ∀ body, k + (⟨ann.arity, ann.effects, ann.modes, body⟩ :
                Scheme Empty).depth = innerDepth k ann := by
              intro body
              simp only [Scheme.depth, innerDepth]
              omega
            have whole := TypingWith.letPoly completes ((depth _).symm ▸ rhsTyping)
              (checked.determined outer laterModels ctxOk) bodyElaborates
            rw [reopened] at whole
            rw [letIn_realize (rhs := rhsResult) (body := bodyResult) rfl
              (by rw [← checked.lambdaModes]; rfl) firstLength checked.lambdaCount]
            exact whole
          · intro valuation models notes length
            have laterModels := modelsBack valuation models
            obtain ⟨first, second, rfl, firstLength, secondLength⟩ :
                ∃ first second, notes = first ++ second ∧
                  first.length = pending.calls.length ∧
                    second.length = bodyResult.pending.calls.length := by
              have total : notes.length = pending.calls.length +
                  bodyResult.pending.calls.length := by
                rw [length]
                show (pending.calls.map (PendingCall.under .letRhs) ++
                  bodyResult.pending.calls.map (PendingCall.under .letBody)).length = _
                simp
              exact ⟨notes.take pending.calls.length, notes.drop pending.calls.length,
                (List.take_append_drop _ _).symm, by simp [total], by simp [total]⟩
            obtain ⟨fits, rhsTyped⟩ := checked.loose valuation laterModels first firstLength
            have bodyTyped := bodyPost.loose valuation models second secondLength
            rw [Ctx.realize_cons, checked.realize_scheme outer laterModels] at bodyTyped
            have checksEq : (letPending completed pending bodyResult.pending).checks valuation
                (first ++ second) = ⟨[], [(.annotation, [completed.realize valuation])], []⟩ ++
                  pending.checks valuation first ++
                    bodyResult.pending.checks valuation second := by
              show Checks.mk _ _ _ = Checks.mk _ _ _
              congr 1
              · show ((pending.calls.map (PendingCall.under .letRhs) ++
                  bodyResult.pending.calls.map (PendingCall.under .letBody)).map
                    (·.realize valuation)).zip (first ++ second) = _
                rw [List.map_append, List.zip_append (by simp [firstLength]), List.map_map,
                  List.map_map]
                rfl
              · show ((⟨[], .annotation, [completed]⟩ : PendingTypes) ::
                  (pending.types.map (PendingTypes.under .letRhs) ++
                    bodyResult.pending.types.map (PendingTypes.under .letBody))).map _ = _
                rw [List.map_cons, List.map_append, List.map_map, List.map_map]
                rfl
              · show (pending.lambdas.map (PendingLambda.under .letRhs) ++
                  bodyResult.pending.lambdas.map (PendingLambda.under .letBody)).map _ = _
                rw [List.map_append, List.map_map, List.map_map]
                rfl
            rw [checksEq, letIn_realize (rhs := rhsResult) (body := bodyResult) rfl
              (by rw [← checked.lambdaModes]; rfl)
              (firstLength.trans checked.callCount) checked.lambdaCount]
            exact LooseTyping.letPoly fits rhsTyped bodyTyped
          · intro valuation models ctxOk elaboration ty typing
            obtain ⟨scheme, rhsElab, bodyElab, first, firstNotes, completes, firstModels,
              firstAgree, firstOk, elabEq, completedEq, schemeEq, bodyTyping, shape⟩ :=
              solved _ valuation models ctxOk elaboration ty typing
            have ctxEq := Ctx.realize_congr pre.ctxAllocated firstAgree
            have effEq := Eff.realize_congr pre.effAllocated firstAgree
            rw [ctxEq, effEq, ← schemeEq] at bodyTyping
            have bodyCtxOk : (Ctx.realize ((⟨ann.arity, ann.effects, ann.modes,
                completed.closeRigids k ann.arity ann.effects ann.modes⟩ : Scheme Nat) :: ctx)
                first).ModesOk sig := by
              rw [Ctx.realize_cons, schemeEq, ← ctxEq]
              exact List.forall_mem_cons.mpr ⟨completes.modes_ok, ctxOk⟩
            obtain ⟨extended, secondNotes, extendedModels, agree, secondOk, bodyElabEq, tyEq⟩ :=
              bodyPost.principal first firstModels bodyCtxOk bodyElab ty bodyTyping
            have rhsOk : pending.Ok sig extended firstNotes :=
              pendingOk_congr checked.calls (fun t found x mem => (checked.types t found x mem).1)
                checked.lambdas agree firstOk
            have completedSame : completed.realize first = completed.realize extended :=
              Ty.realize_congr checked.completedGood.1 agree
            have rhsSame : rhsResult.realize first firstNotes =
                rhsResult.realize extended firstNotes := by
              have expr : rhsResult.elaboration.realize first =
                  rhsResult.elaboration.realize extended :=
                Expr.realize_congr (fun a mem => (checked.anns a mem).1) agree
              have modes : rhsResult.pending.lambdas.map (·.mode.realize first) =
                  rhsResult.pending.lambdas.map (·.mode.realize extended) := by
                apply List.map_congr_left
                intro lambda mem
                rw [← checked.lambdaModes] at mem
                exact Mode.realize_congr (checked.lambdas lambda mem).mode.1 agree
              unfold Inferred.realize
              rw [expr, modes]
            have annotation : (completed.realize extended).ModesOk sig := by
              rw [← completedSame, completedEq]
              exact Ty.modesOk_instantiate
                (fun arg mem => by
                  obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
                  simp [Ty.Affine, Ty.head?])
                (fun arg mem => by
                  obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
                  simp [Ty.ModesOk])
                completes.modes_ok
            have firstLength : firstNotes.length = rhsResult.elaboration.callCount :=
              firstOk.calls.length_eq.symm.trans checked.callCount
            refine ⟨extended, firstNotes ++ secondNotes, extendedModels,
              fun id h => (firstAgree id h).trans
                (agree id (Nat.lt_of_lt_of_le h checked.keeps.length)),
              letPending_join annotation rhsOk secondOk, ?_, tyEq⟩
            rw [letIn_realize (rhs := rhsResult) (body := bodyResult) rfl
              (by rw [← checked.lambdaModes]; rfl) firstLength checked.lambdaCount,
              ← completedSame, completedEq, ← rhsSame, elabEq, bodyElabEq, shape,
              completes.arity_eq, completes.effects_eq, completes.modes_eq]

end EPL
