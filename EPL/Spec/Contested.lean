import EPL.Spec.InferSpec
import Mathlib.Data.Nat.Find
import EPL.Spec.Store
import EPL.Spec.Unify

/-!
# What inference is stuck on is contested

When inference stops deciding calls, the models of its store are a contested
set of loose typings (`contested_models`): a call that is still undecided is
one that they disagree about. This is why an ambiguity that inference reports
is a real one.
-/

namespace EPL

/-! ## Variables of resolved types -/

mutual
theorem Ty.wellSorted_subst {store : MStore} {σ : Ty.Subst Nat Nat}
    (var : ∀ v, store.sortOf v = some .type → (σ.var v).WellSorted store)
    (effVar : ∀ v, store.sortOf v = some .effect → (σ.effVar v).WellSorted store)
    (modeVar : ∀ v, store.sortOf v = some .mode → (σ.modeVar v).WellSorted store)
    (bvar : ∀ i, (σ.bvar i).WellSorted store) (rigid : ∀ i, (σ.rigid i).WellSorted store)
    (effBvar : ∀ i, (σ.effBvar i).WellSorted store)
    (effRigid : ∀ i, (σ.effRigid i).WellSorted store)
    (modeBvar : ∀ i, (σ.modeBvar i).WellSorted store)
    (modeRigid : ∀ i, (σ.modeRigid i).WellSorted store)
    (ty : InfTy) (sorted : ty.WellSorted store) : (ty.subst σ).WellSorted store := by
  cases ty with
  | prim _ | con _ => simp [Ty.subst, Ty.WellSorted, Ty.typeVars, Ty.effectVars, Ty.modeVars]
  | bvar i => exact bvar i
  | rigid i => exact rigid i
  | var v => exact var v (sorted.1 v (by simp [Ty.typeVars]))
  | arrow domain mode effect codomain =>
      simp only [Ty.WellSorted, Ty.typeVars, Ty.effectVars, Ty.modeVars, List.forall_mem_append]
        at sorted
      obtain ⟨⟨⟨t1, t2⟩, t3⟩, ⟨⟨e1, e2⟩, e3⟩, ⟨⟨m1, m2⟩, m3⟩, m4⟩ := sorted
      have d := Ty.wellSorted_subst var effVar modeVar bvar rigid effBvar effRigid modeBvar
        modeRigid domain ⟨t1, e1, m1⟩
      have c := Ty.wellSorted_subst var effVar modeVar bvar rigid effBvar effRigid modeBvar
        modeRigid codomain ⟨t3, e3, m4⟩
      have e := Eff.wellSorted_subst var effVar modeVar bvar rigid effBvar effRigid modeBvar
        modeRigid effect ⟨t2, e2, m3⟩
      have m : (mode.subst σ).WellSorted store := by
        cases mode with
        | borrow | own => simp [Mode.subst, Mode.WellSorted, Mode.vars]
        | bvar i => exact modeBvar i
        | rigid i => exact modeRigid i
        | var v => exact modeVar v (m2 v (by simp [Mode.vars]))
      simp only [Ty.subst, Ty.WellSorted, Ty.typeVars, Ty.effectVars, Ty.modeVars,
        List.forall_mem_append]
      exact ⟨⟨⟨d.1, e.1⟩, c.1⟩, ⟨⟨d.2.1, e.2.1⟩, c.2.1⟩, ⟨⟨d.2.2, m⟩, e.2.2⟩, c.2.2⟩
  | app function argument =>
      simp only [Ty.WellSorted, Ty.typeVars, Ty.effectVars, Ty.modeVars, List.forall_mem_append]
        at sorted
      obtain ⟨⟨t1, t2⟩, ⟨e1, e2⟩, m1, m2⟩ := sorted
      have f := Ty.wellSorted_subst var effVar modeVar bvar rigid effBvar effRigid modeBvar
        modeRigid function ⟨t1, e1, m1⟩
      have a := Ty.wellSorted_subst var effVar modeVar bvar rigid effBvar effRigid modeBvar
        modeRigid argument ⟨t2, e2, m2⟩
      simp only [Ty.subst, Ty.WellSorted, Ty.typeVars, Ty.effectVars, Ty.modeVars,
        List.forall_mem_append]
      exact ⟨⟨f.1, a.1⟩, ⟨f.2.1, a.2.1⟩, f.2.2, a.2.2⟩

theorem Eff.wellSorted_subst {store : MStore} {σ : Ty.Subst Nat Nat}
    (var : ∀ v, store.sortOf v = some .type → (σ.var v).WellSorted store)
    (effVar : ∀ v, store.sortOf v = some .effect → (σ.effVar v).WellSorted store)
    (modeVar : ∀ v, store.sortOf v = some .mode → (σ.modeVar v).WellSorted store)
    (bvar : ∀ i, (σ.bvar i).WellSorted store) (rigid : ∀ i, (σ.rigid i).WellSorted store)
    (effBvar : ∀ i, (σ.effBvar i).WellSorted store)
    (effRigid : ∀ i, (σ.effRigid i).WellSorted store)
    (modeBvar : ∀ i, (σ.modeBvar i).WellSorted store)
    (modeRigid : ∀ i, (σ.modeRigid i).WellSorted store)
    (effect : InfEff) (sorted : effect.WellSorted store) : (effect.subst σ).WellSorted store := by
  cases effect with
  | pure => simp [Eff.subst, Eff.WellSorted, Eff.typeVars, Eff.effectVars, Eff.modeVars]
  | bvar i => exact effBvar i
  | rigid i => exact effRigid i
  | var v => exact effVar v (sorted.2.1 v (by simp [Eff.effectVars]))
  | reads version =>
      exact Ty.wellSorted_subst var effVar modeVar bvar rigid effBvar effRigid modeBvar
        modeRigid version sorted
end

theorem MStore.apply_wellSorted {store : MStore} {ty : InfTy} (safe : store.Safe)
    (sorted : ty.WellSorted store) : (store.apply ty).WellSorted store := by
  have none' : ∀ i : Nat, (Ty.bvar i : InfTy).WellSorted store ∧
      (Ty.rigid i : InfTy).WellSorted store := by
    intro i; simp [Ty.WellSorted, Ty.typeVars, Ty.effectVars, Ty.modeVars]
  refine Ty.wellSorted_subst ?_ ?_ ?_ (fun i => (none' i).1) (fun i => (none' i).2) ?_ ?_ ?_ ?_
    ty sorted
  · intro v hv
    show ((store.lookup v).getD (.var v)).WellSorted store
    cases h : store.lookup v with
    | none => simpa [Ty.WellSorted, Ty.typeVars, Ty.effectVars, Ty.modeVars] using hv
    | some sol =>
        unfold MStore.lookup at h
        cases hg : store[v]? with
        | none => simp [hg] at h
        | some entry =>
            cases hs : entry.solution with
            | none => simp [hg, hs] at h
            | some x =>
                cases x <;> simp [hg, hs] at h
                subst h
                exact safe.solutionsSorted v entry _ hg hs
  · intro v hv
    show ((store.lookupEff v).getD (.var v)).WellSorted store
    cases h : store.lookupEff v with
    | none => simpa [Eff.WellSorted, Eff.typeVars, Eff.effectVars, Eff.modeVars] using hv
    | some sol =>
        unfold MStore.lookupEff at h
        cases hg : store[v]? with
        | none => simp [hg] at h
        | some entry =>
            cases hs : entry.solution with
            | none => simp [hg, hs] at h
            | some x =>
                cases x <;> simp [hg, hs] at h
                subst h
                exact safe.solutionsSorted v entry _ hg hs
  · intro v hv
    show ((store.lookupMode v).getD (.var v)).WellSorted store
    cases h : store.lookupMode v with
    | none => simpa [Mode.WellSorted, Mode.vars] using hv
    | some sol =>
        unfold MStore.lookupMode at h
        cases hg : store[v]? with
        | none => simp [hg] at h
        | some entry =>
            cases hs : entry.solution with
            | none => simp [hg, hs] at h
            | some x =>
                cases x <;> simp [hg, hs] at h
                subst h
                exact safe.solutionsSorted v entry _ hg hs
  all_goals intro i; simp [MStore.subst, Ty.Subst.ofVars, Eff.WellSorted, Mode.WellSorted,
    Eff.typeVars, Eff.effectVars, Eff.modeVars, Mode.vars]

/-! ## Unsolved metavariables -/

/-- `?v` is an unsolved metavariable of sort `sort`. -/
def MStore.Open (store : MStore) (sort : MSort) (v : Nat) : Prop :=
  (store[v]?).map (fun entry => (entry.sort, entry.solution)) = some (sort, none)

instance (store : MStore) (sort : MSort) (v : Nat) : Decidable (store.Open sort v) :=
  inferInstanceAs (Decidable (_ = _))

theorem MStore.Open.entry {store : MStore} {sort : MSort} {v : Nat}
    (isOpen : store.Open sort v) : ∃ level, store[v]? = some ⟨sort, level, none⟩ := by
  unfold MStore.Open at isOpen
  cases h : store[v]? with
  | none => simp [h] at isOpen
  | some entry =>
      obtain ⟨s, level, solution⟩ := entry
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at isOpen
      obtain ⟨rfl, rfl⟩ := isOpen
      exact ⟨level, rfl⟩

theorem MStore.Open.lookups {store : MStore} {sort : MSort} {v : Nat}
    (isOpen : store.Open sort v) :
    store.lookup v = none ∧ store.lookupEff v = none ∧ store.lookupMode v = none ∧
      store.sortOf v = some sort ∧ v < store.length := by
  obtain ⟨level, h⟩ := isOpen.entry
  refine ⟨by simp [MStore.lookup, h], by simp [MStore.lookupEff, h],
    by simp [MStore.lookupMode, h], by simp [MStore.sortOf, h], ?_⟩
  exact (List.getElem?_eq_some_iff.mp h).1

theorem MStore.open_of {store : MStore} (safe : store.Safe) {sort : MSort} {v : Nat}
    (sorted : store.sortOf v = some sort)
    (unsolved : match (motive := MSort → Prop) sort with
      | .type => store.lookup v = none
      | .effect => store.lookupEff v = none
      | .mode => store.lookupMode v = none) : store.Open sort v := by
  unfold MStore.sortOf at sorted
  cases h : store[v]? with
  | none => simp [h] at sorted
  | some entry =>
      simp only [h, Option.map_some, Option.some.injEq] at sorted
      cases hs : entry.solution with
      | none => simp [MStore.Open, h, sorted, hs]
      | some x =>
          rcases safe.sorted v entry x h hs with ⟨es, ty, rfl⟩ | ⟨es, e, rfl⟩ | ⟨es, m, rfl⟩ <;>
            rw [sorted] at es <;> subst es <;>
            simp [MStore.lookup, MStore.lookupEff, MStore.lookupMode, h, hs] at unsolved

theorem MStore.open_apply {store : MStore} {ty : InfTy} (safe : store.Safe)
    (sorted : ty.WellSorted store) :
    (∀ v ∈ (store.apply ty).typeVars, store.Open .type v) ∧
      (∀ v ∈ (store.apply ty).effectVars, store.Open .effect v) ∧
      (∀ v ∈ (store.apply ty).modeVars, store.Open .mode v) := by
  have unsolved := MStore.apply_vars_unsolved (ty := ty) safe
  have sorts := MStore.apply_wellSorted safe sorted
  exact ⟨fun v h => MStore.open_of safe (sorts.1 v h) (unsolved.1 v h),
    fun v h => MStore.open_of safe (sorts.2.1 v h) (unsolved.2.1 v h),
    fun v h => MStore.open_of safe (sorts.2.2 v h) (unsolved.2.2 v h)⟩

theorem MStore.open_applyMode {store : MStore} {mode : InfMode} (safe : store.Safe)
    (sorted : mode.WellSorted store) {v : Nat} (h : store.applyMode mode = .var v) :
    store.Open .mode v := by
  refine (MStore.open_apply (ty := .arrow (.prim .unit) mode .pure (.prim .unit)) safe ?_).2.2 v ?_
  · exact ⟨by simp [Ty.typeVars, Eff.typeVars], by simp [Ty.effectVars, Eff.effectVars],
      by simpa [Ty.modeVars, Eff.modeVars, Mode.WellSorted] using sorted⟩
  · change v ∈ [] ++ (store.applyMode mode).vars ++ [] ++ []
    simp [h, Mode.vars]

theorem MStore.open_applyEff {store : MStore} {effect : InfEff} (safe : store.Safe)
    (sorted : effect.WellSorted store) {v : Nat} (h : store.applyEff effect = .var v) :
    store.Open .effect v := by
  refine (MStore.open_apply (ty := .arrow (.prim .unit) .borrow effect (.prim .unit)) safe
    ?_).2.1 v ?_
  · exact ⟨by simpa [Ty.typeVars] using sorted.1, by simpa [Ty.effectVars] using sorted.2.1,
      by simpa [Ty.modeVars, Mode.vars] using sorted.2.2⟩
  · change v ∈ [] ++ (store.applyEff effect).effectVars ++ []
    simp [h, Eff.effectVars]

/-- A type whose head is not known has a metavariable there, which decides the
type constructor. -/
theorem head_of_affinity_none {sig : Signature} :
    (ty : InfTy) → InfTy.affinity sig ty = none →
      ∃ v ∈ ty.typeVars, InfTy.headVar? ty = some v ∧
        ∀ u : Valuation, (ty.realize u).head? = (u.ty v).head?
  | .var v, _ => ⟨v, by simp [Ty.typeVars], rfl, fun _ => rfl⟩
  | .app function _, unknown => by
      obtain ⟨v, mem, head, realized⟩ := head_of_affinity_none function unknown
      exact ⟨v, by simp [Ty.typeVars, mem], head, realized⟩
  | .prim _, unknown | .con _, unknown | .arrow .., unknown | .bvar _, unknown
  | .rigid _, unknown => by simp [InfTy.affinity] at unknown


/-! ## Varying one metavariable -/

/-- An unsolved type metavariable can be given any type that is well formed at its
level. -/
theorem Open.set_ty {store : MStore} {v : Nat} {u : Valuation} {ty : SemTy}
    (safe : store.Safe) (isOpen : store.Open .type v) (models : store.Models u)
    (wf : ty.WF (store.levelOf v)) :
    ∃ w, store.Models w ∧ w.ty v = ty ∧
      ∀ other sort, store.Open sort other → other ≠ v → w other = u other := by
  obtain ⟨l1, l2, l3, sort, -⟩ := isOpen.lookups
  obtain ⟨w, models', value, others⟩ := MStore.Models.reassign safe models l1 l2 l3 sort wf
  refine ⟨w, models', by simp [Valuation.ty, value, SSolution.tyOf], fun other s o ne => ?_⟩
  obtain ⟨k1, k2, k3, -, -⟩ := o.lookups
  exact others other k1 k2 k3 ne

private theorem Open.set_eff {store : MStore} {v : Nat} {u : Valuation} {effect : SemEff}
    (safe : store.Safe) (isOpen : store.Open .effect v) (models : store.Models u)
    (wf : effect.WF (store.levelOf v)) :
    ∃ w, store.Models w ∧ w.eff v = effect ∧
      ∀ other sort, store.Open sort other → other ≠ v → w other = u other := by
  obtain ⟨l1, l2, l3, sort, -⟩ := isOpen.lookups
  obtain ⟨w, models', value, others⟩ := MStore.Models.reassignEff safe models l1 l2 l3 sort wf
  refine ⟨w, models', by simp [Valuation.eff, value, SSolution.effOf], fun other s o ne => ?_⟩
  obtain ⟨k1, k2, k3, -, -⟩ := o.lookups
  exact others other k1 k2 k3 ne

private theorem Open.set_mode {store : MStore} {v : Nat} {u : Valuation} {mode : SemMode}
    (safe : store.Safe) (isOpen : store.Open .mode v) (models : store.Models u)
    (wf : mode.WF (store.levelOf v)) :
    ∃ w, store.Models w ∧ w.mode v = mode ∧
      ∀ other sort, store.Open sort other → other ≠ v → w other = u other := by
  obtain ⟨l1, l2, l3, sort, -⟩ := isOpen.lookups
  obtain ⟨w, models', value, others⟩ := MStore.Models.reassignMode safe models l1 l2 l3 sort wf
  refine ⟨w, models', by simp [Valuation.mode, value, SSolution.modeOf], fun other s o ne => ?_⟩
  obtain ⟨k1, k2, k3, -, -⟩ := o.lookups
  exact others other k1 k2 k3 ne

/-! ## Two different types come apart -/

/-- Every metavariable of the type is unsolved. -/
def Ty.AllOpen (store : MStore) (ty : InfTy) : Prop :=
  (∀ v ∈ ty.typeVars, store.Open .type v) ∧ (∀ v ∈ ty.effectVars, store.Open .effect v) ∧
    (∀ v ∈ ty.modeVars, store.Open .mode v)

/-- `Ty.AllOpen` of an effect. -/
def Eff.AllOpen (store : MStore) (effect : InfEff) : Prop :=
  (∀ v ∈ effect.typeVars, store.Open .type v) ∧ (∀ v ∈ effect.effectVars, store.Open .effect v) ∧
    (∀ v ∈ effect.modeVars, store.Open .mode v)

private theorem apart_var {store : MStore} (safe : store.Safe) {u : Valuation}
    (models : store.Models u) {i : Nat} (isOpen : store.Open .type i) (ty : InfTy)
    (allOpen : ty.AllOpen store) (ne : ty ≠ .var i) :
    ∃ w, store.Models w ∧ w.ty i ≠ ty.realize w := by
  have pick : ∀ bad : SemTy, ∃ new : SemTy, new ≠ bad ∧
      (new = .prim .int ∨ new = .prim .char) ∧ ∀ level, new.WF level := by
    intro bad
    by_cases h : bad = .prim .int
    · exact ⟨.prim .char, by rw [h]; simp, .inr rfl, fun _ => trivial⟩
    · exact ⟨.prim .int, Ne.symm h, .inl rfl, fun _ => trivial⟩
  cases ty with
  | var j =>
      have other : j ≠ i := fun h => ne (by rw [h])
      obtain ⟨new, differs, -, wf⟩ := pick (u.ty j)
      obtain ⟨w, models', value, others⟩ := Open.set_ty safe isOpen models (wf _)
      refine ⟨w, models', ?_⟩
      change w.ty i ≠ w.ty j
      have same : w.ty j = u.ty j := congrArg SSolution.tyOf
        (others j .type (allOpen.1 j (by simp [Ty.typeVars])) other)
      rw [value, same]
      exact differs
  | prim name =>
      obtain ⟨new, differs, -, wf⟩ := pick (.prim name)
      obtain ⟨w, models', value, -⟩ := Open.set_ty safe isOpen models (wf _)
      exact ⟨w, models', by rw [value]; exact differs⟩
  | arrow | con | app | bvar | rigid =>
      obtain ⟨w, models', value, -⟩ := Open.set_ty (ty := .prim .int) safe isOpen models trivial
      refine ⟨w, models', ?_⟩
      rw [value]
      intro h
      cases h

private theorem apart_mode {store : MStore} (safe : store.Safe) {u : Valuation}
    (models : store.Models u) (left right : InfMode)
    (leftOpen : ∀ v ∈ left.vars, store.Open .mode v)
    (rightOpen : ∀ v ∈ right.vars, store.Open .mode v) (ne : left ≠ right) :
    ∃ w, store.Models w ∧ left.realize w ≠ right.realize w := by
  have var : ∀ i (mode : InfMode), store.Open .mode i → (∀ v ∈ mode.vars, store.Open .mode v) →
      mode ≠ .var i → ∃ w, store.Models w ∧ w.mode i ≠ mode.realize w := by
    intro i mode isOpen allOpen ne
    have pick : ∀ bad : SemMode, ∃ new : SemMode, new ≠ bad ∧ ∀ level, new.WF level := by
      intro bad
      by_cases h : bad = .borrow
      · exact ⟨.own, by rw [h]; simp, fun _ => trivial⟩
      · exact ⟨.borrow, Ne.symm h, fun _ => trivial⟩
    obtain ⟨new, differs, wf⟩ := pick (mode.realize u)
    obtain ⟨w, models', value, others⟩ := Open.set_mode safe isOpen models (wf _)
    refine ⟨w, models', ?_⟩
    have same : mode.realize w = mode.realize u := by
      cases mode with
      | var j =>
          exact congrArg SSolution.modeOf
            (others j .mode (allOpen j (by simp [Mode.vars])) fun h => ne (by rw [h]))
      | _ => rfl
    rw [value, same]
    exact differs
  cases left with
  | var i => exact var i right (leftOpen i (by simp [Mode.vars])) rightOpen ne.symm
  | _ =>
      cases right with
      | var i =>
          obtain ⟨w, models', differs⟩ :=
            var i _ (rightOpen i (by simp [Mode.vars])) leftOpen ne
          exact ⟨w, models', differs.symm⟩
      | _ =>
          refine ⟨u, models, fun h => ne ?_⟩
          first
            | rfl
            | (cases h; try rfl)

private theorem apart_effVar {store : MStore} (safe : store.Safe) {u : Valuation}
    (models : store.Models u) {i : Nat} (isOpen : store.Open .effect i) (effect : InfEff)
    (allOpen : effect.AllOpen store) (ne : effect ≠ .var i) :
    ∃ w, store.Models w ∧ w.eff i ≠ effect.realize w := by
  cases effect with
  | var j =>
      have other : j ≠ i := fun h => ne (by rw [h])
      obtain ⟨new, differs, wf⟩ : ∃ new : SemEff, new ≠ u.eff j ∧ ∀ level, new.WF level := by
        by_cases h : u.eff j = .pure
        · exact ⟨.reads (.prim .unit), by rw [h]; simp, fun _ => trivial⟩
        · exact ⟨.pure, Ne.symm h, fun _ => trivial⟩
      obtain ⟨w, models', value, others⟩ := Open.set_eff safe isOpen models (wf _)
      refine ⟨w, models', ?_⟩
      change w.eff i ≠ w.eff j
      have same : w.eff j = u.eff j := congrArg SSolution.effOf
        (others j .effect (allOpen.2.1 j (by simp [Eff.effectVars])) other)
      rw [value, same]
      exact differs
  | pure =>
      obtain ⟨w, models', value, -⟩ :=
        Open.set_eff (effect := .reads (.prim .unit)) safe isOpen models trivial
      exact ⟨w, models', by rw [value]; intro h; cases h⟩
  | reads | bvar | rigid =>
      obtain ⟨w, models', value, -⟩ := Open.set_eff (effect := .pure) safe isOpen models trivial
      exact ⟨w, models', by rw [value]; intro h; cases h⟩

mutual
/-- Two different types with only unsolved metavariables are realized
differently by some model. -/
theorem Ty.apart {store : MStore} (safe : store.Safe) {u : Valuation} (models : store.Models u) :
    (left right : InfTy) → left.AllOpen store → right.AllOpen store → left ≠ right →
      ∃ w, store.Models w ∧ left.realize w ≠ right.realize w
  | .var i, right, leftOpen, rightOpen, ne =>
      apart_var safe models (leftOpen.1 i (by simp [Ty.typeVars])) right rightOpen ne.symm
  | .arrow domain mode effect codomain, right, leftOpen, rightOpen, ne => by
      cases right with
      | var i =>
          obtain ⟨w, models', differs⟩ :=
            apart_var safe models (rightOpen.1 i (by simp [Ty.typeVars])) _ leftOpen ne
          exact ⟨w, models', differs.symm⟩
      | arrow domain' mode' effect' codomain' =>
          simp only [Ty.AllOpen, Ty.typeVars, Ty.effectVars, Ty.modeVars, List.forall_mem_append]
            at leftOpen rightOpen
          obtain ⟨⟨⟨t1, t2⟩, t3⟩, ⟨⟨e1, e2⟩, e3⟩, ⟨⟨m1, m2⟩, m3⟩, m4⟩ := leftOpen
          obtain ⟨⟨⟨t1', t2'⟩, t3'⟩, ⟨⟨e1', e2'⟩, e3'⟩, ⟨⟨m1', m2'⟩, m3'⟩, m4'⟩ := rightOpen
          by_cases h1 : domain = domain'
          · by_cases h2 : mode = mode'
            · by_cases h3 : effect = effect'
              · have h4 : codomain ≠ codomain' := fun h => ne (by rw [h1, h2, h3, h])
                obtain ⟨w, models', differs⟩ := Ty.apart safe models codomain codomain'
                  ⟨t3, e3, m4⟩ ⟨t3', e3', m4'⟩ h4
                exact ⟨w, models', fun h => differs (Ty.arrow.inj h).2.2.2⟩
              · obtain ⟨w, models', differs⟩ := Eff.apart safe models effect effect'
                  ⟨t2, e2, m3⟩ ⟨t2', e2', m3'⟩ h3
                exact ⟨w, models', fun h => differs (Ty.arrow.inj h).2.2.1⟩
            · obtain ⟨w, models', differs⟩ := apart_mode safe models mode mode' m2 m2' h2
              exact ⟨w, models', fun h => differs (Ty.arrow.inj h).2.1⟩
          · obtain ⟨w, models', differs⟩ := Ty.apart safe models domain domain'
              ⟨t1, e1, m1⟩ ⟨t1', e1', m1'⟩ h1
            exact ⟨w, models', fun h => differs (Ty.arrow.inj h).1⟩
      | prim | con | app | bvar | rigid => exact ⟨u, models, fun h => by cases h⟩
  | .app function argument, right, leftOpen, rightOpen, ne => by
      cases right with
      | var i =>
          obtain ⟨w, models', differs⟩ :=
            apart_var safe models (rightOpen.1 i (by simp [Ty.typeVars])) _ leftOpen ne
          exact ⟨w, models', differs.symm⟩
      | app function' argument' =>
          simp only [Ty.AllOpen, Ty.typeVars, Ty.effectVars, Ty.modeVars, List.forall_mem_append]
            at leftOpen rightOpen
          obtain ⟨⟨t1, t2⟩, ⟨e1, e2⟩, m1, m2⟩ := leftOpen
          obtain ⟨⟨t1', t2'⟩, ⟨e1', e2'⟩, m1', m2'⟩ := rightOpen
          by_cases h1 : function = function'
          · have h2 : argument ≠ argument' := fun h => ne (by rw [h1, h])
            obtain ⟨w, models', differs⟩ := Ty.apart safe models argument argument'
              ⟨t2, e2, m2⟩ ⟨t2', e2', m2'⟩ h2
            exact ⟨w, models', fun h => differs (Ty.app.inj h).2⟩
          · obtain ⟨w, models', differs⟩ := Ty.apart safe models function function'
              ⟨t1, e1, m1⟩ ⟨t1', e1', m1'⟩ h1
            exact ⟨w, models', fun h => differs (Ty.app.inj h).1⟩
      | prim | con | arrow | bvar | rigid => exact ⟨u, models, fun h => by cases h⟩
  | .prim _, right, leftOpen, rightOpen, ne | .con _, right, leftOpen, rightOpen, ne
  | .bvar _, right, leftOpen, rightOpen, ne | .rigid _, right, leftOpen, rightOpen, ne => by
      cases right with
      | var i =>
          obtain ⟨w, models', differs⟩ :=
            apart_var safe models (rightOpen.1 i (by simp [Ty.typeVars])) _ leftOpen ne
          exact ⟨w, models', differs.symm⟩
      | _ => exact ⟨u, models, fun h => by cases h; try exact ne rfl⟩

/-- `Ty.apart` for effects. -/
theorem Eff.apart {store : MStore} (safe : store.Safe) {u : Valuation} (models : store.Models u) :
    (left right : InfEff) → left.AllOpen store → right.AllOpen store → left ≠ right →
      ∃ w, store.Models w ∧ left.realize w ≠ right.realize w
  | .reads version, .reads version', leftOpen, rightOpen, ne => by
      obtain ⟨w, models', differs⟩ := Ty.apart safe models version version' leftOpen rightOpen
        fun h => ne (by rw [h])
      exact ⟨w, models', fun h => differs (Eff.reads.inj h)⟩
  | .var i, right, leftOpen, rightOpen, ne =>
      apart_effVar safe models (leftOpen.2.1 i (by simp [Eff.effectVars])) right rightOpen ne.symm
  | .pure, .var i, leftOpen, rightOpen, ne | .bvar _, .var i, leftOpen, rightOpen, ne
  | .rigid _, .var i, leftOpen, rightOpen, ne | .reads _, .var i, leftOpen, rightOpen, ne => by
      obtain ⟨w, models', differs⟩ :=
        apart_effVar safe models (rightOpen.2.1 i (by simp [Eff.effectVars])) _ leftOpen ne
      exact ⟨w, models', differs.symm⟩
  | .pure, .pure, _, _, ne => absurd rfl ne
  | .bvar _, .bvar _, _, _, ne | .rigid _, .rigid _, _, _, ne =>
      ⟨u, models, fun h => by cases h; exact ne rfl⟩
  | .pure, .bvar _, _, _, _ | .pure, .rigid _, _, _, _ | .pure, .reads _, _, _, _
  | .bvar _, .pure, _, _, _ | .bvar _, .rigid _, _, _, _ | .bvar _, .reads _, _, _, _
  | .rigid _, .pure, _, _, _ | .rigid _, .bvar _, _, _, _ | .rigid _, .reads _, _, _, _
  | .reads _, .pure, _, _, _ | .reads _, .bvar _, _, _, _ | .reads _, .rigid _, _, _, _ =>
      ⟨u, models, fun h => by cases h⟩
end

/-! ## What a stuck call is stuck on -/

/-- Some db answers every call, or none is needed. -/
theorem SemCall.answered (call : SemCall) : ∃ via, call.AnsweredBy via := by
  by_cases pure : call.effect = .pure
  · exact ⟨.pure, .pure pure⟩
  by_cases caught : ∃ (version : SemTy) (index : Nat), call.effect = .reads version ∧
      call.locals[index]? = some (some (Ty.db version))
  · obtain ⟨version, index, reads, found⟩ := caught
    classical
    have some' : ∃ index : Nat, call.locals[index]? = some (some (Ty.db version)) := ⟨index, found⟩
    exact ⟨_, .caught reads ⟨Nat.find_spec some', fun _ lt => Nat.find_min some' lt⟩⟩
  · exact ⟨.caller, .caller pure fun version index reads catches =>
      caught ⟨version, index, reads, catches.1⟩⟩

/-- A call has one answer. -/
theorem SemCall.AnsweredBy.unique {call : SemCall} {via via' : Via Nat}
    (first : call.AnsweredBy via) (second : call.AnsweredBy via') : via = via' := by
  cases first with
  | pure isPure =>
      cases second with
      | pure => rfl
      | caught reads => rw [isPure] at reads; cases reads
      | caller notPure => exact absurd isPure notPure
  | caught reads catches =>
      cases second with
      | pure isPure => rw [isPure] at reads; cases reads
      | caught reads' catches' =>
          rw [reads] at reads'
          cases reads'
          congr 1
          rcases Nat.lt_trichotomy _ _ with lt | eq | lt
          · exact absurd catches.1 (catches'.2 _ lt)
          · exact eq
          · exact absurd catches'.1 (catches.2 _ lt)
      | caller _ none' => exact absurd catches (none' _ _ reads)
  | caller notPure none' =>
      cases second with
      | pure isPure => exact absurd isPure notPure
      | caught reads catches => exact absurd catches (none' _ _ reads)
      | caller => rfl

/-- What `findCatcher` is stuck on: a local that could be a `Db version`, with
none before it that could. -/
private theorem findCatcher_undecided {store : MStore} {version : InfTy}
    {locals : List (Option InfTy)} {start : Nat}
    (undecided : findCatcher store version locals start = .undecided) :
    ∃ (offset : Nat) (ty : InfTy), locals[offset]? = some (some ty) ∧
      store.apply ty ≠ Ty.db version ∧
      (∃ result, store.unify (store.apply ty) (Ty.db version) = .ok result) ∧
      ∀ i < offset, ∀ ty', locals[i]? = some (some ty') →
        ¬ ∃ result, store.unify (store.apply ty') (Ty.db version) = .ok result := by
  induction locals generalizing start with
  | nil => cases undecided
  | cons head rest ih =>
      cases head with
      | none =>
          obtain ⟨offset, ty, found, ne, unifies, before⟩ := ih (start := start + 1) undecided
          refine ⟨offset + 1, ty, by simpa using found, ne, unifies, fun i lt ty' h => ?_⟩
          cases i with
          | zero => simp at h
          | succ i => exact before i (by omega) ty' (by simpa using h)
      | some ty =>
          simp only [findCatcher] at undecided
          split at undecided
          · cases undecided
          rename_i ne
          split at undecided
          · rename_i unifies
            refine ⟨0, ty, rfl, ne, ?_, fun i lt => absurd lt (Nat.not_lt_zero _)⟩
            cases h : store.unify (store.apply ty) (Ty.db version) with
            | ok result => exact ⟨result, rfl⟩
            | error e => rw [h] at unifies; cases unifies
          · rename_i clash
            obtain ⟨offset, ty₁, found, ne₁, unifies, before⟩ := ih undecided
            refine ⟨offset + 1, ty₁, by simpa using found, ne₁, unifies, fun i lt ty' h => ?_⟩
            cases i with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at h
                subst h
                rintro ⟨result, run⟩
                rw [run] at clash
                exact clash rfl
            | succ i => exact before i (by omega) ty' (by simpa using h)

/-- The models of a store in which a call's argument is stuck disagree about
the argument's type constructor. -/
theorem argument_contested {sig : Signature} {store : MStore} (safe : store.Safe)
    {call : PendingCall} (inStore : call.InStore sig store)
    (stuck : call.decideArgument sig store = .ok none) {u : Valuation} (models : store.Models u) :
    InfTy.affinity sig (store.apply call.argumentTy) = none ∧
      ∃ w, store.Models w ∧ (call.realize u).ArgumentDiffers (call.realize w) := by
  have unknown : InfTy.affinity sig (store.apply call.argumentTy) = none := by
    unfold PendingCall.decideArgument at stuck
    dsimp only at stuck
    split at stuck
    · assumption
    · cases h : store.unifyMode call.mode .borrow with
      | error e => rw [h] at stuck; cases stuck
      | ok result => rw [h] at stuck; cases stuck
    · split at stuck
      · cases stuck
      · cases h : store.unifyMode call.mode .borrow with
        | error e => rw [h] at stuck; cases stuck
        | ok middle =>
            rw [h] at stuck
            simp only [Except.mapError, Bind.bind, Except.bind] at stuck
            cases h' : call.ambient middle (.reads _) with
            | error e => rw [h'] at stuck; cases stuck
            | ok result => rw [h'] at stuck; cases stuck
      · cases h : store.unifyMode call.mode .own with
        | error e => rw [h] at stuck; cases stuck
        | ok middle =>
            rw [h] at stuck
            simp only [Except.mapError, Bind.bind, Except.bind] at stuck
            split at stuck <;> cases stuck
  refine ⟨unknown, ?_⟩
  obtain ⟨v, mem, -, head⟩ := head_of_affinity_none _ unknown
  have isOpen := (MStore.open_apply safe inStore.argumentTy.2).1 v mem
  obtain ⟨id, differs⟩ : ∃ id : DeclId,
      (Ty.con id : SemTy).head? ≠ (call.argumentTy.realize u).head? := by
    by_cases h : (call.argumentTy.realize u).head? = some 0
    · exact ⟨1, by rw [h]; simp [Ty.head?]⟩
    · exact ⟨0, fun eq => h eq.symm⟩
  obtain ⟨w, models', value, -⟩ := Open.set_ty (ty := .con id) safe isOpen models trivial
  refine ⟨w, models', ?_⟩
  change (call.argumentTy.realize w).head? ≠ (call.argumentTy.realize u).head?
  rw [← models'.realize_apply, head, value]
  exact differs

/-- The models of a store in which it is stuck which db a call reads through
disagree about that. -/
theorem reading_contested {sig : Signature} {store : MStore} (safe : store.Safe)
    {call : PendingCall} (inStore : call.InStore sig store)
    (stuck : call.decideVia store = .ok none) {u : Valuation} (models : store.Models u) :
    ∃ w, store.Models w ∧ (call.realize u).AnswerDiffers (call.realize w) := by
  have effectEq : ∀ {v}, store.Models v →
      (call.realize v).effect = (store.applyEff call.effect).realize v :=
    fun m => (m.realize_applyEff _).symm
  obtain ⟨via, answered⟩ := (call.realize u).answered
  -- It is enough to find a model with another answer.
  have finish : ∀ {w via'}, store.Models w → (call.realize w).AnsweredBy via' → via ≠ via' →
      ∃ w, store.Models w ∧ (call.realize u).AnswerDiffers (call.realize w) :=
    fun m a ne => ⟨_, m, via, _, answered, a, ne⟩
  unfold PendingCall.decideVia at stuck
  split at stuck
  · cases stuck
  · -- A read of `version`: some local could be its db.
    rename_i version isReads
    split at stuck
    · cases stuck
    · cases h : call.ambient store (.reads version) with
      | error e => rw [h] at stuck; cases stuck
      | ok result => rw [h] at stuck; cases stuck
    rename_i undecided
    obtain ⟨offset, ty, found, ne, ⟨result, unifies⟩, before⟩ := findCatcher_undecided undecided
    have wrapped : (Ty.arrow (.prim .unit) .borrow call.effect (.prim .unit) :
        InfTy).WellSorted store :=
      ⟨by simpa [Ty.typeVars] using inStore.effect.2.1.1,
        by simpa [Ty.effectVars] using inStore.effect.2.1.2.1,
        by simpa [Ty.modeVars, Mode.vars] using inStore.effect.2.1.2.2⟩
    have wrappedAllocated : (Ty.arrow (.prim .unit) .borrow call.effect (.prim .unit) :
        InfTy).Allocated store := by
      intro id mem
      exact inStore.effect.1 id (by simpa [Ty.vars, Mode.vars] using mem)
    have applied : store.apply (.arrow (.prim .unit) .borrow call.effect (.prim .unit)) =
        .arrow (.prim .unit) .borrow (.reads version) (.prim .unit) := by
      rw [← isReads]; rfl
    have versionOpen : (Ty.db version : InfTy).AllOpen store := by
      have := MStore.open_apply safe wrapped
      rw [applied] at this
      simpa [Ty.AllOpen, Ty.db, Ty.typeVars, Ty.effectVars, Ty.modeVars, Eff.typeVars,
        Eff.effectVars, Eff.modeVars, Mode.vars] using this
    have dbSorted : (Ty.db version : InfTy).WellSorted store := by
      have := MStore.apply_wellSorted safe wrapped
      rw [applied] at this
      simpa [Ty.WellSorted, Ty.db, Ty.typeVars, Ty.effectVars, Ty.modeVars, Eff.typeVars,
        Eff.effectVars, Eff.modeVars, Mode.vars] using this
    have dbAllocated : (Ty.db version : InfTy).Allocated store := by
      have := MStore.apply_allocated safe wrappedAllocated
      rw [applied] at this
      simpa [Ty.Allocated, Ty.db, Ty.vars, Eff.vars, Mode.vars] using this
    have good : ∀ {i : Nat} {ty'}, call.locals[i]? = some (some ty') →
        (store.apply ty').Allocated store ∧ (store.apply ty').WellSorted store := by
      intro i ty' h
      have := inStore.locals ty' (List.mem_of_getElem? h)
      exact ⟨MStore.apply_allocated safe this.1, MStore.apply_wellSorted safe this.2⟩
    have localAt : ∀ (w : Valuation) (i : Nat), (call.realize w).locals[i]? =
        call.locals[i]?.map (·.map (·.realize w)) := by
      intro w i
      simp [PendingCall.realize]
    have reads : ∀ {w}, store.Models w → (call.realize w).effect =
        .reads (version.realize w) := fun m => by rw [effectEq m, isReads]; rfl
    by_cases here : via = .db offset
    · -- `u` reads through this local; in another model it has another version.
      obtain ⟨w, models', differs⟩ := Ty.apart safe models _ _
        (MStore.open_apply safe (inStore.locals ty (List.mem_of_getElem? found)).2)
        versionOpen ne
      obtain ⟨via', answered'⟩ := (call.realize w).answered
      refine finish models' answered' ?_
      rw [here]
      rintro rfl
      cases answered' with
      | caught reads' catches =>
          rw [reads models'] at reads'
          cases reads'
          have := catches.1
          rw [localAt, found] at this
          simp only [Option.map_some, Option.some.injEq] at this
          exact differs ((models'.realize_apply ty).trans this)
    · -- In a model of the unified store, this local is the one.
      have resultSafe := MStore.unify_safe safe (good found).1 dbAllocated (good found).2
        dbSorted unifies
      obtain ⟨w, resultModels⟩ := MStore.has_model resultSafe
      obtain ⟨models', same⟩ := MStore.unify_sound unifies resultModels
      refine finish models' (.caught (reads models') ⟨?_, fun i lt contra => ?_⟩) here
      · rw [localAt, found]
        exact congrArg (some ∘ some) ((models'.realize_apply ty).symm.trans same)
      · rw [localAt] at contra
        cases h : call.locals[i]? with
        | none => rw [h] at contra; cases contra
        | some entry =>
            cases entry with
            | none => rw [h] at contra; simp at contra
            | some ty' =>
                rw [h] at contra
                simp only [Option.map_some, Option.some.injEq] at contra
                obtain ⟨other, run, -⟩ := MStore.unify_complete safe (good h).1 dbAllocated
                  (good h).2 dbSorted models' ((models'.realize_apply ty').trans contra)
                exact before i lt ty' h ⟨other, run⟩
  · -- It is not known whether the call reads.
    rename_i id isVar
    have isOpen : store.Open .effect id := MStore.open_applyEff safe inStore.effect.2.1 isVar
    have effectIs : ∀ {w}, store.Models w → (call.realize w).effect = w.eff id :=
      fun m => by rw [effectEq m, isVar]; rfl
    by_cases isPure : via = .pure
    · obtain ⟨w, models', value, -⟩ :=
        Open.set_eff (effect := .reads (.prim .unit)) safe isOpen models trivial
      obtain ⟨via', answered'⟩ := (call.realize w).answered
      refine finish models' answered' ?_
      rw [isPure]
      rintro rfl
      cases answered' with
      | pure pure => rw [effectIs models', value] at pure; cases pure
    · obtain ⟨w, models', value, -⟩ := Open.set_eff (effect := .pure) safe isOpen models trivial
      exact finish models' (.pure ((effectIs models').trans value)) isPure
  · cases h : call.ambient store _ with
    | error e => rw [h] at stuck; cases stuck
    | ok result => rw [h] at stuck; cases stuck

/-! ## The models of a store are contested -/

/-- The loose typings that the models of `store` give, as their checks. -/
def Pending.Family (pending : Pending) (store : MStore) (checks : Checks) : Prop :=
  ∃ valuation notes, store.Models valuation ∧ notes.length = pending.calls.length ∧
    checks = pending.checks valuation notes

/-- A call of `Pending.checks`. -/
theorem Pending.checks_call? {pending : Pending} {valuation : Valuation} {notes : List Note}
    (length : notes.length = pending.calls.length) (index : Nat) :
    (pending.checks valuation notes).call? index =
      pending.calls[index]?.map (·.realize valuation) := by
  unfold Checks.call? Pending.checks
  dsimp only
  rw [← List.getElem?_map, List.map_fst_zip (by simp [length]), List.getElem?_map]

/-- When deciding stops, whatever a model of the store gets wrong about a call
is contested. -/
theorem contested_models {sig : Signature} {store : MStore} (safe : store.Safe)
    {pending : Pending} (inStore : ∀ call ∈ pending.calls, call.InStore sig store)
    (settled : ∀ call ∈ pending.calls, call.Settled sig store)
    (stuck : ∀ call ∈ pending.calls, call.Stuck sig store) {u : Valuation}
    (models : store.Models u) {notes : List Note} (length : notes.length = pending.calls.length) :
    Contested sig (pending.checks u notes) (pending.Family store) where
  mem := ⟨u, notes, models, length, rfl⟩
  sameCalls := by
    rintro _ ⟨w, notes', -, length', rfl⟩
    simp [Pending.checks, length, length']
  passing := by
    intro index call found
    rw [Pending.checks_call? length] at found
    obtain ⟨pendingCall, at_, rfl⟩ := Option.map_eq_some_iff.mp found
    have mem := List.mem_of_getElem? at_
    cases decided : pendingCall.argumentDecided with
    | true =>
        left
        rintro _ ⟨w, notes', models', length', rfl⟩ call' found'
        rw [Pending.checks_call? length', at_] at found'
        cases found'
        exact (settled _ mem).argument decided w models'
    | false =>
        right
        obtain ⟨-, w, models', differs⟩ := argument_contested safe (inStore _ mem)
          ((stuck _ mem).argument decided) models
        refine ⟨_, ⟨w, notes, models', length, rfl⟩, pendingCall.realize w, ?_, differs⟩
        rw [Pending.checks_call? length, at_]
        rfl
  reading := by
    intro index call found
    rw [Pending.checks_call? length] at found
    obtain ⟨pendingCall, at_, rfl⟩ := Option.map_eq_some_iff.mp found
    have mem := List.mem_of_getElem? at_
    cases decided : pendingCall.via with
    | some via =>
        left
        rintro _ ⟨w, notes', models', length', rfl⟩ call' found'
        rw [Pending.checks_call? length', at_] at found'
        cases found'
        exact ⟨via, (settled _ mem).via via decided w models'⟩
    | none =>
        right
        obtain ⟨w, models', differs⟩ := reading_contested safe (inStore _ mem)
          ((stuck _ mem).via decided) models
        refine ⟨_, ⟨w, notes, models', length, rfl⟩, pendingCall.realize w, ?_, differs⟩
        rw [Pending.checks_call? length, at_]
        rfl

/-! ## Another value for one metavariable -/

mutual
/-- A metavariable of a type is one of its type, effect or mode variables. -/
theorem Ty.mem_vars_split {ty : Ty V} {v : V} (h : v ∈ ty.vars) :
    v ∈ ty.typeVars ∨ v ∈ ty.effectVars ∨ v ∈ ty.modeVars := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ => simp [Ty.vars] at h
  | var u => exact .inl (by simpa [Ty.vars, Ty.typeVars] using h)
  | arrow domain mode effect codomain =>
      simp only [Ty.vars, List.mem_append] at h
      simp only [Ty.typeVars, Ty.effectVars, Ty.modeVars, List.mem_append]
      rcases h with ((h | h) | h) | h
      · rcases Ty.mem_vars_split h with h | h | h
        · exact .inl (.inl (.inl h))
        · exact .inr (.inl (.inl (.inl h)))
        · exact .inr (.inr (.inl (.inl (.inl h))))
      · exact .inr (.inr (.inl (.inl (.inr h))))
      · rcases Eff.mem_vars_split h with h | h | h
        · exact .inl (.inl (.inr h))
        · exact .inr (.inl (.inl (.inr h)))
        · exact .inr (.inr (.inl (.inr h)))
      · rcases Ty.mem_vars_split h with h | h | h
        · exact .inl (.inr h)
        · exact .inr (.inl (.inr h))
        · exact .inr (.inr (.inr h))
  | app function argument =>
      simp only [Ty.vars, List.mem_append] at h
      simp only [Ty.typeVars, Ty.effectVars, Ty.modeVars, List.mem_append]
      rcases h with h | h
      · rcases Ty.mem_vars_split h with h | h | h
        · exact .inl (.inl h)
        · exact .inr (.inl (.inl h))
        · exact .inr (.inr (.inl h))
      · rcases Ty.mem_vars_split h with h | h | h
        · exact .inl (.inr h)
        · exact .inr (.inl (.inr h))
        · exact .inr (.inr (.inr h))

/-- `Ty.mem_vars_split` for effects. -/
theorem Eff.mem_vars_split {effect : Eff V} {v : V} (h : v ∈ effect.vars) :
    v ∈ effect.typeVars ∨ v ∈ effect.effectVars ∨ v ∈ effect.modeVars := by
  cases effect with
  | pure | bvar _ | rigid _ => simp [Eff.vars] at h
  | var u => exact .inr (.inl (by simpa [Eff.vars, Eff.effectVars] using h))
  | reads version => exact Ty.mem_vars_split (ty := version) h
end

/-- An unsolved metavariable in a type can be given another value, which changes
the type and none of the other unsolved metavariables. -/
theorem Ty.exists_other {store : MStore} (safe : store.Safe) {u : Valuation}
    (models : store.Models u) {ty : InfTy} (allOpen : ty.AllOpen store) {id : Nat}
    (mem : id ∈ ty.vars) :
    ∃ w, store.Models w ∧ ty.realize w ≠ ty.realize u ∧
      ∀ other, store.lookup other = none → store.lookupEff other = none →
        store.lookupMode other = none → other ≠ id → w other = u other := by
  rcases Ty.mem_vars_split mem with mem | mem | mem
  · obtain ⟨l1, l2, l3, sort, -⟩ := (allOpen.1 id mem).lookups
    obtain ⟨new, differs, wf⟩ : ∃ new : SemTy, new ≠ u.ty id ∧ ∀ level, new.WF level := by
      by_cases h : u.ty id = .prim .int
      · exact ⟨.prim .char, by rw [h]; simp, fun _ => trivial⟩
      · exact ⟨.prim .int, Ne.symm h, fun _ => trivial⟩
    obtain ⟨w, models', value, others⟩ := MStore.Models.reassign safe models l1 l2 l3 sort (wf _)
    refine ⟨w, models', fun same => differs ?_, others⟩
    rw [← (Ty.realize_eq_vars same).1 id mem]
    simp [Valuation.ty, value, SSolution.tyOf]
  · obtain ⟨l1, l2, l3, sort, -⟩ := (allOpen.2.1 id mem).lookups
    obtain ⟨new, differs, wf⟩ : ∃ new : SemEff, new ≠ u.eff id ∧ ∀ level, new.WF level := by
      by_cases h : u.eff id = .pure
      · exact ⟨.reads (.prim .unit), by rw [h]; simp, fun _ => trivial⟩
      · exact ⟨.pure, Ne.symm h, fun _ => trivial⟩
    obtain ⟨w, models', value, others⟩ :=
      MStore.Models.reassignEff safe models l1 l2 l3 sort (wf _)
    refine ⟨w, models', fun same => differs ?_, others⟩
    rw [← (Ty.realize_eq_vars same).2.1 id mem]
    simp [Valuation.eff, value, SSolution.effOf]
  · obtain ⟨l1, l2, l3, sort, -⟩ := (allOpen.2.2 id mem).lookups
    obtain ⟨new, differs, wf⟩ : ∃ new : SemMode, new ≠ u.mode id ∧ ∀ level, new.WF level := by
      by_cases h : u.mode id = .borrow
      · exact ⟨.own, by rw [h]; simp, fun _ => trivial⟩
      · exact ⟨.borrow, Ne.symm h, fun _ => trivial⟩
    obtain ⟨w, models', value, others⟩ :=
      MStore.Models.reassignMode safe models l1 l2 l3 sort (wf _)
    refine ⟨w, models', fun same => differs ?_, others⟩
    rw [← (Ty.realize_eq_vars same).2.2 id mem]
    simp [Valuation.mode, value, SSolution.modeOf]

/-- `Ctx.realize_congr_vars` for an effect. -/
theorem Eff.realize_congr_vars {effect : InfEff} {first second : Valuation}
    (agree : ∀ id ∈ effect.vars, first id = second id) :
    effect.realize first = effect.realize second := by
  have := Ctx.realize_congr_vars (ctx := [.mono (.arrow (.prim .unit) .borrow effect
    (.prim .unit))]) (first := first) (second := second) (by
      simpa [Scheme.mono, Ty.vars, Mode.vars] using agree)
  exact (Ty.arrow.inj (congrArg Scheme.body (List.cons.inj this).1)).2.2.1

/-- What is pending turns out right exactly if the checks hold. -/
theorem Pending.checks_hold {sig : Signature} {pending : Pending} {valuation : Valuation}
    {notes : List Note} (ok : pending.Ok sig valuation notes) :
    (pending.checks valuation notes).Hold sig where
  calls := by
    have go : ∀ {calls : List PendingCall} {notes : List Note},
        CallsOk sig valuation calls notes →
          ∀ call ∈ (calls.map (·.realize valuation)).zip notes, call.1.Ok sig call.2 := by
      intro calls notes ok
      induction ok with
      | nil => simp
      | cons head _ ih =>
          rw [List.map_cons, List.zip_cons_cons]
          exact List.forall_mem_cons.mpr ⟨head, ih⟩
    exact go ok.calls
  types := by
    intro types mem ty inside
    obtain ⟨pendingTypes, found, rfl⟩ := List.mem_map.mp mem
    obtain ⟨original, at_, rfl⟩ := List.mem_map.mp inside
    exact ok.types _ found original at_
  lambdas := by
    intro lambda mem
    obtain ⟨pendingLambda, found, rfl⟩ := List.mem_map.mp mem
    exact ok.lambdas _ found

end EPL
