import EPL.Spec.Models

set_option linter.unusedSimpArgs false

namespace EPL

/-! ## Unfolding lemmas -/

private theorem Ty.realize_arrow (domain : InfTy) (mode : InfMode) (effect : InfEff)
    (codomain : InfTy) (valuation : Valuation) :
    (Ty.arrow domain mode effect codomain).realize valuation =
      .arrow (domain.realize valuation) (mode.realize valuation) (effect.realize valuation)
        (codomain.realize valuation) := rfl
private theorem Ty.realize_app (function argument : InfTy) (valuation : Valuation) :
    (Ty.app function argument).realize valuation =
      .app (function.realize valuation) (argument.realize valuation) := rfl
private theorem Ty.realize_var (id : Nat) (valuation : Valuation) :
    (Ty.var id).realize valuation = valuation.ty id := rfl
private theorem Eff.realize_reads (version : InfTy) (valuation : Valuation) :
    (Eff.reads version).realize valuation = .reads (version.realize valuation) := rfl
private theorem Eff.realize_var (id : Nat) (valuation : Valuation) :
    (Eff.var id : InfEff).realize valuation = valuation.eff id := rfl
private theorem Mode.realize_var (id : Nat) (valuation : Valuation) :
    (Mode.var id : InfMode).realize valuation = valuation.mode id := rfl

private theorem MStore.apply_prim (store : MStore) (name : PrimTy) :
    store.apply (.prim name) = .prim name := rfl
private theorem MStore.apply_arrow (store : MStore) (domain : InfTy) (mode : InfMode)
    (effect : InfEff) (codomain : InfTy) :
    store.apply (.arrow domain mode effect codomain) =
      .arrow (store.apply domain) (store.applyMode mode) (store.applyEff effect)
        (store.apply codomain) := rfl
private theorem MStore.apply_app (store : MStore) (function argument : InfTy) :
    store.apply (.app function argument) = .app (store.apply function) (store.apply argument) := rfl
private theorem MStore.apply_var (store : MStore) (id : Nat) :
    store.apply (.var id) = (store.lookup id).getD (.var id) := rfl
private theorem MStore.applyEff_reads (store : MStore) (version : InfTy) :
    store.applyEff (.reads version) = .reads (store.apply version) := rfl
private theorem MStore.applyEff_var (store : MStore) (id : Nat) :
    store.applyEff (.var id : InfEff) = (store.lookupEff id).getD (.var id) := rfl
private theorem MStore.applyMode_var (store : MStore) (id : Nat) :
    store.applyMode (.var id : InfMode) = (store.lookupMode id).getD (.var id) := rfl

/-! ## Solutions, generically in the sort

A type, an effect and a mode are each an `MSolution`. The store's invariants,
and what binding a metavariable does to them, are proved once for all three. -/

private def MSolution.sort : MSolution → MSort
  | .type _ => .type
  | .effect _ => .effect
  | .mode _ => .mode

private def MSolution.vars : MSolution → List Nat
  | .type ty => ty.vars
  | .effect e => e.vars
  | .mode m => m.vars

/-- The metavariables in the positions of one sort. -/
private def MSolution.varsAt : MSort → MSolution → List Nat
  | .type, .type ty => ty.typeVars
  | .effect, .type ty => ty.effectVars
  | .mode, .type ty => ty.modeVars
  | .type, .effect e => e.typeVars
  | .effect, .effect e => e.effectVars
  | .mode, .effect e => e.modeVars
  | .mode, .mode m => m.vars
  | .type, .mode _ => []
  | .effect, .mode _ => []

/-- The substitution that replaces the metavariable `?id`, of `sol`'s sort, by
`sol`. -/
private def substSol (id : Nat) : MSolution → Ty.Subst Nat Nat
  | .type ty => substVarSubst id ty
  | .effect e => substEffVarSubst id e
  | .mode m => substModeVarSubst id m

private def MStore.solveSol (store : MStore) (id : Nat) (sol : MSolution) : MStore :=
  store.solveWith id sol (substSol id sol) sol.vars

private def MStore.lookupSol (store : MStore) (id : Nat) : Option MSolution :=
  (store[id]?).bind (·.solution)

private def MStore.applySol (store : MStore) (sol : MSolution) : MSolution :=
  sol.subst store.subst

private def MStore.canBindSol (store : MStore) (id : Nat) : MSolution → Bool
  | .type ty => store.canBind id ty
  | .effect e => store.canBindEff id e
  | .mode m => store.canBindMode id m

/-- `?id` has no solution of sort `s`. -/
private def MStore.Free (store : MStore) : MSort → Nat → Prop
  | .type, id => store.lookup id = none
  | .effect, id => store.lookupEff id = none
  | .mode, id => store.lookupMode id = none

private def MSolution.Allocated (store : MStore) (sol : MSolution) : Prop :=
  ∀ id ∈ sol.vars, id < store.length

private def MSolution.realize (valuation : Valuation) : MSolution → SSolution
  | .type ty => .type (ty.realize valuation)
  | .effect e => .effect (e.realize valuation)
  | .mode m => .mode (m.realize valuation)

/-! ## Variables of substitutions -/

private theorem replaced_append {a b c d a' c' : List Nat} {j id : Nat} {N R : Prop}
    (first : j ∈ a' ↔ (j ∈ a ∧ N) ∨ (id ∈ b ∧ R))
    (second : j ∈ c' ↔ (j ∈ c ∧ N) ∨ (id ∈ d ∧ R)) :
    j ∈ a' ++ c' ↔ (j ∈ a ++ c ∧ N) ∨ (id ∈ b ++ d ∧ R) := by
  simp only [List.mem_append, first, second, or_and_right]
  exact or_or_or_comm

private theorem Mode.mem_varsAt_subst (id j : Nat) (sol : MSolution) (s : MSort)
    (mode : InfMode) :
    j ∈ (MSolution.mode (mode.subst (substSol id sol))).varsAt s ↔
      (j ∈ (MSolution.mode mode).varsAt s ∧ ¬(j = id ∧ s = sol.sort)) ∨
        (id ∈ (MSolution.mode mode).varsAt sol.sort ∧ j ∈ sol.varsAt s) := by
  cases mode with
  | borrow | own | bvar _ | rigid _ =>
      cases sol <;> cases s <;>
        simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
          Mode.subst, MSolution.varsAt, MSolution.sort, Mode.vars]
  | var v =>
      by_cases selected : v = id
      · subst selected
        cases sol <;> cases s <;>
          simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
            Mode.subst, MSolution.varsAt, MSolution.sort, Mode.vars]
      · cases sol <;> cases s <;>
          simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
            Mode.subst, MSolution.varsAt, MSolution.sort, Mode.vars, selected, Ne.symm selected];
          omega

mutual
private theorem Ty.mem_varsAt_subst (id j : Nat) (sol : MSolution) (s : MSort) :
    ∀ ty : InfTy, j ∈ (MSolution.type (ty.subst (substSol id sol))).varsAt s ↔
      (j ∈ (MSolution.type ty).varsAt s ∧ ¬(j = id ∧ s = sol.sort)) ∨
        (id ∈ (MSolution.type ty).varsAt sol.sort ∧ j ∈ sol.varsAt s)
  | .prim _ | .con _ | .bvar _ | .rigid _ => by
      cases sol <;> cases s <;>
        simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
          Ty.subst, MSolution.varsAt, MSolution.sort, Ty.typeVars, Ty.effectVars, Ty.modeVars]
  | .var v => by
      by_cases selected : v = id
      · subst selected
        cases sol <;> cases s <;>
          simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
            Ty.subst, MSolution.varsAt, MSolution.sort, Ty.typeVars, Ty.effectVars, Ty.modeVars]
      · cases sol <;> cases s <;>
          simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
            Ty.subst, MSolution.varsAt, MSolution.sort, Ty.typeVars, Ty.effectVars, Ty.modeVars,
            selected, Ne.symm selected];
          omega
  | .arrow domain mode effect codomain => by
      have split : ∀ (t : MSort) (d : InfTy) (m : InfMode) (e : InfEff) (c : InfTy),
          (MSolution.type (.arrow d m e c)).varsAt t =
            (MSolution.type d).varsAt t ++ (MSolution.mode m).varsAt t ++
              (MSolution.effect e).varsAt t ++ (MSolution.type c).varsAt t := by
        intro t d m e c
        cases t <;> simp [MSolution.varsAt, Ty.typeVars, Ty.effectVars, Ty.modeVars]
      rw [Ty.subst, split, split, split]
      exact replaced_append (replaced_append (replaced_append
        (Ty.mem_varsAt_subst id j sol s domain) (Mode.mem_varsAt_subst id j sol s mode))
        (Eff.mem_varsAt_subst id j sol s effect)) (Ty.mem_varsAt_subst id j sol s codomain)
  | .app function argument => by
      have split : ∀ (t : MSort) (f a : InfTy),
          (MSolution.type (.app f a)).varsAt t =
            (MSolution.type f).varsAt t ++ (MSolution.type a).varsAt t := by
        intro t f a
        cases t <;> simp [MSolution.varsAt, Ty.typeVars, Ty.effectVars, Ty.modeVars]
      rw [Ty.subst, split, split, split]
      exact replaced_append (Ty.mem_varsAt_subst id j sol s function)
        (Ty.mem_varsAt_subst id j sol s argument)

private theorem Eff.mem_varsAt_subst (id j : Nat) (sol : MSolution) (s : MSort) :
    ∀ effect : InfEff, j ∈ (MSolution.effect (effect.subst (substSol id sol))).varsAt s ↔
      (j ∈ (MSolution.effect effect).varsAt s ∧ ¬(j = id ∧ s = sol.sort)) ∨
        (id ∈ (MSolution.effect effect).varsAt sol.sort ∧ j ∈ sol.varsAt s)
  | .pure | .bvar _ | .rigid _ => by
      cases sol <;> cases s <;>
        simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
          Eff.subst, MSolution.varsAt, MSolution.sort, Eff.typeVars, Eff.effectVars, Eff.modeVars]
  | .var v => by
      by_cases selected : v = id
      · subst selected
        cases sol <;> cases s <;>
          simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
            Eff.subst, MSolution.varsAt, MSolution.sort, Eff.typeVars, Eff.effectVars,
            Eff.modeVars]
      · cases sol <;> cases s <;>
          simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
            Eff.subst, MSolution.varsAt, MSolution.sort, Eff.typeVars, Eff.effectVars,
            Eff.modeVars, selected, Ne.symm selected];
          omega
  | .reads version => by
      have split : ∀ (t : MSort) (v : InfTy),
          (MSolution.effect (.reads v)).varsAt t = (MSolution.type v).varsAt t := by
        intro t v
        cases t <;> simp [MSolution.varsAt, Eff.typeVars, Eff.effectVars, Eff.modeVars]
      rw [Eff.subst, split, split, split]
      exact Ty.mem_varsAt_subst id j sol s version
end

private theorem MSolution.mem_varsAt_subst (id j : Nat) (sol : MSolution) (s : MSort)
    (x : MSolution) :
    j ∈ (x.subst (substSol id sol)).varsAt s ↔
      (j ∈ x.varsAt s ∧ ¬(j = id ∧ s = sol.sort)) ∨
        (id ∈ x.varsAt sol.sort ∧ j ∈ sol.varsAt s) := by
  cases x with
  | type ty => exact Ty.mem_varsAt_subst id j sol s ty
  | effect e => exact Eff.mem_varsAt_subst id j sol s e
  | mode m => exact Mode.mem_varsAt_subst id j sol s m

mutual
private theorem Ty.mem_vars_iff_varsAt (j : Nat) :
    ∀ ty : InfTy, j ∈ ty.vars ↔ j ∈ ty.typeVars ∨ j ∈ ty.effectVars ∨ j ∈ ty.modeVars
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => by
      simp [Ty.vars, Ty.typeVars, Ty.effectVars, Ty.modeVars]
  | .arrow domain mode effect codomain => by
      simp only [Ty.vars, Ty.typeVars, Ty.effectVars, Ty.modeVars, List.mem_append,
        Ty.mem_vars_iff_varsAt j domain, Eff.mem_vars_iff_varsAt j effect,
        Ty.mem_vars_iff_varsAt j codomain]
      tauto
  | .app function argument => by
      simp only [Ty.vars, Ty.typeVars, Ty.effectVars, Ty.modeVars, List.mem_append,
        Ty.mem_vars_iff_varsAt j function, Ty.mem_vars_iff_varsAt j argument]
      tauto

private theorem Eff.mem_vars_iff_varsAt (j : Nat) :
    ∀ effect : InfEff,
      j ∈ effect.vars ↔ j ∈ effect.typeVars ∨ j ∈ effect.effectVars ∨ j ∈ effect.modeVars
  | .pure | .bvar _ | .rigid _ | .var _ => by
      simp [Eff.vars, Eff.typeVars, Eff.effectVars, Eff.modeVars]
  | .reads version => by
      simp only [Eff.vars, Eff.typeVars, Eff.effectVars, Eff.modeVars,
        Ty.mem_vars_iff_varsAt j version]
end

private theorem MSolution.mem_vars_iff {x : MSolution} {j : Nat} :
    j ∈ x.vars ↔ ∃ s, j ∈ x.varsAt s := by
  have expand : (∃ s, j ∈ x.varsAt s) ↔
      j ∈ x.varsAt .type ∨ j ∈ x.varsAt .effect ∨ j ∈ x.varsAt .mode := by
    constructor
    · rintro ⟨s, h⟩
      cases s
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h) <;> exact ⟨_, h⟩
  rw [expand]
  cases x with
  | type ty => exact Ty.mem_vars_iff_varsAt j ty
  | effect e => exact Eff.mem_vars_iff_varsAt j e
  | mode m => simp [MSolution.vars, MSolution.varsAt]

private theorem MSolution.mem_vars_of_mem_varsAt {x : MSolution} {j : Nat} {s : MSort}
    (h : j ∈ x.varsAt s) : j ∈ x.vars :=
  MSolution.mem_vars_iff.mpr ⟨s, h⟩

/-- The variables of a substituted solution come from the solution or from the
replacement. -/
private theorem MSolution.mem_vars_subst {id j : Nat} {sol x : MSolution}
    (member : j ∈ (x.subst (substSol id sol)).vars) :
    j ∈ x.vars ∨ (id ∈ x.vars ∧ j ∈ sol.vars) := by
  obtain ⟨s, h⟩ := MSolution.mem_vars_iff.mp member
  rcases (MSolution.mem_varsAt_subst id j sol s x).mp h with ⟨old, _⟩ | ⟨occurs, new⟩
  · exact Or.inl (MSolution.mem_vars_of_mem_varsAt old)
  · exact Or.inr ⟨MSolution.mem_vars_of_mem_varsAt occurs,
      MSolution.mem_vars_of_mem_varsAt new⟩

/-! ## Substitution preserves well-formedness -/

private theorem MSolution.subst_wf {id level : Nat} {sol x : MSolution}
    (wf : x.WF level) (replacementWf : sol.WF level) :
    (x.subst (substSol id sol)).WF level := by
  have onType : ∀ v, ((substSol id sol).var v).Scoped level 0 0 0 := by
    intro v
    cases sol with
    | type ty =>
        by_cases h : v = id
        · simpa [substSol, substVarSubst, Ty.Subst.ofVars, h] using replacementWf
        · simp [substSol, substVarSubst, Ty.Subst.ofVars, h, Ty.Scoped]
    | effect _ | mode _ =>
        simp [substSol, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars, Ty.Scoped]
  have onEff : ∀ v, ((substSol id sol).effVar v).Scoped level 0 0 0 := by
    intro v
    cases sol with
    | effect e =>
        by_cases h : v = id
        · simpa [substSol, substEffVarSubst, Ty.Subst.ofVars, h] using replacementWf
        · simp [substSol, substEffVarSubst, Ty.Subst.ofVars, h, Eff.Scoped]
    | type _ | mode _ =>
        simp [substSol, substVarSubst, substModeVarSubst, Ty.Subst.ofVars, Eff.Scoped]
  have onMode : ∀ v, ((substSol id sol).modeVar v).Scoped level 0 := by
    intro v
    cases sol with
    | mode m =>
        by_cases h : v = id
        · simpa [substSol, substModeVarSubst, Ty.Subst.ofVars, h] using replacementWf
        · simp [substSol, substModeVarSubst, Ty.Subst.ofVars, h, Mode.Scoped]
    | type _ | effect _ =>
        simp [substSol, substVarSubst, substEffVarSubst, Ty.Subst.ofVars, Mode.Scoped]
  have shape : substSol id sol =
      .ofVars (substSol id sol).var (substSol id sol).effVar (substSol id sol).modeVar := by
    cases sol <;> rfl
  cases x with
  | type ty =>
      change (ty.subst (substSol id sol)).Scoped level 0 0 0
      rw [shape]
      exact Ty.scoped_bind wf (fun v _ => onType v) (fun v _ => onEff v) (fun v _ => onMode v)
  | effect e =>
      change (e.subst (substSol id sol)).Scoped level 0 0 0
      rw [shape]
      exact Ty.Eff.scoped_bind wf (fun v _ => onType v) (fun v _ => onEff v) (fun v _ => onMode v)
  | mode m =>
      change (m.subst (substSol id sol)).Scoped level 0
      rw [shape]
      exact Ty.Mode.scoped_bind wf (fun v _ => onMode v)

private theorem MSolution.WF.mono' {sol : MSolution} {a b : Nat} (h : sol.WF a) (le : a ≤ b) :
    sol.WF b := by
  cases sol with
  | type ty => exact Ty.Scoped.mono h le (le_refl 0) (le_refl 0) (le_refl 0)
  | effect e => exact Ty.Eff.Scoped.mono h le (le_refl 0) (le_refl 0) (le_refl 0)
  | mode m => exact Ty.Mode.Scoped.mono h le (le_refl 0)

private theorem MSolution.subst_eq_self_of_not_mem {id : Nat} {sol x : MSolution}
    (absent : id ∉ x.vars) : x.subst (substSol id sol) = x := by
  have onType : ∀ v ∈ x.varsAt .type, (substSol id sol).var v = .var v := by
    intro v hv
    have different : v ≠ id := fun same =>
      absent (same ▸ MSolution.mem_vars_of_mem_varsAt hv)
    cases sol <;>
      simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
        different]
  have onEff : ∀ v ∈ x.varsAt .effect, (substSol id sol).effVar v = .var v := by
    intro v hv
    have different : v ≠ id := fun same =>
      absent (same ▸ MSolution.mem_vars_of_mem_varsAt hv)
    cases sol <;>
      simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
        different]
  have onMode : ∀ v ∈ x.varsAt .mode, (substSol id sol).modeVar v = .var v := by
    intro v hv
    have different : v ≠ id := fun same =>
      absent (same ▸ MSolution.mem_vars_of_mem_varsAt hv)
    cases sol <;>
      simp [substSol, substVarSubst, substEffVarSubst, substModeVarSubst, Ty.Subst.ofVars,
        different]
  have shape : substSol id sol =
      .ofVars (substSol id sol).var (substSol id sol).effVar (substSol id sol).modeVar := by
    cases sol <;> rfl
  rw [shape]
  cases x with
  | type ty =>
      change MSolution.type (ty.bind _ _ _) = .type ty
      congr 1
      exact (Ty.bind_congr (f' := .var) (g' := .var) (h' := .var) onType onEff onMode).trans
        (Ty.bind_var ty)
  | effect e =>
      change MSolution.effect (e.bind _ _ _) = .effect e
      congr 1
      exact (Ty.Eff.bind_congr (f' := .var) (g' := .var) (h' := .var) onType onEff onMode).trans
        (Ty.Eff.subst_id e)
  | mode m =>
      change MSolution.mode (m.bind _ _ _) = .mode m
      congr 1
      refine (Ty.Mode.bind_congr (f' := .var) (g' := .var) (h' := .var) onMode).trans ?_
      exact Ty.Mode.subst_id m

/-! ## Structural properties of `solveWith` -/

private theorem MStore.solveWith_getElem? (store : MStore) (id : Nat) (solution : MSolution)
    (σ : Ty.Subst Nat Nat) (vars : List Nat) (j : Nat) :
    (store.solveWith id solution σ vars)[j]? =
      (store[j]?).map (fun entry =>
        if j = id then { entry with solution := some solution }
        else
          { sort := entry.sort,
            level := if j ∈ vars then min entry.level (store.levelOf id) else entry.level,
            solution := entry.solution.map (·.subst σ) }) := by
  simp only [MStore.solveWith, List.getElem?_mapIdx]

private theorem MStore.solveWith_length (store : MStore) (id : Nat) (solution : MSolution)
    (σ : Ty.Subst Nat Nat) (vars : List Nat) :
    (store.solveWith id solution σ vars).length = store.length := by
  simp [MStore.solveWith]

private theorem MStore.levelOf_solveWith (store : MStore) (id j : Nat) (solution : MSolution)
    (σ : Ty.Subst Nat Nat) (vars : List Nat) :
    (store.solveWith id solution σ vars).levelOf j =
      if j = id then store.levelOf id
      else if j ∈ vars then min (store.levelOf j) (store.levelOf id)
      else store.levelOf j := by
  by_cases same : j = id
  · subst same
    cases h : store[j]? <;> simp [MStore.levelOf, MStore.solveWith_getElem?, h]
  · cases hj : store[j]? <;> cases hid : store[id]? <;>
      simp [MStore.levelOf, MStore.solveWith_getElem?, same, hj, hid]

private theorem MStore.levelOf_solveWith_le (store : MStore) (id j : Nat) (solution : MSolution)
    (σ : Ty.Subst Nat Nat) (vars : List Nat) :
    (store.solveWith id solution σ vars).levelOf j ≤ store.levelOf j := by
  rw [MStore.levelOf_solveWith]
  by_cases same : j = id
  · simp [same]
  · by_cases mem : j ∈ vars
    · simp only [same, mem, if_true, if_false]
      exact Nat.min_le_left _ _
    · simp [same, mem]

private theorem MStore.unsolved_solveWith_lt (store : MStore) (id : Nat) (solution : MSolution)
    (σ : Ty.Subst Nat Nat) (vars : List Nat)
    {e : MEntry} (entry : store[id]? = some e) (hsol : e.solution = none) :
    (store.solveWith id solution σ vars).unsolved < store.unsolved := by
  have bound : id < store.length := by
    by_contra h
    rw [List.getElem?_eq_none_iff.mpr (by omega)] at entry
    exact nomatch entry
  have hidmap : id < (store.map (fun e : MEntry => e.solution.isNone)).length := by
    simpa using bound
  have hval : (store.map (fun e => e.solution.isNone))[id] = true := by
    have h : (store.map (fun e => e.solution.isNone))[id]? = some true := by
      rw [List.getElem?_map, entry]
      simp [hsol]
    rw [List.getElem?_eq_getElem hidmap] at h
    exact Option.some.inj h
  have hflags : (store.solveWith id solution σ vars).map (fun e => e.solution.isNone) =
      (store.map (fun e => e.solution.isNone)).set id false := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map, MStore.solveWith_getElem?]
    by_cases same : j = id
    · subst same
      rw [List.getElem?_set_self (by simpa using bound)]
      cases h : store[j]? with
      | none => rw [h] at entry; exact nomatch entry
      | some e' => simp
    · rw [List.getElem?_set_ne (Ne.symm same), List.getElem?_map]
      cases h : store[j]? <;> simp [same]
  have hcount := List.countP_set (p := fun b : Bool => b)
    (l := store.map (fun e => e.solution.isNone)) (i := id) (a := false) hidmap
  have hcount' : ((store.map (fun e => e.solution.isNone)).set id false).countP
      (fun b : Bool => b) =
      (store.map (fun e => e.solution.isNone)).countP (fun b : Bool => b) - 1 := by
    rw [hcount, hval]
    simp
  have hpos : 0 < (store.map (fun e => e.solution.isNone)).countP (fun b : Bool => b) := by
    rw [List.countP_pos_iff]
    exact ⟨true, by
      rw [List.mem_map]
      exact ⟨e, List.mem_of_getElem? entry, by simp [hsol]⟩, rfl⟩
  have lhsEq : (store.solveWith id solution σ vars).countP (fun e => e.solution.isNone) =
      ((store.solveWith id solution σ vars).map (fun e => e.solution.isNone)).countP
        (fun b : Bool => b) := by
    rw [List.countP_map]
    rfl
  have storeEq : (store.map (fun e => e.solution.isNone)).countP (fun b : Bool => b) =
      store.countP (fun e => e.solution.isNone) := by
    rw [List.countP_map]
    rfl
  unfold MStore.unsolved
  rw [lhsEq, hflags, hcount', ← storeEq]
  omega

/-! ## Binding a metavariable -/

private theorem MStore.sortOf_solveSol (store : MStore) (id : Nat) (sol : MSolution) (j : Nat) :
    (store.solveSol id sol).sortOf j = store.sortOf j := by
  unfold MStore.sortOf MStore.solveSol
  rw [MStore.solveWith_getElem?]
  cases h : store[j]? with
  | none => simp
  | some val => simp only [Option.map_some]; split <;> rfl

private theorem MStore.solveSol_length (store : MStore) (id : Nat) (sol : MSolution) :
    (store.solveSol id sol).length = store.length :=
  MStore.solveWith_length _ _ _ _ _

private theorem MStore.lookupSol_solveSol_of_ne (store : MStore) (id j : Nat) (sol : MSolution)
    (different : j ≠ id) :
    (store.solveSol id sol).lookupSol j =
      (store.lookupSol j).map (·.subst (substSol id sol)) := by
  unfold MStore.lookupSol MStore.solveSol
  rw [MStore.solveWith_getElem?]
  cases h : store[j]? <;> simp [different]

private theorem MStore.lookupSol_solveSol_self (store : MStore) (id : Nat) (sol : MSolution)
    {e : MEntry} (entry : store[id]? = some e) :
    (store.solveSol id sol).lookupSol id = some sol := by
  unfold MStore.lookupSol MStore.solveSol
  rw [MStore.solveWith_getElem?]
  simp [entry]

private theorem MSolution.sort_subst (σ : Ty.Subst Nat Nat) (x : MSolution) :
    (x.subst σ).sort = x.sort := by
  cases x <;> rfl

private theorem MStore.lookupSol_eq_some_iff {store : MStore} {j : Nat} {x : MSolution} :
    store.lookupSol j = some x ↔ ∃ e, store[j]? = some e ∧ e.solution = some x := by
  unfold MStore.lookupSol
  cases store[j]? <;> simp

private theorem MStore.lookup_eq_some_iff {store : MStore} {j : Nat} {ty : InfTy} :
    store.lookup j = some ty ↔ store.lookupSol j = some (.type ty) := by
  unfold MStore.lookup MStore.lookupSol
  cases (store[j]?).bind (·.solution) with
  | none => simp
  | some x => cases x <;> simp

private theorem MStore.lookupEff_eq_some_iff {store : MStore} {j : Nat} {effect : InfEff} :
    store.lookupEff j = some effect ↔ store.lookupSol j = some (.effect effect) := by
  unfold MStore.lookupEff MStore.lookupSol
  cases (store[j]?).bind (·.solution) with
  | none => simp
  | some x => cases x <;> simp

private theorem MStore.lookupMode_eq_some_iff {store : MStore} {j : Nat} {mode : InfMode} :
    store.lookupMode j = some mode ↔ store.lookupSol j = some (.mode mode) := by
  unfold MStore.lookupMode MStore.lookupSol
  cases (store[j]?).bind (·.solution) with
  | none => simp
  | some x => cases x <;> simp

private theorem MStore.free_iff {store : MStore} {s : MSort} {j : Nat} :
    store.Free s j ↔ ∀ x, store.lookupSol j = some x → x.sort ≠ s := by
  cases s <;>
    simp only [MStore.Free, MStore.lookup, MStore.lookupEff, MStore.lookupMode,
      MStore.lookupSol] <;>
    cases (store[j]?).bind (·.solution) with
    | none => simp
    | some x => cases x <;> simp [MSolution.sort]

private theorem MStore.canBindSol_iff {store : MStore} {id : Nat} {sol : MSolution} :
    store.canBindSol id sol = true ↔
      ∃ entry, store[id]? = some entry ∧ entry.sort = sol.sort ∧ entry.solution = none ∧
        id ∉ sol.vars ∧ sol.WF entry.level := by
  cases sol <;>
    simp only [MStore.canBindSol, MStore.canBind, MStore.canBindEff, MStore.canBindMode,
      MSolution.sort, MSolution.vars, MSolution.WF] <;>
    cases store[id]? <;> simp [and_assoc]

private theorem MStore.unsolved_solveSol_lt {store : MStore} {id : Nat} {sol : MSolution}
    (guard : store.canBindSol id sol = true) :
    (store.solveSol id sol).unsolved < store.unsolved := by
  obtain ⟨entry, hentry, _, hsol, _, _⟩ := MStore.canBindSol_iff.mp guard
  exact MStore.unsolved_solveWith_lt store id _ _ _ hentry hsol

/-! ## Store invariants -/

private theorem MStore.safe_lookupSol_allocated {store : MStore} (safe : store.Safe) {j : Nat}
    {x : MSolution} (h : store.lookupSol j = some x) : x.Allocated store := by
  cases x with
  | type ty => exact safe.allocated j ty (MStore.lookup_eq_some_iff.mpr h)
  | effect e => exact safe.allocatedEff j e (MStore.lookupEff_eq_some_iff.mpr h)
  | mode m => exact safe.allocatedMode j m (MStore.lookupMode_eq_some_iff.mpr h)

private theorem MStore.safe_lookupSol_unsolved {store : MStore} (safe : store.Safe) {j : Nat}
    {x : MSolution} (h : store.lookupSol j = some x) : x.Unsolved store := by
  cases x with
  | type ty => exact safe.normalized j ty (MStore.lookup_eq_some_iff.mpr h)
  | effect e => exact safe.normalizedEff j e (MStore.lookupEff_eq_some_iff.mpr h)
  | mode m => exact safe.normalizedMode j m (MStore.lookupMode_eq_some_iff.mpr h)

private theorem MStore.safe_lookupSol_sorted {store : MStore} (safe : store.Safe) {j : Nat}
    {x : MSolution} (h : store.lookupSol j = some x) : x.WellSorted store := by
  obtain ⟨e, hget, hsol⟩ := MStore.lookupSol_eq_some_iff.mp h
  exact safe.solutionsSorted j e x hget hsol

private theorem MStore.safe_entry_sort {store : MStore} (safe : store.Safe) {j : Nat}
    {e : MEntry} {x : MSolution} (hget : store[j]? = some e) (hsol : e.solution = some x) :
    e.sort = x.sort := by
  rcases safe.sorted j e x hget hsol with ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ | ⟨h, _, rfl⟩ <;> exact h

private theorem MSolution.unsolved_iff {store : MStore} {x : MSolution} :
    x.Unsolved store ↔ ∀ s, ∀ j ∈ x.varsAt s, store.Free s j := by
  cases x with
  | type ty =>
      constructor
      · intro h s j member
        cases s
        exacts [h.1 j member, h.2.1 j member, h.2.2 j member]
      · exact fun h => ⟨h .type, h .effect, h .mode⟩
  | effect e =>
      constructor
      · intro h s j member
        cases s
        exacts [h.1 j member, h.2.1 j member, h.2.2 j member]
      · exact fun h => ⟨h .type, h .effect, h .mode⟩
  | mode m =>
      constructor
      · intro h s j member
        cases s
        · cases member
        · cases member
        · exact h j member
      · exact fun h => h .mode

private theorem MSolution.wellSorted_iff {store : MStore} {x : MSolution} :
    x.WellSorted store ↔ ∀ s, ∀ j ∈ x.varsAt s, store.sortOf j = some s := by
  cases x with
  | type ty =>
      constructor
      · intro h s j member
        cases s
        exacts [h.1 j member, h.2.1 j member, h.2.2 j member]
      · exact fun h => ⟨h .type, h .effect, h .mode⟩
  | effect e =>
      constructor
      · intro h s j member
        cases s
        exacts [h.1 j member, h.2.1 j member, h.2.2 j member]
      · exact fun h => ⟨h .type, h .effect, h .mode⟩
  | mode m =>
      constructor
      · intro h s j member
        cases s
        · cases member
        · cases member
        · exact h j member
      · exact fun h => h .mode

/-- A side of a constraint between resolved, allocated, well-sorted terms. -/
private structure MStore.Clean (store : MStore) (x : MSolution) : Prop where
  allocated : ∀ s, ∀ j ∈ x.varsAt s, j < store.length
  free : ∀ s, ∀ j ∈ x.varsAt s, store.Free s j
  sorted : ∀ s, ∀ j ∈ x.varsAt s, store.sortOf j = some s

private theorem MStore.Clean.sub {store : MStore} {x y : MSolution} (clean : store.Clean x)
    (sub : ∀ s, ∀ j ∈ y.varsAt s, j ∈ x.varsAt s) : store.Clean y :=
  ⟨fun s j h => clean.allocated s j (sub s j h), fun s j h => clean.free s j (sub s j h),
    fun s j h => clean.sorted s j (sub s j h)⟩

private theorem MStore.safe_lookupSol_clean {store : MStore} (safe : store.Safe) {j : Nat}
    {x : MSolution} (h : store.lookupSol j = some x) : store.Clean x :=
  ⟨fun _ k m => MStore.safe_lookupSol_allocated safe h k (MSolution.mem_vars_of_mem_varsAt m),
    MSolution.unsolved_iff.mp (MStore.safe_lookupSol_unsolved safe h),
    MSolution.wellSorted_iff.mp (MStore.safe_lookupSol_sorted safe h)⟩

private theorem MStore.Clean.subst {store : MStore} {id : Nat} {sol x : MSolution}
    (clean : store.Clean x) (cleanSol : store.Clean sol)
    (guard : store.canBindSol id sol = true) :
    (store.solveSol id sol).Clean (x.subst (substSol id sol)) := by
  obtain ⟨entry, hentry, _, _, occurs, _⟩ := MStore.canBindSol_iff.mp guard
  have origin : ∀ s, ∀ j ∈ (x.subst (substSol id sol)).varsAt s,
      (j ∈ x.varsAt s ∧ ¬(j = id ∧ s = sol.sort)) ∨ j ∈ sol.varsAt s :=
    fun s j h => ((MSolution.mem_varsAt_subst id j sol s x).mp h).imp_right And.right
  refine ⟨fun s j h => ?_, fun s j h => ?_, fun s j h => ?_⟩
  · rw [MStore.solveSol_length]
    rcases origin s j h with ⟨old, _⟩ | new
    · exact clean.allocated s j old
    · exact cleanSol.allocated s j new
  · rw [MStore.free_iff]
    intro y hy
    by_cases same : j = id
    · subst same
      rw [MStore.lookupSol_solveSol_self store j sol hentry] at hy
      obtain rfl := Option.some.inj hy
      rcases origin s j h with ⟨_, other⟩ | new
      · exact fun eq => other ⟨rfl, eq.symm⟩
      · exact absurd (MSolution.mem_vars_of_mem_varsAt new) occurs
    · rw [MStore.lookupSol_solveSol_of_ne store id j sol same, Option.map_eq_some_iff] at hy
      obtain ⟨previous, hprev, rfl⟩ := hy
      rw [MSolution.sort_subst]
      have free : store.Free s j := by
        rcases origin s j h with ⟨old, _⟩ | new
        · exact clean.free s j old
        · exact cleanSol.free s j new
      exact MStore.free_iff.mp free previous hprev
  · rw [MStore.sortOf_solveSol]
    rcases origin s j h with ⟨old, _⟩ | new
    · exact clean.sorted s j old
    · exact cleanSol.sorted s j new

private theorem MStore.solveSol_entry {store : MStore} {id j : Nat} {sol : MSolution}
    {entry entry' : MEntry} (hentry : store[id]? = some entry)
    (h : (store.solveSol id sol)[j]? = some entry') :
    (j = id ∧ entry' = { entry with solution := some sol }) ∨
      (j ≠ id ∧ ∃ old, store[j]? = some old ∧
        entry' = { sort := old.sort,
                   level := if j ∈ sol.vars then min old.level (store.levelOf id)
                     else old.level,
                   solution := old.solution.map (·.subst (substSol id sol)) }) := by
  unfold MStore.solveSol at h
  rw [MStore.solveWith_getElem?] at h
  by_cases same : j = id
  · subst same
    rw [hentry] at h
    exact Or.inl ⟨rfl, by simpa using h.symm⟩
  · cases hj : store[j]? with
    | none => rw [hj] at h; simp at h
    | some old =>
        rw [hj] at h
        simp only [Option.map_some, same, if_false] at h
        exact Or.inr ⟨same, old, rfl, (Option.some.inj h).symm⟩

private theorem MStore.solveSol_safe {store : MStore} {id : Nat} {sol : MSolution}
    (safe : store.Safe) (guard : store.canBindSol id sol = true) (clean : store.Clean sol) :
    (store.solveSol id sol).Safe := by
  obtain ⟨entry, hentry, hsort, hsolNone, occurs, hwf⟩ := MStore.canBindSol_iff.mp guard
  have hlevel : store.levelOf id = entry.level := by simp [MStore.levelOf, hentry]
  have solClean : (store.solveSol id sol).Clean sol := by
    have := MStore.Clean.subst clean clean guard
    rwa [MSolution.subst_eq_self_of_not_mem occurs] at this
  have solutions : ∀ (j : Nat) (entry' : MEntry) (x : MSolution),
      (store.solveSol id sol)[j]? = some entry' →
      entry'.solution = some x →
      (x.WF entry'.level ∧ x.LevelBounded (store.solveSol id sol) entry'.level) ∧
        entry'.sort = x.sort ∧ (store.solveSol id sol).Clean x := by
    intro j entry' x hEntry hSol
    have levelOf : ∀ m, (store.solveSol id sol).levelOf m =
        if m = id then store.levelOf id
        else if m ∈ sol.vars then min (store.levelOf m) (store.levelOf id)
        else store.levelOf m :=
      fun m => MStore.levelOf_solveWith _ _ _ _ _ _
    have lowered : ∀ m ∈ sol.vars,
        (store.solveSol id sol).levelOf m ≤ store.levelOf id := by
      intro m hm
      have different : m ≠ id := fun same => occurs (same ▸ hm)
      rw [levelOf]
      simp only [different, if_false, hm, if_true]
      exact Nat.min_le_right _ _
    rcases MStore.solveSol_entry hentry hEntry with ⟨same, rfl⟩ | ⟨different, old, hj, rfl⟩
    · obtain rfl := Option.some.inj hSol
      refine ⟨⟨hwf, ?_⟩, hsort, solClean⟩
      have : ∀ m ∈ sol.vars, (store.solveSol id sol).levelOf m ≤ entry.level :=
        fun m hm => hlevel ▸ lowered m hm
      cases sol <;> exact this
    · cases hsold : old.solution with
      | none => simp [hsold] at hSol
      | some previous =>
          simp only [hsold, Option.map_some] at hSol
          obtain rfl := Option.some.inj hSol
          have prevLookup : store.lookupSol j = some previous :=
            MStore.lookupSol_eq_some_iff.mpr ⟨old, hj, hsold⟩
          have prevSort : old.sort = previous.sort := MStore.safe_entry_sort safe hj hsold
          have absent : j ∉ sol.vars := by
            intro member
            obtain ⟨s, m⟩ := MSolution.mem_vars_iff.mp member
            have sortS := clean.sorted s j m
            have : old.sort = s := by simpa [MStore.sortOf, hj] using sortS
            exact MStore.free_iff.mp (clean.free s j m) previous prevLookup
              (prevSort ▸ this)
          have prev := safe.leveled j old previous hj hsold
          have prevBounded : ∀ m ∈ previous.vars, store.levelOf m ≤ old.level := by
            have := prev.2
            cases previous <;> exact this
          simp only [absent, if_false]
          refine ⟨?_, by rw [MSolution.sort_subst]; exact prevSort,
            MStore.Clean.subst (MStore.safe_lookupSol_clean safe prevLookup) clean guard⟩
          have bounded : ∀ m ∈ (previous.subst (substSol id sol)).vars,
              (store.solveSol id sol).levelOf m ≤ old.level := by
            intro m hm
            rcases MSolution.mem_vars_subst hm with inPrev | ⟨idMem, inSol⟩
            · exact le_trans (MStore.levelOf_solveWith_le _ _ _ _ _ _) (prevBounded m inPrev)
            · exact le_trans (lowered m inSol) (prevBounded id idMem)
          have wf : (previous.subst (substSol id sol)).WF old.level := by
            by_cases occurs' : id ∈ previous.vars
            · have le : entry.level ≤ old.level := hlevel ▸ prevBounded id occurs'
              exact MSolution.subst_wf prev.1 (MSolution.WF.mono' hwf le)
            · rw [MSolution.subst_eq_self_of_not_mem occurs']
              exact prev.1
          refine ⟨wf, ?_⟩
          generalize previous.subst (substSol id sol) = y at bounded
          cases y <;> exact bounded
  have of : ∀ j x, (store.solveSol id sol).lookupSol j = some x →
      (store.solveSol id sol).Clean x := by
    intro j x h
    obtain ⟨e, hget, hsol⟩ := MStore.lookupSol_eq_some_iff.mp h
    exact (solutions j e x hget hsol).2.2
  have allocated : ∀ j x, (store.solveSol id sol).lookupSol j = some x →
      x.Allocated (store.solveSol id sol) := by
    intro j x h k hk
    obtain ⟨s, m⟩ := MSolution.mem_vars_iff.mp hk
    exact (of j x h).allocated s k m
  have normalized : ∀ j x, (store.solveSol id sol).lookupSol j = some x →
      x.Unsolved (store.solveSol id sol) :=
    fun j x h => MSolution.unsolved_iff.mpr (of j x h).free
  refine ⟨fun j e x hget hsol => (solutions j e x hget hsol).1,
    fun j ty h => allocated j (.type ty) (MStore.lookup_eq_some_iff.mp h),
    fun j e h => allocated j (.effect e) (MStore.lookupEff_eq_some_iff.mp h),
    fun j m h => allocated j (.mode m) (MStore.lookupMode_eq_some_iff.mp h),
    fun j ty h => normalized j (.type ty) (MStore.lookup_eq_some_iff.mp h),
    fun j e h => normalized j (.effect e) (MStore.lookupEff_eq_some_iff.mp h),
    fun j m h => normalized j (.mode m) (MStore.lookupMode_eq_some_iff.mp h),
    ?_, fun j e x hget hsol =>
      MSolution.wellSorted_iff.mpr (solutions j e x hget hsol).2.2.sorted⟩
  intro j e x hget hsol
  have sorted := (solutions j e x hget hsol).2.1
  cases x with
  | type ty => exact Or.inl ⟨sorted, ty, rfl⟩
  | effect eff => exact Or.inr (Or.inl ⟨sorted, eff, rfl⟩)
  | mode m => exact Or.inr (Or.inr ⟨sorted, m, rfl⟩)

/-! ## Constraints -/

private def Constraint.lhs : Constraint → MSolution
  | .type left _ => .type left
  | .effect left _ => .effect left
  | .mode left _ => .mode left

private def Constraint.rhs : Constraint → MSolution
  | .type _ right => .type right
  | .effect _ right => .effect right
  | .mode _ right => .mode right

private def Constraint.Realized (valuation : Valuation) (c : Constraint) : Prop :=
  c.lhs.realize valuation = c.rhs.realize valuation

/-- Both sides are resolved, allocated and well-sorted. -/
private def Constraint.Clean (store : MStore) (c : Constraint) : Prop :=
  store.Clean c.lhs ∧ store.Clean c.rhs

/-- The metavariable `?id`, as a solution of sort `s`. -/
private def MSolution.var : MSort → Nat → MSolution
  | .type, id => .type (.var id)
  | .effect, id => .effect (.var id)
  | .mode, id => .mode (.var id)

/-- `c` equates `?id` and `sol`, in either order. -/
private def Binds (c : Constraint) (id : Nat) (sol : MSolution) : Prop :=
  (c.lhs = .var sol.sort id ∧ c.rhs = sol) ∨ (c.lhs = sol ∧ c.rhs = .var sol.sort id)

/-- A step of the unifier that binds nothing: `c` is replaced by `parts`. -/
private inductive Decompose : Constraint → List Constraint → Prop
  | equal (c : Constraint) (same : c.lhs = c.rhs) : Decompose c []
  | arrow (ld rd : InfTy) (lm rm : InfMode) (le re : InfEff) (lc rc : InfTy) :
      Decompose (.type (.arrow ld lm le lc) (.arrow rd rm re rc))
        [.type ld rd, .mode lm rm, .effect le re, .type lc rc]
  | app (lf la rf ra : InfTy) :
      Decompose (.type (.app lf la) (.app rf ra)) [.type lf rf, .type la ra]
  | reads (lv rv : InfTy) : Decompose (.effect (.reads lv) (.reads rv)) [.type lv rv]

private theorem Ty.size_pos {V : Type} (ty : Ty V) : 0 < ty.size := by
  cases ty <;> simp [Ty.size]

private theorem Eff.size_pos {V : Type} (effect : Eff V) : 0 < effect.size := by
  cases effect <;> simp [Eff.size]

private theorem Constraints.size_cons (constraint : Constraint) (rest : List Constraint) :
    Constraints.size (constraint :: rest) =
      constraint.size + Constraints.size rest := by
  simp [Constraints.size]

private theorem Constraints.size_append (first second : List Constraint) :
    Constraints.size (first ++ second) = Constraints.size first + Constraints.size second := by
  simp [Constraints.size]

private theorem Constraint.size_pos (c : Constraint) : 0 < c.size := by
  cases c with
  | type left right => have := Ty.size_pos left; simp only [Constraint.size]; omega
  | effect left right => have := Eff.size_pos left; simp only [Constraint.size]; omega
  | mode _ _ => simp [Constraint.size]

private theorem Decompose.size_lt {c : Constraint} {parts : List Constraint}
    (step : Decompose c parts) : Constraints.size parts < c.size := by
  cases step with
  | equal => simpa [Constraints.size] using Constraint.size_pos c
  | arrow | app | reads =>
      simp [Constraints.size, Constraint.size, Ty.size, Eff.size]; omega

private theorem Decompose.realized {c : Constraint} {parts : List Constraint}
    (step : Decompose c parts) (valuation : Valuation) :
    (∀ p ∈ parts, p.Realized valuation) ↔ c.Realized valuation := by
  cases step with
  | equal _ same => simp [Constraint.Realized, same]
  | arrow | app | reads =>
      simp [Constraint.Realized, Constraint.lhs, Constraint.rhs, MSolution.realize,
        Ty.realize_arrow, Ty.realize_app, Eff.realize_reads, and_assoc]

private theorem MSolution.varsAt_arrow (s : MSort) (d : InfTy) (m : InfMode) (e : InfEff)
    (c : InfTy) :
    (MSolution.type (.arrow d m e c)).varsAt s =
      (MSolution.type d).varsAt s ++ (MSolution.mode m).varsAt s ++
        (MSolution.effect e).varsAt s ++ (MSolution.type c).varsAt s := by
  cases s <;> simp [MSolution.varsAt, Ty.typeVars, Ty.effectVars, Ty.modeVars]

private theorem MSolution.varsAt_app (s : MSort) (f a : InfTy) :
    (MSolution.type (.app f a)).varsAt s =
      (MSolution.type f).varsAt s ++ (MSolution.type a).varsAt s := by
  cases s <;> simp [MSolution.varsAt, Ty.typeVars, Ty.effectVars, Ty.modeVars]

private theorem MSolution.varsAt_reads (s : MSort) (v : InfTy) :
    (MSolution.effect (.reads v)).varsAt s = (MSolution.type v).varsAt s := by
  cases s <;> simp [MSolution.varsAt, Eff.typeVars, Eff.effectVars, Eff.modeVars]

private theorem Decompose.clean {store : MStore} {c : Constraint} {parts : List Constraint}
    (step : Decompose c parts) (clean : c.Clean store) : ∀ p ∈ parts, p.Clean store := by
  cases step with
  | equal => simp
  | arrow ld rd lm rm le re lc rc =>
      obtain ⟨left, right⟩ := clean
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact ⟨left.sub (fun s j h => by
            simp only [Constraint.lhs] at h ⊢
            simp [MSolution.varsAt_arrow, h]),
          right.sub (fun s j h => by
            simp only [Constraint.rhs] at h ⊢
            simp [MSolution.varsAt_arrow, h])⟩
  | app lf la rf ra =>
      obtain ⟨left, right⟩ := clean
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact ⟨left.sub (fun s j h => by
            simp only [Constraint.lhs] at h ⊢
            simp [MSolution.varsAt_app, h]),
          right.sub (fun s j h => by
            simp only [Constraint.rhs] at h ⊢
            simp [MSolution.varsAt_app, h])⟩
  | reads lv rv =>
      obtain ⟨left, right⟩ := clean
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨left.sub (fun s j h => by
          simp only [Constraint.lhs] at h ⊢
          simp [MSolution.varsAt_reads, h]),
        right.sub (fun s j h => by
          simp only [Constraint.rhs] at h ⊢
          simp [MSolution.varsAt_reads, h])⟩

private theorem Binds.clean {store : MStore} {c : Constraint} {id : Nat} {sol : MSolution}
    (binds : Binds c id sol) (clean : c.Clean store) : store.Clean sol := by
  rcases binds with ⟨_, rfl⟩ | ⟨rfl, _⟩
  exacts [clean.2, clean.1]

private theorem Constraint.Clean.subst {store : MStore} {id : Nat} {sol : MSolution}
    {c : Constraint} (clean : c.Clean store) (cleanSol : store.Clean sol)
    (guard : store.canBindSol id sol = true) :
    (c.subst (substSol id sol)).Clean (store.solveSol id sol) := by
  have sides : (c.subst (substSol id sol)).lhs = c.lhs.subst (substSol id sol) ∧
      (c.subst (substSol id sol)).rhs = c.rhs.subst (substSol id sol) := by
    cases c <;> exact ⟨rfl, rfl⟩
  unfold Constraint.Clean
  rw [sides.1, sides.2]
  exact ⟨MStore.Clean.subst clean.1 cleanSol guard, MStore.Clean.subst clean.2 cleanSol guard⟩

private theorem cleanRest_subst {store : MStore} {id : Nat} {sol : MSolution}
    {rest : List Constraint} (clean : ∀ c ∈ rest, c.Clean store) (cleanSol : store.Clean sol)
    (guard : store.canBindSol id sol = true) :
    ∀ c ∈ rest.map (·.subst (substSol id sol)), c.Clean (store.solveSol id sol) :=
  List.forall_mem_map.mpr fun c h => (clean c h).subst cleanSol guard

/-! ## Phase equations -/

private theorem unifyPhase_cons_type_eq (store : MStore) (fuel : Nat)
    (left right : InfTy) (rest : List Constraint) :
    unifyPhase store (fuel + 1) (.type left right :: rest) =
      if left = right then unifyPhase store fuel rest
      else
        match left, right with
        | .var id, ty | ty, .var id =>
            if store.canBind id ty then
              (UnifyPhase.bound (store.solve id ty)
                (rest.map (·.subst (substVarSubst id ty))) : UnifyPhase)
            else .failed (MStore.bindError id ty)
        | .arrow leftDomain leftMode leftEffect leftCodomain,
          .arrow rightDomain rightMode rightEffect rightCodomain =>
            unifyPhase store fuel
              (.type leftDomain rightDomain :: .mode leftMode rightMode ::
                .effect leftEffect rightEffect :: .type leftCodomain rightCodomain :: rest)
        | .app leftFunction leftArgument, .app rightFunction rightArgument =>
            unifyPhase store fuel
              (.type leftFunction rightFunction :: .type leftArgument rightArgument :: rest)
        | _, _ => .failed (.clash left right) := rfl

private theorem unifyPhase_cons_effect_eq (store : MStore) (fuel : Nat)
    (left right : InfEff) (rest : List Constraint) :
    unifyPhase store (fuel + 1) (.effect left right :: rest) =
      if left = right then unifyPhase store fuel rest
      else
        match left, right with
        | .var id, effect | effect, .var id =>
            if store.canBindEff id effect then
              (UnifyPhase.bound (store.solveEff id effect)
                (rest.map (·.subst (substEffVarSubst id effect))) : UnifyPhase)
            else .failed (MStore.bindEffError id effect)
        | .reads leftVersion, .reads rightVersion =>
            unifyPhase store fuel (.type leftVersion rightVersion :: rest)
        | _, _ => .failed (.effectClash left right) := rfl

private theorem unifyPhase_cons_mode_eq (store : MStore) (fuel : Nat)
    (left right : InfMode) (rest : List Constraint) :
    unifyPhase store (fuel + 1) (.mode left right :: rest) =
      if left = right then unifyPhase store fuel rest
      else
        match left, right with
        | .var id, mode | mode, .var id =>
            if store.canBindMode id mode then
              (UnifyPhase.bound (store.solveMode id mode)
                (rest.map (·.subst (substModeVarSubst id mode))) : UnifyPhase)
            else if mode.WF (store.levelOf id) then .failed (.modeClash left right)
            else .failed (.modeEscape id mode)
        | _, _ => .failed (.modeClash left right) := rfl

private theorem bind_branch {store : MStore} {id : Nat} {sol : MSolution}
    {rest : List Constraint} {other out : UnifyPhase} (bad : other ≠ out)
    (run : (if store.canBindSol id sol = true then
        UnifyPhase.bound (store.solveSol id sol) (rest.map (·.subst (substSol id sol)))
      else other) = out) :
    store.canBindSol id sol = true ∧
      out = .bound (store.solveSol id sol) (rest.map (·.subst (substSol id sol))) := by
  by_cases h : store.canBindSol id sol = true
  · rw [if_pos h] at run
    exact ⟨h, run.symm⟩
  · rw [if_neg h] at run
    exact absurd run bad

/-- What a successful step on the first constraint does. -/
private theorem unifyPhase_step {store : MStore} {fuel : Nat} {c : Constraint}
    {rest : List Constraint} {out : UnifyPhase}
    (run : unifyPhase store (fuel + 1) (c :: rest) = out) (ok : ∀ e, out ≠ .failed e) :
    (∃ parts, Decompose c parts ∧ unifyPhase store fuel (parts ++ rest) = out) ∨
    (∃ id sol, Binds c id sol ∧ store.canBindSol id sol = true ∧
      out = .bound (store.solveSol id sol) (rest.map (·.subst (substSol id sol)))) := by
  have bad : ∀ e, UnifyPhase.failed e ≠ out := fun e h => ok e h.symm
  have left : ∀ (c : Constraint) (id : Nat) (sol : MSolution),
      c.lhs = .var sol.sort id → c.rhs = sol → ∀ other : UnifyPhase, other ≠ out →
      (if store.canBindSol id sol = true then
        UnifyPhase.bound (store.solveSol id sol) (rest.map (·.subst (substSol id sol)))
      else other) = out →
      (∃ id sol, Binds c id sol ∧ store.canBindSol id sol = true ∧
        out = .bound (store.solveSol id sol) (rest.map (·.subst (substSol id sol)))) := by
    intro c id sol hl hr other hother h
    exact ⟨id, sol, Or.inl ⟨hl, hr⟩, bind_branch hother h⟩
  have right : ∀ (c : Constraint) (id : Nat) (sol : MSolution),
      c.lhs = sol → c.rhs = .var sol.sort id → ∀ other : UnifyPhase, other ≠ out →
      (if store.canBindSol id sol = true then
        UnifyPhase.bound (store.solveSol id sol) (rest.map (·.subst (substSol id sol)))
      else other) = out →
      (∃ id sol, Binds c id sol ∧ store.canBindSol id sol = true ∧
        out = .bound (store.solveSol id sol) (rest.map (·.subst (substSol id sol)))) := by
    intro c id sol hl hr other hother h
    exact ⟨id, sol, Or.inr ⟨hl, hr⟩, bind_branch hother h⟩
  cases c with
  | type l r =>
      rw [unifyPhase_cons_type_eq] at run
      by_cases equal : l = r
      · rw [if_pos equal] at run
        exact Or.inl ⟨[], .equal _ (by simp [Constraint.lhs, Constraint.rhs, equal]), run⟩
      · rw [if_neg equal] at run
        cases l <;> cases r <;> simp only [] at run
        all_goals first
          | exact Or.inr (left _ _ (.type _) rfl rfl _ (bad _) run)
          | exact Or.inr (right _ _ (.type _) rfl rfl _ (bad _) run)
          | exact Or.inl ⟨_, .arrow _ _ _ _ _ _ _ _, run⟩
          | exact Or.inl ⟨_, .app _ _ _ _, run⟩
          | exact absurd run (bad _)
  | effect l r =>
      rw [unifyPhase_cons_effect_eq] at run
      by_cases equal : l = r
      · rw [if_pos equal] at run
        exact Or.inl ⟨[], .equal _ (by simp [Constraint.lhs, Constraint.rhs, equal]), run⟩
      · rw [if_neg equal] at run
        cases l <;> cases r <;> simp only [] at run
        all_goals first
          | exact Or.inr (left _ _ (.effect _) rfl rfl _ (bad _) run)
          | exact Or.inr (right _ _ (.effect _) rfl rfl _ (bad _) run)
          | exact Or.inl ⟨_, .reads _ _, run⟩
          | exact absurd run (bad _)
  | mode l r =>
      rw [unifyPhase_cons_mode_eq] at run
      by_cases equal : l = r
      · rw [if_pos equal] at run
        exact Or.inl ⟨[], .equal _ (by simp [Constraint.lhs, Constraint.rhs, equal]), run⟩
      · rw [if_neg equal] at run
        cases l <;> cases r <;> simp only [] at run
        all_goals first
          | exact Or.inr (left _ _ (.mode _) rfl rfl _ (by split <;> exact bad _) run)
          | exact Or.inr (right _ _ (.mode _) rfl rfl _ (by split <;> exact bad _) run)
          | exact absurd run (bad _)

/-- Induction over a phase that ends without failing. -/
private theorem unifyPhase_induction {store : MStore} {out : UnifyPhase}
    (notFuel : out ≠ .outOfFuel) (ok : ∀ e, out ≠ .failed e) {P : List Constraint → Prop}
    (nil : out = .finished store → P [])
    (decompose : ∀ c parts rest, Decompose c parts → P (parts ++ rest) → P (c :: rest))
    (bind : ∀ c id sol rest, Binds c id sol → store.canBindSol id sol = true →
      out = .bound (store.solveSol id sol) (rest.map (·.subst (substSol id sol))) →
      P (c :: rest))
    {fuel : Nat} {constraints : List Constraint}
    (run : unifyPhase store fuel constraints = out) : P constraints := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil => exact nil (by simpa [unifyPhase] using run.symm)
      | cons c rest =>
          simp [unifyPhase] at run
          exact absurd run.symm notFuel
  | succ fuel ih =>
      cases constraints with
      | nil => exact nil (by simpa [unifyPhase] using run.symm)
      | cons c rest =>
          rcases unifyPhase_step run ok with
            ⟨parts, step, next⟩ | ⟨id, sol, binds, guard, result⟩
          · exact decompose c parts rest step (ih next)
          · exact bind c id sol rest binds guard result

theorem unifyPhase_ne_outOfFuel {store : MStore} {constraints : List Constraint}
    {fuel : Nat} (enough : Constraints.size constraints ≤ fuel) :
    unifyPhase store fuel constraints ≠ .outOfFuel := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil => simp [unifyPhase]
      | cons c rest =>
          have := Constraint.size_pos c
          rw [Constraints.size_cons] at enough
          omega
  | succ fuel ih =>
      cases constraints with
      | nil => simp [unifyPhase]
      | cons c rest =>
          intro run
          rcases unifyPhase_step run (fun e h => nomatch h) with
            ⟨parts, step, next⟩ | ⟨id, sol, _, _, result⟩
          · have := step.size_lt
            rw [Constraints.size_cons] at enough
            exact ih (by rw [Constraints.size_append]; omega) next
          · exact nomatch result

private theorem unifyPhase_finished_eq
    {store result : MStore} {fuel : Nat} {constraints : List Constraint}
    (run : unifyPhase store fuel constraints = .finished result) :
    result = store :=
  unifyPhase_induction (out := .finished result) (P := fun _ => result = store)
    (fun h => nomatch h) (fun _ h => nomatch h)
    (fun h => UnifyPhase.finished.inj h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => nomatch h) run

/-- The binding a phase ends on. -/
private theorem unifyPhase_bound_inv {store result : MStore} {fuel : Nat}
    {constraints rest : List Constraint}
    (run : unifyPhase store fuel constraints = .bound result rest) :
    ∃ id sol, store.canBindSol id sol = true ∧ result = store.solveSol id sol :=
  unifyPhase_induction
    (out := .bound result rest)
    (P := fun _ => ∃ id sol, store.canBindSol id sol = true ∧ result = store.solveSol id sol)
    (fun h => nomatch h) (fun _ h => nomatch h)
    (fun h => nomatch h) (fun _ _ _ _ h => h)
    (fun _ id sol _ _ guard h => ⟨id, sol, guard, (UnifyPhase.bound.inj h).1⟩) run

theorem unifyPhase_bound_unsolved_lt {store result : MStore}
    {constraints rest : List Constraint}
    (run : unifyPhase store fuel constraints = .bound result rest) :
    result.unsolved < store.unsolved := by
  obtain ⟨id, sol, guard, rfl⟩ := unifyPhase_bound_inv run
  exact MStore.unsolved_solveSol_lt guard

private theorem unifyPhase_bound_length
    {store result : MStore} {fuel : Nat}
    {constraints rest : List Constraint}
    (run : unifyPhase store fuel constraints = .bound result rest) :
    result.length = store.length := by
  obtain ⟨id, sol, _, rfl⟩ := unifyPhase_bound_inv run
  exact MStore.solveSol_length _ _ _

private theorem unifyPhase_bound_levelOf_le
    {store result : MStore} {fuel : Nat}
    {constraints rest : List Constraint}
    (run : unifyPhase store fuel constraints = .bound result rest) (id : Nat) :
    result.levelOf id ≤ store.levelOf id := by
  obtain ⟨target, sol, _, rfl⟩ := unifyPhase_bound_inv run
  exact MStore.levelOf_solveWith_le _ _ _ _ _ _

private theorem unifyLoop_succ (fuel : Nat) (store : MStore)
    (constraints : List Constraint) :
    unifyLoop (fuel + 1) store constraints =
      match unifyPhase store (Constraints.size constraints) constraints with
      | .finished result => .ok result
      | .bound result rest => unifyLoop fuel result rest
      | .failed error => .error error
      | .outOfFuel => .error .outOfFuel := rfl

private theorem unifyLoop_induction {P : MStore → List Constraint → MStore → Prop}
    (finished : ∀ {store : MStore} {constraints : List Constraint} {result : MStore},
      unifyPhase store (Constraints.size constraints) constraints = .finished result →
      P store constraints result)
    (bound : ∀ {store result : MStore} {constraints rest : List Constraint} {final : MStore},
      unifyPhase store (Constraints.size constraints) constraints = .bound result rest →
      P result rest final → P store constraints final)
    {fuel : Nat} {store : MStore} {constraints : List Constraint} {result : MStore}
    (run : unifyLoop fuel store constraints = .ok result) : P store constraints result := by
  induction fuel generalizing store constraints with
  | zero => simp [unifyLoop] at run
  | succ fuel ih =>
      rw [unifyLoop_succ] at run
      split at run
      · rename_i finishedRun
        injection run with resultEq
        subst resultEq
        exact finished finishedRun
      · rename_i boundRun
        exact bound boundRun (ih run)
      · exact nomatch run
      · exact nomatch run

private theorem unifyLoop_length
    {fuel : Nat} {store : MStore} {constraints : List Constraint}
    {result : MStore}
    (run : unifyLoop fuel store constraints = .ok result) :
    result.length = store.length :=
  unifyLoop_induction (P := fun store _ result => result.length = store.length)
    (finished := fun finishedRun => by rw [unifyPhase_finished_eq finishedRun])
    (bound := fun boundRun ih =>
      ih.trans (unifyPhase_bound_length boundRun)) run

theorem MStore.unify_length {store result : MStore} {left right : InfTy}
    (run : store.unify left right = .ok result) : result.length = store.length := by
  exact unifyLoop_length run

theorem MStore.unifyEff_length {store result : MStore} {left right : InfEff}
    (run : store.unifyEff left right = .ok result) : result.length = store.length := by
  exact unifyLoop_length run

theorem MStore.unifyMode_length {store result : MStore} {left right : InfMode}
    (run : store.unifyMode left right = .ok result) : result.length = store.length := by
  exact unifyLoop_length run

private theorem unifyLoop_levelOf_le
    {fuel : Nat} {store : MStore} {constraints : List Constraint}
    {result : MStore}
    (run : unifyLoop fuel store constraints = .ok result) (id : Nat) :
    result.levelOf id ≤ store.levelOf id :=
  unifyLoop_induction
    (P := fun store _ result => result.levelOf id ≤ store.levelOf id)
    (finished := fun finishedRun => by rw [unifyPhase_finished_eq finishedRun])
    (bound := fun boundRun ih =>
      le_trans ih (unifyPhase_bound_levelOf_le boundRun id)) run

theorem MStore.unify_levelOf_le {store result : MStore} {left right : InfTy}
    (run : store.unify left right = .ok result) (id : Nat) :
    result.levelOf id ≤ store.levelOf id :=
  unifyLoop_levelOf_le run id

theorem MStore.unifyEff_levelOf_le {store result : MStore} {left right : InfEff}
    (run : store.unifyEff left right = .ok result) (id : Nat) :
    result.levelOf id ≤ store.levelOf id :=
  unifyLoop_levelOf_le run id

theorem MStore.unifyMode_levelOf_le {store result : MStore} {left right : InfMode}
    (run : store.unifyMode left right = .ok result) (id : Nat) :
    result.levelOf id ≤ store.levelOf id :=
  unifyLoop_levelOf_le run id

private theorem unifyLoop_sortOf
    {fuel : Nat} {store : MStore} {constraints : List Constraint} {result : MStore}
    (run : unifyLoop fuel store constraints = .ok result) (id : Nat) :
    result.sortOf id = store.sortOf id :=
  unifyLoop_induction
    (P := fun store _ result => result.sortOf id = store.sortOf id)
    (finished := fun finishedRun => by rw [unifyPhase_finished_eq finishedRun])
    (bound := fun boundRun ih => by
      obtain ⟨target, sol, _, rfl⟩ := unifyPhase_bound_inv boundRun
      rw [ih, MStore.sortOf_solveSol]) run

theorem MStore.unify_sortOf {store result : MStore} {left right : InfTy}
    (run : store.unify left right = .ok result) (id : Nat) :
    result.sortOf id = store.sortOf id :=
  unifyLoop_sortOf run id

theorem MStore.unifyEff_sortOf {store result : MStore} {left right : InfEff}
    (run : store.unifyEff left right = .ok result) (id : Nat) :
    result.sortOf id = store.sortOf id :=
  unifyLoop_sortOf run id

theorem MStore.unifyMode_sortOf {store result : MStore} {left right : InfMode}
    (run : store.unifyMode left right = .ok result) (id : Nat) :
    result.sortOf id = store.sortOf id :=
  unifyLoop_sortOf run id

/-! ## Models -/

private theorem MStore.Models.lookupSol {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) {j : Nat} {x : MSolution}
    (h : store.lookupSol j = some x) : valuation j = x.realize valuation := by
  cases x with
  | type ty => exact models.equation j ty (MStore.lookup_eq_some_iff.mpr h)
  | effect e => exact models.equationEff j e (MStore.lookupEff_eq_some_iff.mpr h)
  | mode m => exact models.equationMode j m (MStore.lookupMode_eq_some_iff.mpr h)

private theorem MStore.models_of_lookupSol {store : MStore} {valuation : Valuation}
    (wf : ∀ (id : Nat) (entry : MEntry), store[id]? = some entry →
      (valuation id).WF entry.level)
    (sorted : ∀ (id : Nat) (entry : MEntry), store[id]? = some entry →
      entry.solution = none → (valuation id).HasSort entry.sort)
    (equation : ∀ j x, store.lookupSol j = some x → valuation j = x.realize valuation) :
    store.Models valuation :=
  ⟨wf, sorted, fun j ty h => equation j (.type ty) (MStore.lookup_eq_some_iff.mp h),
    fun j e h => equation j (.effect e) (MStore.lookupEff_eq_some_iff.mp h),
    fun j m h => equation j (.mode m) (MStore.lookupMode_eq_some_iff.mp h)⟩

/-- Substituting a solution that a valuation satisfies does not change what
anything means. -/
private theorem MSolution.realize_subst {valuation : Valuation} {id : Nat}
    {sol : MSolution} (agrees : valuation id = sol.realize valuation) (x : MSolution) :
    (x.subst (substSol id sol)).realize valuation = x.realize valuation := by
  let V : Ty.Subst Nat Empty := .ofVars valuation.ty valuation.eff valuation.mode
  have onType : ∀ v, ((substSol id sol).var v).subst V = V.var v := by
    intro v
    cases sol with
    | type ty =>
        by_cases h : v = id
        · subst h
          simpa [substSol, substVarSubst, Ty.Subst.ofVars, V, Valuation.ty, MSolution.realize,
            SSolution.tyOf, Ty.realize, Ty.bind] using (congrArg SSolution.tyOf agrees).symm
        · simp [substSol, substVarSubst, Ty.Subst.ofVars, h, Ty.subst]
    | effect _ | mode _ => rfl
  have onEff : ∀ v, ((substSol id sol).effVar v).subst V = V.effVar v := by
    intro v
    cases sol with
    | effect e =>
        by_cases h : v = id
        · subst h
          simpa [substSol, substEffVarSubst, Ty.Subst.ofVars, V, Valuation.eff, MSolution.realize,
            SSolution.effOf, Eff.realize, Eff.bind] using (congrArg SSolution.effOf agrees).symm
        · simp [substSol, substEffVarSubst, Ty.Subst.ofVars, h, Eff.subst]
    | type _ | mode _ => rfl
  have onMode : ∀ v, ((substSol id sol).modeVar v).subst V = V.modeVar v := by
    intro v
    cases sol with
    | mode m =>
        by_cases h : v = id
        · subst h
          simpa [substSol, substModeVarSubst, Ty.Subst.ofVars, V, Valuation.mode,
            MSolution.realize, SSolution.modeOf, Mode.realize, Mode.bind]
            using (congrArg SSolution.modeOf agrees).symm
        · simp [substSol, substModeVarSubst, Ty.Subst.ofVars, h, Mode.subst]
    | type _ | effect _ => rfl
  have onBound : (∀ i, ((substSol id sol).bvar i).subst V = V.bvar i) ∧
      (∀ l, ((substSol id sol).rigid l).subst V = V.rigid l) ∧
      (∀ i, ((substSol id sol).effBvar i).subst V = V.effBvar i) ∧
      (∀ l, ((substSol id sol).effRigid l).subst V = V.effRigid l) ∧
      (∀ i, ((substSol id sol).modeBvar i).subst V = V.modeBvar i) ∧
      (∀ l, ((substSol id sol).modeRigid l).subst V = V.modeRigid l) := by
    cases sol <;> exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  obtain ⟨b, r, eb, er, mb, mr⟩ := onBound
  cases x with
  | type ty =>
      change SSolution.type ((ty.subst (substSol id sol)).subst V) = .type (ty.subst V)
      rw [Ty.subst_subst]
      congr 1
      exact Ty.subst_ext b r (fun v _ => onType v) eb er (fun v _ => onEff v) mb mr
        (fun v _ => onMode v)
  | effect e =>
      change SSolution.effect ((e.subst (substSol id sol)).subst V) = .effect (e.subst V)
      rw [Ty.Eff.subst_subst]
      congr 1
      exact Ty.Eff.subst_ext b r (fun v _ => onType v) eb er (fun v _ => onEff v) mb mr
        (fun v _ => onMode v)
  | mode m =>
      change SSolution.mode ((m.subst (substSol id sol)).subst V) = .mode (m.subst V)
      rw [Ty.Mode.subst_subst]
      congr 1
      exact Ty.Mode.subst_ext mb mr (fun v _ => onMode v)

private theorem Constraint.realized_subst {valuation : Valuation} {id : Nat}
    {sol : MSolution} (agrees : valuation id = sol.realize valuation) (c : Constraint) :
    (c.subst (substSol id sol)).Realized valuation ↔ c.Realized valuation := by
  have sides : (c.subst (substSol id sol)).lhs = c.lhs.subst (substSol id sol) ∧
      (c.subst (substSol id sol)).rhs = c.rhs.subst (substSol id sol) := by
    cases c <;> exact ⟨rfl, rfl⟩
  unfold Constraint.Realized
  rw [sides.1, sides.2, MSolution.realize_subst agrees, MSolution.realize_subst agrees]

private theorem realizedRest_subst {valuation : Valuation} {id : Nat} {sol : MSolution}
    (agrees : valuation id = sol.realize valuation) (rest : List Constraint) :
    (∀ c ∈ rest.map (·.subst (substSol id sol)), c.Realized valuation) ↔
      ∀ c ∈ rest, c.Realized valuation := by
  simp only [List.forall_mem_map, Constraint.realized_subst agrees]

private theorem MStore.models_of_solveSol {store : MStore} {id : Nat} {sol : MSolution}
    {valuation : Valuation}
    (models : (store.solveSol id sol).Models valuation)
    (guard : store.canBindSol id sol = true)
    (agrees : valuation id = sol.realize valuation) :
    store.Models valuation := by
  obtain ⟨entry, hentry, hsort, hsolNone, _, _⟩ := MStore.canBindSol_iff.mp guard
  have resultGet : ∀ j old, store[j]? = some old →
      (store.solveSol id sol)[j]? =
        some (if j = id then { old with solution := some sol }
          else { sort := old.sort,
                 level := if j ∈ sol.vars then min old.level (store.levelOf id) else old.level,
                 solution := old.solution.map (·.subst (substSol id sol)) }) := by
    intro j old hj
    unfold MStore.solveSol
    rw [MStore.solveWith_getElem?, hj]
    simp
  refine MStore.models_of_lookupSol ?_ ?_ ?_
  · intro j old hj
    refine SSolution.WF.mono (models.wf j _ (resultGet j old hj)) ?_
    by_cases same : j = id
    · simp [same]
    · by_cases mem : j ∈ sol.vars
      · simp only [same, mem, if_true, if_false]
        exact Nat.min_le_left _ _
      · simp [same, mem]
  · intro j old hj hnone
    by_cases same : j = id
    · subst same
      rw [hentry] at hj
      obtain rfl := Option.some.inj hj
      rw [agrees, hsort]
      cases sol <;> exact ⟨_, rfl⟩
    · have := models.sorted j _ (resultGet j old hj) (by simp [same, hnone])
      simpa [same] using this
  · intro j x h
    by_cases same : j = id
    · subst same
      simp [MStore.lookupSol, hentry, hsolNone] at h
    · have solved := models.lookupSol (j := j) (x := x.subst (substSol id sol))
        (by rw [MStore.lookupSol_solveSol_of_ne store id j sol same, h]; rfl)
      rwa [MSolution.realize_subst agrees] at solved

/-- A metavariable of sort `s` is assigned a meaning of that sort by any
model. -/
private theorem valuation_has_sort {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (safe : store.Safe) {j : Nat} {s : MSort}
    (sort : store.sortOf j = some s) : (valuation j).HasSort s := by
  unfold MStore.sortOf at sort
  rw [Option.map_eq_some_iff] at sort
  obtain ⟨entry, hget, rfl⟩ := sort
  cases hsol : entry.solution with
  | none => exact models.sorted j entry hget hsol
  | some x =>
      rw [models.lookupSol (MStore.lookupSol_eq_some_iff.mpr ⟨entry, hget, hsol⟩),
        MStore.safe_entry_sort safe hget hsol]
      cases x <;> exact ⟨_, rfl⟩

/-- The meaning of a metavariable of a solution is well formed whenever the
meaning of the solution is. -/
private theorem MSolution.realize_wf_var {store : MStore} {valuation : Valuation}
    {sol : MSolution} {level j : Nat} (models : store.Models valuation) (safe : store.Safe)
    (sorted : ∀ s, ∀ k ∈ sol.varsAt s, store.sortOf k = some s)
    (wf : (sol.realize valuation).WF level) (member : j ∈ sol.vars) :
    (valuation j).WF level := by
  obtain ⟨s, inside⟩ := MSolution.mem_vars_iff.mp member
  have hasSort := valuation_has_sort models safe (sorted s j inside)
  cases s with
  | type =>
      obtain ⟨sem, hsem⟩ := hasSort
      have scoped' : (valuation.ty j).WF level := by
        cases sol with
        | type ty => exact (Ty.scoped_of_bind wf).2.1 j inside
        | effect e => exact (Ty.Eff.scoped_of_bind wf).2.1 j inside
        | mode m => cases inside
      rw [hsem]
      simpa [Valuation.ty, hsem, SSolution.tyOf, SSolution.WF] using scoped'
  | effect =>
      obtain ⟨sem, hsem⟩ := hasSort
      have scoped' : (valuation.eff j).WF level := by
        cases sol with
        | type ty => exact (Ty.scoped_of_bind wf).2.2.1 j inside
        | effect e => exact (Ty.Eff.scoped_of_bind wf).2.2.1 j inside
        | mode m => cases inside
      rw [hsem]
      simpa [Valuation.eff, hsem, SSolution.effOf, SSolution.WF] using scoped'
  | mode =>
      obtain ⟨sem, hsem⟩ := hasSort
      have scoped' : (valuation.mode j).Scoped level 0 := by
        cases sol with
        | type ty => exact (Ty.scoped_of_bind wf).2.2.2 j inside
        | effect e => exact (Ty.Eff.scoped_of_bind wf).2.2.2 j inside
        | mode m => exact (Ty.Mode.scoped_of_bind wf).2 j inside
      rw [hsem]
      simpa [Valuation.mode, hsem, SSolution.modeOf, SSolution.WF] using scoped'

/-- Solving a metavariable at a model of the store produces a model of the
solved store. -/
private theorem MStore.models_solveSol {store : MStore} {id : Nat} {sol : MSolution}
    {valuation : Valuation}
    (models : store.Models valuation) (safe : store.Safe)
    (sorted : ∀ s, ∀ k ∈ sol.varsAt s, store.sortOf k = some s)
    (guard : store.canBindSol id sol = true)
    (agrees : valuation id = sol.realize valuation) :
    (store.solveSol id sol).Models valuation := by
  obtain ⟨entry, hentry, _, _, _, _⟩ := MStore.canBindSol_iff.mp guard
  have hlevel : store.levelOf id = entry.level := by simp [MStore.levelOf, hentry]
  have wfRealize : (sol.realize valuation).WF (store.levelOf id) := by
    rw [hlevel, ← agrees]
    exact models.wf id entry hentry
  refine MStore.models_of_lookupSol ?_ ?_ ?_
  · intro j entry' h
    rcases MStore.solveSol_entry hentry h with ⟨same, rfl⟩ | ⟨different, old, hj, rfl⟩
    · subst same
      exact models.wf j entry hentry
    · by_cases mem : j ∈ sol.vars
      · simp only [mem, if_true]
        by_cases le : store.levelOf id ≤ old.level
        · rw [Nat.min_eq_right le]
          exact MSolution.realize_wf_var models safe sorted wfRealize mem
        · rw [Nat.min_eq_left (by omega)]
          exact models.wf j old hj
      · simp only [mem, if_false]
        exact models.wf j old hj
  · intro j entry' h hnone
    rcases MStore.solveSol_entry hentry h with ⟨_, rfl⟩ | ⟨_, old, hj, rfl⟩
    · exact nomatch hnone
    · exact models.sorted j old hj (by simpa using hnone)
  · intro j x h
    by_cases same : j = id
    · subst same
      rw [MStore.lookupSol_solveSol_self store j sol hentry] at h
      obtain rfl := Option.some.inj h
      exact agrees
    · rw [MStore.lookupSol_solveSol_of_ne store id j sol same, Option.map_eq_some_iff] at h
      obtain ⟨previous, hprev, rfl⟩ := h
      rw [MSolution.realize_subst agrees]
      exact models.lookupSol hprev

/-! ## Soundness -/

private theorem unifyPhase_sound_finished
    {store result : MStore} {fuel : Nat} {constraints : List Constraint}
    {valuation : Valuation}
    (run : unifyPhase store fuel constraints = .finished result)
    (models : result.Models valuation) :
    store.Models valuation ∧ ∀ c ∈ constraints, c.Realized valuation := by
  obtain rfl := unifyPhase_finished_eq run
  refine ⟨models, ?_⟩
  refine unifyPhase_induction (out := .finished result)
    (P := fun cs => ∀ c ∈ cs, c.Realized valuation)
    (fun h => nomatch h) (fun _ h => nomatch h) (fun _ => by simp) ?_
    (fun _ _ _ _ _ _ h => nomatch h) run
  intro c parts rest step ih
  rw [List.forall_mem_append] at ih
  exact List.forall_mem_cons.mpr ⟨(step.realized valuation).mp ih.1, ih.2⟩

private theorem unifyPhase_sound_bound
    {store result : MStore} {fuel : Nat}
    {constraints rest : List Constraint} {valuation : Valuation}
    (run : unifyPhase store fuel constraints = .bound result rest)
    (models : result.Models valuation)
    (restRealized : ∀ c ∈ rest, c.Realized valuation) :
    store.Models valuation ∧ ∀ c ∈ constraints, c.Realized valuation := by
  refine unifyPhase_induction (out := .bound result rest)
    (P := fun cs => store.Models valuation ∧ ∀ c ∈ cs, c.Realized valuation)
    (fun h => nomatch h) (fun _ h => nomatch h) (fun h => nomatch h) ?_ ?_ run
  · intro c parts rest' step ih
    rw [List.forall_mem_append] at ih
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨(step.realized valuation).mp ih.2.1, ih.2.2⟩⟩
  · intro c id sol rest' binds guard h
    obtain ⟨rfl, rfl⟩ := UnifyPhase.bound.inj h
    obtain ⟨entry, hentry, _⟩ := MStore.canBindSol_iff.mp guard
    have agrees : valuation id = sol.realize valuation :=
      models.lookupSol (MStore.lookupSol_solveSol_self store id sol hentry)
    have storeModels := MStore.models_of_solveSol models guard agrees
    refine ⟨storeModels, List.forall_mem_cons.mpr
      ⟨?_, (realizedRest_subst agrees rest').mp restRealized⟩⟩
    have var : (MSolution.var sol.sort id).realize valuation = sol.realize valuation := by
      rw [← agrees]
      have shape : valuation id = sol.realize valuation := agrees
      cases sol <;>
        simp only [MSolution.var, MSolution.sort, MSolution.realize, Ty.realize_var,
          Eff.realize_var, Mode.realize_var, Valuation.ty, Valuation.eff, Valuation.mode] <;>
        rw [shape] <;> rfl
    unfold Constraint.Realized
    rcases binds with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr, var]
    · rw [hl, hr, var]

private theorem unifyLoop_sound
    {fuel : Nat} {store : MStore} {constraints : List Constraint}
    {result : MStore} {valuation : Valuation}
    (run : unifyLoop fuel store constraints = .ok result)
    (models : result.Models valuation) :
    store.Models valuation ∧ ∀ c ∈ constraints, c.Realized valuation :=
  unifyLoop_induction
    (P := fun store constraints result =>
      result.Models valuation → store.Models valuation ∧
        ∀ c ∈ constraints, c.Realized valuation)
    (finished := fun finishedRun resultModels =>
      unifyPhase_sound_finished finishedRun resultModels)
    (bound := fun boundRun ih resultModels => by
      obtain ⟨boundModels, restRealized⟩ := ih resultModels
      exact unifyPhase_sound_bound boundRun boundModels restRealized)
    run models

theorem MStore.unify_sound {store result : MStore} {left right : InfTy}
    {valuation : Valuation}
    (run : store.unify left right = .ok result) (models : result.Models valuation) :
    store.Models valuation ∧ left.realize valuation = right.realize valuation := by
  obtain ⟨storeModels, realized⟩ := unifyLoop_sound run models
  refine ⟨storeModels, ?_⟩
  have equation : (store.apply left).realize valuation =
      (store.apply right).realize valuation :=
    SSolution.type.inj (realized _ (List.mem_singleton.mpr rfl))
  rwa [MStore.Models.realize_apply storeModels, MStore.Models.realize_apply storeModels]
    at equation

theorem MStore.unifyEff_sound {store result : MStore} {left right : InfEff}
    {valuation : Valuation}
    (run : store.unifyEff left right = .ok result) (models : result.Models valuation) :
    store.Models valuation ∧ left.realize valuation = right.realize valuation := by
  obtain ⟨storeModels, realized⟩ := unifyLoop_sound run models
  refine ⟨storeModels, ?_⟩
  have equation : (store.applyEff left).realize valuation =
      (store.applyEff right).realize valuation :=
    SSolution.effect.inj (realized _ (List.mem_singleton.mpr rfl))
  rwa [MStore.Models.realize_applyEff storeModels, MStore.Models.realize_applyEff storeModels]
    at equation

theorem MStore.unifyMode_sound {store result : MStore} {left right : InfMode}
    {valuation : Valuation}
    (run : store.unifyMode left right = .ok result) (models : result.Models valuation) :
    store.Models valuation ∧ left.realize valuation = right.realize valuation := by
  obtain ⟨storeModels, realized⟩ := unifyLoop_sound run models
  refine ⟨storeModels, ?_⟩
  have equation : (store.applyMode left).realize valuation =
      (store.applyMode right).realize valuation :=
    SSolution.mode.inj (realized _ (List.mem_singleton.mpr rfl))
  rwa [MStore.Models.realize_applyMode storeModels, MStore.Models.realize_applyMode storeModels]
    at equation

/-! ## Safety -/

private theorem unifyPhase_bound_safe
    {store result : MStore} {fuel : Nat}
    {constraints outRest : List Constraint}
    (safe : store.Safe)
    (clean : ∀ c ∈ constraints, c.Clean store)
    (run : unifyPhase store fuel constraints = .bound result outRest) :
    result.Safe ∧ ∀ c ∈ outRest, c.Clean result := by
  revert clean
  refine unifyPhase_induction (out := .bound result outRest)
    (P := fun cs => (∀ c ∈ cs, c.Clean store) →
      result.Safe ∧ ∀ c ∈ outRest, c.Clean result)
    (fun h => nomatch h) (fun _ h => nomatch h) (fun h => nomatch h) ?_ ?_ run
  · intro c parts rest step ih clean
    rw [List.forall_mem_cons] at clean
    exact ih (List.forall_mem_append.mpr ⟨step.clean clean.1, clean.2⟩)
  · intro c id sol rest binds guard h clean
    obtain ⟨rfl, rfl⟩ := UnifyPhase.bound.inj h
    rw [List.forall_mem_cons] at clean
    have cleanSol := binds.clean clean.1
    exact ⟨MStore.solveSol_safe safe guard cleanSol, cleanRest_subst clean.2 cleanSol guard⟩

private theorem unifyLoop_safe
    {fuel : Nat} {store : MStore} {constraints : List Constraint}
    {result : MStore}
    (safe : store.Safe)
    (clean : ∀ c ∈ constraints, c.Clean store)
    (run : unifyLoop fuel store constraints = .ok result) : result.Safe :=
  unifyLoop_induction
    (P := fun store constraints result =>
      store.Safe → (∀ c ∈ constraints, c.Clean store) → result.Safe)
    (finished := fun finishedRun safe _ => unifyPhase_finished_eq finishedRun ▸ safe)
    (bound := fun boundRun ih safe clean =>
      let h := unifyPhase_bound_safe safe clean boundRun
      ih h.1 h.2)
    run safe clean

/-- Where the metavariables of a resolved solution come from. -/
private def MStore.Origin (store : MStore) (s : MSort) (j : Nat) (old new : List Nat) : Prop :=
  j ∈ new → (j ∈ old ∧ store.Free s j) ∨
    ∃ k y, store.lookupSol k = some y ∧ j ∈ y.varsAt s

private theorem MStore.Origin.append {store : MStore} {s : MSort} {j : Nat}
    {a b a' b' : List Nat} (first : store.Origin s j a a') (second : store.Origin s j b b') :
    store.Origin s j (a ++ b) (a' ++ b') := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact (first h).imp_left (fun x => ⟨List.mem_append_left _ x.1, x.2⟩)
  · exact (second h).imp_left (fun x => ⟨List.mem_append_right _ x.1, x.2⟩)

private theorem Mode.origin_apply (store : MStore) (s : MSort) (j : Nat) (mode : InfMode) :
    store.Origin s j ((MSolution.mode mode).varsAt s)
      ((MSolution.mode (store.applyMode mode)).varsAt s) := by
  intro h
  cases mode with
  | borrow | own | bvar _ | rigid _ => cases s <;> exact nomatch h
  | var v =>
      rw [MStore.applyMode_var] at h
      cases found : store.lookupMode v with
      | some m =>
          rw [found] at h
          exact Or.inr ⟨v, .mode m, MStore.lookupMode_eq_some_iff.mp found, h⟩
      | none =>
          rw [found] at h
          refine Or.inl ⟨h, ?_⟩
          cases s
          · exact nomatch h
          · exact nomatch h
          · simp only [Option.getD_none, MSolution.varsAt, Mode.vars, List.mem_singleton] at h
            subst h
            exact found

mutual
private theorem Ty.origin_apply (store : MStore) (s : MSort) (j : Nat) :
    ∀ ty : InfTy, store.Origin s j ((MSolution.type ty).varsAt s)
      ((MSolution.type (store.apply ty)).varsAt s)
  | .prim _ | .con _ | .bvar _ | .rigid _ => by
      intro h
      cases s <;> exact nomatch h
  | .var v => by
      intro h
      rw [MStore.apply_var] at h
      cases found : store.lookup v with
      | some ty =>
          rw [found] at h
          exact Or.inr ⟨v, .type ty, MStore.lookup_eq_some_iff.mp found, h⟩
      | none =>
          rw [found] at h
          refine Or.inl ⟨h, ?_⟩
          cases s
          · simp only [Option.getD_none, MSolution.varsAt, Ty.typeVars, List.mem_singleton] at h
            subst h
            exact found
          · exact nomatch h
          · exact nomatch h
  | .arrow domain mode effect codomain => by
      rw [MStore.apply_arrow, MSolution.varsAt_arrow, MSolution.varsAt_arrow]
      exact (((Ty.origin_apply store s j domain).append
        (Mode.origin_apply store s j mode)).append
        (Eff.origin_apply store s j effect)).append (Ty.origin_apply store s j codomain)
  | .app function argument => by
      rw [MStore.apply_app, MSolution.varsAt_app, MSolution.varsAt_app]
      exact (Ty.origin_apply store s j function).append (Ty.origin_apply store s j argument)

private theorem Eff.origin_apply (store : MStore) (s : MSort) (j : Nat) :
    ∀ effect : InfEff, store.Origin s j ((MSolution.effect effect).varsAt s)
      ((MSolution.effect (store.applyEff effect)).varsAt s)
  | .pure | .bvar _ | .rigid _ => by
      intro h
      cases s <;> exact nomatch h
  | .var v => by
      intro h
      rw [MStore.applyEff_var] at h
      cases found : store.lookupEff v with
      | some e =>
          rw [found] at h
          exact Or.inr ⟨v, .effect e, MStore.lookupEff_eq_some_iff.mp found, h⟩
      | none =>
          rw [found] at h
          refine Or.inl ⟨h, ?_⟩
          cases s
          · exact nomatch h
          · simp only [Option.getD_none, MSolution.varsAt, Eff.effectVars,
              List.mem_singleton] at h
            subst h
            exact found
          · exact nomatch h
  | .reads version => by
      rw [MStore.applyEff_reads, MSolution.varsAt_reads, MSolution.varsAt_reads]
      exact Ty.origin_apply store s j version
end

/-- Resolving an allocated, well-sorted term gives a clean one. -/
private theorem MStore.clean_applySol {store : MStore} {x : MSolution} (safe : store.Safe)
    (allocated : x.Allocated store) (sorted : x.WellSorted store) :
    store.Clean (store.applySol x) := by
  have origin : ∀ s j, store.Origin s j (x.varsAt s) ((store.applySol x).varsAt s) := by
    intro s j
    cases x with
    | type ty => exact Ty.origin_apply store s j ty
    | effect e => exact Eff.origin_apply store s j e
    | mode m => exact Mode.origin_apply store s j m
  refine ⟨fun s j h => ?_, fun s j h => ?_, fun s j h => ?_⟩
  · rcases origin s j h with ⟨old, _⟩ | ⟨k, y, found, inside⟩
    · exact allocated j (MSolution.mem_vars_of_mem_varsAt old)
    · exact (MStore.safe_lookupSol_clean safe found).allocated s j inside
  · rcases origin s j h with ⟨_, free⟩ | ⟨k, y, found, inside⟩
    · exact free
    · exact (MStore.safe_lookupSol_clean safe found).free s j inside
  · rcases origin s j h with ⟨old, _⟩ | ⟨k, y, found, inside⟩
    · exact MSolution.wellSorted_iff.mp sorted s j old
    · exact (MStore.safe_lookupSol_clean safe found).sorted s j inside

private theorem MStore.clean_type {store : MStore} {left right : InfTy} (safe : store.Safe)
    (leftAllocated : left.Allocated store) (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store) :
    ∀ c ∈ [Constraint.type (store.apply left) (store.apply right)], c.Clean store :=
  List.forall_mem_singleton.mpr
    ⟨MStore.clean_applySol (x := .type left) safe leftAllocated leftSorted,
      MStore.clean_applySol (x := .type right) safe rightAllocated rightSorted⟩

private theorem MStore.clean_effect {store : MStore} {left right : InfEff} (safe : store.Safe)
    (leftAllocated : left.Allocated store) (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store) :
    ∀ c ∈ [Constraint.effect (store.applyEff left) (store.applyEff right)], c.Clean store :=
  List.forall_mem_singleton.mpr
    ⟨MStore.clean_applySol (x := .effect left) safe leftAllocated leftSorted,
      MStore.clean_applySol (x := .effect right) safe rightAllocated rightSorted⟩

private theorem MStore.clean_mode {store : MStore} {left right : InfMode} (safe : store.Safe)
    (leftAllocated : left.Allocated store) (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store) :
    ∀ c ∈ [Constraint.mode (store.applyMode left) (store.applyMode right)], c.Clean store :=
  List.forall_mem_singleton.mpr
    ⟨MStore.clean_applySol (x := .mode left) safe leftAllocated leftSorted,
      MStore.clean_applySol (x := .mode right) safe rightAllocated rightSorted⟩

theorem MStore.unify_safe {store result : MStore} {left right : InfTy}
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (run : store.unify left right = .ok result) : result.Safe :=
  unifyLoop_safe safe
    (MStore.clean_type safe leftAllocated rightAllocated leftSorted rightSorted) run

theorem MStore.unifyEff_safe {store result : MStore} {left right : InfEff}
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (run : store.unifyEff left right = .ok result) : result.Safe :=
  unifyLoop_safe safe
    (MStore.clean_effect safe leftAllocated rightAllocated leftSorted rightSorted) run

theorem MStore.unifyMode_safe {store result : MStore} {left right : InfMode}
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (run : store.unifyMode left right = .ok result) : result.Safe :=
  unifyLoop_safe safe
    (MStore.clean_mode safe leftAllocated rightAllocated leftSorted rightSorted) run

/-! ## Completeness -/

mutual
/-- A type variable's semantic value is no larger than the realization that
contains it. -/
private theorem Ty.size_tyOf_le_of_mem_typeVars {ty : InfTy} {id : Nat}
    {valuation : Valuation} (member : id ∈ ty.typeVars) :
    ((valuation id).tyOf).size ≤ (ty.realize valuation).size := by
  cases ty with
  | prim name => simp [Ty.typeVars] at member
  | bvar index => simp [Ty.typeVars] at member
  | rigid level => simp [Ty.typeVars] at member
  | con identifier => simp [Ty.typeVars] at member
  | var other =>
      have same : id = other := by simpa [Ty.typeVars] using member
      subst same
      rw [Ty.realize_var]
      exact le_rfl
  | arrow domain mode effect codomain =>
      rw [Ty.realize_arrow]
      simp only [Ty.typeVars, List.mem_append] at member
      rcases member with (inside | inside) | inside
      · have := Ty.size_tyOf_le_of_mem_typeVars (ty := domain) (valuation := valuation) inside
        simp only [Ty.size]
        omega
      · have := Eff.size_tyOf_le_of_mem_typeVars (effect := effect) (valuation := valuation) inside
        simp only [Ty.size, Eff.size]
        omega
      · have := Ty.size_tyOf_le_of_mem_typeVars (ty := codomain) (valuation := valuation) inside
        simp only [Ty.size]
        omega
  | app function argument =>
      rw [Ty.realize_app]
      simp only [Ty.typeVars, List.mem_append] at member
      rcases member with inside | inside
      · have := Ty.size_tyOf_le_of_mem_typeVars (ty := function) (valuation := valuation) inside
        simp only [Ty.size]
        omega
      · have := Ty.size_tyOf_le_of_mem_typeVars (ty := argument) (valuation := valuation) inside
        simp only [Ty.size]
        omega

/-- An effect variable's semantic value is no larger than the realization that
contains it in an effect position. -/
private theorem Ty.size_effOf_le_of_mem_effectVars {ty : InfTy} {id : Nat}
    {valuation : Valuation} (member : id ∈ ty.effectVars) :
    ((valuation id).effOf).size ≤ (ty.realize valuation).size := by
  cases ty with
  | prim name => simp [Ty.effectVars] at member
  | bvar index => simp [Ty.effectVars] at member
  | rigid level => simp [Ty.effectVars] at member
  | con identifier => simp [Ty.effectVars] at member
  | var other => simp [Ty.effectVars] at member
  | arrow domain mode effect codomain =>
      rw [Ty.realize_arrow]
      simp only [Ty.effectVars, List.mem_append] at member
      rcases member with (inside | inside) | inside
      · have := Ty.size_effOf_le_of_mem_effectVars (ty := domain) (valuation := valuation) inside
        simp only [Ty.size]
        omega
      · have := Eff.size_effOf_le_of_mem_effectVars (effect := effect) (valuation := valuation) inside
        simp only [Ty.size, Eff.size]
        omega
      · have := Ty.size_effOf_le_of_mem_effectVars (ty := codomain) (valuation := valuation) inside
        simp only [Ty.size]
        omega
  | app function argument =>
      rw [Ty.realize_app]
      simp only [Ty.effectVars, List.mem_append] at member
      rcases member with inside | inside
      · have := Ty.size_effOf_le_of_mem_effectVars (ty := function) (valuation := valuation) inside
        simp only [Ty.size]
        omega
      · have := Ty.size_effOf_le_of_mem_effectVars (ty := argument) (valuation := valuation) inside
        simp only [Ty.size]
        omega

/-- A type variable's semantic value is no larger than an effect realization
that reads it. -/
private theorem Eff.size_tyOf_le_of_mem_typeVars {effect : InfEff} {id : Nat}
    {valuation : Valuation} (member : id ∈ effect.typeVars) :
    ((valuation id).tyOf).size ≤ (effect.realize valuation).size := by
  cases effect with
  | pure => simp [Eff.typeVars] at member
  | bvar index => simp [Eff.typeVars] at member
  | rigid level => simp [Eff.typeVars] at member
  | var other => simp [Eff.typeVars] at member
  | reads version =>
      rw [Eff.realize_reads]
      simp only [Eff.typeVars] at member
      have := Ty.size_tyOf_le_of_mem_typeVars (ty := version) (valuation := valuation) member
      simp only [Eff.size]
      omega

/-- An effect variable's semantic value is no larger than an effect realization
that contains it. -/
private theorem Eff.size_effOf_le_of_mem_effectVars {effect : InfEff} {id : Nat}
    {valuation : Valuation} (member : id ∈ effect.effectVars) :
    ((valuation id).effOf).size ≤ (effect.realize valuation).size := by
  cases effect with
  | pure => simp [Eff.effectVars] at member
  | bvar index => simp [Eff.effectVars] at member
  | rigid level => simp [Eff.effectVars] at member
  | var other =>
      have same : id = other := by simpa [Eff.effectVars] using member
      subst same
      rw [Eff.realize_var]
      exact le_rfl
  | reads version =>
      rw [Eff.realize_reads]
      simp only [Eff.effectVars] at member
      have := Ty.size_effOf_le_of_mem_effectVars (ty := version) (valuation := valuation) member
      simp only [Eff.size]
      omega
end

private theorem Ty.size_tyOf_lt_of_mem_typeVars {ty : InfTy} {id : Nat} {valuation : Valuation}
    (member : id ∈ ty.typeVars) (different : ty ≠ .var id) :
    ((valuation id).tyOf).size < (ty.realize valuation).size := by
  cases ty with
  | prim name => simp [Ty.typeVars] at member
  | bvar index => simp [Ty.typeVars] at member
  | rigid level => simp [Ty.typeVars] at member
  | con identifier => simp [Ty.typeVars] at member
  | var other =>
      have same : id = other := by simpa [Ty.typeVars] using member
      subst same
      exact absurd rfl different
  | arrow domain mode effect codomain =>
      rw [Ty.realize_arrow]
      simp only [Ty.typeVars, List.mem_append] at member
      rcases member with (inside | inside) | inside
      · have := Ty.size_tyOf_le_of_mem_typeVars (ty := domain) (valuation := valuation) inside
        have posA := Eff.size_pos (effect.realize valuation)
        have posB := Ty.size_pos (codomain.realize valuation)
        simp only [Ty.size]
        omega
      · have := Eff.size_tyOf_le_of_mem_typeVars (effect := effect) (valuation := valuation) inside
        have posA := Ty.size_pos (domain.realize valuation)
        have posB := Ty.size_pos (codomain.realize valuation)
        simp only [Ty.size, Eff.size]
        omega
      · have := Ty.size_tyOf_le_of_mem_typeVars (ty := codomain) (valuation := valuation) inside
        have posA := Ty.size_pos (domain.realize valuation)
        have posB := Eff.size_pos (effect.realize valuation)
        simp only [Ty.size]
        omega
  | app function argument =>
      rw [Ty.realize_app]
      simp only [Ty.typeVars, List.mem_append] at member
      rcases member with inside | inside
      · have := Ty.size_tyOf_le_of_mem_typeVars (ty := function) (valuation := valuation) inside
        have pos := Ty.size_pos (argument.realize valuation)
        simp only [Ty.size]
        omega
      · have := Ty.size_tyOf_le_of_mem_typeVars (ty := argument) (valuation := valuation) inside
        have pos := Ty.size_pos (function.realize valuation)
        simp only [Ty.size]
        omega

private theorem Eff.size_effOf_lt_of_mem_effectVars {effect : InfEff} {id : Nat}
    {valuation : Valuation} (member : id ∈ effect.effectVars) (different : effect ≠ .var id) :
    ((valuation id).effOf).size < (effect.realize valuation).size := by
  cases effect with
  | pure => simp [Eff.effectVars] at member
  | bvar index => simp [Eff.effectVars] at member
  | rigid level => simp [Eff.effectVars] at member
  | var other =>
      have same : id = other := by simpa [Eff.effectVars] using member
      subst same
      exact absurd rfl different
  | reads version =>
      rw [Eff.realize_reads]
      simp only [Eff.effectVars] at member
      have := Ty.size_effOf_le_of_mem_effectVars (ty := version) (valuation := valuation) member
      simp only [Eff.size]
      omega

/-- A metavariable does not occur in a different solution that has the same
meaning as it. -/
private theorem MStore.not_mem_of_realize_eq {store : MStore} {valuation : Valuation}
    {id : Nat} {sol : MSolution}
    (sorted : ∀ s, ∀ k ∈ sol.varsAt s, store.sortOf k = some s)
    (sortId : store.sortOf id = some sol.sort)
    (different : sol ≠ .var sol.sort id)
    (solves : (MSolution.var sol.sort id).realize valuation = sol.realize valuation) :
    id ∉ sol.vars := by
  intro member
  obtain ⟨s, inside⟩ := MSolution.mem_vars_iff.mp member
  have same : s = sol.sort := by
    have := sorted s id inside
    rw [sortId] at this
    exact (Option.some.inj this).symm
  subst same
  cases sol with
  | type ty =>
      have strict := Ty.size_tyOf_lt_of_mem_typeVars (valuation := valuation) (ty := ty)
        (id := id) inside (fun h => different (congrArg MSolution.type h))
      have equal : (valuation id).tyOf = ty.realize valuation := SSolution.type.inj solves
      rw [equal] at strict
      exact absurd strict (lt_irrefl _)
  | effect e =>
      have strict := Eff.size_effOf_lt_of_mem_effectVars (valuation := valuation) (effect := e)
        (id := id) inside (fun h => different (congrArg MSolution.effect h))
      have equal : (valuation id).effOf = e.realize valuation := SSolution.effect.inj solves
      rw [equal] at strict
      exact absurd strict (lt_irrefl _)
  | mode m =>
      cases m with
      | borrow | own | bvar _ | rigid _ => exact nomatch member
      | var v =>
          have same : id = v := by simpa [MSolution.vars, Mode.vars] using member
          subst same
          exact different rfl

/-- At a model in which `?id` means what `sol` means, `?id` can be bound to
`sol`, and the model survives. -/
private theorem MStore.bind_complete {store : MStore} {valuation : Valuation}
    {id : Nat} {sol : MSolution} (safe : store.Safe) (models : store.Models valuation)
    (cleanVar : store.Clean (.var sol.sort id)) (clean : store.Clean sol)
    (different : sol ≠ .var sol.sort id)
    (solves : (MSolution.var sol.sort id).realize valuation = sol.realize valuation) :
    store.canBindSol id sol = true ∧ valuation id = sol.realize valuation ∧
      (store.solveSol id sol).Models valuation := by
  have inside : id ∈ (MSolution.var sol.sort id).varsAt sol.sort := by
    cases sol <;> simp [MSolution.var, MSolution.sort, MSolution.varsAt, Ty.typeVars,
      Eff.effectVars, Mode.vars]
  have free := cleanVar.free _ _ inside
  have sortId := cleanVar.sorted _ _ inside
  obtain ⟨entry, hentry, hsort⟩ := Option.map_eq_some_iff.mp sortId
  have unsolved : entry.solution = none := by
    cases hsol : entry.solution with
    | none => rfl
    | some x =>
        have found : store.lookupSol id = some x :=
          MStore.lookupSol_eq_some_iff.mpr ⟨entry, hentry, hsol⟩
        exact absurd ((MStore.safe_entry_sort safe hentry hsol).symm.trans hsort)
          (MStore.free_iff.mp free x found)
  have hasSort := models.sorted id entry hentry unsolved
  rw [hsort] at hasSort
  have agrees : valuation id = sol.realize valuation := by
    cases sol with
    | type ty =>
        obtain ⟨sem, hsem⟩ := hasSort
        have : (valuation id).tyOf = ty.realize valuation := SSolution.type.inj solves
        rw [hsem] at this ⊢
        exact congrArg SSolution.type this
    | effect e =>
        obtain ⟨sem, hsem⟩ := hasSort
        have : (valuation id).effOf = e.realize valuation := SSolution.effect.inj solves
        rw [hsem] at this ⊢
        exact congrArg SSolution.effect this
    | mode m =>
        obtain ⟨sem, hsem⟩ := hasSort
        have : (valuation id).modeOf = m.realize valuation := SSolution.mode.inj solves
        rw [hsem] at this ⊢
        exact congrArg SSolution.mode this
  have wf : sol.WF entry.level := by
    have semantic := models.wf id entry hentry
    rw [agrees] at semantic
    cases sol with
    | type ty => exact (Ty.scoped_of_bind semantic).1
    | effect e => exact (Ty.Eff.scoped_of_bind semantic).1
    | mode m => exact (Ty.Mode.scoped_of_bind semantic).1
  have guard : store.canBindSol id sol = true :=
    MStore.canBindSol_iff.mpr ⟨entry, hentry, hsort, unsolved,
      MStore.not_mem_of_realize_eq clean.sorted sortId different solves, wf⟩
  exact ⟨guard, agrees, MStore.models_solveSol models safe clean.sorted guard agrees⟩

/-- Under a model, a first constraint with different sides either binds a
metavariable or decomposes. -/
private theorem unifyPhase_progress (store : MStore) (fuel : Nat) {c : Constraint}
    (rest : List Constraint) {valuation : Valuation} (different : c.lhs ≠ c.rhs)
    (solves : c.Realized valuation) :
    (∃ id sol, Binds c id sol ∧ sol ≠ .var sol.sort id ∧
      (store.canBindSol id sol = true →
        unifyPhase store (fuel + 1) (c :: rest) =
          .bound (store.solveSol id sol) (rest.map (·.subst (substSol id sol))))) ∨
    (∃ parts, Decompose c parts ∧
      unifyPhase store (fuel + 1) (c :: rest) = unifyPhase store fuel (parts ++ rest)) := by
  cases c with
  | type l r =>
      have ne : l ≠ r := fun h => different (congrArg MSolution.type h)
      have realized : l.realize valuation = r.realize valuation := SSolution.type.inj solves
      rw [unifyPhase_cons_type_eq, if_neg ne]
      by_cases leftVar : ∃ id, l = .var id
      · obtain ⟨id, rfl⟩ := leftVar
        refine Or.inl ⟨id, .type r, Or.inl ⟨rfl, rfl⟩,
          fun h => ne (MSolution.type.inj h).symm, fun guard => ?_⟩
        cases r <;> simp only [] <;> exact if_pos guard
      · by_cases rightVar : ∃ id, r = .var id
        · obtain ⟨id, rfl⟩ := rightVar
          refine Or.inl ⟨id, .type l, Or.inr ⟨rfl, rfl⟩,
            fun h => ne (MSolution.type.inj h), fun guard => ?_⟩
          cases l with
          | var j => exact absurd ⟨j, rfl⟩ leftVar
          | prim _ | con _ | bvar _ | rigid _ | arrow _ _ _ _ | app _ _ =>
              simp only []; exact if_pos guard
        · refine Or.inr ?_
          cases l <;> cases r
          all_goals first
            | exact absurd ⟨_, rfl⟩ leftVar
            | exact absurd ⟨_, rfl⟩ rightVar
            | exact ⟨_, .arrow _ _ _ _ _ _ _ _, rfl⟩
            | exact ⟨_, .app _ _ _ _, rfl⟩
            | (simp only [Ty.realize, Ty.bind, Ty.subst, Ty.Subst.ofVars, reduceCtorEq,
                  Ty.prim.injEq, Ty.con.injEq, Ty.bvar.injEq, Ty.rigid.injEq] at realized
               all_goals (subst realized; exact absurd rfl ne))
  | effect l r =>
      have ne : l ≠ r := fun h => different (congrArg MSolution.effect h)
      have realized : l.realize valuation = r.realize valuation := SSolution.effect.inj solves
      rw [unifyPhase_cons_effect_eq, if_neg ne]
      by_cases leftVar : ∃ id, l = .var id
      · obtain ⟨id, rfl⟩ := leftVar
        refine Or.inl ⟨id, .effect r, Or.inl ⟨rfl, rfl⟩,
          fun h => ne (MSolution.effect.inj h).symm, fun guard => ?_⟩
        cases r <;> simp only [] <;> exact if_pos guard
      · by_cases rightVar : ∃ id, r = .var id
        · obtain ⟨id, rfl⟩ := rightVar
          refine Or.inl ⟨id, .effect l, Or.inr ⟨rfl, rfl⟩,
            fun h => ne (MSolution.effect.inj h), fun guard => ?_⟩
          cases l with
          | var j => exact absurd ⟨j, rfl⟩ leftVar
          | pure | bvar _ | rigid _ | reads _ => simp only []; exact if_pos guard
        · refine Or.inr ?_
          cases l <;> cases r
          all_goals first
            | exact absurd ⟨_, rfl⟩ leftVar
            | exact absurd ⟨_, rfl⟩ rightVar
            | exact ⟨_, .reads _ _, rfl⟩
            | (simp only [Eff.realize, Eff.bind, Eff.subst, Ty.Subst.ofVars, reduceCtorEq,
                  Eff.bvar.injEq, Eff.rigid.injEq] at realized
               all_goals first
                 | exact absurd rfl ne
                 | (subst realized; exact absurd rfl ne))
  | mode l r =>
      have ne : l ≠ r := fun h => different (congrArg MSolution.mode h)
      have realized : l.realize valuation = r.realize valuation := SSolution.mode.inj solves
      rw [unifyPhase_cons_mode_eq, if_neg ne]
      refine Or.inl ?_
      by_cases leftVar : ∃ id, l = .var id
      · obtain ⟨id, rfl⟩ := leftVar
        refine ⟨id, .mode r, Or.inl ⟨rfl, rfl⟩,
          fun h => ne (MSolution.mode.inj h).symm, fun guard => ?_⟩
        cases r <;> simp only [] <;> exact if_pos guard
      · by_cases rightVar : ∃ id, r = .var id
        · obtain ⟨id, rfl⟩ := rightVar
          refine ⟨id, .mode l, Or.inr ⟨rfl, rfl⟩,
            fun h => ne (MSolution.mode.inj h), fun guard => ?_⟩
          cases l with
          | var j => exact absurd ⟨j, rfl⟩ leftVar
          | borrow | own | bvar _ | rigid _ => simp only []; exact if_pos guard
        · cases l <;> cases r
          all_goals first
            | exact absurd ⟨_, rfl⟩ leftVar
            | exact absurd ⟨_, rfl⟩ rightVar
            | (simp only [Mode.realize, Mode.bind, Mode.subst, Ty.Subst.ofVars, reduceCtorEq,
                  Mode.bvar.injEq, Mode.rigid.injEq] at realized
               all_goals first
                 | exact absurd rfl ne
                 | (subst realized; exact absurd rfl ne))

private theorem unifyPhase_complete {store : MStore} {fuel : Nat}
    {constraints : List Constraint} {valuation : Valuation}
    (enough : Constraints.size constraints ≤ fuel)
    (safe : store.Safe) (models : store.Models valuation)
    (clean : ∀ c ∈ constraints, c.Clean store)
    (solves : ∀ c ∈ constraints, c.Realized valuation) :
    (∃ result, unifyPhase store fuel constraints = .finished result ∧
        result.Models valuation) ∨
    (∃ result rest, unifyPhase store fuel constraints = .bound result rest ∧
        result.Models valuation ∧ result.Safe ∧
        (∀ c ∈ rest, c.Clean result) ∧ (∀ c ∈ rest, c.Realized valuation) ∧
        result.unsolved < store.unsolved) := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil => exact Or.inl ⟨store, rfl, models⟩
      | cons c rest =>
          have := Constraint.size_pos c
          rw [Constraints.size_cons] at enough
          omega
  | succ fuel ih =>
      cases constraints with
      | nil => exact Or.inl ⟨store, rfl, models⟩
      | cons c rest =>
          rw [List.forall_mem_cons] at clean solves
          rw [Constraints.size_cons] at enough
          have decomposed : ∀ parts, Decompose c parts →
              unifyPhase store (fuel + 1) (c :: rest) = unifyPhase store fuel (parts ++ rest) →
              (∃ result, unifyPhase store (fuel + 1) (c :: rest) = .finished result ∧
                  result.Models valuation) ∨
              (∃ result rest', unifyPhase store (fuel + 1) (c :: rest) = .bound result rest' ∧
                  result.Models valuation ∧ result.Safe ∧
                  (∀ c ∈ rest', c.Clean result) ∧ (∀ c ∈ rest', c.Realized valuation) ∧
                  result.unsolved < store.unsolved) := by
            intro parts step run
            rw [run]
            have := step.size_lt
            exact ih (by rw [Constraints.size_append]; omega)
              (List.forall_mem_append.mpr ⟨step.clean clean.1, clean.2⟩)
              (List.forall_mem_append.mpr ⟨(step.realized valuation).mpr solves.1, solves.2⟩)
          by_cases equal : c.lhs = c.rhs
          · refine decomposed [] (.equal c equal) ?_
            cases c with
            | type l r =>
                rw [unifyPhase_cons_type_eq, if_pos (MSolution.type.inj equal)]; rfl
            | effect l r =>
                rw [unifyPhase_cons_effect_eq, if_pos (MSolution.effect.inj equal)]; rfl
            | mode l r =>
                rw [unifyPhase_cons_mode_eq, if_pos (MSolution.mode.inj equal)]; rfl
          · rcases unifyPhase_progress store fuel rest equal solves.1 with
              ⟨id, sol, binds, different, run⟩ | ⟨parts, step, run⟩
            swap
            · exact decomposed parts step run
            have cleanSol := binds.clean clean.1
            have data : store.Clean (.var sol.sort id) ∧
                (MSolution.var sol.sort id).realize valuation = sol.realize valuation := by
              rcases binds with ⟨hl, hr⟩ | ⟨hl, hr⟩
              · refine ⟨hl ▸ clean.1.1, ?_⟩
                have := solves.1
                unfold Constraint.Realized at this
                rwa [hl, hr] at this
              · refine ⟨hr ▸ clean.1.2, ?_⟩
                have := solves.1
                unfold Constraint.Realized at this
                rw [hl, hr] at this
                exact this.symm
            obtain ⟨guard, agrees, solved⟩ :=
              MStore.bind_complete safe models data.1 cleanSol different data.2
            exact Or.inr ⟨_, _, run guard, solved,
              MStore.solveSol_safe safe guard cleanSol,
              cleanRest_subst clean.2 cleanSol guard,
              (realizedRest_subst agrees rest).mpr solves.2,
              MStore.unsolved_solveSol_lt guard⟩

private theorem unifyLoop_complete {fuel : Nat} {store : MStore}
    {constraints : List Constraint} {valuation : Valuation}
    (fuelEnough : store.unsolved + 1 ≤ fuel)
    (safe : store.Safe) (models : store.Models valuation)
    (clean : ∀ c ∈ constraints, c.Clean store)
    (solves : ∀ c ∈ constraints, c.Realized valuation) :
    ∃ result, unifyLoop fuel store constraints = .ok result ∧
      result.Models valuation := by
  induction fuel generalizing store constraints with
  | zero => omega
  | succ fuel ih =>
      rw [unifyLoop_succ]
      rcases unifyPhase_complete (le_refl (Constraints.size constraints))
          safe models clean solves with
        ⟨result, finishedRun, resultModels⟩ |
        ⟨result, rest, boundRun, resultModels, resultSafe, restClean, restSolves,
          resultUnsolved⟩
      · rw [finishedRun]
        exact ⟨result, rfl, resultModels⟩
      · rw [boundRun]
        exact ih (by omega) resultSafe resultModels restClean restSolves

theorem MStore.unify_complete {store : MStore} {left right : InfTy} {valuation : Valuation}
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (models : store.Models valuation)
    (unifies : left.realize valuation = right.realize valuation) :
    ∃ result, store.unify left right = .ok result ∧ result.Models valuation := by
  refine unifyLoop_complete le_rfl safe models
    (MStore.clean_type safe leftAllocated rightAllocated leftSorted rightSorted)
    (List.forall_mem_singleton.mpr (congrArg SSolution.type ?_))
  rw [MStore.Models.realize_apply models left, MStore.Models.realize_apply models right]
  exact unifies

theorem MStore.unifyEff_complete {store : MStore} {left right : InfEff} {valuation : Valuation}
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (models : store.Models valuation)
    (unifies : left.realize valuation = right.realize valuation) :
    ∃ result, store.unifyEff left right = .ok result ∧ result.Models valuation := by
  refine unifyLoop_complete le_rfl safe models
    (MStore.clean_effect safe leftAllocated rightAllocated leftSorted rightSorted)
    (List.forall_mem_singleton.mpr (congrArg SSolution.effect ?_))
  rw [MStore.Models.realize_applyEff models left, MStore.Models.realize_applyEff models right]
  exact unifies

theorem MStore.unifyMode_complete {store : MStore} {left right : InfMode}
    {valuation : Valuation}
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (models : store.Models valuation)
    (unifies : left.realize valuation = right.realize valuation) :
    ∃ result, store.unifyMode left right = .ok result ∧ result.Models valuation := by
  refine unifyLoop_complete le_rfl safe models
    (MStore.clean_mode safe leftAllocated rightAllocated leftSorted rightSorted)
    (List.forall_mem_singleton.mpr (congrArg SSolution.mode ?_))
  rw [MStore.Models.realize_applyMode models left,
    MStore.Models.realize_applyMode models right]
  exact unifies

/-! ## Anchoring -/

/-- `MStore.Anchored`, generically in the sort: a new unsolved metavariable
occurs, in a position of its sort, in an older metavariable's solution. -/
private theorem MStore.anchored_iff {store : MStore} {start level : Nat} :
    store.Anchored start level ↔
      ∀ s j, start ≤ j → j < store.length → store.levelOf j ≤ level →
        store.Free s j → store.sortOf j = some s →
        ∃ outer x, outer < start ∧ store.lookupSol outer = some x ∧ j ∈ x.varsAt s := by
  constructor
  · intro anchored s j hstart hlen hlevel free sort
    cases s with
    | type =>
        rcases anchored.1 j hstart hlen hlevel free sort with
          ⟨outer, ty, lt, found, inside⟩ | ⟨outer, effect, lt, found, inside⟩
        · exact ⟨outer, .type ty, lt, MStore.lookup_eq_some_iff.mp found, inside⟩
        · exact ⟨outer, .effect effect, lt, MStore.lookupEff_eq_some_iff.mp found, inside⟩
    | effect =>
        obtain ⟨outer, ⟨ty, lt, found, inside⟩ | ⟨effect, lt, found, inside⟩⟩ :=
          anchored.2.1 j hstart hlen hlevel free sort
        · exact ⟨outer, .type ty, lt, MStore.lookup_eq_some_iff.mp found, inside⟩
        · exact ⟨outer, .effect effect, lt, MStore.lookupEff_eq_some_iff.mp found, inside⟩
    | mode =>
        obtain ⟨outer, ⟨ty, lt, found, inside⟩ | ⟨effect, lt, found, inside⟩ |
          ⟨mode, lt, found, inside⟩⟩ := anchored.2.2 j hstart hlen hlevel free sort
        · exact ⟨outer, .type ty, lt, MStore.lookup_eq_some_iff.mp found, inside⟩
        · exact ⟨outer, .effect effect, lt, MStore.lookupEff_eq_some_iff.mp found, inside⟩
        · exact ⟨outer, .mode mode, lt, MStore.lookupMode_eq_some_iff.mp found, inside⟩
  · intro anchored
    refine ⟨fun j hstart hlen hlevel free sort => ?_,
      fun j hstart hlen hlevel free sort => ?_,
      fun j hstart hlen hlevel free sort => ?_⟩
    · obtain ⟨outer, x, lt, found, inside⟩ :=
        anchored .type j hstart hlen hlevel free sort
      cases x with
      | type ty => exact Or.inl ⟨outer, ty, lt, MStore.lookup_eq_some_iff.mpr found, inside⟩
      | effect e => exact Or.inr ⟨outer, e, lt, MStore.lookupEff_eq_some_iff.mpr found, inside⟩
      | mode m => exact nomatch inside
    · obtain ⟨outer, x, lt, found, inside⟩ :=
        anchored .effect j hstart hlen hlevel free sort
      cases x with
      | type ty =>
          exact ⟨outer, Or.inl ⟨ty, lt, MStore.lookup_eq_some_iff.mpr found, inside⟩⟩
      | effect e =>
          exact ⟨outer, Or.inr ⟨e, lt, MStore.lookupEff_eq_some_iff.mpr found, inside⟩⟩
      | mode m => exact nomatch inside
    · obtain ⟨outer, x, lt, found, inside⟩ :=
        anchored .mode j hstart hlen hlevel free sort
      cases x with
      | type ty =>
          exact ⟨outer, Or.inl ⟨ty, lt, MStore.lookup_eq_some_iff.mpr found, inside⟩⟩
      | effect e =>
          exact ⟨outer, Or.inr (Or.inl
            ⟨e, lt, MStore.lookupEff_eq_some_iff.mpr found, inside⟩)⟩
      | mode m =>
          exact ⟨outer, Or.inr (Or.inr
            ⟨m, lt, MStore.lookupMode_eq_some_iff.mpr found, inside⟩)⟩

/-- Binding a metavariable preserves anchoring. -/
private theorem MStore.solveSol_anchored {store : MStore} {id : Nat} {sol : MSolution}
    {start level : Nat} (anchored : store.Anchored start level) (clean : store.Clean sol)
    (guard : store.canBindSol id sol = true) :
    (store.solveSol id sol).Anchored start level := by
  obtain ⟨entry, hentry, hsort, hsolNone, _, _⟩ := MStore.canBindSol_iff.mp guard
  have sortId : store.sortOf id = some sol.sort := by simp [MStore.sortOf, hentry, hsort]
  have allocated : id < store.length := (List.getElem?_eq_some_iff.mp hentry).1
  have unsolved : store.lookupSol id = none := by simp [MStore.lookupSol, hentry, hsolNone]
  have freeId : store.Free sol.sort id :=
    MStore.free_iff.mpr fun x h => by rw [unsolved] at h; exact nomatch h
  rw [MStore.anchored_iff] at anchored ⊢
  intro s j hstart hlen hlevel free sort
  rw [MStore.sortOf_solveSol] at sort
  rw [MStore.solveSol_length] at hlen
  have different : j ≠ id := by
    intro same
    subst same
    have : s = sol.sort := by
      rw [sortId] at sort
      exact (Option.some.inj sort).symm
    exact MStore.free_iff.mp free sol
      (MStore.lookupSol_solveSol_self store j sol hentry) this.symm
  have freeOld : store.Free s j := by
    refine MStore.free_iff.mpr fun x h => ?_
    have := MStore.free_iff.mp free (x.subst (substSol id sol))
      (by rw [MStore.lookupSol_solveSol_of_ne store id j sol different, h]; rfl)
    rwa [MSolution.sort_subst] at this
  -- An older solution containing `j` still does.
  have keep : (∃ outer x, outer < start ∧ store.lookupSol outer = some x ∧ j ∈ x.varsAt s) →
      ∃ outer x, outer < start ∧ (store.solveSol id sol).lookupSol outer = some x ∧
        j ∈ x.varsAt s := by
    rintro ⟨outer, x, lt, found, inside⟩
    have outerNe : outer ≠ id := by
      intro same; rw [same, unsolved] at found; exact nomatch found
    refine ⟨outer, x.subst (substSol id sol), lt,
      by rw [MStore.lookupSol_solveSol_of_ne store id outer sol outerNe, found]; rfl, ?_⟩
    exact (MSolution.mem_varsAt_subst id j sol s x).mpr
      (Or.inl ⟨inside, fun h => different h.1⟩)
  have levelOf : (store.solveSol id sol).levelOf j =
      if j ∈ sol.vars then min (store.levelOf j) (store.levelOf id) else store.levelOf j := by
    refine (MStore.levelOf_solveWith _ _ _ _ _ _).trans ?_
    rw [if_neg different]
  rw [levelOf] at hlevel
  by_cases oldLevel : store.levelOf j ≤ level
  · exact keep (anchored s j hstart hlen oldLevel freeOld sort)
  have member : j ∈ sol.vars := by
    by_contra absent
    rw [if_neg absent] at hlevel
    exact oldLevel hlevel
  rw [if_pos member] at hlevel
  have idLevel : store.levelOf id ≤ level := by omega
  have inside : j ∈ sol.varsAt s := by
    obtain ⟨t, h⟩ := MSolution.mem_vars_iff.mp member
    have := clean.sorted t j h
    rw [sort] at this
    obtain rfl := Option.some.inj this
    exact h
  by_cases idBelow : id < start
  · exact ⟨id, sol, idBelow, MStore.lookupSol_solveSol_self store id sol hentry, inside⟩
  · obtain ⟨outer, x, lt, found, occurs⟩ :=
      anchored sol.sort id (by omega) allocated idLevel freeId sortId
    have outerNe : outer ≠ id := by
      intro same; rw [same, unsolved] at found; exact nomatch found
    exact ⟨outer, x.subst (substSol id sol), lt,
      by rw [MStore.lookupSol_solveSol_of_ne store id outer sol outerNe, found]; rfl,
      (MSolution.mem_varsAt_subst id j sol s x).mpr (Or.inr ⟨occurs, inside⟩)⟩

private theorem unifyPhase_bound_anchored {store result : MStore} {fuel : Nat}
    {constraints rest : List Constraint} {start level : Nat}
    (anchored : store.Anchored start level)
    (clean : ∀ c ∈ constraints, c.Clean store)
    (run : unifyPhase store fuel constraints = .bound result rest) :
    result.Anchored start level := by
  revert clean
  refine unifyPhase_induction (out := .bound result rest)
    (P := fun cs => (∀ c ∈ cs, c.Clean store) → result.Anchored start level)
    (fun h => nomatch h) (fun _ h => nomatch h) (fun h => nomatch h) ?_ ?_ run
  · intro c parts rest step ih clean
    rw [List.forall_mem_cons] at clean
    exact ih (List.forall_mem_append.mpr ⟨step.clean clean.1, clean.2⟩)
  · intro c id sol rest binds guard h clean
    obtain ⟨rfl, rfl⟩ := UnifyPhase.bound.inj h
    rw [List.forall_mem_cons] at clean
    exact MStore.solveSol_anchored anchored (binds.clean clean.1) guard

private theorem unifyLoop_anchored {fuel : Nat} {store result : MStore}
    {constraints : List Constraint} {start level : Nat}
    (anchored : store.Anchored start level) (safe : store.Safe)
    (clean : ∀ c ∈ constraints, c.Clean store)
    (run : unifyLoop fuel store constraints = .ok result) :
    result.Anchored start level :=
  unifyLoop_induction
    (P := fun store constraints result =>
      store.Anchored start level → store.Safe → (∀ c ∈ constraints, c.Clean store) →
        result.Anchored start level)
    (finished := fun finishedRun h _ _ => unifyPhase_finished_eq finishedRun ▸ h)
    (bound := fun boundRun ih h safe clean =>
      let safe' := unifyPhase_bound_safe safe clean boundRun
      ih (unifyPhase_bound_anchored h clean boundRun) safe'.1 safe'.2)
    run anchored safe clean

/-- Unification preserves anchoring. -/
theorem MStore.unify_anchored {store result : MStore} {left right : InfTy}
    {start level : Nat} (anchored : store.Anchored start level)
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (run : store.unify left right = .ok result) :
    result.Anchored start level :=
  unifyLoop_anchored anchored safe
    (MStore.clean_type safe leftAllocated rightAllocated leftSorted rightSorted) run

/-- Effect unification preserves anchoring. -/
theorem MStore.unifyEff_anchored {store result : MStore} {left right : InfEff}
    {start level : Nat} (anchored : store.Anchored start level)
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (run : store.unifyEff left right = .ok result) :
    result.Anchored start level :=
  unifyLoop_anchored anchored safe
    (MStore.clean_effect safe leftAllocated rightAllocated leftSorted rightSorted) run

/-- Mode unification preserves anchoring. -/
theorem MStore.unifyMode_anchored {store result : MStore} {left right : InfMode}
    {start level : Nat} (anchored : store.Anchored start level)
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (run : store.unifyMode left right = .ok result) :
    result.Anchored start level :=
  unifyLoop_anchored anchored safe
    (MStore.clean_mode safe leftAllocated rightAllocated leftSorted rightSorted) run

end EPL
