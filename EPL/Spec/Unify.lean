import EPL.Spec.Models

set_option linter.unusedSimpArgs false

namespace EPL

/-! ## Unfolding lemmas -/

private theorem Ty.bind_prim (name : PrimTy) (f : Nat → InfTy) (g : Nat → InfEff) :
    (Ty.prim name).bind f g = .prim name := rfl
private theorem Ty.bind_arrow_eq (domain : InfTy) (mode : Mode) (effect : InfEff) (codomain : InfTy)
    (f : Nat → InfTy) (g : Nat → InfEff) :
    (Ty.arrow domain mode effect codomain).bind f g =
      .arrow (domain.bind f g) mode (effect.bind f g) (codomain.bind f g) := rfl
private theorem Ty.bind_con_eq (id : Nat) (f : Nat → InfTy) (g : Nat → InfEff) :
    (Ty.con id).bind f g = .con id := rfl
private theorem Ty.bind_app_eq (function argument : InfTy) (f : Nat → InfTy) (g : Nat → InfEff) :
    (Ty.app function argument).bind f g = .app (function.bind f g) (argument.bind f g) := rfl
private theorem Ty.bind_bvar_eq (index : Nat) (f : Nat → InfTy) (g : Nat → InfEff) :
    (Ty.bvar index).bind f g = .bvar index := rfl
private theorem Ty.bind_rigid_eq (level : Nat) (f : Nat → InfTy) (g : Nat → InfEff) :
    (Ty.rigid level).bind f g = .rigid level := rfl
private theorem Ty.bind_var_eq {V W : Type} (id : V) (f : V → Ty W) (g : V → Eff W) :
    (Ty.var id).bind f g = f id := rfl
private theorem Eff.bind_pure (f : Nat → InfTy) (g : Nat → InfEff) :
    (Eff.pure : InfEff).bind f g = .pure := rfl
private theorem Eff.bind_reads (version : InfTy) (f : Nat → InfTy) (g : Nat → InfEff) :
    (Eff.reads version).bind f g = .reads (version.bind f g) := rfl
private theorem Eff.bind_bvar_eq (index : Nat) (f : Nat → InfTy) (g : Nat → InfEff) :
    (Eff.bvar index).bind f g = .bvar index := rfl
private theorem Eff.bind_rigid_eq (level : Nat) (f : Nat → InfTy) (g : Nat → InfEff) :
    (Eff.rigid level).bind f g = .rigid level := rfl
private theorem Eff.bind_var_eq {V W : Type} (id : V) (f : V → Ty W) (g : V → Eff W) :
    (Eff.var id).bind f g = g id := rfl

private theorem Eff.bind_var (effect : Eff V) : effect.bind .var .var = effect := by
  change effect.subst (.ofVars .var .var) = effect
  exact ModelsLib.Ty.Eff.subst_id effect

private theorem Ty.bind_var_eq' (ty : InfTy) : ty.bind .var .var = ty :=
  ModelsLib.Ty.bind_var ty

private theorem Ty.substVar_prim (name : PrimTy) (target : Nat) (replacement : InfTy) :
    (Ty.prim name).substVar target replacement = .prim name := rfl
private theorem Ty.substVar_arrow (domain : InfTy) (mode : Mode) (effect : InfEff) (codomain : InfTy)
    (target : Nat) (replacement : InfTy) :
    (Ty.arrow domain mode effect codomain).substVar target replacement =
      .arrow (domain.substVar target replacement) mode
        (effect.subst (substVarSubst target replacement))
        (codomain.substVar target replacement) := rfl
private theorem Ty.substVar_con (id : Nat) (target : Nat) (replacement : InfTy) :
    (Ty.con id).substVar target replacement = .con id := rfl
private theorem Ty.substVar_app (function argument : InfTy) (target : Nat) (replacement : InfTy) :
    (Ty.app function argument).substVar target replacement =
      .app (function.substVar target replacement) (argument.substVar target replacement) := rfl
private theorem Ty.substVar_bvar (index : Nat) (target : Nat) (replacement : InfTy) :
    (Ty.bvar index).substVar target replacement = .bvar index := rfl
private theorem Ty.substVar_rigid (level : Nat) (target : Nat) (replacement : InfTy) :
    (Ty.rigid level).substVar target replacement = .rigid level := rfl
private theorem Ty.substVar_var (id : Nat) (target : Nat) (replacement : InfTy) :
    (Ty.var id).substVar target replacement = if id = target then replacement else .var id := rfl
private theorem Eff.substVar_pure (target : Nat) (replacement : InfTy) :
    (Eff.pure : InfEff).subst (substVarSubst target replacement) = .pure := rfl
private theorem Eff.substVar_reads (version : InfTy) (target : Nat) (replacement : InfTy) :
    (Eff.reads version).subst (substVarSubst target replacement) =
      .reads (version.substVar target replacement) := rfl
private theorem Eff.substVar_bvar (index : Nat) (target : Nat) (replacement : InfTy) :
    (Eff.bvar index : InfEff).subst (substVarSubst target replacement) = .bvar index := rfl
private theorem Eff.substVar_rigid (level : Nat) (target : Nat) (replacement : InfTy) :
    (Eff.rigid level : InfEff).subst (substVarSubst target replacement) = .rigid level := rfl
private theorem Eff.substVar_var (id : Nat) (target : Nat) (replacement : InfTy) :
    (Eff.var id : InfEff).subst (substVarSubst target replacement) = .var id := rfl

private theorem Ty.substEffVar_prim (name : PrimTy) (target : Nat) (replacement : InfEff) :
    (Ty.prim name).substEffVar target replacement = .prim name := rfl
private theorem Ty.substEffVar_arrow (domain : InfTy) (mode : Mode) (effect : InfEff) (codomain : InfTy)
    (target : Nat) (replacement : InfEff) :
    (Ty.arrow domain mode effect codomain).substEffVar target replacement =
      .arrow (domain.substEffVar target replacement) mode
        (effect.subst (substEffVarSubst target replacement))
        (codomain.substEffVar target replacement) := rfl
private theorem Ty.substEffVar_con (id : Nat) (target : Nat) (replacement : InfEff) :
    (Ty.con id).substEffVar target replacement = .con id := rfl
private theorem Ty.substEffVar_app (function argument : InfTy) (target : Nat) (replacement : InfEff) :
    (Ty.app function argument).substEffVar target replacement =
      .app (function.substEffVar target replacement) (argument.substEffVar target replacement) := rfl
private theorem Ty.substEffVar_bvar (index : Nat) (target : Nat) (replacement : InfEff) :
    (Ty.bvar index).substEffVar target replacement = .bvar index := rfl
private theorem Ty.substEffVar_rigid (level : Nat) (target : Nat) (replacement : InfEff) :
    (Ty.rigid level).substEffVar target replacement = .rigid level := rfl
private theorem Ty.substEffVar_var (id : Nat) (target : Nat) (replacement : InfEff) :
    (Ty.var id).substEffVar target replacement = .var id := rfl
private theorem Eff.substEffVar_pure (target : Nat) (replacement : InfEff) :
    (Eff.pure : InfEff).subst (substEffVarSubst target replacement) = .pure := rfl
private theorem Eff.substEffVar_reads (version : InfTy) (target : Nat) (replacement : InfEff) :
    (Eff.reads version).subst (substEffVarSubst target replacement) =
      .reads (version.substEffVar target replacement) := rfl
private theorem Eff.substEffVar_bvar (index : Nat) (target : Nat) (replacement : InfEff) :
    (Eff.bvar index : InfEff).subst (substEffVarSubst target replacement) = .bvar index := rfl
private theorem Eff.substEffVar_rigid (level : Nat) (target : Nat) (replacement : InfEff) :
    (Eff.rigid level : InfEff).subst (substEffVarSubst target replacement) = .rigid level := rfl
private theorem Eff.substEffVar_var (id : Nat) (target : Nat) (replacement : InfEff) :
    (Eff.var id : InfEff).subst (substEffVarSubst target replacement) =
      if id = target then replacement else .var id := rfl

private theorem Ty.realize_prim (name : PrimTy) (valuation : Valuation) :
    (Ty.prim name).realize valuation = .prim name := rfl
private theorem Ty.realize_arrow (domain : InfTy) (mode : Mode) (effect : InfEff) (codomain : InfTy)
    (valuation : Valuation) :
    (Ty.arrow domain mode effect codomain).realize valuation =
      .arrow (domain.realize valuation) mode (effect.realize valuation)
        (codomain.realize valuation) := rfl
private theorem Ty.realize_con (id : Nat) (valuation : Valuation) :
    (Ty.con id).realize valuation = .con id := rfl
private theorem Ty.realize_app (function argument : InfTy) (valuation : Valuation) :
    (Ty.app function argument).realize valuation =
      .app (function.realize valuation) (argument.realize valuation) := rfl
private theorem Ty.realize_bvar (index : Nat) (valuation : Valuation) :
    (Ty.bvar index).realize valuation = .bvar index := rfl
private theorem Ty.realize_rigid (level : Nat) (valuation : Valuation) :
    (Ty.rigid level).realize valuation = .rigid level := rfl
private theorem Ty.realize_var (id : Nat) (valuation : Valuation) :
    (Ty.var id).realize valuation = valuation.ty id := rfl
private theorem Eff.realize_pure (valuation : Valuation) :
    (Eff.pure : InfEff).realize valuation = .pure := rfl
private theorem Eff.realize_reads (version : InfTy) (valuation : Valuation) :
    (Eff.reads version).realize valuation = .reads (version.realize valuation) := rfl
private theorem Eff.realize_bvar (index : Nat) (valuation : Valuation) :
    (Eff.bvar index : InfEff).realize valuation = .bvar index := rfl
private theorem Eff.realize_rigid (level : Nat) (valuation : Valuation) :
    (Eff.rigid level : InfEff).realize valuation = .rigid level := rfl
private theorem Eff.realize_var (id : Nat) (valuation : Valuation) :
    (Eff.var id : InfEff).realize valuation = valuation.eff id := rfl

private theorem MStore.apply_prim (store : MStore) (name : PrimTy) :
    store.apply (.prim name) = .prim name := rfl
private theorem MStore.apply_arrow (store : MStore) (domain : InfTy) (mode : Mode)
    (effect : InfEff) (codomain : InfTy) :
    store.apply (.arrow domain mode effect codomain) =
      .arrow (store.apply domain) mode (store.applyEff effect) (store.apply codomain) := rfl
private theorem MStore.apply_con (store : MStore) (id : Nat) :
    store.apply (.con id) = .con id := rfl
private theorem MStore.apply_app (store : MStore) (function argument : InfTy) :
    store.apply (.app function argument) = .app (store.apply function) (store.apply argument) := rfl
private theorem MStore.apply_bvar (store : MStore) (index : Nat) :
    store.apply (.bvar index) = .bvar index := rfl
private theorem MStore.apply_rigid (store : MStore) (level : Nat) :
    store.apply (.rigid level) = .rigid level := rfl
private theorem MStore.apply_var (store : MStore) (id : Nat) :
    store.apply (.var id) = (store.lookup id).getD (.var id) := rfl
private theorem MStore.applyEff_pure (store : MStore) :
    store.applyEff (.pure : InfEff) = .pure := rfl
private theorem MStore.applyEff_reads (store : MStore) (version : InfTy) :
    store.applyEff (.reads version) = .reads (store.apply version) := rfl
private theorem MStore.applyEff_bvar (store : MStore) (index : Nat) :
    store.applyEff (.bvar index : InfEff) = .bvar index := rfl
private theorem MStore.applyEff_rigid (store : MStore) (level : Nat) :
    store.applyEff (.rigid level : InfEff) = .rigid level := rfl
private theorem MStore.applyEff_var (store : MStore) (id : Nat) :
    store.applyEff (.var id : InfEff) = (store.lookupEff id).getD (.var id) := rfl

attribute [local simp] Ty.bind_prim Ty.bind_arrow_eq Ty.bind_con_eq Ty.bind_app_eq
  Ty.bind_bvar_eq Ty.bind_rigid_eq Ty.bind_var_eq
  Eff.bind_pure Eff.bind_reads Eff.bind_bvar_eq Eff.bind_rigid_eq Eff.bind_var_eq
  Ty.substVar_prim Ty.substVar_arrow Ty.substVar_con Ty.substVar_app
  Ty.substVar_bvar Ty.substVar_rigid Ty.substVar_var
  Eff.substVar_pure Eff.substVar_reads Eff.substVar_bvar Eff.substVar_rigid Eff.substVar_var
  Ty.substEffVar_prim Ty.substEffVar_arrow Ty.substEffVar_con Ty.substEffVar_app
  Ty.substEffVar_bvar Ty.substEffVar_rigid Ty.substEffVar_var
  Eff.substEffVar_pure Eff.substEffVar_reads Eff.substEffVar_bvar
  Eff.substEffVar_rigid Eff.substEffVar_var
  Ty.realize_prim Ty.realize_arrow Ty.realize_con Ty.realize_app
  Ty.realize_bvar Ty.realize_rigid Ty.realize_var
  Eff.realize_pure Eff.realize_reads Eff.realize_bvar Eff.realize_rigid Eff.realize_var
  MStore.apply_prim MStore.apply_arrow MStore.apply_con MStore.apply_app
  MStore.apply_bvar MStore.apply_rigid MStore.apply_var
  MStore.applyEff_pure MStore.applyEff_reads MStore.applyEff_bvar
  MStore.applyEff_rigid MStore.applyEff_var

/-! ## Store invariants -/

private abbrev MStore.Normalized (store : MStore) : Prop :=
  (∀ (id : Nat) (ty : InfTy), store.lookup id = some ty → ty.Unsolved store) ∧
  (∀ (id : Nat) (effect : InfEff), store.lookupEff id = some effect →
    effect.Unsolved store)

private abbrev MStore.Leveled (store : MStore) : Prop :=
  ∀ (id : Nat) (entry : MEntry) (sol : MSolution), store[id]? = some entry →
    entry.solution = some sol →
    sol.WF entry.level ∧ sol.LevelBounded store entry.level

private abbrev MStore.Allocates (store : MStore) : Prop :=
  (∀ (id : Nat) (ty : InfTy), store.lookup id = some ty → ty.Allocated store) ∧
  (∀ (id : Nat) (effect : InfEff), store.lookupEff id = some effect →
    effect.Allocated store)

private theorem MStore.safe_normalized {store : MStore} (safe : store.Safe) :
    store.Normalized :=
  ⟨safe.normalized, safe.normalizedEff⟩

private theorem MStore.safe_leveled {store : MStore} (safe : store.Safe) :
    store.Leveled := safe.leveled

private theorem MStore.safe_allocates {store : MStore} (safe : store.Safe) :
    store.Allocates :=
  ⟨safe.allocated, safe.allocatedEff⟩

private theorem MStore.normalized_type {store : MStore} (norm : store.Normalized)
    {id : Nat} {ty : InfTy} (lookup : store.lookup id = some ty) : ty.Unsolved store :=
  norm.1 id ty lookup

private theorem MStore.normalized_effect {store : MStore} (norm : store.Normalized)
    {id : Nat} {effect : InfEff} (lookup : store.lookupEff id = some effect) :
    effect.Unsolved store :=
  norm.2 id effect lookup



/-! ## Variables of substitutions -/

private theorem Ty.mem_vars_of_mem_typeVars {ty : Ty V} {id : V} (h : id ∈ ty.typeVars) :
    id ∈ ty.vars := by
  have := (ModelsLib.Ty.mem_vars_bind (ty := ty) (f := fun v => Ty.var v) (g := fun v => Eff.var v)
    (w := id)).mpr (Or.inl ⟨id, h, by simp [Ty.vars]⟩)
  rwa [ModelsLib.Ty.bind_var] at this

private theorem Ty.mem_vars_of_mem_effectVars {ty : Ty V} {id : V} (h : id ∈ ty.effectVars) :
    id ∈ ty.vars := by
  have := (ModelsLib.Ty.mem_vars_bind (ty := ty) (f := fun v => Ty.var v) (g := fun v => Eff.var v)
    (w := id)).mpr (Or.inr ⟨id, h, by simp [Eff.vars]⟩)
  rwa [ModelsLib.Ty.bind_var] at this

private theorem Eff.mem_vars_of_mem_typeVars {effect : Eff V} {id : V}
    (h : id ∈ effect.typeVars) : id ∈ effect.vars := by
  have := (ModelsLib.Ty.Eff.mem_vars_bind (effect := effect) (f := fun v => Ty.var v)
    (g := fun v => Eff.var v) (w := id)).mpr (Or.inl ⟨id, h, by simp [Ty.vars]⟩)
  rwa [Eff.bind_var] at this

private theorem Eff.mem_vars_of_mem_effectVars {effect : Eff V} {id : V}
    (h : id ∈ effect.effectVars) : id ∈ effect.vars := by
  have := (ModelsLib.Ty.Eff.mem_vars_bind (effect := effect) (f := fun v => Ty.var v)
    (g := fun v => Eff.var v) (w := id)).mpr (Or.inr ⟨id, h, by simp [Eff.vars]⟩)
  rwa [Eff.bind_var] at this

private theorem Ty.substVar_bind (ty : InfTy) (target : Nat) (replacement : InfTy) :
    ty.substVar target replacement =
      ty.bind (fun v => if v = target then replacement else .var v) (fun v => Eff.var v) := rfl

private theorem Eff.substVar_bind (effect : InfEff) (target : Nat) (replacement : InfTy) :
    effect.subst (substVarSubst target replacement) =
      effect.bind (fun v => if v = target then replacement else .var v) (fun v => Eff.var v) := rfl

private theorem Ty.substEffVar_bind (ty : InfTy) (target : Nat) (replacement : InfEff) :
    ty.substEffVar target replacement =
      ty.bind (fun v => Ty.var v) (fun v => if v = target then replacement else .var v) := rfl

private theorem Eff.substEffVar_bind (effect : InfEff) (target : Nat) (replacement : InfEff) :
    effect.subst (substEffVarSubst target replacement) =
      effect.bind (fun v => Ty.var v) (fun v => if v = target then replacement else .var v) := rfl

private theorem Ty.mem_vars_substVar {ty replacement : InfTy} {target id : Nat}
    (member : id ∈ (ty.substVar target replacement).vars) :
    id ∈ ty.vars ∨ id ∈ replacement.vars := by
  rw [Ty.substVar_bind] at member
  rw [ModelsLib.Ty.mem_vars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · have : id = v := by simpa [h, Ty.vars] using hw
      subst this
      exact Or.inl (Ty.mem_vars_of_mem_typeVars hv)
  · have : id = v := by simpa [Eff.vars] using hw
    subst this
    exact Or.inl (Ty.mem_vars_of_mem_effectVars hv)

private theorem Eff.mem_vars_substVar {effect : InfEff} {replacement : InfTy} {target id : Nat}
    (member : id ∈ (effect.subst (substVarSubst target replacement)).vars) :
    id ∈ effect.vars ∨ id ∈ replacement.vars := by
  rw [Eff.substVar_bind] at member
  rw [ModelsLib.Ty.Eff.mem_vars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · have : id = v := by simpa [h, Ty.vars] using hw
      subst this
      exact Or.inl (Eff.mem_vars_of_mem_typeVars hv)
  · have : id = v := by simpa [Eff.vars] using hw
    subst this
    exact Or.inl (Eff.mem_vars_of_mem_effectVars hv)

private theorem Ty.mem_vars_substVar_subset {previous replacement : InfTy} {target id : Nat}
    (member : id ∈ (previous.substVar target replacement).vars) :
    id ∈ previous.vars ∨ (target ∈ previous.vars ∧ id ∈ replacement.vars) := by
  rw [Ty.substVar_bind] at member
  rw [ModelsLib.Ty.mem_vars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · by_cases h : v = target
    · subst h
      exact Or.inr ⟨Ty.mem_vars_of_mem_typeVars hv, by simpa using hw⟩
    · have : id = v := by simpa [h, Ty.vars] using hw
      subst this
      exact Or.inl (Ty.mem_vars_of_mem_typeVars hv)
  · have : id = v := by simpa [Eff.vars] using hw
    subst this
    exact Or.inl (Ty.mem_vars_of_mem_effectVars hv)

private theorem Eff.mem_vars_substVar_subset {previous : InfEff} {replacement : InfTy} {target id : Nat}
    (member : id ∈ (previous.subst (substVarSubst target replacement)).vars) :
    id ∈ previous.vars ∨ (target ∈ previous.vars ∧ id ∈ replacement.vars) := by
  rw [Eff.substVar_bind] at member
  rw [ModelsLib.Ty.Eff.mem_vars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · by_cases h : v = target
    · subst h
      exact Or.inr ⟨Eff.mem_vars_of_mem_typeVars hv, by simpa using hw⟩
    · have : id = v := by simpa [h, Ty.vars] using hw
      subst this
      exact Or.inl (Eff.mem_vars_of_mem_typeVars hv)
  · have : id = v := by simpa [Eff.vars] using hw
    subst this
    exact Or.inl (Eff.mem_vars_of_mem_effectVars hv)

private theorem Ty.mem_vars_substEffVar {ty : InfTy} {target id : Nat}
    (replacement' : InfEff) (member : id ∈ (ty.substEffVar target replacement').vars) :
    id ∈ ty.vars ∨ id ∈ replacement'.vars := by
  rw [Ty.substEffVar_bind] at member
  rw [ModelsLib.Ty.mem_vars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · have : id = v := by simpa [Ty.vars] using hw
    subst this
    exact Or.inl (Ty.mem_vars_of_mem_typeVars hv)
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · have : id = v := by simpa [h, Eff.vars] using hw
      subst this
      exact Or.inl (Ty.mem_vars_of_mem_effectVars hv)

private theorem Eff.mem_vars_substEffVar {effect replacement : InfEff} {target id : Nat}
    (member : id ∈ (effect.subst (substEffVarSubst target replacement)).vars) :
    id ∈ effect.vars ∨ id ∈ replacement.vars := by
  rw [Eff.substEffVar_bind] at member
  rw [ModelsLib.Ty.Eff.mem_vars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · have : id = v := by simpa [Ty.vars] using hw
    subst this
    exact Or.inl (Eff.mem_vars_of_mem_typeVars hv)
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · have : id = v := by simpa [h, Eff.vars] using hw
      subst this
      exact Or.inl (Eff.mem_vars_of_mem_effectVars hv)

private theorem Ty.mem_vars_substEffVar_subset {previous : InfTy} {replacement : InfEff}
    {target id : Nat}
    (member : id ∈ (previous.substEffVar target replacement).vars) :
    id ∈ previous.vars ∨ (target ∈ previous.vars ∧ id ∈ replacement.vars) := by
  rw [Ty.substEffVar_bind] at member
  rw [ModelsLib.Ty.mem_vars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · have : id = v := by simpa [Ty.vars] using hw
    subst this
    exact Or.inl (Ty.mem_vars_of_mem_typeVars hv)
  · by_cases h : v = target
    · subst h
      exact Or.inr ⟨Ty.mem_vars_of_mem_effectVars hv, by simpa using hw⟩
    · have : id = v := by simpa [h, Eff.vars] using hw
      subst this
      exact Or.inl (Ty.mem_vars_of_mem_effectVars hv)

private theorem Eff.mem_vars_substEffVar_subset {previous replacement : InfEff} {target id : Nat}
    (member : id ∈ (previous.subst (substEffVarSubst target replacement)).vars) :
    id ∈ previous.vars ∨ (target ∈ previous.vars ∧ id ∈ replacement.vars) := by
  rw [Eff.substEffVar_bind] at member
  rw [ModelsLib.Ty.Eff.mem_vars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · have : id = v := by simpa [Ty.vars] using hw
    subst this
    exact Or.inl (Eff.mem_vars_of_mem_typeVars hv)
  · by_cases h : v = target
    · subst h
      exact Or.inr ⟨Eff.mem_vars_of_mem_effectVars hv, by simpa using hw⟩
    · have : id = v := by simpa [h, Eff.vars] using hw
      subst this
      exact Or.inl (Eff.mem_vars_of_mem_effectVars hv)

private theorem Ty.substVar_eq_self_of_not_mem {ty : InfTy} {target : Nat} {replacement : InfTy}
    (absent : target ∉ ty.vars) :
    ty.substVar target replacement = ty := by
  rw [Ty.substVar_bind]
  trans ty.bind .var .var
  · apply ModelsLib.Ty.bind_congr
    · intro v hv
      have different : v ≠ target := fun same => absent (same ▸ Ty.mem_vars_of_mem_typeVars hv)
      simp [different]
    · intro v hv
      rfl
  · exact ModelsLib.Ty.bind_var ty

private theorem Eff.substVar_eq_self_of_not_mem {effect : InfEff} {target : Nat}
    {replacement : InfTy} (absent : target ∉ effect.vars) :
    effect.subst (substVarSubst target replacement) = effect := by
  rw [Eff.substVar_bind]
  trans effect.bind .var .var
  · apply ModelsLib.Ty.Eff.bind_congr
    · intro v hv
      have different : v ≠ target := fun same => absent (same ▸ Eff.mem_vars_of_mem_typeVars hv)
      simp [different]
    · intro v hv
      rfl
  · exact Eff.bind_var effect

private theorem Ty.substEffVar_eq_self_of_not_mem {ty : InfTy} {target : Nat}
    {replacement : InfEff} (absent : target ∉ ty.vars) :
    ty.substEffVar target replacement = ty := by
  rw [Ty.substEffVar_bind]
  trans ty.bind .var .var
  · apply ModelsLib.Ty.bind_congr
    · intro v hv
      rfl
    · intro v hv
      have different : v ≠ target := fun same => absent (same ▸ Ty.mem_vars_of_mem_effectVars hv)
      simp [different]
  · exact ModelsLib.Ty.bind_var ty

private theorem Eff.substEffVar_eq_self_of_not_mem {effect : InfEff} {target : Nat}
    {replacement : InfEff} (absent : target ∉ effect.vars) :
    effect.subst (substEffVarSubst target replacement) = effect := by
  rw [Eff.substEffVar_bind]
  trans effect.bind .var .var
  · apply ModelsLib.Ty.Eff.bind_congr
    · intro v hv
      rfl
    · intro v hv
      have different : v ≠ target := fun same => absent (same ▸ Eff.mem_vars_of_mem_effectVars hv)
      simp [different]
  · exact Eff.bind_var effect

/-! ## Substitution preserves well-formedness -/

private theorem Ty.substVar_wf {ty replacement : InfTy} {level target : Nat}
    (typeWf : ty.WF level) (replacementWf : replacement.WF level) :
    (ty.substVar target replacement).WF level := by
  rw [Ty.substVar_bind]
  refine ModelsLib.Ty.scoped_bind typeWf ?_ ?_
  · intro v _
    by_cases selected : v = target
    · simp [selected, replacementWf]
    · simp [Ty.Scoped, selected]
  · intro v _
    simp [Eff.Scoped]

private theorem Eff.substVar_wf {effect : InfEff} {replacement : InfTy} {level target : Nat}
    (effectWf : effect.WF level) (replacementWf : replacement.WF level) :
    (effect.subst (substVarSubst target replacement)).WF level := by
  rw [Eff.substVar_bind]
  refine ModelsLib.Ty.Eff.scoped_bind effectWf ?_ ?_
  · intro v _
    by_cases selected : v = target
    · simp [selected, replacementWf]
    · simp [Ty.Scoped, selected]
  · intro v _
    simp [Eff.Scoped]

private theorem Ty.substEffVar_wf {ty : InfTy} {replacement : InfEff} {level target : Nat}
    (typeWf : ty.WF level) (replacementWf : replacement.WF level) :
    (ty.substEffVar target replacement).WF level := by
  rw [Ty.substEffVar_bind]
  refine ModelsLib.Ty.scoped_bind typeWf ?_ ?_
  · intro v _
    simp [Ty.Scoped]
  · intro v _
    by_cases selected : v = target
    · simp [selected, replacementWf]
    · simp [Eff.Scoped, selected]

private theorem Eff.substEffVar_wf {effect : InfEff} {replacement : InfEff} {level target : Nat}
    (effectWf : effect.WF level) (replacementWf : replacement.WF level) :
    (effect.subst (substEffVarSubst target replacement)).WF level := by
  rw [Eff.substEffVar_bind]
  refine ModelsLib.Ty.Eff.scoped_bind effectWf ?_ ?_
  · intro v _
    simp [Ty.Scoped]
  · intro v _
    by_cases selected : v = target
    · simp [selected, replacementWf]
    · simp [Eff.Scoped, selected]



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

private theorem MStore.lookup_solveWith_of_ne (store : MStore) (id j : Nat) (solution : MSolution)
    (σ : Ty.Subst Nat Nat) (vars : List Nat) (different : j ≠ id) :
    (store.solveWith id solution σ vars).lookup j =
      (store.lookup j).map (·.subst σ) := by
  unfold MStore.lookup
  rw [MStore.solveWith_getElem?]
  cases h : store[j]? with
  | none => simp
  | some entry =>
      simp only [Option.map_some]
      by_cases same : j = id
      · contradiction
      · simp only [same, if_false]
        cases hsol : entry.solution with
        | none => simp [hsol]
        | some sol =>
            cases sol <;> simp [hsol, MSolution.subst]

private theorem MStore.lookupEff_solveWith_of_ne (store : MStore) (id j : Nat)
    (solution : MSolution) (σ : Ty.Subst Nat Nat) (vars : List Nat) (different : j ≠ id) :
    (store.solveWith id solution σ vars).lookupEff j =
      (store.lookupEff j).map (·.subst σ) := by
  unfold MStore.lookupEff
  rw [MStore.solveWith_getElem?]
  cases h : store[j]? with
  | none => simp
  | some entry =>
      simp only [Option.map_some]
      by_cases same : j = id
      · contradiction
      · simp only [same, if_false]
        cases hsol : entry.solution with
        | none => simp [hsol]
        | some sol =>
            cases sol <;> simp [hsol, MSolution.subst]

private theorem MStore.lookup_solveWith_self_type (store : MStore) (id : Nat) (ty : InfTy)
    (σ : Ty.Subst Nat Nat) (vars : List Nat) {e : MEntry} (entry : store[id]? = some e) :
    (store.solveWith id (.type ty) σ vars).lookup id = some ty := by
  unfold MStore.lookup
  rw [MStore.solveWith_getElem?]
  simp [entry]

private theorem MStore.lookupEff_solveWith_self_effect (store : MStore) (id : Nat) (effect : InfEff)
    (σ : Ty.Subst Nat Nat) (vars : List Nat) {e : MEntry} (entry : store[id]? = some e) :
    (store.solveWith id (.effect effect) σ vars).lookupEff id = some effect := by
  unfold MStore.lookupEff
  rw [MStore.solveWith_getElem?]
  simp [entry]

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

/-! ## `solve` and `solveEff` are `solveWith` -/

private theorem MStore.solve_eq_solveWith (store : MStore) (id : Nat) (ty : InfTy) :
    store.solve id ty =
      store.solveWith id (.type ty) (substVarSubst id ty) ty.vars := rfl

private theorem MStore.solveEff_eq_solveWith (store : MStore) (id : Nat) (effect : InfEff) :
    store.solveEff id effect =
      store.solveWith id (.effect effect) (substEffVarSubst id effect) effect.vars := rfl

private theorem MStore.solve_length (store : MStore) (id : Nat) (ty : InfTy) :
    (store.solve id ty).length = store.length := by
  rw [MStore.solve_eq_solveWith]; exact MStore.solveWith_length _ _ _ _ _

private theorem MStore.solveEff_length (store : MStore) (id : Nat) (effect : InfEff) :
    (store.solveEff id effect).length = store.length := by
  rw [MStore.solveEff_eq_solveWith]; exact MStore.solveWith_length _ _ _ _ _

private theorem MStore.lookup_solve_of_ne (store : MStore) (id j : Nat) (ty : InfTy)
    (different : j ≠ id) :
    (store.solve id ty).lookup j = (store.lookup j).map (·.substVar id ty) := by
  rw [MStore.solve_eq_solveWith]
  simpa [Ty.substVar] using
    MStore.lookup_solveWith_of_ne store id j (.type ty) (substVarSubst id ty) ty.vars different

private theorem MStore.lookupEff_solve_of_ne (store : MStore) (id j : Nat) (ty : InfTy)
    (different : j ≠ id) :
    (store.solve id ty).lookupEff j =
      (store.lookupEff j).map (fun e => e.subst (substVarSubst id ty)) := by
  rw [MStore.solve_eq_solveWith]
  exact MStore.lookupEff_solveWith_of_ne store id j (.type ty) (substVarSubst id ty) ty.vars different

private theorem MStore.lookupEff_solveEff_of_ne (store : MStore) (id j : Nat) (effect : InfEff)
    (different : j ≠ id) :
    (store.solveEff id effect).lookupEff j =
      (store.lookupEff j).map (fun e => e.subst (substEffVarSubst id effect)) := by
  rw [MStore.solveEff_eq_solveWith]
  simpa [Ty.substEffVar] using
    MStore.lookupEff_solveWith_of_ne store id j (.effect effect)
      (substEffVarSubst id effect) effect.vars different

private theorem MStore.lookup_solveEff_of_ne (store : MStore) (id j : Nat) (effect : InfEff)
    (different : j ≠ id) :
    (store.solveEff id effect).lookup j =
      (store.lookup j).map (fun ty => ty.substEffVar id effect) := by
  rw [MStore.solveEff_eq_solveWith]
  exact MStore.lookup_solveWith_of_ne store id j (.effect effect)
    (substEffVarSubst id effect) effect.vars different

private theorem MStore.lookup_solve_self (store : MStore) (id : Nat) (ty : InfTy)
    {e : MEntry} (entry : store[id]? = some e) :
    (store.solve id ty).lookup id = some ty := by
  rw [MStore.solve_eq_solveWith]
  exact MStore.lookup_solveWith_self_type store id ty (substVarSubst id ty) ty.vars entry

private theorem MStore.lookupEff_solveEff_self (store : MStore) (id : Nat) (effect : InfEff)
    {e : MEntry} (entry : store[id]? = some e) :
    (store.solveEff id effect).lookupEff id = some effect := by
  rw [MStore.solveEff_eq_solveWith]
  exact MStore.lookupEff_solveWith_self_effect store id effect
    (substEffVarSubst id effect) effect.vars entry

private theorem MStore.levelOf_solve (store : MStore) (id j : Nat) (ty : InfTy) :
    (store.solve id ty).levelOf j =
      if j = id then store.levelOf id
      else if j ∈ ty.vars then min (store.levelOf j) (store.levelOf id)
      else store.levelOf j := by
  rw [MStore.solve_eq_solveWith]
  exact MStore.levelOf_solveWith store id j (.type ty) (substVarSubst id ty) ty.vars

private theorem MStore.levelOf_solveEff (store : MStore) (id j : Nat) (effect : InfEff) :
    (store.solveEff id effect).levelOf j =
      if j = id then store.levelOf id
      else if j ∈ effect.vars then min (store.levelOf j) (store.levelOf id)
      else store.levelOf j := by
  rw [MStore.solveEff_eq_solveWith]
  exact MStore.levelOf_solveWith store id j (.effect effect)
    (substEffVarSubst id effect) effect.vars

private theorem MStore.levelOf_solve_le (store : MStore) (id j : Nat) (ty : InfTy) :
    (store.solve id ty).levelOf j ≤ store.levelOf j := by
  rw [MStore.solve_eq_solveWith]
  exact MStore.levelOf_solveWith_le store id j (.type ty) (substVarSubst id ty) ty.vars

private theorem MStore.levelOf_solveEff_le (store : MStore) (id j : Nat) (effect : InfEff) :
    (store.solveEff id effect).levelOf j ≤ store.levelOf j := by
  rw [MStore.solveEff_eq_solveWith]
  exact MStore.levelOf_solveWith_le store id j (.effect effect)
    (substEffVarSubst id effect) effect.vars

private theorem MStore.canBind_iff {store : MStore} {id : Nat} {ty : InfTy} :
    store.canBind id ty = true ↔
      ∃ entry, store[id]? = some entry ∧ entry.sort = .type ∧ entry.solution = none ∧
        ty.vars.contains id = false ∧ ty.WF entry.level := by
  unfold MStore.canBind
  cases h : store[id]? with
  | none => simp
  | some entry =>
      simp only [h, Bool.and_eq_true, Option.isNone_iff_eq_none,
        decide_eq_true_eq, Bool.not_eq_true]
      constructor
      · rintro ⟨⟨⟨hsort, hsol⟩, hocc⟩, hscoped⟩
        exact ⟨entry, rfl, by simpa using hsort, hsol, by simpa using hocc, hscoped⟩
      · rintro ⟨entry', hentry, hsort, hsol, hocc, hscoped⟩
        have entryEq : entry' = entry := (Option.some.inj hentry).symm
        subst entryEq
        exact ⟨⟨⟨by simpa using hsort, hsol⟩, by rw [hocc]; rfl⟩, hscoped⟩

private theorem MStore.canBindEff_iff {store : MStore} {id : Nat} {effect : InfEff} :
    store.canBindEff id effect = true ↔
      ∃ entry, store[id]? = some entry ∧ entry.sort = .effect ∧ entry.solution = none ∧
        effect.vars.contains id = false ∧ effect.WF entry.level := by
  unfold MStore.canBindEff
  cases h : store[id]? with
  | none => simp
  | some entry =>
      simp only [h, Bool.and_eq_true, Option.isNone_iff_eq_none,
        decide_eq_true_eq, Bool.not_eq_true]
      constructor
      · rintro ⟨⟨⟨hsort, hsol⟩, hocc⟩, hscoped⟩
        exact ⟨entry, rfl, by simpa using hsort, hsol, by simpa using hocc, hscoped⟩
      · rintro ⟨entry', hentry, hsort, hsol, hocc, hscoped⟩
        have entryEq : entry' = entry := (Option.some.inj hentry).symm
        subst entryEq
        exact ⟨⟨⟨by simpa using hsort, hsol⟩, by rw [hocc]; rfl⟩, hscoped⟩

private theorem MStore.not_mem_vars_of_canBind {store : MStore} {id : Nat} {ty : InfTy}
    (guard : store.canBind id ty = true) : id ∉ ty.vars := by
  obtain ⟨_, _, _, _, hocc, _⟩ := MStore.canBind_iff.mp guard
  intro member
  have htrue := (List.contains_iff_mem).mpr member
  rw [hocc] at htrue
  exact nomatch htrue

private theorem MStore.not_mem_vars_of_canBindEff {store : MStore} {id : Nat} {effect : InfEff}
    (guard : store.canBindEff id effect = true) : id ∉ effect.vars := by
  obtain ⟨_, _, _, _, hocc, _⟩ := MStore.canBindEff_iff.mp guard
  intro member
  have htrue := (List.contains_iff_mem).mpr member
  rw [hocc] at htrue
  exact nomatch htrue

private theorem MStore.unsolved_solve_lt (store : MStore) (id : Nat) (ty : InfTy)
    {e : MEntry} (entry : store[id]? = some e) (hsol : e.solution = none) :
    (store.solve id ty).unsolved < store.unsolved := by
  rw [MStore.solve_eq_solveWith]
  exact MStore.unsolved_solveWith_lt store id (.type ty) (substVarSubst id ty) ty.vars entry hsol

private theorem MStore.unsolved_solveEff_lt (store : MStore) (id : Nat) (effect : InfEff)
    {e : MEntry} (entry : store[id]? = some e) (hsol : e.solution = none) :
    (store.solveEff id effect).unsolved < store.unsolved := by
  rw [MStore.solveEff_eq_solveWith]
  exact MStore.unsolved_solveWith_lt store id (.effect effect)
    (substEffVarSubst id effect) effect.vars entry hsol

private theorem MStore.unsolved_solve_lt_of_canBind {store : MStore} {id : Nat} {ty : InfTy}
    (guard : store.canBind id ty = true) :
    (store.solve id ty).unsolved < store.unsolved := by
  obtain ⟨entry, hentry, _, hsol, _, _⟩ := MStore.canBind_iff.mp guard
  exact MStore.unsolved_solve_lt store id ty hentry hsol

private theorem MStore.unsolved_solveEff_lt_of_canBindEff {store : MStore} {id : Nat}
    {effect : InfEff} (guard : store.canBindEff id effect = true) :
    (store.solveEff id effect).unsolved < store.unsolved := by
  obtain ⟨entry, hentry, _, hsol, _, _⟩ := MStore.canBindEff_iff.mp guard
  exact MStore.unsolved_solveEff_lt store id effect hentry hsol



/-! ## Variables of substituted types and effects, by sort -/

private theorem Ty.typeVars_substVar_subset {ty replacement : InfTy} {target id : Nat}
    (member : id ∈ (ty.substVar target replacement).typeVars) :
    (id ∈ ty.typeVars ∧ id ≠ target) ∨ id ∈ replacement.typeVars := by
  rw [Ty.substVar_bind] at member
  rw [ModelsLib.Ty.mem_typeVars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · have : id = v := by simpa [h, Ty.typeVars] using hw
      exact Or.inl ⟨this ▸ hv, by omega⟩
  · simp [Eff.typeVars] at hw

private theorem Ty.effectVars_substVar_subset {ty replacement : InfTy} {target id : Nat}
    (member : id ∈ (ty.substVar target replacement).effectVars) :
    id ∈ ty.effectVars ∨ id ∈ replacement.effectVars := by
  rw [Ty.substVar_bind] at member
  rw [ModelsLib.Ty.mem_effectVars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · exact False.elim (by simpa [h, Ty.effectVars] using hw)
  · have : id = v := by simpa [Eff.effectVars] using hw
    exact Or.inl (this ▸ hv)

private theorem Eff.typeVars_substVar_subset {effect : InfEff} {replacement : InfTy} {target id : Nat}
    (member : id ∈ (effect.subst (substVarSubst target replacement)).typeVars) :
    (id ∈ effect.typeVars ∧ id ≠ target) ∨ id ∈ replacement.typeVars := by
  rw [Eff.substVar_bind] at member
  rw [ModelsLib.Ty.Eff.mem_typeVars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · have : id = v := by simpa [h, Ty.typeVars] using hw
      exact Or.inl ⟨this ▸ hv, by omega⟩
  · simp [Eff.typeVars] at hw

private theorem Eff.effectVars_substVar_subset {effect : InfEff} {replacement : InfTy} {target id : Nat}
    (member : id ∈ (effect.subst (substVarSubst target replacement)).effectVars) :
    id ∈ effect.effectVars ∨ id ∈ replacement.effectVars := by
  rw [Eff.substVar_bind] at member
  rw [ModelsLib.Ty.Eff.mem_effectVars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · exact False.elim (by simpa [h, Ty.effectVars] using hw)
  · have : id = v := by simpa [Eff.effectVars] using hw
    exact Or.inl (this ▸ hv)

private theorem Ty.typeVars_substEffVar_subset {ty : InfTy} {replacement : InfEff}
    {target id : Nat} (member : id ∈ (ty.substEffVar target replacement).typeVars) :
    id ∈ ty.typeVars ∨ id ∈ replacement.typeVars := by
  rw [Ty.substEffVar_bind] at member
  rw [ModelsLib.Ty.mem_typeVars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · have : id = v := by simpa [Ty.typeVars] using hw
    exact Or.inl (this ▸ hv)
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · exact False.elim (by simpa [h, Eff.typeVars] using hw)

private theorem Ty.effectVars_substEffVar_subset {ty : InfTy} {replacement : InfEff}
    {target id : Nat} (member : id ∈ (ty.substEffVar target replacement).effectVars) :
    (id ∈ ty.effectVars ∧ id ≠ target) ∨ id ∈ replacement.effectVars := by
  rw [Ty.substEffVar_bind] at member
  rw [ModelsLib.Ty.mem_effectVars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · simp [Ty.effectVars] at hw
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · have : id = v := by simpa [h, Eff.effectVars] using hw
      exact Or.inl ⟨this ▸ hv, by omega⟩

private theorem Eff.typeVars_substEffVar_subset {effect : InfEff} {replacement : InfEff}
    {target id : Nat} (member : id ∈ (effect.subst (substEffVarSubst target replacement)).typeVars) :
    id ∈ effect.typeVars ∨ id ∈ replacement.typeVars := by
  rw [Eff.substEffVar_bind] at member
  rw [ModelsLib.Ty.Eff.mem_typeVars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · have : id = v := by simpa [Ty.typeVars] using hw
    exact Or.inl (this ▸ hv)
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · exact False.elim (by simpa [h, Eff.typeVars] using hw)

private theorem Eff.effectVars_substEffVar_subset {effect replacement : InfEff} {target id : Nat}
    (member : id ∈ (effect.subst (substEffVarSubst target replacement)).effectVars) :
    (id ∈ effect.effectVars ∧ id ≠ target) ∨ id ∈ replacement.effectVars := by
  rw [Eff.substEffVar_bind] at member
  rw [ModelsLib.Ty.Eff.mem_effectVars_bind] at member
  rcases member with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · simp [Ty.effectVars] at hw
  · by_cases h : v = target
    · exact Or.inr (by simpa [h] using hw)
    · have : id = v := by simpa [h, Eff.effectVars] using hw
      exact Or.inl ⟨this ▸ hv, by omega⟩



/-! ## Resolved stores -/

private theorem MStore.apply_eq_self_of_unsolved {store : MStore} {ty : InfTy}
    (unsolved : ty.Unsolved store) : store.apply ty = ty := by
  rw [MStore.apply, MStore.subst]
  change Ty.bind ty (fun id => (store.lookup id).getD (.var id))
      (fun id => (store.lookupEff id).getD (.var id)) = ty
  trans Ty.bind ty .var .var
  · apply ModelsLib.Ty.bind_congr
    · intro v hv
      simp [unsolved.1 v hv]
    · intro v hv
      simp [unsolved.2 v hv]
  · exact ModelsLib.Ty.bind_var ty

private theorem MStore.applyEff_eq_self_of_unsolved {store : MStore} {effect : InfEff}
    (unsolved : effect.Unsolved store) : store.applyEff effect = effect := by
  rw [MStore.applyEff, MStore.subst]
  change Eff.bind effect (fun id => (store.lookup id).getD (.var id))
      (fun id => (store.lookupEff id).getD (.var id)) = effect
  trans Eff.bind effect .var .var
  · apply ModelsLib.Ty.Eff.bind_congr
    · intro v hv
      simp [unsolved.1 v hv]
    · intro v hv
      simp [unsolved.2 v hv]
  · exact Eff.bind_var effect

private theorem MStore.lookup_none_of_apply_var_eq {store : MStore}
    (norm : store.Normalized) {id : Nat}
    (equal : store.apply (.var id) = .var id) : store.lookup id = none := by
  cases lookupEq : store.lookup id with
  | none => rfl
  | some replacement =>
      have applied : store.apply (.var id) = replacement := by
        rw [MStore.apply_var, lookupEq]; rfl
      have replacementEq : replacement = .var id := by
        rw [applied] at equal
        exact equal
      have member : id ∈ (Ty.var id).typeVars := by simp [Ty.typeVars]
      have noneLookup := (norm.1 id replacement lookupEq).1 id (replacementEq ▸ member)
      rw [lookupEq] at noneLookup
      exact nomatch noneLookup

private theorem MStore.lookupEff_none_of_applyEff_var_eq {store : MStore}
    (norm : store.Normalized) {id : Nat}
    (equal : store.applyEff (.var id) = .var id) : store.lookupEff id = none := by
  cases lookupEq : store.lookupEff id with
  | none => rfl
  | some replacement =>
      have applied : store.applyEff (.var id) = replacement := by
        rw [MStore.applyEff_var, lookupEq]; rfl
      have replacementEq : replacement = .var id := by
        rw [applied] at equal
        exact equal
      have member : id ∈ (Eff.var id).effectVars := by simp [Eff.effectVars]
      have noneLookup := (norm.2 id replacement lookupEq).2 id (replacementEq ▸ member)
      rw [lookupEq] at noneLookup
      exact nomatch noneLookup

mutual
private theorem MStore.apply_idem {store : MStore} (norm : store.Normalized) :
    ∀ ty : InfTy, store.apply (store.apply ty) = store.apply ty
  | .prim _ => rfl
  | .bvar _ => rfl
  | .rigid _ => rfl
  | .con _ => rfl
  | .var id => by
      rw [MStore.apply_var]
      cases lookupEq : store.lookup id with
      | none => simp [MStore.apply_var, lookupEq]
      | some replacement =>
          change store.apply replacement = replacement
          exact MStore.apply_eq_self_of_unsolved (norm.1 id replacement lookupEq)
  | .arrow domain mode effect codomain => by
      rw [MStore.apply_arrow, MStore.apply_arrow]
      rw [MStore.apply_idem norm domain, MStore.applyEff_idem norm effect,
        MStore.apply_idem norm codomain]
  | .app function argument => by
      rw [MStore.apply_app, MStore.apply_app]
      rw [MStore.apply_idem norm function, MStore.apply_idem norm argument]

private theorem MStore.applyEff_idem {store : MStore} (norm : store.Normalized) :
    ∀ effect : InfEff, store.applyEff (store.applyEff effect) = store.applyEff effect
  | .pure => rfl
  | .bvar _ => rfl
  | .rigid _ => rfl
  | .reads version => by
      rw [MStore.applyEff_reads, MStore.applyEff_reads]
      rw [MStore.apply_idem norm version]
  | .var id => by
      rw [MStore.applyEff_var]
      cases lookupEq : store.lookupEff id with
      | none => simp [MStore.applyEff_var, lookupEq]
      | some replacement =>
          change store.applyEff replacement = replacement
          exact MStore.applyEff_eq_self_of_unsolved (norm.2 id replacement lookupEq)
end



private theorem MStore.lookupEff_solve_self (store : MStore) (id : Nat) (ty : InfTy)
    {e : MEntry} (entry : store[id]? = some e) :
    (store.solve id ty).lookupEff id = none := by
  unfold MStore.lookupEff
  rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?]
  simp [entry]

private theorem MStore.lookup_solveEff_self (store : MStore) (id : Nat) (effect : InfEff)
    {e : MEntry} (entry : store[id]? = some e) :
    (store.solveEff id effect).lookup id = none := by
  unfold MStore.lookup
  rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?]
  simp [entry]

mutual
private theorem MStore.lookup_none_of_resolved_type {store : MStore} {ty : InfTy}
    (norm : store.Normalized) (resolved : store.apply ty = ty) {id : Nat}
    (member : id ∈ ty.typeVars) : store.lookup id = none := by
  cases ty with
  | prim | bvar | rigid | con => simp [Ty.typeVars] at member
  | var other =>
      have same : id = other := by simpa [Ty.typeVars] using member
      subst same
      exact MStore.lookup_none_of_apply_var_eq norm resolved
  | arrow domain mode effect codomain =>
      have split : id ∈ domain.typeVars ∨ id ∈ effect.typeVars ∨ id ∈ codomain.typeVars := by
        simpa [Ty.typeVars, List.mem_append] using member
      have components : store.apply domain = domain ∧ store.applyEff effect = effect ∧
          store.apply codomain = codomain := by
        simpa [MStore.apply_arrow, Ty.arrow.injEq] using resolved
      rcases split with inside | inside | inside
      · exact MStore.lookup_none_of_resolved_type norm components.1 inside
      · exact MStore.lookup_none_of_resolved_eff norm components.2.1 inside
      · exact MStore.lookup_none_of_resolved_type norm components.2.2 inside
  | app function argument =>
      have split : id ∈ function.typeVars ∨ id ∈ argument.typeVars := by
        simpa [Ty.typeVars, List.mem_append] using member
      have components : store.apply function = function ∧ store.apply argument = argument := by
        simpa [MStore.apply_app, Ty.app.injEq] using resolved
      rcases split with inside | inside
      · exact MStore.lookup_none_of_resolved_type norm components.1 inside
      · exact MStore.lookup_none_of_resolved_type norm components.2 inside

private theorem MStore.lookup_none_of_resolved_eff {store : MStore} {effect : InfEff}
    (norm : store.Normalized) (resolved : store.applyEff effect = effect) {id : Nat}
    (member : id ∈ effect.typeVars) : store.lookup id = none := by
  cases effect with
  | pure | bvar | rigid =>
      simp [Eff.typeVars] at member
  | var other =>
      simp [Eff.typeVars] at member
  | reads version =>
      have inside : id ∈ version.typeVars := by simpa [Eff.typeVars] using member
      have component : store.apply version = version := by
        simpa [MStore.applyEff_reads, Eff.reads.injEq] using resolved
      exact MStore.lookup_none_of_resolved_type norm component inside
end

mutual
private theorem MStore.lookupEff_none_of_resolved_type {store : MStore} {ty : InfTy}
    (norm : store.Normalized) (resolved : store.apply ty = ty) {id : Nat}
    (member : id ∈ ty.effectVars) : store.lookupEff id = none := by
  cases ty with
  | prim | bvar | rigid | con | var _ => simp [Ty.effectVars] at member
  | arrow domain mode effect codomain =>
      have split : id ∈ domain.effectVars ∨ id ∈ effect.effectVars ∨
          id ∈ codomain.effectVars := by
        simpa [Ty.effectVars, List.mem_append] using member
      have components : store.apply domain = domain ∧ store.applyEff effect = effect ∧
          store.apply codomain = codomain := by
        simpa [MStore.apply_arrow, Ty.arrow.injEq] using resolved
      rcases split with inside | inside | inside
      · exact MStore.lookupEff_none_of_resolved_type norm components.1 inside
      · exact MStore.lookupEff_none_of_resolved_eff norm components.2.1 inside
      · exact MStore.lookupEff_none_of_resolved_type norm components.2.2 inside
  | app function argument =>
      have split : id ∈ function.effectVars ∨ id ∈ argument.effectVars := by
        simpa [Ty.effectVars, List.mem_append] using member
      have components : store.apply function = function ∧ store.apply argument = argument := by
        simpa [MStore.apply_app, Ty.app.injEq] using resolved
      rcases split with inside | inside
      · exact MStore.lookupEff_none_of_resolved_type norm components.1 inside
      · exact MStore.lookupEff_none_of_resolved_type norm components.2 inside

private theorem MStore.lookupEff_none_of_resolved_eff {store : MStore} {effect : InfEff}
    (norm : store.Normalized) (resolved : store.applyEff effect = effect) {id : Nat}
    (member : id ∈ effect.effectVars) : store.lookupEff id = none := by
  cases effect with
  | pure | bvar | rigid => simp [Eff.effectVars] at member
  | var other =>
      have same : id = other := by simpa [Eff.effectVars] using member
      subst same
      exact MStore.lookupEff_none_of_applyEff_var_eq norm resolved
  | reads version =>
      have inside : id ∈ version.effectVars := by simpa [Eff.effectVars] using member
      have component : store.apply version = version := by
        simpa [MStore.applyEff_reads, Eff.reads.injEq] using resolved
      exact MStore.lookupEff_none_of_resolved_type norm component inside
end



private theorem MStore.unsolved_substVar_solve {store : MStore} {id : Nat} {ty : InfTy}
    {source : InfTy} (norm : store.Normalized)
    (occurs : ty.vars.contains id = false) (tyResolved : store.apply ty = ty)
    (sourceResolved : store.apply source = source) {e : MEntry} (entry : store[id]? = some e) :
    (source.substVar id ty).Unsolved (store.solve id ty) := by
  have occMem : id ∉ ty.vars := by
    intro mem
    have htrue := List.contains_iff_mem.mpr mem
    rw [occurs] at htrue
    exact nomatch htrue
  constructor
  · intro key hkey
    rcases Ty.typeVars_substVar_subset hkey with ⟨hsrc, hne⟩ | hrep
    · have hnone := MStore.lookup_none_of_resolved_type norm sourceResolved hsrc
      rw [MStore.lookup_solve_of_ne store id key ty hne, hnone]
      rfl
    · have hnone := MStore.lookup_none_of_resolved_type norm tyResolved hrep
      have hne : key ≠ id := by
        intro same
        subst same
        exact occMem (Ty.mem_vars_of_mem_typeVars hrep)
      rw [MStore.lookup_solve_of_ne store id key ty hne, hnone]
      rfl
  · intro key hkey
    rcases Ty.effectVars_substVar_subset hkey with hsrc | hrep
    · have hnone := MStore.lookupEff_none_of_resolved_type norm sourceResolved hsrc
      by_cases same : key = id
      · rw [same]
        rw [MStore.lookupEff_solve_self store id ty entry]
      · rw [MStore.lookupEff_solve_of_ne store id key ty same, hnone]
        rfl
    · have hnone := MStore.lookupEff_none_of_resolved_type norm tyResolved hrep
      have hne : key ≠ id := by
        intro same
        subst same
        exact occMem (Ty.mem_vars_of_mem_effectVars hrep)
      rw [MStore.lookupEff_solve_of_ne store id key ty hne, hnone]
      rfl

private theorem MStore.unsolved_substVar_solve_eff {store : MStore} {id : Nat} {ty : InfTy}
    {source : InfEff} (norm : store.Normalized)
    (occurs : ty.vars.contains id = false) (tyResolved : store.apply ty = ty)
    (sourceResolved : store.applyEff source = source) {e : MEntry} (entry : store[id]? = some e) :
    (source.subst (substVarSubst id ty)).Unsolved (store.solve id ty) := by
  have occMem : id ∉ ty.vars := by
    intro mem
    have htrue := List.contains_iff_mem.mpr mem
    rw [occurs] at htrue
    exact nomatch htrue
  constructor
  · intro key hkey
    rcases Eff.typeVars_substVar_subset hkey with ⟨hsrc, hne⟩ | hrep
    · have hnone := MStore.lookup_none_of_resolved_eff norm sourceResolved hsrc
      rw [MStore.lookup_solve_of_ne store id key ty hne, hnone]
      rfl
    · have hnone := MStore.lookup_none_of_resolved_type norm tyResolved hrep
      have hne : key ≠ id := by
        intro same
        subst same
        exact occMem (Ty.mem_vars_of_mem_typeVars hrep)
      rw [MStore.lookup_solve_of_ne store id key ty hne, hnone]
      rfl
  · intro key hkey
    rcases Eff.effectVars_substVar_subset hkey with hsrc | hrep
    · have hnone := MStore.lookupEff_none_of_resolved_eff norm sourceResolved hsrc
      by_cases same : key = id
      · rw [same]
        rw [MStore.lookupEff_solve_self store id ty entry]
      · rw [MStore.lookupEff_solve_of_ne store id key ty same, hnone]
        rfl
    · have hnone := MStore.lookupEff_none_of_resolved_type norm tyResolved hrep
      have hne : key ≠ id := by
        intro same
        subst same
        exact occMem (Ty.mem_vars_of_mem_effectVars hrep)
      rw [MStore.lookupEff_solve_of_ne store id key ty hne, hnone]
      rfl

private theorem MStore.unsolved_substEffVar_solveEff {store : MStore} {id : Nat} {effect : InfEff}
    {source : InfTy} (norm : store.Normalized)
    (occurs : effect.vars.contains id = false) (effectResolved : store.applyEff effect = effect)
    (sourceResolved : store.apply source = source) {e : MEntry} (entry : store[id]? = some e) :
    (source.substEffVar id effect).Unsolved (store.solveEff id effect) := by
  have occMem : id ∉ effect.vars := by
    intro mem
    have htrue := List.contains_iff_mem.mpr mem
    rw [occurs] at htrue
    exact nomatch htrue
  constructor
  · intro key hkey
    rcases Ty.typeVars_substEffVar_subset hkey with hsrc | hrep
    · have hnone := MStore.lookup_none_of_resolved_type norm sourceResolved hsrc
      by_cases same : key = id
      · rw [same]
        rw [MStore.lookup_solveEff_self store id effect entry]
      · rw [MStore.lookup_solveEff_of_ne store id key effect same, hnone]
        rfl
    · have hnone := MStore.lookup_none_of_resolved_eff norm effectResolved hrep
      have hne : key ≠ id := by
        intro same
        subst same
        exact occMem (Eff.mem_vars_of_mem_typeVars hrep)
      rw [MStore.lookup_solveEff_of_ne store id key effect hne, hnone]
      rfl
  · intro key hkey
    rcases Ty.effectVars_substEffVar_subset hkey with ⟨hsrc, hne⟩ | hrep
    · have hnone := MStore.lookupEff_none_of_resolved_type norm sourceResolved hsrc
      rw [MStore.lookupEff_solveEff_of_ne store id key effect hne, hnone]
      rfl
    · have hnone := MStore.lookupEff_none_of_resolved_eff norm effectResolved hrep
      have hne : key ≠ id := by
        intro same
        subst same
        exact occMem (Eff.mem_vars_of_mem_effectVars hrep)
      rw [MStore.lookupEff_solveEff_of_ne store id key effect hne, hnone]
      rfl

private theorem MStore.unsolved_substEffVar_solveEff_eff {store : MStore} {id : Nat}
    {effect : InfEff} {source : InfEff} (norm : store.Normalized)
    (occurs : effect.vars.contains id = false) (effectResolved : store.applyEff effect = effect)
    (sourceResolved : store.applyEff source = source) {e : MEntry} (entry : store[id]? = some e) :
    (source.subst (substEffVarSubst id effect)).Unsolved (store.solveEff id effect) := by
  have occMem : id ∉ effect.vars := by
    intro mem
    have htrue := List.contains_iff_mem.mpr mem
    rw [occurs] at htrue
    exact nomatch htrue
  constructor
  · intro key hkey
    rcases Eff.typeVars_substEffVar_subset hkey with hsrc | hrep
    · have hnone := MStore.lookup_none_of_resolved_eff norm sourceResolved hsrc
      by_cases same : key = id
      · rw [same]
        rw [MStore.lookup_solveEff_self store id effect entry]
      · rw [MStore.lookup_solveEff_of_ne store id key effect same, hnone]
        rfl
    · have hnone := MStore.lookup_none_of_resolved_eff norm effectResolved hrep
      have hne : key ≠ id := by
        intro same
        subst same
        exact occMem (Eff.mem_vars_of_mem_typeVars hrep)
      rw [MStore.lookup_solveEff_of_ne store id key effect hne, hnone]
      rfl
  · intro key hkey
    rcases Eff.effectVars_substEffVar_subset hkey with ⟨hsrc, hne⟩ | hrep
    · have hnone := MStore.lookupEff_none_of_resolved_eff norm sourceResolved hsrc
      rw [MStore.lookupEff_solveEff_of_ne store id key effect hne, hnone]
      rfl
    · have hnone := MStore.lookupEff_none_of_resolved_eff norm effectResolved hrep
      have hne : key ≠ id := by
        intro same
        subst same
        exact occMem (Eff.mem_vars_of_mem_effectVars hrep)
      rw [MStore.lookupEff_solveEff_of_ne store id key effect hne, hnone]
      rfl

private theorem MStore.apply_substVar_resolved {store : MStore} {id : Nat} {ty : InfTy}
    (norm : store.Normalized) (occurs : ty.vars.contains id = false)
    (tyResolved : store.apply ty = ty) {source : InfTy}
    (sourceResolved : store.apply source = source) {e : MEntry} (entry : store[id]? = some e) :
    (store.solve id ty).apply (source.substVar id ty) = source.substVar id ty :=
  MStore.apply_eq_self_of_unsolved
    (MStore.unsolved_substVar_solve norm occurs tyResolved sourceResolved entry)

private theorem MStore.applyEff_substVar_resolved {store : MStore} {id : Nat} {ty : InfTy}
    (norm : store.Normalized) (occurs : ty.vars.contains id = false)
    (tyResolved : store.apply ty = ty) {source : InfEff}
    (sourceResolved : store.applyEff source = source) {e : MEntry} (entry : store[id]? = some e) :
    (store.solve id ty).applyEff (source.subst (substVarSubst id ty)) =
      source.subst (substVarSubst id ty) :=
  MStore.applyEff_eq_self_of_unsolved
    (MStore.unsolved_substVar_solve_eff norm occurs tyResolved sourceResolved entry)

private theorem MStore.apply_substEffVar_resolved {store : MStore} {id : Nat} {effect : InfEff}
    (norm : store.Normalized) (occurs : effect.vars.contains id = false)
    (effectResolved : store.applyEff effect = effect) {source : InfTy}
    (sourceResolved : store.apply source = source) {e : MEntry} (entry : store[id]? = some e) :
    (store.solveEff id effect).apply (source.substEffVar id effect) =
      source.substEffVar id effect :=
  MStore.apply_eq_self_of_unsolved
    (MStore.unsolved_substEffVar_solveEff norm occurs effectResolved sourceResolved entry)

private theorem MStore.applyEff_substEffVar_resolved {store : MStore} {id : Nat}
    {effect : InfEff} (norm : store.Normalized) (occurs : effect.vars.contains id = false)
    (effectResolved : store.applyEff effect = effect) {source : InfEff}
    (sourceResolved : store.applyEff source = source) {e : MEntry} (entry : store[id]? = some e) :
    (store.solveEff id effect).applyEff (source.subst (substEffVarSubst id effect)) =
      source.subst (substEffVarSubst id effect) :=
  MStore.applyEff_eq_self_of_unsolved
    (MStore.unsolved_substEffVar_solveEff_eff norm occurs effectResolved sourceResolved entry)



/-! ## Constraint invariants -/

private def Constraint.Resolved (store : MStore) : Constraint → Prop
  | .type left right => store.apply left = left ∧ store.apply right = right
  | .effect left right => store.applyEff left = left ∧ store.applyEff right = right

private def ConstraintsResolved (store : MStore) : List Constraint → Prop
  | [] => True
  | constraint :: rest => constraint.Resolved store ∧ ConstraintsResolved store rest

private def Constraint.Allocated (store : MStore) : Constraint → Prop
  | .type left right => left.Allocated store ∧ right.Allocated store
  | .effect left right => left.Allocated store ∧ right.Allocated store

private def ConstraintsAllocated (store : MStore) : List Constraint → Prop
  | [] => True
  | constraint :: rest => constraint.Allocated store ∧ ConstraintsAllocated store rest

private def Constraint.Realized (valuation : Valuation) : Constraint → Prop
  | .type left right => left.realize valuation = right.realize valuation
  | .effect left right => left.realize valuation = right.realize valuation

private def ConstraintsRealized (valuation : Valuation) : List Constraint → Prop
  | [] => True
  | constraint :: rest => constraint.Realized valuation ∧ ConstraintsRealized valuation rest

private theorem Ty.size_pos {V : Type} (ty : Ty V) : 0 < ty.size := by
  cases ty <;> simp [Ty.size]

private theorem Eff.size_pos {V : Type} (effect : Eff V) : 0 < effect.size := by
  cases effect <;> simp [Eff.size]

private theorem Constraints.size_cons (constraint : Constraint) (rest : List Constraint) :
    Constraints.size (constraint :: rest) =
      constraint.size + Constraints.size rest := by
  cases constraint <;> simp [Constraints.size, Constraint.size]

private theorem Constraints.size_nonempty {constraints : List Constraint}
    (nonempty : constraints ≠ []) : 0 < Constraints.size constraints := by
  cases constraints with
  | nil => contradiction
  | cons constraint rest =>
      rw [Constraints.size_cons]
      cases constraint with
      | type left right =>
          simp only [Constraint.size]
          have := Ty.size_pos left
          have := Ty.size_pos right
          omega
      | effect left right =>
          simp only [Constraint.size]
          have := Eff.size_pos left
          have := Eff.size_pos right
          omega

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
            if leftMode = rightMode then
              unifyPhase store fuel
                (.type leftDomain rightDomain :: .effect leftEffect rightEffect ::
                  .type leftCodomain rightCodomain :: rest)
            else .failed (.clash left right)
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



private theorem Constraints.size_arrow_type (ld rd : InfTy) (lm rm : Mode)
    (le re : InfEff) (lc rc : InfTy) (rest : List Constraint) :
    Constraints.size (.type ld rd :: .effect le re :: .type lc rc :: rest) + 2 =
      Constraints.size (.type (.arrow ld lm le lc) (.arrow rd rm re rc) :: rest) := by
  simp [Constraints.size, Constraint.size, Ty.size, Eff.size]
  omega

private theorem Constraints.size_app_type (lf rf la ra : InfTy) (rest : List Constraint) :
    Constraints.size (.type lf rf :: .type la ra :: rest) + 2 =
      Constraints.size (.type (.app lf la) (.app rf ra) :: rest) := by
  simp [Constraints.size, Constraint.size, Ty.size, Eff.size]
  omega

private theorem Constraints.size_reads_effect (lv rv : InfTy) (rest : List Constraint) :
    Constraints.size (.type lv rv :: rest) + 2 =
      Constraints.size (.effect (.reads lv) (.reads rv) :: rest) := by
  simp [Constraints.size, Constraint.size, Ty.size, Eff.size]
  omega

private theorem bound_of_guard_if_type (store result : MStore) (id : Nat) (ty : InfTy)
    (rest rest' : List Constraint)
    (run : (if store.canBind id ty then
              (UnifyPhase.bound (store.solve id ty)
                (rest.map (·.subst (substVarSubst id ty))) : UnifyPhase)
            else .failed (MStore.bindError id ty)) = .bound result rest') :
    result.unsolved < store.unsolved := by
  by_cases h : store.canBind id ty
  · rw [if_pos h] at run
    injection run with resultEq _
    subst resultEq
    exact MStore.unsolved_solve_lt_of_canBind h
  · rw [if_neg h] at run
    exact nomatch run

private theorem bound_of_guard_if_eff (store result : MStore) (id : Nat) (effect : InfEff)
    (rest rest' : List Constraint)
    (run : (if store.canBindEff id effect then
              (UnifyPhase.bound (store.solveEff id effect)
                (rest.map (·.subst (substEffVarSubst id effect))) : UnifyPhase)
            else .failed (MStore.bindEffError id effect)) = .bound result rest') :
    result.unsolved < store.unsolved := by
  by_cases h : store.canBindEff id effect
  · rw [if_pos h] at run
    injection run with resultEq _
    subst resultEq
    exact MStore.unsolved_solveEff_lt_of_canBindEff h
  · rw [if_neg h] at run
    exact nomatch run

theorem unifyPhase_ne_outOfFuel {store : MStore} {constraints : List Constraint}
    {fuel : Nat} (enough : Constraints.size constraints ≤ fuel) :
    unifyPhase store fuel constraints ≠ .outOfFuel := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil => simp [unifyPhase]
      | cons constraint rest =>
          have positive :=
            Constraints.size_nonempty (constraints := constraint :: rest) (by simp)
          omega
  | succ fuel ih =>
      cases constraints with
      | nil => simp [unifyPhase]
      | cons constraint rest =>
          cases constraint with
          | type left right =>
              rw [unifyPhase_cons_type_eq]
              by_cases equal : left = right
              · rw [if_pos equal]
                refine ih ?_
                rw [Constraints.size_cons] at enough
                simp only [Constraint.size] at enough
                have l := Ty.size_pos left
                omega
              · rw [if_neg equal]
                cases left <;> cases right <;> simp only []
                all_goals first
                  | (exact ih (by
                      simp only [Constraints.size_cons, Constraint.size, Ty.size, Eff.size]
                        at enough ⊢
                      omega))
                  | (split <;> first
                      | (exact ih (by
                          simp only [Constraints.size_cons, Constraint.size, Ty.size, Eff.size]
                            at enough ⊢
                          omega))
                      | simp)
                  | (simp)
          | effect left right =>
              rw [unifyPhase_cons_effect_eq]
              by_cases equal : left = right
              · rw [if_pos equal]
                refine ih ?_
                rw [Constraints.size_cons] at enough
                simp only [Constraint.size] at enough
                have l := Eff.size_pos left
                omega
              · rw [if_neg equal]
                cases left <;> cases right <;> simp only []
                all_goals first
                  | (exact ih (by
                      simp only [Constraints.size_cons, Constraint.size, Ty.size, Eff.size]
                        at enough ⊢
                      omega))
                  | (split <;> first
                      | (exact ih (by
                          simp only [Constraints.size_cons, Constraint.size, Ty.size, Eff.size]
                            at enough ⊢
                          omega))
                      | simp)
                  | (simp)

theorem unifyPhase_bound_unsolved_lt {store result : MStore}
    {constraints rest : List Constraint}
    (run : unifyPhase store fuel constraints = .bound result rest) :
    result.unsolved < store.unsolved := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest => simp [unifyPhase] at run
  | succ fuel ih =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest =>
          cases constraint with
          | type left right =>
              rw [unifyPhase_cons_type_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                exact ih run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact bound_of_guard_if_type store result _ _ _ _ run)
                  | (exact ih run)
                  | (split at run <;> first | (exact ih run) | (cases run))
                  | (cases run)
          | effect left right =>
              rw [unifyPhase_cons_effect_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                exact ih run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact bound_of_guard_if_eff store result _ _ _ _ run)
                  | (exact ih run)
                  | (split at run <;> first | (exact ih run) | (cases run))
                  | (cases run)





private theorem not_finished_of_bound_if_type {p : Prop} [Decidable p]
    {store : MStore} {id : Nat} {ty : InfTy} {rest : List Constraint}
    {result : MStore}
    (run : (if p then
              (UnifyPhase.bound (store.solve id ty)
                (rest.map (·.subst (substVarSubst id ty))) : UnifyPhase)
            else .failed (MStore.bindError id ty)) = .finished result) : False := by
  by_cases h : p
  · rw [if_pos h] at run; exact nomatch run
  · rw [if_neg h] at run; exact nomatch run

private theorem not_finished_of_bound_if_eff {p : Prop} [Decidable p]
    {store : MStore} {id : Nat} {effect : InfEff} {rest : List Constraint}
    {result : MStore}
    (run : (if p then
              (UnifyPhase.bound (store.solveEff id effect)
                (rest.map (·.subst (substEffVarSubst id effect))) : UnifyPhase)
            else .failed (MStore.bindEffError id effect)) = .finished result) : False := by
  by_cases h : p
  · rw [if_pos h] at run; exact nomatch run
  · rw [if_neg h] at run; exact nomatch run

private theorem bound_if_length_type {p : Prop} [Decidable p]
    {store result : MStore} {id : Nat} {ty : InfTy}
    {rest rest' : List Constraint}
    (run : (if p then
              (UnifyPhase.bound (store.solve id ty)
                (rest.map (·.subst (substVarSubst id ty))) : UnifyPhase)
            else .failed (MStore.bindError id ty)) = .bound result rest') :
    result.length = store.length := by
  by_cases h : p
  · rw [if_pos h] at run
    injection run with resultEq _
    subst resultEq
    simp [MStore.solve_length]
  · rw [if_neg h] at run
    exact nomatch run

private theorem bound_if_length_eff {p : Prop} [Decidable p]
    {store result : MStore} {id : Nat} {effect : InfEff}
    {rest rest' : List Constraint}
    (run : (if p then
              (UnifyPhase.bound (store.solveEff id effect)
                (rest.map (·.subst (substEffVarSubst id effect))) : UnifyPhase)
            else .failed (MStore.bindEffError id effect)) = .bound result rest') :
    result.length = store.length := by
  by_cases h : p
  · rw [if_pos h] at run
    injection run with resultEq _
    subst resultEq
    simp [MStore.solveEff_length]
  · rw [if_neg h] at run
    exact nomatch run

private theorem unifyPhase_finished_eq
    {store result : MStore} {fuel : Nat} {constraints : List Constraint}
    (run : unifyPhase store fuel constraints = .finished result) :
    result = store := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil =>
          simp only [unifyPhase, UnifyPhase.finished.injEq] at run
          subst result; rfl
      | cons constraint rest => simp [unifyPhase] at run
  | succ fuel ih =>
      cases constraints with
      | nil =>
          simp only [unifyPhase, UnifyPhase.finished.injEq] at run
          subst result; rfl
      | cons constraint rest =>
          cases constraint with
          | type left right =>
              rw [unifyPhase_cons_type_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run; exact ih run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact ih run)
                  | (exact (not_finished_of_bound_if_type run).elim)
                  | (split at run <;> first | (exact ih run) | (cases run))
                  | (cases run)
          | effect left right =>
              rw [unifyPhase_cons_effect_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run; exact ih run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact ih run)
                  | (exact (not_finished_of_bound_if_eff run).elim)
                  | (split at run <;> first | (exact ih run) | (cases run))
                  | (cases run)

private theorem unifyPhase_finished_length
    {store result : MStore} {fuel : Nat} {constraints : List Constraint}
    (run : unifyPhase store fuel constraints = .finished result) :
    result.length = store.length := by
  rw [unifyPhase_finished_eq run]

private theorem unifyPhase_bound_length
    {store result : MStore} {fuel : Nat}
    {constraints rest : List Constraint}
    (run : unifyPhase store fuel constraints = .bound result rest) :
    result.length = store.length := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest => simp [unifyPhase] at run
  | succ fuel ih =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest =>
          cases constraint with
          | type left right =>
              rw [unifyPhase_cons_type_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run; exact ih run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact ih run)
                  | (exact bound_if_length_type run)
                  | (split at run <;> first | (exact ih run) | (cases run))
                  | (cases run)
          | effect left right =>
              rw [unifyPhase_cons_effect_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run; exact ih run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact ih run)
                  | (exact bound_if_length_eff run)
                  | (split at run <;> first | (exact ih run) | (cases run))
                  | (cases run)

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
    (finished := fun finishedRun => unifyPhase_finished_length finishedRun)
    (bound := fun boundRun ih =>
      ih.trans (unifyPhase_bound_length boundRun)) run

theorem MStore.unify_length {store result : MStore} {left right : InfTy}
    (run : store.unify left right = .ok result) : result.length = store.length := by
  exact unifyLoop_length run

theorem MStore.unifyEff_length {store result : MStore} {left right : InfEff}
    (run : store.unifyEff left right = .ok result) : result.length = store.length := by
  exact unifyLoop_length run



private theorem bound_guard_data_type {store result : MStore} {id : Nat} {ty : InfTy}
    {rest rest' : List Constraint}
    (run : (if store.canBind id ty then
              (UnifyPhase.bound (store.solve id ty)
                (rest.map (·.subst (substVarSubst id ty))) : UnifyPhase)
            else .failed (MStore.bindError id ty)) = .bound result rest') :
    store.canBind id ty = true ∧ store.solve id ty = result ∧
      rest.map (·.subst (substVarSubst id ty)) = rest' := by
  by_cases h : store.canBind id ty
  · rw [if_pos h] at run
    injection run with resultEq restEq
    exact ⟨h, resultEq, restEq⟩
  · rw [if_neg h] at run
    exact nomatch run

private theorem bound_guard_data_eff {store result : MStore} {id : Nat} {effect : InfEff}
    {rest rest' : List Constraint}
    (run : (if store.canBindEff id effect then
              (UnifyPhase.bound (store.solveEff id effect)
                (rest.map (·.subst (substEffVarSubst id effect))) : UnifyPhase)
            else .failed (MStore.bindEffError id effect)) = .bound result rest') :
    store.canBindEff id effect = true ∧ store.solveEff id effect = result ∧
      rest.map (·.subst (substEffVarSubst id effect)) = rest' := by
  by_cases h : store.canBindEff id effect
  · rw [if_pos h] at run
    injection run with resultEq restEq
    exact ⟨h, resultEq, restEq⟩
  · rw [if_neg h] at run
    exact nomatch run

private theorem unifyPhase_finished_levelOf_le
    {store result : MStore} {fuel : Nat} {constraints : List Constraint}
    (run : unifyPhase store fuel constraints = .finished result) (id : Nat) :
    result.levelOf id ≤ store.levelOf id := by
  rw [unifyPhase_finished_eq run]

private theorem unifyPhase_bound_levelOf_le
    {store result : MStore} {fuel : Nat}
    {constraints rest : List Constraint}
    (run : unifyPhase store fuel constraints = .bound result rest) (id : Nat) :
    result.levelOf id ≤ store.levelOf id := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest => simp [unifyPhase] at run
  | succ fuel ih =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest =>
          cases constraint with
          | type left right =>
              rw [unifyPhase_cons_type_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run; exact ih run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact ih run)
                  | (obtain ⟨_, solutionEq, _⟩ := bound_guard_data_type run
                     rw [← solutionEq]
                     exact MStore.levelOf_solve_le store _ _ _)
                  | (split at run <;> first | (exact ih run) | (cases run))
                  | (cases run)
          | effect left right =>
              rw [unifyPhase_cons_effect_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run; exact ih run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact ih run)
                  | (obtain ⟨_, solutionEq, _⟩ := bound_guard_data_eff run
                     rw [← solutionEq]
                     exact MStore.levelOf_solveEff_le store _ _ _)
                  | (split at run <;> first | (exact ih run) | (cases run))
                  | (cases run)

private theorem unifyLoop_levelOf_le
    {fuel : Nat} {store : MStore} {constraints : List Constraint}
    {result : MStore}
    (run : unifyLoop fuel store constraints = .ok result) (id : Nat) :
    result.levelOf id ≤ store.levelOf id :=
  unifyLoop_induction
    (P := fun store _ result => result.levelOf id ≤ store.levelOf id)
    (finished := fun finishedRun => unifyPhase_finished_levelOf_le finishedRun id)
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



private theorem Eff.bind_bind (effect : Eff U) (f : U → Ty V) (g : U → Eff V)
    (f' : V → Ty W) (g' : V → Eff W) :
    (effect.bind f g).bind f' g' =
      effect.bind (fun u => (f u).bind f' g') (fun u => (g u).bind f' g') :=
  ModelsLib.Ty.Eff.subst_subst (.ofVars f g) (.ofVars f' g') effect

private theorem Ty.realize_substVar {valuation : Valuation}
    {ty replacement : InfTy} {target : Nat}
    (agrees : valuation target = .type (replacement.realize valuation)) :
    (ty.substVar target replacement).realize valuation = ty.realize valuation := by
  rw [Ty.realize, Ty.realize, Ty.substVar_bind, ModelsLib.Ty.bind_bind]
  apply ModelsLib.Ty.bind_congr
  · intro v _
    by_cases selected : v = target
    · subst selected
      simpa [Valuation.ty] using congrArg SSolution.tyOf agrees.symm
    · simp only [selected, if_false]
      exact Ty.bind_var_eq v valuation.ty valuation.eff
  · intro v _
    exact Eff.bind_var_eq v valuation.ty valuation.eff

private theorem Eff.realize_substVar {valuation : Valuation}
    {effect : InfEff} {replacement : InfTy} {target : Nat}
    (agrees : valuation target = .type (replacement.realize valuation)) :
    (effect.subst (substVarSubst target replacement)).realize valuation =
      effect.realize valuation := by
  rw [Eff.realize, Eff.realize, Eff.substVar_bind, Eff.bind_bind]
  apply ModelsLib.Ty.Eff.bind_congr
  · intro v _
    by_cases selected : v = target
    · subst selected
      simpa [Valuation.ty] using congrArg SSolution.tyOf agrees.symm
    · simp only [selected, if_false]
      exact Ty.bind_var_eq v valuation.ty valuation.eff
  · intro v _
    exact Eff.bind_var_eq v valuation.ty valuation.eff

private theorem Ty.realize_substEffVar {valuation : Valuation}
    {ty : InfTy} {replacement : InfEff} {target : Nat}
    (agrees : valuation target = .effect (replacement.realize valuation)) :
    (ty.substEffVar target replacement).realize valuation = ty.realize valuation := by
  rw [Ty.realize, Ty.realize, Ty.substEffVar_bind, ModelsLib.Ty.bind_bind]
  apply ModelsLib.Ty.bind_congr
  · intro v _
    exact Ty.bind_var_eq v valuation.ty valuation.eff
  · intro v _
    by_cases selected : v = target
    · subst selected
      simpa [Valuation.eff] using congrArg SSolution.effOf agrees.symm
    · simp only [selected, if_false]
      exact Eff.bind_var_eq v valuation.ty valuation.eff

private theorem Eff.realize_substEffVar {valuation : Valuation}
    {effect replacement : InfEff} {target : Nat}
    (agrees : valuation target = .effect (replacement.realize valuation)) :
    (effect.subst (substEffVarSubst target replacement)).realize valuation =
      effect.realize valuation := by
  rw [Eff.realize, Eff.realize, Eff.substEffVar_bind, Eff.bind_bind]
  apply ModelsLib.Ty.Eff.bind_congr
  · intro v _
    exact Ty.bind_var_eq v valuation.ty valuation.eff
  · intro v _
    by_cases selected : v = target
    · subst selected
      simpa [Valuation.eff] using congrArg SSolution.effOf agrees.symm
    · simp only [selected, if_false]
      exact Eff.bind_var_eq v valuation.ty valuation.eff



private theorem ConstraintsRealized.substVar {valuation : Valuation}
    {constraints : List Constraint} {id : Nat} {ty : InfTy}
    (agrees : valuation id = .type (ty.realize valuation))
    (realized : ConstraintsRealized valuation constraints) :
    ConstraintsRealized valuation (constraints.map (·.subst (substVarSubst id ty))) := by
  induction constraints with
  | nil => trivial
  | cons constraint rest ih =>
      constructor
      · cases constraint with
        | type left right =>
            show (left.substVar id ty).realize valuation =
              (right.substVar id ty).realize valuation
            rw [Ty.realize_substVar agrees, Ty.realize_substVar agrees]
            exact realized.1
        | effect left right =>
            show (left.subst (substVarSubst id ty)).realize valuation =
              (right.subst (substVarSubst id ty)).realize valuation
            rw [Eff.realize_substVar agrees, Eff.realize_substVar agrees]
            exact realized.1
      · exact ih realized.2

private theorem ConstraintsRealized.substEffVar {valuation : Valuation}
    {constraints : List Constraint} {id : Nat} {effect : InfEff}
    (agrees : valuation id = .effect (effect.realize valuation))
    (realized : ConstraintsRealized valuation constraints) :
    ConstraintsRealized valuation (constraints.map (·.subst (substEffVarSubst id effect))) := by
  induction constraints with
  | nil => trivial
  | cons constraint rest ih =>
      constructor
      · cases constraint with
        | type left right =>
            show (left.substEffVar id effect).realize valuation =
              (right.substEffVar id effect).realize valuation
            rw [Ty.realize_substEffVar agrees, Ty.realize_substEffVar agrees]
            exact realized.1
        | effect left right =>
            show (left.subst (substEffVarSubst id effect)).realize valuation =
              (right.subst (substEffVarSubst id effect)).realize valuation
            rw [Eff.realize_substEffVar agrees, Eff.realize_substEffVar agrees]
            exact realized.1
      · exact ih realized.2

private theorem MStore.models_of_solve {store : MStore} {id : Nat} {ty : InfTy}
    {valuation : Valuation}
    (models : (store.solve id ty).Models valuation)
    (guard : store.canBind id ty = true)
    (agrees : valuation id = .type (ty.realize valuation)) :
    store.Models valuation := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBind_iff.mp guard
  have resultGet : ∀ j old, store[j]? = some old →
      (store.solve id ty)[j]? =
        some (if j = id then { old with solution := some (.type ty) }
          else { sort := old.sort,
                 level := if j ∈ ty.vars then min old.level (store.levelOf id) else old.level,
                 solution := Option.map (MSolution.subst (substVarSubst id ty)) old.solution }) := by
    intro j old hj
    rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?]
    rw [hj]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j old hj
    have hresult := resultGet j old hj
    have hwfResult := models.wf j _ hresult
    apply SSolution.WF.mono hwfResult
    by_cases same : j = id
    · simp [hresult, same]
    · by_cases mem : j ∈ ty.vars
      · simp only [same, mem, if_true] at hresult ⊢
        exact Nat.min_le_left _ _
      · simp [same, mem]
  · intro j old hj hnone
    by_cases same : j = id
    · subst j
      have oldEq : old = entry := by
        rw [hentry] at hj
        exact (Option.some.inj hj).symm
      subst oldEq
      have eq := models.equation id ty (MStore.lookup_solve_self store id ty hentry)
      rw [eq, hsort]
      exact ⟨ty.realize valuation, rfl⟩
    · have hresult := resultGet j old hj
      have hresultNone :
          (if j = id then { old with solution := some (.type ty) }
            else { sort := old.sort,
                   level := if j ∈ ty.vars then min old.level (store.levelOf id) else old.level,
                   solution := Option.map (MSolution.subst (substVarSubst id ty)) old.solution }).solution = none := by
        simp [same, hnone]
      have sorted := models.sorted j _ hresult hresultNone
      simpa [hresult, same] using sorted
  · intro j previous hlookup
    by_cases same : j = id
    · subst j
      simp [MStore.lookup, hentry, hsolNone] at hlookup
    · have hlookupResult := MStore.lookup_solve_of_ne store id j ty same
      rw [hlookup] at hlookupResult
      have eqResult := models.equation j (previous.substVar id ty) hlookupResult
      rw [Ty.realize_substVar agrees] at eqResult
      exact eqResult
  · intro j effect hlookup
    by_cases same : j = id
    · subst j
      simp [MStore.lookupEff, hentry, hsolNone] at hlookup
    · have hlookupResult := MStore.lookupEff_solve_of_ne store id j ty same
      rw [hlookup] at hlookupResult
      have eqResult := models.equationEff j (effect.subst (substVarSubst id ty)) hlookupResult
      rw [Eff.realize_substVar agrees] at eqResult
      exact eqResult

private theorem MStore.models_of_solveEff {store : MStore} {id : Nat} {effect : InfEff}
    {valuation : Valuation}
    (models : (store.solveEff id effect).Models valuation)
    (guard : store.canBindEff id effect = true)
    (agrees : valuation id = .effect (effect.realize valuation)) :
    store.Models valuation := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBindEff_iff.mp guard
  have resultGet : ∀ j old, store[j]? = some old →
      (store.solveEff id effect)[j]? =
        some (if j = id then { old with solution := some (.effect effect) }
          else { sort := old.sort,
                 level := if j ∈ effect.vars then min old.level (store.levelOf id) else old.level,
                 solution := Option.map (MSolution.subst (substEffVarSubst id effect)) old.solution }) := by
    intro j old hj
    rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?]
    rw [hj]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j old hj
    have hresult := resultGet j old hj
    have hwfResult := models.wf j _ hresult
    apply SSolution.WF.mono hwfResult
    by_cases same : j = id
    · simp [hresult, same]
    · by_cases mem : j ∈ effect.vars
      · simp only [same, mem, if_true] at hresult ⊢
        exact Nat.min_le_left _ _
      · simp [same, mem]
  · intro j old hj hnone
    by_cases same : j = id
    · subst j
      have oldEq : old = entry := by
        rw [hentry] at hj
        exact (Option.some.inj hj).symm
      subst oldEq
      have eq := models.equationEff id effect (MStore.lookupEff_solveEff_self store id effect hentry)
      rw [eq, hsort]
      exact ⟨effect.realize valuation, rfl⟩
    · have hresult := resultGet j old hj
      have hresultNone :
          (if j = id then { old with solution := some (.effect effect) }
            else { sort := old.sort,
                   level := if j ∈ effect.vars then min old.level (store.levelOf id) else old.level,
                   solution := Option.map (MSolution.subst (substEffVarSubst id effect)) old.solution }).solution = none := by
        simp [same, hnone]
      have sorted := models.sorted j _ hresult hresultNone
      simpa [hresult, same] using sorted
  · intro j previous hlookup
    by_cases same : j = id
    · subst j
      simp [MStore.lookup, hentry, hsolNone] at hlookup
    · have hlookupResult := MStore.lookup_solveEff_of_ne store id j effect same
      rw [hlookup] at hlookupResult
      have eqResult := models.equation j (previous.substEffVar id effect) hlookupResult
      rw [Ty.realize_substEffVar agrees] at eqResult
      exact eqResult
  · intro j e hlookup
    by_cases same : j = id
    · subst j
      simp [MStore.lookupEff, hentry, hsolNone] at hlookup
    · have hlookupResult := MStore.lookupEff_solveEff_of_ne store id j effect same
      rw [hlookup] at hlookupResult
      have eqResult := models.equationEff j (e.subst (substEffVarSubst id effect)) hlookupResult
      rw [Eff.realize_substEffVar agrees] at eqResult
      exact eqResult



private theorem ConstraintsRealized.unsubstVar {valuation : Valuation}
    {constraints : List Constraint} {id : Nat} {ty : InfTy}
    (agrees : valuation id = .type (ty.realize valuation))
    (realized : ConstraintsRealized valuation (constraints.map (·.subst (substVarSubst id ty)))) :
    ConstraintsRealized valuation constraints := by
  induction constraints with
  | nil => trivial
  | cons constraint rest ih =>
      constructor
      · cases constraint with
        | type left right =>
            have h := realized.1
            change (left.substVar id ty).realize valuation =
              (right.substVar id ty).realize valuation at h
            rw [Ty.realize_substVar agrees, Ty.realize_substVar agrees] at h
            exact h
        | effect left right =>
            simpa [Constraint.Realized, Constraint.subst, Eff.realize_substVar agrees] using realized.1
      · exact ih realized.2

private theorem ConstraintsRealized.unsubstEffVar {valuation : Valuation}
    {constraints : List Constraint} {id : Nat} {effect : InfEff}
    (agrees : valuation id = .effect (effect.realize valuation))
    (realized : ConstraintsRealized valuation (constraints.map (·.subst (substEffVarSubst id effect)))) :
    ConstraintsRealized valuation constraints := by
  induction constraints with
  | nil => trivial
  | cons constraint rest ih =>
      constructor
      · cases constraint with
        | type left right =>
            have h := realized.1
            change (left.substEffVar id effect).realize valuation =
              (right.substEffVar id effect).realize valuation at h
            rw [Ty.realize_substEffVar agrees, Ty.realize_substEffVar agrees] at h
            exact h
        | effect left right =>
            simpa [Constraint.Realized, Constraint.subst, Eff.realize_substEffVar agrees] using realized.1
      · exact ih realized.2

private theorem bound_branch_sound_left_type
    {store result : MStore} {id : Nat} {ty : InfTy}
    {rest rest' : List Constraint} {valuation : Valuation}
    (run : (if store.canBind id ty then
              (UnifyPhase.bound (store.solve id ty)
                (rest.map (·.subst (substVarSubst id ty))) : UnifyPhase)
            else .failed (MStore.bindError id ty)) = .bound result rest')
    (models : result.Models valuation)
    (restRealized : ConstraintsRealized valuation rest') :
    store.Models valuation ∧
      ConstraintsRealized valuation (.type (.var id) ty :: rest) := by
  obtain ⟨guard, resultEq, restEq⟩ := bound_guard_data_type run
  obtain ⟨_, hentry, _, _, _, _⟩ := MStore.canBind_iff.mp guard
  subst resultEq
  subst restEq
  have agrees : valuation id = .type (ty.realize valuation) :=
    models.equation id ty (MStore.lookup_solve_self store id ty hentry)
  refine ⟨MStore.models_of_solve models guard agrees, ?_⟩
  constructor
  · simpa [Constraint.Realized, Ty.realize_var] using congrArg SSolution.tyOf agrees
  · exact ConstraintsRealized.unsubstVar agrees restRealized

private theorem bound_branch_sound_right_type
    {store result : MStore} {id : Nat} {ty : InfTy}
    {rest rest' : List Constraint} {valuation : Valuation}
    (run : (if store.canBind id ty then
              (UnifyPhase.bound (store.solve id ty)
                (rest.map (·.subst (substVarSubst id ty))) : UnifyPhase)
            else .failed (MStore.bindError id ty)) = .bound result rest')
    (models : result.Models valuation)
    (restRealized : ConstraintsRealized valuation rest') :
    store.Models valuation ∧
      ConstraintsRealized valuation (.type ty (.var id) :: rest) := by
  obtain ⟨guard, resultEq, restEq⟩ := bound_guard_data_type run
  obtain ⟨_, hentry, _, _, _, _⟩ := MStore.canBind_iff.mp guard
  subst resultEq
  subst restEq
  have agrees : valuation id = .type (ty.realize valuation) :=
    models.equation id ty (MStore.lookup_solve_self store id ty hentry)
  refine ⟨MStore.models_of_solve models guard agrees, ?_⟩
  constructor
  · simpa [Constraint.Realized, Ty.realize_var] using (congrArg SSolution.tyOf agrees).symm
  · exact ConstraintsRealized.unsubstVar agrees restRealized

private theorem bound_branch_sound_left_eff
    {store result : MStore} {id : Nat} {effect : InfEff}
    {rest rest' : List Constraint} {valuation : Valuation}
    (run : (if store.canBindEff id effect then
              (UnifyPhase.bound (store.solveEff id effect)
                (rest.map (·.subst (substEffVarSubst id effect))) : UnifyPhase)
            else .failed (MStore.bindEffError id effect)) = .bound result rest')
    (models : result.Models valuation)
    (restRealized : ConstraintsRealized valuation rest') :
    store.Models valuation ∧
      ConstraintsRealized valuation (.effect (.var id) effect :: rest) := by
  obtain ⟨guard, resultEq, restEq⟩ := bound_guard_data_eff run
  obtain ⟨_, hentry, _, _, _, _⟩ := MStore.canBindEff_iff.mp guard
  subst resultEq
  subst restEq
  have agrees : valuation id = .effect (effect.realize valuation) :=
    models.equationEff id effect (MStore.lookupEff_solveEff_self store id effect hentry)
  refine ⟨MStore.models_of_solveEff models guard agrees, ?_⟩
  constructor
  · simpa [Constraint.Realized, Eff.realize_var] using congrArg SSolution.effOf agrees
  · exact ConstraintsRealized.unsubstEffVar agrees restRealized

private theorem bound_branch_sound_right_eff
    {store result : MStore} {id : Nat} {effect : InfEff}
    {rest rest' : List Constraint} {valuation : Valuation}
    (run : (if store.canBindEff id effect then
              (UnifyPhase.bound (store.solveEff id effect)
                (rest.map (·.subst (substEffVarSubst id effect))) : UnifyPhase)
            else .failed (MStore.bindEffError id effect)) = .bound result rest')
    (models : result.Models valuation)
    (restRealized : ConstraintsRealized valuation rest') :
    store.Models valuation ∧
      ConstraintsRealized valuation (.effect effect (.var id) :: rest) := by
  obtain ⟨guard, resultEq, restEq⟩ := bound_guard_data_eff run
  obtain ⟨_, hentry, _, _, _, _⟩ := MStore.canBindEff_iff.mp guard
  subst resultEq
  subst restEq
  have agrees : valuation id = .effect (effect.realize valuation) :=
    models.equationEff id effect (MStore.lookupEff_solveEff_self store id effect hentry)
  refine ⟨MStore.models_of_solveEff models guard agrees, ?_⟩
  constructor
  · simpa [Constraint.Realized, Eff.realize_var] using (congrArg SSolution.effOf agrees).symm
  · exact ConstraintsRealized.unsubstEffVar agrees restRealized



private theorem ConstraintsRealized.type_arrow {valuation : Valuation}
    {ld rd : InfTy} {lm rm : Mode} {le re : InfEff} {lc rc : InfTy}
    {rest : List Constraint} (modeEq : lm = rm)
    (realized : ConstraintsRealized valuation
      (.type ld rd :: .effect le re :: .type lc rc :: rest)) :
    ConstraintsRealized valuation
      (.type (.arrow ld lm le lc) (.arrow rd rm re rc) :: rest) := by
  constructor
  · simp only [Constraint.Realized, Ty.realize_arrow]
    rw [realized.1, realized.2.1, realized.2.2.1, modeEq]
  · exact realized.2.2.2

private theorem ConstraintsRealized.type_app {valuation : Valuation}
    {lf rf la ra : InfTy} {rest : List Constraint}
    (realized : ConstraintsRealized valuation
      (.type lf rf :: .type la ra :: rest)) :
    ConstraintsRealized valuation
      (.type (.app lf la) (.app rf ra) :: rest) := by
  constructor
  · simp only [Constraint.Realized, Ty.realize_app]
    rw [realized.1, realized.2.1]
  · exact realized.2.2

private theorem ConstraintsRealized.effect_reads {valuation : Valuation}
    {lv rv : InfTy} {rest : List Constraint}
    (realized : ConstraintsRealized valuation (.type lv rv :: rest)) :
    ConstraintsRealized valuation
      (.effect (.reads lv) (.reads rv) :: rest) := by
  constructor
  · simp only [Constraint.Realized, Eff.realize_reads]
    rw [realized.1]
  · exact realized.2

private theorem unifyPhase_sound_finished
    {store result : MStore} {fuel : Nat} {constraints : List Constraint}
    {valuation : Valuation}
    (run : unifyPhase store fuel constraints = .finished result)
    (models : result.Models valuation) :
    store.Models valuation ∧ ConstraintsRealized valuation constraints := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil =>
          simp only [unifyPhase, UnifyPhase.finished.injEq] at run
          subst result
          exact ⟨models, trivial⟩
      | cons constraint rest => simp [unifyPhase] at run
  | succ fuel ih =>
      cases constraints with
      | nil =>
          simp only [unifyPhase, UnifyPhase.finished.injEq] at run
          subst result
          exact ⟨models, trivial⟩
      | cons constraint rest =>
          cases constraint with
          | type left right =>
              rw [unifyPhase_cons_type_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                obtain ⟨storeModels, restRealized⟩ := ih run
                refine ⟨storeModels, ?_⟩
                constructor
                · simpa [Constraint.Realized, equal]
                · exact restRealized
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact (not_finished_of_bound_if_type run).elim)
                  | (obtain ⟨storeModels, realized⟩ := ih run
                     exact ⟨storeModels, ConstraintsRealized.type_arrow (by assumption) realized⟩)
                  | (obtain ⟨storeModels, realized⟩ := ih run
                     exact ⟨storeModels, ConstraintsRealized.type_app realized⟩)
                  | (split at run <;> first
                      | (obtain ⟨storeModels, realized⟩ := ih run
                         exact ⟨storeModels,
                           ConstraintsRealized.type_arrow (by assumption) realized⟩)
                      | (cases run))
                  | (cases run)
          | effect left right =>
              rw [unifyPhase_cons_effect_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                obtain ⟨storeModels, restRealized⟩ := ih run
                refine ⟨storeModels, ?_⟩
                constructor
                · simpa [Constraint.Realized, equal]
                · exact restRealized
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact (not_finished_of_bound_if_eff run).elim)
                  | (obtain ⟨storeModels, realized⟩ := ih run
                     exact ⟨storeModels, ConstraintsRealized.effect_reads realized⟩)
                  | (split at run <;> first
                      | (obtain ⟨storeModels, realized⟩ := ih run
                         exact ⟨storeModels, ConstraintsRealized.effect_reads realized⟩)
                      | (cases run))
                  | (cases run)



private theorem unifyPhase_sound_bound
    {store result : MStore} {fuel : Nat}
    {constraints rest : List Constraint} {valuation : Valuation}
    (run : unifyPhase store fuel constraints = .bound result rest)
    (models : result.Models valuation)
    (restRealized : ConstraintsRealized valuation rest) :
    store.Models valuation ∧ ConstraintsRealized valuation constraints := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest => simp [unifyPhase] at run
  | succ fuel ih =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest =>
          cases constraint with
          | type left right =>
              rw [unifyPhase_cons_type_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                obtain ⟨storeModels, restRealized'⟩ := ih run
                refine ⟨storeModels, ?_⟩
                constructor
                · simpa [Constraint.Realized, equal]
                · exact restRealized'
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact bound_branch_sound_left_type run models restRealized)
                  | (exact bound_branch_sound_right_type run models restRealized)
                  | (obtain ⟨storeModels, realized⟩ := ih run
                     exact ⟨storeModels, ConstraintsRealized.type_arrow (by assumption) realized⟩)
                  | (obtain ⟨storeModels, realized⟩ := ih run
                     exact ⟨storeModels, ConstraintsRealized.type_app realized⟩)
                  | (split at run <;> first
                      | (obtain ⟨storeModels, realized⟩ := ih run
                         exact ⟨storeModels,
                           ConstraintsRealized.type_arrow (by assumption) realized⟩)
                      | (cases run))
                  | (cases run)
          | effect left right =>
              rw [unifyPhase_cons_effect_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                obtain ⟨storeModels, restRealized'⟩ := ih run
                refine ⟨storeModels, ?_⟩
                constructor
                · simpa [Constraint.Realized, equal]
                · exact restRealized'
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact bound_branch_sound_left_eff run models restRealized)
                  | (exact bound_branch_sound_right_eff run models restRealized)
                  | (obtain ⟨storeModels, realized⟩ := ih run
                     exact ⟨storeModels, ConstraintsRealized.effect_reads realized⟩)
                  | (split at run <;> first
                      | (obtain ⟨storeModels, realized⟩ := ih run
                         exact ⟨storeModels, ConstraintsRealized.effect_reads realized⟩)
                      | (cases run))
                  | (cases run)

private theorem unifyLoop_sound
    {fuel : Nat} {store : MStore} {constraints : List Constraint}
    {result : MStore} {valuation : Valuation}
    (run : unifyLoop fuel store constraints = .ok result)
    (models : result.Models valuation) :
    store.Models valuation ∧ ConstraintsRealized valuation constraints :=
  unifyLoop_induction
    (P := fun store constraints result =>
      result.Models valuation → store.Models valuation ∧
        ConstraintsRealized valuation constraints)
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
  change unifyLoop (store.unsolved + 1) store
    [(.type (store.apply left) (store.apply right))] = .ok result at run
  obtain ⟨storeModels, realized⟩ := unifyLoop_sound run models
  refine ⟨storeModels, ?_⟩
  have equation : (store.apply left).realize valuation =
      (store.apply right).realize valuation := realized.1
  have leftEq := MStore.Models.realize_apply storeModels left
  have rightEq := MStore.Models.realize_apply storeModels right
  rw [leftEq, rightEq] at equation
  exact equation

theorem MStore.unifyEff_sound {store result : MStore} {left right : InfEff}
    {valuation : Valuation}
    (run : store.unifyEff left right = .ok result) (models : result.Models valuation) :
    store.Models valuation ∧ left.realize valuation = right.realize valuation := by
  change unifyLoop (store.unsolved + 1) store
    [(.effect (store.applyEff left) (store.applyEff right))] = .ok result at run
  obtain ⟨storeModels, realized⟩ := unifyLoop_sound run models
  refine ⟨storeModels, ?_⟩
  have equation : (store.applyEff left).realize valuation =
      (store.applyEff right).realize valuation := realized.1
  have leftEq := MStore.Models.realize_applyEff storeModels left
  have rightEq := MStore.Models.realize_applyEff storeModels right
  rw [leftEq, rightEq] at equation
  exact equation



private theorem Ty.mem_typeVars_or_effectVars {ty : Ty V} {id : V} (h : id ∈ ty.vars) :
    id ∈ ty.typeVars ∨ id ∈ ty.effectVars := by
  rw [← ModelsLib.Ty.bind_var ty] at h
  rw [ModelsLib.Ty.mem_vars_bind] at h
  rcases h with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · left
    have : id = v := by simpa [Ty.vars] using hw
    simpa [this] using hv
  · right
    have : id = v := by simpa [Eff.vars] using hw
    simpa [this] using hv

private theorem Eff.mem_typeVars_or_effectVars {effect : Eff V} {id : V}
    (h : id ∈ effect.vars) : id ∈ effect.typeVars ∨ id ∈ effect.effectVars := by
  rw [← Eff.bind_var effect] at h
  rw [ModelsLib.Ty.Eff.mem_vars_bind] at h
  rcases h with ⟨v, hv, hw⟩ | ⟨v, hv, hw⟩
  · left
    have : id = v := by simpa [Ty.vars] using hw
    simpa [this] using hv
  · right
    have : id = v := by simpa [Eff.vars] using hw
    simpa [this] using hv

private theorem Ty.mem_vars_substVar_of_mem_of_ne {ty replacement : InfTy} {m target : Nat}
    (member : m ∈ ty.vars) (different : m ≠ target) :
    m ∈ (ty.substVar target replacement).vars := by
  rw [Ty.substVar_bind]
  rw [ModelsLib.Ty.mem_vars_bind]
  rcases Ty.mem_typeVars_or_effectVars member with h | h
  · left
    refine ⟨m, h, ?_⟩
    simp [different, Ty.vars]
  · right
    refine ⟨m, h, ?_⟩
    simp [Eff.vars]

private theorem Eff.mem_vars_substVar_of_mem_of_ne {effect : InfEff} {replacement : InfTy}
    {m target : Nat} (member : m ∈ effect.vars) (different : m ≠ target) :
    m ∈ (effect.subst (substVarSubst target replacement)).vars := by
  rw [Eff.substVar_bind]
  rw [ModelsLib.Ty.Eff.mem_vars_bind]
  rcases Eff.mem_typeVars_or_effectVars member with h | h
  · left
    refine ⟨m, h, ?_⟩
    simp [different, Ty.vars]
  · right
    refine ⟨m, h, ?_⟩
    simp [Eff.vars]

private theorem Ty.mem_vars_substVar_of_mem_typeVars_replacement {ty replacement : InfTy}
    {m target : Nat} (occurs : target ∈ ty.typeVars) (member : m ∈ replacement.vars) :
    m ∈ (ty.substVar target replacement).vars := by
  rw [Ty.substVar_bind]
  rw [ModelsLib.Ty.mem_vars_bind]
  left
  exact ⟨target, occurs, by simpa using member⟩

private theorem Eff.mem_vars_substVar_of_mem_typeVars_replacement {effect : InfEff}
    {replacement : InfTy} {m target : Nat} (occurs : target ∈ effect.typeVars)
    (member : m ∈ replacement.vars) :
    m ∈ (effect.subst (substVarSubst target replacement)).vars := by
  rw [Eff.substVar_bind]
  rw [ModelsLib.Ty.Eff.mem_vars_bind]
  left
  exact ⟨target, occurs, by simpa using member⟩

private theorem Ty.mem_vars_substEffVar_of_mem_of_ne {ty : InfTy} {replacement : InfEff}
    {m target : Nat} (member : m ∈ ty.vars) (different : m ≠ target) :
    m ∈ (ty.substEffVar target replacement).vars := by
  rw [Ty.substEffVar_bind]
  rw [ModelsLib.Ty.mem_vars_bind]
  rcases Ty.mem_typeVars_or_effectVars member with h | h
  · left
    refine ⟨m, h, ?_⟩
    simp [Ty.vars]
  · right
    refine ⟨m, h, ?_⟩
    simp [different, Eff.vars]

private theorem Eff.mem_vars_substEffVar_of_mem_of_ne {effect replacement : InfEff}
    {m target : Nat} (member : m ∈ effect.vars) (different : m ≠ target) :
    m ∈ (effect.subst (substEffVarSubst target replacement)).vars := by
  rw [Eff.substEffVar_bind]
  rw [ModelsLib.Ty.Eff.mem_vars_bind]
  rcases Eff.mem_typeVars_or_effectVars member with h | h
  · left
    refine ⟨m, h, ?_⟩
    simp [Ty.vars]
  · right
    refine ⟨m, h, ?_⟩
    simp [different, Eff.vars]

private theorem Ty.mem_vars_substEffVar_of_mem_effectVars_replacement {ty : InfTy}
    {replacement : InfEff} {m target : Nat} (occurs : target ∈ ty.effectVars)
    (member : m ∈ replacement.vars) :
    m ∈ (ty.substEffVar target replacement).vars := by
  rw [Ty.substEffVar_bind]
  rw [ModelsLib.Ty.mem_vars_bind]
  right
  exact ⟨target, occurs, by simpa using member⟩

private theorem Eff.mem_vars_substEffVar_of_mem_effectVars_replacement {effect : InfEff}
    {replacement : InfEff} {m target : Nat} (occurs : target ∈ effect.effectVars)
    (member : m ∈ replacement.vars) :
    m ∈ (effect.subst (substEffVarSubst target replacement)).vars := by
  rw [Eff.substEffVar_bind]
  rw [ModelsLib.Ty.Eff.mem_vars_bind]
  right
  exact ⟨target, occurs, by simpa using member⟩



private theorem MStore.canBind_data {store : MStore} {id : Nat} {ty : InfTy}
    (guard : store.canBind id ty = true) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = none := by
  obtain ⟨entry, hentry, _, hsol, _, _⟩ := MStore.canBind_iff.mp guard
  exact ⟨entry, hentry, hsol⟩

private theorem MStore.canBindEff_data {store : MStore} {id : Nat} {effect : InfEff}
    (guard : store.canBindEff id effect = true) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = none := by
  obtain ⟨entry, hentry, _, hsol, _, _⟩ := MStore.canBindEff_iff.mp guard
  exact ⟨entry, hentry, hsol⟩




/-! ## Well-sortedness -/

private theorem MStore.sortOf_solve (store : MStore) (id : Nat) (ty : InfTy) (j : Nat) :
    (store.solve id ty).sortOf j = store.sortOf j := by
  unfold MStore.sortOf
  rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?]
  cases h : store[j]? with
  | none => simp
  | some val => split <;> rfl

private theorem MStore.sortOf_solveEff (store : MStore) (id : Nat) (effect : InfEff) (j : Nat) :
    (store.solveEff id effect).sortOf j = store.sortOf j := by
  unfold MStore.sortOf
  rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?]
  cases h : store[j]? with
  | none => simp
  | some val => split <;> rfl

private theorem Ty.WellSorted.substVar {store : MStore} {ty replacement : InfTy}
    {target : Nat} (h : ty.WellSorted store) (replacementSorted : replacement.WellSorted store) :
    (ty.substVar target replacement).WellSorted (store.solve target replacement) := by
  constructor
  · intro id member
    rw [MStore.sortOf_solve]
    rcases Ty.typeVars_substVar_subset member with ⟨old, _⟩ | new
    · exact h.1 id old
    · exact replacementSorted.1 id new
  · intro id member
    rw [MStore.sortOf_solve]
    rcases Ty.effectVars_substVar_subset member with old | new
    · exact h.2 id old
    · exact replacementSorted.2 id new

private theorem Eff.WellSorted.substVar {store : MStore} {effect : InfEff} {replacement : InfTy}
    {target : Nat} (h : effect.WellSorted store) (replacementSorted : replacement.WellSorted store) :
    (effect.subst (substVarSubst target replacement)).WellSorted (store.solve target replacement) := by
  constructor
  · intro id member
    rw [MStore.sortOf_solve]
    rcases Eff.typeVars_substVar_subset member with ⟨old, _⟩ | new
    · exact h.1 id old
    · exact replacementSorted.1 id new
  · intro id member
    rw [MStore.sortOf_solve]
    rcases Eff.effectVars_substVar_subset member with old | new
    · exact h.2 id old
    · exact replacementSorted.2 id new

private theorem Ty.WellSorted.substEffVar {store : MStore} {ty : InfTy} {replacement : InfEff}
    {target : Nat} (h : ty.WellSorted store) (replacementSorted : replacement.WellSorted store) :
    (ty.substEffVar target replacement).WellSorted (store.solveEff target replacement) := by
  constructor
  · intro id member
    rw [MStore.sortOf_solveEff]
    rcases Ty.typeVars_substEffVar_subset member with old | new
    · exact h.1 id old
    · exact replacementSorted.1 id new
  · intro id member
    rw [MStore.sortOf_solveEff]
    rcases Ty.effectVars_substEffVar_subset member with ⟨old, _⟩ | new
    · exact h.2 id old
    · exact replacementSorted.2 id new

private theorem Eff.WellSorted.substEffVar {store : MStore} {effect replacement : InfEff}
    {target : Nat} (h : effect.WellSorted store) (replacementSorted : replacement.WellSorted store) :
    (effect.subst (substEffVarSubst target replacement)).WellSorted
      (store.solveEff target replacement) := by
  constructor
  · intro id member
    rw [MStore.sortOf_solveEff]
    rcases Eff.typeVars_substEffVar_subset member with old | new
    · exact h.1 id old
    · exact replacementSorted.1 id new
  · intro id member
    rw [MStore.sortOf_solveEff]
    rcases Eff.effectVars_substEffVar_subset member with ⟨old, _⟩ | new
    · exact h.2 id old
    · exact replacementSorted.2 id new

private theorem MSolution.WellSorted.substVar {store : MStore} {sol : MSolution}
    {replacement : InfTy} {target : Nat}
    (h : sol.WellSorted store) (replacementSorted : replacement.WellSorted store) :
    (sol.subst (substVarSubst target replacement)).WellSorted (store.solve target replacement) := by
  cases sol with
  | type ty => exact Ty.WellSorted.substVar h replacementSorted
  | effect e => exact Eff.WellSorted.substVar h replacementSorted

private theorem MSolution.WellSorted.substEffVar {store : MStore} {sol : MSolution}
    {replacement : InfEff} {target : Nat}
    (h : sol.WellSorted store) (replacementSorted : replacement.WellSorted store) :
    (sol.subst (substEffVarSubst target replacement)).WellSorted
      (store.solveEff target replacement) := by
  cases sol with
  | type ty => exact Ty.WellSorted.substEffVar h replacementSorted
  | effect e => exact Eff.WellSorted.substEffVar h replacementSorted



private theorem MStore.lookup_some_getElem? {store : MStore} {id : Nat} {ty : InfTy}
    (h : store.lookup id = some ty) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.type ty) := by
  unfold MStore.lookup at h
  cases hg : store[id]? with
  | none => simp [hg] at h
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      cases hs : entry.solution with
      | none => simp [hg, hs] at h
      | some sol =>
          cases sol with
          | type ty' =>
              have h' : ty' = ty := by simpa [hg, hs] using h
              rw [h']
          | effect e => simp [hg, hs] at h

private theorem MStore.lookupEff_some_getElem? {store : MStore} {id : Nat} {effect : InfEff}
    (h : store.lookupEff id = some effect) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.effect effect) := by
  unfold MStore.lookupEff at h
  cases hg : store[id]? with
  | none => simp [hg] at h
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      cases hs : entry.solution with
      | none => simp [hg, hs] at h
      | some sol =>
          cases sol with
          | type ty => simp [hg, hs] at h
          | effect e =>
              have h' : e = effect := by simpa [hg, hs] using h
              rw [h']

mutual
private theorem MStore.apply_wellSorted {store : MStore} (safe : store.Safe) {ty : InfTy}
    (h : ty.WellSorted store) : (store.apply ty).WellSorted store := by
  cases ty with
  | prim | bvar | rigid | con => trivial
  | var id =>
      rw [MStore.apply_var]
      cases hlookup : store.lookup id with
      | none =>
          simpa [Ty.WellSorted, Ty.typeVars, Ty.effectVars, hlookup] using h
      | some replacement =>
          obtain ⟨entry, hget, hsol⟩ := MStore.lookup_some_getElem? hlookup
          have sorted := safe.solutionsSorted id entry (.type replacement) hget hsol
          simpa using sorted
  | arrow domain mode effect codomain =>
      have hd : domain.WellSorted store :=
        ⟨fun id m => h.1 id (by simp [Ty.typeVars, m]),
          fun id m => h.2 id (by simp [Ty.effectVars, m])⟩
      have he : effect.WellSorted store :=
        ⟨fun id m => h.1 id (by simp [Ty.typeVars, m]),
          fun id m => h.2 id (by simp [Ty.effectVars, m])⟩
      have hc : codomain.WellSorted store :=
        ⟨fun id m => h.1 id (by simp [Ty.typeVars, m]),
          fun id m => h.2 id (by simp [Ty.effectVars, m])⟩
      rw [MStore.apply_arrow]
      constructor
      · intro id mem
        simp only [Ty.typeVars, List.mem_append] at mem
        rcases mem with (mem | mem) | mem
        · exact (MStore.apply_wellSorted safe hd).1 id mem
        · exact (MStore.applyEff_wellSorted safe he).1 id mem
        · exact (MStore.apply_wellSorted safe hc).1 id mem
      · intro id mem
        simp only [Ty.effectVars, List.mem_append] at mem
        rcases mem with (mem | mem) | mem
        · exact (MStore.apply_wellSorted safe hd).2 id mem
        · exact (MStore.applyEff_wellSorted safe he).2 id mem
        · exact (MStore.apply_wellSorted safe hc).2 id mem
  | app function argument =>
      have hf : function.WellSorted store :=
        ⟨fun id m => h.1 id (by simp [Ty.typeVars, m]),
          fun id m => h.2 id (by simp [Ty.effectVars, m])⟩
      have ha : argument.WellSorted store :=
        ⟨fun id m => h.1 id (by simp [Ty.typeVars, m]),
          fun id m => h.2 id (by simp [Ty.effectVars, m])⟩
      rw [MStore.apply_app]
      constructor
      · intro id mem
        simp only [Ty.typeVars, List.mem_append] at mem
        rcases mem with mem | mem
        · exact (MStore.apply_wellSorted safe hf).1 id mem
        · exact (MStore.apply_wellSorted safe ha).1 id mem
      · intro id mem
        simp only [Ty.effectVars, List.mem_append] at mem
        rcases mem with mem | mem
        · exact (MStore.apply_wellSorted safe hf).2 id mem
        · exact (MStore.apply_wellSorted safe ha).2 id mem

private theorem MStore.applyEff_wellSorted {store : MStore} (safe : store.Safe) {effect : InfEff}
    (h : effect.WellSorted store) : (store.applyEff effect).WellSorted store := by
  cases effect with
  | pure | bvar | rigid => trivial
  | var id =>
      rw [MStore.applyEff_var]
      cases hlookup : store.lookupEff id with
      | none =>
          simpa [Eff.WellSorted, Eff.typeVars, Eff.effectVars, hlookup] using h
      | some replacement =>
          obtain ⟨entry, hget, hsol⟩ := MStore.lookupEff_some_getElem? hlookup
          have sorted := safe.solutionsSorted id entry (.effect replacement) hget hsol
          simpa using sorted
  | reads version =>
      rw [MStore.applyEff_reads]
      exact MStore.apply_wellSorted safe h
end



private theorem MStore.not_mem_vars_of_resolved_lookup {store : MStore} {ty : InfTy}
    (safe : store.Safe) (sorted : ty.WellSorted store) (resolved : store.apply ty = ty)
    {j : Nat} {entry : MEntry} {solution : InfTy} (lookup : store[j]? = some entry)
    (sol : entry.solution = some (.type solution)) : j ∉ ty.vars := by
  intro member
  rcases Ty.mem_typeVars_or_effectVars member with hty | heff
  · have noneLookup := MStore.lookup_none_of_resolved_type (MStore.safe_normalized safe) resolved hty
    simp [MStore.lookup, lookup, sol] at noneLookup
  · have sortType : store.sortOf j = some .type := by
      unfold MStore.sortOf
      rw [lookup]
      have hsorted := safe.sorted j entry (.type solution) lookup sol
      rcases hsorted with ⟨hs, _⟩ | ⟨hs, hsolEq⟩
      · simp [hs]
      · rcases hsolEq with ⟨e, he⟩
        cases he
    have sortEffect := sorted.2 j heff
    rw [sortEffect] at sortType
    exact nomatch sortType

private theorem MStore.not_mem_vars_of_resolved_lookupEff {store : MStore} {effect : InfEff}
    (safe : store.Safe) (sorted : effect.WellSorted store) (resolved : store.applyEff effect = effect)
    {j : Nat} {entry : MEntry} {solution : InfEff} (lookup : store[j]? = some entry)
    (sol : entry.solution = some (.effect solution)) : j ∉ effect.vars := by
  intro member
  rcases Eff.mem_typeVars_or_effectVars member with hty | heff
  · have sortEffect : store.sortOf j = some .effect := by
      unfold MStore.sortOf
      rw [lookup]
      have hsorted := safe.sorted j entry (.effect solution) lookup sol
      rcases hsorted with ⟨hs, hsolEq⟩ | ⟨hs, _⟩
      · rcases hsolEq with ⟨ty, hty⟩
        cases hty
      · simp [hs]
    have sortType := sorted.1 j hty
    rw [sortEffect] at sortType
    exact nomatch sortType
  · have noneLookup := MStore.lookupEff_none_of_resolved_eff (MStore.safe_normalized safe) resolved heff
    simp [MStore.lookupEff, lookup, sol] at noneLookup



private theorem MStore.not_mem_vars_of_resolved_solution {store : MStore} {ty : InfTy}
    (safe : store.Safe) (sorted : ty.WellSorted store) (resolved : store.apply ty = ty)
    {j : Nat} {entry : MEntry} {sol : MSolution} (lookup : store[j]? = some entry)
    (hsol : entry.solution = some sol) : j ∉ ty.vars := by
  intro member
  rcases Ty.mem_typeVars_or_effectVars member with hty | heff
  · have sortType := sorted.1 j hty
    have hsorted := safe.sorted j entry sol lookup hsol
    rcases hsorted with ⟨hs, solTy⟩ | ⟨hs, solEff⟩
    · obtain ⟨solution, rfl⟩ := solTy
      have noneLookup := MStore.lookup_none_of_resolved_type (MStore.safe_normalized safe)
        resolved hty
      simp [MStore.lookup, lookup, hsol] at noneLookup
    · have hsortEq : entry.sort = .type := by
        have := sortType
        unfold MStore.sortOf at this
        rw [lookup] at this
        simp only [Option.map_some] at this
        exact Option.some.inj this
      rw [hs] at hsortEq
      cases hsortEq
  · have sortEffect := sorted.2 j heff
    have hsorted := safe.sorted j entry sol lookup hsol
    rcases hsorted with ⟨hs, solTy⟩ | ⟨hs, solEff⟩
    · have hsortEq : entry.sort = .effect := by
        have := sortEffect
        unfold MStore.sortOf at this
        rw [lookup] at this
        simp only [Option.map_some] at this
        exact Option.some.inj this
      rw [hs] at hsortEq
      cases hsortEq
    · obtain ⟨solution, rfl⟩ := solEff
      have noneLookup := MStore.lookupEff_none_of_resolved_type (MStore.safe_normalized safe)
        resolved heff
      simp [MStore.lookupEff, lookup, hsol] at noneLookup



private theorem MStore.solve_leveled {store : MStore} {id : Nat} {ty : InfTy}
    (safe : store.Safe) (guard : store.canBind id ty = true)
    (resolved : store.apply ty = ty) (tySorted : ty.WellSorted store) :
    (store.solve id ty).Leveled := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBind_iff.mp guard
  have hlevel : store.levelOf id = entry.level := by
    unfold MStore.levelOf; rw [hentry]; rfl
  intro j entry' sol hEntry hSol
  by_cases same : j = id
  · subst j
    rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?] at hEntry
    rw [hentry] at hEntry
    simp only [Option.map_some] at hEntry
    injection hEntry with hEq
    subst entry'
    injection hSol with hsolEq
    cases hsolEq
    refine ⟨?_, ?_⟩
    · rw [hlevel]; exact hwf
    · intro m hm
      have hmne : m ≠ id := fun sameId => MStore.not_mem_vars_of_canBind guard (sameId ▸ hm)
      rw [MStore.levelOf_solve]
      simp only [hmne, if_false, hm, if_true]
      rw [hlevel]
      exact Nat.min_le_right _ _
  · rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?] at hEntry
    cases hj : store[j]? with
    | none => rw [hj] at hEntry; simp at hEntry
    | some old =>
        rw [hj] at hEntry
        simp only [Option.map_some, same, if_false] at hEntry
        injection hEntry with hEq
        subst entry'
        cases hsold : old.solution with
        | none => rw [hsold] at hSol; simp at hSol
        | some oldSol =>
            rw [hsold] at hSol
            simp only [Option.map_some] at hSol
            injection hSol with hsolEq
            cases hsolEq
            have hnotmem : j ∉ ty.vars :=
              MStore.not_mem_vars_of_resolved_solution safe tySorted resolved hj hsold
            have hlevelEq : (if j ∈ ty.vars then min old.level (store.levelOf id)
                else old.level) = old.level := by simp [hnotmem]
            cases oldSol with
            | type previous =>
                have hprev := safe.leveled j old (.type previous) hj hsold
                refine ⟨?_, ?_⟩
                · rw [hlevelEq]
                  change (previous.substVar id ty).WF old.level
                  by_cases hid : id ∈ previous.vars
                  · have hle : store.levelOf id ≤ old.level := hprev.2 id hid
                    have hle' : entry.level ≤ old.level := by
                      rw [← hlevel]; exact hle
                    have htyWf : ty.WF old.level :=
                      ModelsLib.Ty.Scoped.mono hwf hle' (le_refl 0) (le_refl 0)
                    exact Ty.substVar_wf hprev.1 htyWf
                  · rw [Ty.substVar_eq_self_of_not_mem hid]
                    exact hprev.1
                · rw [hlevelEq]
                  intro m hm
                  rcases Ty.mem_vars_substVar_subset hm with hold | ⟨hidmem, hmty⟩
                  · exact le_trans (MStore.levelOf_solve_le store id m ty)
                      (hprev.2 m hold)
                  · have hmne : m ≠ id :=
                      fun sameId => MStore.not_mem_vars_of_canBind guard (sameId ▸ hmty)
                    have hle : store.levelOf id ≤ old.level := hprev.2 id hidmem
                    rw [MStore.levelOf_solve]
                    simp only [hmne, if_false, hmty, if_true]
                    exact le_trans (Nat.min_le_right _ _) hle
            | effect e =>
                have hprev := safe.leveled j old (.effect e) hj hsold
                refine ⟨?_, ?_⟩
                · rw [hlevelEq]
                  change (e.subst (substVarSubst id ty)).WF old.level
                  by_cases hid : id ∈ e.vars
                  · have hle : store.levelOf id ≤ old.level := hprev.2 id hid
                    have hle' : entry.level ≤ old.level := by
                      rw [← hlevel]; exact hle
                    have htyWf : ty.WF old.level :=
                      ModelsLib.Ty.Scoped.mono hwf hle' (le_refl 0) (le_refl 0)
                    exact Eff.substVar_wf hprev.1 htyWf
                  · rw [Eff.substVar_eq_self_of_not_mem hid]
                    exact hprev.1
                · rw [hlevelEq]
                  intro m hm
                  rcases Eff.mem_vars_substVar_subset hm with hold | ⟨hidmem, hmty⟩
                  · exact le_trans (MStore.levelOf_solve_le store id m ty)
                      (hprev.2 m hold)
                  · have hmne : m ≠ id :=
                      fun sameId => MStore.not_mem_vars_of_canBind guard (sameId ▸ hmty)
                    have hle : store.levelOf id ≤ old.level := hprev.2 id hidmem
                    rw [MStore.levelOf_solve]
                    simp only [hmne, if_false, hmty, if_true]
                    exact le_trans (Nat.min_le_right _ _) hle



private theorem MStore.not_mem_vars_of_resolved_solution_eff {store : MStore} {effect : InfEff}
    (safe : store.Safe) (sorted : effect.WellSorted store)
    (resolved : store.applyEff effect = effect)
    {j : Nat} {entry : MEntry} {sol : MSolution} (lookup : store[j]? = some entry)
    (hsol : entry.solution = some sol) : j ∉ effect.vars := by
  intro member
  rcases Eff.mem_typeVars_or_effectVars member with hty | heff
  · have sortType := sorted.1 j hty
    have hsorted := safe.sorted j entry sol lookup hsol
    rcases hsorted with ⟨hs, solTy⟩ | ⟨hs, solEff⟩
    · obtain ⟨solution, rfl⟩ := solTy
      have noneLookup := MStore.lookup_none_of_resolved_eff (MStore.safe_normalized safe)
        resolved hty
      simp [MStore.lookup, lookup, hsol] at noneLookup
    · have sortEffect' : store.sortOf j = some .effect := by
        unfold MStore.sortOf
        rw [lookup]
        simp only [Option.map_some]
        rw [hs]
      rw [sortEffect'] at sortType
      cases sortType
  · have sortEffect := sorted.2 j heff
    have hsorted := safe.sorted j entry sol lookup hsol
    rcases hsorted with ⟨hs, solTy⟩ | ⟨hs, solEff⟩
    · have sortType' : store.sortOf j = some .type := by
        unfold MStore.sortOf
        rw [lookup]
        simp only [Option.map_some]
        rw [hs]
      rw [sortType'] at sortEffect
      cases sortEffect
    · obtain ⟨solution, rfl⟩ := solEff
      have noneLookup := MStore.lookupEff_none_of_resolved_eff (MStore.safe_normalized safe)
        resolved heff
      simp [MStore.lookupEff, lookup, hsol] at noneLookup

private theorem MStore.solveEff_leveled {store : MStore} {id : Nat} {effect : InfEff}
    (safe : store.Safe) (guard : store.canBindEff id effect = true)
    (resolved : store.applyEff effect = effect) (effectSorted : effect.WellSorted store) :
    (store.solveEff id effect).Leveled := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBindEff_iff.mp guard
  have hlevel : store.levelOf id = entry.level := by
    unfold MStore.levelOf; rw [hentry]; rfl
  intro j entry' sol hEntry hSol
  by_cases same : j = id
  · subst j
    rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?] at hEntry
    rw [hentry] at hEntry
    simp only [Option.map_some] at hEntry
    injection hEntry with hEq
    subst entry'
    injection hSol with hsolEq
    cases hsolEq
    refine ⟨?_, ?_⟩
    · rw [hlevel]; exact hwf
    · intro m hm
      have hmne : m ≠ id := fun sameId => MStore.not_mem_vars_of_canBindEff guard (sameId ▸ hm)
      rw [MStore.levelOf_solveEff]
      simp only [hmne, if_false, hm, if_true]
      rw [hlevel]
      exact Nat.min_le_right _ _
  · rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?] at hEntry
    cases hj : store[j]? with
    | none => rw [hj] at hEntry; simp at hEntry
    | some old =>
        rw [hj] at hEntry
        simp only [Option.map_some, same, if_false] at hEntry
        injection hEntry with hEq
        subst entry'
        cases hsold : old.solution with
        | none => rw [hsold] at hSol; simp at hSol
        | some oldSol =>
            rw [hsold] at hSol
            simp only [Option.map_some] at hSol
            injection hSol with hsolEq
            cases hsolEq
            have hnotmem : j ∉ effect.vars :=
              MStore.not_mem_vars_of_resolved_solution_eff safe effectSorted resolved hj hsold
            have hlevelEq : (if j ∈ effect.vars then min old.level (store.levelOf id)
                else old.level) = old.level := by simp [hnotmem]
            cases oldSol with
            | type previous =>
                have hprev := safe.leveled j old (.type previous) hj hsold
                refine ⟨?_, ?_⟩
                · rw [hlevelEq]
                  change (previous.substEffVar id effect).WF old.level
                  by_cases hid : id ∈ previous.vars
                  · have hle : store.levelOf id ≤ old.level := hprev.2 id hid
                    have hle' : entry.level ≤ old.level := by
                      rw [← hlevel]; exact hle
                    have htyWf : effect.WF old.level :=
                      ModelsLib.Ty.Eff.Scoped.mono hwf hle' (le_refl 0) (le_refl 0)
                    exact Ty.substEffVar_wf hprev.1 htyWf
                  · rw [Ty.substEffVar_eq_self_of_not_mem hid]
                    exact hprev.1
                · rw [hlevelEq]
                  intro m hm
                  rcases Ty.mem_vars_substEffVar_subset hm with hold | ⟨hidmem, hmty⟩
                  · exact le_trans (MStore.levelOf_solveEff_le store id m effect)
                      (hprev.2 m hold)
                  · have hmne : m ≠ id :=
                      fun sameId => MStore.not_mem_vars_of_canBindEff guard (sameId ▸ hmty)
                    have hle : store.levelOf id ≤ old.level := hprev.2 id hidmem
                    rw [MStore.levelOf_solveEff]
                    simp only [hmne, if_false, hmty, if_true]
                    exact le_trans (Nat.min_le_right _ _) hle
            | effect e =>
                have hprev := safe.leveled j old (.effect e) hj hsold
                refine ⟨?_, ?_⟩
                · rw [hlevelEq]
                  change (e.subst (substEffVarSubst id effect)).WF old.level
                  by_cases hid : id ∈ e.vars
                  · have hle : store.levelOf id ≤ old.level := hprev.2 id hid
                    have hle' : entry.level ≤ old.level := by
                      rw [← hlevel]; exact hle
                    have htyWf : effect.WF old.level :=
                      ModelsLib.Ty.Eff.Scoped.mono hwf hle' (le_refl 0) (le_refl 0)
                    exact Eff.substEffVar_wf hprev.1 htyWf
                  · rw [Eff.substEffVar_eq_self_of_not_mem hid]
                    exact hprev.1
                · rw [hlevelEq]
                  intro m hm
                  rcases Eff.mem_vars_substEffVar_subset hm with hold | ⟨hidmem, hmty⟩
                  · exact le_trans (MStore.levelOf_solveEff_le store id m effect)
                      (hprev.2 m hold)
                  · have hmne : m ≠ id :=
                      fun sameId => MStore.not_mem_vars_of_canBindEff guard (sameId ▸ hmty)
                    have hle : store.levelOf id ≤ old.level := hprev.2 id hidmem
                    rw [MStore.levelOf_solveEff]
                    simp only [hmne, if_false, hmty, if_true]
                    exact le_trans (Nat.min_le_right _ _) hle



private theorem Ty.Unsolved_of_resolved {store : MStore} {ty : InfTy}
    (norm : store.Normalized) (resolved : store.apply ty = ty) : ty.Unsolved store :=
  ⟨fun _ h => MStore.lookup_none_of_resolved_type norm resolved h,
    fun _ h => MStore.lookupEff_none_of_resolved_type norm resolved h⟩

private theorem Eff.Unsolved_of_resolved {store : MStore} {effect : InfEff}
    (norm : store.Normalized) (resolved : store.applyEff effect = effect) :
    effect.Unsolved store :=
  ⟨fun _ h => MStore.lookup_none_of_resolved_eff norm resolved h,
    fun _ h => MStore.lookupEff_none_of_resolved_eff norm resolved h⟩

private theorem MStore.lookupEff_solve_self_none (store : MStore) (id : Nat) (ty : InfTy) :
    (store.solve id ty).lookupEff id = none := by
  unfold MStore.lookupEff
  rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?]
  cases h : store[id]? <;> simp

private theorem MStore.lookup_solveEff_self_none (store : MStore) (id : Nat) (effect : InfEff) :
    (store.solveEff id effect).lookup id = none := by
  unfold MStore.lookup
  rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?]
  cases h : store[id]? <;> simp


private theorem Ty.Unsolved.substVar {store : MStore} {ty replacement : InfTy} {target : Nat}
    (h : ty.Unsolved store) (replacementUn : replacement.Unsolved (store.solve target replacement)) :
    (ty.substVar target replacement).Unsolved (store.solve target replacement) := by
  constructor
  · intro id member
    rcases Ty.typeVars_substVar_subset member with ⟨old, ne⟩ | new
    · rw [MStore.lookup_solve_of_ne store target id replacement ne]
      rw [h.1 id old]; rfl
    · exact replacementUn.1 id new
  · intro id member
    rcases Ty.effectVars_substVar_subset member with old | new
    · by_cases same : id = target
      · rw [same]
        exact MStore.lookupEff_solve_self_none store target replacement
      · rw [MStore.lookupEff_solve_of_ne store target id replacement same]
        rw [h.2 id old]; rfl
    · exact replacementUn.2 id new

private theorem Eff.Unsolved.substVar {store : MStore} {effect : InfEff} {replacement : InfTy}
    {target : Nat} (h : effect.Unsolved store)
    (replacementUn : replacement.Unsolved (store.solve target replacement)) :
    (effect.subst (substVarSubst target replacement)).Unsolved (store.solve target replacement) := by
  constructor
  · intro id member
    rcases Eff.typeVars_substVar_subset member with ⟨old, ne⟩ | new
    · rw [MStore.lookup_solve_of_ne store target id replacement ne]
      rw [h.1 id old]; rfl
    · exact replacementUn.1 id new
  · intro id member
    rcases Eff.effectVars_substVar_subset member with old | new
    · by_cases same : id = target
      · rw [same]
        exact MStore.lookupEff_solve_self_none store target replacement
      · rw [MStore.lookupEff_solve_of_ne store target id replacement same]
        rw [h.2 id old]; rfl
    · exact replacementUn.2 id new

private theorem Ty.Unsolved.substEffVar {store : MStore} {ty : InfTy} {replacement : InfEff}
    {target : Nat} (h : ty.Unsolved store)
    (replacementUn : replacement.Unsolved (store.solveEff target replacement)) :
    (ty.substEffVar target replacement).Unsolved (store.solveEff target replacement) := by
  constructor
  · intro id member
    rcases Ty.typeVars_substEffVar_subset member with old | new
    · by_cases same : id = target
      · rw [same]
        exact MStore.lookup_solveEff_self_none store target replacement
      · rw [MStore.lookup_solveEff_of_ne store target id replacement same]
        rw [h.1 id old]; rfl
    · exact replacementUn.1 id new
  · intro id member
    rcases Ty.effectVars_substEffVar_subset member with ⟨old, ne⟩ | new
    · rw [MStore.lookupEff_solveEff_of_ne store target id replacement ne]
      rw [h.2 id old]; rfl
    · exact replacementUn.2 id new

private theorem Eff.Unsolved.substEffVar {store : MStore} {effect replacement : InfEff}
    {target : Nat} (h : effect.Unsolved store)
    (replacementUn : replacement.Unsolved (store.solveEff target replacement)) :
    (effect.subst (substEffVarSubst target replacement)).Unsolved
      (store.solveEff target replacement) := by
  constructor
  · intro id member
    rcases Eff.typeVars_substEffVar_subset member with old | new
    · by_cases same : id = target
      · rw [same]
        exact MStore.lookup_solveEff_self_none store target replacement
      · rw [MStore.lookup_solveEff_of_ne store target id replacement same]
        rw [h.1 id old]; rfl
    · exact replacementUn.1 id new
  · intro id member
    rcases Eff.effectVars_substEffVar_subset member with ⟨old, ne⟩ | new
    · rw [MStore.lookupEff_solveEff_of_ne store target id replacement ne]
      rw [h.2 id old]; rfl
    · exact replacementUn.2 id new

private theorem MSolution.Unsolved.substVar {store : MStore} {sol : MSolution}
    {replacement : InfTy} {target : Nat} (h : sol.Unsolved store)
    (replacementUn : replacement.Unsolved (store.solve target replacement)) :
    (sol.subst (substVarSubst target replacement)).Unsolved (store.solve target replacement) := by
  cases sol with
  | type ty => exact Ty.Unsolved.substVar h replacementUn
  | effect e => exact Eff.Unsolved.substVar h replacementUn

private theorem MSolution.Unsolved.substEffVar {store : MStore} {sol : MSolution}
    {replacement : InfEff} {target : Nat} (h : sol.Unsolved store)
    (replacementUn : replacement.Unsolved (store.solveEff target replacement)) :
    (sol.subst (substEffVarSubst target replacement)).Unsolved
      (store.solveEff target replacement) := by
  cases sol with
  | type ty => exact Ty.Unsolved.substEffVar h replacementUn
  | effect e => exact Eff.Unsolved.substEffVar h replacementUn





private theorem Ty.substVar_allocated {store : MStore} {previous replacement : InfTy}
    {target : Nat} (previousAllocated : previous.Allocated store)
    (replacementAllocated : replacement.Allocated store) :
    (previous.substVar target replacement).Allocated store := by
  intro id member
  rcases Ty.mem_vars_substVar member with old | new
  · exact previousAllocated id old
  · exact replacementAllocated id new

private theorem Eff.substVar_allocated {store : MStore} {previous : InfEff}
    {replacement : InfTy} {target : Nat} (previousAllocated : previous.Allocated store)
    (replacementAllocated : replacement.Allocated store) :
    (previous.subst (substVarSubst target replacement)).Allocated store := by
  intro id member
  rcases Eff.mem_vars_substVar member with old | new
  · exact previousAllocated id old
  · exact replacementAllocated id new

private theorem Ty.substEffVar_allocated {store : MStore} {previous : InfTy}
    {replacement : InfEff} {target : Nat} (previousAllocated : previous.Allocated store)
    (replacementAllocated : replacement.Allocated store) :
    (previous.substEffVar target replacement).Allocated store := by
  intro id member
  rcases Ty.mem_vars_substEffVar replacement member with old | new
  · exact previousAllocated id old
  · exact replacementAllocated id new

private theorem Eff.substEffVar_allocated {store : MStore} {previous replacement : InfEff}
    {target : Nat} (previousAllocated : previous.Allocated store)
    (replacementAllocated : replacement.Allocated store) :
    (previous.subst (substEffVarSubst target replacement)).Allocated store := by
  intro id member
  rcases Eff.mem_vars_substEffVar member with old | new
  · exact previousAllocated id old
  · exact replacementAllocated id new



private theorem MStore.solve_normalized {store : MStore} {id : Nat} {ty : InfTy}
    (safe : store.Safe) (guard : store.canBind id ty = true)
    (resolved : store.apply ty = ty) : (store.solve id ty).Normalized := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBind_iff.mp guard
  have hnotmem : id ∉ ty.vars := MStore.not_mem_vars_of_canBind guard
  have tyUn : ty.Unsolved store :=
    Ty.Unsolved_of_resolved (MStore.safe_normalized safe) resolved
  have tyUn' : ty.Unsolved (store.solve id ty) := by
    constructor
    · intro m hm
      have hmne : m ≠ id := fun same =>
        hnotmem (Ty.mem_vars_of_mem_typeVars (same ▸ hm))
      rw [MStore.lookup_solve_of_ne store id m ty hmne]
      rw [tyUn.1 m hm]; rfl
    · intro m hm
      have hmne : m ≠ id := fun same =>
        hnotmem (Ty.mem_vars_of_mem_effectVars (same ▸ hm))
      rw [MStore.lookupEff_solve_of_ne store id m ty hmne]
      rw [tyUn.2 m hm]; rfl
  constructor
  · intro j sol hlookup
    by_cases same : j = id
    · subst j
      rw [MStore.lookup_solve_self store id ty hentry] at hlookup
      injection hlookup with hsol
      rw [← hsol]
      exact tyUn'
    · rw [MStore.lookup_solve_of_ne store id j ty same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq]
      exact Ty.Unsolved.substVar (safe.normalized j previous hprev) tyUn'
  · intro j effect hlookup
    by_cases same : j = id
    · subst j
      rw [MStore.lookupEff_solve_self_none store id ty] at hlookup
      exact nomatch hlookup
    · rw [MStore.lookupEff_solve_of_ne store id j ty same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq]
      exact Eff.Unsolved.substVar (safe.normalizedEff j previous hprev) tyUn'

private theorem MStore.solveEff_normalized {store : MStore} {id : Nat} {effect : InfEff}
    (safe : store.Safe) (guard : store.canBindEff id effect = true)
    (resolved : store.applyEff effect = effect) : (store.solveEff id effect).Normalized := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBindEff_iff.mp guard
  have hnotmem : id ∉ effect.vars := MStore.not_mem_vars_of_canBindEff guard
  have effectUn : effect.Unsolved store :=
    Eff.Unsolved_of_resolved (MStore.safe_normalized safe) resolved
  have effectUn' : effect.Unsolved (store.solveEff id effect) := by
    constructor
    · intro m hm
      have hmne : m ≠ id := fun same =>
        hnotmem (Eff.mem_vars_of_mem_typeVars (same ▸ hm))
      rw [MStore.lookup_solveEff_of_ne store id m effect hmne]
      rw [effectUn.1 m hm]; rfl
    · intro m hm
      have hmne : m ≠ id := fun same =>
        hnotmem (Eff.mem_vars_of_mem_effectVars (same ▸ hm))
      rw [MStore.lookupEff_solveEff_of_ne store id m effect hmne]
      rw [effectUn.2 m hm]; rfl
  constructor
  · intro j sol hlookup
    by_cases same : j = id
    · subst j
      rw [MStore.lookup_solveEff_self_none store id effect] at hlookup
      exact nomatch hlookup
    · rw [MStore.lookup_solveEff_of_ne store id j effect same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq]
      exact Ty.Unsolved.substEffVar (safe.normalized j previous hprev) effectUn'
  · intro j sol hlookup
    by_cases same : j = id
    · subst j
      rw [MStore.lookupEff_solveEff_self store id effect hentry] at hlookup
      injection hlookup with hsol
      rw [← hsol]
      exact effectUn'
    · rw [MStore.lookupEff_solveEff_of_ne store id j effect same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq]
      exact Eff.Unsolved.substEffVar (safe.normalizedEff j previous hprev) effectUn'





private theorem MStore.solve_allocated {store : MStore} {id : Nat} {ty : InfTy}
    (allocates : store.Allocates) (tyAllocated : ty.Allocated store) :
    (store.solve id ty).Allocates := by
  constructor
  · intro j solution hlookup
    by_cases same : j = id
    · subst j
      have solutionEq : solution = ty := by
        unfold MStore.lookup at hlookup
        rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?] at hlookup
        cases hid : store[id]? with
        | none => simp [hid] at hlookup
        | some entry =>
            simp [hid] at hlookup
            exact hlookup.symm
      rw [solutionEq]
      intro m hm
      have := tyAllocated m hm
      simpa [MStore.solve_length] using this
    · rw [MStore.lookup_solve_of_ne store id j ty same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq]
      have hprevAllocated := allocates.1 j previous hprev
      have substituted := Ty.substVar_allocated (target := id) hprevAllocated tyAllocated
      intro m hm
      have := substituted m hm
      simpa [MStore.solve_length] using this
  · intro j effect hlookup
    by_cases same : j = id
    · subst j
      rw [MStore.lookupEff_solve_self_none store id ty] at hlookup
      exact nomatch hlookup
    · rw [MStore.lookupEff_solve_of_ne store id j ty same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq]
      have hprevAllocated := allocates.2 j previous hprev
      have substituted := Eff.substVar_allocated (target := id) hprevAllocated tyAllocated
      intro m hm
      have := substituted m hm
      simpa [MStore.solve_length] using this

private theorem MStore.solveEff_allocated {store : MStore} {id : Nat} {effect : InfEff}
    (allocates : store.Allocates) (effectAllocated : effect.Allocated store) :
    (store.solveEff id effect).Allocates := by
  constructor
  · intro j solution hlookup
    by_cases same : j = id
    · subst j
      rw [MStore.lookup_solveEff_self_none store id effect] at hlookup
      exact nomatch hlookup
    · rw [MStore.lookup_solveEff_of_ne store id j effect same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq]
      have hprevAllocated := allocates.1 j previous hprev
      have substituted := Ty.substEffVar_allocated (target := id) hprevAllocated effectAllocated
      intro m hm
      have := substituted m hm
      simpa [MStore.solveEff_length] using this
  · intro j e hlookup
    by_cases same : j = id
    · subst j
      have solutionEq : e = effect := by
        unfold MStore.lookupEff at hlookup
        rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?] at hlookup
        cases hid : store[id]? with
        | none => simp [hid] at hlookup
        | some entry =>
            simp [hid] at hlookup
            exact hlookup.symm
      rw [solutionEq]
      intro m hm
      have := effectAllocated m hm
      simpa [MStore.solveEff_length] using this
    · rw [MStore.lookupEff_solveEff_of_ne store id j effect same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq]
      have hprevAllocated := allocates.2 j previous hprev
      have substituted := Eff.substEffVar_allocated (target := id) hprevAllocated effectAllocated
      intro m hm
      have := substituted m hm
      simpa [MStore.solveEff_length] using this



private theorem Ty.WellSorted.solve {store : MStore} {ty : InfTy} {id : Nat} {replacement : InfTy}
    (h : ty.WellSorted store) : ty.WellSorted (store.solve id replacement) := by
  simpa [Ty.WellSorted, MStore.sortOf_solve] using h

private theorem Eff.WellSorted.solve {store : MStore} {effect : InfEff} {id : Nat}
    {replacement : InfTy} (h : effect.WellSorted store) :
    effect.WellSorted (store.solve id replacement) := by
  simpa [Eff.WellSorted, MStore.sortOf_solve] using h

private theorem Ty.WellSorted.solveEff {store : MStore} {ty : InfTy} {id : Nat}
    {replacement : InfEff} (h : ty.WellSorted store) :
    ty.WellSorted (store.solveEff id replacement) := by
  simpa [Ty.WellSorted, MStore.sortOf_solveEff] using h

private theorem Eff.WellSorted.solveEff {store : MStore} {effect : InfEff} {id : Nat}
    {replacement : InfEff} (h : effect.WellSorted store) :
    effect.WellSorted (store.solveEff id replacement) := by
  simpa [Eff.WellSorted, MStore.sortOf_solveEff] using h

private theorem MStore.solve_safe {store : MStore} {id : Nat} {ty : InfTy}
    (safe : store.Safe) (guard : store.canBind id ty = true)
    (tyAllocated : ty.Allocated store) (resolved : store.apply ty = ty)
    (tySorted : ty.WellSorted store) : (store.solve id ty).Safe := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBind_iff.mp guard
  have leveled := MStore.solve_leveled safe guard resolved tySorted
  have allocated := MStore.solve_allocated (id := id) (MStore.safe_allocates safe) tyAllocated
  have normalized := MStore.solve_normalized safe guard resolved
  have tySorted' : ty.WellSorted (store.solve id ty) := Ty.WellSorted.solve tySorted
  refine ⟨leveled, allocated.1, allocated.2, normalized.1, normalized.2, ?_, ?_⟩
  · intro j entry' sol hEntry hSol
    by_cases same : j = id
    · subst j
      have entryEq : entry' = { entry with solution := some (.type ty) } := by
        simp only [MStore.solve_eq_solveWith, MStore.solveWith_getElem?] at hEntry
        rw [hentry] at hEntry
        simpa using hEntry.symm
      rw [entryEq] at hSol ⊢
      injection hSol with hsolEq
      left
      refine ⟨hsort, ?_⟩
      exact ⟨ty, hsolEq.symm⟩
    · simp only [MStore.solve_eq_solveWith, MStore.solveWith_getElem?] at hEntry
      cases hj : store[j]? with
      | none => rw [hj] at hEntry; simp at hEntry
      | some old =>
          rw [hj] at hEntry
          simp only [Option.map_some, same, if_false] at hEntry
          injection hEntry with hEq
          rw [← hEq] at hSol
          cases hsold : old.solution with
          | none => rw [hsold] at hSol; simp at hSol
          | some oldSol =>
              rw [hsold] at hSol
              simp only [Option.map_some] at hSol
              injection hSol with hsolEq
              cases hsolEq
              have hsorted := safe.sorted j old oldSol hj hsold
              rcases hsorted with ⟨hsortOld, solTy⟩ | ⟨hsortOld, solEff⟩
              · obtain ⟨previous, rfl⟩ := solTy
                left
                refine ⟨?_, ?_⟩
                · rw [← hEq]; exact hsortOld
                · exact ⟨previous.substVar id ty, rfl⟩
              · obtain ⟨e, rfl⟩ := solEff
                right
                refine ⟨?_, ?_⟩
                · rw [← hEq]; exact hsortOld
                · exact ⟨e.subst (substVarSubst id ty), rfl⟩
  · intro j entry' sol hEntry hSol
    by_cases same : j = id
    · subst j
      have entryEq : entry' = { entry with solution := some (.type ty) } := by
        simp only [MStore.solve_eq_solveWith, MStore.solveWith_getElem?] at hEntry
        rw [hentry] at hEntry
        simpa using hEntry.symm
      rw [entryEq] at hSol
      change some (MSolution.type ty) = some sol at hSol
      injection hSol with hsolEq
      subst sol
      exact tySorted'
    · simp only [MStore.solve_eq_solveWith, MStore.solveWith_getElem?] at hEntry
      cases hj : store[j]? with
      | none => rw [hj] at hEntry; simp at hEntry
      | some old =>
          rw [hj] at hEntry
          simp only [Option.map_some, same, if_false] at hEntry
          injection hEntry with hEq
          rw [← hEq] at hSol
          cases hsold : old.solution with
          | none => rw [hsold] at hSol; simp at hSol
          | some oldSol =>
              rw [hsold] at hSol
              simp only [Option.map_some] at hSol
              injection hSol with hsolEq
              cases hsolEq
              exact MSolution.WellSorted.substVar
                (safe.solutionsSorted j old oldSol hj hsold) tySorted

private theorem MStore.solveEff_safe {store : MStore} {id : Nat} {effect : InfEff}
    (safe : store.Safe) (guard : store.canBindEff id effect = true)
    (effectAllocated : effect.Allocated store) (resolved : store.applyEff effect = effect)
    (effectSorted : effect.WellSorted store) : (store.solveEff id effect).Safe := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBindEff_iff.mp guard
  have leveled := MStore.solveEff_leveled safe guard resolved effectSorted
  have allocated := MStore.solveEff_allocated (id := id) (MStore.safe_allocates safe) effectAllocated
  have normalized := MStore.solveEff_normalized safe guard resolved
  have effectSorted' : effect.WellSorted (store.solveEff id effect) := Eff.WellSorted.solveEff effectSorted
  refine ⟨leveled, allocated.1, allocated.2, normalized.1, normalized.2, ?_, ?_⟩
  · intro j entry' sol hEntry hSol
    by_cases same : j = id
    · subst j
      have entryEq : entry' = { entry with solution := some (.effect effect) } := by
        simp only [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?] at hEntry
        rw [hentry] at hEntry
        simpa using hEntry.symm
      rw [entryEq] at hSol ⊢
      injection hSol with hsolEq
      right
      refine ⟨hsort, ?_⟩
      exact ⟨effect, hsolEq.symm⟩
    · simp only [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?] at hEntry
      cases hj : store[j]? with
      | none => rw [hj] at hEntry; simp at hEntry
      | some old =>
          rw [hj] at hEntry
          simp only [Option.map_some, same, if_false] at hEntry
          injection hEntry with hEq
          rw [← hEq] at hSol
          cases hsold : old.solution with
          | none => rw [hsold] at hSol; simp at hSol
          | some oldSol =>
              rw [hsold] at hSol
              simp only [Option.map_some] at hSol
              injection hSol with hsolEq
              cases hsolEq
              have hsorted := safe.sorted j old oldSol hj hsold
              rcases hsorted with ⟨hsortOld, solTy⟩ | ⟨hsortOld, solEff⟩
              · obtain ⟨previous, rfl⟩ := solTy
                left
                refine ⟨?_, ?_⟩
                · rw [← hEq]; exact hsortOld
                · exact ⟨previous.substEffVar id effect, rfl⟩
              · obtain ⟨e, rfl⟩ := solEff
                right
                refine ⟨?_, ?_⟩
                · rw [← hEq]; exact hsortOld
                · exact ⟨e.subst (substEffVarSubst id effect), rfl⟩
  · intro j entry' sol hEntry hSol
    by_cases same : j = id
    · subst j
      have entryEq : entry' = { entry with solution := some (.effect effect) } := by
        simp only [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?] at hEntry
        rw [hentry] at hEntry
        simpa using hEntry.symm
      rw [entryEq] at hSol
      change some (MSolution.effect effect) = some sol at hSol
      injection hSol with hsolEq
      subst sol
      exact effectSorted'
    · simp only [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?] at hEntry
      cases hj : store[j]? with
      | none => rw [hj] at hEntry; simp at hEntry
      | some old =>
          rw [hj] at hEntry
          simp only [Option.map_some, same, if_false] at hEntry
          injection hEntry with hEq
          rw [← hEq] at hSol
          cases hsold : old.solution with
          | none => rw [hsold] at hSol; simp at hSol
          | some oldSol =>
              rw [hsold] at hSol
              simp only [Option.map_some] at hSol
              injection hSol with hsolEq
              cases hsolEq
              exact MSolution.WellSorted.substEffVar
                (safe.solutionsSorted j old oldSol hj hsold) effectSorted



private def ConstraintWellSorted (store : MStore) : Constraint → Prop
  | .type left right => left.WellSorted store ∧ right.WellSorted store
  | .effect left right => left.WellSorted store ∧ right.WellSorted store

private def ConstraintsWellSorted (store : MStore) : List Constraint → Prop
  | [] => True
  | constraint :: rest => ConstraintWellSorted store constraint ∧
      ConstraintsWellSorted store rest

private theorem ConstraintsResolved.substVar {store : MStore} {id : Nat} {ty : InfTy}
    {constraints : List Constraint} (norm : store.Normalized)
    (occurs : ty.vars.contains id = false) (tyResolved : store.apply ty = ty)
    {entry : MEntry} (hentry : store[id]? = some entry)
    (resolved : ConstraintsResolved store constraints) :
    ConstraintsResolved (store.solve id ty)
      (constraints.map (·.subst (substVarSubst id ty))) := by
  induction constraints with
  | nil => trivial
  | cons constraint rest ih =>
      constructor
      · cases constraint with
        | type left right =>
            exact ⟨MStore.apply_substVar_resolved norm occurs tyResolved resolved.1.1 hentry,
              MStore.apply_substVar_resolved norm occurs tyResolved resolved.1.2 hentry⟩
        | effect left right =>
            exact ⟨MStore.applyEff_substVar_resolved norm occurs tyResolved resolved.1.1 hentry,
              MStore.applyEff_substVar_resolved norm occurs tyResolved resolved.1.2 hentry⟩
      · exact ih resolved.2

private theorem ConstraintsResolved.substEffVar {store : MStore} {id : Nat} {effect : InfEff}
    {constraints : List Constraint} (norm : store.Normalized)
    (occurs : effect.vars.contains id = false) (effectResolved : store.applyEff effect = effect)
    {entry : MEntry} (hentry : store[id]? = some entry)
    (resolved : ConstraintsResolved store constraints) :
    ConstraintsResolved (store.solveEff id effect)
      (constraints.map (·.subst (substEffVarSubst id effect))) := by
  induction constraints with
  | nil => trivial
  | cons constraint rest ih =>
      constructor
      · cases constraint with
        | type left right =>
            exact ⟨MStore.apply_substEffVar_resolved norm occurs effectResolved resolved.1.1 hentry,
              MStore.apply_substEffVar_resolved norm occurs effectResolved resolved.1.2 hentry⟩
        | effect left right =>
            exact ⟨MStore.applyEff_substEffVar_resolved norm occurs effectResolved resolved.1.1 hentry,
              MStore.applyEff_substEffVar_resolved norm occurs effectResolved resolved.1.2 hentry⟩
      · exact ih resolved.2

private theorem ConstraintsAllocated.substVar {store : MStore} {id : Nat} {ty : InfTy}
    {constraints : List Constraint} (tyAllocated : ty.Allocated store)
    (allocated : ConstraintsAllocated store constraints) :
    ConstraintsAllocated (store.solve id ty)
      (constraints.map (·.subst (substVarSubst id ty))) := by
  induction constraints with
  | nil => trivial
  | cons constraint rest ih =>
      constructor
      · cases constraint with
        | type left right =>
            refine ⟨?_, ?_⟩
            · intro m hm
              have := Ty.substVar_allocated (target := id) allocated.1.1 tyAllocated m hm
              simpa [MStore.solve_length] using this
            · intro m hm
              have := Ty.substVar_allocated (target := id) allocated.1.2 tyAllocated m hm
              simpa [MStore.solve_length] using this
        | effect left right =>
            refine ⟨?_, ?_⟩
            · intro m hm
              have := Eff.substVar_allocated (target := id) allocated.1.1 tyAllocated m hm
              simpa [MStore.solve_length] using this
            · intro m hm
              have := Eff.substVar_allocated (target := id) allocated.1.2 tyAllocated m hm
              simpa [MStore.solve_length] using this
      · exact ih allocated.2

private theorem ConstraintsAllocated.substEffVar {store : MStore} {id : Nat} {effect : InfEff}
    {constraints : List Constraint} (effectAllocated : effect.Allocated store)
    (allocated : ConstraintsAllocated store constraints) :
    ConstraintsAllocated (store.solveEff id effect)
      (constraints.map (·.subst (substEffVarSubst id effect))) := by
  induction constraints with
  | nil => trivial
  | cons constraint rest ih =>
      constructor
      · cases constraint with
        | type left right =>
            refine ⟨?_, ?_⟩
            · intro m hm
              have := Ty.substEffVar_allocated (target := id) allocated.1.1 effectAllocated m hm
              simpa [MStore.solveEff_length] using this
            · intro m hm
              have := Ty.substEffVar_allocated (target := id) allocated.1.2 effectAllocated m hm
              simpa [MStore.solveEff_length] using this
        | effect left right =>
            refine ⟨?_, ?_⟩
            · intro m hm
              have := Eff.substEffVar_allocated (target := id) allocated.1.1 effectAllocated m hm
              simpa [MStore.solveEff_length] using this
            · intro m hm
              have := Eff.substEffVar_allocated (target := id) allocated.1.2 effectAllocated m hm
              simpa [MStore.solveEff_length] using this
      · exact ih allocated.2

private theorem ConstraintsWellSorted.substVar {store : MStore} {id : Nat} {ty : InfTy}
    {constraints : List Constraint} (tySorted : ty.WellSorted store)
    (sorted : ConstraintsWellSorted store constraints) :
    ConstraintsWellSorted (store.solve id ty)
      (constraints.map (·.subst (substVarSubst id ty))) := by
  induction constraints with
  | nil => trivial
  | cons constraint rest ih =>
      constructor
      · cases constraint with
        | type left right =>
            exact ⟨Ty.WellSorted.substVar sorted.1.1 tySorted,
              Ty.WellSorted.substVar sorted.1.2 tySorted⟩
        | effect left right =>
            exact ⟨Eff.WellSorted.substVar sorted.1.1 tySorted,
              Eff.WellSorted.substVar sorted.1.2 tySorted⟩
      · exact ih sorted.2

private theorem ConstraintsWellSorted.substEffVar {store : MStore} {id : Nat} {effect : InfEff}
    {constraints : List Constraint} (effectSorted : effect.WellSorted store)
    (sorted : ConstraintsWellSorted store constraints) :
    ConstraintsWellSorted (store.solveEff id effect)
      (constraints.map (·.subst (substEffVarSubst id effect))) := by
  induction constraints with
  | nil => trivial
  | cons constraint rest ih =>
      constructor
      · cases constraint with
        | type left right =>
            exact ⟨Ty.WellSorted.substEffVar sorted.1.1 effectSorted,
              Ty.WellSorted.substEffVar sorted.1.2 effectSorted⟩
        | effect left right =>
            exact ⟨Eff.WellSorted.substEffVar sorted.1.1 effectSorted,
              Eff.WellSorted.substEffVar sorted.1.2 effectSorted⟩
      · exact ih sorted.2



private theorem ConstraintsResolved.type_arrow_forward {store : MStore}
    {ld rd : InfTy} {lm rm : Mode} {le re : InfEff} {lc rc : InfTy}
    {rest : List Constraint}
    (h : ConstraintsResolved store
      (.type (.arrow ld lm le lc) (.arrow rd rm re rc) :: rest)) :
    ConstraintsResolved store
      (.type ld rd :: .effect le re :: .type lc rc :: rest) := by
  have leftParts : store.apply ld = ld ∧ store.applyEff le = le ∧
      store.apply lc = lc := by
    simpa [Constraint.Resolved, MStore.apply_arrow, Ty.arrow.injEq] using h.1.1
  have rightParts : store.apply rd = rd ∧ store.applyEff re = re ∧
      store.apply rc = rc := by
    simpa [Constraint.Resolved, MStore.apply_arrow, Ty.arrow.injEq] using h.1.2
  exact ⟨⟨leftParts.1, rightParts.1⟩, ⟨leftParts.2.1, rightParts.2.1⟩,
    ⟨leftParts.2.2, rightParts.2.2⟩, h.2⟩

private theorem ConstraintsResolved.type_app_forward {store : MStore}
    {lf rf la ra : InfTy} {rest : List Constraint}
    (h : ConstraintsResolved store
      (.type (.app lf la) (.app rf ra) :: rest)) :
    ConstraintsResolved store (.type lf rf :: .type la ra :: rest) := by
  have parts := h.1
  simp only [Constraint.Resolved, MStore.apply_app, Ty.app.injEq] at parts
  exact ⟨⟨parts.1.1, parts.2.1⟩, ⟨parts.1.2, parts.2.2⟩, h.2⟩

private theorem ConstraintsResolved.effect_reads_forward {store : MStore}
    {lv rv : InfTy} {rest : List Constraint}
    (h : ConstraintsResolved store (.effect (.reads lv) (.reads rv) :: rest)) :
    ConstraintsResolved store (.type lv rv :: rest) := by
  have parts := h.1
  simp only [Constraint.Resolved, MStore.applyEff_reads, Eff.reads.injEq] at parts
  exact ⟨⟨parts.1, parts.2⟩, h.2⟩

private theorem Constraint.Allocated.arrow_left {store : MStore} {ld : InfTy} {lm : Mode}
    {le : InfEff} {lc : InfTy} (h : (Ty.arrow ld lm le lc).Allocated store) :
    ld.Allocated store := by
  intro id mem; exact h id (by simp [Ty.vars, mem])

private theorem Constraint.Allocated.arrow_effect {store : MStore} {ld : InfTy} {lm : Mode}
    {le : InfEff} {lc : InfTy} (h : (Ty.arrow ld lm le lc).Allocated store) :
    le.Allocated store := by
  intro id mem; exact h id (by simp [Ty.vars, mem])

private theorem Constraint.Allocated.arrow_right {store : MStore} {ld : InfTy} {lm : Mode}
    {le : InfEff} {lc : InfTy} (h : (Ty.arrow ld lm le lc).Allocated store) :
    lc.Allocated store := by
  intro id mem; exact h id (by simp [Ty.vars, mem])

private theorem Constraint.Allocated.app_left {store : MStore} {lf la : InfTy}
    (h : (Ty.app lf la).Allocated store) : lf.Allocated store := by
  intro id mem; exact h id (by simp [Ty.vars, mem])

private theorem Constraint.Allocated.app_right {store : MStore} {lf la : InfTy}
    (h : (Ty.app lf la).Allocated store) : la.Allocated store := by
  intro id mem; exact h id (by simp [Ty.vars, mem])

private theorem ConstraintsAllocated.type_arrow_forward {store : MStore}
    {ld rd : InfTy} {lm rm : Mode} {le re : InfEff} {lc rc : InfTy}
    {rest : List Constraint}
    (h : ConstraintsAllocated store
      (.type (.arrow ld lm le lc) (.arrow rd rm re rc) :: rest)) :
    ConstraintsAllocated store
      (.type ld rd :: .effect le re :: .type lc rc :: rest) := by
  refine ⟨⟨Constraint.Allocated.arrow_left h.1.1, Constraint.Allocated.arrow_left h.1.2⟩,
    ⟨Constraint.Allocated.arrow_effect h.1.1, Constraint.Allocated.arrow_effect h.1.2⟩,
    ⟨Constraint.Allocated.arrow_right h.1.1, Constraint.Allocated.arrow_right h.1.2⟩, h.2⟩

private theorem ConstraintsAllocated.type_app_forward {store : MStore}
    {lf rf la ra : InfTy} {rest : List Constraint}
    (h : ConstraintsAllocated store
      (.type (.app lf la) (.app rf ra) :: rest)) :
    ConstraintsAllocated store (.type lf rf :: .type la ra :: rest) :=
  ⟨⟨Constraint.Allocated.app_left h.1.1, Constraint.Allocated.app_left h.1.2⟩,
    ⟨Constraint.Allocated.app_right h.1.1, Constraint.Allocated.app_right h.1.2⟩, h.2⟩

private theorem ConstraintsAllocated.effect_reads_forward {store : MStore}
    {lv rv : InfTy} {rest : List Constraint}
    (h : ConstraintsAllocated store (.effect (.reads lv) (.reads rv) :: rest)) :
    ConstraintsAllocated store (.type lv rv :: rest) :=
  ⟨⟨h.1.1, h.1.2⟩, h.2⟩

private theorem Ty.WellSorted.arrow_left {store : MStore} {ld : InfTy} {lm : Mode}
    {le : InfEff} {lc : InfTy} (h : (Ty.arrow ld lm le lc).WellSorted store) :
    ld.WellSorted store :=
  ⟨fun id mem => h.1 id (by simp [Ty.typeVars, mem]),
    fun id mem => h.2 id (by simp [Ty.effectVars, mem])⟩

private theorem Ty.WellSorted.arrow_effect {store : MStore} {ld : InfTy} {lm : Mode}
    {le : InfEff} {lc : InfTy} (h : (Ty.arrow ld lm le lc).WellSorted store) :
    le.WellSorted store :=
  ⟨fun id mem => h.1 id (by simp [Ty.typeVars, mem]),
    fun id mem => h.2 id (by simp [Ty.effectVars, mem])⟩

private theorem Ty.WellSorted.arrow_right {store : MStore} {ld : InfTy} {lm : Mode}
    {le : InfEff} {lc : InfTy} (h : (Ty.arrow ld lm le lc).WellSorted store) :
    lc.WellSorted store :=
  ⟨fun id mem => h.1 id (by simp [Ty.typeVars, mem]),
    fun id mem => h.2 id (by simp [Ty.effectVars, mem])⟩

private theorem Ty.WellSorted.app_left {store : MStore} {lf la : InfTy}
    (h : (Ty.app lf la).WellSorted store) : lf.WellSorted store :=
  ⟨fun id mem => h.1 id (by simp [Ty.typeVars, mem]),
    fun id mem => h.2 id (by simp [Ty.effectVars, mem])⟩

private theorem Ty.WellSorted.app_right {store : MStore} {lf la : InfTy}
    (h : (Ty.app lf la).WellSorted store) : la.WellSorted store :=
  ⟨fun id mem => h.1 id (by simp [Ty.typeVars, mem]),
    fun id mem => h.2 id (by simp [Ty.effectVars, mem])⟩

private theorem ConstraintsWellSorted.type_arrow_forward {store : MStore}
    {ld rd : InfTy} {lm rm : Mode} {le re : InfEff} {lc rc : InfTy}
    {rest : List Constraint}
    (h : ConstraintsWellSorted store
      (.type (.arrow ld lm le lc) (.arrow rd rm re rc) :: rest)) :
    ConstraintsWellSorted store
      (.type ld rd :: .effect le re :: .type lc rc :: rest) :=
  ⟨⟨Ty.WellSorted.arrow_left h.1.1, Ty.WellSorted.arrow_left h.1.2⟩,
    ⟨Ty.WellSorted.arrow_effect h.1.1, Ty.WellSorted.arrow_effect h.1.2⟩,
    ⟨Ty.WellSorted.arrow_right h.1.1, Ty.WellSorted.arrow_right h.1.2⟩, h.2⟩

private theorem ConstraintsWellSorted.type_app_forward {store : MStore}
    {lf rf la ra : InfTy} {rest : List Constraint}
    (h : ConstraintsWellSorted store
      (.type (.app lf la) (.app rf ra) :: rest)) :
    ConstraintsWellSorted store (.type lf rf :: .type la ra :: rest) :=
  ⟨⟨Ty.WellSorted.app_left h.1.1, Ty.WellSorted.app_left h.1.2⟩,
    ⟨Ty.WellSorted.app_right h.1.1, Ty.WellSorted.app_right h.1.2⟩, h.2⟩

private theorem ConstraintsWellSorted.effect_reads_forward {store : MStore}
    {lv rv : InfTy} {rest : List Constraint}
    (h : ConstraintsWellSorted store (.effect (.reads lv) (.reads rv) :: rest)) :
    ConstraintsWellSorted store (.type lv rv :: rest) :=
  ⟨⟨h.1.1, h.1.2⟩, h.2⟩



private theorem bound_branch_safe_type
    {store result : MStore} {id : Nat} {ty : InfTy}
    {rest : List Constraint}
    (run : (if store.canBind id ty then
              (UnifyPhase.bound (store.solve id ty)
                (rest.map (·.subst (substVarSubst id ty))) : UnifyPhase)
            else .failed (MStore.bindError id ty)) = .bound result
              (rest.map (·.subst (substVarSubst id ty))))
    (safe : store.Safe) (tyAllocated : ty.Allocated store)
    (tyResolved : store.apply ty = ty) (tySorted : ty.WellSorted store)
    (restAllocated : ConstraintsAllocated store rest)
    (restResolved : ConstraintsResolved store rest)
    (restSorted : ConstraintsWellSorted store rest) :
    result.Safe ∧ ConstraintsAllocated result (rest.map (·.subst (substVarSubst id ty))) ∧
      ConstraintsResolved result (rest.map (·.subst (substVarSubst id ty))) ∧
        ConstraintsWellSorted result (rest.map (·.subst (substVarSubst id ty))) := by
  obtain ⟨guard, resultEq, _⟩ := bound_guard_data_type run
  obtain ⟨entry, hentry, _, _, hocc, _⟩ := MStore.canBind_iff.mp guard
  subst resultEq
  exact ⟨MStore.solve_safe safe guard tyAllocated tyResolved tySorted,
    ConstraintsAllocated.substVar tyAllocated restAllocated,
    ConstraintsResolved.substVar (MStore.safe_normalized safe)
      hocc tyResolved hentry restResolved,
    ConstraintsWellSorted.substVar tySorted restSorted⟩

private theorem bound_branch_safe_eff
    {store result : MStore} {id : Nat} {effect : InfEff}
    {rest : List Constraint}
    (run : (if store.canBindEff id effect then
              (UnifyPhase.bound (store.solveEff id effect)
                (rest.map (·.subst (substEffVarSubst id effect))) : UnifyPhase)
            else .failed (MStore.bindEffError id effect)) = .bound result
              (rest.map (·.subst (substEffVarSubst id effect))))
    (safe : store.Safe) (effectAllocated : effect.Allocated store)
    (effectResolved : store.applyEff effect = effect) (effectSorted : effect.WellSorted store)
    (restAllocated : ConstraintsAllocated store rest)
    (restResolved : ConstraintsResolved store rest)
    (restSorted : ConstraintsWellSorted store rest) :
    result.Safe ∧ ConstraintsAllocated result (rest.map (·.subst (substEffVarSubst id effect))) ∧
      ConstraintsResolved result (rest.map (·.subst (substEffVarSubst id effect))) ∧
        ConstraintsWellSorted result (rest.map (·.subst (substEffVarSubst id effect))) := by
  obtain ⟨guard, resultEq, _⟩ := bound_guard_data_eff run
  obtain ⟨entry, hentry, _, _, hocc, _⟩ := MStore.canBindEff_iff.mp guard
  subst resultEq
  exact ⟨MStore.solveEff_safe safe guard effectAllocated effectResolved effectSorted,
    ConstraintsAllocated.substEffVar effectAllocated restAllocated,
    ConstraintsResolved.substEffVar (MStore.safe_normalized safe)
      hocc effectResolved hentry restResolved,
    ConstraintsWellSorted.substEffVar effectSorted restSorted⟩


private theorem unifyPhase_finished_safe
    {store result : MStore} {fuel : Nat} {constraints : List Constraint}
    (safe : store.Safe)
    (run : unifyPhase store fuel constraints = .finished result) : result.Safe := by
  rw [unifyPhase_finished_eq run]
  exact safe

private theorem unifyPhase_bound_safe
    {store result : MStore} {fuel : Nat}
    {constraints outRest : List Constraint}
    (safe : store.Safe)
    (allocated : ConstraintsAllocated store constraints)
    (resolved : ConstraintsResolved store constraints)
    (sorted : ConstraintsWellSorted store constraints)
    (run : unifyPhase store fuel constraints = .bound result outRest) :
    result.Safe ∧ ConstraintsAllocated result outRest ∧
      ConstraintsResolved result outRest ∧ ConstraintsWellSorted result outRest := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest => simp [unifyPhase] at run
  | succ fuel ih =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest =>
          cases constraint with
          | type left right =>
              rw [unifyPhase_cons_type_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                exact ih allocated.2 resolved.2 sorted.2 run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (obtain ⟨_, _, restEq⟩ := bound_guard_data_type run
                     rw [← restEq] at run ⊢
                     exact bound_branch_safe_type (rest := rest) run safe allocated.1.2
                       resolved.1.2 sorted.1.2 allocated.2 resolved.2 sorted.2)
                  | (obtain ⟨_, _, restEq⟩ := bound_guard_data_type run
                     rw [← restEq] at run ⊢
                     exact bound_branch_safe_type (rest := rest) run safe allocated.1.1
                       resolved.1.1 sorted.1.1 allocated.2 resolved.2 sorted.2)
                  | (exact ih (ConstraintsAllocated.type_arrow_forward allocated)
                      (ConstraintsResolved.type_arrow_forward resolved)
                      (ConstraintsWellSorted.type_arrow_forward sorted) run)
                  | (exact ih (ConstraintsAllocated.type_app_forward allocated)
                      (ConstraintsResolved.type_app_forward resolved)
                      (ConstraintsWellSorted.type_app_forward sorted) run)
                  | (split at run <;> first
                      | (exact ih (ConstraintsAllocated.type_arrow_forward allocated)
                          (ConstraintsResolved.type_arrow_forward resolved)
                          (ConstraintsWellSorted.type_arrow_forward sorted) run)
                      | (cases run))
                  | (cases run)
          | effect left right =>
              rw [unifyPhase_cons_effect_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                exact ih allocated.2 resolved.2 sorted.2 run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (obtain ⟨_, _, restEq⟩ := bound_guard_data_eff run
                     rw [← restEq] at run ⊢
                     exact bound_branch_safe_eff (rest := rest) run safe allocated.1.2
                       resolved.1.2 sorted.1.2 allocated.2 resolved.2 sorted.2)
                  | (obtain ⟨_, _, restEq⟩ := bound_guard_data_eff run
                     rw [← restEq] at run ⊢
                     exact bound_branch_safe_eff (rest := rest) run safe allocated.1.1
                       resolved.1.1 sorted.1.1 allocated.2 resolved.2 sorted.2)
                  | (exact ih (ConstraintsAllocated.effect_reads_forward allocated)
                      (ConstraintsResolved.effect_reads_forward resolved)
                      (ConstraintsWellSorted.effect_reads_forward sorted) run)
                  | (split at run <;> first
                      | (exact ih (ConstraintsAllocated.effect_reads_forward allocated)
                          (ConstraintsResolved.effect_reads_forward resolved)
                          (ConstraintsWellSorted.effect_reads_forward sorted) run)
                      | (cases run))
                  | (cases run)

private theorem unifyLoop_safe
    {fuel : Nat} {store : MStore} {constraints : List Constraint}
    {result : MStore}
    (safe : store.Safe)
    (allocated : ConstraintsAllocated store constraints)
    (resolved : ConstraintsResolved store constraints)
    (sorted : ConstraintsWellSorted store constraints)
    (run : unifyLoop fuel store constraints = .ok result) : result.Safe :=
  unifyLoop_induction
    (P := fun store constraints result =>
      store.Safe → ConstraintsAllocated store constraints →
        ConstraintsResolved store constraints → ConstraintsWellSorted store constraints →
        result.Safe)
    (finished := fun finishedRun safe _ _ _ => unifyPhase_finished_safe safe finishedRun)
    (bound := fun boundRun ih safe allocated resolved sorted =>
      let h := unifyPhase_bound_safe safe allocated resolved sorted boundRun
      ih h.1 h.2.1 h.2.2.1 h.2.2.2)
    run safe allocated resolved sorted





private theorem MStore.applyEff_allocated {store : MStore} {effect : InfEff}
    (safe : store.Safe) (allocated : effect.Allocated store) :
    (store.applyEff effect).Allocated store := by
  cases effect with
  | pure | bvar | rigid => intro id mem; simp [Eff.vars] at mem
  | reads version =>
      rw [MStore.applyEff_reads]
      exact MStore.apply_allocated safe allocated
  | var id =>
      rw [MStore.applyEff_var]
      cases h : store.lookupEff id with
      | none => simpa [h] using allocated
      | some e =>
          have := safe.allocatedEff id e h
          simpa [h] using this

theorem MStore.unify_safe {store result : MStore} {left right : InfTy}
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (run : store.unify left right = .ok result) : result.Safe := by
  change unifyLoop (store.unsolved + 1) store
    [(.type (store.apply left) (store.apply right))] = .ok result at run
  refine unifyLoop_safe safe ?_ ?_ ?_ run
  · exact ⟨⟨MStore.apply_allocated safe leftAllocated,
      MStore.apply_allocated safe rightAllocated⟩, trivial⟩
  · exact ⟨⟨MStore.apply_idem (MStore.safe_normalized safe) left,
      MStore.apply_idem (MStore.safe_normalized safe) right⟩, trivial⟩
  · exact ⟨⟨MStore.apply_wellSorted safe leftSorted,
      MStore.apply_wellSorted safe rightSorted⟩, trivial⟩

theorem MStore.unifyEff_safe {store result : MStore} {left right : InfEff}
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (run : store.unifyEff left right = .ok result) : result.Safe := by
  change unifyLoop (store.unsolved + 1) store
    [(.effect (store.applyEff left) (store.applyEff right))] = .ok result at run
  refine unifyLoop_safe safe ?_ ?_ ?_ run
  · exact ⟨⟨MStore.applyEff_allocated safe leftAllocated,
      MStore.applyEff_allocated safe rightAllocated⟩, trivial⟩
  · exact ⟨⟨MStore.applyEff_idem (MStore.safe_normalized safe) left,
      MStore.applyEff_idem (MStore.safe_normalized safe) right⟩, trivial⟩
  · exact ⟨⟨MStore.applyEff_wellSorted safe leftSorted,
      MStore.applyEff_wellSorted safe rightSorted⟩, trivial⟩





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

/-- A well-sorted type and the sort of `j` locate `j` in a type position. -/
private theorem Ty.mem_typeVars_of_mem_vars {store : MStore} {ty : InfTy} {id : Nat}
    (sorted : ty.WellSorted store) (sort : store.sortOf id = some .type)
    (member : id ∈ ty.vars) : id ∈ ty.typeVars := by
  rcases Ty.mem_typeVars_or_effectVars member with h | h
  · exact h
  · have := sorted.2 id h
    rw [sort] at this
    simp at this

/-- A well-sorted type and the sort of `j` locate `j` in an effect position. -/
private theorem Ty.mem_effectVars_of_mem_vars {store : MStore} {ty : InfTy} {id : Nat}
    (sorted : ty.WellSorted store) (sort : store.sortOf id = some .effect)
    (member : id ∈ ty.vars) : id ∈ ty.effectVars := by
  rcases Ty.mem_typeVars_or_effectVars member with h | h
  · have := sorted.1 id h
    rw [sort] at this
    simp at this
  · exact h

/-- A well-sorted effect and the sort of `j` locate `j` in a type position. -/
private theorem Eff.mem_typeVars_of_mem_vars {store : MStore} {effect : InfEff} {id : Nat}
    (sorted : effect.WellSorted store) (sort : store.sortOf id = some .type)
    (member : id ∈ effect.vars) : id ∈ effect.typeVars := by
  rcases Eff.mem_typeVars_or_effectVars member with h | h
  · exact h
  · have := sorted.2 id h
    rw [sort] at this
    simp at this

/-- A well-sorted effect and the sort of `j` locate `j` in an effect position. -/
private theorem Eff.mem_effectVars_of_mem_vars {store : MStore} {effect : InfEff} {id : Nat}
    (sorted : effect.WellSorted store) (sort : store.sortOf id = some .effect)
    (member : id ∈ effect.vars) : id ∈ effect.effectVars := by
  rcases Eff.mem_typeVars_or_effectVars member with h | h
  · have := sorted.1 id h
    rw [sort] at this
    simp at this
  · exact h

private theorem ConstraintsRealized.tail {valuation : Valuation} {constraint : Constraint}
    {rest : List Constraint} (realized : ConstraintsRealized valuation (constraint :: rest)) :
    ConstraintsRealized valuation rest := realized.2

private theorem ConstraintsRealized.type_arrow_parts {valuation : Valuation}
    {ld rd : InfTy} {lm rm : Mode} {le re : InfEff} {lc rc : InfTy}
    {rest : List Constraint}
    (head : (Ty.arrow ld lm le lc).realize valuation =
      (Ty.arrow rd rm re rc).realize valuation)
    (restRealized : ConstraintsRealized valuation rest) :
    ConstraintsRealized valuation (.type ld rd :: .effect le re :: .type lc rc :: rest) := by
  have parts := head
  simp only [Ty.realize_arrow, Ty.arrow.injEq] at parts
  exact ⟨parts.1, parts.2.2.1, parts.2.2.2, restRealized⟩

private theorem ConstraintsRealized.type_app_parts {valuation : Valuation}
    {lf rf la ra : InfTy} {rest : List Constraint}
    (head : (Ty.app lf la).realize valuation = (Ty.app rf ra).realize valuation)
    (restRealized : ConstraintsRealized valuation rest) :
    ConstraintsRealized valuation (.type lf rf :: .type la ra :: rest) := by
  have parts := head
  simp only [Ty.realize_app, Ty.app.injEq] at parts
  exact ⟨parts.1, parts.2, restRealized⟩

private theorem ConstraintsRealized.effect_reads_parts {valuation : Valuation}
    {lv rv : InfTy} {rest : List Constraint}
    (head : (Eff.reads lv).realize valuation = (Eff.reads rv).realize valuation)
    (restRealized : ConstraintsRealized valuation rest) :
    ConstraintsRealized valuation (.type lv rv :: rest) := by
  have parts := head
  simp only [Eff.realize_reads, Eff.reads.injEq] at parts
  exact ⟨parts, restRealized⟩

private theorem ConstraintsRealized.type_cons_of_equal {valuation : Valuation}
    {left right : InfTy} {rest : List Constraint} (equal : left = right)
    (restRealized : ConstraintsRealized valuation rest) :
    ConstraintsRealized valuation (.type left right :: rest) :=
  ⟨by simp [Constraint.Realized, equal], restRealized⟩

private theorem ConstraintsRealized.effect_cons_of_equal {valuation : Valuation}
    {left right : InfEff} {rest : List Constraint} (equal : left = right)
    (restRealized : ConstraintsRealized valuation rest) :
    ConstraintsRealized valuation (.effect left right :: rest) :=
  ⟨by simp [Constraint.Realized, equal], restRealized⟩

/-- Two types with non-variable heads that realise equally either are two
arrows of the same mode, two applications, or have equal heads. -/
private theorem Ty.heads_match_of_realize_eq {valuation : Valuation} {left right : InfTy}
    (equal : left.realize valuation = right.realize valuation)
    (leftRigid : ∀ id, left ≠ .var id) (rightRigid : ∀ id, right ≠ .var id) :
    (∃ ld lm le lc rd rm re rc, left = .arrow ld lm le lc ∧
      right = .arrow rd rm re rc ∧ lm = rm) ∨
    (∃ lf la rf ra, left = .app lf la ∧ right = .app rf ra) ∨
    left = right := by
  cases left <;> cases right
  all_goals first
    | exact absurd rfl (leftRigid _)
    | exact absurd rfl (rightRigid _)
    | refine Or.inl ⟨_, _, _, _, _, _, _, _, rfl, rfl, ?_⟩
      have h := equal
      simp only [Ty.realize_arrow, Ty.arrow.injEq] at h
      exact h.2.1
    | exact Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl⟩)
    | exact Or.inr (Or.inr (by cases equal <;> rfl))

/-- Two effects with non-variable heads that realise equally either both read
a version, or have equal heads. -/
private theorem Eff.heads_match_of_realize_eq {valuation : Valuation} {left right : InfEff}
    (equal : left.realize valuation = right.realize valuation)
    (leftRigid : ∀ id, left ≠ .var id) (rightRigid : ∀ id, right ≠ .var id) :
    (∃ lv rv, left = .reads lv ∧ right = .reads rv) ∨ left = right := by
  cases left <;> cases right
  all_goals first
    | exact absurd rfl (leftRigid _)
    | exact absurd rfl (rightRigid _)
    | exact Or.inl ⟨_, _, rfl, rfl⟩
    | exact Or.inr (by cases equal <;> rfl)

private theorem MStore.getElem?_of_lt_allocated {store : MStore} {id : Nat}
    (lt : id < store.length) : ∃ entry, store[id]? = some entry := by
  cases h : store[id]? with
  | none =>
      rw [List.getElem?_eq_none_iff] at h
      omega
  | some entry => exact ⟨entry, rfl⟩

private theorem var_guard_type {store : MStore} {id : Nat} {ty : InfTy}
    {valuation : Valuation}
    (different : ty ≠ Ty.var id)
    (resolvedId : store.apply (.var id) = .var id)
    (sortedId : store.sortOf id = some .type)
    (boundedId : id < store.length)
    (headSolves : valuation.ty id = ty.realize valuation)
    (safe : store.Safe)
    (models : store.Models valuation)
    (sortedTy : ty.WellSorted store) :
    store.canBind id ty = true := by
  have allocatedLookup : store.lookup id = none :=
    MStore.lookup_none_of_apply_var_eq (MStore.safe_normalized safe) resolvedId
  obtain ⟨entry, hentry⟩ := MStore.getElem?_of_lt_allocated boundedId
  have hsort : entry.sort = .type := by
    have h := sortedId
    unfold MStore.sortOf at h
    rw [hentry] at h
    exact Option.some.inj (by simpa using h)
  have hsolNone : entry.solution = none := by
    cases hsol : entry.solution with
    | none => rfl
    | some sol =>
        have hsorted := safe.sorted id entry sol hentry hsol
        rcases hsorted with ⟨_, hsolType⟩ | ⟨hs, _⟩
        · obtain ⟨t, ht⟩ := hsolType
          subst ht
          unfold MStore.lookup at allocatedLookup
          rw [hentry] at allocatedLookup
          simp [hsol] at allocatedLookup
        · rw [hs] at hsort
          cases hsort
  have hsortedModel := models.sorted id entry hentry hsolNone
  rw [hsort] at hsortedModel
  obtain ⟨sem, hsem⟩ := hsortedModel
  have semEq : sem = ty.realize valuation := by
    simpa [Valuation.ty, hsem] using headSolves
  have wfRealize : (ty.realize valuation).WF entry.level := by
    have := models.wf id entry hentry
    rw [hsem, semEq] at this
    exact this
  have wfTy : ty.WF entry.level := (ModelsLib.Ty.scoped_of_bind wfRealize).1
  have occurs : ty.vars.contains id = false := by
    cases occurrence : ty.vars.contains id with
    | false => rfl
    | true =>
        exfalso
        have member : id ∈ ty.vars := (List.contains_iff_mem).mp occurrence
        have inTypeVars : id ∈ ty.typeVars := by
          rcases Ty.mem_typeVars_or_effectVars member with h | h
          · exact h
          · have := sortedTy.2 id h
            rw [sortedId] at this
            simp at this
        have strict := Ty.size_tyOf_lt_of_mem_typeVars (valuation := valuation) inTypeVars different
        rw [← headSolves] at strict
        exact absurd strict (lt_irrefl _)
  exact MStore.canBind_iff.mpr ⟨entry, hentry, hsort, hsolNone, occurs, wfTy⟩

private theorem var_guard_eff {store : MStore} {id : Nat} {effect : InfEff}
    {valuation : Valuation}
    (different : effect ≠ Eff.var id)
    (resolvedId : store.applyEff (.var id) = .var id)
    (sortedId : store.sortOf id = some .effect)
    (boundedId : id < store.length)
    (headSolves : valuation.eff id = effect.realize valuation)
    (safe : store.Safe)
    (models : store.Models valuation)
    (sortedEffect : effect.WellSorted store) :
    store.canBindEff id effect = true := by
  have allocatedLookup : store.lookupEff id = none :=
    MStore.lookupEff_none_of_applyEff_var_eq (MStore.safe_normalized safe) resolvedId
  obtain ⟨entry, hentry⟩ := MStore.getElem?_of_lt_allocated boundedId
  have hsort : entry.sort = .effect := by
    have h := sortedId
    unfold MStore.sortOf at h
    rw [hentry] at h
    exact Option.some.inj (by simpa using h)
  have hsolNone : entry.solution = none := by
    cases hsol : entry.solution with
    | none => rfl
    | some sol =>
        have hsorted := safe.sorted id entry sol hentry hsol
        rcases hsorted with ⟨hs, _⟩ | ⟨_, hsolEff⟩
        · rw [hs] at hsort
          cases hsort
        · obtain ⟨e, he⟩ := hsolEff
          subst he
          unfold MStore.lookupEff at allocatedLookup
          rw [hentry] at allocatedLookup
          simp [hsol] at allocatedLookup
  have hsortedModel := models.sorted id entry hentry hsolNone
  rw [hsort] at hsortedModel
  obtain ⟨sem, hsem⟩ := hsortedModel
  have semEq : sem = effect.realize valuation := by
    simpa [Valuation.eff, hsem] using headSolves
  have wfRealize : (effect.realize valuation).WF entry.level := by
    have := models.wf id entry hentry
    rw [hsem, semEq] at this
    exact this
  have wfEffect : effect.WF entry.level := (ModelsLib.Ty.Eff.scoped_of_bind wfRealize).1
  have occurs : effect.vars.contains id = false := by
    cases occurrence : effect.vars.contains id with
    | false => rfl
    | true =>
        exfalso
        have member : id ∈ effect.vars := (List.contains_iff_mem).mp occurrence
        have inEffectVars : id ∈ effect.effectVars := by
          rcases Eff.mem_typeVars_or_effectVars member with h | h
          · have := sortedEffect.1 id h
            rw [sortedId] at this
            simp at this
          · exact h
        have strict := Eff.size_effOf_lt_of_mem_effectVars (valuation := valuation) inEffectVars different
        rw [← headSolves] at strict
        exact absurd strict (lt_irrefl _)
  exact MStore.canBindEff_iff.mpr ⟨entry, hentry, hsort, hsolNone, occurs, wfEffect⟩

/-- A metavariable of type sort is assigned a type by any model. -/
private theorem valuation_is_type_of_sort {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (safe : store.Safe) {j : Nat}
    (sort : store.sortOf j = some .type) : ∃ sem, valuation j = .type sem := by
  have hsortEq : ∀ (entry : MEntry), store[j]? = some entry → entry.sort = .type := by
    intro entry hget
    have h := sort
    unfold MStore.sortOf at h
    rw [hget] at h
    exact Option.some.inj (by simpa using h)
  cases hget : store[j]? with
  | none =>
      unfold MStore.sortOf at sort
      rw [hget] at sort
      simp at sort
  | some entry =>
      cases hsol : entry.solution with
      | none =>
          have := models.sorted j entry hget hsol
          rw [hsortEq entry hget] at this
          exact this
      | some sol =>
          have hsorted := safe.sorted j entry sol hget hsol
          rcases hsorted with ⟨_, hty⟩ | ⟨hs, _⟩
          · obtain ⟨t, rfl⟩ := hty
            have hlookup : store.lookup j = some t := by
              simp [MStore.lookup, hget, hsol]
            exact ⟨t.realize valuation, models.equation j t hlookup⟩
          · rw [hsortEq entry hget] at hs
            cases hs

/-- A metavariable of effect sort is assigned an effect by any model. -/
private theorem valuation_is_effect_of_sort {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (safe : store.Safe) {j : Nat}
    (sort : store.sortOf j = some .effect) : ∃ e, valuation j = .effect e := by
  have hsortEq : ∀ (entry : MEntry), store[j]? = some entry → entry.sort = .effect := by
    intro entry hget
    have h := sort
    unfold MStore.sortOf at h
    rw [hget] at h
    exact Option.some.inj (by simpa using h)
  cases hget : store[j]? with
  | none =>
      unfold MStore.sortOf at sort
      rw [hget] at sort
      simp at sort
  | some entry =>
      cases hsol : entry.solution with
      | none =>
          have := models.sorted j entry hget hsol
          rw [hsortEq entry hget] at this
          exact this
      | some sol =>
          have hsorted := safe.sorted j entry sol hget hsol
          rcases hsorted with ⟨hs, _⟩ | ⟨_, heff⟩
          · rw [hsortEq entry hget] at hs
            cases hs
          · obtain ⟨e, rfl⟩ := heff
            have hlookup : store.lookupEff j = some e := by
              simp [MStore.lookupEff, hget, hsol]
            exact ⟨e.realize valuation, models.equationEff j e hlookup⟩

/-- The value of a type variable occurring in the realization of a type is
well formed whenever the realization is. -/
private theorem Ty.realize_wf_type_subterm {store : MStore} {valuation : Valuation}
    {ty : InfTy} {level : Nat} (models : store.Models valuation) (safe : store.Safe)
    (sortedTy : ty.WellSorted store) (wf : (ty.realize valuation).WF level) {j : Nat}
    (sort : store.sortOf j = some .type) (member : j ∈ ty.vars) :
    (valuation j).WF level := by
  have inType : j ∈ ty.typeVars := Ty.mem_typeVars_of_mem_vars sortedTy sort member
  obtain ⟨sem, hsem⟩ := valuation_is_type_of_sort models safe sort
  rw [hsem]
  have h := (ModelsLib.Ty.scoped_of_bind wf).2.1 j inType
  simpa [Valuation.ty, hsem] using h

/-- The value of an effect variable occurring in the realization of a type is
well formed whenever the realization is. -/
private theorem Ty.realize_wf_effect_subterm {store : MStore} {valuation : Valuation}
    {ty : InfTy} {level : Nat} (models : store.Models valuation) (safe : store.Safe)
    (sortedTy : ty.WellSorted store) (wf : (ty.realize valuation).WF level) {j : Nat}
    (sort : store.sortOf j = some .effect) (member : j ∈ ty.vars) :
    (valuation j).WF level := by
  have inEffect : j ∈ ty.effectVars := Ty.mem_effectVars_of_mem_vars sortedTy sort member
  obtain ⟨e, he⟩ := valuation_is_effect_of_sort models safe sort
  rw [he]
  have h := (ModelsLib.Ty.scoped_of_bind wf).2.2 j inEffect
  simpa [Valuation.eff, he] using h

/-- The value of a type variable occurring in an effect realization is well
formed whenever the realization is. -/
private theorem MStore.realize_wf_type_subterm_eff {store : MStore} {valuation : Valuation}
    {effect : InfEff} {level : Nat} (models : store.Models valuation) (safe : store.Safe)
    (sortedEffect : effect.WellSorted store) (wf : (effect.realize valuation).WF level)
    {j : Nat} (sort : store.sortOf j = some .type) (member : j ∈ effect.vars) :
    (valuation j).WF level := by
  have inType : j ∈ effect.typeVars := Eff.mem_typeVars_of_mem_vars sortedEffect sort member
  obtain ⟨sem, hsem⟩ := valuation_is_type_of_sort models safe sort
  rw [hsem]
  have h := (ModelsLib.Ty.Eff.scoped_of_bind wf).2.1 j inType
  simpa [Valuation.ty, hsem] using h

/-- The value of an effect variable occurring in an effect realization is well
formed whenever the realization is. -/
private theorem MStore.realize_wf_effect_subterm_eff {store : MStore} {valuation : Valuation}
    {effect : InfEff} {level : Nat} (models : store.Models valuation) (safe : store.Safe)
    (sortedEffect : effect.WellSorted store) (wf : (effect.realize valuation).WF level)
    {j : Nat} (sort : store.sortOf j = some .effect) (member : j ∈ effect.vars) :
    (valuation j).WF level := by
  have inEffect : j ∈ effect.effectVars :=
    Eff.mem_effectVars_of_mem_vars sortedEffect sort member
  obtain ⟨e, he⟩ := valuation_is_effect_of_sort models safe sort
  rw [he]
  have h := (ModelsLib.Ty.Eff.scoped_of_bind wf).2.2 j inEffect
  simpa [Valuation.eff, he] using h

/-- Solving a type metavariable at a model of the store produces a model of the
solved store. -/
private theorem MStore.models_solve {store : MStore} {id : Nat} {ty : InfTy}
    {valuation : Valuation}
    (models : store.Models valuation) (safe : store.Safe)
    (tySorted : ty.WellSorted store)
    (guard : store.canBind id ty = true)
    (agrees : valuation id = .type (ty.realize valuation)) :
    (store.solve id ty).Models valuation := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBind_iff.mp guard
  have hlevel : store.levelOf id = entry.level := by
    simp [MStore.levelOf, hentry]
  have wfRealize : (ty.realize valuation).WF (store.levelOf id) := by
    have wf := models.wf id entry hentry
    rw [agrees] at wf
    rwa [hlevel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j entry' hentry'
    by_cases same : j = id
    · subst j
      have entryEq : entry' = { entry with solution := some (.type ty) } := by
        rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?, hentry] at hentry'
        simpa using hentry'.symm
      rw [entryEq] at *
      rw [agrees]
      have wf := models.wf id entry hentry
      rwa [agrees] at wf
    · rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?] at hentry'
      cases hj : store[j]? with
      | none => rw [hj] at hentry'; simp at hentry'
      | some old =>
          rw [hj] at hentry'
          simp only [Option.map_some, if_neg same] at hentry'
          injection hentry' with hEq
          rw [← hEq]
          by_cases mem : j ∈ ty.vars
          · simp only [mem, if_true]
            by_cases hle : store.levelOf id ≤ old.level
            · rw [Nat.min_eq_right hle]
              rcases Ty.mem_typeVars_or_effectVars mem with hty | heff
              · exact Ty.realize_wf_type_subterm models safe tySorted wfRealize
                  (tySorted.1 j hty) mem
              · exact Ty.realize_wf_effect_subterm models safe tySorted wfRealize
                  (tySorted.2 j heff) mem
            · rw [Nat.min_eq_left (by omega)]
              exact models.wf j old hj
          · simp only [mem, if_false]
            exact models.wf j old hj
  · intro j entry' hentry' hnone
    by_cases same : j = id
    · subst j
      have entryEq : entry' = { entry with solution := some (.type ty) } := by
        rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?, hentry] at hentry'
        simpa using hentry'.symm
      rw [entryEq] at hnone
      simp at hnone
    · rw [MStore.solve_eq_solveWith, MStore.solveWith_getElem?] at hentry'
      cases hj : store[j]? with
      | none => rw [hj] at hentry'; simp at hentry'
      | some old =>
          rw [hj] at hentry'
          simp only [Option.map_some, if_neg same] at hentry'
          injection hentry' with hEq
          rw [← hEq] at hnone ⊢
          have oldNone : old.solution = none := by
            simpa using (Option.map_eq_none_iff.mp hnone)
          exact models.sorted j old hj oldNone
  · intro j solution hlookup
    by_cases same : j = id
    · subst j
      rw [MStore.lookup_solve_self store id ty hentry] at hlookup
      injection hlookup with hsol
      rw [← hsol]
      exact agrees
    · rw [MStore.lookup_solve_of_ne store id j ty same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq, Ty.realize_substVar agrees]
      exact models.equation j previous hprev
  · intro j effect hlookup
    by_cases same : j = id
    · subst j
      rw [MStore.lookupEff_solve_self_none store id ty] at hlookup
      exact nomatch hlookup
    · rw [MStore.lookupEff_solve_of_ne store id j ty same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq, Eff.realize_substVar agrees]
      exact models.equationEff j previous hprev

/-- Solving an effect metavariable at a model of the store produces a model of
the solved store. -/
private theorem MStore.models_solveEff {store : MStore} {id : Nat} {effect : InfEff}
    {valuation : Valuation}
    (models : store.Models valuation) (safe : store.Safe)
    (effectSorted : effect.WellSorted store)
    (guard : store.canBindEff id effect = true)
    (agrees : valuation id = .effect (effect.realize valuation)) :
    (store.solveEff id effect).Models valuation := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBindEff_iff.mp guard
  have hlevel : store.levelOf id = entry.level := by
    simp [MStore.levelOf, hentry]
  have wfRealize : (effect.realize valuation).WF (store.levelOf id) := by
    have wf := models.wf id entry hentry
    rw [agrees] at wf
    rwa [hlevel]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j entry' hentry'
    by_cases same : j = id
    · subst j
      have entryEq : entry' = { entry with solution := some (.effect effect) } := by
        rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?, hentry] at hentry'
        simpa using hentry'.symm
      rw [entryEq] at *
      rw [agrees]
      have wf := models.wf id entry hentry
      rwa [agrees] at wf
    · rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?] at hentry'
      cases hj : store[j]? with
      | none => rw [hj] at hentry'; simp at hentry'
      | some old =>
          rw [hj] at hentry'
          simp only [Option.map_some, if_neg same] at hentry'
          injection hentry' with hEq
          rw [← hEq]
          by_cases mem : j ∈ effect.vars
          · simp only [mem, if_true]
            by_cases hle : store.levelOf id ≤ old.level
            · rw [Nat.min_eq_right hle]
              rcases Eff.mem_typeVars_or_effectVars mem with hty | heff
              · exact MStore.realize_wf_type_subterm_eff models safe effectSorted wfRealize
                  (effectSorted.1 j hty) mem
              · exact MStore.realize_wf_effect_subterm_eff models safe effectSorted wfRealize
                  (effectSorted.2 j heff) mem
            · rw [Nat.min_eq_left (by omega)]
              exact models.wf j old hj
          · simp only [mem, if_false]
            exact models.wf j old hj
  · intro j entry' hentry' hnone
    by_cases same : j = id
    · subst j
      have entryEq : entry' = { entry with solution := some (.effect effect) } := by
        rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?, hentry] at hentry'
        simpa using hentry'.symm
      rw [entryEq] at hnone
      simp at hnone
    · rw [MStore.solveEff_eq_solveWith, MStore.solveWith_getElem?] at hentry'
      cases hj : store[j]? with
      | none => rw [hj] at hentry'; simp at hentry'
      | some old =>
          rw [hj] at hentry'
          simp only [Option.map_some, if_neg same] at hentry'
          injection hentry' with hEq
          rw [← hEq] at hnone ⊢
          have oldNone : old.solution = none := by
            simpa using (Option.map_eq_none_iff.mp hnone)
          exact models.sorted j old hj oldNone
  · intro j solution hlookup
    by_cases same : j = id
    · subst j
      rw [MStore.lookup_solveEff_self_none store id effect] at hlookup
      exact nomatch hlookup
    · rw [MStore.lookup_solveEff_of_ne store id j effect same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq, Ty.realize_substEffVar agrees]
      exact models.equation j previous hprev
  · intro j e hlookup
    by_cases same : j = id
    · subst j
      rw [MStore.lookupEff_solveEff_self store id effect hentry] at hlookup
      injection hlookup with hsol
      rw [← hsol]
      exact agrees
    · rw [MStore.lookupEff_solveEff_of_ne store id j effect same] at hlookup
      rw [Option.map_eq_some_iff] at hlookup
      obtain ⟨previous, hprev, hprevEq⟩ := hlookup
      rw [← hprevEq, Eff.realize_substEffVar agrees]
      exact models.equationEff j previous hprev

private theorem unifyPhase_cons_type_eq_var_left (store : MStore) (fuel : Nat)
    (id : Nat) (ty : InfTy) (rest : List Constraint)
    (different : (Ty.var id) ≠ ty) :
    unifyPhase store (fuel + 1) (.type (.var id) ty :: rest) =
      (if store.canBind id ty then
        (UnifyPhase.bound (store.solve id ty)
          (rest.map (·.subst (substVarSubst id ty))) : UnifyPhase)
      else .failed (MStore.bindError id ty)) := by
  rw [unifyPhase_cons_type_eq, if_neg different]

private theorem unifyPhase_cons_type_eq_var_right (store : MStore) (fuel : Nat)
    (left : InfTy) (id : Nat) (rest : List Constraint)
    (different : left ≠ .var id) (notVar : ∀ j, left ≠ .var j) :
    unifyPhase store (fuel + 1) (.type left (.var id) :: rest) =
      (if store.canBind id left then
        (UnifyPhase.bound (store.solve id left)
          (rest.map (·.subst (substVarSubst id left))) : UnifyPhase)
      else .failed (MStore.bindError id left)) := by
  rw [unifyPhase_cons_type_eq, if_neg different]
  cases left with
  | prim name => rfl
  | bvar index => rfl
  | rigid level => rfl
  | con identifier => rfl
  | arrow domain mode effect codomain => rfl
  | app function argument => rfl
  | var j => exact absurd rfl (notVar j)

private theorem unifyPhase_cons_type_eq_arrow (store : MStore) (fuel : Nat)
    (ld rd : InfTy) (lm rm : Mode) (le re : InfEff) (lc rc : InfTy)
    (rest : List Constraint)
    (different : (Ty.arrow ld lm le lc) ≠ (Ty.arrow rd rm re rc)) :
    unifyPhase store (fuel + 1) (.type (Ty.arrow ld lm le lc) (Ty.arrow rd rm re rc) :: rest) =
      if lm = rm then
        unifyPhase store fuel (.type ld rd :: .effect le re :: .type lc rc :: rest)
      else .failed (.clash (Ty.arrow ld lm le lc) (Ty.arrow rd rm re rc)) := by
  rw [unifyPhase_cons_type_eq, if_neg different]

private theorem unifyPhase_cons_type_eq_app (store : MStore) (fuel : Nat)
    (lf la rf ra : InfTy) (rest : List Constraint)
    (different : (Ty.app lf la) ≠ (Ty.app rf ra)) :
    unifyPhase store (fuel + 1) (.type (Ty.app lf la) (Ty.app rf ra) :: rest) =
      unifyPhase store fuel (.type lf rf :: .type la ra :: rest) := by
  rw [unifyPhase_cons_type_eq, if_neg different]

private theorem unifyPhase_cons_effect_eq_var_left (store : MStore) (fuel : Nat)
    (id : Nat) (effect : InfEff) (rest : List Constraint)
    (different : (Eff.var id) ≠ effect) :
    unifyPhase store (fuel + 1) (.effect (.var id) effect :: rest) =
      (if store.canBindEff id effect then
        (UnifyPhase.bound (store.solveEff id effect)
          (rest.map (·.subst (substEffVarSubst id effect))) : UnifyPhase)
      else .failed (MStore.bindEffError id effect)) := by
  rw [unifyPhase_cons_effect_eq, if_neg different]

private theorem unifyPhase_cons_effect_eq_var_right (store : MStore) (fuel : Nat)
    (left : InfEff) (id : Nat) (rest : List Constraint)
    (different : left ≠ .var id) (notVar : ∀ j, left ≠ .var j) :
    unifyPhase store (fuel + 1) (.effect left (.var id) :: rest) =
      (if store.canBindEff id left then
        (UnifyPhase.bound (store.solveEff id left)
          (rest.map (·.subst (substEffVarSubst id left))) : UnifyPhase)
      else .failed (MStore.bindEffError id left)) := by
  rw [unifyPhase_cons_effect_eq, if_neg different]
  cases left with
  | pure => rfl
  | bvar index => rfl
  | rigid level => rfl
  | reads version => rfl
  | var j => exact absurd rfl (notVar j)

private theorem unifyPhase_cons_effect_eq_reads (store : MStore) (fuel : Nat)
    (lv rv : InfTy) (rest : List Constraint)
    (different : (Eff.reads lv) ≠ (Eff.reads rv)) :
    unifyPhase store (fuel + 1) (.effect (Eff.reads lv) (Eff.reads rv) :: rest) =
      unifyPhase store fuel (.type lv rv :: rest) := by
  rw [unifyPhase_cons_effect_eq, if_neg different]

/-- Binding the type variable on the left of a type constraint completes the
phase: the store gains a model, stays safe, and the rest is substituted. -/
private theorem phase_bound_left_complete {store : MStore} {fuel : Nat}
    {id : Nat} {ty : InfTy} {rest : List Constraint} {valuation : Valuation}
    (different : (Ty.var id) ≠ ty)
    (resolvedId : store.apply (.var id) = .var id)
    (resolvedTy : store.apply ty = ty)
    (sortedId : store.sortOf id = some .type)
    (boundedId : id < store.length)
    (tyAllocated : ty.Allocated store)
    (tySorted : ty.WellSorted store)
    (headSolves : valuation.ty id = ty.realize valuation)
    (safe : store.Safe) (models : store.Models valuation)
    (restResolved : ConstraintsResolved store rest)
    (restAllocated : ConstraintsAllocated store rest)
    (restSorted : ConstraintsWellSorted store rest)
    (restSolves : ConstraintsRealized valuation rest) :
    ∃ result rest',
      unifyPhase store (fuel + 1) (.type (.var id) ty :: rest) = .bound result rest' ∧
      result.Models valuation ∧ result.Safe ∧
      ConstraintsResolved result rest' ∧ ConstraintsAllocated result rest' ∧
      ConstraintsWellSorted result rest' ∧ ConstraintsRealized valuation rest' ∧
      result.unsolved < store.unsolved := by
  have guard := var_guard_type (different := Ne.symm different) resolvedId sortedId
    boundedId headSolves safe models tySorted
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, _⟩ := MStore.canBind_iff.mp guard
  have hsortedModel := models.sorted id entry hentry hsolNone
  rw [hsort] at hsortedModel
  obtain ⟨sem, hsem⟩ := hsortedModel
  have semEq : sem = ty.realize valuation := by
    simpa [Valuation.ty, hsem] using headSolves
  have agrees : valuation id = .type (ty.realize valuation) := by rw [hsem, semEq]
  refine ⟨store.solve id ty, rest.map (·.subst (substVarSubst id ty)), ?_,
    MStore.models_solve models safe tySorted guard agrees,
    MStore.solve_safe safe guard tyAllocated resolvedTy tySorted,
    ConstraintsResolved.substVar (MStore.safe_normalized safe) hocc resolvedTy hentry restResolved,
    ConstraintsAllocated.substVar tyAllocated restAllocated,
    ConstraintsWellSorted.substVar tySorted restSorted,
    ConstraintsRealized.substVar agrees restSolves,
    MStore.unsolved_solve_lt_of_canBind guard⟩
  rw [unifyPhase_cons_type_eq_var_left store fuel id ty rest different, if_pos guard]

/-- Binding the type variable on the right of a type constraint completes the
phase. -/
private theorem phase_bound_right_complete {store : MStore} {fuel : Nat}
    {id : Nat} {ty : InfTy} {rest : List Constraint} {valuation : Valuation}
    (different : ty ≠ (Ty.var id))
    (notVar : ∀ j, ty ≠ .var j)
    (resolvedId : store.apply (.var id) = .var id)
    (resolvedTy : store.apply ty = ty)
    (sortedId : store.sortOf id = some .type)
    (boundedId : id < store.length)
    (tyAllocated : ty.Allocated store)
    (tySorted : ty.WellSorted store)
    (headSolves : ty.realize valuation = valuation.ty id)
    (safe : store.Safe) (models : store.Models valuation)
    (restResolved : ConstraintsResolved store rest)
    (restAllocated : ConstraintsAllocated store rest)
    (restSorted : ConstraintsWellSorted store rest)
    (restSolves : ConstraintsRealized valuation rest) :
    ∃ result rest',
      unifyPhase store (fuel + 1) (.type ty (.var id) :: rest) = .bound result rest' ∧
      result.Models valuation ∧ result.Safe ∧
      ConstraintsResolved result rest' ∧ ConstraintsAllocated result rest' ∧
      ConstraintsWellSorted result rest' ∧ ConstraintsRealized valuation rest' ∧
      result.unsolved < store.unsolved := by
  have guard := var_guard_type (different := different) resolvedId sortedId
    boundedId headSolves.symm safe models tySorted
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, _⟩ := MStore.canBind_iff.mp guard
  have hsortedModel := models.sorted id entry hentry hsolNone
  rw [hsort] at hsortedModel
  obtain ⟨sem, hsem⟩ := hsortedModel
  have semEq : sem = ty.realize valuation := by
    have := headSolves.symm
    simpa [Valuation.ty, hsem] using this
  have agrees : valuation id = .type (ty.realize valuation) := by rw [hsem, semEq]
  refine ⟨store.solve id ty, rest.map (·.subst (substVarSubst id ty)), ?_,
    MStore.models_solve models safe tySorted guard agrees,
    MStore.solve_safe safe guard tyAllocated resolvedTy tySorted,
    ConstraintsResolved.substVar (MStore.safe_normalized safe) hocc resolvedTy hentry restResolved,
    ConstraintsAllocated.substVar tyAllocated restAllocated,
    ConstraintsWellSorted.substVar tySorted restSorted,
    ConstraintsRealized.substVar agrees restSolves,
    MStore.unsolved_solve_lt_of_canBind guard⟩
  rw [unifyPhase_cons_type_eq_var_right store fuel ty id rest different notVar, if_pos guard]

/-- Binding the effect variable on the left of an effect constraint completes
the phase. -/
private theorem phase_bound_left_complete_eff {store : MStore} {fuel : Nat}
    {id : Nat} {effect : InfEff} {rest : List Constraint} {valuation : Valuation}
    (different : (Eff.var id) ≠ effect)
    (resolvedId : store.applyEff (.var id) = .var id)
    (resolvedEffect : store.applyEff effect = effect)
    (sortedId : store.sortOf id = some .effect)
    (boundedId : id < store.length)
    (effectAllocated : effect.Allocated store)
    (effectSorted : effect.WellSorted store)
    (headSolves : valuation.eff id = effect.realize valuation)
    (safe : store.Safe) (models : store.Models valuation)
    (restResolved : ConstraintsResolved store rest)
    (restAllocated : ConstraintsAllocated store rest)
    (restSorted : ConstraintsWellSorted store rest)
    (restSolves : ConstraintsRealized valuation rest) :
    ∃ result rest',
      unifyPhase store (fuel + 1) (.effect (.var id) effect :: rest) = .bound result rest' ∧
      result.Models valuation ∧ result.Safe ∧
      ConstraintsResolved result rest' ∧ ConstraintsAllocated result rest' ∧
      ConstraintsWellSorted result rest' ∧ ConstraintsRealized valuation rest' ∧
      result.unsolved < store.unsolved := by
  have guard := var_guard_eff (different := Ne.symm different) resolvedId sortedId
    boundedId headSolves safe models effectSorted
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, _⟩ := MStore.canBindEff_iff.mp guard
  have hsortedModel := models.sorted id entry hentry hsolNone
  rw [hsort] at hsortedModel
  obtain ⟨sem, hsem⟩ := hsortedModel
  have semEq : sem = effect.realize valuation := by
    simpa [Valuation.eff, hsem] using headSolves
  have agrees : valuation id = .effect (effect.realize valuation) := by rw [hsem, semEq]
  refine ⟨store.solveEff id effect, rest.map (·.subst (substEffVarSubst id effect)), ?_,
    MStore.models_solveEff models safe effectSorted guard agrees,
    MStore.solveEff_safe safe guard effectAllocated resolvedEffect effectSorted,
    ConstraintsResolved.substEffVar (MStore.safe_normalized safe) hocc resolvedEffect hentry restResolved,
    ConstraintsAllocated.substEffVar effectAllocated restAllocated,
    ConstraintsWellSorted.substEffVar effectSorted restSorted,
    ConstraintsRealized.substEffVar agrees restSolves,
    MStore.unsolved_solveEff_lt_of_canBindEff guard⟩
  rw [unifyPhase_cons_effect_eq_var_left store fuel id effect rest different, if_pos guard]

/-- Binding the effect variable on the right of an effect constraint completes
the phase. -/
private theorem phase_bound_right_complete_eff {store : MStore} {fuel : Nat}
    {id : Nat} {effect : InfEff} {rest : List Constraint} {valuation : Valuation}
    (different : effect ≠ (Eff.var id))
    (notVar : ∀ j, effect ≠ .var j)
    (resolvedId : store.applyEff (.var id) = .var id)
    (resolvedEffect : store.applyEff effect = effect)
    (sortedId : store.sortOf id = some .effect)
    (boundedId : id < store.length)
    (effectAllocated : effect.Allocated store)
    (effectSorted : effect.WellSorted store)
    (headSolves : effect.realize valuation = valuation.eff id)
    (safe : store.Safe) (models : store.Models valuation)
    (restResolved : ConstraintsResolved store rest)
    (restAllocated : ConstraintsAllocated store rest)
    (restSorted : ConstraintsWellSorted store rest)
    (restSolves : ConstraintsRealized valuation rest) :
    ∃ result rest',
      unifyPhase store (fuel + 1) (.effect effect (.var id) :: rest) = .bound result rest' ∧
      result.Models valuation ∧ result.Safe ∧
      ConstraintsResolved result rest' ∧ ConstraintsAllocated result rest' ∧
      ConstraintsWellSorted result rest' ∧ ConstraintsRealized valuation rest' ∧
      result.unsolved < store.unsolved := by
  have guard := var_guard_eff (different := different) resolvedId sortedId
    boundedId headSolves.symm safe models effectSorted
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, _⟩ := MStore.canBindEff_iff.mp guard
  have hsortedModel := models.sorted id entry hentry hsolNone
  rw [hsort] at hsortedModel
  obtain ⟨sem, hsem⟩ := hsortedModel
  have semEq : sem = effect.realize valuation := by
    have := headSolves.symm
    simpa [Valuation.eff, hsem] using this
  have agrees : valuation id = .effect (effect.realize valuation) := by rw [hsem, semEq]
  refine ⟨store.solveEff id effect, rest.map (·.subst (substEffVarSubst id effect)), ?_,
    MStore.models_solveEff models safe effectSorted guard agrees,
    MStore.solveEff_safe safe guard effectAllocated resolvedEffect effectSorted,
    ConstraintsResolved.substEffVar (MStore.safe_normalized safe) hocc resolvedEffect hentry restResolved,
    ConstraintsAllocated.substEffVar effectAllocated restAllocated,
    ConstraintsWellSorted.substEffVar effectSorted restSorted,
    ConstraintsRealized.substEffVar agrees restSolves,
    MStore.unsolved_solveEff_lt_of_canBindEff guard⟩
  rw [unifyPhase_cons_effect_eq_var_right store fuel effect id rest different notVar, if_pos guard]

private theorem unifyPhase_complete {store : MStore} {fuel : Nat}
    {constraints : List Constraint} {valuation : Valuation}
    (enough : Constraints.size constraints ≤ fuel)
    (safe : store.Safe) (models : store.Models valuation)
    (resolved : ConstraintsResolved store constraints)
    (allocated : ConstraintsAllocated store constraints)
    (sorted : ConstraintsWellSorted store constraints)
    (solves : ConstraintsRealized valuation constraints) :
    (∃ result, unifyPhase store fuel constraints = .finished result ∧
        result.Models valuation) ∨
    (∃ result rest, unifyPhase store fuel constraints = .bound result rest ∧
        result.Models valuation ∧ result.Safe ∧
        ConstraintsResolved result rest ∧ ConstraintsAllocated result rest ∧
        ConstraintsWellSorted result rest ∧
        ConstraintsRealized valuation rest ∧
        result.unsolved < store.unsolved) := by
  induction fuel generalizing constraints with
  | zero =>
      have empty : constraints = [] := by
        cases constraints with
        | nil => rfl
        | cons constraint rest =>
            have positive :=
              Constraints.size_nonempty (constraints := constraint :: rest) (by simp)
            omega
      subst empty
      exact Or.inl ⟨store, rfl, models⟩
  | succ fuel ih =>
      cases constraints with
      | nil => exact Or.inl ⟨store, rfl, models⟩
      | cons constraint rest =>
          have restResolved : ConstraintsResolved store rest := resolved.2
          have restAllocated : ConstraintsAllocated store rest := allocated.2
          have restSorted : ConstraintsWellSorted store rest := sorted.2
          have restSolves : ConstraintsRealized valuation rest := solves.2
          have headResolved := resolved.1
          have headAllocated := allocated.1
          have headSorted := sorted.1
          have headSolves := solves.1
          cases constraint with
          | type left right =>
              by_cases equal : left = right
              · rw [unifyPhase_cons_type_eq, if_pos equal]
                have size : Constraints.size rest ≤ fuel := by
                  rw [Constraints.size_cons] at enough
                  simp only [Constraint.size] at enough
                  have l := Ty.size_pos left
                  have r := Ty.size_pos right
                  omega
                exact ih size restResolved restAllocated restSorted restSolves
              · have key : ∀ (leftRigid : ∀ i, left ≠ .var i),
                    (∃ result,
                      unifyPhase store (fuel + 1) (.type left right :: rest) =
                        .finished result ∧ result.Models valuation) ∨
                    (∃ result rest',
                      unifyPhase store (fuel + 1) (.type left right :: rest) =
                        .bound result rest' ∧
                      result.Models valuation ∧ result.Safe ∧
                      ConstraintsResolved result rest' ∧ ConstraintsAllocated result rest' ∧
                      ConstraintsWellSorted result rest' ∧
                      ConstraintsRealized valuation rest' ∧
                      result.unsolved < store.unsolved) := by
                  intro leftRigid
                  cases right with
                  | var id =>
                      exact Or.inr (phase_bound_right_complete (different := equal)
                        (notVar := leftRigid) headResolved.2 headResolved.1
                        (headSorted.2.1 id (by simp [Ty.typeVars]))
                        (headAllocated.2 id (by simp [Ty.vars]))
                        headAllocated.1 headSorted.1
                        (by simpa [Ty.realize_var] using headSolves)
                        safe models restResolved restAllocated restSorted restSolves)
                  | prim name =>
                      rcases Ty.heads_match_of_realize_eq headSolves leftRigid
                        (fun i h => nomatch h) with
                        ⟨_, _, _, _, _, _, _, _, _, other, _⟩ |
                        ⟨_, _, _, _, _, other⟩ | same
                      · cases other
                      · cases other
                      · exact absurd same equal
                  | bvar index =>
                      rcases Ty.heads_match_of_realize_eq headSolves leftRigid
                        (fun i h => nomatch h) with
                        ⟨_, _, _, _, _, _, _, _, _, other, _⟩ |
                        ⟨_, _, _, _, _, other⟩ | same
                      · cases other
                      · cases other
                      · exact absurd same equal
                  | rigid level =>
                      rcases Ty.heads_match_of_realize_eq headSolves leftRigid
                        (fun i h => nomatch h) with
                        ⟨_, _, _, _, _, _, _, _, _, other, _⟩ |
                        ⟨_, _, _, _, _, other⟩ | same
                      · cases other
                      · cases other
                      · exact absurd same equal
                  | con identifier =>
                      rcases Ty.heads_match_of_realize_eq headSolves leftRigid
                        (fun i h => nomatch h) with
                        ⟨_, _, _, _, _, _, _, _, _, other, _⟩ |
                        ⟨_, _, _, _, _, other⟩ | same
                      · cases other
                      · cases other
                      · exact absurd same equal
                  | arrow rd rm re rc =>
                      rcases Ty.heads_match_of_realize_eq headSolves leftRigid
                        (fun i h => nomatch h) with
                        ⟨ld, lm, le, lc, rd', rm', re', rc', leftEq, rightEq, modeEq⟩ |
                        ⟨_, _, _, _, _, other⟩ | same
                      · obtain rfl := leftEq
                        injection rightEq with _ hm _ _
                        obtain rfl := hm
                        rw [unifyPhase_cons_type_eq_arrow store fuel ld rd lm rm le re lc rc rest equal,
                          if_pos modeEq]
                        exact ih (by
                            have h := Constraints.size_arrow_type ld rd lm rm le re lc rc rest
                            omega)
                          (ConstraintsResolved.type_arrow_forward resolved)
                          (ConstraintsAllocated.type_arrow_forward allocated)
                          (ConstraintsWellSorted.type_arrow_forward sorted)
                          (ConstraintsRealized.type_arrow_parts headSolves restSolves)
                      · cases other
                      · exact absurd same equal
                  | app rf ra =>
                      rcases Ty.heads_match_of_realize_eq headSolves leftRigid
                        (fun i h => nomatch h) with
                        ⟨_, _, _, _, _, _, _, _, _, other, _⟩ |
                        ⟨lf, la, rf', ra', leftEq, rightEq⟩ | same
                      · cases other
                      · obtain rfl := leftEq
                        rw [unifyPhase_cons_type_eq_app store fuel lf la rf ra rest equal]
                        exact ih (by
                            have h := Constraints.size_app_type lf rf la ra rest
                            omega)
                          (ConstraintsResolved.type_app_forward resolved)
                          (ConstraintsAllocated.type_app_forward allocated)
                          (ConstraintsWellSorted.type_app_forward sorted)
                          (ConstraintsRealized.type_app_parts headSolves restSolves)
                      · exact absurd same equal
                cases left with
                | var id =>
                    exact Or.inr (phase_bound_left_complete (different := equal)
                      headResolved.1 headResolved.2
                      (headSorted.1.1 id (by simp [Ty.typeVars]))
                      (headAllocated.1 id (by simp [Ty.vars]))
                      headAllocated.2 headSorted.2
                      (by simpa [Ty.realize_var] using headSolves)
                      safe models restResolved restAllocated restSorted restSolves)
                | prim name => exact key (fun i h => nomatch h)
                | bvar index => exact key (fun i h => nomatch h)
                | rigid level => exact key (fun i h => nomatch h)
                | con identifier => exact key (fun i h => nomatch h)
                | arrow domain mode effect codomain => exact key (fun i h => nomatch h)
                | app function argument => exact key (fun i h => nomatch h)
          | effect left right =>
              by_cases equal : left = right
              · rw [unifyPhase_cons_effect_eq, if_pos equal]
                have size : Constraints.size rest ≤ fuel := by
                  rw [Constraints.size_cons] at enough
                  simp only [Constraint.size] at enough
                  have l := Eff.size_pos left
                  have r := Eff.size_pos right
                  omega
                exact ih size restResolved restAllocated restSorted restSolves
              · have key : ∀ (leftRigid : ∀ i, left ≠ .var i),
                    (∃ result,
                      unifyPhase store (fuel + 1) (.effect left right :: rest) =
                        .finished result ∧ result.Models valuation) ∨
                    (∃ result rest',
                      unifyPhase store (fuel + 1) (.effect left right :: rest) =
                        .bound result rest' ∧
                      result.Models valuation ∧ result.Safe ∧
                      ConstraintsResolved result rest' ∧ ConstraintsAllocated result rest' ∧
                      ConstraintsWellSorted result rest' ∧
                      ConstraintsRealized valuation rest' ∧
                      result.unsolved < store.unsolved) := by
                  intro leftRigid
                  cases right with
                  | var id =>
                      exact Or.inr (phase_bound_right_complete_eff (different := equal)
                        (notVar := leftRigid) headResolved.2 headResolved.1
                        (headSorted.2.2 id (by simp [Eff.effectVars]))
                        (headAllocated.2 id (by simp [Eff.vars]))
                        headAllocated.1 headSorted.1
                        (by simpa [Eff.realize_var] using headSolves)
                        safe models restResolved restAllocated restSorted restSolves)
                  | pure =>
                      rcases Eff.heads_match_of_realize_eq headSolves leftRigid
                        (fun i h => nomatch h) with ⟨_, _, _, other⟩ | same
                      · cases other
                      · exact absurd same equal
                  | bvar index =>
                      rcases Eff.heads_match_of_realize_eq headSolves leftRigid
                        (fun i h => nomatch h) with ⟨_, _, _, other⟩ | same
                      · cases other
                      · exact absurd same equal
                  | rigid level =>
                      rcases Eff.heads_match_of_realize_eq headSolves leftRigid
                        (fun i h => nomatch h) with ⟨_, _, _, other⟩ | same
                      · cases other
                      · exact absurd same equal
                  | reads rv =>
                      rcases Eff.heads_match_of_realize_eq headSolves leftRigid
                        (fun i h => nomatch h) with
                        ⟨lv, rv', leftEq, rightEq⟩ | same
                      · obtain rfl := leftEq
                        rw [unifyPhase_cons_effect_eq_reads store fuel lv rv rest equal]
                        exact ih (by
                            have h := Constraints.size_reads_effect lv rv rest
                            omega)
                          (ConstraintsResolved.effect_reads_forward resolved)
                          (ConstraintsAllocated.effect_reads_forward allocated)
                          (ConstraintsWellSorted.effect_reads_forward sorted)
                          (ConstraintsRealized.effect_reads_parts headSolves restSolves)
                      · exact absurd same equal
                cases left with
                | var id =>
                    exact Or.inr (phase_bound_left_complete_eff (different := equal)
                      headResolved.1 headResolved.2
                      (headSorted.1.2 id (by simp [Eff.effectVars]))
                      (headAllocated.1 id (by simp [Eff.vars]))
                      headAllocated.2 headSorted.2
                      (by simpa [Eff.realize_var] using headSolves)
                      safe models restResolved restAllocated restSorted restSolves)
                | pure => exact key (fun i h => nomatch h)
                | bvar index => exact key (fun i h => nomatch h)
                | rigid level => exact key (fun i h => nomatch h)
                | reads version => exact key (fun i h => nomatch h)

private theorem unifyLoop_complete {fuel : Nat} {store : MStore}
    {constraints : List Constraint} {valuation : Valuation}
    (fuelEnough : store.unsolved + 1 ≤ fuel)
    (safe : store.Safe) (models : store.Models valuation)
    (resolved : ConstraintsResolved store constraints)
    (allocated : ConstraintsAllocated store constraints)
    (sorted : ConstraintsWellSorted store constraints)
    (solves : ConstraintsRealized valuation constraints) :
    ∃ result, unifyLoop fuel store constraints = .ok result ∧
      result.Models valuation := by
  induction fuel generalizing store constraints with
  | zero => omega
  | succ fuel ih =>
      rw [unifyLoop_succ]
      have phase := unifyPhase_complete (le_refl (Constraints.size constraints))
        safe models resolved allocated sorted solves
      rcases phase with
        ⟨result, finishedRun, resultModels⟩ |
        ⟨result, rest, boundRun, resultModels, resultSafe, restResolved, restAllocated,
          restSorted, restSolves, resultUnsolved⟩
      · rw [finishedRun]
        exact ⟨result, rfl, resultModels⟩
      · rw [boundRun]
        exact ih (by omega) resultSafe resultModels restResolved restAllocated restSorted restSolves

theorem MStore.unify_complete {store : MStore} {left right : InfTy} {valuation : Valuation}
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (models : store.Models valuation)
    (unifies : left.realize valuation = right.realize valuation) :
    ∃ result, store.unify left right = .ok result ∧ result.Models valuation := by
  change ∃ result, unifyLoop (store.unsolved + 1) store
    [.type (store.apply left) (store.apply right)] = .ok result ∧
      result.Models valuation
  have resolved : ConstraintsResolved store
      [.type (store.apply left) (store.apply right)] :=
    ⟨⟨MStore.apply_idem (MStore.safe_normalized safe) left,
      MStore.apply_idem (MStore.safe_normalized safe) right⟩, trivial⟩
  have allocated : ConstraintsAllocated store
      [.type (store.apply left) (store.apply right)] :=
    ⟨⟨MStore.apply_allocated safe leftAllocated,
      MStore.apply_allocated safe rightAllocated⟩, trivial⟩
  have sorted : ConstraintsWellSorted store
      [.type (store.apply left) (store.apply right)] :=
    ⟨⟨MStore.apply_wellSorted safe leftSorted,
      MStore.apply_wellSorted safe rightSorted⟩, trivial⟩
  have solves : ConstraintsRealized valuation
      [.type (store.apply left) (store.apply right)] := by
    refine ⟨?_, trivial⟩
    show (store.apply left).realize valuation = (store.apply right).realize valuation
    rw [MStore.Models.realize_apply models left, MStore.Models.realize_apply models right]
    exact unifies
  exact unifyLoop_complete le_rfl safe models resolved allocated sorted solves

theorem MStore.unifyEff_complete {store : MStore} {left right : InfEff} {valuation : Valuation}
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (models : store.Models valuation)
    (unifies : left.realize valuation = right.realize valuation) :
    ∃ result, store.unifyEff left right = .ok result ∧ result.Models valuation := by
  change ∃ result, unifyLoop (store.unsolved + 1) store
    [.effect (store.applyEff left) (store.applyEff right)] = .ok result ∧
      result.Models valuation
  have resolved : ConstraintsResolved store
      [.effect (store.applyEff left) (store.applyEff right)] :=
    ⟨⟨MStore.applyEff_idem (MStore.safe_normalized safe) left,
      MStore.applyEff_idem (MStore.safe_normalized safe) right⟩, trivial⟩
  have allocated : ConstraintsAllocated store
      [.effect (store.applyEff left) (store.applyEff right)] :=
    ⟨⟨MStore.applyEff_allocated safe leftAllocated,
      MStore.applyEff_allocated safe rightAllocated⟩, trivial⟩
  have sorted : ConstraintsWellSorted store
      [.effect (store.applyEff left) (store.applyEff right)] :=
    ⟨⟨MStore.applyEff_wellSorted safe leftSorted,
      MStore.applyEff_wellSorted safe rightSorted⟩, trivial⟩
  have solves : ConstraintsRealized valuation
      [.effect (store.applyEff left) (store.applyEff right)] := by
    refine ⟨?_, trivial⟩
    show (store.applyEff left).realize valuation =
      (store.applyEff right).realize valuation
    rw [MStore.Models.realize_applyEff models left,
      MStore.Models.realize_applyEff models right]
    exact unifies
  exact unifyLoop_complete le_rfl safe models resolved allocated sorted solves

/-! ## Anchoring -/

private theorem MStore.lt_of_getElem?_loc {store : MStore} {id : Nat} {entry : MEntry}
    (h : store[id]? = some entry) : id < store.length := by
  by_contra hlt
  rw [List.getElem?_eq_none_iff.mpr (by omega)] at h
  simp at h

private theorem MStore.lookup_wellSorted {store : MStore} {safe : store.Safe} {outer : Nat}
    {solution : InfTy} (lookup : store.lookup outer = some solution) :
    solution.WellSorted store := by
  obtain ⟨entry, hget, hsol⟩ := MStore.lookup_some_getElem? lookup
  exact safe.solutionsSorted outer entry (.type solution) hget hsol

private theorem MStore.lookupEff_wellSorted {store : MStore} {safe : store.Safe} {outer : Nat}
    {solution : InfEff} (lookup : store.lookupEff outer = some solution) :
    solution.WellSorted store := by
  obtain ⟨entry, hget, hsol⟩ := MStore.lookupEff_some_getElem? lookup
  exact safe.solutionsSorted outer entry (.effect solution) hget hsol

private theorem MStore.sortOf_eq_type_of_canBind {store : MStore} {id : Nat} {ty : InfTy}
    (guard : store.canBind id ty = true) : store.sortOf id = some .type := by
  obtain ⟨entry, hentry, hsort, _, _, _⟩ := MStore.canBind_iff.mp guard
  unfold MStore.sortOf
  rw [hentry]
  simp [hsort]

private theorem MStore.sortOf_eq_effect_of_canBindEff {store : MStore} {id : Nat}
    {effect : InfEff} (guard : store.canBindEff id effect = true) :
    store.sortOf id = some .effect := by
  obtain ⟨entry, hentry, hsort, _, _, _⟩ := MStore.canBindEff_iff.mp guard
  unfold MStore.sortOf
  rw [hentry]
  simp [hsort]

/-- Solving a type metavariable preserves anchoring. -/
private theorem MStore.solve_anchored_of_canBind
    {store : MStore} {id : Nat} {ty : InfTy} {start level : Nat}
    (anchored : store.Anchored start level) (safe : store.Safe)
    (tySorted : ty.WellSorted store) (guard : store.canBind id ty = true) :
    (store.solve id ty).Anchored start level := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBind_iff.mp guard
  have sortId : store.sortOf id = some .type := MStore.sortOf_eq_type_of_canBind guard
  have allocated : id < store.length := MStore.lt_of_getElem?_loc hentry
  have unsolved : store.lookup id = none := by simp [MStore.lookup, hentry, hsolNone]
  have unsolvedEff : store.lookupEff id = none := by
    simp [MStore.lookupEff, hentry, hsolNone]
  have selfLookup : (store.solve id ty).lookup id = some ty :=
    MStore.lookup_solve_self store id ty hentry
  have selfSort : (store.solve id ty).sortOf id = some .type := by
    rw [MStore.sortOf_solve]; exact sortId
  constructor
  · intro j hstart hjlen hlevel hlookup hsortj
    have different : j ≠ id := by
      intro same
      rw [same] at hlookup
      rw [selfLookup] at hlookup
      exact nomatch hlookup
    have jLen : j < store.length := by
      rw [MStore.solve_length] at hjlen
      exact hjlen
    have jLookupNone : store.lookup j = none := by
      cases h : store.lookup j with
      | none => rfl
      | some value =>
          rw [MStore.lookup_solve_of_ne store id j ty different, h] at hlookup
          exact nomatch hlookup
    have jLevel : (store.solve id ty).levelOf j ≤ level := hlevel
    rw [MStore.levelOf_solve] at jLevel
    simp only [different, if_false] at jLevel
    have sortJ : (store.solve id ty).sortOf j = some .type := hsortj
    have sortJOld : store.sortOf j = some .type := by
      rw [← MStore.sortOf_solve]; exact hsortj
    have oldType : ∀ {outer : Nat} {solution : InfTy}, outer < start →
        store.lookup outer = some solution → j ∈ solution.vars →
        (∃ outer' ty', outer' < start ∧
          (store.solve id ty).lookup outer' = some ty' ∧ j ∈ ty'.typeVars) ∨
        (∃ outer' e', outer' < start ∧
          (store.solve id ty).lookupEff outer' = some e' ∧ j ∈ e'.typeVars) := by
      intro outer solution outerLt outerLookup jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolved; exact nomatch unsolved
      have newLookup : (store.solve id ty).lookup outer =
          some (solution.substVar id ty) := by
        rw [MStore.lookup_solve_of_ne store id outer ty outerNe]
        simp [outerLookup]
      have newSorted : (solution.substVar id ty).WellSorted (store.solve id ty) :=
        Ty.WellSorted.substVar (MStore.lookup_wellSorted (safe := safe) outerLookup) tySorted
      have newMember : j ∈ (solution.substVar id ty).vars :=
        Ty.mem_vars_substVar_of_mem_of_ne jMem different
      exact Or.inl ⟨outer, solution.substVar id ty, outerLt, newLookup,
        Ty.mem_typeVars_of_mem_vars newSorted sortJ newMember⟩
    have oldEff : ∀ {outer : Nat} {e : InfEff}, outer < start →
        store.lookupEff outer = some e → j ∈ e.vars →
        (∃ outer' ty', outer' < start ∧
          (store.solve id ty).lookup outer' = some ty' ∧ j ∈ ty'.typeVars) ∨
        (∃ outer' e', outer' < start ∧
          (store.solve id ty).lookupEff outer' = some e' ∧ j ∈ e'.typeVars) := by
      intro outer e outerLt outerLookup jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolvedEff; exact nomatch unsolvedEff
      have newLookup : (store.solve id ty).lookupEff outer =
          some (e.subst (substVarSubst id ty)) := by
        rw [MStore.lookupEff_solve_of_ne store id outer ty outerNe]
        simp [outerLookup]
      have newSorted : (e.subst (substVarSubst id ty)).WellSorted (store.solve id ty) :=
        Eff.WellSorted.substVar (MStore.lookupEff_wellSorted (safe := safe) outerLookup) tySorted
      have newMember : j ∈ (e.subst (substVarSubst id ty)).vars :=
        Eff.mem_vars_substVar_of_mem_of_ne jMem different
      exact Or.inr ⟨outer, e.subst (substVarSubst id ty), outerLt, newLookup,
        Eff.mem_typeVars_of_mem_vars newSorted sortJ newMember⟩
    have replaceType : ∀ {outer : Nat} {solution : InfTy}, outer < start →
        store.lookup outer = some solution → id ∈ solution.typeVars → j ∈ ty.vars →
        (∃ outer' ty', outer' < start ∧
          (store.solve id ty).lookup outer' = some ty' ∧ j ∈ ty'.typeVars) ∨
        (∃ outer' e', outer' < start ∧
          (store.solve id ty).lookupEff outer' = some e' ∧ j ∈ e'.typeVars) := by
      intro outer solution outerLt outerLookup idMem jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolved; exact nomatch unsolved
      have newLookup : (store.solve id ty).lookup outer =
          some (solution.substVar id ty) := by
        rw [MStore.lookup_solve_of_ne store id outer ty outerNe]
        simp [outerLookup]
      have newSorted : (solution.substVar id ty).WellSorted (store.solve id ty) :=
        Ty.WellSorted.substVar (MStore.lookup_wellSorted (safe := safe) outerLookup) tySorted
      have newMember : j ∈ (solution.substVar id ty).vars :=
        Ty.mem_vars_substVar_of_mem_typeVars_replacement idMem jMem
      exact Or.inl ⟨outer, solution.substVar id ty, outerLt, newLookup,
        Ty.mem_typeVars_of_mem_vars newSorted sortJ newMember⟩
    have replaceEff : ∀ {outer : Nat} {e : InfEff}, outer < start →
        store.lookupEff outer = some e → id ∈ e.typeVars → j ∈ ty.vars →
        (∃ outer' ty', outer' < start ∧
          (store.solve id ty).lookup outer' = some ty' ∧ j ∈ ty'.typeVars) ∨
        (∃ outer' e', outer' < start ∧
          (store.solve id ty).lookupEff outer' = some e' ∧ j ∈ e'.typeVars) := by
      intro outer e outerLt outerLookup idMem jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolvedEff; exact nomatch unsolvedEff
      have newLookup : (store.solve id ty).lookupEff outer =
          some (e.subst (substVarSubst id ty)) := by
        rw [MStore.lookupEff_solve_of_ne store id outer ty outerNe]
        simp [outerLookup]
      have newSorted : (e.subst (substVarSubst id ty)).WellSorted (store.solve id ty) :=
        Eff.WellSorted.substVar (MStore.lookupEff_wellSorted (safe := safe) outerLookup) tySorted
      have newMember : j ∈ (e.subst (substVarSubst id ty)).vars :=
        Eff.mem_vars_substVar_of_mem_typeVars_replacement idMem jMem
      exact Or.inr ⟨outer, e.subst (substVarSubst id ty), outerLt, newLookup,
        Eff.mem_typeVars_of_mem_vars newSorted sortJ newMember⟩
    by_cases jMem : j ∈ ty.vars
    · by_cases oldLevel : store.levelOf j ≤ level
      · rcases anchored.1 j hstart jLen oldLevel jLookupNone sortJOld with
          ⟨outer, solution, outerLt, outerLookup, jMemSolution⟩ |
          ⟨outer, e, outerLt, outerLookup, jMemSolution⟩
        · exact oldType outerLt outerLookup (Ty.mem_vars_of_mem_typeVars jMemSolution)
        · exact oldEff outerLt outerLookup (Eff.mem_vars_of_mem_typeVars jMemSolution)
      · have jLevelLe : min (store.levelOf j) (store.levelOf id) ≤ level := by
          simpa [jMem] using jLevel
        have idLevel : store.levelOf id ≤ level := by
          by_contra notLevel
          have minEq : min (store.levelOf j) (store.levelOf id) = store.levelOf j :=
            Nat.min_eq_left (by omega)
          rw [minEq] at jLevelLe
          omega
        by_cases idBelow : id < start
        · have tySorted' : ty.WellSorted (store.solve id ty) := Ty.WellSorted.solve tySorted
          exact Or.inl ⟨id, ty, idBelow, selfLookup,
            Ty.mem_typeVars_of_mem_vars tySorted' sortJ jMem⟩
        · rcases anchored.1 id (by omega) allocated idLevel unsolved sortId with
            ⟨outer, solution, outerLt, outerLookup, idMem⟩ |
            ⟨outer, e, outerLt, outerLookup, idMem⟩
          · exact replaceType outerLt outerLookup idMem jMem
          · exact replaceEff outerLt outerLookup idMem jMem
    · have oldLevel : store.levelOf j ≤ level := by simpa [jMem] using jLevel
      rcases anchored.1 j hstart jLen oldLevel jLookupNone sortJOld with
        ⟨outer, solution, outerLt, outerLookup, jMemSolution⟩ |
        ⟨outer, e, outerLt, outerLookup, jMemSolution⟩
      · exact oldType outerLt outerLookup (Ty.mem_vars_of_mem_typeVars jMemSolution)
      · exact oldEff outerLt outerLookup (Eff.mem_vars_of_mem_typeVars jMemSolution)
  · intro j hstart hjlen hlevel hlookup hsortj
    have different : j ≠ id := by
      intro same
      have h : store.sortOf j = some .effect := by
        rw [← MStore.sortOf_solve]; exact hsortj
      rw [same] at h
      rw [sortId] at h
      cases h
    have jLen : j < store.length := by
      rw [MStore.solve_length] at hjlen
      exact hjlen
    have jLookupNone : store.lookupEff j = none := by
      cases h : store.lookupEff j with
      | none => rfl
      | some value =>
          rw [MStore.lookupEff_solve_of_ne store id j ty different, h] at hlookup
          exact nomatch hlookup
    have jLevel : (store.solve id ty).levelOf j ≤ level := hlevel
    rw [MStore.levelOf_solve] at jLevel
    simp only [different, if_false] at jLevel
    have sortJ : (store.solve id ty).sortOf j = some .effect := hsortj
    have sortJOld : store.sortOf j = some .effect := by
      rw [← MStore.sortOf_solve]; exact hsortj
    have oldType : ∀ {outer : Nat} {solution : InfTy}, outer < start →
        store.lookup outer = some solution → j ∈ solution.vars →
        ∃ outer', (∃ ty', outer' < start ∧
          (store.solve id ty).lookup outer' = some ty' ∧ j ∈ ty'.effectVars) ∨
        (∃ e', outer' < start ∧
          (store.solve id ty).lookupEff outer' = some e' ∧ j ∈ e'.effectVars) := by
      intro outer solution outerLt outerLookup jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolved; exact nomatch unsolved
      have newLookup : (store.solve id ty).lookup outer =
          some (solution.substVar id ty) := by
        rw [MStore.lookup_solve_of_ne store id outer ty outerNe]
        simp [outerLookup]
      have newSorted : (solution.substVar id ty).WellSorted (store.solve id ty) :=
        Ty.WellSorted.substVar (MStore.lookup_wellSorted (safe := safe) outerLookup) tySorted
      have newMember : j ∈ (solution.substVar id ty).vars :=
        Ty.mem_vars_substVar_of_mem_of_ne jMem different
      exact ⟨outer, Or.inl ⟨solution.substVar id ty, outerLt, newLookup,
        Ty.mem_effectVars_of_mem_vars newSorted sortJ newMember⟩⟩
    have oldEff : ∀ {outer : Nat} {e : InfEff}, outer < start →
        store.lookupEff outer = some e → j ∈ e.vars →
        ∃ outer', (∃ ty', outer' < start ∧
          (store.solve id ty).lookup outer' = some ty' ∧ j ∈ ty'.effectVars) ∨
        (∃ e', outer' < start ∧
          (store.solve id ty).lookupEff outer' = some e' ∧ j ∈ e'.effectVars) := by
      intro outer e outerLt outerLookup jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolvedEff; exact nomatch unsolvedEff
      have newLookup : (store.solve id ty).lookupEff outer =
          some (e.subst (substVarSubst id ty)) := by
        rw [MStore.lookupEff_solve_of_ne store id outer ty outerNe]
        simp [outerLookup]
      have newSorted : (e.subst (substVarSubst id ty)).WellSorted (store.solve id ty) :=
        Eff.WellSorted.substVar (MStore.lookupEff_wellSorted (safe := safe) outerLookup) tySorted
      have newMember : j ∈ (e.subst (substVarSubst id ty)).vars :=
        Eff.mem_vars_substVar_of_mem_of_ne jMem different
      exact ⟨outer, Or.inr ⟨e.subst (substVarSubst id ty), outerLt, newLookup,
        Eff.mem_effectVars_of_mem_vars newSorted sortJ newMember⟩⟩
    have replaceType : ∀ {outer : Nat} {solution : InfTy}, outer < start →
        store.lookup outer = some solution → id ∈ solution.typeVars → j ∈ ty.vars →
        ∃ outer', (∃ ty', outer' < start ∧
          (store.solve id ty).lookup outer' = some ty' ∧ j ∈ ty'.effectVars) ∨
        (∃ e', outer' < start ∧
          (store.solve id ty).lookupEff outer' = some e' ∧ j ∈ e'.effectVars) := by
      intro outer solution outerLt outerLookup idMem jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolved; exact nomatch unsolved
      have newLookup : (store.solve id ty).lookup outer =
          some (solution.substVar id ty) := by
        rw [MStore.lookup_solve_of_ne store id outer ty outerNe]
        simp [outerLookup]
      have newSorted : (solution.substVar id ty).WellSorted (store.solve id ty) :=
        Ty.WellSorted.substVar (MStore.lookup_wellSorted (safe := safe) outerLookup) tySorted
      have newMember : j ∈ (solution.substVar id ty).vars :=
        Ty.mem_vars_substVar_of_mem_typeVars_replacement idMem jMem
      exact ⟨outer, Or.inl ⟨solution.substVar id ty, outerLt, newLookup,
        Ty.mem_effectVars_of_mem_vars newSorted sortJ newMember⟩⟩
    have replaceEff : ∀ {outer : Nat} {e : InfEff}, outer < start →
        store.lookupEff outer = some e → id ∈ e.typeVars → j ∈ ty.vars →
        ∃ outer', (∃ ty', outer' < start ∧
          (store.solve id ty).lookup outer' = some ty' ∧ j ∈ ty'.effectVars) ∨
        (∃ e', outer' < start ∧
          (store.solve id ty).lookupEff outer' = some e' ∧ j ∈ e'.effectVars) := by
      intro outer e outerLt outerLookup idMem jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolvedEff; exact nomatch unsolvedEff
      have newLookup : (store.solve id ty).lookupEff outer =
          some (e.subst (substVarSubst id ty)) := by
        rw [MStore.lookupEff_solve_of_ne store id outer ty outerNe]
        simp [outerLookup]
      have newSorted : (e.subst (substVarSubst id ty)).WellSorted (store.solve id ty) :=
        Eff.WellSorted.substVar (MStore.lookupEff_wellSorted (safe := safe) outerLookup) tySorted
      have newMember : j ∈ (e.subst (substVarSubst id ty)).vars :=
        Eff.mem_vars_substVar_of_mem_typeVars_replacement idMem jMem
      exact ⟨outer, Or.inr ⟨e.subst (substVarSubst id ty), outerLt, newLookup,
        Eff.mem_effectVars_of_mem_vars newSorted sortJ newMember⟩⟩
    by_cases jMem : j ∈ ty.vars
    · by_cases oldLevel : store.levelOf j ≤ level
      · obtain ⟨outer, htype | heff⟩ :=
          anchored.2 j hstart jLen oldLevel jLookupNone sortJOld
        · obtain ⟨ty', outerLt, outerLookup, jMemSolution⟩ := htype
          exact oldType outerLt outerLookup (Ty.mem_vars_of_mem_effectVars jMemSolution)
        · obtain ⟨e, outerLt, outerLookup, jMemSolution⟩ := heff
          exact oldEff outerLt outerLookup (Eff.mem_vars_of_mem_effectVars jMemSolution)
      · have jLevelLe : min (store.levelOf j) (store.levelOf id) ≤ level := by
          simpa [jMem] using jLevel
        have idLevel : store.levelOf id ≤ level := by
          by_contra notLevel
          have minEq : min (store.levelOf j) (store.levelOf id) = store.levelOf j :=
            Nat.min_eq_left (by omega)
          rw [minEq] at jLevelLe
          omega
        by_cases idBelow : id < start
        · have tySorted' : ty.WellSorted (store.solve id ty) := Ty.WellSorted.solve tySorted
          exact ⟨id, Or.inl ⟨ty, idBelow, selfLookup,
            Ty.mem_effectVars_of_mem_vars tySorted' sortJ jMem⟩⟩
        · rcases anchored.1 id (by omega) allocated idLevel unsolved sortId with
            ⟨outer, solution, outerLt, outerLookup, idMem⟩ |
            ⟨outer, e, outerLt, outerLookup, idMem⟩
          · exact replaceType outerLt outerLookup idMem jMem
          · exact replaceEff outerLt outerLookup idMem jMem
    · have oldLevel : store.levelOf j ≤ level := by simpa [jMem] using jLevel
      obtain ⟨outer, htype | heff⟩ :=
        anchored.2 j hstart jLen oldLevel jLookupNone sortJOld
      · obtain ⟨ty', outerLt, outerLookup, jMemSolution⟩ := htype
        exact oldType outerLt outerLookup (Ty.mem_vars_of_mem_effectVars jMemSolution)
      · obtain ⟨e, outerLt, outerLookup, jMemSolution⟩ := heff
        exact oldEff outerLt outerLookup (Eff.mem_vars_of_mem_effectVars jMemSolution)

/-- Solving an effect metavariable preserves anchoring. -/
private theorem MStore.solve_anchored_of_canBindEff
    {store : MStore} {id : Nat} {effect : InfEff} {start level : Nat}
    (anchored : store.Anchored start level) (safe : store.Safe)
    (effectSorted : effect.WellSorted store) (guard : store.canBindEff id effect = true) :
    (store.solveEff id effect).Anchored start level := by
  obtain ⟨entry, hentry, hsort, hsolNone, hocc, hwf⟩ := MStore.canBindEff_iff.mp guard
  have sortId : store.sortOf id = some .effect := MStore.sortOf_eq_effect_of_canBindEff guard
  have allocated : id < store.length := MStore.lt_of_getElem?_loc hentry
  have unsolved : store.lookup id = none := by simp [MStore.lookup, hentry, hsolNone]
  have unsolvedEff : store.lookupEff id = none := by
    simp [MStore.lookupEff, hentry, hsolNone]
  have selfLookup : (store.solveEff id effect).lookupEff id = some effect :=
    MStore.lookupEff_solveEff_self store id effect hentry
  constructor
  · intro j hstart hjlen hlevel hlookup hsortj
    have different : j ≠ id := by
      intro same
      have h : store.sortOf j = some .type := by
        rw [← MStore.sortOf_solveEff]; exact hsortj
      rw [same] at h
      rw [sortId] at h
      cases h
    have jLen : j < store.length := by
      rw [MStore.solveEff_length] at hjlen
      exact hjlen
    have jLookupNone : store.lookup j = none := by
      cases h : store.lookup j with
      | none => rfl
      | some value =>
          rw [MStore.lookup_solveEff_of_ne store id j effect different, h] at hlookup
          exact nomatch hlookup
    have jLevel : (store.solveEff id effect).levelOf j ≤ level := hlevel
    rw [MStore.levelOf_solveEff] at jLevel
    simp only [different, if_false] at jLevel
    have sortJ : (store.solveEff id effect).sortOf j = some .type := hsortj
    have sortJOld : store.sortOf j = some .type := by
      rw [← MStore.sortOf_solveEff]; exact hsortj
    have oldType : ∀ {outer : Nat} {solution : InfTy}, outer < start →
        store.lookup outer = some solution → j ∈ solution.vars →
        (∃ outer' ty', outer' < start ∧
          (store.solveEff id effect).lookup outer' = some ty' ∧ j ∈ ty'.typeVars) ∨
        (∃ outer' e', outer' < start ∧
          (store.solveEff id effect).lookupEff outer' = some e' ∧ j ∈ e'.typeVars) := by
      intro outer solution outerLt outerLookup jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolved; exact nomatch unsolved
      have newLookup : (store.solveEff id effect).lookup outer =
          some (solution.substEffVar id effect) := by
        rw [MStore.lookup_solveEff_of_ne store id outer effect outerNe]
        simp [outerLookup]
      have newSorted : (solution.substEffVar id effect).WellSorted (store.solveEff id effect) :=
        Ty.WellSorted.substEffVar (MStore.lookup_wellSorted (safe := safe) outerLookup) effectSorted
      have newMember : j ∈ (solution.substEffVar id effect).vars :=
        Ty.mem_vars_substEffVar_of_mem_of_ne jMem different
      exact Or.inl ⟨outer, solution.substEffVar id effect, outerLt, newLookup,
        Ty.mem_typeVars_of_mem_vars newSorted sortJ newMember⟩
    have oldEff : ∀ {outer : Nat} {e : InfEff}, outer < start →
        store.lookupEff outer = some e → j ∈ e.vars →
        (∃ outer' ty', outer' < start ∧
          (store.solveEff id effect).lookup outer' = some ty' ∧ j ∈ ty'.typeVars) ∨
        (∃ outer' e', outer' < start ∧
          (store.solveEff id effect).lookupEff outer' = some e' ∧ j ∈ e'.typeVars) := by
      intro outer e outerLt outerLookup jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolvedEff; exact nomatch unsolvedEff
      have newLookup : (store.solveEff id effect).lookupEff outer =
          some (e.subst (substEffVarSubst id effect)) := by
        rw [MStore.lookupEff_solveEff_of_ne store id outer effect outerNe]
        simp [outerLookup]
      have newSorted : (e.subst (substEffVarSubst id effect)).WellSorted
          (store.solveEff id effect) :=
        Eff.WellSorted.substEffVar (MStore.lookupEff_wellSorted (safe := safe) outerLookup) effectSorted
      have newMember : j ∈ (e.subst (substEffVarSubst id effect)).vars :=
        Eff.mem_vars_substEffVar_of_mem_of_ne jMem different
      exact Or.inr ⟨outer, e.subst (substEffVarSubst id effect), outerLt, newLookup,
        Eff.mem_typeVars_of_mem_vars newSorted sortJ newMember⟩
    have replaceType : ∀ {outer : Nat} {solution : InfTy}, outer < start →
        store.lookup outer = some solution → id ∈ solution.effectVars → j ∈ effect.vars →
        (∃ outer' ty', outer' < start ∧
          (store.solveEff id effect).lookup outer' = some ty' ∧ j ∈ ty'.typeVars) ∨
        (∃ outer' e', outer' < start ∧
          (store.solveEff id effect).lookupEff outer' = some e' ∧ j ∈ e'.typeVars) := by
      intro outer solution outerLt outerLookup idMem jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolved; exact nomatch unsolved
      have newLookup : (store.solveEff id effect).lookup outer =
          some (solution.substEffVar id effect) := by
        rw [MStore.lookup_solveEff_of_ne store id outer effect outerNe]
        simp [outerLookup]
      have newSorted : (solution.substEffVar id effect).WellSorted (store.solveEff id effect) :=
        Ty.WellSorted.substEffVar (MStore.lookup_wellSorted (safe := safe) outerLookup) effectSorted
      have newMember : j ∈ (solution.substEffVar id effect).vars :=
        Ty.mem_vars_substEffVar_of_mem_effectVars_replacement idMem jMem
      exact Or.inl ⟨outer, solution.substEffVar id effect, outerLt, newLookup,
        Ty.mem_typeVars_of_mem_vars newSorted sortJ newMember⟩
    have replaceEff : ∀ {outer : Nat} {e : InfEff}, outer < start →
        store.lookupEff outer = some e → id ∈ e.effectVars → j ∈ effect.vars →
        (∃ outer' ty', outer' < start ∧
          (store.solveEff id effect).lookup outer' = some ty' ∧ j ∈ ty'.typeVars) ∨
        (∃ outer' e', outer' < start ∧
          (store.solveEff id effect).lookupEff outer' = some e' ∧ j ∈ e'.typeVars) := by
      intro outer e outerLt outerLookup idMem jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolvedEff; exact nomatch unsolvedEff
      have newLookup : (store.solveEff id effect).lookupEff outer =
          some (e.subst (substEffVarSubst id effect)) := by
        rw [MStore.lookupEff_solveEff_of_ne store id outer effect outerNe]
        simp [outerLookup]
      have newSorted : (e.subst (substEffVarSubst id effect)).WellSorted
          (store.solveEff id effect) :=
        Eff.WellSorted.substEffVar (MStore.lookupEff_wellSorted (safe := safe) outerLookup) effectSorted
      have newMember : j ∈ (e.subst (substEffVarSubst id effect)).vars :=
        Eff.mem_vars_substEffVar_of_mem_effectVars_replacement idMem jMem
      exact Or.inr ⟨outer, e.subst (substEffVarSubst id effect), outerLt, newLookup,
        Eff.mem_typeVars_of_mem_vars newSorted sortJ newMember⟩
    by_cases jMem : j ∈ effect.vars
    · by_cases oldLevel : store.levelOf j ≤ level
      · rcases anchored.1 j hstart jLen oldLevel jLookupNone sortJOld with
          ⟨outer, solution, outerLt, outerLookup, jMemSolution⟩ |
          ⟨outer, e, outerLt, outerLookup, jMemSolution⟩
        · exact oldType outerLt outerLookup (Ty.mem_vars_of_mem_typeVars jMemSolution)
        · exact oldEff outerLt outerLookup (Eff.mem_vars_of_mem_typeVars jMemSolution)
      · have jLevelLe : min (store.levelOf j) (store.levelOf id) ≤ level := by
          simpa [jMem] using jLevel
        have idLevel : store.levelOf id ≤ level := by
          by_contra notLevel
          have minEq : min (store.levelOf j) (store.levelOf id) = store.levelOf j :=
            Nat.min_eq_left (by omega)
          rw [minEq] at jLevelLe
          omega
        by_cases idBelow : id < start
        · have effectSorted' : effect.WellSorted (store.solveEff id effect) :=
            Eff.WellSorted.solveEff effectSorted
          exact Or.inr ⟨id, effect, idBelow, selfLookup,
            Eff.mem_typeVars_of_mem_vars effectSorted' sortJ jMem⟩
        · obtain ⟨outer, htype | heff⟩ :=
            anchored.2 id (by omega) allocated idLevel unsolvedEff sortId
          · obtain ⟨solution, outerLt, outerLookup, idMem⟩ := htype
            exact replaceType outerLt outerLookup idMem jMem
          · obtain ⟨e, outerLt, outerLookup, idMem⟩ := heff
            exact replaceEff outerLt outerLookup idMem jMem
    · have oldLevel : store.levelOf j ≤ level := by simpa [jMem] using jLevel
      rcases anchored.1 j hstart jLen oldLevel jLookupNone sortJOld with
        ⟨outer, solution, outerLt, outerLookup, jMemSolution⟩ |
        ⟨outer, e, outerLt, outerLookup, jMemSolution⟩
      · exact oldType outerLt outerLookup (Ty.mem_vars_of_mem_typeVars jMemSolution)
      · exact oldEff outerLt outerLookup (Eff.mem_vars_of_mem_typeVars jMemSolution)
  · intro j hstart hjlen hlevel hlookup hsortj
    have different : j ≠ id := by
      intro same
      rw [same] at hlookup
      rw [MStore.lookupEff_solveEff_self store id effect hentry] at hlookup
      exact nomatch hlookup
    have jLen : j < store.length := by
      rw [MStore.solveEff_length] at hjlen
      exact hjlen
    have jLookupNone : store.lookupEff j = none := by
      cases h : store.lookupEff j with
      | none => rfl
      | some value =>
          rw [MStore.lookupEff_solveEff_of_ne store id j effect different, h] at hlookup
          exact nomatch hlookup
    have jLevel : (store.solveEff id effect).levelOf j ≤ level := hlevel
    rw [MStore.levelOf_solveEff] at jLevel
    simp only [different, if_false] at jLevel
    have sortJ : (store.solveEff id effect).sortOf j = some .effect := hsortj
    have sortJOld : store.sortOf j = some .effect := by
      rw [← MStore.sortOf_solveEff]; exact hsortj
    have oldType : ∀ {outer : Nat} {solution : InfTy}, outer < start →
        store.lookup outer = some solution → j ∈ solution.vars →
        ∃ outer', (∃ ty', outer' < start ∧
          (store.solveEff id effect).lookup outer' = some ty' ∧ j ∈ ty'.effectVars) ∨
        (∃ e', outer' < start ∧
          (store.solveEff id effect).lookupEff outer' = some e' ∧ j ∈ e'.effectVars) := by
      intro outer solution outerLt outerLookup jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolved; exact nomatch unsolved
      have newLookup : (store.solveEff id effect).lookup outer =
          some (solution.substEffVar id effect) := by
        rw [MStore.lookup_solveEff_of_ne store id outer effect outerNe]
        simp [outerLookup]
      have newSorted : (solution.substEffVar id effect).WellSorted (store.solveEff id effect) :=
        Ty.WellSorted.substEffVar (MStore.lookup_wellSorted (safe := safe) outerLookup) effectSorted
      have newMember : j ∈ (solution.substEffVar id effect).vars :=
        Ty.mem_vars_substEffVar_of_mem_of_ne jMem different
      exact ⟨outer, Or.inl ⟨solution.substEffVar id effect, outerLt, newLookup,
        Ty.mem_effectVars_of_mem_vars newSorted sortJ newMember⟩⟩
    have oldEff : ∀ {outer : Nat} {e : InfEff}, outer < start →
        store.lookupEff outer = some e → j ∈ e.vars →
        ∃ outer', (∃ ty', outer' < start ∧
          (store.solveEff id effect).lookup outer' = some ty' ∧ j ∈ ty'.effectVars) ∨
        (∃ e', outer' < start ∧
          (store.solveEff id effect).lookupEff outer' = some e' ∧ j ∈ e'.effectVars) := by
      intro outer e outerLt outerLookup jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolvedEff; exact nomatch unsolvedEff
      have newLookup : (store.solveEff id effect).lookupEff outer =
          some (e.subst (substEffVarSubst id effect)) := by
        rw [MStore.lookupEff_solveEff_of_ne store id outer effect outerNe]
        simp [outerLookup]
      have newSorted : (e.subst (substEffVarSubst id effect)).WellSorted
          (store.solveEff id effect) :=
        Eff.WellSorted.substEffVar (MStore.lookupEff_wellSorted (safe := safe) outerLookup) effectSorted
      have newMember : j ∈ (e.subst (substEffVarSubst id effect)).vars :=
        Eff.mem_vars_substEffVar_of_mem_of_ne jMem different
      exact ⟨outer, Or.inr ⟨e.subst (substEffVarSubst id effect), outerLt, newLookup,
        Eff.mem_effectVars_of_mem_vars newSorted sortJ newMember⟩⟩
    have replaceType : ∀ {outer : Nat} {solution : InfTy}, outer < start →
        store.lookup outer = some solution → id ∈ solution.effectVars → j ∈ effect.vars →
        ∃ outer', (∃ ty', outer' < start ∧
          (store.solveEff id effect).lookup outer' = some ty' ∧ j ∈ ty'.effectVars) ∨
        (∃ e', outer' < start ∧
          (store.solveEff id effect).lookupEff outer' = some e' ∧ j ∈ e'.effectVars) := by
      intro outer solution outerLt outerLookup idMem jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolved; exact nomatch unsolved
      have newLookup : (store.solveEff id effect).lookup outer =
          some (solution.substEffVar id effect) := by
        rw [MStore.lookup_solveEff_of_ne store id outer effect outerNe]
        simp [outerLookup]
      have newSorted : (solution.substEffVar id effect).WellSorted (store.solveEff id effect) :=
        Ty.WellSorted.substEffVar (MStore.lookup_wellSorted (safe := safe) outerLookup) effectSorted
      have newMember : j ∈ (solution.substEffVar id effect).vars :=
        Ty.mem_vars_substEffVar_of_mem_effectVars_replacement idMem jMem
      exact ⟨outer, Or.inl ⟨solution.substEffVar id effect, outerLt, newLookup,
        Ty.mem_effectVars_of_mem_vars newSorted sortJ newMember⟩⟩
    have replaceEff : ∀ {outer : Nat} {e : InfEff}, outer < start →
        store.lookupEff outer = some e → id ∈ e.effectVars → j ∈ effect.vars →
        ∃ outer', (∃ ty', outer' < start ∧
          (store.solveEff id effect).lookup outer' = some ty' ∧ j ∈ ty'.effectVars) ∨
        (∃ e', outer' < start ∧
          (store.solveEff id effect).lookupEff outer' = some e' ∧ j ∈ e'.effectVars) := by
      intro outer e outerLt outerLookup idMem jMem
      have outerNe : outer ≠ id := by
        intro same; subst outer; rw [outerLookup] at unsolvedEff; exact nomatch unsolvedEff
      have newLookup : (store.solveEff id effect).lookupEff outer =
          some (e.subst (substEffVarSubst id effect)) := by
        rw [MStore.lookupEff_solveEff_of_ne store id outer effect outerNe]
        simp [outerLookup]
      have newSorted : (e.subst (substEffVarSubst id effect)).WellSorted
          (store.solveEff id effect) :=
        Eff.WellSorted.substEffVar (MStore.lookupEff_wellSorted (safe := safe) outerLookup) effectSorted
      have newMember : j ∈ (e.subst (substEffVarSubst id effect)).vars :=
        Eff.mem_vars_substEffVar_of_mem_effectVars_replacement idMem jMem
      exact ⟨outer, Or.inr ⟨e.subst (substEffVarSubst id effect), outerLt, newLookup,
        Eff.mem_effectVars_of_mem_vars newSorted sortJ newMember⟩⟩
    by_cases jMem : j ∈ effect.vars
    · by_cases oldLevel : store.levelOf j ≤ level
      · obtain ⟨outer, htype | heff⟩ :=
          anchored.2 j hstart jLen oldLevel jLookupNone sortJOld
        · obtain ⟨ty', outerLt, outerLookup, jMemSolution⟩ := htype
          exact oldType outerLt outerLookup (Ty.mem_vars_of_mem_effectVars jMemSolution)
        · obtain ⟨e, outerLt, outerLookup, jMemSolution⟩ := heff
          exact oldEff outerLt outerLookup (Eff.mem_vars_of_mem_effectVars jMemSolution)
      · have jLevelLe : min (store.levelOf j) (store.levelOf id) ≤ level := by
          simpa [jMem] using jLevel
        have idLevel : store.levelOf id ≤ level := by
          by_contra notLevel
          have minEq : min (store.levelOf j) (store.levelOf id) = store.levelOf j :=
            Nat.min_eq_left (by omega)
          rw [minEq] at jLevelLe
          omega
        by_cases idBelow : id < start
        · have effectSorted' : effect.WellSorted (store.solveEff id effect) :=
            Eff.WellSorted.solveEff effectSorted
          exact ⟨id, Or.inr ⟨effect, idBelow, selfLookup,
            Eff.mem_effectVars_of_mem_vars effectSorted' sortJ jMem⟩⟩
        · obtain ⟨outer, htype | heff⟩ :=
            anchored.2 id (by omega) allocated idLevel unsolvedEff sortId
          · obtain ⟨solution, outerLt, outerLookup, idMem⟩ := htype
            exact replaceType outerLt outerLookup idMem jMem
          · obtain ⟨e, outerLt, outerLookup, idMem⟩ := heff
            exact replaceEff outerLt outerLookup idMem jMem
    · have oldLevel : store.levelOf j ≤ level := by simpa [jMem] using jLevel
      obtain ⟨outer, htype | heff⟩ :=
        anchored.2 j hstart jLen oldLevel jLookupNone sortJOld
      · obtain ⟨ty', outerLt, outerLookup, jMemSolution⟩ := htype
        exact oldType outerLt outerLookup (Ty.mem_vars_of_mem_effectVars jMemSolution)
      · obtain ⟨e, outerLt, outerLookup, jMemSolution⟩ := heff
        exact oldEff outerLt outerLookup (Eff.mem_vars_of_mem_effectVars jMemSolution)

private theorem unifyPhase_finished_anchored {store result : MStore} {fuel : Nat}
    {constraints : List Constraint} {start level : Nat}
    (anchored : store.Anchored start level) (safe : store.Safe)
    (sorted : ConstraintsWellSorted store constraints)
    (run : unifyPhase store fuel constraints = .finished result) :
    result.Anchored start level := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil =>
          simp only [unifyPhase, UnifyPhase.finished.injEq] at run
          subst run
          exact anchored
      | cons constraint rest => simp [unifyPhase] at run
  | succ fuel ih =>
      cases constraints with
      | nil =>
          simp only [unifyPhase, UnifyPhase.finished.injEq] at run
          subst run
          exact anchored
      | cons constraint rest =>
          cases constraint with
          | type left right =>
              rw [unifyPhase_cons_type_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                exact ih sorted.2 run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact ih (ConstraintsWellSorted.type_arrow_forward sorted) run)
                  | (exact ih (ConstraintsWellSorted.type_app_forward sorted) run)
                  | (split at run <;> first
                      | (exact ih (ConstraintsWellSorted.type_arrow_forward sorted) run)
                      | (cases run))
                  | (cases run)
          | effect left right =>
              rw [unifyPhase_cons_effect_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                exact ih sorted.2 run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact ih (ConstraintsWellSorted.effect_reads_forward sorted) run)
                  | (split at run <;> first
                      | (exact ih (ConstraintsWellSorted.effect_reads_forward sorted) run)
                      | (cases run))
                  | (cases run)

private theorem unifyPhase_bound_anchored {store result : MStore} {fuel : Nat}
    {constraints rest : List Constraint} {start level : Nat}
    (anchored : store.Anchored start level) (safe : store.Safe)
    (sorted : ConstraintsWellSorted store constraints)
    (run : unifyPhase store fuel constraints = .bound result rest) :
    result.Anchored start level := by
  induction fuel generalizing constraints with
  | zero =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest => simp [unifyPhase] at run
  | succ fuel ih =>
      cases constraints with
      | nil => simp [unifyPhase] at run
      | cons constraint rest =>
          cases constraint with
          | type left right =>
              rw [unifyPhase_cons_type_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                exact ih sorted.2 run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact ih (ConstraintsWellSorted.type_arrow_forward sorted) run)
                  | (exact ih (ConstraintsWellSorted.type_app_forward sorted) run)
                  | (obtain ⟨guard, resultEq, _⟩ := bound_guard_data_type run
                     subst resultEq
                     exact MStore.solve_anchored_of_canBind anchored safe sorted.1.2 guard)
                  | (obtain ⟨guard, resultEq, _⟩ := bound_guard_data_type run
                     subst resultEq
                     exact MStore.solve_anchored_of_canBind anchored safe sorted.1.1 guard)
                  | (split at run <;> first
                      | (exact ih (ConstraintsWellSorted.type_arrow_forward sorted) run)
                      | (cases run))
                  | (cases run)
          | effect left right =>
              rw [unifyPhase_cons_effect_eq] at run
              by_cases equal : left = right
              · rw [if_pos equal] at run
                exact ih sorted.2 run
              · rw [if_neg equal] at run
                cases left <;> cases right <;> simp only [] at run
                all_goals first
                  | (exact ih (ConstraintsWellSorted.effect_reads_forward sorted) run)
                  | (obtain ⟨guard, resultEq, _⟩ := bound_guard_data_eff run
                     subst resultEq
                     exact MStore.solve_anchored_of_canBindEff anchored safe sorted.1.2 guard)
                  | (obtain ⟨guard, resultEq, _⟩ := bound_guard_data_eff run
                     subst resultEq
                     exact MStore.solve_anchored_of_canBindEff anchored safe sorted.1.1 guard)
                  | (split at run <;> first
                      | (exact ih (ConstraintsWellSorted.effect_reads_forward sorted) run)
                      | (cases run))
                  | (cases run)

private theorem unifyLoop_anchored {fuel : Nat} {store result : MStore}
    {constraints : List Constraint} {start level : Nat}
    (anchored : store.Anchored start level) (safe : store.Safe)
    (allocated : ConstraintsAllocated store constraints)
    (resolved : ConstraintsResolved store constraints)
    (sorted : ConstraintsWellSorted store constraints)
    (run : unifyLoop fuel store constraints = .ok result) :
    result.Anchored start level :=
  unifyLoop_induction
    (P := fun store constraints result =>
      store.Anchored start level → store.Safe →
        ConstraintsAllocated store constraints → ConstraintsResolved store constraints →
        ConstraintsWellSorted store constraints → result.Anchored start level)
    (finished := fun finishedRun h hsafe _ _ hsorted =>
      unifyPhase_finished_anchored h hsafe hsorted finishedRun)
    (bound := fun boundRun ih h hsafe halloc hres hsorted =>
      let hsafe' := unifyPhase_bound_safe hsafe halloc hres hsorted boundRun
      ih (unifyPhase_bound_anchored h hsafe hsorted boundRun)
        hsafe'.1 hsafe'.2.1 hsafe'.2.2.1 hsafe'.2.2.2)
    run anchored safe allocated resolved sorted

/-- Unification preserves anchoring. -/
theorem MStore.unify_anchored {store result : MStore} {left right : InfTy}
    {start level : Nat} (anchored : store.Anchored start level)
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (run : store.unify left right = .ok result) :
    result.Anchored start level := by
  change unifyLoop (store.unsolved + 1) store
    [.type (store.apply left) (store.apply right)] = .ok result at run
  refine unifyLoop_anchored anchored safe ?_ ?_ ?_ run
  · exact ⟨⟨MStore.apply_allocated safe leftAllocated,
      MStore.apply_allocated safe rightAllocated⟩, trivial⟩
  · exact ⟨⟨MStore.apply_idem (MStore.safe_normalized safe) left,
      MStore.apply_idem (MStore.safe_normalized safe) right⟩, trivial⟩
  · exact ⟨⟨MStore.apply_wellSorted safe leftSorted,
      MStore.apply_wellSorted safe rightSorted⟩, trivial⟩

/-- Effect unification preserves anchoring. -/
theorem MStore.unifyEff_anchored {store result : MStore} {left right : InfEff}
    {start level : Nat} (anchored : store.Anchored start level)
    (safe : store.Safe) (leftAllocated : left.Allocated store)
    (rightAllocated : right.Allocated store)
    (leftSorted : left.WellSorted store) (rightSorted : right.WellSorted store)
    (run : store.unifyEff left right = .ok result) :
    result.Anchored start level := by
  change unifyLoop (store.unsolved + 1) store
    [.effect (store.applyEff left) (store.applyEff right)] = .ok result at run
  refine unifyLoop_anchored anchored safe ?_ ?_ ?_ run
  · exact ⟨⟨MStore.applyEff_allocated safe leftAllocated,
      MStore.applyEff_allocated safe rightAllocated⟩, trivial⟩
  · exact ⟨⟨MStore.applyEff_idem (MStore.safe_normalized safe) left,
      MStore.applyEff_idem (MStore.safe_normalized safe) right⟩, trivial⟩
  · exact ⟨⟨MStore.applyEff_wellSorted safe leftSorted,
      MStore.applyEff_wellSorted safe rightSorted⟩, trivial⟩

end EPL
