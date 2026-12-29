import EPL.Spec.Infer
import EPL.Spec.Contested
import EPL.Spec.Least

/-!
# The end of inference

`inferIn` runs `inferAt`, decides the calls that are left, checks what had to
wait until the types were solved, and gives what nothing constrains its
default: `pure` and `borrow`. This file proves that the result is the
program's least typing (`inferIn_ok`), and that a rejection is right: there is
no least typing, or something really is ambiguous (`inferIn_error`).

**Proof outline.** Let `store` be the store once the calls are decided. The
*default valuation* gives unsolved type metavariables `Int`, effects `pure`
and modes `borrow`, and solves the rest. If the checks pass, it makes
everything pending right (what has been decided is right under every model,
and the rest is what the checks look at), so by `InferPost.sound` the program
has the typing it realizes. If every recorded type is determined, that is the
result; and it is the least typing, since any other is, by
`InferPost.principal`, realized by a model of the same store, which can only
have raised the defaults. If a recorded type is not determined, `Char` for one
of its metavariables gives a second typing, and no typing is below both.
-/

namespace EPL

/-! ## Defaults -/

/-- The effect defaults for the metavariables below `n`. -/
private def effectDefaults (store : MStore) (n : Nat) : Ty.Subst Nat Nat :=
  .ofVars .var (fun v => if v < n ∧ store.Open .effect v then .pure else .var v) .var

/-- The mode defaults for the metavariables below `n`. -/
private def modeDefaults (store : MStore) (n : Nat) : Ty.Subst Nat Nat :=
  .ofVars .var .var (fun v => if v < n ∧ store.Open .mode v then .borrow else .var v)

/-- The entry of `?j` once the metavariables of sort `sort` below `n` have been
given `value`, which `σ` substitutes into the older solutions. -/
private def defaultEntry (sort : MSort) (value : MSolution) (σ : Ty.Subst Nat Nat) (n j : Nat)
    (entry : MEntry) : MEntry :=
  { entry with
    solution := match entry.solution with
      | none => if j < n ∧ entry.sort = sort then some value else none
      | some x => some (x.subst σ) }

private theorem MSolution.subst_id' (x : MSolution) : x.subst Ty.Subst.id = x := by
  cases x <;> simp [MSolution.subst, Ty.subst_id, Ty.Eff.subst_id, Ty.Mode.subst_id]

private theorem MSolution.subst_comp (x : MSolution) (σ τ : Ty.Subst Nat Nat) :
    (x.subst σ).subst τ = x.subst (σ.comp τ) := by
  cases x <;> simp [MSolution.subst, Ty.subst_subst, Ty.Eff.subst_subst, Ty.Mode.subst_subst]

private theorem default_fold (store : MStore) (sort : MSort) (value : MSolution)
    (σ : Nat → Ty.Subst Nat Nat) (step : MStore → Nat → MStore) (one : Nat → Ty.Subst Nat Nat)
    (zero : σ 0 = Ty.Subst.id)
    (ground : ∀ n, value.subst (one n) = value)
    (skip : ∀ n, ¬ store.Open sort n → σ (n + 1) = σ n)
    (comp : ∀ n, store.Open sort n → (σ n).comp (one n) = σ (n + 1))
    (stepSkip : ∀ (s : MStore) n, (s[n]?).map (fun e => (e.sort, e.solution)) ≠ some (sort, none) →
      step s n = s)
    (stepSolve : ∀ (s : MStore) n, s.Open sort n → ∀ j,
      (step s n)[j]? = (s[j]?).map (fun e =>
        if j = n then { e with solution := some value }
        else { e with solution := e.solution.map (·.subst (one n)) })) :
    ∀ n j, ((List.range n).foldl step store)[j]? =
      (store[j]?).map (defaultEntry sort value (σ n) n j) := by
  intro n
  induction n with
  | zero =>
      intro j
      simp only [List.range_zero, List.foldl_nil, zero]
      cases store[j]? with
      | none => rfl
      | some e =>
          obtain ⟨s, level, solution⟩ := e
          cases solution <;> simp [defaultEntry, MSolution.subst_id']
  | succ n ih =>
      intro j
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases isOpen : store.Open sort n
      · obtain ⟨level, entry⟩ := isOpen.entry
        have here : ((List.range n).foldl step store).Open sort n := by
          simp [MStore.Open, ih n, entry, defaultEntry]
        rw [stepSolve _ _ here, ih j]
        by_cases same : j = n
        · subst same
          simp [entry, defaultEntry]
        · have below : (j < n + 1) = (j < n) := by
            apply propext; omega
          cases store[j]? with
          | none => rfl
          | some e =>
              obtain ⟨s, level', solution⟩ := e
              cases solution with
              | none =>
                  by_cases c : j < n ∧ s = sort <;>
                    simp [defaultEntry, same, below, c, ground]
              | some x =>
                  simp [defaultEntry, same, MSolution.subst_comp, comp n isOpen]
      · have here : (((List.range n).foldl step store)[n]?).map (fun e => (e.sort, e.solution)) ≠
            some (sort, none) := by
          rw [ih n]
          intro bad
          apply isOpen
          unfold MStore.Open
          cases h : store[n]? with
          | none => simp [h] at bad
          | some e =>
              obtain ⟨s, level', solution⟩ := e
              cases solution with
              | none => simpa [h, defaultEntry] using bad
              | some x => simp [h, defaultEntry] at bad
        rw [stepSkip _ _ here, ih j, skip n isOpen]
        cases h : store[j]? with
        | none => rfl
        | some e =>
            obtain ⟨s, level', solution⟩ := e
            cases solution with
            | some x => rfl
            | none =>
                have : (j < n + 1 ∧ s = sort) ↔ (j < n ∧ s = sort) := by
                  constructor
                  · rintro ⟨lt, rfl⟩
                    refine ⟨?_, rfl⟩
                    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
                    · exact lt
                    · exact absurd (by simp [MStore.Open, h]) isOpen
                  · rintro ⟨lt, eq⟩
                    exact ⟨by omega, eq⟩
                simp only [Option.map_some, defaultEntry, this]

private theorem solveWith_ground (s : MStore) (n : Nat) (value : MSolution)
    (σ : Ty.Subst Nat Nat) (j : Nat) :
    (s.solveWith n value σ [])[j]? = (s[j]?).map (fun e =>
      if j = n then { e with solution := some value }
      else { e with solution := e.solution.map (·.subst σ) }) := by
  simp only [MStore.solveWith, List.getElem?_mapIdx, List.not_mem_nil, if_false]

private theorem defaultEffects_getElem? (store : MStore) (j : Nat) :
    store.defaultEffects[j]? = (store[j]?).map
      (defaultEntry .effect (.effect .pure) (effectDefaults store store.length)
        store.length j) := by
  refine default_fold store .effect (.effect .pure) (effectDefaults store) _
    (fun n => substEffVarSubst n .pure) ?_ (fun _ => rfl) ?_ ?_ ?_ ?_ store.length j
  · simp [effectDefaults, Ty.Subst.ofVars, Ty.Subst.id]
  · intro n notOpen
    have : (fun v => if v < n + 1 ∧ store.Open .effect v then (.pure : InfEff) else .var v) =
        fun v => if v < n ∧ store.Open .effect v then .pure else .var v := by
      funext v
      have : (v < n + 1 ∧ store.Open .effect v) ↔ (v < n ∧ store.Open .effect v) := by
        constructor
        · rintro ⟨lt, o⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
          · exact ⟨lt, o⟩
          · exact absurd o notOpen
        · rintro ⟨lt, o⟩; exact ⟨by omega, o⟩
      simp only [this]
    simp only [effectDefaults, this]
  · intro n isOpen
    have : (fun v => (if v < n ∧ store.Open .effect v then (.pure : InfEff) else .var v).subst
          (substEffVarSubst n .pure)) =
        fun v => if v < n + 1 ∧ store.Open .effect v then .pure else .var v := by
      funext v
      by_cases c : v < n ∧ store.Open .effect v
      · have c' : v < n + 1 ∧ store.Open .effect v := ⟨by omega, c.2⟩
        rw [if_pos c, if_pos c']; rfl
      · rw [if_neg c]
        by_cases same : v = n
        · subst same
          rw [if_pos ⟨by omega, isOpen⟩]
          simp [Eff.subst, substEffVarSubst, Ty.Subst.ofVars]
        · have c' : ¬ (v < n + 1 ∧ store.Open .effect v) := fun h =>
            c ⟨by have := h.1; omega, h.2⟩
          rw [if_neg c']
          simp [Eff.subst, substEffVarSubst, Ty.Subst.ofVars, same]
    show Ty.Subst.comp _ _ = _
    unfold effectDefaults
    rw [← this]
    rfl
  · intro s n notOpen
    dsimp only
    split
    · rename_i h
      exact absurd (by simp [h]) notOpen
    · rfl
  · intro s n isOpen j
    obtain ⟨level, entry⟩ := isOpen.entry
    dsimp only
    rw [entry]
    exact solveWith_ground s n _ _ j

private theorem defaultModes_getElem? (store : MStore) (j : Nat) :
    store.defaultModes[j]? = (store[j]?).map
      (defaultEntry .mode (.mode .borrow) (modeDefaults store store.length) store.length j) := by
  refine default_fold store .mode (.mode .borrow) (modeDefaults store) _
    (fun n => substModeVarSubst n .borrow) ?_ (fun _ => rfl) ?_ ?_ ?_ ?_ store.length j
  · simp [modeDefaults, Ty.Subst.ofVars, Ty.Subst.id]
  · intro n notOpen
    have : (fun v => if v < n + 1 ∧ store.Open .mode v then (.borrow : InfMode) else .var v) =
        fun v => if v < n ∧ store.Open .mode v then .borrow else .var v := by
      funext v
      have : (v < n + 1 ∧ store.Open .mode v) ↔ (v < n ∧ store.Open .mode v) := by
        constructor
        · rintro ⟨lt, o⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
          · exact ⟨lt, o⟩
          · exact absurd o notOpen
        · rintro ⟨lt, o⟩; exact ⟨by omega, o⟩
      simp only [this]
    simp only [modeDefaults, this]
  · intro n isOpen
    have : (fun v => (if v < n ∧ store.Open .mode v then (.borrow : InfMode) else .var v).subst
          (substModeVarSubst n .borrow)) =
        fun v => if v < n + 1 ∧ store.Open .mode v then .borrow else .var v := by
      funext v
      by_cases c : v < n ∧ store.Open .mode v
      · have c' : v < n + 1 ∧ store.Open .mode v := ⟨by omega, c.2⟩
        rw [if_pos c, if_pos c']; rfl
      · rw [if_neg c]
        by_cases same : v = n
        · subst same
          rw [if_pos ⟨by omega, isOpen⟩]
          simp [Mode.subst, substModeVarSubst, Ty.Subst.ofVars]
        · have c' : ¬ (v < n + 1 ∧ store.Open .mode v) := fun h =>
            c ⟨by have := h.1; omega, h.2⟩
          rw [if_neg c']
          simp [Mode.subst, substModeVarSubst, Ty.Subst.ofVars, same]
    show Ty.Subst.comp _ _ = _
    unfold modeDefaults
    rw [← this]
    rfl
  · intro s n notOpen
    dsimp only
    split
    · rename_i h
      exact absurd (by simp [h]) notOpen
    · rfl
  · intro s n isOpen j
    obtain ⟨level, entry⟩ := isOpen.entry
    dsimp only
    rw [entry]
    exact solveWith_ground s n _ _ j

private theorem lt_and_open (store : MStore) (sort : MSort) (v : Nat) :
    (v < store.length ∧ store.Open sort v) ↔ store.Open sort v :=
  ⟨And.right, fun h => ⟨h.lookups.2.2.2.2, h⟩⟩

private theorem defaultEffects_apply (store : MStore) (ty : InfTy) :
    store.defaultEffects.apply ty = (store.apply ty).subst (effectDefaults store store.length) ∧
      ∀ mode, store.defaultEffects.applyMode mode = store.applyMode mode := by
  have eff : ∀ v, store.defaultEffects.lookupEff v =
      if store.Open .effect v then some .pure
      else (store.lookupEff v).map (·.subst (effectDefaults store store.length)) := by
    intro v
    by_cases o : store.Open .effect v
    · obtain ⟨level, h⟩ := o.entry
      rw [if_pos o]
      unfold MStore.lookupEff
      rw [defaultEffects_getElem?, h]
      simp [defaultEntry, o.lookups.2.2.2.2]
    · rw [if_neg o]
      unfold MStore.lookupEff
      rw [defaultEffects_getElem?]
      cases h : store[v]? with
      | none => rfl
      | some e =>
          obtain ⟨s, level, solution⟩ := e
          cases solution with
          | none =>
              have : ¬ (v < store.length ∧ s = .effect) := fun c =>
                o (by simp [MStore.Open, h, c.2])
              simp [defaultEntry, this]
          | some x => cases x <;> simp [defaultEntry, MSolution.subst]
  have ty' : ∀ v, store.defaultEffects.lookup v =
      (store.lookup v).map (·.subst (effectDefaults store store.length)) := by
    intro v
    unfold MStore.lookup
    rw [defaultEffects_getElem?]
    cases h : store[v]? with
    | none => rfl
    | some e =>
        obtain ⟨s, level, solution⟩ := e
        cases solution with
        | none =>
            by_cases c : v < store.length ∧ s = .effect <;> simp [defaultEntry, c]
        | some x => cases x <;> simp [defaultEntry, MSolution.subst]
  have mode' : ∀ v, store.defaultEffects.lookupMode v = store.lookupMode v := by
    intro v
    unfold MStore.lookupMode
    rw [defaultEffects_getElem?]
    cases h : store[v]? with
    | none => rfl
    | some e =>
        obtain ⟨s, level, solution⟩ := e
        cases solution with
        | none =>
            by_cases c : v < store.length ∧ s = .effect <;> simp [defaultEntry, c]
        | some x =>
            cases x with
            | mode m => cases m <;> rfl
            | _ => simp [defaultEntry, MSolution.subst]
  refine ⟨?_, fun mode => ?_⟩
  · rw [MStore.apply, MStore.apply, Ty.subst_subst]
    refine Ty.subst_ext (fun _ => rfl) (fun _ => rfl) (fun v _ => ?_) (fun _ => rfl)
      (fun _ => rfl) (fun v _ => ?_) (fun _ => rfl) (fun _ => rfl) (fun v _ => ?_)
    · change (store.defaultEffects.lookup v).getD (.var v) =
        ((store.lookup v).getD (.var v)).subst (effectDefaults store store.length)
      rw [ty']
      cases store.lookup v <;> rfl
    · change (store.defaultEffects.lookupEff v).getD (.var v) =
        ((store.lookupEff v).getD (.var v)).subst (effectDefaults store store.length)
      rw [eff]
      by_cases o : store.Open .effect v
      · rw [if_pos o, o.lookups.2.1]
        change (.pure : InfEff) = if v < store.length ∧ store.Open .effect v then _ else _
        rw [if_pos ((lt_and_open ..).mpr o)]
      · rw [if_neg o]
        cases store.lookupEff v with
        | some x => rfl
        | none =>
            change (.var v : InfEff) = if v < store.length ∧ store.Open .effect v then _ else _
            rw [if_neg (fun c => o c.2)]
    · change (store.defaultEffects.lookupMode v).getD (.var v) =
        ((store.lookupMode v).getD (.var v)).subst (effectDefaults store store.length)
      rw [mode']
      cases store.lookupMode v with
      | none => rfl
      | some m => cases m <;> rfl
  · cases mode with
    | var v =>
        change (store.defaultEffects.lookupMode v).getD (.var v) = (store.lookupMode v).getD (.var v)
        rw [mode']
    | _ => rfl

private theorem defaultModes_apply (store : MStore) :
    (∀ ty, store.defaultModes.apply ty =
        (store.apply ty).subst (modeDefaults store store.length)) ∧
      ∀ mode, store.defaultModes.applyMode mode =
        (store.applyMode mode).subst (modeDefaults store store.length) := by
  have mode' : ∀ v, store.defaultModes.lookupMode v =
      if store.Open .mode v then some .borrow
      else (store.lookupMode v).map (·.subst (modeDefaults store store.length)) := by
    intro v
    by_cases o : store.Open .mode v
    · obtain ⟨level, h⟩ := o.entry
      rw [if_pos o]
      unfold MStore.lookupMode
      rw [defaultModes_getElem?, h]
      simp [defaultEntry, o.lookups.2.2.2.2]
    · rw [if_neg o]
      unfold MStore.lookupMode
      rw [defaultModes_getElem?]
      cases h : store[v]? with
      | none => rfl
      | some e =>
          obtain ⟨s, level, solution⟩ := e
          cases solution with
          | none =>
              have : ¬ (v < store.length ∧ s = .mode) := fun c =>
                o (by simp [MStore.Open, h, c.2])
              simp [defaultEntry, this]
          | some x => cases x <;> simp [defaultEntry, MSolution.subst]
  have ty' : ∀ v, store.defaultModes.lookup v =
      (store.lookup v).map (·.subst (modeDefaults store store.length)) := by
    intro v
    unfold MStore.lookup
    rw [defaultModes_getElem?]
    cases h : store[v]? with
    | none => rfl
    | some e =>
        obtain ⟨s, level, solution⟩ := e
        cases solution with
        | none =>
            by_cases c : v < store.length ∧ s = .mode <;> simp [defaultEntry, c]
        | some x => cases x <;> simp [defaultEntry, MSolution.subst]
  have eff : ∀ v, store.defaultModes.lookupEff v =
      (store.lookupEff v).map (·.subst (modeDefaults store store.length)) := by
    intro v
    unfold MStore.lookupEff
    rw [defaultModes_getElem?]
    cases h : store[v]? with
    | none => rfl
    | some e =>
        obtain ⟨s, level, solution⟩ := e
        cases solution with
        | none =>
            by_cases c : v < store.length ∧ s = .mode <;> simp [defaultEntry, c]
        | some x => cases x <;> simp [defaultEntry, MSolution.subst]
  have onMode : ∀ v, (store.defaultModes.lookupMode v).getD (.var v) =
      ((store.lookupMode v).getD (.var v)).subst (modeDefaults store store.length) := by
    intro v
    rw [mode']
    by_cases o : store.Open .mode v
    · rw [if_pos o, o.lookups.2.2.1]
      change (.borrow : InfMode) = if v < store.length ∧ store.Open .mode v then _ else _
      rw [if_pos ((lt_and_open ..).mpr o)]
    · rw [if_neg o]
      cases h : store.lookupMode v with
      | none =>
          change (.var v : InfMode) = if v < store.length ∧ store.Open .mode v then _ else _
          rw [if_neg (fun c => o c.2)]
      | some m => rfl
  refine ⟨fun ty => ?_, fun mode => ?_⟩
  · rw [MStore.apply, MStore.apply, Ty.subst_subst]
    refine Ty.subst_ext (fun _ => rfl) (fun _ => rfl) (fun v _ => ?_) (fun _ => rfl)
      (fun _ => rfl) (fun v _ => ?_) (fun _ => rfl) (fun _ => rfl) (fun v _ => onMode v)
    · change (store.defaultModes.lookup v).getD (.var v) =
        ((store.lookup v).getD (.var v)).subst (modeDefaults store store.length)
      rw [ty']
      cases store.lookup v <;> rfl
    · change (store.defaultModes.lookupEff v).getD (.var v) =
        ((store.lookupEff v).getD (.var v)).subst (modeDefaults store store.length)
      rw [eff]
      cases store.lookupEff v <;> rfl
  · cases mode with
    | var v => exact onMode v
    | _ => rfl

/-! ## The default valuations -/

/-- What the defaults substitute: `pure` for the unsolved effects and `borrow`
for the unsolved modes. -/
private def defaults (store : MStore) : Ty.Subst Nat Nat :=
  .ofVars .var (fun v => if store.Open .effect v then .pure else .var v)
    (fun v => if store.Open .mode v then .borrow else .var v)

/-- The store with its defaults, as `inferIn` makes it. -/
private abbrev defaulted (store : MStore) : MStore := store.defaultEffects.defaultModes

private theorem defaultEffects_open (store : MStore) (v : Nat) :
    store.defaultEffects.Open .mode v ↔ store.Open .mode v := by
  unfold MStore.Open
  rw [defaultEffects_getElem?]
  cases h : store[v]? with
  | none => simp
  | some e =>
      obtain ⟨s, level, solution⟩ := e
      cases solution with
      | none =>
          by_cases c : v < store.length ∧ s = .effect
          · obtain ⟨-, rfl⟩ := c
            simp [defaultEntry]
          · simp [defaultEntry, c]
      | some x => simp [defaultEntry]

private theorem effectDefaults_eq (store : MStore) :
    effectDefaults store store.length =
      .ofVars .var (fun v => if store.Open .effect v then .pure else .var v) .var := by
  simp only [effectDefaults, lt_and_open]

private theorem modeDefaults_eq (store : MStore) :
    modeDefaults store.defaultEffects store.defaultEffects.length =
      .ofVars .var .var (fun v => if store.Open .mode v then .borrow else .var v) := by
  unfold modeDefaults
  congr 1
  funext v
  exact if_congr ((lt_and_open ..).trans (defaultEffects_open ..)) rfl rfl

private theorem defaulted_apply (store : MStore) (ty : InfTy) :
    (defaulted store).apply ty = (store.apply ty).subst (defaults store) := by
  rw [(defaultModes_apply _).1, (defaultEffects_apply store ty).1, effectDefaults_eq,
    modeDefaults_eq, Ty.subst_subst]
  refine Ty.subst_ext (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun v _ => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  change Eff.subst _ (if store.Open .effect v then (.pure : InfEff) else .var v) =
    if store.Open .effect v then .pure else .var v
  split <;> rfl

private theorem defaulted_applyMode (store : MStore) (mode : InfMode) :
    (defaulted store).applyMode mode = (store.applyMode mode).subst (defaults store) := by
  rw [(defaultModes_apply _).2, (defaultEffects_apply store (.prim .unit)).2, modeDefaults_eq]
  cases store.applyMode mode <;> rfl

/-- A model of the store that gives the unsolved effects and modes their
defaults. -/
private structure MStore.Defaulted (store : MStore) (valuation : Valuation) : Prop where
  models : store.Models valuation
  eff : ∀ v, store.Open .effect v → valuation v = .effect .pure
  mode : ∀ v, store.Open .mode v → valuation v = .mode .borrow

/-- Unsolved types are `Int` or `Char`, neither of which is affine. -/
private def MStore.Plain (store : MStore) (valuation : Valuation) : Prop :=
  ∀ v, store.Open .type v →
    valuation v = .type (.prim .int) ∨ valuation v = .type (.prim .char)

private theorem MStore.Defaulted.realize_subst {store : MStore} {u : Valuation}
    (d : store.Defaulted u) (ty : InfTy) : (ty.subst (defaults store)).realize u = ty.realize u := by
  rw [Ty.realize, Ty.realize, Ty.bind, Ty.bind, Ty.subst_subst]
  refine Ty.subst_ext (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun v _ => ?_) (fun _ => rfl) (fun _ => rfl) (fun v _ => ?_)
  · change Eff.subst _ (if store.Open .effect v then (.pure : InfEff) else .var v) = u.eff v
    split
    · rename_i o
      simp [Eff.subst, Valuation.eff, d.eff v o, SSolution.effOf]
    · rfl
  · change Mode.subst _ (if store.Open .mode v then (.borrow : InfMode) else .var v) = u.mode v
    split
    · rename_i o
      simp [Mode.subst, Valuation.mode, d.mode v o, SSolution.modeOf]
    · rfl

private theorem MStore.Defaulted.realize_apply {store : MStore} {u : Valuation}
    (d : store.Defaulted u) (ty : InfTy) :
    ((defaulted store).apply ty).realize u = ty.realize u := by
  rw [defaulted_apply, d.realize_subst, d.models.realize_apply]

private theorem MStore.Defaulted.realize_ground {store : MStore} {u : Valuation}
    (d : store.Defaulted u) {ty : InfTy} {sem : SemTy}
    (ground : ((defaulted store).apply ty).ground = some sem) : ty.realize u = sem := by
  rw [← d.realize_apply ty, Ty.ground_eq_some.mp ground, Ty.realize_lift]

private theorem Expr.mapAnn_mapAnn' {A B C : Type} (f : A → B) (g : B → C) (expr : Expr A) :
    (expr.mapAnn f).mapAnn g = expr.mapAnn fun a => g (f a) := by
  induction expr using Expr.induction with
  | lit => simp [Expr.mapAnn]
  | primOp => simp [Expr.mapAnn]
  | ctor => simp [Expr.mapAnn]
  | var => simp [Expr.mapAnn]
  | versioned => simp [Expr.mapAnn]
  | lambda param mode body ih =>
      cases param <;> simp [Expr.mapAnn, ih]
  | app function argument passing via ihf iha ihv =>
      cases via with
      | db db => simp [Expr.mapAnn, ihf, iha, ihv db rfl]
      | _ => simp [Expr.mapAnn, ihf, iha]
  | letIn ann rhs body ihr ihb =>
      cases ann <;> simp [Expr.mapAnn, ihr, ihb, PolyAnn.map]
  | fix self body ih => cases self <;> simp [Expr.mapAnn, ih]
  | «match» scrutinee branches ih ihs =>
      simp only [Expr.mapAnn, Expr.mapAnnBranches_eq, ih, List.map_map, Expr.match.injEq,
        true_and]
      exact List.map_congr_left fun branch mem => by simp [ihs branch mem]

private theorem Expr.mapAnn_id' {A : Type} (expr : Expr A) :
    expr.mapAnn (fun a => a) = expr := by
  induction expr using Expr.induction with
  | lit => simp [Expr.mapAnn]
  | primOp => simp [Expr.mapAnn]
  | ctor => simp [Expr.mapAnn]
  | var => simp [Expr.mapAnn]
  | versioned => simp [Expr.mapAnn]
  | lambda param mode body ih => cases param <;> simp [Expr.mapAnn, ih]
  | app function argument passing via ihf iha ihv =>
      cases via with
      | db db => simp [Expr.mapAnn, ihf, iha, ihv db rfl]
      | _ => simp [Expr.mapAnn, ihf, iha]
  | letIn ann rhs body ihr ihb => cases ann <;> simp [Expr.mapAnn, ihr, ihb, PolyAnn.map]
  | fix self body ih => cases self <;> simp [Expr.mapAnn, ih]
  | «match» scrutinee branches ih ihs =>
      simp only [Expr.mapAnn, Expr.mapAnnBranches_eq, ih, Expr.match.injEq, true_and]
      conv => rhs; rw [← List.map_id branches]
      exact List.map_congr_left fun branch mem => by simp [ihs branch mem]

private theorem MStore.Defaulted.realize_elab {store : MStore} {u : Valuation}
    (d : store.Defaulted u) {expr : Expr InfTy} {elaboration : Elab}
    (ground : ((defaulted store).applyElab expr).traverseAnn Ty.ground = some elaboration) :
    expr.realize u = elaboration := by
  have h := Expr.traverseAnn_ground_eq_some.mp ground
  calc expr.realize u = ((defaulted store).applyElab expr).realize u := by
        unfold Expr.realize MStore.applyElab
        rw [Expr.mapAnn_mapAnn']
        exact Expr.mapAnn_congr fun ann _ => (d.realize_apply ann).symm
    _ = elaboration := by
        rw [h]
        unfold Expr.realize
        rw [Expr.mapAnn_mapAnn']
        simp only [Ty.realize_lift, Expr.mapAnn_id']

private theorem Mode.defaults_ground {store : MStore} (safe : store.Safe) {mode : InfMode}
    (sorted : mode.WellSorted store) {u : Valuation} (d : store.Defaulted u) :
    ((defaulted store).applyMode mode).ground.getD .borrow = mode.realize u := by
  rw [← d.models.realize_applyMode mode, defaulted_applyMode]
  cases h : store.applyMode mode with
  | var v =>
      have o := store.open_applyMode safe sorted h
      change (Mode.ground (if store.Open .mode v then (.borrow : InfMode) else .var v)).getD _ = _
      rw [if_pos o]
      change (.borrow : SemMode) = (u v).modeOf
      rw [d.mode v o]
      rfl
  | _ => rfl

/-! ### Choosing the unsolved metavariables -/

private theorem MStore.Models.assign {store : MStore} {u : Valuation} (safe : store.Safe)
    (models : store.Models u) (choose : Nat → SSolution)
    (fits : ∀ v sort, store.Open sort v →
      (choose v).HasSort sort ∧ (choose v).WF (store.levelOf v)) :
    ∃ updated, store.Models updated ∧ ∀ v sort, store.Open sort v → updated v = choose v := by
  have : ∀ n, ∃ updated, store.Models updated ∧
      ∀ v < n, ∀ sort, store.Open sort v → updated v = choose v := by
    intro n
    induction n with
    | zero => exact ⟨u, models, by omega⟩
    | succ n ih =>
        obtain ⟨updated, m, chosen⟩ := ih
        by_cases h : ∃ sort, store.Open sort n
        · obtain ⟨sort, o⟩ := h
          obtain ⟨l1, l2, l3, sorted, -⟩ := o.lookups
          obtain ⟨next, m', here, others⟩ := MStore.Models.reassign_unsolved safe m l1 l2 l3
            sorted (fits n sort o).1 (fits n sort o).2
          refine ⟨next, m', fun v lt sort' o' => ?_⟩
          by_cases same : v = n
          · subst same; exact here
          · obtain ⟨k1, k2, k3, -, -⟩ := o'.lookups
            rw [others v k1 k2 k3 same]
            exact chosen v (by omega) sort' o'
        · refine ⟨updated, m, fun v lt sort' o' => ?_⟩
          by_cases same : v = n
          · subst same; exact absurd ⟨sort', o'⟩ h
          · exact chosen v (by omega) sort' o'
  obtain ⟨updated, m, chosen⟩ := this store.length
  exact ⟨updated, m, fun v sort o => chosen v o.lookups.2.2.2.2 sort o⟩

/-- A default valuation with the types that `types` chooses. -/
private theorem MStore.Models.defaulted_with {store : MStore} {u : Valuation} (safe : store.Safe)
    (models : store.Models u) (types : Nat → SSolution)
    (fits : ∀ v, store.Open .type v →
      (types v).HasSort .type ∧ (types v).WF (store.levelOf v)) :
    ∃ updated, store.Defaulted updated ∧ ∀ v, store.Open .type v → updated v = types v := by
  let choose : Nat → SSolution := fun v =>
    if store.Open .effect v then .effect .pure
    else if store.Open .mode v then .mode .borrow
    else types v
  have disjoint : ∀ v sort sort', store.Open sort v → store.Open sort' v → sort = sort' := by
    intro v sort sort' o o'
    exact Option.some.inj (o.lookups.2.2.2.1.symm.trans o'.lookups.2.2.2.1)
  have atEff : ∀ v, store.Open .effect v → choose v = .effect .pure := fun v o => if_pos o
  have atMode : ∀ v, store.Open .mode v → choose v = .mode .borrow := by
    intro v o
    have : ¬ store.Open .effect v := fun o' => by cases disjoint v _ _ o o'
    simp only [choose, if_neg this, if_pos o]
  have atType : ∀ v, store.Open .type v → choose v = types v := by
    intro v o
    have h1 : ¬ store.Open .effect v := fun o' => by cases disjoint v _ _ o o'
    have h2 : ¬ store.Open .mode v := fun o' => by cases disjoint v _ _ o o'
    simp only [choose, if_neg h1, if_neg h2]
  obtain ⟨updated, m, chosen⟩ := MStore.Models.assign safe models choose (by
    intro v sort o
    cases sort with
    | type => rw [atType v o]; exact fits v o
    | effect => rw [atEff v o]; exact ⟨⟨_, rfl⟩, trivial⟩
    | mode => rw [atMode v o]; exact ⟨⟨_, rfl⟩, trivial⟩)
  exact ⟨updated, ⟨m, fun v o => (chosen v _ o).trans (atEff v o),
      fun v o => (chosen v _ o).trans (atMode v o)⟩,
    fun v o => (chosen v _ o).trans (atType v o)⟩

private theorem MStore.exists_plain {store : MStore} (safe : store.Safe) :
    ∃ u, store.Defaulted u ∧ store.Plain u := by
  obtain ⟨u, models⟩ := MStore.has_model safe
  obtain ⟨updated, d, types⟩ := MStore.Models.defaulted_with safe models
    (fun _ => .type (.prim .int)) (fun _ _ => ⟨⟨_, rfl⟩, trivial⟩)
  exact ⟨updated, d, fun v o => .inl (types v o)⟩

private theorem Ty.mem_vars_of_split {ty : Ty V} {v : V}
    (h : v ∈ ty.typeVars ∨ v ∈ ty.effectVars ∨ v ∈ ty.modeVars) : v ∈ ty.vars := by
  have := (Ty.mem_vars_bind (ty := ty) (f := Ty.var) (g := Eff.var) (h := Mode.var) (w := v)).mpr
    (by
      rcases h with h | h | h
      · exact .inl ⟨v, h, by simp [Ty.vars]⟩
      · exact .inr (.inl ⟨v, h, by simp [Eff.vars]⟩)
      · exact .inr (.inr ⟨v, h, by simp [Mode.vars]⟩))
  rwa [show ty.bind Ty.var Eff.var Mode.var = ty from Ty.subst_id ty] at this

/-- Every model is above a default valuation. -/
private theorem MStore.Models.lower {store : MStore} {w : Valuation} (safe : store.Safe)
    (models : store.Models w) :
    ∃ u, store.Defaulted u ∧ ∀ v < store.length, u.Le w v := by
  obtain ⟨u, d, types⟩ := MStore.Models.defaulted_with safe models w (by
    intro v o
    obtain ⟨level, h⟩ := o.entry
    exact ⟨models.sorted v _ h rfl, by
      simpa [MStore.levelOf, h] using models.wf v _ h⟩)
  refine ⟨u, d, ?_⟩
  have unsolved : ∀ v sort, store.Open sort v → u.Le w v := by
    intro v sort o
    obtain ⟨level, h⟩ := o.entry
    have sorted := models.sorted v _ h rfl
    cases sort with
    | type =>
        have e := types v o
        simp only [Valuation.Le, Valuation.ty, Valuation.eff, Valuation.mode, e]
        exact ⟨Ty.Le.refl _, .refl, .refl⟩
    | effect =>
        obtain ⟨e, he⟩ := sorted
        simp only [Valuation.Le, Valuation.ty, Valuation.eff, Valuation.mode, d.eff v o, he]
        exact ⟨Ty.Le.refl _, .pure, .refl⟩
    | mode =>
        obtain ⟨m, hm⟩ := sorted
        simp only [Valuation.Le, Valuation.ty, Valuation.eff, Valuation.mode, d.mode v o, hm]
        exact ⟨Ty.Le.refl _, .refl, .borrow⟩
  intro v lt
  obtain ⟨entry, h⟩ : ∃ entry, store[v]? = some entry := ⟨_, List.getElem?_eq_getElem lt⟩
  cases hs : entry.solution with
  | none =>
      exact unsolved v entry.sort (by simp [MStore.Open, h, hs])
  | some x =>
      have wellSorted := safe.solutionsSorted v entry x h hs
      rcases safe.sorted v entry x h hs with ⟨-, ty, rfl⟩ | ⟨-, e, rfl⟩ | ⟨-, m, rfl⟩
      · have look : store.lookup v = some ty := by simp [MStore.lookup, h, hs]
        have un := safe.normalized v ty look
        have below : ∀ id ∈ ty.vars, u.Le w id := by
          intro id mem
          rcases Ty.mem_vars_split mem with mem | mem | mem
          · exact unsolved id _ (MStore.open_of safe (wellSorted.1 id mem) (un.1 id mem))
          · exact unsolved id _ (MStore.open_of safe (wellSorted.2.1 id mem) (un.2.1 id mem))
          · exact unsolved id _ (MStore.open_of safe (wellSorted.2.2 id mem) (un.2.2 id mem))
        have eu := d.models.equation v ty look
        have ew := models.equation v ty look
        simp only [Valuation.Le, Valuation.ty, Valuation.eff, Valuation.mode, eu, ew]
        exact ⟨Ty.realize_le below, .refl, .refl⟩
      · have look : store.lookupEff v = some e := by simp [MStore.lookupEff, h, hs]
        have un := safe.normalizedEff v e look
        have eu := d.models.equationEff v e look
        have ew := models.equationEff v e look
        simp only [Valuation.Le, Valuation.ty, Valuation.eff, Valuation.mode, eu, ew]
        refine ⟨Ty.Le.refl _, ?_, .refl⟩
        change Eff.Le (e.realize u) (e.realize w)
        cases e with
        | pure => exact .refl
        | bvar _ => exact .refl
        | rigid _ => exact .refl
        | var id =>
            exact (unsolved id _ (MStore.open_of safe
              (wellSorted.2.1 id (by simp [Eff.effectVars]))
              (un.2.1 id (by simp [Eff.effectVars])))).2.1
        | reads version =>
            refine .reads (Ty.realize_le fun id mem => ?_)
            rcases Ty.mem_vars_split mem with mem | mem | mem
            · exact unsolved id _ (MStore.open_of safe (wellSorted.1 id mem) (un.1 id mem))
            · exact unsolved id _ (MStore.open_of safe (wellSorted.2.1 id mem) (un.2.1 id mem))
            · exact unsolved id _ (MStore.open_of safe (wellSorted.2.2 id mem) (un.2.2 id mem))
      · have look : store.lookupMode v = some m := by simp [MStore.lookupMode, h, hs]
        have un := safe.normalizedMode v m look
        have eu := d.models.equationMode v m look
        have ew := models.equationMode v m look
        simp only [Valuation.Le, Valuation.ty, Valuation.eff, Valuation.mode, eu, ew]
        refine ⟨Ty.Le.refl _, .refl, ?_⟩
        change Mode.Le (m.realize u) (m.realize w)
        cases m with
        | var id =>
            exact (unsolved id _ (MStore.open_of safe
              (wellSorted id (by simp [Mode.vars])) (un id (by simp [Mode.vars])))).2.2
        | _ => exact .refl

/-! ## The checks -/

private theorem orElse_none {α : Type} (a b : Option α) :
    (a <|> b) = none ↔ a = none ∧ b = none := by
  cases a <;> simp

private theorem orElse_some {α : Type} (a b : Option α) (x : α) :
    (a <|> b) = some x ↔ a = some x ∨ a = none ∧ b = some x := by
  cases a <;> simp

private theorem affine_of_affinity {sig : Signature} {b : Bool} (u : Valuation) :
    (ty : InfTy) → InfTy.affinity sig ty = some b → ((ty.realize u).Affine sig ↔ b = true)
  | .var _, known => by simp [InfTy.affinity] at known
  | .app function _, known => affine_of_affinity u function known
  | .con id, known => by
      simp only [InfTy.affinity, Option.some.injEq] at known
      subst known
      change (some (sig.isAffine id) = some true) ↔ _
      simp
  | .prim _, known | .arrow .., known | .bvar _, known | .rigid _, known => by
      simp only [InfTy.affinity, Option.some.injEq] at known
      subst known
      constructor <;> intro h <;> exact nomatch h

private theorem affinity_subst {sig : Signature} {store : MStore} :
    (ty : InfTy) → InfTy.affinity sig (ty.subst (defaults store)) = InfTy.affinity sig ty ∧
      InfTy.headVar? (ty.subst (defaults store)) = InfTy.headVar? ty
  | .app function _ => affinity_subst function
  | .var _ | .prim _ | .con _ | .arrow .. | .bvar _ | .rigid _ => ⟨rfl, rfl⟩

private theorem affinity_defaulted {sig : Signature} (store : MStore) (ty : InfTy) :
    InfTy.affinity sig ((defaulted store).apply ty) = InfTy.affinity sig (store.apply ty) ∧
      InfTy.headVar? ((defaulted store).apply ty) = InfTy.headVar? (store.apply ty) := by
  rw [defaulted_apply]
  exact affinity_subst _

private theorem note_defaulted (sig : Signature) (store : MStore) (call : PendingCall) :
    call.note sig (defaulted store) = call.note sig store := by
  unfold PendingCall.note
  rw [(affinity_defaulted store _).1, defaulted_applyMode]
  generalize store.applyMode call.mode = mode
  cases mode with
  | var v =>
      by_cases o : store.Open .mode v <;> simp [Mode.subst, defaults, Ty.Subst.ofVars, o]
  | _ => rfl

/-- The values of a type's metavariables that satisfy the checks: types that
are not affine, and modes `borrow`. -/
private structure Valuation.PlainFor (u : Valuation) (ty : InfTy) : Prop where
  types : ∀ v ∈ ty.typeVars, u.ty v = .prim .int ∨ u.ty v = .prim .char
  modes : ∀ v ∈ ty.modeVars, u.mode v = .borrow

private theorem plainFor_apply {store : MStore} (safe : store.Safe) {u : Valuation}
    (d : store.Defaulted u) (plain : store.Plain u) {ty : InfTy}
    (sorted : ty.WellSorted store) : u.PlainFor (store.apply ty) := by
  have opens := MStore.open_apply safe sorted
  constructor
  · intro v mem
    rcases plain v (opens.1 v mem) with h | h
    · exact .inl (by simp [Valuation.ty, h, SSolution.tyOf])
    · exact .inr (by simp [Valuation.ty, h, SSolution.tyOf])
  · intro v mem
    simp [Valuation.mode, d.mode v (opens.2.2 v mem), SSolution.modeOf]

private theorem modeProblem_none {sig : Signature} {domain : InfTy} {mode : InfMode}
    {u : Valuation} (fine : modeProblem sig domain mode = none)
    (vars : ∀ v ∈ mode.vars, u.mode v = .borrow) :
    (mode.realize u).IsBorrow ∨ (domain.realize u).Affine sig := by
  cases mode with
  | borrow => exact .inl trivial
  | var v =>
      left
      change Mode.IsBorrow (u.mode v)
      rw [vars v (by simp [Mode.vars])]
      trivial
  | _ =>
      simp only [modeProblem] at fine
      split at fine
      · rename_i h
        exact .inr ((affine_of_affinity u _ h).mpr rfl)
      · cases fine
      · cases fine

/-- It is not known whether something owned is affine. -/
private theorem modeProblem_open {sig : Signature} {domain : InfTy} {mode : InfMode}
    {reason : InferErrorReason} (ambiguous : reason.IsAmbiguity)
    (bad : modeProblem sig domain mode = some reason) :
    InfTy.affinity sig domain = none ∧ ∀ u : Valuation, ¬ (mode.realize u).IsBorrow := by
  cases mode with
  | borrow | var => simp [modeProblem] at bad
  | _ =>
      simp only [modeProblem] at bad
      split at bad
      · cases bad
      · simp only [Option.some.injEq] at bad
        subst bad
        cases ambiguous
      · exact ⟨by assumption, fun u => id⟩

private theorem modesProblem_none_of {sig : Signature} {u : Valuation} :
    (ty : InfTy) → InfTy.modesProblem sig ty = none →
      (∀ v ∈ ty.typeVars, (u.ty v).ModesOk sig) → (∀ v ∈ ty.modeVars, u.mode v = .borrow) →
      (ty.realize u).ModesOk sig
  | .var v, _, types, _ => types v (by simp [Ty.typeVars])
  | .arrow domain mode effect codomain, fine, types, modes => by
      simp only [InfTy.modesProblem, orElse_none] at fine
      simp only [Ty.typeVars, Ty.modeVars, List.forall_mem_append] at types modes
      exact ⟨modeProblem_none fine.1 modes.1.1.2,
        modesProblem_none_of domain fine.2.1 types.1.1 modes.1.1.1,
        modesProblem_none_of codomain fine.2.2 types.2 modes.2⟩
  | .app function argument, fine, types, modes => by
      simp only [InfTy.modesProblem, orElse_none] at fine
      simp only [Ty.typeVars, Ty.modeVars, List.forall_mem_append] at types modes
      exact ⟨modesProblem_none_of function fine.1 types.1 modes.1,
        modesProblem_none_of argument fine.2 types.2 modes.2⟩
  | .prim _, _, _, _ | .con _, _, _, _ | .bvar _, _, _, _ | .rigid _, _, _, _ => trivial

private theorem modesProblem_none {sig : Signature} {u : Valuation} (ty : InfTy)
    (fine : InfTy.modesProblem sig ty = none) (plain : u.PlainFor ty) :
    (ty.realize u).ModesOk sig :=
  modesProblem_none_of ty fine
    (fun v mem => by rcases plain.types v mem with h | h <;> rw [h] <;> simp [Ty.ModesOk])
    plain.modes

/-- Where a type breaks the kind rule for modes because it is not known whether
something is affine, that something can have different types. -/
private theorem modesProblem_open {sig : Signature} {reason : InferErrorReason}
    (ambiguous : reason.IsAmbiguity) :
    (ty : InfTy) → InfTy.modesProblem sig ty = some reason →
      ∃ v ∈ ty.typeVars, ∀ u w : Valuation, (w.ty v).head? ≠ (u.ty v).head? →
        OwnsDifferently (ty.realize u) (ty.realize w)
  | .arrow domain mode effect codomain, bad => by
      simp only [InfTy.modesProblem, orElse_some] at bad
      simp only [Ty.typeVars, List.mem_append]
      rcases bad with bad | ⟨-, bad | ⟨-, bad⟩⟩
      · obtain ⟨unknown, owns⟩ := modeProblem_open ambiguous bad
        obtain ⟨v, mem, -, head⟩ := head_of_affinity_none _ unknown
        refine ⟨v, .inl (.inl mem), fun u w differs => .here (owns u) ?_⟩
        change (domain.realize w).head? ≠ (domain.realize u).head?
        rw [head, head]
        exact differs
      · obtain ⟨v, mem, differ⟩ := modesProblem_open ambiguous domain bad
        exact ⟨v, .inl (.inl mem), fun u w h => .domain (differ u w h)⟩
      · obtain ⟨v, mem, differ⟩ := modesProblem_open ambiguous codomain bad
        exact ⟨v, .inr mem, fun u w h => .codomain (differ u w h)⟩
  | .app function argument, bad => by
      simp only [InfTy.modesProblem, orElse_some] at bad
      simp only [Ty.typeVars, List.mem_append]
      rcases bad with bad | ⟨-, bad⟩
      · obtain ⟨v, mem, differ⟩ := modesProblem_open ambiguous function bad
        exact ⟨v, .inl mem, fun u w h => .function (differ u w h)⟩
      · obtain ⟨v, mem, differ⟩ := modesProblem_open ambiguous argument bad
        exact ⟨v, .inr mem, fun u w h => .argument (differ u w h)⟩
  | .var _, bad | .prim _, bad | .con _, bad | .bvar _, bad | .rigid _, bad => by
      simp [InfTy.modesProblem] at bad

/-- Without affine types, no type is affine. -/
private theorem Signature.NoAffine.ty {sig : Signature} (none' : sig.NoAffine) (ty : SemTy) :
    ¬ ty.Affine sig := by
  unfold Ty.Affine
  cases ty.head? with
  | none => simp
  | some id => simp [none' id]

/-- A signature that declares `Db` has an affine type. -/
private theorem Signature.NoAffine.noDb {sig : Signature} (none' : sig.NoAffine) :
    ¬ sig.HasDb := by
  intro hasDb
  have := none' 1
  simp [Signature.isAffine, hasDb.1, dbDecl] at this

private theorem modeProblem_some {sig : Signature} {domain : InfTy} {mode : InfMode}
    {reason : InferErrorReason} (bad : modeProblem sig domain mode = some reason)
    (clear : reason.IsAmbiguity → sig.NoAffine) (u : Valuation) :
    ¬ ((mode.realize u).IsBorrow ∨ (domain.realize u).Affine sig) := by
  cases mode with
  | borrow | var => simp [modeProblem] at bad
  | _ =>
      simp only [modeProblem] at bad
      split at bad
      · cases bad
      · rename_i h
        rintro (b | affine)
        · exact b
        · cases (affine_of_affinity u _ h).mp affine
      · simp only [Option.some.injEq] at bad
        subst bad
        rintro (b | affine)
        · exact b
        · exact (clear trivial).ty _ affine

private theorem modesProblem_some {sig : Signature} {reason : InferErrorReason}
    (clear : reason.IsAmbiguity → sig.NoAffine) (u : Valuation) :
    (ty : InfTy) → InfTy.modesProblem sig ty = some reason → ¬ (ty.realize u).ModesOk sig
  | .arrow domain mode effect codomain, bad => by
      simp only [InfTy.modesProblem, orElse_some] at bad
      intro ok
      change (_ ∧ _ ∧ _) at ok
      rcases bad with bad | ⟨-, bad | ⟨-, bad⟩⟩
      · exact modeProblem_some bad clear u ok.1
      · exact modesProblem_some clear u domain bad ok.2.1
      · exact modesProblem_some clear u codomain bad ok.2.2
  | .app function argument, bad => by
      simp only [InfTy.modesProblem, orElse_some] at bad
      intro ok
      change (_ ∧ _) at ok
      rcases bad with bad | ⟨-, bad⟩
      · exact modesProblem_some clear u function bad ok.1
      · exact modesProblem_some clear u argument bad ok.2
  | .var _, bad | .prim _, bad | .con _, bad | .bvar _, bad | .rigid _, bad => by
      simp [InfTy.modesProblem] at bad

private theorem types_ok_of {sig : Signature} {store : MStore} (safe : store.Safe)
    {u : Valuation} (d : store.Defaulted u)
    (typesOk : ∀ v, store.Open .type v → (u.ty v).ModesOk sig) {pending : PendingTypes}
    (inStore : ∀ ty ∈ pending.types, ty.WellSorted store)
    (heads : pending.kind ≠ .annotation → ∀ ty ∈ pending.types, ∀ v, store.Open .type v →
      InfTy.headVar? (store.apply ty) = some v → ¬ (u.ty v).Affine sig)
    (fine : pending.problem sig store = none) : pending.Ok sig u := by
  intro ty mem
  simp only [PendingTypes.problem, orElse_none] at fine
  obtain ⟨affine, modes⟩ := fine
  have mapped : store.apply ty ∈ pending.types.map store.apply := List.mem_map_of_mem mem
  have opens := MStore.open_apply safe (inStore ty mem)
  rw [← d.models.realize_apply ty]
  refine ⟨modesProblem_none_of _ (List.findSome?_eq_none_iff.mp modes _ mapped)
    (fun v h => typesOk v (opens.1 v h))
    (fun v h => by simp [Valuation.mode, d.mode v (opens.2.2 v h), SSolution.modeOf]),
    fun kind => ?_⟩
  cases known : InfTy.affinity sig (store.apply ty) with
  | some b =>
      rw [affine_of_affinity u _ known]
      rintro rfl
      cases found : (pending.types.map store.apply).find?
          (fun ty => InfTy.affinity sig ty = some true) with
      | none =>
          have := List.find?_eq_none.mp found _ mapped
          simp [known] at this
      | some other =>
          rw [found] at affine
          cases hk : pending.kind <;> simp [hk] at affine kind
  | none =>
      obtain ⟨v, mem', isHead, head⟩ := head_of_affinity_none _ known
      have := heads kind ty mem v (opens.1 v mem') isHead
      unfold Ty.Affine at this ⊢
      rwa [head]

private theorem types_ok {sig : Signature} {store : MStore} (safe : store.Safe) {u : Valuation}
    (d : store.Defaulted u) (plain : store.Plain u) {pending : PendingTypes}
    (inStore : ∀ ty ∈ pending.types, ty.WellSorted store)
    (fine : pending.problem sig store = none) : pending.Ok sig u := by
  have isPrim : ∀ v, store.Open .type v → u.ty v = .prim .int ∨ u.ty v = .prim .char := by
    intro v o
    rcases plain v o with h | h
    · exact .inl (by simp [Valuation.ty, h, SSolution.tyOf])
    · exact .inr (by simp [Valuation.ty, h, SSolution.tyOf])
  refine types_ok_of safe d (fun v o => ?_) inStore (fun _ _ _ v o _ => ?_) fine
  · rcases isPrim v o with h | h <;> rw [h] <;> simp [Ty.ModesOk]
  · unfold Ty.Affine
    rcases isPrim v o with h | h <;> rw [h] <;> simp [Ty.head?]

private theorem types_bad {sig : Signature} {store : MStore} {u : Valuation}
    (models : store.Models u) {pending : PendingTypes} {reason : InferErrorReason}
    (bad : pending.problem sig store = some reason) (clear : reason.IsAmbiguity → sig.NoAffine) :
    ¬ pending.Ok sig u := by
  intro ok
  simp only [PendingTypes.problem, orElse_some] at bad
  rcases bad with bad | ⟨-, bad⟩
  · obtain ⟨ty, found, kind⟩ := Option.bind_eq_some_iff.mp bad
    have known := List.find?_some found
    simp only [decide_eq_true_eq] at known
    obtain ⟨original, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have affine := (affine_of_affinity u _ known).mpr rfl
    rw [models.realize_apply] at affine
    refine (ok original mem).2 ?_ affine
    intro h
    simp [h] at kind
  · obtain ⟨ty, mem, bad⟩ := List.exists_of_findSome?_eq_some bad
    obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp mem
    refine modesProblem_some clear u _ bad ?_
    rw [models.realize_apply]
    exact (ok original originalMem).1

private theorem lambda_ok {sig : Signature} {store : MStore} (safe : store.Safe) {u : Valuation}
    (d : store.Defaulted u) (plain : store.Plain u) {lambda : PendingLambda}
    (inStore : lambda.InStore store) (wf : ∃ n, lambda.mode.WF n)
    (fine : lambda.problem sig store = none) : lambda.Ok sig u := by
  unfold PendingLambda.problem at fine
  dsimp only at fine
  split at fine
  · cases fine
  rename_i written
  simp only [orElse_none] at fine
  have p := plainFor_apply safe d plain inStore.paramTy.2
  have modeVars : ∀ v ∈ (store.applyMode lambda.mode).vars, u.mode v = .borrow := by
    intro v mem
    cases h : store.applyMode lambda.mode with
    | var id =>
        rw [h] at mem
        simp only [Mode.vars, List.mem_singleton] at mem
        subst mem
        simp [Valuation.mode, d.mode v (store.open_applyMode safe inStore.mode.2 h),
          SSolution.modeOf]
    | _ => rw [h] at mem; simp [Mode.vars] at mem
  unfold PendingLambda.Ok
  rw [← d.models.realize_applyMode lambda.mode, ← d.models.realize_apply lambda.paramTy]
  refine ⟨?_, modeProblem_none fine.1 modeVars, modesProblem_none _ fine.2 p⟩
  rcases inStore.written with borrowed | lifted
  swap
  · left
    rw [d.models.realize_applyMode, lifted]
    cases lambda.written with
    | var v => exact v.elim
    | _ => rfl
  cases h : store.applyMode lambda.mode with
  | borrow => exact .inl borrowed.symm
  | own => exact absurd ⟨borrowed, h⟩ written
  | var v =>
      left
      rw [borrowed]
      exact modeVars v (by rw [h]; simp [Mode.vars])
  | rigid level => exact .inr ⟨borrowed, level, rfl⟩
  | bvar index =>
      -- A lambda's mode is never a bound variable: it is what was written, or
      -- a metavariable, and a model gives that a well-formed mode.
      exfalso
      obtain ⟨n, wf⟩ := wf
      cases hm : lambda.mode with
      | var id =>
          rw [hm] at h
          change (store.lookupMode id).getD (.var id) = _ at h
          cases look : store.lookupMode id with
          | none => simp [look] at h
          | some solution =>
              rw [look] at h
              change solution = _ at h
              subst h
              unfold MStore.lookupMode at look
              cases hg : store[id]? with
              | none => simp [hg] at look
              | some entry =>
                  cases hs : entry.solution with
                  | none => simp [hg, hs] at look
                  | some x =>
                      cases x <;> simp [hg, hs] at look
                      subst look
                      exact Nat.not_lt_zero _ (safe.leveled id entry _ hg hs).1
      | bvar _ => rw [hm] at wf; exact Nat.not_lt_zero _ wf
      | borrow | own | rigid _ => rw [hm] at h; cases h

private theorem lambda_bad {sig : Signature} {store : MStore} {u : Valuation}
    (models : store.Models u) {lambda : PendingLambda} {reason : InferErrorReason}
    (bad : lambda.problem sig store = some reason) (clear : reason.IsAmbiguity → sig.NoAffine) :
    ¬ lambda.Ok sig u := by
  rintro ⟨mode, affine, modes⟩
  rw [← models.realize_applyMode lambda.mode] at mode affine
  rw [← models.realize_apply lambda.paramTy] at affine modes
  unfold PendingLambda.problem at bad
  dsimp only at bad
  split at bad
  · rename_i h
    obtain ⟨written, own⟩ := h
    rw [own, written] at mode
    rcases mode with h | ⟨-, level, h⟩ <;> cases h
  simp only [orElse_some] at bad
  rcases bad with bad | ⟨-, bad⟩
  · exact modeProblem_some bad clear u affine
  · exact modesProblem_some clear u _ bad modes

/-! ### Calls -/

private theorem call_open {sig : Signature} {store : MStore} {call : PendingCall}
    (fine : call.open? sig store = none) :
    (call.argumentDecided = false →
      InfTy.affinity sig (store.apply call.argumentTy) = none ∧
        (store.applyMode call.mode = .borrow ∨ ∃ v, store.applyMode call.mode = .var v)) ∧
    (call.via = none →
      store.applyEff call.effect = .pure ∨ ∃ v, store.applyEff call.effect = .var v) := by
  unfold PendingCall.open? at fine
  simp only [orElse_none] at fine
  obtain ⟨argument, via⟩ := fine
  constructor
  · intro h
    rw [h] at argument
    simp only [Bool.false_eq_true, if_false] at argument
    split at argument
    · rename_i h1 h2; exact ⟨h1, .inl h2⟩
    · rename_i h1 h2; exact ⟨h1, .inr ⟨_, h2⟩⟩
    · cases argument
  · intro h
    rw [h] at via
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at via
    split at via
    · rename_i h; exact .inl h
    · rename_i h; exact .inr ⟨_, h⟩
    · cases via

/-- A lendable argument's type is affine: it is a `Db`. -/
private theorem db_affine {sig : Signature} (hasDb : sig.HasDb) (version : SemTy) :
    (Ty.db version).Affine sig := by
  change (some (sig.isAffine 1) = some true)
  simp [Signature.isAffine, hasDb.1, dbDecl]

/-- A call that passes the checks is right under a default valuation. -/
private theorem call_ok {sig : Signature} {store : MStore} (safe : store.Safe) {u : Valuation}
    (d : store.Defaulted u) (plain : store.Plain u) {call : PendingCall}
    (inStore : call.InStore sig store) (settled : call.Settled sig store)
    (fine : call.open? sig store = none) :
    (call.realize u).Ok sig (call.note sig store) := by
  obtain ⟨openArgument, openVia⟩ := call_open fine
  have modeEq : (call.realize u).mode = (store.applyMode call.mode).realize u :=
    (d.models.realize_applyMode _).symm
  have tyEq : (call.realize u).argumentTy = (store.apply call.argumentTy).realize u :=
    (d.models.realize_apply _).symm
  have varMode : ∀ v, store.applyMode call.mode = .var v → (call.realize u).mode = .borrow := by
    intro v h
    rw [modeEq, h]
    change u.mode v = .borrow
    simp [Valuation.mode, d.mode v (store.open_applyMode safe inStore.mode.2.1 h),
      SSolution.modeOf]
  constructor
  swap
  · -- The db the call reads through.
    change (call.realize u).ReadsThrough (call.via.getD .pure)
    cases hv : call.via with
    | some via => exact settled.via via hv u d.models
    | none =>
        refine .pure ?_
        have effEq : (call.realize u).effect = (store.applyEff call.effect).realize u :=
          (d.models.realize_applyEff _).symm
        rcases openVia hv with h | ⟨v, h⟩
        · rw [effEq, h]; rfl
        · rw [effEq, h]
          change u.eff v = .pure
          simp [Valuation.eff, d.eff v (store.open_applyEff safe inStore.effect.2.1 h),
            SSolution.effOf]
  change (call.realize u).Passes sig (call.note sig store).1
  have noteEq : (call.note sig store).1 =
      if InfTy.affinity sig (store.apply call.argumentTy) = some true then
        match store.applyMode call.mode with
        | .borrow | .var _ => .borrow
        | .rigid level => .rigid level
        | _ => .own
      else .own := rfl
  rw [noteEq]
  cases known : InfTy.affinity sig (store.apply call.argumentTy) with
  | none =>
      rw [if_neg (by simp)]
      obtain ⟨v, mem, -, head⟩ := head_of_affinity_none _ known
      have headNone : (call.realize u).argumentTy.head? = none := by
        rw [tyEq, head]
        rcases (plainFor_apply safe d plain inStore.argumentTy.2).types v mem with h | h <;>
          rw [h] <;> rfl
      have notAffine : ¬ (call.realize u).argumentTy.Affine sig := by
        unfold Ty.Affine
        rw [headNone]
        simp
      refine .free notAffine ?_
      cases decided : call.argumentDecided with
      | false =>
          rcases (openArgument decided).2 with h | ⟨v, h⟩
          · rw [modeEq, h]; rfl
          · exact varMode v h
      | true =>
          obtain ⟨passing, passes⟩ := settled.argument decided u d.models
          cases passes with
          | free _ mode => exact mode
          | given affine => exact absurd affine notAffine
          | lent _ ty => rw [ty] at headNone; simp [Ty.db, Ty.head?] at headNone
          | «at» _ ty => rw [ty] at headNone; simp [Ty.db, Ty.head?] at headNone
  | some b =>
      have decided : call.argumentDecided = true := by
        cases h : call.argumentDecided with
        | true => rfl
        | false => rw [(openArgument h).1] at known; cases known
      obtain ⟨passing, passes⟩ := settled.argument decided u d.models
      have affine : (call.realize u).argumentTy.Affine sig ↔ b = true := by
        rw [tyEq]; exact affine_of_affinity u _ known
      cases b with
      | false =>
          rw [if_neg (by simp)]
          have notAffine : ¬ (call.realize u).argumentTy.Affine sig := by
            rw [affine]; simp
          cases passes with
          | free _ mode => exact .free notAffine mode
          | given a => exact absurd a notAffine
          | lent lendable ty =>
              exact absurd (ty ▸ db_affine (inStore.lendable lendable).1 _) notAffine
          | «at» lendable ty =>
              exact absurd (ty ▸ db_affine (inStore.lendable lendable).1 _) notAffine
      | true =>
          rw [if_pos rfl]
          have isAffine : (call.realize u).argumentTy.Affine sig := affine.mpr rfl
          have expected : passing =
              match store.applyMode call.mode with
              | .borrow | .var _ => .borrow
              | .rigid level => .rigid level
              | _ => .own := by
            cases hm : store.applyMode call.mode with
            | var v =>
                have mode := varMode v hm
                cases passes with
                | free n => exact absurd isAffine n
                | given _ m => rw [mode] at m; cases m
                | lent => rfl
                | «at» _ _ m => rw [mode] at m; cases m
            | _ =>
                rw [hm] at modeEq
                cases passes with
                | free n => exact absurd isAffine n
                | given _ m => first | rfl | (rw [modeEq] at m; cases m)
                | lent _ _ m => first | rfl | (rw [modeEq] at m; cases m)
                | «at» _ _ m =>
                    first
                      | rfl
                      | (rw [modeEq] at m; cases m; rfl)
                      | (rw [modeEq] at m; cases m)
          rw [← expected]
          exact passes

private theorem affinity_none_of_headVar {sig : Signature} {v : Nat} :
    (ty : InfTy) → InfTy.headVar? ty = some v → InfTy.affinity sig ty = none
  | .var _, _ => rfl
  | .app function _, head => affinity_none_of_headVar function head
  | .prim _, head | .con _, head | .arrow .., head | .bvar _, head | .rigid _, head => by
      simp [InfTy.headVar?] at head

/-- A call's note is below every right one. -/
private theorem call_le {sig : Signature} {store : MStore} {types : List PendingTypes}
    {w : Valuation} (models : store.Models w) {call : PendingCall} {note : Note}
    (inStore : call.InStore sig store) (settled : call.Settled sig store)
    (argument : call.openArgument? sig (defaulted store) types = none)
    (typesOk : ∀ pending ∈ types, pending.Ok sig w)
    (right : (call.realize w).Ok sig note) :
    (call.note sig store).1.Le note.1 ∧
      ((call.note sig store).2 = .pure ∨ (call.note sig store).2 = note.2) := by
  constructor
  swap
  · change call.via.getD .pure = .pure ∨ call.via.getD .pure = note.2
    cases hv : call.via with
    | none => exact .inl rfl
    | some via =>
        right
        have both : (call.realize w).Ok sig (note.1, via) :=
          ⟨right.1, settled.via via hv w models⟩
        exact congrArg Prod.snd
          (SemCall.Ok.unique (fun h => (inStore.lendable h).1) both right)
  have noteEq : (call.note sig store).1 =
      if InfTy.affinity sig (store.apply call.argumentTy) = some true then
        match store.applyMode call.mode with
        | .borrow | .var _ => .borrow
        | .rigid level => .rigid level
        | _ => .own
      else .own := rfl
  rw [noteEq]
  have passes := right.1
  generalize note.1 = passing at passes ⊢
  have modeEq : (call.realize w).mode = (store.applyMode call.mode).realize w :=
    (models.realize_applyMode _).symm
  have tyEq : (call.realize w).argumentTy = (store.apply call.argumentTy).realize w :=
    (models.realize_apply _).symm
  have own : ¬ (call.realize w).argumentTy.Affine sig → Mode.Le (.own : SemMode) passing := by
    intro notAffine
    cases passes with
    | free => exact .refl
    | given => exact .refl
    | lent lendable ty =>
        exact absurd (ty ▸ db_affine (inStore.lendable lendable).1 _) notAffine
    | «at» lendable ty =>
        exact absurd (ty ▸ db_affine (inStore.lendable lendable).1 _) notAffine
  cases known : InfTy.affinity sig (store.apply call.argumentTy) with
  | some b =>
      have affine : (call.realize w).argumentTy.Affine sig ↔ b = true := by
        rw [tyEq]; exact affine_of_affinity w _ known
      cases b with
      | false =>
          rw [if_neg (by simp)]
          exact own (by rw [affine]; simp)
      | true =>
          rw [if_pos rfl]
          have isAffine : (call.realize w).argumentTy.Affine sig := affine.mpr rfl
          cases hm : store.applyMode call.mode with
          | var v =>
              cases passes with
              | free n => exact absurd isAffine n
              | given => exact .borrow
              | lent => exact .refl
              | «at» => exact .borrow
          | _ =>
              rw [hm] at modeEq
              cases passes with
              | free n => exact absurd isAffine n
              | given _ m => rw [modeEq] at m; first | exact .refl | exact .borrow | cases m
              | lent _ _ m => rw [modeEq] at m; first | exact .refl | exact .borrow | cases m
              | «at» _ _ m =>
                  rw [modeEq] at m
                  first
                    | (cases m; exact .refl)
                    | exact .borrow
                    | cases m
  | none =>
      rw [if_neg (by simp)]
      cases lendable : call.lendable with
      | false =>
          cases passes with
          | free => exact .refl
          | given => exact .refl
          | lent l => exact absurd (lendable.symm.trans l) (by simp)
          | «at» l => exact absurd (lendable.symm.trans l) (by simp)
      | true =>
          apply own
          unfold PendingCall.openArgument? at argument
          dsimp only at argument
          rw [(affinity_defaulted store _).1] at argument
          split at argument
          · cases argument
          rename_i h
          have found : (List.flatMap (fun pending : PendingTypes =>
              pending.types.map (defaulted store).apply)
                (types.filter (·.kind ≠ .annotation))).any fun ty =>
              InfTy.headVar? ty = InfTy.headVar? ((defaulted store).apply call.argumentTy) := by
            apply Classical.byContradiction
            intro no
            exact h ⟨lendable, known, no⟩
          obtain ⟨other, mem, same⟩ := List.any_eq_true.mp found
          obtain ⟨pending, pendingMem, mem⟩ := List.mem_flatMap.mp mem
          obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp mem
          obtain ⟨pendingMem, kind⟩ := List.mem_filter.mp pendingMem
          simp only [decide_eq_true_eq] at kind
          have notAffine := (typesOk pending pendingMem original originalMem).2 kind
          rw [(affinity_defaulted (sig := sig) store _).2, decide_eq_true_eq,
            (affinity_defaulted (sig := sig) store _).2] at same
          obtain ⟨v, -, head, realized⟩ := head_of_affinity_none _ known
          rw [head] at same
          have otherUnknown : InfTy.affinity sig (store.apply original) = none := by
            clear notAffine
            generalize store.apply original = ty at same
            exact affinity_none_of_headVar _ same
          obtain ⟨v', -, head', realized'⟩ := head_of_affinity_none _ otherUnknown
          have : v' = v := Option.some.inj (head'.symm.trans same)
          subst this
          intro affine
          apply notAffine
          rw [← models.realize_apply original]
          unfold Ty.Affine at affine ⊢
          rw [realized']
          rw [tyEq, realized] at affine
          exact affine

/-! ## What `inferAt` writes -/

private theorem bind_ok {ε α β : Type} {run : Except ε α} {next : α → Except ε β} {result : β}
    (h : run >>= next = .ok result) : ∃ a, run = .ok a ∧ next a = .ok result := by
  cases run with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {run : Except ε α} {a : α}
    (h : run.mapError f = .ok a) : run = .ok a := by
  cases run with
  | error _ => cases h
  | ok _ => cases h; rfl

private theorem mapError_error {ε ε' α : Type} {f : ε → ε'} {run : Except ε α} {e : ε'}
    (h : run.mapError f = .error e) : ∃ inner, run = .error inner ∧ e = f inner := by
  cases run with
  | error inner => cases h; exact ⟨inner, rfl, rfl⟩
  | ok _ => cases h

/-- Elaborations read through variables, and a lambda's mode is never a bound
variable. -/
private structure Tame (elaboration : Expr InfTy) (lambdas : List PendingLambda) : Prop where
  vars : elaboration.NotesAreVars
  modes : ∀ lambda ∈ lambdas, ∃ n, lambda.mode.WF n

private theorem modes_under {lambdas : List PendingLambda} {step : ExprStep}
    (tame : ∀ lambda ∈ lambdas, ∃ n, lambda.mode.WF n) :
    ∀ lambda ∈ lambdas.map (·.under step), ∃ n, lambda.mode.WF n := by
  intro lambda mem
  obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp mem
  exact tame original originalMem

private theorem modes_append {left right : List PendingLambda}
    (first : ∀ lambda ∈ left, ∃ n, lambda.mode.WF n)
    (second : ∀ lambda ∈ right, ∃ n, lambda.mode.WF n) :
    ∀ lambda ∈ left ++ right, ∃ n, lambda.mode.WF n :=
  List.forall_mem_append.mpr ⟨first, second⟩

private theorem inferBranches_tame {sig : Signature} {eff : InfEff} {decl : DataDecl}
    {args : List InfTy} {resultTy : InfTy} {k : Nat} {ctx : Ctx Nat} {locals : Nat}
    (branches : List (Pattern × Source))
    (ih : ∀ branch ∈ branches, ∀ (k : Nat) (ctx : Ctx Nat) (locals : Nat) (eff : InfEff)
      (store : MStore) (result : Inferred),
      inferAt sig k ctx locals eff branch.2 store = .ok result →
      Tame result.elaboration result.pending.lambdas)
    {store : MStore} {out : ((List (Pattern × Expr InfTy) × MStore) × List TypeTree) × Pending}
    (run : inferBranches sig k ctx locals eff decl args resultTy branches store = .ok out) :
    Expr.NotesAreVarsBranches out.1.1.1 ∧ ∀ lambda ∈ out.2.lambdas, ∃ n, lambda.mode.WF n := by
  induction branches generalizing store out with
  | nil =>
      simp only [inferBranches] at run
      cases run
      exact ⟨by simp [Expr.NotesAreVarsBranches], by simp [Pending.empty]⟩
  | cons branch rest ihRest =>
      obtain ⟨pattern, body⟩ := branch
      simp only [inferBranches] at run
      obtain ⟨ctor, -, run⟩ := bind_ok run
      obtain ⟨bodyResult, bodyRun, run⟩ := bind_ok run
      obtain ⟨unified, -, run⟩ := bind_ok run
      obtain ⟨restOut, restRun, run⟩ := bind_ok run
      cases run
      have bodyTame := ih (pattern, body) (by simp) _ _ _ _ _ _ (mapError_ok bodyRun)
      have restTame := ihRest (fun b mem => ih b (List.mem_cons_of_mem _ mem))
        (mapError_ok restRun)
      refine ⟨?_, ?_⟩
      · simp only [Expr.NotesAreVarsBranches]
        exact ⟨bodyTame.vars, restTame.1⟩
      · refine modes_append (modes_under bodyTame.modes) ?_
        intro lambda mem
        obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp mem
        exact restTame.2 original originalMem

private theorem inferAt_tame {sig : Signature} (src : Source) :
    ∀ (k : Nat) (ctx : Ctx Nat) (locals : Nat) (eff : InfEff) (store : MStore)
      (result : Inferred), inferAt sig k ctx locals eff src store = .ok result →
      Tame result.elaboration result.pending.lambdas := by
  induction src using Expr.induction with
  | lit =>
      intro k ctx locals eff store result run
      simp only [inferAt] at run
      cases run
      exact ⟨by simp [Expr.NotesAreVars], by simp [Pending.empty]⟩
  | primOp | ctor | var =>
      intro k ctx locals eff store result run
      simp only [inferAt] at run
      obtain ⟨scheme, -, run⟩ := bind_ok run
      cases run
      exact ⟨by simp [Expr.NotesAreVars], by simp [Pending.instance]⟩
  | versioned =>
      intro k ctx locals eff store result run
      simp only [inferAt] at run
      cases run
  | lambda param written body ih =>
      intro k ctx locals eff store result run
      simp only [inferAt] at run
      obtain ⟨⟨paramTy, allocated⟩, -, run⟩ := bind_ok run
      rcases ite_eq_iff.mp run with ⟨-, run⟩ | ⟨illScoped, run⟩
      · cases run
      obtain ⟨-, -, run⟩ := bind_ok run
      obtain ⟨bodyResult, bodyRun, run⟩ := bind_ok run
      have bodyTame := ih _ _ _ _ _ _ (mapError_ok bodyRun)
      cases run
      refine ⟨by simpa [Expr.NotesAreVars] using bodyTame.vars, ?_⟩
      refine modes_append ?_ (modes_under bodyTame.modes)
      intro lambda mem
      simp only [List.mem_singleton] at mem
      subst mem
      have wf : written.WF k := Classical.byContradiction illScoped
      cases written with
      | var v => exact v.elim
      | borrow =>
          dsimp only
          split
          · exact ⟨0, trivial⟩
          · exact ⟨0, trivial⟩
      | own => exact ⟨0, trivial⟩
      | bvar index => exact absurd wf (Nat.not_lt_zero _)
      | rigid level => exact ⟨k, wf⟩
  | app function argument passing via ihf iha =>
      intro k ctx locals eff store result run
      simp only [inferAt] at run
      rcases ite_eq_iff.mp run with ⟨-, run⟩ | ⟨_, run⟩
      · cases run
      obtain ⟨-, -, run⟩ := bind_ok run
      obtain ⟨functionResult, functionRun, run⟩ := bind_ok run
      obtain ⟨argumentResult, argumentRun, run⟩ := bind_ok run
      have functionTame := ihf _ _ _ _ _ _ (mapError_ok functionRun)
      have argumentTame := iha _ _ _ _ _ _ (mapError_ok argumentRun)
      obtain ⟨unified, -, run⟩ := bind_ok run
      cases run
      refine ⟨by
        simp only [Expr.NotesAreVars]
        exact ⟨functionTame.vars, argumentTame.vars⟩, ?_⟩
      exact modes_append (modes_append (by simp) (modes_under functionTame.modes))
        (modes_under argumentTame.modes)
  | letIn ann rhs body ihr ihb =>
      intro k ctx locals eff store result run
      cases ann with
      | none =>
          simp only [inferAt] at run
          obtain ⟨rhsResult, rhsRun, run⟩ := bind_ok run
          obtain ⟨bodyResult, bodyRun, run⟩ := bind_ok run
          have rhsTame := ihr _ _ _ _ _ _ (mapError_ok rhsRun)
          have bodyTame := ihb _ _ _ _ _ _ (mapError_ok bodyRun)
          cases run
          refine ⟨by
            simp only [Expr.NotesAreVars]
            exact ⟨rhsTame.vars, bodyTame.vars⟩, ?_⟩
          exact modes_append (modes_under rhsTame.modes) (modes_under bodyTame.modes)
      | some ann =>
          simp only [inferAt] at run
          rcases ite_eq_iff.mp run with ⟨-, run⟩ | ⟨_, run⟩
          · cases run
          obtain ⟨-, -, run⟩ := bind_ok run
          obtain ⟨rhsResult, rhsRun, run⟩ := bind_ok run
          have rhsTame := ihr _ _ _ _ _ _ (mapError_ok rhsRun)
          obtain ⟨unified, -, run⟩ := bind_ok run
          obtain ⟨⟨calls, decided⟩, -, run⟩ := bind_ok run
          dsimp only at run
          rcases ite_eq_iff.mp run with ⟨-, run⟩ | ⟨_, run⟩
          · cases run
          obtain ⟨-, -, run⟩ := bind_ok run
          rcases ite_eq_iff.mp run with ⟨-, run⟩ | ⟨_, run⟩
          · cases run
          obtain ⟨-, -, run⟩ := bind_ok run
          obtain ⟨bodyResult, bodyRun, run⟩ := bind_ok run
          have bodyTame := ihb _ _ _ _ _ _ (mapError_ok bodyRun)
          cases run
          refine ⟨by
            simp only [Expr.NotesAreVars]
            exact ⟨rhsTame.vars, bodyTame.vars⟩, ?_⟩
          exact modes_append (modes_append (by simp) (modes_under rhsTame.modes))
            (modes_under bodyTame.modes)
  | fix self body ih =>
      intro k ctx locals eff store result run
      simp only [inferAt] at run
      obtain ⟨⟨selfTy, allocated⟩, -, run⟩ := bind_ok run
      obtain ⟨bodyResult, bodyRun, run⟩ := bind_ok run
      have bodyTame := ih _ _ _ _ _ _ (mapError_ok bodyRun)
      obtain ⟨unified, -, run⟩ := bind_ok run
      cases run
      refine ⟨by simpa [Expr.NotesAreVars] using bodyTame.vars, ?_⟩
      exact modes_append (by simp) (modes_under bodyTame.modes)
  | «match» scrutinee branches ih ihs =>
      intro k ctx locals eff store result run
      simp only [inferAt] at run
      obtain ⟨⟨first, _⟩, -, run⟩ := bind_ok run
      obtain ⟨decl, -, run⟩ := bind_ok run
      rcases ite_eq_iff.mp run with ⟨-, run⟩ | ⟨_, run⟩
      · cases run
      obtain ⟨-, -, run⟩ := bind_ok run
      rcases ite_eq_iff.mp run with ⟨-, run⟩ | ⟨_, run⟩
      · cases run
      obtain ⟨-, -, run⟩ := bind_ok run
      obtain ⟨scrutineeResult, scrutineeRun, run⟩ := bind_ok run
      have scrutineeTame := ih _ _ _ _ _ _ (mapError_ok scrutineeRun)
      obtain ⟨unified, -, run⟩ := bind_ok run
      obtain ⟨⟨⟨⟨branchesElab, final⟩, branchTypes⟩, branchPending⟩, branchRun, run⟩ := bind_ok run
      have branchTame := inferBranches_tame branches ihs branchRun
      cases run
      refine ⟨by
        simp only [Expr.NotesAreVars]
        exact ⟨scrutineeTame.vars, branchTame.1⟩, ?_⟩
      exact modes_append (modes_append (by simp [Pending.instance])
        (modes_under scrutineeTame.modes)) branchTame.2

private theorem notesAreVars_mapAnn {A B : Type} (f : A → B) (expr : Expr A)
    (vars : expr.NotesAreVars) : (expr.mapAnn f).NotesAreVars := by
  induction expr using Expr.induction with
  | lit | primOp | ctor | var | versioned => simp [Expr.mapAnn, Expr.NotesAreVars]
  | lambda param mode body ih =>
      simp only [Expr.NotesAreVars, Expr.mapAnn] at vars ⊢
      exact ih vars
  | app function argument passing via ihf iha ihv =>
      cases via with
      | db db =>
          simp only [Expr.NotesAreVars, Expr.mapAnn] at vars ⊢
          obtain ⟨hf, ha, index, rfl⟩ := vars
          exact ⟨ihf hf, iha ha, index, by simp [Expr.mapAnn]⟩
      | _ =>
          simp only [Expr.NotesAreVars, Expr.mapAnn] at vars ⊢
          exact ⟨ihf vars.1, iha vars.2⟩
  | letIn ann rhs body ihr ihb =>
      simp only [Expr.NotesAreVars, Expr.mapAnn] at vars ⊢
      exact ⟨ihr vars.1, ihb vars.2⟩
  | fix self body ih =>
      simp only [Expr.NotesAreVars, Expr.mapAnn] at vars ⊢
      exact ih vars
  | «match» scrutinee branches ih ihs =>
      simp only [Expr.NotesAreVars, Expr.mapAnn, Expr.mapAnnBranches_eq] at vars ⊢
      refine ⟨ih vars.1, ?_⟩
      have tail := vars.2
      clear ih vars
      induction branches with
      | nil => simp [Expr.NotesAreVarsBranches]
      | cons branch rest ihRest =>
          obtain ⟨pattern, body⟩ := branch
          simp only [Expr.NotesAreVarsBranches, List.map_cons] at tail ⊢
          exact ⟨ihs (pattern, body) (by simp) tail.1,
            ihRest (fun b mem => ihs b (List.mem_cons_of_mem _ mem)) tail.2⟩

/-! ## The run of `inferIn` -/

private theorem Ctx.realize_map_lift (ctx : Ctx Empty) (valuation : Valuation) :
    Ctx.realize (ctx.map Scheme.lift) valuation = ctx := by
  have : ∀ scheme : Scheme Empty,
      (scheme.lift : Scheme Nat).realize valuation = scheme := by
    intro scheme
    obtain ⟨arity, effects, modes, body⟩ := scheme
    change (⟨arity, effects, modes, (body.lift : InfTy).realize valuation⟩ : Scheme Empty) = _
    rw [Ty.realize_lift]
  unfold Ctx.realize
  rw [List.map_map]
  conv => rhs; rw [← List.map_id ctx]
  exact List.map_congr_left fun scheme _ => this scheme

private theorem inferPre_start {k : Nat} {ctx : Ctx Empty} (ctxWF : ctx.WF k) :
    InferPre k (ctx.map Scheme.lift) ctx.length .pure [] := by
  have noVars : ∀ scheme ∈ ctx.map (Scheme.lift : Scheme Empty → Scheme Nat),
      scheme.body.vars = [] := by
    intro scheme mem
    obtain ⟨original, -, rfl⟩ := List.mem_map.mp mem
    exact Ty.vars_lift _
  have noSplit : ∀ scheme ∈ ctx.map (Scheme.lift : Scheme Empty → Scheme Nat),
      scheme.body.typeVars = [] ∧ scheme.body.effectVars = [] ∧ scheme.body.modeVars = [] := by
    intro scheme mem
    obtain ⟨original, -, rfl⟩ := List.mem_map.mp mem
    refine ⟨?_, ?_, ?_⟩ <;> refine List.eq_nil_iff_forall_not_mem.mpr fun v h => ?_
    all_goals
      have : v ∈ (original.lift : Scheme Nat).body.vars := by
        first
          | exact Ty.mem_vars_of_split (.inl h)
          | exact Ty.mem_vars_of_split (.inr (.inl h))
          | exact Ty.mem_vars_of_split (.inr (.inr h))
      change v ∈ (original.body.lift : InfTy).vars at this
      rw [Ty.vars_lift] at this
      simp at this
  constructor
  · exact MStore.safe_nil
  · intro scheme mem
    obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp mem
    exact Ty.scoped_lift.mpr (ctxWF original originalMem)
  · intro scheme mem id h
    rw [noVars scheme mem] at h
    simp at h
  · intro scheme mem id h
    rw [noVars scheme mem] at h
    simp at h
  · intro scheme mem
    obtain ⟨h1, h2, h3⟩ := noSplit scheme mem
    exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩
  · simp
  · trivial
  · intro id h; simp [Eff.vars] at h
  · intro id h; simp [Eff.vars] at h
  · exact ⟨by simp [Eff.typeVars], by simp [Eff.effectVars], by simp [Eff.modeVars]⟩

private theorem firstProblem_ok {α : Type} {path : α → List ExprStep}
    {problem : α → Option InferErrorReason} {items : List α}
    (run : firstProblem path problem items = .ok ()) : ∀ item ∈ items, problem item = none := by
  unfold firstProblem at run
  split at run
  · cases run
  rename_i h
  intro item mem
  have := List.findSome?_eq_none_iff.mp h item mem
  simpa using this

private theorem firstProblem_error {α : Type} {path : α → List ExprStep}
    {problem : α → Option InferErrorReason} {items : List α} {error : InferError}
    (run : firstProblem path problem items = .error error) :
    ∃ item ∈ items, problem item = some error.reason := by
  unfold firstProblem at run
  split at run
  · rename_i e h
    cases run
    obtain ⟨item, mem, found⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨reason, hr, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨item, mem, hr⟩
  · cases run

private theorem inRecursion_ambiguity (error : InferError) :
    error.inRecursion.reason.IsAmbiguity ↔ error.reason.IsAmbiguity := by
  unfold InferError.inRecursion
  split
  · rename_i h
    dsimp only
    split
    · rw [h]; exact Iff.rfl
    · rfl
  · rfl

/-- What a run of `inferAt` and the deciding of its calls give. -/
private structure Decided (sig : Signature) (k : Nat) (ctx : Ctx Empty) (src : Source)
    (result : Inferred) (calls : List PendingCall) (store : MStore) : Prop where
  post : InferPost sig k (ctx.map Scheme.lift) ctx.length .pure src [] result
  tame : Tame result.elaboration result.pending.lambdas
  solves : result.store.Solves store
  same : List.Forall₂ PendingCall.SameCall result.pending.calls calls
  settled : ∀ call ∈ calls, call.Settled sig store
  stuck : ∀ call ∈ calls, call.Stuck sig store
  inStore : ∀ call ∈ calls, call.InStore sig store
  models : ∀ valuation notes, result.store.Models valuation →
    CallsOk sig valuation result.pending.calls notes → store.Models valuation

private theorem inferAt_post {sig : Signature} {k : Nat} {ctx : Ctx Empty} {src : Source}
    {result : Inferred} (ctxWF : ctx.WF k)
    (run : inferAt sig k (ctx.map Scheme.lift) ctx.length .pure src [] = .ok result) :
    InferPost sig k (ctx.map Scheme.lift) ctx.length .pure src [] result := by
  have h := inferAt_spec (sig := sig) (src := src) (inferPre_start ctxWF)
  simpa only [InferSpec, run] using h

private theorem sorted_solves {store later : MStore} (solves : store.Solves later) {ty : InfTy}
    (sorted : ty.WellSorted store) : ty.WellSorted later :=
  ⟨fun v h => (solves.sorts v).trans (sorted.1 v h),
    fun v h => (solves.sorts v).trans (sorted.2.1 v h),
    fun v h => (solves.sorts v).trans (sorted.2.2 v h)⟩

private theorem effSorted_solves {store later : MStore} (solves : store.Solves later)
    {effect : InfEff} (sorted : effect.WellSorted store) : effect.WellSorted later :=
  ⟨fun v h => (solves.sorts v).trans (sorted.1 v h),
    fun v h => (solves.sorts v).trans (sorted.2.1 v h),
    fun v h => (solves.sorts v).trans (sorted.2.2 v h)⟩

private theorem allocated_solves {store later : MStore} (solves : store.Solves later) {ty : InfTy}
    (allocated : ty.Allocated store) : ty.Allocated later :=
  fun v h => solves.length ▸ allocated v h

private theorem call_solves {sig : Signature} {store later : MStore}
    (solves : store.Solves later) {call decided : PendingCall}
    (same : PendingCall.SameCall call decided) (inStore : call.InStore sig store) :
    decided.InStore sig later := by
  unfold PendingCall.SameCall at same
  rw [← same]
  obtain ⟨mode, effect, argumentTy, locals, eff, lendable, localsDb⟩ := inStore
  exact
    { mode := ⟨fun v h => solves.length ▸ mode.1 v h,
        fun v h => (solves.sorts v).trans (mode.2.1 v h), mode.2.2⟩
      effect := ⟨fun v h => solves.length ▸ effect.1 v h,
        effSorted_solves solves effect.2.1, effect.2.2⟩
      argumentTy := ⟨allocated_solves solves argumentTy.1, sorted_solves solves argumentTy.2⟩
      locals := fun ty h =>
        ⟨allocated_solves solves (locals ty h).1, sorted_solves solves (locals ty h).2⟩
      eff := ⟨fun v h => solves.length ▸ eff.1 v h, effSorted_solves solves eff.2⟩
      lendable := lendable
      localsDb := localsDb }

private theorem decided_of {sig : Signature} {k : Nat} {ctx : Ctx Empty} {src : Source}
    {result : Inferred} {calls : List PendingCall} {store : MStore} (ctxWF : ctx.WF k)
    (run : inferAt sig k (ctx.map Scheme.lift) ctx.length .pure src [] = .ok result)
    (decide : decideCalls sig result.pending.calls result.store = .ok (calls, store)) :
    Decided sig k ctx src result calls store := by
  have post := inferAt_post ctxWF run
  have spec := decideCalls_spec post.safe post.callsInStore post.callsSettled
  rw [decide] at spec
  obtain ⟨solves, same, settled, models⟩ := spec
  refine ⟨post, inferAt_tame _ _ _ _ _ _ _ run, solves, same, settled,
    decideCalls_stuck decide, ?_, models⟩
  intro call mem
  have : ∀ {before after : List PendingCall},
      List.Forall₂ PendingCall.SameCall before after → ∀ c ∈ after,
        ∃ b ∈ before, PendingCall.SameCall b c := by
    intro before after h
    induction h with
    | nil => simp
    | cons head _ ih =>
        intro c mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨_, by simp, head⟩
        · obtain ⟨b, hb, s⟩ := ih c mem
          exact ⟨b, List.mem_cons_of_mem _ hb, s⟩
  obtain ⟨original, originalMem, s⟩ := this same call mem
  exact call_solves solves s (post.callsInStore original originalMem)

private theorem SameCall.realize {call decided : PendingCall}
    (same : PendingCall.SameCall call decided) (valuation : Valuation) :
    call.realize valuation = decided.realize valuation := by
  unfold PendingCall.SameCall at same
  rw [← same]
  rfl

/-- The notes that `inferIn` writes. -/
private abbrev notesOf (sig : Signature) (store : MStore) (calls : List PendingCall) :
    List Note :=
  calls.map (·.note sig (defaulted store))

/-- The checks of `inferIn` that run before the defaults. -/
private structure Checked (sig : Signature) (result : Inferred) (calls : List PendingCall)
    (store : MStore) : Prop where
  calls : ∀ call ∈ calls, call.open? sig store = none
  types : ∀ pending ∈ result.pending.types, pending.problem sig store = none
  lambdas : ∀ lambda ∈ result.pending.lambdas, lambda.problem sig store = none

/-- What passes the checks elaborates, under a default valuation. -/
private theorem elaborates_default {sig : Signature} {k : Nat} {ctx : Ctx Empty} {src : Source}
    {result : Inferred} {calls : List PendingCall} {store : MStore}
    (decided : Decided sig k ctx src result calls store) (ctxOk : ctx.ModesOk sig)
    (checked : Checked sig result calls store) {u : Valuation} (d : store.Defaulted u)
    (plain : store.Plain u) :
    Elaborates sig k ctx ctx.length .pure src
      (result.realize u (notesOf sig store calls)) (result.ty.realize u) := by
  have post := decided.post
  have solves := decided.solves
  have pendingOk : result.pending.Ok sig u (notesOf sig store calls) := by
    refine ⟨?_, ?_, ?_⟩
    · have : ∀ {before after : List PendingCall},
          List.Forall₂ PendingCall.SameCall before after →
          (∀ c ∈ after, (c.realize u).Ok sig (c.note sig (defaulted store))) →
          CallsOk sig u before (notesOf sig store after) := by
        intro before after h
        induction h with
        | nil => intro _; exact .nil
        | cons head _ ih =>
            intro ok
            refine .cons ?_ (ih fun c mem => ok c (List.mem_cons_of_mem _ mem))
            rw [SameCall.realize head]
            exact ok _ (by simp)
      refine this decided.same fun c mem => ?_
      rw [note_defaulted]
      exact call_ok solves.safe d plain (decided.inStore c mem) (decided.settled c mem)
        (checked.calls c mem)
    · intro pending mem
      exact types_ok solves.safe d plain
        (fun ty h => sorted_solves solves (post.typesInStore pending mem ty h).2)
        (checked.types pending mem)
    · intro lambda mem
      have inStore := post.lambdasInStore lambda mem
      refine lambda_ok solves.safe d plain ?_ (decided.tame.modes lambda mem)
        (checked.lambdas lambda mem)
      exact ⟨⟨fun v h => solves.length ▸ inStore.mode.1 v h,
          fun v h => (solves.sorts v).trans (inStore.mode.2 v h)⟩,
        ⟨allocated_solves solves inStore.paramTy.1, sorted_solves solves inStore.paramTy.2⟩,
        inStore.written⟩
  have sound := (post.sound u (solves.models u d.models)).2 _
    (by rwa [Ctx.realize_map_lift]) pendingOk
  rw [Ctx.realize_map_lift] at sound
  exact sound

/-- Every typing is a realization of what was inferred. -/
private theorem principal_decided {sig : Signature} {k : Nat} {ctx : Ctx Empty} {src : Source}
    {result : Inferred} {calls : List PendingCall} {store : MStore}
    (decided : Decided sig k ctx src result calls store) (ctxOk : ctx.ModesOk sig)
    {elaboration : Elab} {ty : SemTy}
    (typing : Typing sig k ctx ctx.length .pure src elaboration ty) :
    ∃ w notes, store.Models w ∧ result.pending.Ok sig w notes ∧
      result.realize w notes = elaboration ∧ result.ty.realize w = ty := by
  obtain ⟨start, startModels⟩ := MStore.has_model MStore.safe_nil
  obtain ⟨w, notes, models, -, ok, helab, hty⟩ :=
    decided.post.principal start startModels (by rw [Ctx.realize_map_lift]; exact ctxOk)
      elaboration ty (by rw [Ctx.realize_map_lift]; exact typing)
  exact ⟨w, notes, decided.models w notes models ok.calls, ok, helab, hty⟩

private theorem lambda_modes {sig : Signature} {k : Nat} {ctx : Ctx Empty} {src : Source}
    {result : Inferred} {calls : List PendingCall} {store : MStore}
    (decided : Decided sig k ctx src result calls store) {u : Valuation}
    (d : store.Defaulted u) :
    result.pending.lambdas.map (fun lambda =>
        ((defaulted store).applyMode lambda.mode).ground.getD .borrow) =
      result.pending.lambdas.map (·.mode.realize u) := by
  refine List.map_congr_left fun lambda mem => ?_
  exact Mode.defaults_ground decided.solves.safe
    (fun v h => (decided.solves.sorts v).trans ((decided.post.lambdasInStore lambda mem).mode.2 v h))
    d

/-! ## A type that the program leaves undetermined -/

/-- No type is below two that differ at a type metavariable. -/
private theorem no_lower {w first second : Valuation} {v : Nat}
    (firstIs : first.ty v = .prim .int ∨ first.ty v = .prim .char)
    (secondIs : second.ty v = .prim .int ∨ second.ty v = .prim .char)
    (differ : first.ty v ≠ second.ty v) :
    (ty : InfTy) → v ∈ ty.typeVars → (ty.realize w).Le (ty.realize first) →
      (ty.realize w).Le (ty.realize second) → False
  | .var id, mem, le, le' => by
      simp only [Ty.typeVars, List.mem_singleton] at mem
      subst mem
      change Ty.Le (w.ty v) (first.ty v) at le
      change Ty.Le (w.ty v) (second.ty v) at le'
      apply differ
      generalize w.ty v = x at le le'
      rcases firstIs with h | h <;> rcases secondIs with h' | h' <;> rw [h] at le <;>
        rw [h'] at le' <;> rw [h, h'] <;> cases le <;> cases le'
  | .arrow domain mode effect codomain, mem, le, le' => by
      change Ty.Le (.arrow (domain.realize w) (mode.realize w) (effect.realize w)
          (codomain.realize w))
        (.arrow (domain.realize first) (mode.realize first) (effect.realize first)
          (codomain.realize first)) at le
      change Ty.Le (.arrow (domain.realize w) (mode.realize w) (effect.realize w)
          (codomain.realize w))
        (.arrow (domain.realize second) (mode.realize second) (effect.realize second)
          (codomain.realize second)) at le'
      cases le with
      | arrow ld _ le lc =>
          cases le' with
          | arrow ld' _ le' lc' =>
              simp only [Ty.typeVars, List.mem_append] at mem
              rcases mem with (mem | mem) | mem
              · exact no_lower firstIs secondIs differ domain mem ld ld'
              · cases effect with
                | pure | bvar _ | rigid _ | var _ => simp [Eff.typeVars] at mem
                | reads version =>
                    have inside : ∀ {a b : SemTy}, Eff.Le (.reads a) (.reads b) → a.Le b := by
                      intro a b h
                      cases h with
                      | refl => exact Ty.Le.refl _
                      | reads h => exact h
                    exact no_lower firstIs secondIs differ version mem (inside le) (inside le')
              · exact no_lower firstIs secondIs differ codomain mem lc lc'
  | .app function argument, mem, le, le' => by
      change Ty.Le (.app (function.realize w) (argument.realize w))
        (.app (function.realize first) (argument.realize first)) at le
      change Ty.Le (.app (function.realize w) (argument.realize w))
        (.app (function.realize second) (argument.realize second)) at le'
      cases le with
      | app lf la =>
          cases le' with
          | app lf' la' =>
              simp only [Ty.typeVars, List.mem_append] at mem
              rcases mem with mem | mem
              · exact no_lower firstIs secondIs differ function mem lf lf'
              · exact no_lower firstIs secondIs differ argument mem la la'
  | .prim _, mem, _, _ | .con _, mem, _, _ | .bvar _, mem, _, _ | .rigid _, mem, _, _ => by
      simp [Ty.typeVars] at mem

/-- A type that is not ground after the defaults has a type metavariable,
which two default valuations can tell apart. -/
private theorem two_defaults {store : MStore} (safe : store.Safe) {ty : InfTy}
    (sorted : ty.WellSorted store) (bad : ((defaulted store).apply ty).ground = none) :
    ∃ first second v, store.Defaulted first ∧ store.Plain first ∧ store.Defaulted second ∧
      store.Plain second ∧ v ∈ (store.apply ty).typeVars ∧ first.ty v ≠ second.ty v ∧
      (first.ty v = .prim .int ∨ first.ty v = .prim .char) ∧
      (second.ty v = .prim .int ∨ second.ty v = .prim .char) := by
  have opens := MStore.open_apply safe sorted
  obtain ⟨v, mem⟩ : ∃ v, v ∈ (store.apply ty).typeVars := by
    apply Classical.byContradiction
    intro none'
    obtain ⟨w, h⟩ := List.exists_mem_of_ne_nil _ (Ty.ground_eq_none.mp bad)
    rw [defaulted_apply] at h
    rcases Ty.mem_vars_bind.mp h with ⟨u, hu, -⟩ | ⟨u, hu, h⟩ | ⟨u, hu, h⟩
    · exact none' ⟨u, hu⟩
    · change w ∈ (if store.Open .effect u then (.pure : InfEff) else .var u).vars at h
      rw [if_pos (opens.2.1 u hu)] at h
      simp [Eff.vars] at h
    · change w ∈ (if store.Open .mode u then (.borrow : InfMode) else .var u).vars at h
      rw [if_pos (opens.2.2 u hu)] at h
      simp [Mode.vars] at h
  have isOpen := opens.1 v mem
  obtain ⟨first, d, plain⟩ := MStore.exists_plain safe
  obtain ⟨l1, l2, l3, sort, -⟩ := isOpen.lookups
  obtain ⟨second, models, different, value, others⟩ :=
    MStore.Models.exists_different safe d.models l1 l2 l3 sort
  have keep : ∀ u s, store.Open s u → u ≠ v → second u = first u := by
    intro u s o ne
    obtain ⟨k1, k2, k3, -, -⟩ := o.lookups
    exact others u k1 k2 k3 ne
  have notSort : ∀ u s, store.Open s u → s ≠ .type → u ≠ v := by
    rintro u s o ne rfl
    exact ne (Option.some.inj (o.lookups.2.2.2.1.symm.trans sort))
  have d' : store.Defaulted second :=
    ⟨models, fun u o => (keep u _ o (notSort u _ o (by simp))).trans (d.eff u o),
      fun u o => (keep u _ o (notSort u _ o (by simp))).trans (d.mode u o)⟩
  have plain' : store.Plain second := by
    intro u o
    by_cases same : u = v
    · subst same; exact value
    · rw [keep u _ o same]; exact plain u o
  have isPrim : ∀ {u : Valuation}, store.Plain u →
      u.ty v = .prim .int ∨ u.ty v = .prim .char := by
    intro u p
    rcases p v isOpen with h | h
    · exact .inl (by simp [Valuation.ty, h, SSolution.tyOf])
    · exact .inr (by simp [Valuation.ty, h, SSolution.tyOf])
  refine ⟨first, second, v, d, plain, d', plain', mem, ?_, isPrim plain, isPrim plain'⟩
  intro equal
  apply different
  rcases plain v isOpen with h | h <;> rcases value with h' | h' <;>
    simp [Valuation.ty, h, h', SSolution.tyOf] at equal <;> rw [h, h']

/-- If a type that is recorded stays undetermined, no typing is below all the
others. -/
private theorem undetermined_absurd {store : MStore} (safe : store.Safe) {ty : InfTy}
    (sorted : ty.WellSorted store) (bad : ((defaulted store).apply ty).ground = none)
    {w : Valuation} (models : store.Models w)
    (below : ∀ u, store.Defaulted u → store.Plain u → (ty.realize w).Le (ty.realize u)) :
    False := by
  obtain ⟨first, second, v, d, plain, d', plain', mem, differ, isFirst, isSecond⟩ :=
    two_defaults safe sorted bad
  have le := below first d plain
  have le' := below second d' plain'
  rw [← d.models.realize_apply ty, ← models.realize_apply ty] at le
  rw [← d'.models.realize_apply ty, ← models.realize_apply ty] at le'
  exact no_lower isFirst isSecond differ _ mem le le'

/-! ## The end of inference -/

theorem inferIn_ok {sig : Signature} {ctx : Ctx Empty} {src : Source} {result : InferenceResult}
    {types : TypeTree} (ctxWF : ctx.WF k) (ctxOk : ctx.ModesOk sig)
    (run : inferIn sig k ctx src = .ok (result, types)) : IsLeastTyping sig k ctx src result := by
  unfold inferIn at run
  replace run := mapError_ok run
  obtain ⟨internal, inferRun, run⟩ := bind_ok run
  dsimp only at run
  obtain ⟨⟨calls, store⟩, decideRun, run⟩ := bind_ok run
  dsimp only at run
  obtain ⟨⟨⟩, openRun, run⟩ := bind_ok run
  obtain ⟨⟨⟩, typesRun, run⟩ := bind_ok run
  obtain ⟨⟨⟩, lambdasRun, run⟩ := bind_ok run
  cases tyGround : ((defaulted store).apply internal.ty).ground with
  | none =>
      simp only [defaulted] at tyGround
      simp [tyGround, Option.getDM, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at run
  | some ty =>
  cases elabGround : ((defaulted store).applyElab internal.elaboration).traverseAnn
      Ty.ground with
  | none =>
      simp only [defaulted] at tyGround elabGround
      simp [tyGround, elabGround, Option.getDM, bind, Except.bind, pure, Except.pure, throw,
        throwThe, MonadExceptOf.throw] at run
  | some ground =>
  simp only [defaulted] at tyGround elabGround
  simp only [tyGround, elabGround, Option.getDM] at run
  obtain ⟨_, tyEq, run⟩ := bind_ok run
  cases tyEq
  obtain ⟨_, elabEq, run⟩ := bind_ok run
  cases elabEq
  obtain ⟨⟨⟩, argumentRun, run⟩ := bind_ok run
  cases run
  have decided := decided_of ctxWF inferRun decideRun
  have checked : Checked sig internal calls store :=
    ⟨firstProblem_ok openRun, firstProblem_ok typesRun, firstProblem_ok lambdasRun⟩
  have post := decided.post
  have solves := decided.solves
  have vars := decided.tame.vars
  -- The result is the realization of what was inferred, under every default
  -- valuation.
  have isResult : ∀ u, store.Defaulted u →
      internal.realize u (notesOf sig store calls) =
          ground.fill (notesOf sig store calls)
            (internal.pending.lambdas.map fun lambda =>
              ((defaulted store).applyMode lambda.mode).ground.getD .borrow) ∧
        internal.ty.realize u = ty := by
    intro u d
    refine ⟨?_, d.realize_ground tyGround⟩
    unfold Inferred.realize
    rw [d.realize_elab elabGround, lambda_modes decided d]
  obtain ⟨u, d, plain⟩ := MStore.exists_plain solves.safe
  constructor
  · have elaborates := elaborates_default decided ctxOk checked d plain
    rwa [(isResult u d).1, (isResult u d).2] at elaborates
  intro elaboration other typing
  obtain ⟨w, notes, models, ok, rfl, rfl⟩ := principal_decided decided ctxOk typing
  obtain ⟨low, lowD, lowLe⟩ := MStore.Models.lower solves.safe models
  have annsLe : ∀ ann : InfTy, ann.Allocated internal.store →
      (ann.realize low).Le (ann.realize w) := fun ann allocated =>
    Ty.realize_le fun id mem => lowLe id (solves.length ▸ allocated id mem)
  change Expr.Le (ground.fill _ _) _ ∧ Ty.Le ty _
  rw [← (isResult low lowD).1, ← (isResult low lowD).2]
  refine ⟨?_, annsLe _ post.tyAllocated⟩
  unfold Inferred.realize
  have counts : ∀ {before after : List PendingCall} {right : List Note},
      List.Forall₂ PendingCall.SameCall before after → CallsOk sig w before right →
      (∀ c ∈ after, ∀ note, (c.realize w).Ok sig note →
        (c.note sig (defaulted store)).1.Le note.1 ∧
          ((c.note sig (defaulted store)).2 = .pure ∨
            (c.note sig (defaulted store)).2 = note.2)) →
      List.Forall₂ (fun (left right : Note) => left.1.Le right.1 ∧
        (left.2 = .pure ∨ left.2 = right.2)) (notesOf sig store after) right := by
    intro before after right same
    induction same generalizing right with
    | nil => intro h _; cases h; exact .nil
    | cons head _ ih =>
        intro h le
        cases h with
        | cons first rest =>
            rw [SameCall.realize head] at first
            exact .cons (le _ (by simp) _ first)
              (ih rest fun c mem => le c (List.mem_cons_of_mem _ mem))
  have notesLe := counts decided.same ok.calls (by
    intro c mem note right
    rw [note_defaulted]
    exact call_le (types := internal.pending.types) models (decided.inStore c mem)
      (decided.settled c mem) (firstProblem_ok argumentRun c mem) ok.types right)
  refine Expr.fill_le (fun ann mem => annsLe ann (post.annsAllocated ann mem)) vars ?_ ?_
    notesLe ?_
  · rw [notesOf, List.length_map, ← decided.same.length_eq, post.callCount]
  · rw [List.length_map, post.lambdaCount]
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro lambda mem
    have mode := (post.lambdasInStore lambda mem).mode
    cases h : lambda.mode with
    | var v => exact (lowLe v (solves.length ▸ mode.1 v (by rw [h]; simp [Mode.vars]))).2.2
    | _ => exact .refl

/-- Without affine types, a call that is still open has no right notes. -/
private theorem call_bad {sig : Signature} {store : MStore} {u : Valuation}
    (models : store.Models u) {call : PendingCall} (inStore : call.InStore sig store)
    (stuck : call.Stuck sig store) (none' : sig.NoAffine) {reason : InferErrorReason}
    (bad : call.open? sig store = some reason) : ¬ ∃ note, (call.realize u).Ok sig note := by
  rintro ⟨⟨passing, via⟩, passes, -⟩
  dsimp only at passes
  have borrows : (store.applyMode call.mode).realize u = .borrow := by
    rw [models.realize_applyMode]
    cases passes with
    | free _ borrow => exact borrow
    | given affine => exact absurd affine (none'.ty _)
    | lent _ _ borrow => exact borrow
    | «at» lendable => exact absurd (inStore.lendable lendable).1 none'.noDb
  unfold PendingCall.open? at bad
  simp only [orElse_some] at bad
  rcases bad with bad | ⟨-, bad⟩
  · split at bad
    · cases bad
    split at bad
    · cases bad
    · cases bad
    · rename_i undecided _ _ notBorrow notVar
      have := stuck.argument (by simpa using undecided)
      unfold PendingCall.decideArgument at this
      dsimp only at this
      split at this
      · rename_i unknown
        cases h : store.applyMode call.mode with
        | borrow => exact notBorrow unknown h
        | var v => exact notVar v unknown h
        | _ => rw [h] at borrows; cases borrows
      · cases h : store.unifyMode call.mode .borrow with
        | error e => rw [h] at this; cases this
        | ok result => rw [h] at this; cases this
      · rename_i known
        exact none'.ty _ ((affine_of_affinity u _ known).mpr rfl)
  · split at bad
    · cases bad
    rename_i undecided
    have undecided : call.via = none := by simpa using undecided
    have through := stuck.via undecided
    -- No local could be a db, so which db it reads through is decided.
    have noLocal : ∀ ty ∈ call.locals, ty = none := by
      intro ty mem
      cases ty with
      | none => rfl
      | some ty => exact absurd (inStore.localsDb ty mem) none'.noDb
    have catcher : ∀ version (locals : List (Option InfTy)) index,
        (∀ ty ∈ locals, ty = none) → findCatcher store version locals index = .none := by
      intro version locals
      induction locals with
      | nil => intro _ _; rfl
      | cons ty rest ih =>
          intro index all
          obtain rfl := all ty List.mem_cons_self
          exact ih _ fun ty mem => all ty (List.mem_cons_of_mem _ mem)
    unfold PendingCall.decideVia at through
    split at bad
    · cases bad
    · cases bad
    · rename_i notPure notVar
      split at through
      · rename_i h; exact notPure h
      · rw [catcher _ _ _ noLocal] at through
        dsimp only at through
        cases h : call.ambient store (.reads _) with
        | error e => rw [h] at through; cases through
        | ok result => rw [h] at through; cases through
      · rename_i h; exact notVar _ h
      · cases h : call.ambient store _ with
        | error e => rw [h] at through; cases through
        | ok result => rw [h] at through; cases through

/-! ### What is ambiguous is ambiguous -/

/-- If a model of the final store clashes with the least typing, the program is
ambiguous. -/
private theorem ambiguous_of {sig : Signature} {k : Nat} {ctx : Ctx Empty} {src : Source}
    {result : Inferred} {calls : List PendingCall} {store : MStore}
    (decided : Decided sig k ctx src result calls store) {least : InferenceResult}
    {w : Valuation} {notes : List Note} (models : store.Models w)
    (ok : result.pending.Ok sig w notes) (elab_ : result.realize w notes = least.elaboration)
    (ty : result.ty.realize w = least.ty) {other : Valuation} (otherModels : store.Models other)
    (clash : (Pending.checks { result.pending with calls } w notes).Clash sig
      (Pending.checks { result.pending with calls } other notes)) :
    Ambiguous sig k ctx src least := by
  have length : notes.length = calls.length :=
    ok.calls.length_eq.symm.trans decided.same.length_eq
  have checksEq : ∀ (v : Valuation) notes, Pending.checks { result.pending with calls } v notes =
      result.pending.checks v notes := by
    intro v notes
    have go : ∀ {before after : List PendingCall},
        List.Forall₂ PendingCall.SameCall before after →
          after.map (·.realize v) = before.map (·.realize v) := by
      intro before after h
      induction h with
      | nil => rfl
      | cons head _ ih => rw [List.map_cons, List.map_cons, ih, SameCall.realize head]
    simp only [Pending.checks, go decided.same]
  have loose : ∀ v notes, store.Models v → notes.length = calls.length →
      LooseTyping sig k ctx ctx.length .pure src (result.realize v notes)
        (Pending.checks { result.pending with calls } v notes) (result.ty.realize v) := by
    intro v notes models length
    have typed := decided.post.loose v (decided.solves.models v models) notes
      (length.trans decided.same.length_eq.symm)
    rw [Ctx.realize_map_lift] at typed
    rw [checksEq]
    exact typed
  refine ⟨Pending.Family { result.pending with calls } store, _, ?_,
    ty ▸ elab_ ▸ loose w notes models length, checksEq w notes ▸ Pending.checks_hold ok,
    contested_models decided.solves.safe decided.inStore decided.settled decided.stuck models
      length, _, ⟨other, notes, otherModels, length, rfl⟩, clash⟩
  rintro _ ⟨v, notes', models', length', rfl⟩
  exact ⟨_, _, loose v notes' models' length'⟩

/-- A call that is still open clashes. -/
private theorem open_clash {sig : Signature} {store : MStore} (safe : store.Safe)
    {pending : Pending} {call : PendingCall} (mem : call ∈ pending.calls)
    (inStore : call.InStore sig store) (stuck : call.Stuck sig store) {w : Valuation}
    (models : store.Models w) {notes : List Note} (length : notes.length = pending.calls.length)
    {reason : InferErrorReason} (bad : call.open? sig store = some reason) :
    ∃ other, store.Models other ∧
      (pending.checks w notes).Clash sig (pending.checks other notes) := by
  obtain ⟨index, at_⟩ := List.getElem?_of_mem mem
  have found : ∀ v, (pending.checks v notes).call? index = some (call.realize v) := by
    intro v
    rw [Pending.checks_call? length, at_]
    rfl
  unfold PendingCall.open? at bad
  simp only [orElse_some] at bad
  rcases bad with bad | ⟨-, bad⟩
  · split at bad
    · cases bad
    rename_i undecided
    obtain ⟨unknown, other, otherModels, differs⟩ := argument_contested safe inStore
      (stuck.argument (by simpa using undecided)) models
    refine ⟨other, otherModels, .owned (found w) (found other) ?_ differs⟩
    change ¬ (call.mode.realize w).IsBorrow
    rw [← models.realize_applyMode]
    split at bad
    · cases bad
    · cases bad
    · rename_i notBorrow notVar
      cases h : store.applyMode call.mode with
      | borrow => exact absurd h (notBorrow unknown)
      | var v => exact absurd h (notVar v unknown)
      | _ => exact id
  · split at bad
    · cases bad
    rename_i undecided
    obtain ⟨other, otherModels, differs⟩ := reading_contested safe inStore
      (stuck.via (by simpa using undecided)) models
    refine ⟨other, otherModels, .read (found w) (found other) ?_ differs⟩
    change call.effect.realize w ≠ .pure
    rw [← models.realize_applyEff]
    split at bad
    · cases bad
    · cases bad
    · rename_i notPure notVar
      cases h : store.applyEff call.effect with
      | pure => exact absurd h notPure
      | var v => exact absurd h (notVar v)
      | _ => intro contra; cases contra

/-- A model that gives the unsolved `?v` another type constructor than `w`. -/
private theorem other_head {store : MStore} (safe : store.Safe) {v : Nat}
    (isOpen : store.Open .type v) {w : Valuation} (models : store.Models w) :
    ∃ other, store.Models other ∧ (other.ty v).head? ≠ (w.ty v).head? := by
  obtain ⟨id, differs⟩ : ∃ id : DeclId, (Ty.con id : SemTy).head? ≠ (w.ty v).head? := by
    by_cases h : (w.ty v).head? = some 0
    · exact ⟨1, by rw [h]; simp [Ty.head?]⟩
    · exact ⟨0, fun eq => h eq.symm⟩
  obtain ⟨other, models', value, -⟩ := Open.set_ty (ty := .con id) safe isOpen models trivial
  exact ⟨other, models', by rw [value]; exact differs⟩

/-- Types that are ambiguous clash. -/
private theorem types_clash {sig : Signature} {store : MStore} (safe : store.Safe)
    {pending : Pending} {types : PendingTypes} (mem : types ∈ pending.types)
    (inStore : ∀ ty ∈ types.types, ty.WellSorted store) {w : Valuation}
    (models : store.Models w) {notes : List Note} {reason : InferErrorReason}
    (ambiguous : reason.IsAmbiguity) (bad : types.problem sig store = some reason) :
    ∃ other, store.Models other ∧
      (pending.checks w notes).Clash sig (pending.checks other notes) := by
  simp only [PendingTypes.problem, orElse_some] at bad
  rcases bad with bad | ⟨-, bad⟩
  · obtain ⟨ty, -, kind⟩ := Option.bind_eq_some_iff.mp bad
    cases hk : types.kind <;> simp [hk] at kind <;> subst kind <;> cases ambiguous
  · obtain ⟨_, mapped, bad⟩ := List.exists_of_findSome?_eq_some bad
    obtain ⟨ty, inside, rfl⟩ := List.mem_map.mp mapped
    obtain ⟨v, vMem, differ⟩ := modesProblem_open ambiguous _ bad
    obtain ⟨other, otherModels, heads⟩ :=
      other_head safe ((MStore.open_apply safe (inStore ty inside)).1 v vMem) models
    have owns := differ w other heads
    rw [models.realize_apply, otherModels.realize_apply] at owns
    obtain ⟨index, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨position, placed⟩ := List.getElem?_of_mem inside
    have found : ∀ u, (pending.checks u notes).type? index position = some (ty.realize u) := by
      intro u
      simp [Checks.type?, Pending.checks, at_, placed]
    exact ⟨other, otherModels, .type (found w) (found other) owns⟩

/-- A lambda whose mode is ambiguous clashes. -/
private theorem lambda_clash {sig : Signature} {store : MStore} (safe : store.Safe)
    {pending : Pending} {lambda : PendingLambda} (mem : lambda ∈ pending.lambdas)
    (inStore : lambda.paramTy.WellSorted store) {w : Valuation}
    (models : store.Models w) {notes : List Note} {reason : InferErrorReason}
    (ambiguous : reason.IsAmbiguity) (bad : lambda.problem sig store = some reason) :
    ∃ other, store.Models other ∧
      (pending.checks w notes).Clash sig (pending.checks other notes) := by
  obtain ⟨index, at_⟩ := List.getElem?_of_mem mem
  have found : ∀ u, (pending.checks u notes).lambda? index =
      some (lambda.mode.realize u, lambda.paramTy.realize u) := by
    intro u
    simp [Checks.lambda?, Pending.checks, at_]
  have opens := (MStore.open_apply safe inStore).1
  unfold PendingLambda.problem at bad
  dsimp only at bad
  split at bad
  · cases bad
    cases ambiguous
  simp only [orElse_some] at bad
  rcases bad with bad | ⟨-, bad⟩
  · obtain ⟨unknown, owns⟩ := modeProblem_open ambiguous bad
    obtain ⟨v, vMem, -, head⟩ := head_of_affinity_none _ unknown
    obtain ⟨other, otherModels, heads⟩ := other_head safe (opens v vMem) models
    refine ⟨other, otherModels, .lambda (found w) (found other) ?_ ?_⟩
    · rw [← models.realize_applyMode]
      exact owns w
    · rw [← models.realize_apply, ← otherModels.realize_apply, head, head]
      exact heads
  · obtain ⟨v, vMem, differ⟩ := modesProblem_open ambiguous _ bad
    obtain ⟨other, otherModels, heads⟩ := other_head safe (opens v vMem) models
    have owns := differ w other heads
    rw [models.realize_apply, otherModels.realize_apply] at owns
    exact ⟨other, otherModels, .param (found w) (found other) owns⟩

/-- A variable that might have to be lent clashes. -/
private theorem lent_clash {sig : Signature} {store : MStore} (safe : store.Safe)
    {pending : Pending} {call : PendingCall} (mem : call ∈ pending.calls)
    (inStore : call.InStore sig store)
    (sorted : ∀ types ∈ pending.types, ∀ ty ∈ types.types, ty.WellSorted store)
    (fine : ∀ types ∈ pending.types, types.problem sig store = none) {w : Valuation}
    (models : store.Models w) {notes : List Note} (length : notes.length = pending.calls.length)
    {reason : InferErrorReason}
    (bad : call.openArgument? sig (defaulted store) pending.types = some reason) :
    ∃ other, store.Models other ∧
      (pending.checks w notes).Clash sig (pending.checks other notes) := by
  unfold PendingCall.openArgument? at bad
  dsimp only at bad
  split at bad
  swap
  · cases bad
  rename_i open'
  obtain ⟨lendable, unknown, uncovered⟩ := open'
  rw [(affinity_defaulted store _).1] at unknown
  obtain ⟨v, vMem, isHead, head⟩ := head_of_affinity_none _ unknown
  have isOpen := (MStore.open_apply safe inStore.argumentTy.2).1 v vMem
  -- `Int` for the head, or `Db`: one of them is not what `w` has.
  obtain ⟨new, differs, fits⟩ : ∃ new : SemTy, new.head? ≠ (w.ty v).head? ∧
      (new = .prim .int ∨ new = .con 1) := by
    by_cases h : (w.ty v).head? = none
    · exact ⟨.con 1, by rw [h]; simp [Ty.head?], .inr rfl⟩
    · exact ⟨.prim .int, fun eq => h eq.symm, .inl rfl⟩
  obtain ⟨other, d, values⟩ := MStore.Models.defaulted_with safe models
    (fun id => if id = v then .type new else .type (.prim .int)) (by
      intro id _
      dsimp only
      split
      · refine ⟨⟨_, rfl⟩, ?_⟩
        rcases fits with rfl | rfl <;> trivial
      · exact ⟨⟨_, rfl⟩, trivial⟩)
  have valueAt : other.ty v = new := by simp [Valuation.ty, values v isOpen, SSolution.tyOf]
  have valueElse : ∀ id, store.Open .type id → id ≠ v → other.ty id = .prim .int := by
    intro id o ne
    simp [Valuation.ty, values id o, ne, SSolution.tyOf]
  obtain ⟨index, at_⟩ := List.getElem?_of_mem mem
  have found : ∀ u, (pending.checks u notes).call? index = some (call.realize u) := by
    intro u
    rw [Pending.checks_call? length, at_]
    rfl
  refine ⟨other, d.models, .lent (found w) (found other) lendable ?_ ?_⟩
  · change (call.argumentTy.realize other).head? ≠ (call.argumentTy.realize w).head?
    rw [← models.realize_apply, ← d.models.realize_apply, head, head, valueAt]
    exact differs
  · intro types typesMem ty tyMem
    obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp typesMem
    obtain ⟨ty, inside, rfl⟩ := List.mem_map.mp tyMem
    refine types_ok_of safe d (fun id o => ?_) (sorted original originalMem)
      (fun kind ty tyMem id o headIs => ?_) (fine original originalMem) ty inside
    · by_cases same : id = v
      · subst same
        rw [valueAt]
        rcases fits with rfl | rfl <;> simp [Ty.ModesOk]
      · rw [valueElse id o same]
        simp [Ty.ModesOk]
    · by_cases same : id = v
      · exfalso
        subst same
        apply uncovered
        refine List.any_eq_true.mpr ⟨(defaulted store).apply ty, List.mem_flatMap.mpr
          ⟨original, List.mem_filter.mpr ⟨originalMem, by simpa using kind⟩,
            List.mem_map_of_mem tyMem⟩, ?_⟩
        rw [(affinity_defaulted (sig := sig) store _).2,
          (affinity_defaulted (sig := sig) store _).2, headIs, isHead]
        simp
      · rw [valueElse id o same]
        simp [Ty.Affine, Ty.head?]

/-- A program that inference rejects has no least typing. If the error is an
ambiguity, that is only so if the program needs no dbs and no holes, or if its
signatures are settled and it is not ambiguous. -/
theorem inferIn_error {sig : Signature} {ctx : Ctx Empty} {src : Source} {error : InferError}
    (ctxWF : ctx.WF k) (ctxOk : ctx.ModesOk sig)
    (run : inferIn sig k ctx src = .error error)
    {least : InferenceResult} (isLeast : IsLeastTyping sig k ctx src least)
    (clear : error.reason.IsAmbiguity → (sig.NoAffine ∧ src.signaturesComplete = true) ∨
      (TypingWith sig (Settled sig) k ctx ctx.length .pure src least.elaboration least.ty ∧
        ¬ Ambiguous sig k ctx src least)) : False := by
  obtain ⟨elaborates, isLeast⟩ := isLeast
  have typing := Elaborates.typing elaborates
  unfold inferIn at run
  obtain ⟨inner, innerRun, rfl⟩ := mapError_error run
  replace run := innerRun
  clear innerRun
  rw [inRecursion_ambiguity] at clear
  cases inferRun : inferAt sig k (ctx.map Scheme.lift) ctx.length .pure src [] with
  | error e =>
      rw [inferRun] at run
      cases run
      have spec := inferAt_spec (sig := sig) (src := src) (inferPre_start ctxWF)
      simp only [InferSpec, inferRun] at spec
      obtain ⟨start, startModels⟩ := MStore.has_model MStore.safe_nil
      have rejects : ∀ Det : LetCondition,
          (inner.reason.IsAmbiguity → src.signaturesComplete = true ∨
            ∀ k ctx locals eff ann rhs scheme,
              Det k ctx locals eff ann rhs scheme → Settled sig k ctx locals eff ann rhs scheme) →
          ¬ TypingWith sig Det k ctx ctx.length .pure src least.elaboration least.ty := by
        intro Det strict typing
        exact spec Det strict start startModels (by rw [Ctx.realize_map_lift]; exact ctxOk) _ _
          (by rw [Ctx.realize_map_lift]; exact typing)
      by_cases ambiguous : inner.reason.IsAmbiguity
      · rcases clear ambiguous with ⟨-, complete⟩ | ⟨settled, -⟩
        · exact rejects _ (fun _ => .inl complete) typing
        · exact rejects _ (fun _ => .inr fun _ _ _ _ _ _ _ => id) settled
      · exact rejects _ (fun h => absurd h ambiguous) typing
  | ok internal =>
  rw [inferRun] at run
  change (_ >>= _) = _ at run
  dsimp only [bind, Except.bind] at run
  have post := inferAt_post ctxWF inferRun
  cases decideRun : decideCalls sig internal.pending.calls internal.store with
  | error e =>
      have spec := decideCalls_spec post.safe post.callsInStore post.callsSettled
      rw [decideRun] at spec
      obtain ⟨start, startModels⟩ := MStore.has_model MStore.safe_nil
      obtain ⟨w, notes, models, -, ok, -, -⟩ :=
        post.principal start startModels (by rw [Ctx.realize_map_lift]; exact ctxOk)
          least.elaboration least.ty (by rw [Ctx.realize_map_lift]; exact typing)
      exact spec w notes models ok.calls
  | ok decidedOut =>
  obtain ⟨calls, store⟩ := decidedOut
  have decided := decided_of ctxWF inferRun decideRun
  have solves := decided.solves
  obtain ⟨w, notes, models, ok, leastElab, leastTy⟩ := principal_decided decided ctxOk typing
  -- An ambiguity is only possible with affine types, and then nothing clashes.
  have excused : inner.reason.IsAmbiguity → sig.NoAffine ∨ ¬ ∃ other, store.Models other ∧
      (Pending.checks { internal.pending with calls } w notes).Clash sig
        (Pending.checks { internal.pending with calls } other notes) := by
    intro ambiguous
    rcases clear ambiguous with ⟨noAffine, -⟩ | ⟨-, unambiguous⟩
    · exact .inl noAffine
    · exact .inr fun ⟨other, otherModels, clash⟩ =>
        unambiguous (ambiguous_of decided models ok leastElab leastTy otherModels clash)
  have length : notes.length = calls.length :=
    ok.calls.length_eq.symm.trans decided.same.length_eq
  have typesSorted : ∀ types ∈ internal.pending.types, ∀ ty ∈ types.types,
      ty.WellSorted store := fun types mem ty inside =>
    sorted_solves solves (post.typesInStore types mem ty inside).2
  rw [decideRun] at run
  dsimp only at run
  cases openRun : firstProblem (·.path) (·.open? sig store) calls with
  | error e =>
      rw [openRun] at run
      cases run
      obtain ⟨call, mem, bad⟩ := firstProblem_error openRun
      have ambiguous : inner.reason.IsAmbiguity := by
        unfold PendingCall.open? at bad
        simp only [orElse_some] at bad
        rcases bad with bad | ⟨-, bad⟩
        · split at bad
          · cases bad
          split at bad <;> simp only [Option.some.injEq, reduceCtorEq] at bad <;>
            rw [← bad] <;> trivial
        · split at bad
          · cases bad
          split at bad <;> simp only [Option.some.injEq, reduceCtorEq] at bad <;>
            rw [← bad] <;> trivial
      rcases excused ambiguous with noAffine | noClash
      swap
      · exact noClash (open_clash (pending := { internal.pending with calls }) solves.safe mem
          (decided.inStore call mem) (decided.stuck call mem) models length bad)
      refine call_bad models (decided.inStore call mem) (decided.stuck call mem) noAffine bad ?_
      have : ∀ {before after : List PendingCall} {notes : List Note},
          List.Forall₂ PendingCall.SameCall before after → CallsOk sig w before notes →
          ∀ c ∈ after, ∃ note, (c.realize w).Ok sig note := by
        intro before after notes same
        induction same generalizing notes with
        | nil => simp
        | cons head _ ih =>
            intro h c mem
            cases h with
            | cons first rest =>
                rcases List.mem_cons.mp mem with rfl | mem
                · exact ⟨_, SameCall.realize head w ▸ first⟩
                · exact ih rest c mem
      exact this decided.same ok.calls call mem
  | ok _ =>
  rw [openRun] at run
  dsimp only at run
  cases typesRun : firstProblem (·.path) (·.problem sig store) internal.pending.types with
  | error e =>
      rw [typesRun] at run
      cases run
      obtain ⟨pending, mem, bad⟩ := firstProblem_error typesRun
      refine types_bad models bad (fun ambiguous => ?_) (ok.types pending mem)
      exact (excused ambiguous).resolve_right fun noClash => noClash
        (types_clash (pending := { internal.pending with calls }) solves.safe mem
          (typesSorted pending mem) models ambiguous bad)
  | ok _ =>
  rw [typesRun] at run
  dsimp only at run
  cases lambdasRun : firstProblem (·.path) (·.problem sig store) internal.pending.lambdas with
  | error e =>
      rw [lambdasRun] at run
      cases run
      obtain ⟨lambda, mem, bad⟩ := firstProblem_error lambdasRun
      refine lambda_bad models bad (fun ambiguous => ?_) (ok.lambdas lambda mem)
      exact (excused ambiguous).resolve_right fun noClash => noClash
        (lambda_clash (pending := { internal.pending with calls }) solves.safe mem
          (sorted_solves solves (post.lambdasInStore lambda mem).paramTy.2) models ambiguous bad)
  | ok _ =>
  rw [lambdasRun] at run
  dsimp only at run
  have checked : Checked sig internal calls store :=
    ⟨firstProblem_ok openRun, firstProblem_ok typesRun, firstProblem_ok lambdasRun⟩
  -- The least typing is below what inference finds under any default
  -- valuation.
  have below : ∀ u, store.Defaulted u → store.Plain u →
      (internal.realize w notes).Le (internal.realize u (notesOf sig store calls)) ∧
        (internal.ty.realize w).Le (internal.ty.realize u) := by
    intro u d plain
    rw [leastElab, leastTy]
    exact isLeast _ _ (Elaborates.typing (elaborates_default decided ctxOk checked d plain))
  cases tyGround : ((defaulted store).apply internal.ty).ground with
  | none =>
      exact undetermined_absurd solves.safe (sorted_solves solves post.tySorted) tyGround models
        fun u d plain => (below u d plain).2
  | some ty =>
  cases elabGround : ((defaulted store).applyElab internal.elaboration).traverseAnn
      Ty.ground with
  | none =>
      obtain ⟨annotation, mem, bad⟩ := Expr.traverseAnn_ground_eq_none.mp elabGround
      rw [MStore.applyElab, Expr.anns_mapAnn] at mem
      obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp mem
      refine undetermined_absurd solves.safe
        (sorted_solves solves (post.annsSorted original originalMem))
        (Ty.ground_eq_none.mpr bad) models fun u d plain => ?_
      have vars := decided.tame.vars
      have anns : ∀ (v : Valuation) (n : List Note),
          (internal.realize v n).anns = internal.elaboration.anns.map (·.realize v) := by
        intro v n
        unfold Inferred.realize Expr.realize
        rw [Expr.anns_fill (notesAreVars_mapAnn _ _ vars), Expr.anns_mapAnn]
      have areVars : ∀ (v : Valuation) (n : List Note), (internal.realize v n).NotesAreVars :=
        fun v n => Expr.notesAreVars_fill (notesAreVars_mapAnn _ _ vars) _ _
      have le := Expr.Le.anns (below u d plain).1 (areVars _ _) (areVars _ _)
      rw [anns, anns, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
        List.forall₂_same] at le
      exact le original originalMem
  | some ground =>
  simp only [defaulted] at tyGround elabGround
  simp only [tyGround, elabGround, Option.getDM, pure, Except.pure] at run
  cases argumentRun : firstProblem (·.path)
      (·.openArgument? sig store.defaultEffects.defaultModes internal.pending.types) calls with
  | error e =>
      rw [argumentRun] at run
      cases run
      obtain ⟨call, mem, bad⟩ := firstProblem_error argumentRun
      have clashes := lent_clash (pending := { internal.pending with calls }) solves.safe mem
        (decided.inStore call mem) typesSorted checked.types models length bad
      unfold PendingCall.openArgument? at bad
      dsimp only at bad
      split at bad
      · rename_i open'
        simp only [Option.some.injEq] at bad
        have noAffine := (excused (by rw [← bad]; trivial)).resolve_right
          fun noClash => noClash clashes
        exact noAffine.noDb ((decided.inStore call mem).lendable open'.1).1
      · cases bad
  | ok _ =>
      rw [argumentRun] at run
      cases run

end EPL
