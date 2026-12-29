import EPL.Spec.Models
import EPL.Infer

/-!
# Store operations

Each store operation of inference (`fresh`, `freshEff`, `freshMode`,
`freshMany`, `freshEffs`, `freshModes`, `allocate`, `paramTy`,
`instantiate`; `unify` is in `EPL.Spec.Unify`) is specified by how it changes
the set of models:

* *sound*: every model of the new store is a model of the old one, with some
  property of the returned type;
* *principal*: every model of the old store and every choice the declarative
  rule could make extends to a model of the new store that agrees on the old
  metavariables and realizes the returned type as that choice.

Each operation also respects sorts: what it returns is well sorted in the new
store, and the old metavariables keep their sorts.
-/

namespace EPL

/-! ## Errors

Error values carry no meaning in the specification: these lemmas reduce runs
that wrap errors to the runs they wrap. -/

@[simp] theorem Except.mapError_eq_ok_iff {f : ε → ε'} {run : Except ε α} {a : α} :
    run.mapError f = .ok a ↔ run = .ok a := by
  cases run <;> simp [Except.mapError]

theorem Except.mapError_eq_error {f : ε → ε'} {run : Except ε α} {error : ε}
    (failed : run = .error error) : run.mapError f = .error (f error) := by
  subst failed; rfl

@[simp] theorem MStore.unifyAt_eq_ok_iff {store result : MStore} {path : List ExprStep}
    {actual expected : InfTy} :
    store.unifyAt path actual expected = .ok result ↔ store.unify actual expected = .ok result :=
  Except.mapError_eq_ok_iff

theorem MStore.unifyAt_eq_error {store : MStore} {path : List ExprStep} {actual expected : InfTy}
    {cause : UnifyError} (failed : store.unify actual expected = .error cause) :
    store.unifyAt path actual expected = .error
      ⟨path, .mismatch (store.apply expected) (store.apply actual) cause⟩ :=
  Except.mapError_eq_error failed

@[simp] theorem Option.getDM_eq_ok_iff {option : Option α} {error : ε} {a : α} :
    (option.getDM (throw error : Except ε α)) = .ok a ↔ option = some a := by
  cases option <;> simp [Option.getDM, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-! ## Appending unsolved entries

Every store operation here appends unsolved entries. -/

theorem MStore.levelOf_append_left {store : MStore} (entries : List MEntry) {id : Nat}
    (lt : id < store.length) : (store ++ entries).levelOf id = store.levelOf id := by
  unfold MStore.levelOf
  rw [List.getElem?_append_left lt]

theorem MStore.sortOf_append_left {store : MStore} (entries : List MEntry) {id : Nat}
    (lt : id < store.length) : (store ++ entries).sortOf id = store.sortOf id := by
  unfold MStore.sortOf
  rw [List.getElem?_append_left lt]

/-- Appending unsolved entries adds no solutions. -/
theorem MStore.lookup_append_unsolved {store : MStore} {entries : List MEntry}
    (unsolved : ∀ entry ∈ entries, entry.solution = none) (id : Nat) :
    (store ++ entries).lookup id = store.lookup id := by
  unfold MStore.lookup
  by_cases h : id < store.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (Nat.le_of_not_lt h)]
    cases hg : entries[id - store.length]? with
    | none => rfl
    | some entry => simp [unsolved entry (List.mem_of_getElem? hg)]

theorem MStore.lookupEff_append_unsolved {store : MStore} {entries : List MEntry}
    (unsolved : ∀ entry ∈ entries, entry.solution = none) (id : Nat) :
    (store ++ entries).lookupEff id = store.lookupEff id := by
  unfold MStore.lookupEff
  by_cases h : id < store.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (Nat.le_of_not_lt h)]
    cases hg : entries[id - store.length]? with
    | none => rfl
    | some entry => simp [unsolved entry (List.mem_of_getElem? hg)]

theorem MStore.lookupMode_append_unsolved {store : MStore} {entries : List MEntry}
    (unsolved : ∀ entry ∈ entries, entry.solution = none) (id : Nat) :
    (store ++ entries).lookupMode id = store.lookupMode id := by
  unfold MStore.lookupMode
  by_cases h : id < store.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (Nat.le_of_not_lt h)]
    cases hg : entries[id - store.length]? with
    | none => rfl
    | some entry => simp [unsolved entry (List.mem_of_getElem? hg)]

private theorem MStore.lt_length_of_sortOf {store : MStore} {id : Nat} {sort : MSort}
    (h : store.sortOf id = some sort) : id < store.length := by
  by_contra hlt
  rw [MStore.sortOf, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
  simp at h

private theorem MStore.sortOf_append_some {store : MStore} (entries : List MEntry) {id : Nat}
    {sort : MSort} (h : store.sortOf id = some sort) :
    (store ++ entries).sortOf id = some sort := by
  rw [MStore.sortOf_append_left entries (MStore.lt_length_of_sortOf h), h]

/-- Well-sortedness survives appending entries. -/
theorem Ty.WellSorted.append {store : MStore} {ty : InfTy} (sorted : ty.WellSorted store)
    (entries : List MEntry) : ty.WellSorted (store ++ entries) :=
  ⟨fun id h => MStore.sortOf_append_some entries (sorted.1 id h),
    fun id h => MStore.sortOf_append_some entries (sorted.2.1 id h),
    fun id h => MStore.sortOf_append_some entries (sorted.2.2 id h)⟩

theorem Eff.WellSorted.append {store : MStore} {effect : InfEff}
    (sorted : effect.WellSorted store) (entries : List MEntry) :
    effect.WellSorted (store ++ entries) :=
  ⟨fun id h => MStore.sortOf_append_some entries (sorted.1 id h),
    fun id h => MStore.sortOf_append_some entries (sorted.2.1 id h),
    fun id h => MStore.sortOf_append_some entries (sorted.2.2 id h)⟩

theorem Mode.WellSorted.append {store : MStore} {mode : InfMode}
    (sorted : mode.WellSorted store) (entries : List MEntry) :
    mode.WellSorted (store ++ entries) :=
  fun id h => MStore.sortOf_append_some entries (sorted id h)

private theorem MSolution.wellSorted_append {store : MStore} {sol : MSolution}
    (sorted : sol.WellSorted store) (entries : List MEntry) :
    sol.WellSorted (store ++ entries) := by
  cases sol with
  | type ty => exact Ty.WellSorted.append sorted entries
  | effect e => exact Eff.WellSorted.append sorted entries
  | mode m => exact Mode.WellSorted.append sorted entries

/-- Appending unsolved entries keeps the store's invariants. -/
theorem MStore.append_safe {store : MStore} (safe : store.Safe) {entries : List MEntry}
    (unsolved : ∀ entry ∈ entries, entry.solution = none) : (store ++ entries).Safe := by
  have old : ∀ (id : Nat) (entry : MEntry) (sol : MSolution),
      (store ++ entries)[id]? = some entry → entry.solution = some sol →
      store[id]? = some entry := by
    intro id entry sol hget hsol
    by_cases h : id < store.length
    · rwa [List.getElem?_append_left h] at hget
    · rw [List.getElem?_append_right (by omega)] at hget
      rw [unsolved entry (List.mem_of_getElem? hget)] at hsol
      simp at hsol
  have grows : store.length ≤ (store ++ entries).length := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id entry sol hget hsol
    have hold := old id entry sol hget hsol
    obtain ⟨hwf, hlev⟩ := safe.leveled id entry sol hold hsol
    refine ⟨hwf, ?_⟩
    cases sol with
    | type ty =>
        intro v hv
        have hlt := safe.allocated id ty (by simp [MStore.lookup, hold, hsol]) v hv
        rw [MStore.levelOf_append_left entries hlt]
        exact hlev v hv
    | effect e =>
        intro v hv
        have hlt := safe.allocatedEff id e (by simp [MStore.lookupEff, hold, hsol]) v hv
        rw [MStore.levelOf_append_left entries hlt]
        exact hlev v hv
    | mode m =>
        intro v hv
        have hlt := safe.allocatedMode id m (by simp [MStore.lookupMode, hold, hsol]) v hv
        rw [MStore.levelOf_append_left entries hlt]
        exact hlev v hv
  · intro id ty lookup v hv
    rw [MStore.lookup_append_unsolved unsolved] at lookup
    exact lt_of_lt_of_le (safe.allocated id ty lookup v hv) grows
  · intro id effect lookup v hv
    rw [MStore.lookupEff_append_unsolved unsolved] at lookup
    exact lt_of_lt_of_le (safe.allocatedEff id effect lookup v hv) grows
  · intro id mode lookup v hv
    rw [MStore.lookupMode_append_unsolved unsolved] at lookup
    exact lt_of_lt_of_le (safe.allocatedMode id mode lookup v hv) grows
  · intro id ty lookup
    rw [MStore.lookup_append_unsolved unsolved] at lookup
    have h := safe.normalized id ty lookup
    exact ⟨fun v hv => by rw [MStore.lookup_append_unsolved unsolved]; exact h.1 v hv,
      fun v hv => by rw [MStore.lookupEff_append_unsolved unsolved]; exact h.2.1 v hv,
      fun v hv => by rw [MStore.lookupMode_append_unsolved unsolved]; exact h.2.2 v hv⟩
  · intro id effect lookup
    rw [MStore.lookupEff_append_unsolved unsolved] at lookup
    have h := safe.normalizedEff id effect lookup
    exact ⟨fun v hv => by rw [MStore.lookup_append_unsolved unsolved]; exact h.1 v hv,
      fun v hv => by rw [MStore.lookupEff_append_unsolved unsolved]; exact h.2.1 v hv,
      fun v hv => by rw [MStore.lookupMode_append_unsolved unsolved]; exact h.2.2 v hv⟩
  · intro id mode lookup v hv
    rw [MStore.lookupMode_append_unsolved unsolved] at lookup
    rw [MStore.lookupMode_append_unsolved unsolved]
    exact safe.normalizedMode id mode lookup v hv
  · intro id entry sol hget hsol
    exact safe.sorted id entry sol (old id entry sol hget hsol) hsol
  · intro id entry sol hget hsol
    exact MSolution.wellSorted_append
      (safe.solutionsSorted id entry sol (old id entry sol hget hsol) hsol) entries

/-- Soundness of appending unsolved entries: a model of the longer store is a
model of the shorter one. -/
theorem MStore.Models.of_append {store : MStore} {entries : List MEntry} {valuation : Valuation}
    (models : (store ++ entries).Models valuation)
    (unsolved : ∀ entry ∈ entries, entry.solution = none) : store.Models valuation := by
  have get : ∀ (id : Nat) (entry : MEntry), store[id]? = some entry →
      (store ++ entries)[id]? = some entry := by
    intro id entry hget
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
    rwa [List.getElem?_append_left hlt]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro id entry hget
    exact models.wf id entry (get id entry hget)
  · intro id entry hget hsol
    exact models.sorted id entry (get id entry hget) hsol
  · intro id ty lookup
    exact models.equation id ty (by rwa [MStore.lookup_append_unsolved unsolved])
  · intro id effect lookup
    exact models.equationEff id effect (by rwa [MStore.lookupEff_append_unsolved unsolved])
  · intro id mode lookup
    exact models.equationMode id mode (by rwa [MStore.lookupMode_append_unsolved unsolved])

private theorem MStore.replicate_unsolved (count : Nat) (sort : MSort) (level : Nat) :
    ∀ entry ∈ List.replicate count (⟨sort, level, none⟩ : MEntry), entry.solution = none := by
  intro entry h
  rw [List.eq_of_mem_replicate h]

theorem MStore.append_unsolved_levelOf (store : MStore) (id : Nat) :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).levelOf id =
      if id < store.length then store.levelOf id
      else if id < store.length + count then level else 0 := by
  unfold MStore.levelOf
  rw [List.getElem?_append]
  by_cases h1 : id < store.length
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    rw [List.getElem?_replicate]
    by_cases h2 : id - store.length < count
    · rw [if_pos h2, if_pos (by omega)]
      simp
    · rw [if_neg h2, if_neg (by omega)]
      simp

theorem MStore.append_unsolved_sortOf (store : MStore) (id : Nat) :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).sortOf id =
      if id < store.length then store.sortOf id
      else if id < store.length + count then some sort else none := by
  unfold MStore.sortOf
  rw [List.getElem?_append]
  by_cases h1 : id < store.length
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    rw [List.getElem?_replicate]
    by_cases h2 : id - store.length < count
    · rw [if_pos h2, if_pos (by omega)]
      simp
    · rw [if_neg h2, if_neg (by omega)]
      simp

theorem MStore.append_unsolved_lookup (store : MStore) (id : Nat) :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).lookup id =
      if id < store.length then store.lookup id else none := by
  rw [MStore.lookup_append_unsolved (MStore.replicate_unsolved _ _ _)]
  split
  · rfl
  · rename_i h
    simp [MStore.lookup, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem MStore.append_unsolved_lookupEff (store : MStore) (id : Nat) :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).lookupEff id =
      if id < store.length then store.lookupEff id else none := by
  rw [MStore.lookupEff_append_unsolved (MStore.replicate_unsolved _ _ _)]
  split
  · rfl
  · rename_i h
    simp [MStore.lookupEff, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem MStore.append_unsolved_lookupMode (store : MStore) (id : Nat) :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).lookupMode id =
      if id < store.length then store.lookupMode id else none := by
  rw [MStore.lookupMode_append_unsolved (MStore.replicate_unsolved _ _ _)]
  split
  · rfl
  · rename_i h
    simp [MStore.lookupMode, List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- Structural facts about appending unsolved metavariables. -/
theorem MStore.append_unsolved_safe {store : MStore} (safe : store.Safe) :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).Safe :=
  MStore.append_safe safe (MStore.replicate_unsolved _ _ _)

/-! ## Store operations -/

theorem MStore.fresh_eq (store : MStore) (level : Nat) :
    store.fresh level = (.var store.length, store ++ List.replicate 1 ⟨.type, level, none⟩) :=
  rfl

theorem MStore.freshEff_eq (store : MStore) (level : Nat) :
    store.freshEff level =
      (.var store.length, store ++ List.replicate 1 ⟨.effect, level, none⟩) :=
  rfl

theorem MStore.freshMode_eq (store : MStore) (level : Nat) :
    store.freshMode level =
      (.var store.length, store ++ List.replicate 1 ⟨.mode, level, none⟩) :=
  rfl

theorem MStore.freshMany_fst (store : MStore) (level count : Nat) :
    (store.freshMany level count).1 = (List.range count).map fun i => .var (store.length + i) :=
  rfl

theorem MStore.freshMany_snd (store : MStore) (level count : Nat) :
    (store.freshMany level count).2 = store ++ List.replicate count ⟨.type, level, none⟩ :=
  rfl

theorem MStore.freshEffs_fst (store : MStore) (level count : Nat) :
    (store.freshEffs level count).1 = (List.range count).map fun i => .var (store.length + i) :=
  rfl

theorem MStore.freshEffs_snd (store : MStore) (level count : Nat) :
    (store.freshEffs level count).2 = store ++ List.replicate count ⟨.effect, level, none⟩ :=
  rfl

theorem MStore.freshModes_fst (store : MStore) (level count : Nat) :
    (store.freshModes level count).1 = (List.range count).map fun i => .var (store.length + i) :=
  rfl

theorem MStore.freshModes_snd (store : MStore) (level count : Nat) :
    (store.freshModes level count).2 = store ++ List.replicate count ⟨.mode, level, none⟩ :=
  rfl

/-- The entry of the `i`-th metavariable of an appended block. -/
private theorem MStore.block_sortOf {store : MStore} {count level i : Nat} {sort : MSort}
    (hi : i < count) :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).sortOf (store.length + i) =
      some sort := by
  rw [MStore.append_unsolved_sortOf, if_neg (by omega), if_pos (by omega)]

private theorem MStore.block_levelOf {store : MStore} {count level i : Nat} {sort : MSort}
    (hi : i < count) :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).levelOf (store.length + i) =
      level := by
  rw [MStore.append_unsolved_levelOf, if_neg (by omega), if_pos (by omega)]

/-- A fresh type metavariable is well formed, allocated, at its level and well
sorted. -/
theorem MStore.fresh_wf (store : MStore) (level k : Nat) :
    (store.fresh level).1.WF k ∧ (store.fresh level).1.Allocated (store.fresh level).2 ∧
      (store.fresh level).1.LevelBounded (store.fresh level).2 level ∧
      (store.fresh level).1.WellSorted (store.fresh level).2 := by
  rw [MStore.fresh_eq]
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro id hid
    simp only [Ty.vars, List.mem_singleton] at hid
    simp [hid]
  · intro id hid
    simp only [Ty.vars, List.mem_singleton] at hid
    subst hid
    exact le_of_eq (MStore.block_levelOf (i := 0) (by omega))
  · intro id hid
    simp only [Ty.typeVars, List.mem_singleton] at hid
    subst hid
    exact MStore.block_sortOf (i := 0) (by omega)
  · intro id hid
    simp [Ty.effectVars] at hid
  · intro id hid
    simp [Ty.modeVars] at hid

theorem MStore.freshEff_wf (store : MStore) (level k : Nat) :
    (store.freshEff level).1.WF k ∧
      (store.freshEff level).1.Allocated (store.freshEff level).2 ∧
      (store.freshEff level).1.LevelBounded (store.freshEff level).2 level ∧
      (store.freshEff level).1.WellSorted (store.freshEff level).2 := by
  rw [MStore.freshEff_eq]
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro id hid
    simp only [Eff.vars, List.mem_singleton] at hid
    simp [hid]
  · intro id hid
    simp only [Eff.vars, List.mem_singleton] at hid
    subst hid
    exact le_of_eq (MStore.block_levelOf (i := 0) (by omega))
  · intro id hid
    simp [Eff.typeVars] at hid
  · intro id hid
    simp only [Eff.effectVars, List.mem_singleton] at hid
    subst hid
    exact MStore.block_sortOf (i := 0) (by omega)
  · intro id hid
    simp [Eff.modeVars] at hid

theorem MStore.freshMode_wf (store : MStore) (level k : Nat) :
    (store.freshMode level).1.WF k ∧
      (store.freshMode level).1.Allocated (store.freshMode level).2 ∧
      (store.freshMode level).1.LevelBounded (store.freshMode level).2 level ∧
      (store.freshMode level).1.WellSorted (store.freshMode level).2 := by
  rw [MStore.freshMode_eq]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · intro id hid
    simp only [Mode.vars, List.mem_singleton] at hid
    simp [hid]
  · intro id hid
    simp only [Mode.vars, List.mem_singleton] at hid
    subst hid
    exact le_of_eq (MStore.block_levelOf (i := 0) (by omega))
  · intro id hid
    simp only [Mode.vars, List.mem_singleton] at hid
    subst hid
    exact MStore.block_sortOf (i := 0) (by omega)

theorem MStore.freshMany_wf {store : MStore} {level count k : Nat} :
    ∀ ty ∈ (store.freshMany level count).1,
      ty.WF k ∧ ty.Allocated (store.freshMany level count).2 ∧
        ty.LevelBounded (store.freshMany level count).2 level ∧
        ty.WellSorted (store.freshMany level count).2 := by
  intro ty hty
  rw [MStore.freshMany_fst] at hty
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hty
  rw [List.mem_range] at hi
  rw [MStore.freshMany_snd]
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro id hid
    simp only [Ty.vars, List.mem_singleton] at hid
    subst hid
    simpa using hi
  · intro id hid
    simp only [Ty.vars, List.mem_singleton] at hid
    subst hid
    exact le_of_eq (MStore.block_levelOf hi)
  · intro id hid
    simp only [Ty.typeVars, List.mem_singleton] at hid
    subst hid
    exact MStore.block_sortOf hi
  · intro id hid
    simp [Ty.effectVars] at hid
  · intro id hid
    simp [Ty.modeVars] at hid

theorem MStore.freshEffs_wf {store : MStore} {level count k : Nat} :
    ∀ effect ∈ (store.freshEffs level count).1,
      effect.WF k ∧ effect.Allocated (store.freshEffs level count).2 ∧
        effect.LevelBounded (store.freshEffs level count).2 level ∧
        effect.WellSorted (store.freshEffs level count).2 := by
  intro effect heffect
  rw [MStore.freshEffs_fst] at heffect
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp heffect
  rw [List.mem_range] at hi
  rw [MStore.freshEffs_snd]
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro id hid
    simp only [Eff.vars, List.mem_singleton] at hid
    subst hid
    simpa using hi
  · intro id hid
    simp only [Eff.vars, List.mem_singleton] at hid
    subst hid
    exact le_of_eq (MStore.block_levelOf hi)
  · intro id hid
    simp [Eff.typeVars] at hid
  · intro id hid
    simp only [Eff.effectVars, List.mem_singleton] at hid
    subst hid
    exact MStore.block_sortOf hi
  · intro id hid
    simp [Eff.modeVars] at hid

theorem MStore.freshModes_wf {store : MStore} {level count k : Nat} :
    ∀ mode ∈ (store.freshModes level count).1,
      mode.WF k ∧ mode.Allocated (store.freshModes level count).2 ∧
        mode.LevelBounded (store.freshModes level count).2 level ∧
        mode.WellSorted (store.freshModes level count).2 := by
  intro mode hmode
  rw [MStore.freshModes_fst] at hmode
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmode
  rw [List.mem_range] at hi
  rw [MStore.freshModes_snd]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · intro id hid
    simp only [Mode.vars, List.mem_singleton] at hid
    subst hid
    simpa using hi
  · intro id hid
    simp only [Mode.vars, List.mem_singleton] at hid
    subst hid
    exact le_of_eq (MStore.block_levelOf hi)
  · intro id hid
    simp only [Mode.vars, List.mem_singleton] at hid
    subst hid
    exact MStore.block_sortOf hi

/-- Reading a list at every index of `List.range` gives the list back. -/
private theorem List.map_range_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map]
  by_cases hj : j < l.length
  · rw [List.getElem?_range hj]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · have hj' : l.length ≤ j := Nat.le_of_not_lt hj
    have hnone : (List.range l.length)[j]? = none :=
      List.getElem?_eq_none_iff.mpr (by simpa using hj')
    rw [hnone, List.getElem?_eq_none_iff.mpr hj']
    simp

/-- Realizing fresh metavariables that the valuation maps to the entries of
`images` gives `images`. -/
private theorem List.map_range_eq_of {α β : Type} {images : List β} {count : Nat} {d : β}
    {f : Nat → α} {g : α → β} (length : images.length = count)
    (h : ∀ i < count, g (f i) = images.getD i d) :
    ((List.range count).map f).map g = images := by
  subst length
  rw [List.map_map]
  trans (List.range images.length).map (fun i => images.getD i d)
  · exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)
  · exact List.map_range_getD images d

private theorem getD_wf {α : Type} {l : List α} {P : α → Prop} {d : α} {i : Nat}
    (all : ∀ x ∈ l, P x) (hi : i < l.length) : P (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact all _ (List.getElem_mem hi)

/-- A model extends over an appended block of unsolved entries, given
well-formed images of the block's sort for them. -/
private theorem models_extend_block {store : MStore} {valuation : Valuation}
    {count level : Nat} {sort : MSort} (safe : store.Safe) (models : store.Models valuation)
    (image : Nat → SSolution) (wf : ∀ i < count, (image i).WF level)
    (hasSort : ∀ i < count, (image i).HasSort sort) :
    ∃ extended,
      (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).Models extended ∧
        Agree store.length valuation extended ∧
        ∀ i < count, extended (store.length + i) = image i := by
  refine ⟨fun id => if id < store.length then valuation id else image (id - store.length),
    ?_, fun id hid => by simp [hid], fun i _ => by simp⟩
  rw [MStore.models_append_unsolved]
  refine ⟨MStore.Models.congr safe models (fun id hid => by simp [hid]), ?_⟩
  intro i hi
  rw [if_neg (by omega : ¬ store.length + i < store.length), Nat.add_sub_cancel_left]
  exact ⟨wf i hi, hasSort i hi⟩

/-- Any arguments well-formed at the level can be chosen for fresh
metavariables. -/
theorem MStore.freshMany_principal {store : MStore} {valuation : Valuation} (safe : store.Safe)
    (models : store.Models valuation) (length : args.length = count)
    (argsWF : ∀ arg ∈ args, arg.WF level) :
    ∃ extended, (store.freshMany level count).2.Models extended ∧
      Agree store.length valuation extended ∧
      (store.freshMany level count).1.map (·.realize extended) = args := by
  obtain ⟨extended, hmodels, hagree, hnew⟩ := models_extend_block (level := level)
    (sort := .type) (count := count) safe models
    (fun i => .type (args.getD i (.prim .unit)))
    (fun i hi => getD_wf argsWF (by omega)) (fun _ _ => ⟨_, rfl⟩)
  refine ⟨extended, hmodels, hagree, ?_⟩
  rw [MStore.freshMany_fst]
  exact List.map_range_eq_of length fun i hi => congrArg SSolution.tyOf (hnew i hi)

theorem MStore.freshEffs_principal {store : MStore} {valuation : Valuation} (safe : store.Safe)
    (models : store.Models valuation) (length : effects.length = count)
    (effectsWF : ∀ effect ∈ effects, effect.WF level) :
    ∃ extended, (store.freshEffs level count).2.Models extended ∧
      Agree store.length valuation extended ∧
      (store.freshEffs level count).1.map (·.realize extended) = effects := by
  obtain ⟨extended, hmodels, hagree, hnew⟩ := models_extend_block (level := level)
    (sort := .effect) (count := count) safe models
    (fun i => .effect (effects.getD i .pure))
    (fun i hi => getD_wf effectsWF (by omega)) (fun _ _ => ⟨_, rfl⟩)
  refine ⟨extended, hmodels, hagree, ?_⟩
  rw [MStore.freshEffs_fst]
  exact List.map_range_eq_of length fun i hi => congrArg SSolution.effOf (hnew i hi)

theorem MStore.freshModes_principal {store : MStore} {valuation : Valuation} (safe : store.Safe)
    (models : store.Models valuation) (length : modes.length = count)
    (modesWF : ∀ mode ∈ modes, mode.WF level) :
    ∃ extended, (store.freshModes level count).2.Models extended ∧
      Agree store.length valuation extended ∧
      (store.freshModes level count).1.map (·.realize extended) = modes := by
  obtain ⟨extended, hmodels, hagree, hnew⟩ := models_extend_block (level := level)
    (sort := .mode) (count := count) safe models
    (fun i => .mode (modes.getD i .borrow))
    (fun i hi => getD_wf modesWF (by omega)) (fun _ _ => ⟨_, rfl⟩)
  refine ⟨extended, hmodels, hagree, ?_⟩
  rw [MStore.freshModes_fst]
  exact List.map_range_eq_of length fun i hi => congrArg SSolution.modeOf (hnew i hi)

/-- Any type well-formed at the level can be chosen for a fresh type
metavariable. -/
theorem MStore.fresh_principal {store : MStore} {valuation : Valuation} {ty : SemTy}
    (safe : store.Safe) (models : store.Models valuation) (wf : ty.WF level) :
    ∃ extended, (store.fresh level).2.Models extended ∧
      Agree store.length valuation extended ∧
      (store.fresh level).1.realize extended = ty := by
  obtain ⟨extended, hmodels, hagree, hnew⟩ := models_extend_block (level := level)
    (sort := .type) (count := 1) safe models (fun _ => .type ty) (fun _ _ => wf)
    (fun _ _ => ⟨_, rfl⟩)
  exact ⟨extended, hmodels, hagree, congrArg SSolution.tyOf (hnew 0 (by omega))⟩

theorem MStore.freshEff_principal {store : MStore} {valuation : Valuation} {effect : SemEff}
    (safe : store.Safe) (models : store.Models valuation) (wf : effect.WF level) :
    ∃ extended, (store.freshEff level).2.Models extended ∧
      Agree store.length valuation extended ∧
      (store.freshEff level).1.realize extended = effect := by
  obtain ⟨extended, hmodels, hagree, hnew⟩ := models_extend_block (level := level)
    (sort := .effect) (count := 1) safe models (fun _ => .effect effect) (fun _ _ => wf)
    (fun _ _ => ⟨_, rfl⟩)
  exact ⟨extended, hmodels, hagree, congrArg SSolution.effOf (hnew 0 (by omega))⟩

theorem MStore.freshMode_principal {store : MStore} {valuation : Valuation} {mode : SemMode}
    (safe : store.Safe) (models : store.Models valuation) (wf : mode.WF level) :
    ∃ extended, (store.freshMode level).2.Models extended ∧
      Agree store.length valuation extended ∧
      (store.freshMode level).1.realize extended = mode := by
  obtain ⟨extended, hmodels, hagree, hnew⟩ := models_extend_block (level := level)
    (sort := .mode) (count := 1) safe models (fun _ => .mode mode) (fun _ _ => wf)
    (fun _ _ => ⟨_, rfl⟩)
  exact ⟨extended, hmodels, hagree, congrArg SSolution.modeOf (hnew 0 (by omega))⟩

/-! ### Three blocks

`allocate` and `instantiate` append a block of each sort. -/

/-- The entries of a block of each sort are unsolved and at `level`. -/
private theorem MStore.blocks_eq (store : MStore) (level n m p : Nat) :
    ∃ entries,
      store ++ List.replicate n ⟨.type, level, none⟩ ++
          List.replicate m ⟨.effect, level, none⟩ ++ List.replicate p ⟨.mode, level, none⟩ =
        store ++ entries ∧
      ∀ entry ∈ entries, entry.level = level ∧ entry.solution = none := by
  refine ⟨List.replicate n ⟨.type, level, none⟩ ++ List.replicate m ⟨.effect, level, none⟩ ++
    List.replicate p ⟨.mode, level, none⟩, by simp [List.append_assoc], ?_⟩
  intro entry h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h <;> rw [List.eq_of_mem_replicate h] <;> exact ⟨rfl, rfl⟩

/-- The sorts and levels of the metavariables of the three blocks. -/
private theorem MStore.blocks_entries (store : MStore) (level n m p : Nat) :
    let new := store ++ List.replicate n (⟨.type, level, none⟩ : MEntry) ++
      List.replicate m (⟨.effect, level, none⟩ : MEntry) ++
      List.replicate p (⟨.mode, level, none⟩ : MEntry)
    new.length = store.length + n + m + p ∧
      (∀ i < n, new.sortOf (store.length + i) = some .type ∧
        new.levelOf (store.length + i) = level) ∧
      (∀ i < m, new.sortOf (store.length + n + i) = some .effect ∧
        new.levelOf (store.length + n + i) = level) ∧
      (∀ i < p, new.sortOf (store.length + n + m + i) = some .mode ∧
        new.levelOf (store.length + n + m + i) = level) := by
  refine ⟨by simp [Nat.add_assoc], ?_, ?_, ?_⟩
  · intro i hi
    constructor
    · rw [MStore.sortOf_append_left _ (by simp; omega),
        MStore.sortOf_append_left _ (by simp; omega)]
      exact MStore.block_sortOf hi
    · rw [MStore.levelOf_append_left _ (by simp; omega),
        MStore.levelOf_append_left _ (by simp; omega)]
      exact MStore.block_levelOf hi
  · intro i hi
    have hl : store.length + n + i =
        (store ++ List.replicate n (⟨.type, level, none⟩ : MEntry)).length + i := by simp
    rw [hl]
    constructor
    · rw [MStore.sortOf_append_left _ (by simp; omega)]
      exact MStore.block_sortOf hi
    · rw [MStore.levelOf_append_left _ (by simp; omega)]
      exact MStore.block_levelOf hi
  · intro i hi
    have hl : store.length + n + m + i =
        (store ++ List.replicate n (⟨.type, level, none⟩ : MEntry) ++
          List.replicate m (⟨.effect, level, none⟩ : MEntry)).length + i := by simp [Nat.add_assoc]
    rw [hl]
    exact ⟨MStore.block_sortOf hi, MStore.block_levelOf hi⟩

/-- A model extends over three blocks, given well-formed images for them. -/
private theorem models_extend_blocks {store : MStore} {valuation : Valuation}
    {level n m p : Nat} (safe : store.Safe) (models : store.Models valuation)
    (tys : Nat → SemTy) (effs : Nat → SemEff) (modes : Nat → SemMode)
    (tysWF : ∀ i < n, (tys i).WF level) (effsWF : ∀ i < m, (effs i).WF level)
    (modesWF : ∀ i < p, (modes i).WF level) :
    ∃ extended,
      (store ++ List.replicate n (⟨.type, level, none⟩ : MEntry) ++
          List.replicate m (⟨.effect, level, none⟩ : MEntry) ++
          List.replicate p (⟨.mode, level, none⟩ : MEntry)).Models extended ∧
        Agree store.length valuation extended ∧
        (∀ i < n, extended (store.length + i) = .type (tys i)) ∧
        (∀ i < m, extended (store.length + n + i) = .effect (effs i)) ∧
        (∀ i < p, extended (store.length + n + m + i) = .mode (modes i)) := by
  obtain ⟨first, firstModels, firstAgree, firstNew⟩ := models_extend_block (level := level)
    (sort := .type) (count := n) safe models (fun i => .type (tys i)) tysWF
    (fun _ _ => ⟨_, rfl⟩)
  have firstSafe := MStore.append_unsolved_safe (count := n) (sort := .type) (level := level) safe
  obtain ⟨second, secondModels, secondAgree, secondNew⟩ := models_extend_block (level := level)
    (sort := .effect) (count := m) firstSafe firstModels (fun i => .effect (effs i)) effsWF
    (fun _ _ => ⟨_, rfl⟩)
  have secondSafe :=
    MStore.append_unsolved_safe (count := m) (sort := .effect) (level := level) firstSafe
  obtain ⟨third, thirdModels, thirdAgree, thirdNew⟩ := models_extend_block (level := level)
    (sort := .mode) (count := p) secondSafe secondModels (fun i => .mode (modes i)) modesWF
    (fun _ _ => ⟨_, rfl⟩)
  simp only [Agree] at firstAgree
  simp only [Agree, List.length_append, List.length_replicate] at secondAgree secondNew
  simp only [Agree, List.length_append, List.length_replicate] at thirdAgree thirdNew
  refine ⟨third, thirdModels, ?_, ?_, ?_, thirdNew⟩
  · intro id hid
    rw [firstAgree id hid, secondAgree id (by omega), thirdAgree id (by omega)]
  · intro i hi
    rw [← thirdAgree _ (by omega), ← secondAgree _ (by omega)]
    exact firstNew i hi
  · intro i hi
    rw [← thirdAgree _ (by omega)]
    exact secondNew i hi

/-! ### Sorted substitution -/

/-- `Q` holds of every metavariable of `ty` at the sort of each position it
occurs in. `Ty.WellSorted` is this with `Q` the store's sorts. -/
private def Ty.AllVars (Q : MSort → V → Prop) (ty : Ty V) : Prop :=
  (∀ id ∈ ty.typeVars, Q .type id) ∧ (∀ id ∈ ty.effectVars, Q .effect id) ∧
    (∀ id ∈ ty.modeVars, Q .mode id)

private def Eff.AllVars (Q : MSort → V → Prop) (effect : Eff V) : Prop :=
  (∀ id ∈ effect.typeVars, Q .type id) ∧ (∀ id ∈ effect.effectVars, Q .effect id) ∧
    (∀ id ∈ effect.modeVars, Q .mode id)

private def Mode.AllVars (Q : MSort → V → Prop) (mode : Mode V) : Prop :=
  ∀ id ∈ mode.vars, Q .mode id

/-- The images of a substitution's non-flexible positions satisfy `Q`. -/
private structure Ty.Subst.BoundAllVars (Q : MSort → W → Prop) (σ : Ty.Subst V W) : Prop where
  bvar : ∀ i, (σ.bvar i).AllVars Q
  rigid : ∀ l, (σ.rigid l).AllVars Q
  effBvar : ∀ i, (σ.effBvar i).AllVars Q
  effRigid : ∀ l, (σ.effRigid l).AllVars Q
  modeBvar : ∀ i, (σ.modeBvar i).AllVars Q
  modeRigid : ∀ l, (σ.modeRigid l).AllVars Q

private theorem Ty.allVars_arrow {Q : MSort → V → Prop} {domain codomain : Ty V} {mode : Mode V}
    {effect : Eff V} :
    (Ty.arrow domain mode effect codomain).AllVars Q ↔
      domain.AllVars Q ∧ mode.AllVars Q ∧ effect.AllVars Q ∧ codomain.AllVars Q := by
  simp only [Ty.AllVars, Eff.AllVars, Mode.AllVars, Ty.typeVars, Ty.effectVars, Ty.modeVars,
    List.mem_append, or_imp, forall_and]
  tauto

private theorem Ty.allVars_app {Q : MSort → V → Prop} {function argument : Ty V} :
    (Ty.app function argument).AllVars Q ↔ function.AllVars Q ∧ argument.AllVars Q := by
  simp only [Ty.AllVars, Ty.typeVars, Ty.effectVars, Ty.modeVars, List.mem_append, or_imp,
    forall_and]
  tauto

mutual
private theorem Ty.allVars_subst {Q : MSort → W → Prop} {σ : Ty.Subst V W}
    (bound : σ.BoundAllVars Q) (ty : Ty V)
    (vars : ty.AllVars (fun sort v => match sort with
      | .type => (σ.var v).AllVars Q
      | .effect => (σ.effVar v).AllVars Q
      | .mode => (σ.modeVar v).AllVars Q)) :
    (ty.subst σ).AllVars Q := by
  cases ty with
  | prim _ | con _ =>
      simp [Ty.subst, Ty.AllVars, Ty.typeVars, Ty.effectVars, Ty.modeVars]
  | bvar i => exact bound.bvar i
  | rigid l => exact bound.rigid l
  | var v => exact vars.1 v (by simp [Ty.typeVars])
  | arrow d mode e c =>
      rw [Ty.allVars_arrow] at vars
      obtain ⟨hd, hm, he, hc⟩ := vars
      simp only [Ty.subst]
      rw [Ty.allVars_arrow]
      refine ⟨Ty.allVars_subst bound d hd, ?_, Eff.allVars_subst bound e he,
        Ty.allVars_subst bound c hc⟩
      cases mode with
      | borrow | own => simp [Mode.subst, Mode.AllVars, Mode.vars]
      | bvar i => exact bound.modeBvar i
      | rigid l => exact bound.modeRigid l
      | var v => exact hm v (by simp [Mode.vars])
  | app d c =>
      rw [Ty.allVars_app] at vars
      simp only [Ty.subst]
      rw [Ty.allVars_app]
      exact ⟨Ty.allVars_subst bound d vars.1, Ty.allVars_subst bound c vars.2⟩

private theorem Eff.allVars_subst {Q : MSort → W → Prop} {σ : Ty.Subst V W}
    (bound : σ.BoundAllVars Q) (effect : Eff V)
    (vars : effect.AllVars (fun sort v => match sort with
      | .type => (σ.var v).AllVars Q
      | .effect => (σ.effVar v).AllVars Q
      | .mode => (σ.modeVar v).AllVars Q)) :
    (effect.subst σ).AllVars Q := by
  cases effect with
  | pure => simp [Eff.subst, Eff.AllVars, Eff.typeVars, Eff.effectVars, Eff.modeVars]
  | bvar i => exact bound.effBvar i
  | rigid l => exact bound.effRigid l
  | var v => exact vars.2.1 v (by simp [Eff.effectVars])
  | reads version =>
      simp only [Eff.subst]
      exact Ty.allVars_subst bound version vars
end

/-- A variable of a type occurs in some position of it. -/
private theorem Ty.mem_positions {ty : Ty V} {id : V} (h : id ∈ ty.vars) :
    id ∈ ty.typeVars ∨ id ∈ ty.effectVars ∨ id ∈ ty.modeVars := by
  have h' : id ∈ (ty.bind .var .var .var).vars := by rwa [Ty.bind_var]
  rcases Ty.mem_vars_bind.mp h' with ⟨v, hv, hid⟩ | ⟨v, hv, hid⟩ | ⟨v, hv, hid⟩ <;>
    simp only [Ty.vars, Eff.vars, Mode.vars, List.mem_singleton] at hid <;> subst hid
  · exact Or.inl hv
  · exact Or.inr (Or.inl hv)
  · exact Or.inr (Or.inr hv)

/-- A variable in some position of a type is a variable of it. -/
private theorem Ty.positions_mem {ty : Ty V} {id : V}
    (h : id ∈ ty.typeVars ∨ id ∈ ty.effectVars ∨ id ∈ ty.modeVars) : id ∈ ty.vars := by
  have h' : id ∈ (ty.bind .var .var .var).vars := by
    refine Ty.mem_vars_bind.mpr ?_
    rcases h with h | h | h
    · exact Or.inl ⟨id, h, by simp [Ty.vars]⟩
    · exact Or.inr (Or.inl ⟨id, h, by simp [Eff.vars]⟩)
    · exact Or.inr (Or.inr ⟨id, h, by simp [Mode.vars]⟩)
  rwa [Ty.bind_var] at h'

private theorem Ty.forall_vars_of_allVars {P : V → Prop} {ty : Ty V}
    (h : ty.AllVars (fun _ => P)) : ∀ id ∈ ty.vars, P id := by
  intro id hid
  rcases Ty.mem_positions hid with m | m | m
  · exact h.1 id m
  · exact h.2.1 id m
  · exact h.2.2 id m

private theorem Ty.allVars_of_forall_vars {P : V → Prop} {ty : Ty V}
    (h : ∀ id ∈ ty.vars, P id) : ty.AllVars (fun _ => P) :=
  ⟨fun id m => h id (Ty.positions_mem (Or.inl m)),
    fun id m => h id (Ty.positions_mem (Or.inr (Or.inl m))),
    fun id m => h id (Ty.positions_mem (Or.inr (Or.inr m)))⟩

/-! ### Annotations -/

theorem MStore.allocate_snd (store : MStore) (level : Nat) (template : Template) :
    (store.allocate level template).2 =
      store ++ List.replicate template.typeVars.dedup.length ⟨.type, level, none⟩ ++
        List.replicate template.effectVars.dedup.length ⟨.effect, level, none⟩ ++
        List.replicate template.modeVars.dedup.length ⟨.mode, level, none⟩ :=
  rfl

/-- `allocate` is `bind` with the metavariables of `Template.holeIds`. -/
theorem MStore.allocate_fst (store : MStore) (level : Nat) (template : Template) :
    (store.allocate level template).1 =
      template.bind (fun name => .var ((template.holeIds store.length).1 name))
        (fun name => .var ((template.holeIds store.length).2.1 name))
        (fun name => .var ((template.holeIds store.length).2.2 name)) :=
  rfl

private theorem idxOf_dedup_lt {l : List String} {name : String} (h : name ∈ l) :
    l.dedup.idxOf name < l.dedup.length :=
  List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr h)

/-- Every hole's metavariable is new, of the sort of the hole and at
`level`. -/
theorem MStore.allocate_holes (store : MStore) (level : Nat) (template : Template) :
    let store' := (store.allocate level template).2
    let ids := template.holeIds store.length
    (∀ name ∈ template.typeVars, store.length ≤ ids.1 name ∧ ids.1 name < store'.length ∧
        store'.sortOf (ids.1 name) = some .type ∧ store'.levelOf (ids.1 name) = level) ∧
      (∀ name ∈ template.effectVars, store.length ≤ ids.2.1 name ∧
        ids.2.1 name < store'.length ∧
        store'.sortOf (ids.2.1 name) = some .effect ∧ store'.levelOf (ids.2.1 name) = level) ∧
      (∀ name ∈ template.modeVars, store.length ≤ ids.2.2 name ∧
        ids.2.2 name < store'.length ∧
        store'.sortOf (ids.2.2 name) = some .mode ∧ store'.levelOf (ids.2.2 name) = level) := by
  obtain ⟨length, types, effects, modes⟩ := MStore.blocks_entries store level
    template.typeVars.dedup.length template.effectVars.dedup.length
    template.modeVars.dedup.length
  rw [← MStore.allocate_snd] at length types effects modes
  refine ⟨?_, ?_, ?_⟩
  · intro name hname
    have hi := idxOf_dedup_lt hname
    simp only [Template.holeIds]
    exact ⟨by omega, by omega, types _ hi⟩
  · intro name hname
    have hi := idxOf_dedup_lt hname
    simp only [Template.holeIds]
    exact ⟨by omega, by omega, effects _ hi⟩
  · intro name hname
    have hi := idxOf_dedup_lt hname
    simp only [Template.holeIds]
    exact ⟨by omega, by omega, modes _ hi⟩

/-- A predicate on metavariables and sorts that holds of every hole's
metavariable holds throughout the allocated type. -/
private theorem MStore.allocate_allVars {store : MStore} {level : Nat} {template : Template}
    {Q : MSort → Nat → Prop}
    (types : ∀ name ∈ template.typeVars, Q .type ((template.holeIds store.length).1 name))
    (effects : ∀ name ∈ template.effectVars,
      Q .effect ((template.holeIds store.length).2.1 name))
    (modes : ∀ name ∈ template.modeVars, Q .mode ((template.holeIds store.length).2.2 name)) :
    (store.allocate level template).1.AllVars Q := by
  rw [MStore.allocate_fst, Ty.bind]
  refine Ty.allVars_subst ?_ template ⟨?_, ?_, ?_⟩
  · constructor <;> intro <;>
      simp [Ty.Subst.ofVars, Ty.AllVars, Eff.AllVars, Mode.AllVars, Ty.typeVars, Ty.effectVars,
        Ty.modeVars, Eff.typeVars, Eff.effectVars, Eff.modeVars, Mode.vars]
  · intro name hname
    simpa [Ty.Subst.ofVars, Ty.AllVars, Ty.typeVars, Ty.effectVars, Ty.modeVars]
      using types name hname
  · intro name hname
    simpa [Ty.Subst.ofVars, Eff.AllVars, Eff.typeVars, Eff.effectVars, Eff.modeVars]
      using effects name hname
  · intro name hname
    simpa [Ty.Subst.ofVars, Mode.AllVars, Mode.vars] using modes name hname

/-- Realizing an allocated template substitutes its fresh metavariables. -/
private theorem allocate_realize (store : MStore) (level : Nat) (template : Template)
    (valuation : Valuation) :
    (store.allocate level template).1.realize valuation =
      template.bind (fun name => valuation.ty ((template.holeIds store.length).1 name))
        (fun name => valuation.eff ((template.holeIds store.length).2.1 name))
        (fun name => valuation.mode ((template.holeIds store.length).2.2 name)) := by
  rw [Ty.realize, MStore.allocate_fst, Ty.bind_bind]
  rfl

/-- The allocated type is the template with holes replaced by fresh
metavariables. -/
theorem MStore.allocate_wf {store : MStore} {template : Template} (wf : template.WF level) :
    (store.allocate level template).1.WF level ∧
      (store.allocate level template).1.Allocated (store.allocate level template).2 ∧
      (∀ id ∈ (store.allocate level template).1.vars, store.length ≤ id) ∧
      (store.allocate level template).1.WellSorted (store.allocate level template).2 := by
  obtain ⟨types, effects, modes⟩ := MStore.allocate_holes store level template
  have new : (store.allocate level template).1.AllVars (fun _ id =>
      store.length ≤ id ∧ id < (store.allocate level template).2.length) :=
    MStore.allocate_allVars (fun n h => ⟨(types n h).1, (types n h).2.1⟩)
      (fun n h => ⟨(effects n h).1, (effects n h).2.1⟩)
      (fun n h => ⟨(modes n h).1, (modes n h).2.1⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MStore.allocate_fst]
    exact Ty.scoped_bind wf (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
  · intro id hid
    exact (Ty.forall_vars_of_allVars new id hid).2
  · intro id hid
    exact (Ty.forall_vars_of_allVars new id hid).1
  · exact MStore.allocate_allVars
      (Q := fun sort id => (store.allocate level template).2.sortOf id = some sort)
      (fun n h => (types n h).2.2.1) (fun n h => (effects n h).2.2.1)
      (fun n h => (modes n h).2.2.1)

/-- Every realization of an allocated template matches the template. -/
theorem MStore.allocate_sound (store : MStore) (level : Nat) (template : Template)
    (valuation : Valuation) :
    template.Matches ((store.allocate level template).1.realize valuation) :=
  ⟨_, _, _, (allocate_realize store level template valuation).symm⟩

/-- Every type the template matches, well-formed at the level, is a
realization of the allocated template. -/
theorem MStore.allocate_principal {store : MStore} {valuation : Valuation} {template : Template}
    {ty : SemTy} (safe : store.Safe) (models : store.Models valuation)
    (fits : template.Matches ty) (wf : ty.WF level) :
    ∃ extended, (store.allocate level template).2.Models extended ∧
      Agree store.length valuation extended ∧
      (store.allocate level template).1.realize extended = ty := by
  obtain ⟨holes, effectHoles, modeHoles, hbind⟩ := fits
  have hscoped : (template.bind holes effectHoles modeHoles).Scoped level 0 0 0 := by
    rw [hbind]; exact wf
  obtain ⟨_, typesWF, effectsWF, modesWF⟩ := Ty.scoped_of_bind hscoped
  have dedup : ∀ (l : List String) (i : Nat), i < l.dedup.length → l.dedup.getD i "" ∈ l := by
    intro l i hi
    exact getD_wf (P := (· ∈ l)) (fun _ h => List.mem_dedup.mp h) hi
  obtain ⟨extended, hmodels, hagree, types, effects, modes⟩ :=
    models_extend_blocks (level := level) safe models
      (fun i => holes (template.typeVars.dedup.getD i ""))
      (fun i => effectHoles (template.effectVars.dedup.getD i ""))
      (fun i => modeHoles (template.modeVars.dedup.getD i ""))
      (fun i hi => typesWF _ (dedup _ i hi)) (fun i hi => effectsWF _ (dedup _ i hi))
      (fun i hi => modesWF _ (dedup _ i hi))
  have back : ∀ (l : List String) (name : String), name ∈ l →
      l.dedup.getD (l.dedup.idxOf name) "" = name := by
    intro l name h
    rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf (List.mem_dedup.mpr h)]
    rfl
  refine ⟨extended, ?_, hagree, ?_⟩
  · rw [MStore.allocate_snd]
    exact hmodels
  · rw [allocate_realize, ← hbind]
    apply Ty.bind_congr
    · intro name hname
      show (extended (store.length + template.typeVars.dedup.idxOf name)).tyOf = holes name
      rw [types _ (idxOf_dedup_lt hname), back _ _ hname]
      rfl
    · intro name hname
      show (extended (store.length + template.typeVars.dedup.length +
        template.effectVars.dedup.idxOf name)).effOf = effectHoles name
      rw [effects _ (idxOf_dedup_lt hname), back _ _ hname]
      rfl
    · intro name hname
      show (extended (store.length + template.typeVars.dedup.length +
        template.effectVars.dedup.length + template.modeVars.dedup.idxOf name)).modeOf =
          modeHoles name
      rw [modes _ (idxOf_dedup_lt hname), back _ _ hname]
      rfl

/-- The parameter type of a lambda: a fresh metavariable or an allocated
annotation. Fails exactly on an annotation with an out-of-scope variable. -/
theorem paramTy_spec {store : MStore} (safe : store.Safe) :
    match paramTy k store param with
    | some (ty, store') =>
        (∃ entries, store' = store ++ entries ∧
          ∀ entry ∈ entries, entry.level = k ∧ entry.solution = none) ∧
        ty.WF k ∧ ty.Allocated store' ∧ (∀ id ∈ ty.vars, store.length ≤ id) ∧
        ty.WellSorted store' ∧
        (∀ valuation, Template.MatchesOpt param (ty.realize valuation)) ∧
        ∀ valuation paramSem, store.Models valuation → Template.MatchesOpt param paramSem →
          paramSem.WF k →
          ∃ extended, store'.Models extended ∧ Agree store.length valuation extended ∧
            ty.realize extended = paramSem
    | none => ∀ paramSem : SemTy, Template.MatchesOpt param paramSem → ¬ paramSem.WF k := by
  cases param with
  | none =>
    dsimp only [paramTy]
    obtain ⟨hwf, halloc, _, hsorted⟩ := MStore.fresh_wf store k k
    refine ⟨⟨[⟨.type, k, none⟩], rfl, by simp⟩, hwf, halloc, ?_, hsorted, fun _ => trivial, ?_⟩
    · simp [MStore.fresh, Ty.vars]
    · intro valuation paramSem hmodels _ hsem
      exact MStore.fresh_principal safe hmodels hsem
  | some template =>
    by_cases hwf : template.WF k
    · dsimp only [paramTy]
      rw [if_pos hwf]
      obtain ⟨hWF, halloc, hbound, hsorted⟩ := MStore.allocate_wf (store := store) hwf
      exact ⟨MStore.blocks_eq _ _ _ _ _, hWF, halloc, hbound, hsorted,
        fun valuation => MStore.allocate_sound store k template valuation,
        fun _ _ hmodels hmatch hsem => MStore.allocate_principal safe hmodels hmatch hsem⟩
    · dsimp only [paramTy]
      rw [if_neg hwf]
      intro paramSem hmatch hsem
      exact hwf (Template.Matches.wf hmatch hsem)

/-! ## Anchoring -/

/-- Nothing is allocated from the frontier on. -/
theorem MStore.Anchored.of_length (store : MStore) (level : Nat) :
    store.Anchored store.length level := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro id hstart _ _ _ _; omega)

/-- Entries appended above `level` are not `Anchored`'s concern. -/
theorem MStore.Anchored.append {store : MStore} (anchored : store.Anchored start level)
    {entries : List MEntry} (above : ∀ entry ∈ entries, level < entry.level) :
    (store ++ entries).Anchored start level := by
  have old : ∀ id, id < (store ++ entries).length → (store ++ entries).levelOf id ≤ level →
      id < store.length := by
    intro id hlen hlev
    by_contra hlt
    rw [List.length_append] at hlen
    have hi : id - store.length < entries.length := by omega
    rw [MStore.levelOf, List.getElem?_append_right (by omega),
      List.getElem?_eq_getElem hi] at hlev
    exact absurd (above _ (List.getElem_mem hi)) (Nat.not_lt.mpr hlev)
  have lookup : ∀ id ty, store.lookup id = some ty → (store ++ entries).lookup id = some ty := by
    intro id ty h
    have hlt : id < store.length := by
      by_contra hlt
      simp [MStore.lookup, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
    simpa [MStore.lookup, List.getElem?_append_left hlt] using h
  have lookupEff : ∀ id e, store.lookupEff id = some e →
      (store ++ entries).lookupEff id = some e := by
    intro id e h
    have hlt : id < store.length := by
      by_contra hlt
      simp [MStore.lookupEff, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
    simpa [MStore.lookupEff, List.getElem?_append_left hlt] using h
  have lookupMode : ∀ id m, store.lookupMode id = some m →
      (store ++ entries).lookupMode id = some m := by
    intro id m h
    have hlt : id < store.length := by
      by_contra hlt
      simp [MStore.lookupMode, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
    simpa [MStore.lookupMode, List.getElem?_append_left hlt] using h
  refine ⟨?_, ?_, ?_⟩
  · intro id hstart hlen hlev hnone hsort
    have hlt := old id hlen hlev
    rw [MStore.levelOf_append_left _ hlt] at hlev
    rw [MStore.sortOf_append_left _ hlt] at hsort
    have hnone' : store.lookup id = none := by
      simpa [MStore.lookup, List.getElem?_append_left hlt] using hnone
    rcases anchored.1 id hstart hlt hlev hnone' hsort with
      ⟨outer, ty, ho, hl, hm⟩ | ⟨outer, e, ho, hl, hm⟩
    · exact Or.inl ⟨outer, ty, ho, lookup _ _ hl, hm⟩
    · exact Or.inr ⟨outer, e, ho, lookupEff _ _ hl, hm⟩
  · intro id hstart hlen hlev hnone hsort
    have hlt := old id hlen hlev
    rw [MStore.levelOf_append_left _ hlt] at hlev
    rw [MStore.sortOf_append_left _ hlt] at hsort
    have hnone' : store.lookupEff id = none := by
      simpa [MStore.lookupEff, List.getElem?_append_left hlt] using hnone
    obtain ⟨outer, ⟨ty, ho, hl, hm⟩ | ⟨e, ho, hl, hm⟩⟩ :=
      anchored.2.1 id hstart hlt hlev hnone' hsort
    · exact ⟨outer, Or.inl ⟨ty, ho, lookup _ _ hl, hm⟩⟩
    · exact ⟨outer, Or.inr ⟨e, ho, lookupEff _ _ hl, hm⟩⟩
  · intro id hstart hlen hlev hnone hsort
    have hlt := old id hlen hlev
    rw [MStore.levelOf_append_left _ hlt] at hlev
    rw [MStore.sortOf_append_left _ hlt] at hsort
    have hnone' : store.lookupMode id = none := by
      simpa [MStore.lookupMode, List.getElem?_append_left hlt] using hnone
    obtain ⟨outer, ⟨ty, ho, hl, hm⟩ | ⟨e, ho, hl, hm⟩ | ⟨m, ho, hl, hm⟩⟩ :=
      anchored.2.2 id hstart hlt hlev hnone' hsort
    · exact ⟨outer, Or.inl ⟨ty, ho, lookup _ _ hl, hm⟩⟩
    · exact ⟨outer, Or.inr (Or.inl ⟨e, ho, lookupEff _ _ hl, hm⟩)⟩
    · exact ⟨outer, Or.inr (Or.inr ⟨m, ho, lookupMode _ _ hl, hm⟩)⟩

/-- Metavariables appended above `level` are not `Anchored`'s concern. -/
theorem MStore.Anchored.append_unsolved {store : MStore} (anchored : store.Anchored start level)
    (above : level < level') :
    (store ++ List.replicate count (⟨sort, level', none⟩ : MEntry)).Anchored start level :=
  anchored.append fun entry h => by rw [List.eq_of_mem_replicate h]; exact above

/-! ## Contexts and schemes -/

theorem Ctx.realize_cons (scheme : Scheme Nat) (ctx : Ctx Nat) (valuation : Valuation) :
    Ctx.realize (scheme :: ctx) valuation = scheme.realize valuation :: ctx.realize valuation :=
  rfl

theorem Scheme.realize_mono (ty : InfTy) (valuation : Valuation) :
    (Scheme.mono ty).realize valuation = .mono (ty.realize valuation) :=
  rfl

theorem Ctx.realize_getElem? (ctx : Ctx Nat) (valuation : Valuation) (index : Nat) :
    (ctx.realize valuation)[index]? = (ctx[index]?).map (·.realize valuation) := by
  unfold Ctx.realize
  rw [List.getElem?_map]

/-- A signature's scheme has no metavariables. -/
theorem Scheme.realize_lift (scheme : Scheme Empty) (valuation : Valuation) :
    (scheme.lift : Scheme Nat).realize valuation = scheme := by
  obtain ⟨arity, effects, modes, body⟩ := scheme
  show (⟨arity, effects, modes,
      (body.lift : InfTy).bind valuation.ty valuation.eff valuation.mode⟩ : Scheme Empty) =
    ⟨arity, effects, modes, body⟩
  rw [Ty.lift_bind, Ty.lift_self]

/-- Realizing an instance: realize the scheme and the arguments. The scheme's
metavariables must have `bvar`-free images, as they do under any model. -/
theorem Scheme.realize_inst (scheme : Scheme Nat) (args : List InfTy) (effects : List InfEff)
    (modes : List InfMode) {valuation : Valuation}
    (closed : ∀ id ∈ scheme.body.vars, (valuation id).WF k) :
    (scheme.inst args effects modes).realize valuation =
      (scheme.realize valuation).inst (args.map (·.realize valuation))
        (effects.map (·.realize valuation)) (modes.map (·.realize valuation)) := by
  unfold Scheme.realize Ty.realize Eff.realize Mode.realize
  exact Scheme.inst_bind scheme args effects modes (fun id h => (closed id h).tyOf)
    (fun id h => (closed id h).effOf) (fun id h => (closed id h).modeOf)

theorem Ctx.realize_congr {ctx : Ctx Nat} {first second : Valuation} {frontier : Nat}
    (allocated : ∀ scheme ∈ ctx, ∀ id ∈ scheme.body.vars, id < frontier)
    (agree : Agree frontier first second) : ctx.realize first = ctx.realize second := by
  unfold Ctx.realize
  apply List.map_congr_left
  intro scheme hscheme
  obtain ⟨arity, effects, modes, body⟩ := scheme
  simpa [Scheme.realize, Scheme.bind, Ty.realize] using
    Ty.realize_congr (ty := body) (allocated ⟨arity, effects, modes, body⟩ hscheme) agree

/-- Valuations that agree on a context's metavariables realize it alike. -/
theorem Ctx.realize_congr_vars {ctx : Ctx Nat} {first second : Valuation}
    (agree : ∀ scheme ∈ ctx, ∀ id ∈ scheme.body.vars, first id = second id) :
    ctx.realize first = ctx.realize second := by
  unfold Ctx.realize
  apply List.map_congr_left
  intro scheme mem
  have all := Ty.allVars_of_forall_vars (P := fun id => first id = second id)
    (ty := scheme.body) (agree scheme mem)
  have same : scheme.body.realize first = scheme.body.realize second :=
    Ty.bind_congr
      (fun id hid => congrArg SSolution.tyOf (all.1 id hid))
      (fun id hid => congrArg SSolution.effOf (all.2.1 id hid))
      (fun id hid => congrArg SSolution.modeOf (all.2.2 id hid))
  simpa [Scheme.realize, Scheme.bind, Ty.realize] using same

/-- Valuations that agree on the metavariables at or below `level` realize a
context whose metavariables are all at or below `level` alike. -/
theorem Ctx.realize_congr_levels {ctx : Ctx Nat} {store : MStore} {first second : Valuation}
    (levels : ∀ scheme ∈ ctx, scheme.body.LevelBounded store level)
    (agree : ∀ id, store.levelOf id ≤ level → first id = second id) :
    ctx.realize first = ctx.realize second := by
  unfold Ctx.realize
  apply List.map_congr_left
  intro scheme hscheme
  have all := Ty.allVars_of_forall_vars (P := fun id => first id = second id)
    (ty := scheme.body) fun id hid => agree id (levels scheme hscheme id hid)
  have hb : scheme.body.realize first = scheme.body.realize second :=
    Ty.bind_congr
      (fun id hid => congrArg SSolution.tyOf (all.1 id hid))
      (fun id hid => congrArg SSolution.effOf (all.2.1 id hid))
      (fun id hid => congrArg SSolution.modeOf (all.2.2 id hid))
  simpa [Scheme.realize, Scheme.bind, Ty.realize] using hb

theorem Ctx.realize_wf {ctx : Ctx Nat} {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (wf : ∀ scheme ∈ ctx, scheme.WF k)
    (allocated : ∀ scheme ∈ ctx, scheme.body.Allocated store)
    (levels : ∀ scheme ∈ ctx, scheme.body.LevelBounded store k) :
    (ctx.realize valuation).WF k := by
  unfold Ctx.realize Ctx.WF
  intro realized hrealized
  obtain ⟨scheme, hscheme, rfl⟩ := List.mem_map.mp hrealized
  have image : ∀ id ∈ scheme.body.vars, (valuation id).WF k := fun id hid =>
    (MStore.Models.image_wf models (allocated scheme hscheme id hid)).mono
      (levels scheme hscheme id hid)
  have all := Ty.allVars_of_forall_vars (ty := scheme.body) image
  show (scheme.body.bind valuation.ty valuation.eff valuation.mode).Scoped k scheme.arity
    scheme.effects scheme.modes
  exact Ty.scoped_bind (wf scheme hscheme)
    (fun id hid => Ty.Scoped.mono (all.1 id hid).tyOf (Nat.le_refl _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _))
    (fun id hid => Ty.Eff.Scoped.mono (all.2.1 id hid).effOf (Nat.le_refl _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _))
    (fun id hid => Ty.Mode.Scoped.mono (all.2.2 id hid).modeOf (Nat.le_refl _) (Nat.zero_le _))

/-- The scheme an explicit let binds: the completed generic type, closed. Its
realization is the closed realization, when the completed type's
metavariables are outer (images well-formed at the outer depth `k`). -/
theorem Scheme.realize_closeRigids {ty : InfTy} {valuation : Valuation}
    (images : ∀ id ∈ ty.vars, (valuation id).WF k) :
    (⟨n, m, p, ty.closeRigids k n m p⟩ : Scheme Nat).realize valuation =
      ⟨n, m, p, (ty.realize valuation).closeRigids k n m p⟩ := by
  have all := Ty.allVars_of_forall_vars (ty := ty) images
  show (⟨n, m, p, (ty.closeRigids k n m p).bind valuation.ty valuation.eff valuation.mode⟩ :
      Scheme Empty) = ⟨n, m, p, (ty.realize valuation).closeRigids k n m p⟩
  exact congrArg (Scheme.mk n m p) (Ty.closeRigids_bind (fun id h => (all.1 id h).tyOf)
    (fun id h => (all.2.1 id h).effOf) (fun id h => (all.2.2 id h).modeOf))

/-! ## Instantiation -/

private theorem le_sum_of_mem {l : List Nat} {n : Nat} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega

/-- What `MStore.instantiate level scheme` guarantees of the instance `ty`, the
type arguments `args` and the extended store `store'`. -/
structure MStore.Instantiated (store : MStore) (level : Nat) (scheme : Scheme Nat) (ty : InfTy)
    (args : List InfTy) (store' : MStore) : Prop where
  /-- The store is extended by unsolved entries at `level`. -/
  extended : ∃ entries, store' = store ++ entries ∧
    ∀ entry ∈ entries, entry.level = level ∧ entry.solution = none
  safe : store'.Safe
  tyWF : ty.WF level
  tyAllocated : ty.Allocated store'
  tyLevels : scheme.body.LevelBounded store level → ty.LevelBounded store' level
  tySorted : ty.WellSorted store'
  argsLength : args.length = scheme.arity
  argsSpec : ∀ arg ∈ args, arg.WF level ∧ arg.Allocated store' ∧ arg.LevelBounded store' level ∧
    arg.WellSorted store'
  /-- Every model of the new store is a model of the old one, under which `ty`
  is an instance of the scheme at the type arguments. -/
  sound : ∀ valuation, store'.Models valuation →
    store.Models valuation ∧
      ∃ (effects : List SemEff) (modes : List SemMode),
        effects.length = scheme.effects ∧ modes.length = scheme.modes ∧
        (∀ arg ∈ args.map (·.realize valuation), arg.WF level) ∧
        (∀ effect ∈ effects, effect.WF level) ∧ (∀ mode ∈ modes, mode.WF level) ∧
        ty.realize valuation =
          (scheme.realize valuation).inst (args.map (·.realize valuation)) effects modes
  /-- Every instance of the scheme, under a model of the old store, is
  realized. -/
  principal : ∀ valuation, store.Models valuation →
    ∀ (argsSem : List SemTy) (effects : List SemEff) (modes : List SemMode),
      argsSem.length = scheme.arity → effects.length = scheme.effects →
      modes.length = scheme.modes →
      (∀ arg ∈ argsSem, arg.WF level) → (∀ effect ∈ effects, effect.WF level) →
      (∀ mode ∈ modes, mode.WF level) →
      ∃ extended, store'.Models extended ∧ Agree store.length valuation extended ∧
        args.map (·.realize extended) = argsSem ∧
        ty.realize extended = (scheme.realize valuation).inst argsSem effects modes

/-- Instantiating a scheme with fresh metavariables is sound and
principal. -/
theorem MStore.instantiate_spec {store store' : MStore} {level : Nat} {scheme : Scheme Nat}
    {ty : InfTy} {args : List InfTy} (safe : store.Safe) (wf : scheme.WF level)
    (allocated : scheme.body.Allocated store) (sorted : scheme.body.WellSorted store)
    (run : store.instantiate level scheme = (ty, args, store')) :
    store.Instantiated level scheme ty args store' := by
  simp only [MStore.instantiate, MStore.freshMany, MStore.freshEffs, MStore.freshModes,
    Prod.mk.injEq] at run
  obtain ⟨hty, hargs, hstore⟩ := run
  simp only [List.length_append, List.length_replicate] at hty
  -- the three lists of fresh metavariables
  generalize heffs : (List.range scheme.effects).map
    (fun i => (Eff.var (store.length + scheme.arity + i) : InfEff)) = effs at hty
  generalize hmds : (List.range scheme.modes).map
    (fun i => (Mode.var (store.length + scheme.arity + scheme.effects + i) : InfMode)) = mds at hty
  rw [hargs] at hty
  obtain ⟨length, types, effects, modes⟩ :=
    MStore.blocks_entries store level scheme.arity scheme.effects scheme.modes
  rw [hstore] at length types effects modes
  have argsLength : args.length = scheme.arity := by rw [← hargs]; simp
  have effsLength : effs.length = scheme.effects := by rw [← heffs]; simp
  have mdsLength : mds.length = scheme.modes := by rw [← hmds]; simp
  have extended : ∃ entries, store' = store ++ entries ∧
      ∀ entry ∈ entries, entry.level = level ∧ entry.solution = none := by
    rw [← hstore]; exact MStore.blocks_eq _ _ _ _ _
  obtain ⟨entries, heq, hentries⟩ := extended
  have unsolved : ∀ entry ∈ entries, entry.solution = none := fun e h => (hentries e h).2
  have safe' : store'.Safe := heq ▸ MStore.append_safe safe unsolved
  have grows : store.length ≤ store'.length := by omega
  have argsSpec : ∀ arg ∈ args, arg.WF level ∧ arg.Allocated store' ∧
      arg.LevelBounded store' level ∧ arg.WellSorted store' := by
    intro arg harg
    rw [← hargs] at harg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp harg
    rw [List.mem_range] at hi
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
    · intro id hid
      simp only [Ty.vars, List.mem_singleton] at hid
      omega
    · intro id hid
      simp only [Ty.vars, List.mem_singleton] at hid
      subst hid
      exact le_of_eq (types i hi).2
    · intro id hid
      simp only [Ty.typeVars, List.mem_singleton] at hid
      subst hid
      exact (types i hi).1
    · intro id hid
      simp [Ty.effectVars] at hid
    · intro id hid
      simp [Ty.modeVars] at hid
  -- what holds of the scheme's and the fresh metavariables holds of `ty`
  have instAll : ∀ (Q : MSort → Nat → Prop), scheme.body.AllVars Q →
      (∀ i < scheme.arity, Q .type (store.length + i)) →
      (∀ i < scheme.effects, Q .effect (store.length + scheme.arity + i)) →
      (∀ i < scheme.modes, Q .mode (store.length + scheme.arity + scheme.effects + i)) →
      ty.AllVars Q := by
    intro Q body qt qe qm
    rw [← hty]
    refine Ty.allVars_subst ?_ scheme.body ⟨?_, ?_, ?_⟩
    · have argsAll : ∀ a ∈ args, a.AllVars Q := by
        intro a ha
        rw [← hargs] at ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        simpa [Ty.AllVars, Ty.typeVars, Ty.effectVars, Ty.modeVars]
          using qt i (List.mem_range.mp hi)
      have effsAll : ∀ a ∈ effs, a.AllVars Q := by
        intro a ha
        rw [← heffs] at ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        simpa [Eff.AllVars, Eff.typeVars, Eff.effectVars, Eff.modeVars]
          using qe i (List.mem_range.mp hi)
      have mdsAll : ∀ a ∈ mds, a.AllVars Q := by
        intro a ha
        rw [← hmds] at ha
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        simpa [Mode.AllVars, Mode.vars] using qm i (List.mem_range.mp hi)
      have pick : ∀ {α : Type} {P : α → Prop} {l : List α} {d : α} {i : Nat},
          (∀ a ∈ l, P a) → P d → P (l.getD i d) := by
        intro α P l d i all hd
        by_cases hi : i < l.length
        · exact getD_wf all hi
        · rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      constructor
      · intro i
        exact pick (P := Ty.AllVars Q) argsAll
          (by simp [Ty.AllVars, Ty.typeVars, Ty.effectVars, Ty.modeVars])
      · intro l
        simp [Ty.Subst.instantiate, Ty.AllVars, Ty.typeVars, Ty.effectVars, Ty.modeVars]
      · intro i
        exact pick (P := Eff.AllVars Q) effsAll
          (by simp [Eff.AllVars, Eff.typeVars, Eff.effectVars, Eff.modeVars])
      · intro l
        simp [Ty.Subst.instantiate, Eff.AllVars, Eff.typeVars, Eff.effectVars, Eff.modeVars]
      · intro i
        exact pick (P := Mode.AllVars Q) mdsAll (by simp [Mode.AllVars, Mode.vars])
      · intro l
        simp [Ty.Subst.instantiate, Mode.AllVars, Mode.vars]
    · intro v hv
      simpa [Ty.Subst.instantiate, Ty.AllVars, Ty.typeVars, Ty.effectVars, Ty.modeVars]
        using body.1 v hv
    · intro v hv
      simpa [Ty.Subst.instantiate, Eff.AllVars, Eff.typeVars, Eff.effectVars, Eff.modeVars]
        using body.2.1 v hv
    · intro v hv
      simpa [Ty.Subst.instantiate, Mode.AllVars, Mode.vars] using body.2.2 v hv
  have tyWF : ty.WF level := by
    rw [← hty]
    refine Scheme.inst_wf args effs mds wf (Nat.le_refl _) argsLength effsLength mdsLength
      (fun a ha => (argsSpec a ha).1) ?_ ?_
    · intro e he
      rw [← heffs] at he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact trivial
    · intro m hm
      rw [← hmds] at hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact trivial
  have tyAllocated : ty.Allocated store' := by
    refine Ty.forall_vars_of_allVars (instAll (fun _ id => id < store'.length)
      (Ty.allVars_of_forall_vars fun id h => lt_of_lt_of_le (allocated id h) grows) ?_ ?_ ?_) <;>
      (intro i hi; omega)
  have tyLevels : scheme.body.LevelBounded store level → ty.LevelBounded store' level := by
    intro levels
    refine Ty.forall_vars_of_allVars (instAll (fun _ id => store'.levelOf id ≤ level)
      (Ty.allVars_of_forall_vars fun id h => ?_) (fun i hi => le_of_eq (types i hi).2)
      (fun i hi => le_of_eq (effects i hi).2) (fun i hi => le_of_eq (modes i hi).2))
    rw [heq, MStore.levelOf_append_left _ (allocated id h)]
    exact levels id h
  have tySorted : ty.WellSorted store' := by
    have body : scheme.body.WellSorted store' := heq ▸ sorted.append entries
    exact instAll (fun sort id => store'.sortOf id = some sort) body
      (fun i hi => (types i hi).1) (fun i hi => (effects i hi).1) (fun i hi => (modes i hi).1)
  -- under a model of the new store, `ty` is the instance at the realizations
  have realized : ∀ valuation, store'.Models valuation →
      ty.realize valuation = (scheme.realize valuation).inst (args.map (·.realize valuation))
        (effs.map (·.realize valuation)) (mds.map (·.realize valuation)) := by
    intro valuation models
    rw [← hty]
    refine Scheme.realize_inst (k := (scheme.body.vars.map store'.levelOf).sum) scheme args effs
      mds fun id hid => ?_
    exact (MStore.Models.image_wf models (lt_of_lt_of_le (allocated id hid) grows)).mono
      (le_sum_of_mem (List.mem_map_of_mem hid))
  have imageWF : ∀ valuation, store'.Models valuation → ∀ id < store'.length,
      store'.levelOf id = level → (valuation id).WF level := by
    intro valuation models id hid hlevel
    exact hlevel ▸ MStore.Models.image_wf models hid
  refine ⟨⟨entries, heq, hentries⟩, safe', tyWF, tyAllocated, tyLevels, tySorted, argsLength,
    argsSpec, ?_, ?_⟩
  · intro valuation models
    refine ⟨MStore.Models.of_append (heq ▸ models) unsolved,
      effs.map (·.realize valuation), mds.map (·.realize valuation),
      by simpa using effsLength, by simpa using mdsLength, ?_, ?_, ?_, realized valuation models⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [← hargs] at hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at hi
      exact (imageWF valuation models _ (by omega) (types i hi).2).tyOf
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [← heffs] at hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at hi
      exact (imageWF valuation models _ (by omega) (effects i hi).2).effOf
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      rw [← hmds] at hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at hi
      exact (imageWF valuation models _ (by omega) (modes i hi).2).modeOf
  · intro valuation models argsSem effectsSem modesSem argsSemLength effectsLength modesLength
      argsWF effectsWF modesWF
    obtain ⟨ext, extModels, agree, newTypes, newEffects, newModes⟩ :=
      models_extend_blocks (level := level) (n := scheme.arity) (m := scheme.effects)
        (p := scheme.modes) safe models
        (fun i => argsSem.getD i (.prim .unit)) (fun i => effectsSem.getD i .pure)
        (fun i => modesSem.getD i .borrow)
        (fun i hi => getD_wf argsWF (by omega)) (fun i hi => getD_wf effectsWF (by omega))
        (fun i hi => getD_wf modesWF (by omega))
    rw [hstore] at extModels
    have hargsSem : args.map (·.realize ext) = argsSem := by
      rw [← hargs]
      exact List.map_range_eq_of argsSemLength fun i hi => congrArg SSolution.tyOf (newTypes i hi)
    have heffsSem : effs.map (·.realize ext) = effectsSem := by
      rw [← heffs]
      exact List.map_range_eq_of effectsLength fun i hi =>
        congrArg SSolution.effOf (newEffects i hi)
    have hmdsSem : mds.map (·.realize ext) = modesSem := by
      rw [← hmds]
      exact List.map_range_eq_of modesLength fun i hi =>
        congrArg SSolution.modeOf (newModes i hi)
    have hscheme : scheme.realize ext = scheme.realize valuation := by
      have h := Ty.realize_congr (ty := scheme.body) allocated agree
      simp only [Ty.realize] at h
      simp only [Scheme.realize, Scheme.bind, h]
    refine ⟨ext, extModels, agree, hargsSem, ?_⟩
    rw [realized ext extModels, hargsSem, heffsSem, hmdsSem, hscheme]

end EPL
