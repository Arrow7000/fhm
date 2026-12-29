import EPL.Spec.Syntax
import EPL.Unify

set_option linter.unusedSimpArgs false

/-!
# The store: semantics and invariants

A *valuation* gives every metavariable a semantic value: a type for a type
metavariable, an effect for an effect metavariable, a mode for a mode
metavariable (`SSolution`). It *models*
a store when it gives each allocated metavariable a value well-formed at that
metavariable's level, of the metavariable's sort, and satisfies every
solution. Everything inference does is specified by how it changes the set of
models.
-/

namespace EPL

/-! ## Valuations -/

/-- A *semantic* solution: a metavariable's meaning, with no inference
metavariables left. -/
inductive SSolution where
  /-- The meaning of a type metavariable. -/
  | type (ty : SemTy)
  /-- The meaning of an effect metavariable. -/
  | effect (effect : SemEff)
  /-- The meaning of a mode metavariable. -/
  | mode (mode : SemMode)

/-- A valuation assigns a semantic solution to every metavariable: a type to
a type metavariable, an effect to an effect metavariable, a mode to a mode
metavariable. -/
abbrev Valuation := Nat → SSolution

/-- Every metavariable of `ty` is allocated. -/
def Ty.Allocated (store : MStore) (ty : InfTy) : Prop := ∀ id ∈ ty.vars, id < store.length

/-- Every metavariable of an effect is allocated. -/
def Eff.Allocated (store : MStore) (effect : InfEff) : Prop :=
  ∀ id ∈ effect.vars, id < store.length

/-- Every metavariable of a mode is allocated. -/
def Mode.Allocated (store : MStore) (mode : InfMode) : Prop :=
  ∀ id ∈ mode.vars, id < store.length

/-- Every metavariable of `ty` lives at or below `level`. -/
def Ty.LevelBounded (store : MStore) (level : Nat) (ty : InfTy) : Prop :=
  ∀ id ∈ ty.vars, store.levelOf id ≤ level

/-- Every metavariable of an effect lives at or below `level`. -/
def Eff.LevelBounded (store : MStore) (level : Nat) (effect : InfEff) : Prop :=
  ∀ id ∈ effect.vars, store.levelOf id ≤ level

/-- Every metavariable of a mode lives at or below `level`. -/
def Mode.LevelBounded (store : MStore) (level : Nat) (mode : InfMode) : Prop :=
  ∀ id ∈ mode.vars, store.levelOf id ≤ level

/-- Every type variable of `ty` is unsolved as a type, every effect variable
as an effect, and every mode variable as a mode. -/
def Ty.Unsolved (store : MStore) (ty : InfTy) : Prop :=
  (∀ id ∈ ty.typeVars, store.lookup id = none) ∧
    (∀ id ∈ ty.effectVars, store.lookupEff id = none) ∧
    (∀ id ∈ ty.modeVars, store.lookupMode id = none)

/-- `Ty.Unsolved` for an effect. -/
def Eff.Unsolved (store : MStore) (effect : InfEff) : Prop :=
  (∀ id ∈ effect.typeVars, store.lookup id = none) ∧
    (∀ id ∈ effect.effectVars, store.lookupEff id = none) ∧
    (∀ id ∈ effect.modeVars, store.lookupMode id = none)

/-- `Ty.Unsolved` for a mode. -/
def Mode.Unsolved (store : MStore) (mode : InfMode) : Prop :=
  ∀ id ∈ mode.vars, store.lookupMode id = none

/-- `?id`'s sort (none if unallocated). -/
def MStore.sortOf (store : MStore) (id : Nat) : Option MSort := (store[id]?).map (·.sort)

/-- Every type variable of `ty` has type sort, every effect variable has
effect sort and every mode variable has mode sort. Inference never builds a
store where a metavariable is used in a position of another sort. -/
def Ty.WellSorted (store : MStore) (ty : InfTy) : Prop :=
  (∀ id ∈ ty.typeVars, store.sortOf id = some .type) ∧
    (∀ id ∈ ty.effectVars, store.sortOf id = some .effect) ∧
    (∀ id ∈ ty.modeVars, store.sortOf id = some .mode)

/-- `Ty.WellSorted` for an effect. -/
def Eff.WellSorted (store : MStore) (effect : InfEff) : Prop :=
  (∀ id ∈ effect.typeVars, store.sortOf id = some .type) ∧
    (∀ id ∈ effect.effectVars, store.sortOf id = some .effect) ∧
    (∀ id ∈ effect.modeVars, store.sortOf id = some .mode)

/-- `Ty.WellSorted` for a mode. -/
def Mode.WellSorted (store : MStore) (mode : InfMode) : Prop :=
  ∀ id ∈ mode.vars, store.sortOf id = some .mode

/-- `Ty.WellSorted` for a solution. -/
def MSolution.WellSorted (store : MStore) : MSolution → Prop
  | .type ty => ty.WellSorted store
  | .effect e => e.WellSorted store
  | .mode m => m.WellSorted store

/-- `Ty.Unsolved` for a solution. -/
def MSolution.Unsolved (store : MStore) : MSolution → Prop
  | .type ty => ty.Unsolved store
  | .effect e => e.Unsolved store
  | .mode m => m.Unsolved store

/-- The semantic type a solution contributes. -/
def SSolution.tyOf : SSolution → SemTy
  | .type ty => ty
  | .effect _ | .mode _ => .prim .unit

/-- The semantic effect a solution contributes. -/
def SSolution.effOf : SSolution → SemEff
  | .effect e => e
  | .type _ | .mode _ => .pure

/-- The semantic mode a solution contributes. -/
def SSolution.modeOf : SSolution → SemMode
  | .mode m => m
  | .type _ | .effect _ => .borrow

/-- A semantic solution is well formed at a level. -/
def SSolution.WF (level : Nat) : SSolution → Prop
  | .type ty => ty.WF level
  | .effect e => e.WF level
  | .mode m => m.WF level

/-- A semantic solution has the sort of the metavariable it is assigned to. -/
def SSolution.HasSort (sol : SSolution) : MSort → Prop
  | .type => ∃ ty, sol = .type ty
  | .effect => ∃ e, sol = .effect e
  | .mode => ∃ m, sol = .mode m

/-- A store solution is well formed at a level. -/
def MSolution.WF (level : Nat) : MSolution → Prop
  | .type ty => ty.WF level
  | .effect e => e.WF level
  | .mode m => m.WF level

/-- Every metavariable of a store solution lives at or below `level`. -/
def MSolution.LevelBounded (store : MStore) (level : Nat) : MSolution → Prop
  | .type ty => ty.LevelBounded store level
  | .effect e => e.LevelBounded store level
  | .mode m => m.LevelBounded store level

theorem SSolution.WF.tyOf {sol : SSolution} {k : Nat} (h : sol.WF k) : sol.tyOf.WF k := by
  cases sol with
  | type ty => exact h
  | effect _ | mode _ => exact trivial

theorem SSolution.WF.effOf {sol : SSolution} {k : Nat} (h : sol.WF k) : sol.effOf.WF k := by
  cases sol with
  | effect e => exact h
  | type _ | mode _ => exact trivial

theorem SSolution.WF.modeOf {sol : SSolution} {k : Nat} (h : sol.WF k) : sol.modeOf.WF k := by
  cases sol with
  | mode m => exact h
  | type _ | effect _ => exact trivial

theorem SSolution.WF.mono {sol : SSolution} {a b : Nat} (h : sol.WF a) (le : a ≤ b) :
    sol.WF b := by
  cases sol with
  | type ty => exact Ty.Scoped.mono h le (le_refl 0) (le_refl 0) (le_refl 0)
  | effect e => exact Ty.Eff.Scoped.mono h le (le_refl 0) (le_refl 0) (le_refl 0)
  | mode m => exact Ty.Mode.Scoped.mono h le (le_refl 0)

/-- The type map of a valuation. -/
def Valuation.ty (valuation : Valuation) : Nat → SemTy := fun id => (valuation id).tyOf

/-- The effect map of a valuation. -/
def Valuation.eff (valuation : Valuation) : Nat → SemEff := fun id => (valuation id).effOf

/-- The mode map of a valuation. -/
def Valuation.mode (valuation : Valuation) : Nat → SemMode := fun id => (valuation id).modeOf

def Ty.realize (ty : InfTy) (valuation : Valuation) : SemTy :=
  ty.bind valuation.ty valuation.eff valuation.mode

def Eff.realize (effect : InfEff) (valuation : Valuation) : SemEff :=
  effect.bind valuation.ty valuation.eff valuation.mode

def Mode.realize (mode : InfMode) (valuation : Valuation) : SemMode :=
  mode.bind valuation.ty valuation.eff valuation.mode

def Scheme.realize (scheme : Scheme Nat) (valuation : Valuation) : Scheme Empty :=
  scheme.bind valuation.ty valuation.eff valuation.mode

def Ctx.realize (ctx : Ctx Nat) (valuation : Valuation) : Ctx Empty :=
  ctx.map (·.realize valuation)

def Expr.realize (expr : Expr InfTy) (valuation : Valuation) : Elab :=
  expr.mapAnn (·.realize valuation)

/-- Two valuations agree on the metavariables allocated before `frontier`. -/
def Agree (frontier : Nat) (first second : Valuation) : Prop :=
  ∀ id < frontier, first id = second id

structure MStore.Models (store : MStore) (valuation : Valuation) : Prop where
  wf : ∀ (id : Nat) (entry : MEntry), store[id]? = some entry →
    (valuation id).WF entry.level
  sorted : ∀ (id : Nat) (entry : MEntry), store[id]? = some entry →
    entry.solution = none → (valuation id).HasSort entry.sort
  equation : ∀ (id : Nat) (ty : InfTy), store.lookup id = some ty →
    valuation id = .type (ty.realize valuation)
  equationEff : ∀ (id : Nat) (effect : InfEff), store.lookupEff id = some effect →
    valuation id = .effect (effect.realize valuation)
  equationMode : ∀ (id : Nat) (mode : InfMode), store.lookupMode id = some mode →
    valuation id = .mode (mode.realize valuation)

/-- The store's invariants. -/
structure MStore.Safe (store : MStore) : Prop where
  /-- A solution respects its metavariable's level: it mentions only rigid
  variables below it and only metavariables at or below it. -/
  leveled : ∀ (id : Nat) (entry : MEntry) (sol : MSolution), store[id]? = some entry →
    entry.solution = some sol →
    sol.WF entry.level ∧ sol.LevelBounded store entry.level
  /-- Solutions mention only allocated metavariables... -/
  allocated : ∀ (id : Nat) (ty : InfTy), store.lookup id = some ty → ty.Allocated store
  allocatedEff : ∀ (id : Nat) (effect : InfEff), store.lookupEff id = some effect →
    effect.Allocated store
  allocatedMode : ∀ (id : Nat) (mode : InfMode), store.lookupMode id = some mode →
    mode.Allocated store
  /-- ...which are unsolved. -/
  normalized : ∀ (id : Nat) (ty : InfTy), store.lookup id = some ty → ty.Unsolved store
  normalizedEff : ∀ (id : Nat) (effect : InfEff), store.lookupEff id = some effect →
    effect.Unsolved store
  normalizedMode : ∀ (id : Nat) (mode : InfMode), store.lookupMode id = some mode →
    mode.Unsolved store
  /-- A solution has the sort of its entry. -/
  sorted : ∀ (id : Nat) (entry : MEntry) (sol : MSolution),
    store[id]? = some entry → entry.solution = some sol →
    (entry.sort = .type ∧ ∃ ty, sol = .type ty) ∨
      (entry.sort = .effect ∧ ∃ e, sol = .effect e) ∨
      (entry.sort = .mode ∧ ∃ m, sol = .mode m)
  /-- A solution is well-sorted under the store. -/
  solutionsSorted : ∀ (id : Nat) (entry : MEntry) (sol : MSolution),
    store[id]? = some entry → entry.solution = some sol → sol.WellSorted store

/-- Every unsolved type metavariable allocated from `start` on, at or below
`level`, occurs in a type position of an older metavariable's type solution or
of an older metavariable's effect solution (a version it reads); every unsolved
effect metavariable occurs in an effect position of an older type or effect
solution; every unsolved mode metavariable occurs in a mode position of an
older type solution, effect solution (a version it reads) or mode solution.
(Inside an explicit let's right-hand side, at depth above `level`, every new
metavariable starts above `level`; it can only reach `level` by being unified
into an older metavariable's solution.) -/
def MStore.Anchored (store : MStore) (start level : Nat) : Prop :=
  (∀ id, start ≤ id → id < store.length → store.levelOf id ≤ level →
      store.lookup id = none → store.sortOf id = some .type →
      (∃ outer ty, outer < start ∧ store.lookup outer = some ty ∧
        id ∈ ty.typeVars) ∨
      (∃ outer effect, outer < start ∧ store.lookupEff outer = some effect ∧
        id ∈ effect.typeVars)) ∧
  (∀ id, start ≤ id → id < store.length → store.levelOf id ≤ level →
      store.lookupEff id = none → store.sortOf id = some .effect →
      ∃ outer,
        (∃ ty, outer < start ∧ store.lookup outer = some ty ∧ id ∈ ty.effectVars) ∨
        (∃ effect, outer < start ∧ store.lookupEff outer = some effect ∧
          id ∈ effect.effectVars)) ∧
  (∀ id, start ≤ id → id < store.length → store.levelOf id ≤ level →
      store.lookupMode id = none → store.sortOf id = some .mode →
      ∃ outer,
        (∃ ty, outer < start ∧ store.lookup outer = some ty ∧ id ∈ ty.modeVars) ∨
        (∃ effect, outer < start ∧ store.lookupEff outer = some effect ∧
          id ∈ effect.modeVars) ∨
        (∃ mode, outer < start ∧ store.lookupMode outer = some mode ∧
          id ∈ mode.vars))

namespace MStore

private theorem lt_of_getElem? {store : MStore} {id : Nat} {entry : MEntry}
    (h : store[id]? = some entry) : id < store.length := by
  by_contra hlt
  rw [List.getElem?_eq_none_iff.mpr (by omega)] at h
  simp at h

private theorem getElem?_of_lt {store : MStore} {id : Nat} (lt : id < store.length) :
    ∃ entry, store[id]? = some entry := by
  cases h : store[id]? with
  | none =>
      rw [List.getElem?_eq_none_iff] at h
      omega
  | some entry => exact ⟨entry, rfl⟩

private theorem levelOf_eq_of_getElem? {store : MStore} {id : Nat} {entry : MEntry}
    (h : store[id]? = some entry) : store.levelOf id = entry.level := by
  simp [MStore.levelOf, h]

private theorem lookup_some_getElem? {store : MStore} {id : Nat} {ty : InfTy}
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
          | mode m => simp [hg, hs] at h

private theorem lookupEff_some_getElem? {store : MStore} {id : Nat} {effect : InfEff}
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
          | mode m => simp [hg, hs] at h

private theorem lookupMode_some_getElem? {store : MStore} {id : Nat} {mode : InfMode}
    (h : store.lookupMode id = some mode) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.mode mode) := by
  unfold MStore.lookupMode at h
  cases hg : store[id]? with
  | none => simp [hg] at h
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      cases hs : entry.solution with
      | none => simp [hg, hs] at h
      | some sol =>
          cases sol with
          | type ty => simp [hg, hs] at h
          | effect e => simp [hg, hs] at h
          | mode m =>
              have h' : m = mode := by simpa [hg, hs] using h
              rw [h']

private theorem lookup_eq_none_of_getElem?_solution_none {store : MStore} {id : Nat}
    {entry : MEntry} (h : store[id]? = some entry) (sol : entry.solution = none) :
    store.lookup id = none := by
  simp [MStore.lookup, h, sol]

private theorem lookup_eq_none_of_getElem?_solution_effect {store : MStore} {id : Nat}
    {entry : MEntry} {effect : InfEff} (h : store[id]? = some entry)
    (sol : entry.solution = some (.effect effect)) : store.lookup id = none := by
  simp [MStore.lookup, h, sol]

private theorem lookup_eq_some_of_getElem?_solution_some {store : MStore} {id : Nat}
    {entry : MEntry} {ty : InfTy} (h : store[id]? = some entry)
    (sol : entry.solution = some (.type ty)) : store.lookup id = some ty := by
  simp [MStore.lookup, h, sol]

private theorem lookupEff_eq_none_of_getElem?_solution_none {store : MStore} {id : Nat}
    {entry : MEntry} (h : store[id]? = some entry) (sol : entry.solution = none) :
    store.lookupEff id = none := by
  simp [MStore.lookupEff, h, sol]

private theorem lookupEff_eq_none_of_getElem?_solution_type {store : MStore} {id : Nat}
    {entry : MEntry} {ty : InfTy} (h : store[id]? = some entry)
    (sol : entry.solution = some (.type ty)) : store.lookupEff id = none := by
  simp [MStore.lookupEff, h, sol]

private theorem lookupEff_eq_some_of_getElem?_solution_some {store : MStore} {id : Nat}
    {entry : MEntry} {effect : InfEff} (h : store[id]? = some entry)
    (sol : entry.solution = some (.effect effect)) : store.lookupEff id = some effect := by
  simp [MStore.lookupEff, h, sol]

private theorem lookup_eq_none_of_getElem?_solution_mode {store : MStore} {id : Nat}
    {entry : MEntry} {mode : InfMode} (h : store[id]? = some entry)
    (sol : entry.solution = some (.mode mode)) : store.lookup id = none := by
  simp [MStore.lookup, h, sol]

private theorem lookupEff_eq_none_of_getElem?_solution_mode {store : MStore} {id : Nat}
    {entry : MEntry} {mode : InfMode} (h : store[id]? = some entry)
    (sol : entry.solution = some (.mode mode)) : store.lookupEff id = none := by
  simp [MStore.lookupEff, h, sol]

private theorem lookupMode_eq_none_of_getElem?_solution_none {store : MStore} {id : Nat}
    {entry : MEntry} (h : store[id]? = some entry) (sol : entry.solution = none) :
    store.lookupMode id = none := by
  simp [MStore.lookupMode, h, sol]

private theorem lookupMode_eq_none_of_getElem?_solution_type {store : MStore} {id : Nat}
    {entry : MEntry} {ty : InfTy} (h : store[id]? = some entry)
    (sol : entry.solution = some (.type ty)) : store.lookupMode id = none := by
  simp [MStore.lookupMode, h, sol]

private theorem lookupMode_eq_none_of_getElem?_solution_effect {store : MStore} {id : Nat}
    {entry : MEntry} {effect : InfEff} (h : store[id]? = some entry)
    (sol : entry.solution = some (.effect effect)) : store.lookupMode id = none := by
  simp [MStore.lookupMode, h, sol]

private theorem lookupMode_eq_some_of_getElem?_solution_some {store : MStore} {id : Nat}
    {entry : MEntry} {mode : InfMode} (h : store[id]? = some entry)
    (sol : entry.solution = some (.mode mode)) : store.lookupMode id = some mode := by
  simp [MStore.lookupMode, h, sol]

/-- A metavariable with no solution of any sort has none in its entry. -/
private theorem solution_eq_none {store : MStore} {id : Nat} {entry : MEntry}
    (h : store[id]? = some entry) (ty : store.lookup id = none)
    (effect : store.lookupEff id = none) (mode : store.lookupMode id = none) :
    entry.solution = none := by
  cases hsol : entry.solution with
  | none => rfl
  | some sol =>
      cases sol with
      | type t =>
          rw [lookup_eq_some_of_getElem?_solution_some h hsol] at ty
          simp at ty
      | effect e =>
          rw [lookupEff_eq_some_of_getElem?_solution_some h hsol] at effect
          simp at effect
      | mode m =>
          rw [lookupMode_eq_some_of_getElem?_solution_some h hsol] at mode
          simp at mode

private theorem lt_of_lookup_some {store : MStore} {id : Nat} {ty : InfTy}
    (h : store.lookup id = some ty) : id < store.length := by
  obtain ⟨entry, hget, _⟩ := lookup_some_getElem? h
  exact lt_of_getElem? hget

private theorem lt_of_lookupEff_some {store : MStore} {id : Nat} {effect : InfEff}
    (h : store.lookupEff id = some effect) : id < store.length := by
  obtain ⟨entry, hget, _⟩ := lookupEff_some_getElem? h
  exact lt_of_getElem? hget

private theorem lt_of_lookupMode_some {store : MStore} {id : Nat} {mode : InfMode}
    (h : store.lookupMode id = some mode) : id < store.length := by
  obtain ⟨entry, hget, _⟩ := lookupMode_some_getElem? h
  exact lt_of_getElem? hget

private theorem lt_of_sortOf {store : MStore} {id : Nat} {sort : MSort}
    (h : store.sortOf id = some sort) : id < store.length := by
  unfold MStore.sortOf at h
  cases hg : store[id]? with
  | none => simp [hg] at h
  | some entry => exact lt_of_getElem? hg

/-- Looking up an index of an extended store: either in the original store or
one of the appended unsolved entries. -/
private theorem getElem?_append_replicate {store : MStore} {count level : Nat} {sort : MSort}
    {id : Nat} :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry))[id]? =
      if id < store.length then store[id]?
      else if id - store.length < count then some ⟨sort, level, none⟩ else none := by
  rw [List.getElem?_append]
  by_cases h : id < store.length
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, List.getElem?_replicate]

private theorem lookup_append_replicate {store : MStore} {count level : Nat} {sort : MSort}
    {id : Nat} :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).lookup id =
      if id < store.length then store.lookup id else none := by
  unfold MStore.lookup
  rw [getElem?_append_replicate]
  by_cases h : id < store.length
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases hc : id - store.length < count
    · rw [if_pos hc]
      simp
    · rw [if_neg hc]
      rfl

private theorem lookupEff_append_replicate {store : MStore} {count level : Nat} {sort : MSort}
    {id : Nat} :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).lookupEff id =
      if id < store.length then store.lookupEff id else none := by
  unfold MStore.lookupEff
  rw [getElem?_append_replicate]
  by_cases h : id < store.length
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases hc : id - store.length < count
    · rw [if_pos hc]
      simp
    · rw [if_neg hc]
      rfl

private theorem lookupMode_append_replicate {store : MStore} {count level : Nat} {sort : MSort}
    {id : Nat} :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).lookupMode id =
      if id < store.length then store.lookupMode id else none := by
  unfold MStore.lookupMode
  rw [getElem?_append_replicate]
  by_cases h : id < store.length
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases hc : id - store.length < count
    · rw [if_pos hc]
      simp
    · rw [if_neg hc]
      rfl

end MStore

theorem MStore.safe_nil : MStore.Safe [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id entry sol h; simp at h
  · intro id ty h; unfold MStore.lookup at h; simp at h
  · intro id effect h; unfold MStore.lookupEff at h; simp at h
  · intro id mode h; unfold MStore.lookupMode at h; simp at h
  · intro id ty h; unfold MStore.lookup at h; simp at h
  · intro id effect h; unfold MStore.lookupEff at h; simp at h
  · intro id mode h; unfold MStore.lookupMode at h; simp at h
  · intro id entry sol h; simp at h
  · intro id entry sol h; simp at h

/-! ## Valuations -/

/- Membership in the variables of a bind, by the position of the variable. -/

private theorem exists_mem_append {α : Type} {l₁ l₂ : List α} {p : α → Prop} :
    (∃ v ∈ l₁ ++ l₂, p v) ↔ (∃ v ∈ l₁, p v) ∨ (∃ v ∈ l₂, p v) := by
  simp only [List.mem_append, or_and_right, exists_or]

mutual
/-- Membership in the type variables of a bind: a type position of the body
reaches a type position of a type image or of an effect image. -/
private theorem Ty.mem_typeVars_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W}
    {h : V → Mode W} {w : W} :
    w ∈ (ty.bind f g h).typeVars ↔
      (∃ v ∈ ty.typeVars, w ∈ (f v).typeVars) ∨
        (∃ v ∈ ty.effectVars, w ∈ (g v).typeVars) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.typeVars, Ty.effectVars]
  | var v =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.typeVars, Ty.effectVars]
  | arrow d mode e c =>
      change w ∈ ((d.bind f g h).typeVars ++ (e.bind f g h).typeVars ++
          (c.bind f g h).typeVars) ↔
        (∃ v ∈ d.typeVars ++ e.typeVars ++ c.typeVars, w ∈ (f v).typeVars) ∨
        (∃ v ∈ d.effectVars ++ e.effectVars ++ c.effectVars, w ∈ (g v).typeVars)
      rw [List.mem_append, List.mem_append, Ty.mem_typeVars_bind, Eff.mem_typeVars_bind,
        Ty.mem_typeVars_bind]
      simp only [exists_mem_append]
      exact iff_of_eq (by ac_rfl)
  | app d c =>
      change w ∈ ((d.bind f g h).typeVars ++ (c.bind f g h).typeVars) ↔
        (∃ v ∈ d.typeVars ++ c.typeVars, w ∈ (f v).typeVars) ∨
        (∃ v ∈ d.effectVars ++ c.effectVars, w ∈ (g v).typeVars)
      rw [List.mem_append, Ty.mem_typeVars_bind, Ty.mem_typeVars_bind]
      simp only [exists_mem_append]
      exact iff_of_eq (by ac_rfl)

private theorem Eff.mem_typeVars_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W}
    {h : V → Mode W} {w : W} :
    w ∈ (effect.bind f g h).typeVars ↔
      (∃ v ∈ effect.typeVars, w ∈ (f v).typeVars) ∨
        (∃ v ∈ effect.effectVars, w ∈ (g v).typeVars) := by
  cases effect with
  | pure | bvar _ | rigid _ =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.typeVars, Eff.effectVars]
  | var v =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.typeVars, Eff.effectVars]
  | reads version =>
      change w ∈ (version.bind f g h).typeVars ↔
        (∃ v ∈ version.typeVars, w ∈ (f v).typeVars) ∨
        (∃ v ∈ version.effectVars, w ∈ (g v).typeVars)
      exact Ty.mem_typeVars_bind
end

mutual
/-- Membership in the effect variables of a bind. -/
private theorem Ty.mem_effectVars_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W}
    {h : V → Mode W} {w : W} :
    w ∈ (ty.bind f g h).effectVars ↔
      (∃ v ∈ ty.typeVars, w ∈ (f v).effectVars) ∨
        (∃ v ∈ ty.effectVars, w ∈ (g v).effectVars) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.typeVars, Ty.effectVars]
  | var v =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.typeVars, Ty.effectVars]
  | arrow d mode e c =>
      change w ∈ ((d.bind f g h).effectVars ++ (e.bind f g h).effectVars ++
          (c.bind f g h).effectVars) ↔
        (∃ v ∈ d.typeVars ++ e.typeVars ++ c.typeVars, w ∈ (f v).effectVars) ∨
        (∃ v ∈ d.effectVars ++ e.effectVars ++ c.effectVars, w ∈ (g v).effectVars)
      rw [List.mem_append, List.mem_append, Ty.mem_effectVars_bind, Eff.mem_effectVars_bind,
        Ty.mem_effectVars_bind]
      simp only [exists_mem_append]
      exact iff_of_eq (by ac_rfl)
  | app d c =>
      change w ∈ ((d.bind f g h).effectVars ++ (c.bind f g h).effectVars) ↔
        (∃ v ∈ d.typeVars ++ c.typeVars, w ∈ (f v).effectVars) ∨
        (∃ v ∈ d.effectVars ++ c.effectVars, w ∈ (g v).effectVars)
      rw [List.mem_append, Ty.mem_effectVars_bind, Ty.mem_effectVars_bind]
      simp only [exists_mem_append]
      exact iff_of_eq (by ac_rfl)

private theorem Eff.mem_effectVars_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W}
    {h : V → Mode W} {w : W} :
    w ∈ (effect.bind f g h).effectVars ↔
      (∃ v ∈ effect.typeVars, w ∈ (f v).effectVars) ∨
        (∃ v ∈ effect.effectVars, w ∈ (g v).effectVars) := by
  cases effect with
  | pure | bvar _ | rigid _ =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.typeVars, Eff.effectVars]
  | var v =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.typeVars, Eff.effectVars]
  | reads version =>
      change w ∈ (version.bind f g h).effectVars ↔
        (∃ v ∈ version.typeVars, w ∈ (f v).effectVars) ∨
        (∃ v ∈ version.effectVars, w ∈ (g v).effectVars)
      exact Ty.mem_effectVars_bind
end

mutual
/-- Membership in the mode variables of a bind: they come from the images of
all three kinds of position. -/
private theorem Ty.mem_modeVars_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W}
    {h : V → Mode W} {w : W} :
    w ∈ (ty.bind f g h).modeVars ↔
      (∃ v ∈ ty.typeVars, w ∈ (f v).modeVars) ∨ (∃ v ∈ ty.effectVars, w ∈ (g v).modeVars) ∨
        (∃ v ∈ ty.modeVars, w ∈ (h v).vars) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.typeVars, Ty.effectVars, Ty.modeVars]
  | var v =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.typeVars, Ty.effectVars, Ty.modeVars]
  | arrow d mode e c =>
      change w ∈ ((d.bind f g h).modeVars ++ (mode.bind f g h).vars ++
          (e.bind f g h).modeVars ++ (c.bind f g h).modeVars) ↔
        (∃ v ∈ d.typeVars ++ e.typeVars ++ c.typeVars, w ∈ (f v).modeVars) ∨
        (∃ v ∈ d.effectVars ++ e.effectVars ++ c.effectVars, w ∈ (g v).modeVars) ∨
        (∃ v ∈ d.modeVars ++ mode.vars ++ e.modeVars ++ c.modeVars, w ∈ (h v).vars)
      rw [List.mem_append, List.mem_append, List.mem_append, Ty.mem_modeVars_bind,
        Ty.Mode.mem_vars_bind, Eff.mem_modeVars_bind, Ty.mem_modeVars_bind]
      simp only [exists_mem_append]
      exact iff_of_eq (by ac_rfl)
  | app d c =>
      change w ∈ ((d.bind f g h).modeVars ++ (c.bind f g h).modeVars) ↔
        (∃ v ∈ d.typeVars ++ c.typeVars, w ∈ (f v).modeVars) ∨
        (∃ v ∈ d.effectVars ++ c.effectVars, w ∈ (g v).modeVars) ∨
        (∃ v ∈ d.modeVars ++ c.modeVars, w ∈ (h v).vars)
      rw [List.mem_append, Ty.mem_modeVars_bind, Ty.mem_modeVars_bind]
      simp only [exists_mem_append]
      exact iff_of_eq (by ac_rfl)

private theorem Eff.mem_modeVars_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W}
    {h : V → Mode W} {w : W} :
    w ∈ (effect.bind f g h).modeVars ↔
      (∃ v ∈ effect.typeVars, w ∈ (f v).modeVars) ∨
        (∃ v ∈ effect.effectVars, w ∈ (g v).modeVars) ∨
        (∃ v ∈ effect.modeVars, w ∈ (h v).vars) := by
  cases effect with
  | pure | bvar _ | rigid _ =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.typeVars, Eff.effectVars, Eff.modeVars]
  | var v =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.typeVars, Eff.effectVars, Eff.modeVars]
  | reads version =>
      change w ∈ (version.bind f g h).modeVars ↔
        (∃ v ∈ version.typeVars, w ∈ (f v).modeVars) ∨
        (∃ v ∈ version.effectVars, w ∈ (g v).modeVars) ∨
        (∃ v ∈ version.modeVars, w ∈ (h v).vars)
      exact Ty.mem_modeVars_bind
end

/-- A type variable of a type, read as a flexible variable. -/
private theorem mem_vars_of_mem_typeVars {ty : Ty V} {id : V} (h : id ∈ ty.typeVars) :
    id ∈ ty.vars := by
  have := (Ty.mem_vars_bind (ty := ty) (f := fun v => Ty.var v) (g := fun v => Eff.var v)
    (h := fun v => Mode.var v) (w := id)).mpr (Or.inl ⟨id, h, by simp [Ty.vars]⟩)
  rwa [Ty.bind_var] at this

/-- An effect variable of a type, read as a flexible variable. -/
private theorem mem_vars_of_mem_effectVars {ty : Ty V} {id : V} (h : id ∈ ty.effectVars) :
    id ∈ ty.vars := by
  have := (Ty.mem_vars_bind (ty := ty) (f := fun v => Ty.var v) (g := fun v => Eff.var v)
    (h := fun v => Mode.var v) (w := id)).mpr (Or.inr (Or.inl ⟨id, h, by simp [Eff.vars]⟩))
  rwa [Ty.bind_var] at this

/-- A mode variable of a type, read as a flexible variable. -/
private theorem mem_vars_of_mem_modeVars {ty : Ty V} {id : V} (h : id ∈ ty.modeVars) :
    id ∈ ty.vars := by
  have := (Ty.mem_vars_bind (ty := ty) (f := fun v => Ty.var v) (g := fun v => Eff.var v)
    (h := fun v => Mode.var v) (w := id)).mpr (Or.inr (Or.inr ⟨id, h, by simp [Mode.vars]⟩))
  rwa [Ty.bind_var] at this

private theorem Eff.bind_var (effect : Eff V) : effect.bind .var .var .var = effect :=
  Ty.Eff.subst_id effect

/-- A type variable of an effect, read as a flexible variable. -/
private theorem Eff.mem_vars_of_mem_typeVars {effect : Eff V} {id : V}
    (h : id ∈ effect.typeVars) : id ∈ effect.vars := by
  have := (Ty.Eff.mem_vars_bind (effect := effect) (f := fun v => Ty.var v)
    (g := fun v => Eff.var v) (h := fun v => Mode.var v) (w := id)).mpr
    (Or.inl ⟨id, h, by simp [Ty.vars]⟩)
  rwa [Eff.bind_var] at this

/-- An effect variable of an effect, read as a flexible variable. -/
private theorem Eff.mem_vars_of_mem_effectVars {effect : Eff V} {id : V}
    (h : id ∈ effect.effectVars) : id ∈ effect.vars := by
  have := (Ty.Eff.mem_vars_bind (effect := effect) (f := fun v => Ty.var v)
    (g := fun v => Eff.var v) (h := fun v => Mode.var v) (w := id)).mpr
    (Or.inr (Or.inl ⟨id, h, by simp [Eff.vars]⟩))
  rwa [Eff.bind_var] at this

/-- A mode variable of an effect, read as a flexible variable. -/
private theorem Eff.mem_vars_of_mem_modeVars {effect : Eff V} {id : V}
    (h : id ∈ effect.modeVars) : id ∈ effect.vars := by
  have := (Ty.Eff.mem_vars_bind (effect := effect) (f := fun v => Ty.var v)
    (g := fun v => Eff.var v) (h := fun v => Mode.var v) (w := id)).mpr
    (Or.inr (Or.inr ⟨id, h, by simp [Mode.vars]⟩))
  rwa [Eff.bind_var] at this

theorem Ty.realize_lift (ty : SemTy) (valuation : Valuation) :
    (ty.lift : InfTy).realize valuation = ty := by
  rw [Ty.realize, Ty.lift_bind, Ty.lift_self]

theorem Ty.realize_congr {ty : InfTy} {first second : Valuation} {frontier : Nat}
    (allocated : ∀ id ∈ ty.vars, id < frontier) (agree : Agree frontier first second) :
    ty.realize first = ty.realize second := by
  rw [Ty.realize, Ty.realize]
  exact Ty.bind_congr
    (fun id hid => congrArg SSolution.tyOf
      (agree id (allocated id (mem_vars_of_mem_typeVars hid))))
    (fun id hid => congrArg SSolution.effOf
      (agree id (allocated id (mem_vars_of_mem_effectVars hid))))
    (fun id hid => congrArg SSolution.modeOf
      (agree id (allocated id (mem_vars_of_mem_modeVars hid))))

/-- If two realizations coincide, the valuations agree on the type values of
the type's type variables, on the effect values of its effect variables and on
the mode values of its mode variables. -/
theorem Ty.realize_eq_vars {ty : InfTy} {first second : Valuation}
    (equal : ty.realize first = ty.realize second) :
    (∀ id ∈ ty.typeVars, first.ty id = second.ty id) ∧
      (∀ id ∈ ty.effectVars, first.eff id = second.eff id) ∧
      (∀ id ∈ ty.modeVars, first.mode id = second.mode id) :=
  Ty.bind_eq_bind_vars equal

theorem Eff.realize_congr {effect : InfEff} {first second : Valuation} {frontier : Nat}
    (allocated : ∀ id ∈ effect.vars, id < frontier) (agree : Agree frontier first second) :
    effect.realize first = effect.realize second := by
  rw [Eff.realize, Eff.realize]
  exact Ty.Eff.bind_congr
    (fun id hid => congrArg SSolution.tyOf
      (agree id (allocated id (Eff.mem_vars_of_mem_typeVars hid))))
    (fun id hid => congrArg SSolution.effOf
      (agree id (allocated id (Eff.mem_vars_of_mem_effectVars hid))))
    (fun id hid => congrArg SSolution.modeOf
      (agree id (allocated id (Eff.mem_vars_of_mem_modeVars hid))))

theorem Eff.realize_eq_vars {effect : InfEff} {first second : Valuation}
    (equal : effect.realize first = effect.realize second) :
    (∀ id ∈ effect.typeVars, first.ty id = second.ty id) ∧
      (∀ id ∈ effect.effectVars, first.eff id = second.eff id) ∧
      (∀ id ∈ effect.modeVars, first.mode id = second.mode id) :=
  Ty.Eff.bind_eq_bind_vars equal

theorem Mode.realize_congr {mode : InfMode} {first second : Valuation} {frontier : Nat}
    (allocated : ∀ id ∈ mode.vars, id < frontier) (agree : Agree frontier first second) :
    mode.realize first = mode.realize second := by
  rw [Mode.realize, Mode.realize]
  exact Ty.Mode.bind_congr
    (fun id hid => congrArg SSolution.modeOf (agree id (allocated id hid)))

theorem Mode.realize_eq_vars {mode : InfMode} {first second : Valuation}
    (equal : mode.realize first = mode.realize second) :
    ∀ id ∈ mode.vars, first.mode id = second.mode id :=
  Ty.Mode.bind_eq_bind_vars equal

theorem Expr.realize_congr {expr : Expr InfTy} {first second : Valuation} {frontier : Nat}
    (allocated : ∀ ann ∈ expr.anns, ∀ id ∈ ann.vars, id < frontier)
    (agree : Agree frontier first second) : expr.realize first = expr.realize second := by
  unfold Expr.realize
  exact Expr.mapAnn_congr fun ann hann =>
    Ty.realize_congr (fun id hid => allocated ann hann id hid) agree

/-- If two realizations of an elaboration coincide, the valuations agree on
the type, effect and mode variables of every annotation. -/
theorem Expr.realize_eq_vars {expr : Expr InfTy} {first second : Valuation}
    (equal : expr.realize first = expr.realize second) :
    ∀ ann ∈ expr.anns,
      (∀ id ∈ ann.typeVars, first.ty id = second.ty id) ∧
        (∀ id ∈ ann.effectVars, first.eff id = second.eff id) ∧
        (∀ id ∈ ann.modeVars, first.mode id = second.mode id) := by
  unfold Expr.realize at equal
  intro ann hann
  exact Ty.realize_eq_vars (Expr.mapAnn_eq_anns equal ann hann)

theorem Ty.realize_wf {ty : InfTy} {valuation : Valuation} (wf : ty.WF k)
    (images : ∀ id ∈ ty.vars, (valuation id).WF k) : (ty.realize valuation).WF k := by
  rw [Ty.realize]
  exact Ty.scoped_bind wf
    (fun id hid => (images id (mem_vars_of_mem_typeVars hid)).tyOf)
    (fun id hid => (images id (mem_vars_of_mem_effectVars hid)).effOf)
    (fun id hid => (images id (mem_vars_of_mem_modeVars hid)).modeOf)

theorem Eff.realize_wf {effect : InfEff} {valuation : Valuation} (wf : effect.WF k)
    (images : ∀ id ∈ effect.vars, (valuation id).WF k) :
    (effect.realize valuation).WF k := by
  rw [Eff.realize]
  exact Ty.Eff.scoped_bind wf
    (fun id hid => (images id (Eff.mem_vars_of_mem_typeVars hid)).tyOf)
    (fun id hid => (images id (Eff.mem_vars_of_mem_effectVars hid)).effOf)
    (fun id hid => (images id (Eff.mem_vars_of_mem_modeVars hid)).modeOf)

theorem Mode.realize_wf {mode : InfMode} {valuation : Valuation} (wf : mode.WF k)
    (images : ∀ id ∈ mode.vars, (valuation id).WF k) :
    (mode.realize valuation).WF k := by
  rw [Mode.realize]
  exact Ty.Mode.scoped_bind wf (fun id hid => (images id hid).modeOf)

/-- Resolving a type metavariable does not change its value under a model. -/
private theorem MStore.Models.resolve_ty {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (v : Nat) :
    ((store.lookup v).getD (.var v)).subst
      (Ty.Subst.ofVars valuation.ty valuation.eff valuation.mode) = valuation.ty v := by
  cases h : store.lookup v with
  | none => rfl
  | some sol => exact (congrArg SSolution.tyOf (models.equation v sol h)).symm

private theorem MStore.Models.resolve_eff {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (v : Nat) :
    ((store.lookupEff v).getD (.var v)).subst
      (Ty.Subst.ofVars valuation.ty valuation.eff valuation.mode) = valuation.eff v := by
  cases h : store.lookupEff v with
  | none => rfl
  | some e => exact (congrArg SSolution.effOf (models.equationEff v e h)).symm

private theorem MStore.Models.resolve_mode {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (v : Nat) :
    ((store.lookupMode v).getD (.var v)).subst
      (Ty.Subst.ofVars valuation.ty valuation.eff valuation.mode) = valuation.mode v := by
  cases h : store.lookupMode v with
  | none => rfl
  | some m => exact (congrArg SSolution.modeOf (models.equationMode v m h)).symm

theorem MStore.Models.realize_apply {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (ty : InfTy) :
    (store.apply ty).realize valuation = ty.realize valuation := by
  rw [Ty.realize, MStore.apply, MStore.subst, Ty.bind, Ty.subst_subst]
  exact Ty.subst_ext (fun _ => rfl) (fun _ => rfl) (fun v _ => models.resolve_ty v)
    (fun _ => rfl) (fun _ => rfl) (fun v _ => models.resolve_eff v)
    (fun _ => rfl) (fun _ => rfl) (fun v _ => models.resolve_mode v)

theorem MStore.Models.realize_applyEff {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (effect : InfEff) :
    (store.applyEff effect).realize valuation = effect.realize valuation := by
  rw [Eff.realize, MStore.applyEff, MStore.subst, Eff.bind, Ty.Eff.subst_subst]
  exact Ty.Eff.subst_ext (fun _ => rfl) (fun _ => rfl) (fun v _ => models.resolve_ty v)
    (fun _ => rfl) (fun _ => rfl) (fun v _ => models.resolve_eff v)
    (fun _ => rfl) (fun _ => rfl) (fun v _ => models.resolve_mode v)

theorem MStore.Models.realize_applyMode {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (mode : InfMode) :
    (store.applyMode mode).realize valuation = mode.realize valuation := by
  rw [Mode.realize, MStore.applyMode, MStore.subst, Mode.bind, Ty.Mode.subst_subst]
  exact Ty.Mode.subst_ext (fun _ => rfl) (fun _ => rfl) (fun v _ => models.resolve_mode v)

/-- A metavariable of a resolved type comes from one of the original
metavariables, either unchanged (unsolved) or through its solution. -/
private theorem exists_of_mem_vars_apply {store : MStore} {ty : InfTy} {id : Nat}
    (h : id ∈ (store.apply ty).vars) :
    (∃ v ∈ ty.typeVars,
        (store.lookup v = none ∧ id = v) ∨
          ∃ sol, store.lookup v = some sol ∧ id ∈ sol.vars) ∨
    (∃ v ∈ ty.effectVars,
        (store.lookupEff v = none ∧ id = v) ∨
          ∃ e, store.lookupEff v = some e ∧ id ∈ e.vars) ∨
    (∃ v ∈ ty.modeVars,
        (store.lookupMode v = none ∧ id = v) ∨
          ∃ m, store.lookupMode v = some m ∧ id ∈ m.vars) := by
  have h' : id ∈ (ty.bind (fun v => (store.lookup v).getD (.var v))
      (fun v => (store.lookupEff v).getD (.var v))
      (fun v => (store.lookupMode v).getD (.var v))).vars := h
  rw [Ty.mem_vars_bind] at h'
  rcases h' with ⟨v, hv, hidv⟩ | ⟨v, hv, hidv⟩ | ⟨v, hv, hidv⟩
  · refine Or.inl ⟨v, hv, ?_⟩
    cases hlookup : store.lookup v with
    | none => exact Or.inl ⟨rfl, by simpa [hlookup, Ty.vars] using hidv⟩
    | some sol => exact Or.inr ⟨sol, rfl, by simpa [hlookup] using hidv⟩
  · refine Or.inr (Or.inl ⟨v, hv, ?_⟩)
    cases hlookup : store.lookupEff v with
    | none => exact Or.inl ⟨rfl, by simpa [hlookup, Eff.vars] using hidv⟩
    | some e => exact Or.inr ⟨e, rfl, by simpa [hlookup] using hidv⟩
  · refine Or.inr (Or.inr ⟨v, hv, ?_⟩)
    cases hlookup : store.lookupMode v with
    | none => exact Or.inl ⟨rfl, by simpa [hlookup, Mode.vars] using hidv⟩
    | some m => exact Or.inr ⟨m, rfl, by simpa [hlookup] using hidv⟩

private theorem exists_of_mem_typeVars_apply {store : MStore} {ty : InfTy} {id : Nat}
    (h : id ∈ (store.apply ty).typeVars) :
    (∃ v ∈ ty.typeVars,
        (store.lookup v = none ∧ id = v) ∨
          ∃ sol, store.lookup v = some sol ∧ id ∈ sol.typeVars) ∨
    (∃ v ∈ ty.effectVars, ∃ e, store.lookupEff v = some e ∧ id ∈ e.typeVars) := by
  have h' : id ∈ (ty.bind (fun v => (store.lookup v).getD (.var v))
      (fun v => (store.lookupEff v).getD (.var v))
      (fun v => (store.lookupMode v).getD (.var v))).typeVars := h
  rw [Ty.mem_typeVars_bind] at h'
  rcases h' with ⟨v, hv, hidv⟩ | ⟨v, hv, hidv⟩
  · refine Or.inl ⟨v, hv, ?_⟩
    cases hlookup : store.lookup v with
    | none => exact Or.inl ⟨rfl, by simpa [hlookup, Ty.typeVars] using hidv⟩
    | some sol => exact Or.inr ⟨sol, rfl, by simpa [hlookup] using hidv⟩
  · refine Or.inr ⟨v, hv, ?_⟩
    cases hlookup : store.lookupEff v with
    | none => exact absurd hidv (by simp [hlookup, Eff.typeVars])
    | some e => exact ⟨e, rfl, by simpa [hlookup] using hidv⟩

private theorem exists_of_mem_effectVars_apply {store : MStore} {ty : InfTy} {id : Nat}
    (h : id ∈ (store.apply ty).effectVars) :
    (∃ v ∈ ty.typeVars, ∃ sol, store.lookup v = some sol ∧ id ∈ sol.effectVars) ∨
    (∃ v ∈ ty.effectVars,
        (store.lookupEff v = none ∧ id = v) ∨
          ∃ e, store.lookupEff v = some e ∧ id ∈ e.effectVars) := by
  have h' : id ∈ (ty.bind (fun v => (store.lookup v).getD (.var v))
      (fun v => (store.lookupEff v).getD (.var v))
      (fun v => (store.lookupMode v).getD (.var v))).effectVars := h
  rw [Ty.mem_effectVars_bind] at h'
  rcases h' with ⟨v, hv, hidv⟩ | ⟨v, hv, hidv⟩
  · refine Or.inl ⟨v, hv, ?_⟩
    cases hlookup : store.lookup v with
    | none => exact absurd hidv (by simp [hlookup, Ty.effectVars])
    | some sol => exact ⟨sol, rfl, by simpa [hlookup] using hidv⟩
  · refine Or.inr ⟨v, hv, ?_⟩
    cases hlookup : store.lookupEff v with
    | none => exact Or.inl ⟨rfl, by simpa [hlookup, Eff.effectVars] using hidv⟩
    | some e => exact Or.inr ⟨e, rfl, by simpa [hlookup] using hidv⟩

private theorem exists_of_mem_modeVars_apply {store : MStore} {ty : InfTy} {id : Nat}
    (h : id ∈ (store.apply ty).modeVars) :
    (∃ v ∈ ty.typeVars, ∃ sol, store.lookup v = some sol ∧ id ∈ sol.modeVars) ∨
    (∃ v ∈ ty.effectVars, ∃ e, store.lookupEff v = some e ∧ id ∈ e.modeVars) ∨
    (∃ v ∈ ty.modeVars,
        (store.lookupMode v = none ∧ id = v) ∨
          ∃ m, store.lookupMode v = some m ∧ id ∈ m.vars) := by
  have h' : id ∈ (ty.bind (fun v => (store.lookup v).getD (.var v))
      (fun v => (store.lookupEff v).getD (.var v))
      (fun v => (store.lookupMode v).getD (.var v))).modeVars := h
  rw [Ty.mem_modeVars_bind] at h'
  rcases h' with ⟨v, hv, hidv⟩ | ⟨v, hv, hidv⟩ | ⟨v, hv, hidv⟩
  · refine Or.inl ⟨v, hv, ?_⟩
    cases hlookup : store.lookup v with
    | none => exact absurd hidv (by simp [hlookup, Ty.modeVars])
    | some sol => exact ⟨sol, rfl, by simpa [hlookup] using hidv⟩
  · refine Or.inr (Or.inl ⟨v, hv, ?_⟩)
    cases hlookup : store.lookupEff v with
    | none => exact absurd hidv (by simp [hlookup, Eff.modeVars])
    | some e => exact ⟨e, rfl, by simpa [hlookup] using hidv⟩
  · refine Or.inr (Or.inr ⟨v, hv, ?_⟩)
    cases hlookup : store.lookupMode v with
    | none => exact Or.inl ⟨rfl, by simpa [hlookup, Mode.vars] using hidv⟩
    | some m => exact Or.inr ⟨m, rfl, by simpa [hlookup] using hidv⟩

/-- Resolving keeps a type's scope and level, and leaves only unsolved,
allocated metavariables. -/
theorem MStore.apply_wf {store : MStore} {ty : InfTy} (safe : store.Safe) (wf : ty.WF k)
    (levels : ty.LevelBounded store k) :
    (store.apply ty).WF k ∧ (store.apply ty).LevelBounded store k := by
  constructor
  · rw [MStore.apply, MStore.subst, ← Ty.bind]
    apply Ty.scoped_bind wf
    · intro v hv
      cases h : store.lookup v with
      | none => exact trivial
      | some sol =>
          obtain ⟨entry, hget, hsol⟩ := MStore.lookup_some_getElem? h
          have hle : entry.level ≤ k := by
            rw [← MStore.levelOf_eq_of_getElem? hget]
            exact levels v (mem_vars_of_mem_typeVars hv)
          exact Ty.Scoped.mono (safe.leveled v entry (.type sol) hget hsol).1 hle
            (Nat.zero_le 0) (Nat.zero_le 0) (Nat.zero_le 0)
    · intro v hv
      cases h : store.lookupEff v with
      | none => exact trivial
      | some e =>
          obtain ⟨entry, hget, hsol⟩ := MStore.lookupEff_some_getElem? h
          have hle : entry.level ≤ k := by
            rw [← MStore.levelOf_eq_of_getElem? hget]
            exact levels v (mem_vars_of_mem_effectVars hv)
          exact Ty.Eff.Scoped.mono (safe.leveled v entry (.effect e) hget hsol).1 hle
            (Nat.zero_le 0) (Nat.zero_le 0) (Nat.zero_le 0)
    · intro v hv
      cases h : store.lookupMode v with
      | none => exact trivial
      | some m =>
          obtain ⟨entry, hget, hsol⟩ := MStore.lookupMode_some_getElem? h
          have hle : entry.level ≤ k := by
            rw [← MStore.levelOf_eq_of_getElem? hget]
            exact levels v (mem_vars_of_mem_modeVars hv)
          exact Ty.Mode.Scoped.mono (safe.leveled v entry (.mode m) hget hsol).1 hle
            (Nat.zero_le 0)
  · intro id hid
    rcases exists_of_mem_vars_apply hid with
      ⟨v, hv, hcase⟩ | ⟨v₂, hv₂, hcase⟩ | ⟨v₃, hv₃, hcase⟩
    · rcases hcase with ⟨hlookup, hidEq⟩ | ⟨sol, hlookup, hidv⟩
      · rw [hidEq]
        exact levels v (mem_vars_of_mem_typeVars hv)
      · obtain ⟨entry, hget, hsol⟩ := MStore.lookup_some_getElem? hlookup
        have hle : entry.level ≤ k := by
          rw [← MStore.levelOf_eq_of_getElem? hget]
          exact levels v (mem_vars_of_mem_typeVars hv)
        exact le_trans ((safe.leveled v entry (.type sol) hget hsol).2 id hidv) hle
    · rcases hcase with ⟨hlookup, hidEq⟩ | ⟨e, hlookup, hidv⟩
      · rw [hidEq]
        exact levels v₂ (mem_vars_of_mem_effectVars hv₂)
      · obtain ⟨entry, hget, hsol⟩ := MStore.lookupEff_some_getElem? hlookup
        have hle : entry.level ≤ k := by
          rw [← MStore.levelOf_eq_of_getElem? hget]
          exact levels v₂ (mem_vars_of_mem_effectVars hv₂)
        exact le_trans ((safe.leveled v₂ entry (.effect e) hget hsol).2 id hidv) hle
    · rcases hcase with ⟨hlookup, hidEq⟩ | ⟨m, hlookup, hidv⟩
      · rw [hidEq]
        exact levels v₃ (mem_vars_of_mem_modeVars hv₃)
      · obtain ⟨entry, hget, hsol⟩ := MStore.lookupMode_some_getElem? hlookup
        have hle : entry.level ≤ k := by
          rw [← MStore.levelOf_eq_of_getElem? hget]
          exact levels v₃ (mem_vars_of_mem_modeVars hv₃)
        exact le_trans ((safe.leveled v₃ entry (.mode m) hget hsol).2 id hidv) hle

theorem MStore.apply_allocated {store : MStore} {ty : InfTy} (safe : store.Safe)
    (allocated : ty.Allocated store) : (store.apply ty).Allocated store := by
  intro id hid
  rcases exists_of_mem_vars_apply hid with
    ⟨v, hv, hcase⟩ | ⟨v₂, hv₂, hcase⟩ | ⟨v₃, hv₃, hcase⟩
  · rcases hcase with ⟨_, hidEq⟩ | ⟨sol, hlookup, hidv⟩
    · rw [hidEq]
      exact allocated v (mem_vars_of_mem_typeVars hv)
    · exact safe.allocated v sol hlookup id hidv
  · rcases hcase with ⟨_, hidEq⟩ | ⟨e, hlookup, hidv⟩
    · rw [hidEq]
      exact allocated v₂ (mem_vars_of_mem_effectVars hv₂)
    · exact safe.allocatedEff v₂ e hlookup id hidv
  · rcases hcase with ⟨_, hidEq⟩ | ⟨m, hlookup, hidv⟩
    · rw [hidEq]
      exact allocated v₃ (mem_vars_of_mem_modeVars hv₃)
    · exact safe.allocatedMode v₃ m hlookup id hidv

/-- Resolving leaves only unsolved metavariables: type positions are unsolved
as types, effect positions as effects, mode positions as modes. -/
theorem MStore.apply_vars_unsolved {store : MStore} {ty : InfTy} (safe : store.Safe) :
    (∀ id ∈ (store.apply ty).typeVars, store.lookup id = none) ∧
      (∀ id ∈ (store.apply ty).effectVars, store.lookupEff id = none) ∧
      (∀ id ∈ (store.apply ty).modeVars, store.lookupMode id = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro id hid
    rcases exists_of_mem_typeVars_apply hid with ⟨v, _, hcase⟩ | ⟨v₂, _, e, hlookup, hidv⟩
    · rcases hcase with ⟨hlookup, hidEq⟩ | ⟨sol, hlookup, hidv⟩
      · rw [hidEq]
        exact hlookup
      · exact (safe.normalized v sol hlookup).1 id hidv
    · exact (safe.normalizedEff v₂ e hlookup).1 id hidv
  · intro id hid
    rcases exists_of_mem_effectVars_apply hid with ⟨v, _, sol, hlookup, hidv⟩ | ⟨v₂, _, hcase⟩
    · exact (safe.normalized v sol hlookup).2.1 id hidv
    · rcases hcase with ⟨hlookup, hidEq⟩ | ⟨e, hlookup, hidv⟩
      · rw [hidEq]
        exact hlookup
      · exact (safe.normalizedEff v₂ e hlookup).2.1 id hidv
  · intro id hid
    rcases exists_of_mem_modeVars_apply hid with
      ⟨v, _, sol, hlookup, hidv⟩ | ⟨v₂, _, e, hlookup, hidv⟩ | ⟨v₃, _, hcase⟩
    · exact (safe.normalized v sol hlookup).2.2 id hidv
    · exact (safe.normalizedEff v₂ e hlookup).2.2 id hidv
    · rcases hcase with ⟨hlookup, hidEq⟩ | ⟨m, hlookup, hidv⟩
      · rw [hidEq]
        exact hlookup
      · exact safe.normalizedMode v₃ m hlookup id hidv

/-- A metavariable's image is well-formed at its level. -/
theorem MStore.Models.image_wf {store : MStore} {id : Nat} {valuation : Valuation}
    (models : store.Models valuation) (allocated : id < store.length) :
    (valuation id).WF (store.levelOf id) := by
  obtain ⟨entry, hget⟩ := MStore.getElem?_of_lt allocated
  have hlevel := MStore.levelOf_eq_of_getElem? hget
  rw [hlevel]
  exact models.wf id entry hget

/-- Models only see allocated metavariables. -/
theorem MStore.Models.congr {store : MStore} {first second : Valuation} (safe : store.Safe)
    (models : store.Models first) (agree : Agree store.length first second) :
    store.Models second := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro id entry hget
    rw [← agree id (MStore.lt_of_getElem? hget)]
    exact models.wf id entry hget
  · intro id entry hget hsol
    rw [← agree id (MStore.lt_of_getElem? hget)]
    exact models.sorted id entry hget hsol
  · intro id ty lookup
    rw [← agree id (MStore.lt_of_lookup_some lookup), models.equation id ty lookup]
    exact congrArg SSolution.type
      (Ty.realize_congr (fun m hm => safe.allocated id ty lookup m hm) agree)
  · intro id effect lookup
    rw [← agree id (MStore.lt_of_lookupEff_some lookup), models.equationEff id effect lookup]
    exact congrArg SSolution.effect
      (Eff.realize_congr (fun m hm => safe.allocatedEff id effect lookup m hm) agree)
  · intro id mode lookup
    rw [← agree id (MStore.lt_of_lookupMode_some lookup), models.equationMode id mode lookup]
    exact congrArg SSolution.mode
      (Mode.realize_congr (fun m hm => safe.allocatedMode id mode lookup m hm) agree)

/-- Appending unsolved metavariables at `level` adds exactly their
well-formedness and sort constraints. (Covers `fresh`, `freshMany` and
`allocate`.) -/
theorem MStore.models_append_unsolved {store : MStore} {valuation : Valuation}
    {sort : MSort} :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).Models valuation ↔
      store.Models valuation ∧
        ∀ i < count,
          (valuation (store.length + i)).WF level ∧
            (valuation (store.length + i)).HasSort sort := by
  constructor
  · intro models
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro id entry hget
      exact models.wf id entry
        (by rwa [MStore.getElem?_append_replicate, if_pos (MStore.lt_of_getElem? hget)])
    · intro id entry hget hsol
      exact models.sorted id entry
        (by rwa [MStore.getElem?_append_replicate, if_pos (MStore.lt_of_getElem? hget)]) hsol
    · intro id ty lookup
      exact models.equation id ty
        (by rwa [MStore.lookup_append_replicate, if_pos (MStore.lt_of_lookup_some lookup)])
    · intro id effect lookup
      exact models.equationEff id effect
        (by rwa [MStore.lookupEff_append_replicate, if_pos (MStore.lt_of_lookupEff_some lookup)])
    · intro id mode lookup
      exact models.equationMode id mode
        (by rwa [MStore.lookupMode_append_replicate,
          if_pos (MStore.lt_of_lookupMode_some lookup)])
    · intro i hi
      have hget : (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry))[store.length + i]? =
          some (⟨sort, level, none⟩ : MEntry) := by
        rw [List.getElem?_append_right (by omega), List.getElem?_replicate, if_pos (by omega)]
      exact ⟨models.wf (store.length + i) _ hget, models.sorted (store.length + i) _ hget rfl⟩
  · intro ⟨models, fresh⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro id entry hget
      by_cases hlt : id < store.length
      · have hstore : store[id]? = some entry := by
          rwa [MStore.getElem?_append_replicate, if_pos hlt] at hget
        exact models.wf id entry hstore
      · have hidx : id - store.length < count := by
          by_contra hcount
          rw [MStore.getElem?_append_replicate, if_neg hlt, if_neg hcount] at hget
          simp at hget
        have hsample : (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry))[id]? =
            some (⟨sort, level, none⟩ : MEntry) := by
          rw [MStore.getElem?_append_replicate, if_neg hlt, if_pos hidx]
        rw [hsample] at hget
        cases hget
        have hidEq : id = store.length + (id - store.length) := by omega
        rw [hidEq]
        exact (fresh (id - store.length) hidx).1
    · intro id entry hget hsol
      by_cases hlt : id < store.length
      · have hstore : store[id]? = some entry := by
          rwa [MStore.getElem?_append_replicate, if_pos hlt] at hget
        exact models.sorted id entry hstore hsol
      · have hidx : id - store.length < count := by
          by_contra hcount
          rw [MStore.getElem?_append_replicate, if_neg hlt, if_neg hcount] at hget
          simp at hget
        have hsample : (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry))[id]? =
            some (⟨sort, level, none⟩ : MEntry) := by
          rw [MStore.getElem?_append_replicate, if_neg hlt, if_pos hidx]
        rw [hsample] at hget
        cases hget
        have hidEq : id = store.length + (id - store.length) := by omega
        rw [hidEq]
        exact (fresh (id - store.length) hidx).2
    · intro id ty lookup
      have hlt : id < store.length := by
        by_contra hlt
        rw [MStore.lookup_append_replicate, if_neg hlt] at lookup
        simp at lookup
      have hstore : store.lookup id = some ty := by
        rwa [MStore.lookup_append_replicate, if_pos hlt] at lookup
      exact models.equation id ty hstore
    · intro id effect lookup
      have hlt : id < store.length := by
        by_contra hlt
        rw [MStore.lookupEff_append_replicate, if_neg hlt] at lookup
        simp at lookup
      have hstore : store.lookupEff id = some effect := by
        rwa [MStore.lookupEff_append_replicate, if_pos hlt] at lookup
      exact models.equationEff id effect hstore
    · intro id mode lookup
      have hlt : id < store.length := by
        by_contra hlt
        rw [MStore.lookupMode_append_replicate, if_neg hlt] at lookup
        simp at lookup
      have hstore : store.lookupMode id = some mode := by
        rwa [MStore.lookupMode_append_replicate, if_pos hlt] at lookup
      exact models.equationMode id mode hstore

/-- Every safe store has a model: map each unsolved metavariable to a default
value of its sort. -/
theorem MStore.has_model {store : MStore} (safe : store.Safe) :
    ∃ valuation, store.Models valuation := by
  let dty : SemTy := .prim .unit
  let deff : SemEff := .pure
  let dmode : SemMode := .borrow
  let valuation : Valuation := fun id =>
    match store[id]? with
    | some entry =>
        match entry.solution with
        | some (.type sol) => .type (sol.bind (fun _ => dty) (fun _ => deff) (fun _ => dmode))
        | some (.effect e) => .effect (e.bind (fun _ => dty) (fun _ => deff) (fun _ => dmode))
        | some (.mode m) => .mode (m.bind (fun _ => dty) (fun _ => deff) (fun _ => dmode))
        | none =>
            match entry.sort with
            | .type => .type dty
            | .effect => .effect deff
            | .mode => .mode dmode
    | none => .type dty
  have valTy : ∀ m, store.lookup m = none → (valuation m).tyOf = dty := by
    intro m hlookup
    simp only [valuation]
    cases hget : store[m]? with
    | none => rfl
    | some entry =>
        simp only
        cases hsol : entry.solution with
        | none => cases hsort : entry.sort <;> simp only [hsort] <;> rfl
        | some sol =>
            cases sol with
            | type ty => simp [MStore.lookup, hget, hsol] at hlookup
            | effect e => rfl
            | mode md => rfl
  have valEff : ∀ m, store.lookupEff m = none → (valuation m).effOf = deff := by
    intro m hlookup
    simp only [valuation]
    cases hget : store[m]? with
    | none => rfl
    | some entry =>
        simp only
        cases hsol : entry.solution with
        | none => cases hsort : entry.sort <;> simp only [hsort] <;> rfl
        | some sol =>
            cases sol with
            | type ty => rfl
            | effect e => simp [MStore.lookupEff, hget, hsol] at hlookup
            | mode md => rfl
  have valMode : ∀ m, store.lookupMode m = none → (valuation m).modeOf = dmode := by
    intro m hlookup
    simp only [valuation]
    cases hget : store[m]? with
    | none => rfl
    | some entry =>
        simp only
        cases hsol : entry.solution with
        | none => cases hsort : entry.sort <;> simp only [hsort] <;> rfl
        | some sol =>
            cases sol with
            | type ty => rfl
            | effect e => rfl
            | mode md => simp [MStore.lookupMode, hget, hsol] at hlookup
  refine ⟨valuation, ?_, ?_, ?_, ?_, ?_⟩
  · intro id entry hget
    simp only [valuation, hget]
    cases hsol : entry.solution with
    | none =>
        cases hsort : entry.sort <;> simp only [hsort] <;> exact trivial
    | some sol =>
        cases sol with
        | type ty =>
            have hlevel : ty.WF entry.level := (safe.leveled id entry (.type ty) hget hsol).1
            exact Ty.scoped_bind (f := fun _ => dty) (g := fun _ => deff) (h := fun _ => dmode)
              hlevel (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
        | effect e =>
            have hlevel : e.WF entry.level := (safe.leveled id entry (.effect e) hget hsol).1
            exact Ty.Eff.scoped_bind (f := fun _ => dty) (g := fun _ => deff)
              (h := fun _ => dmode) hlevel (fun _ _ => trivial) (fun _ _ => trivial)
              (fun _ _ => trivial)
        | mode md =>
            have hlevel : md.WF entry.level := (safe.leveled id entry (.mode md) hget hsol).1
            exact Ty.Mode.scoped_bind (f := fun _ => dty) (g := fun _ => deff)
              (h := fun _ => dmode) hlevel (fun _ _ => trivial)
  · intro id entry hget hnone
    simp only [valuation, hget, hnone]
    cases hsort : entry.sort <;> simp only [hsort] <;> exact ⟨_, rfl⟩
  · intro id ty lookup
    obtain ⟨entry, hget, hsol⟩ := MStore.lookup_some_getElem? lookup
    have hval : valuation id =
        .type (ty.bind (fun _ => dty) (fun _ => deff) (fun _ => dmode)) := by
      simp only [valuation, hget, hsol]
    rw [hval]
    congr 1
    symm
    apply Ty.bind_congr
    · intro m hm
      exact valTy m ((safe.normalized id ty lookup).1 m hm)
    · intro m hm
      exact valEff m ((safe.normalized id ty lookup).2.1 m hm)
    · intro m hm
      exact valMode m ((safe.normalized id ty lookup).2.2 m hm)
  · intro id effect lookup
    obtain ⟨entry, hget, hsol⟩ := MStore.lookupEff_some_getElem? lookup
    have hval : valuation id =
        .effect (effect.bind (fun _ => dty) (fun _ => deff) (fun _ => dmode)) := by
      simp only [valuation, hget, hsol]
    rw [hval]
    congr 1
    symm
    apply Ty.Eff.bind_congr
    · intro m hm
      exact valTy m ((safe.normalizedEff id effect lookup).1 m hm)
    · intro m hm
      exact valEff m ((safe.normalizedEff id effect lookup).2.1 m hm)
    · intro m hm
      exact valMode m ((safe.normalizedEff id effect lookup).2.2 m hm)
  · intro id mode lookup
    obtain ⟨entry, hget, hsol⟩ := MStore.lookupMode_some_getElem? lookup
    have hval : valuation id =
        .mode (mode.bind (fun _ => dty) (fun _ => deff) (fun _ => dmode)) := by
      simp only [valuation, hget, hsol]
    rw [hval]
    congr 1
    symm
    apply Ty.Mode.bind_congr
    intro m hm
    exact valMode m (safe.normalizedMode id mode lookup m hm)

/-- An unsolved metavariable can be given any solution of its sort that is
well-formed at its level; the other unsolved metavariables keep their values. -/
theorem MStore.Models.reassign_unsolved {store : MStore} {id : Nat} {valuation : Valuation}
    {sort : MSort} {new : SSolution}
    (safe : store.Safe) (models : store.Models valuation) (unsolved : store.lookup id = none)
    (unsolvedEff : store.lookupEff id = none) (unsolvedMode : store.lookupMode id = none)
    (sorted : store.sortOf id = some sort) (hasSort : new.HasSort sort)
    (wf : new.WF (store.levelOf id)) :
    ∃ updated, store.Models updated ∧ updated id = new ∧
      ∀ other, store.lookup other = none → store.lookupEff other = none →
        store.lookupMode other = none → other ≠ id → updated other = valuation other := by
  let base : Valuation := fun other => if other = id then new else valuation other
  let updated : Valuation := fun other =>
    match store.lookup other with
    | some solution => .type (solution.realize base)
    | none =>
        match store.lookupEff other with
        | some e => .effect (e.realize base)
        | none =>
            match store.lookupMode other with
            | some m => .mode (m.realize base)
            | none => base other
  have baseNe : ∀ other, other ≠ id → base other = valuation other := by
    intro other hne
    dsimp only [base]
    rw [if_neg hne]
  have baseId : base id = new := by
    dsimp only [base]
    rw [if_pos rfl]
  have updEq : ∀ other, store.lookup other = none → store.lookupEff other = none →
      store.lookupMode other = none → updated other = base other := by
    intro other hlookup hlookupEff hlookupMode
    simp only [updated, hlookup, hlookupEff, hlookupMode]
  have updatedId : updated id = new := by
    rw [updEq id unsolved unsolvedEff unsolvedMode, baseId]
  have neEff : ∀ other e, store.lookupEff other = some e → other ≠ id := by
    intro other e hlookup heq
    rw [heq, unsolvedEff] at hlookup
    simp at hlookup
  have neTy : ∀ other t, store.lookup other = some t → other ≠ id := by
    intro other t hlookup heq
    rw [heq, unsolved] at hlookup
    simp at hlookup
  have neMode : ∀ other m, store.lookupMode other = some m → other ≠ id := by
    intro other m hlookup heq
    rw [heq, unsolvedMode] at hlookup
    simp at hlookup
  have updTy : ∀ other, store.lookup other = none → (updated other).tyOf = (base other).tyOf := by
    intro other hlookup
    simp only [updated, hlookup]
    cases hlookupEff : store.lookupEff other with
    | some e =>
        simp only
        rw [baseNe other (neEff _ _ hlookupEff), models.equationEff other e hlookupEff]
        rfl
    | none =>
        simp only
        cases hlookupMode : store.lookupMode other with
        | none => rfl
        | some m =>
            simp only
            rw [baseNe other (neMode _ _ hlookupMode), models.equationMode other m hlookupMode]
            rfl
  have updEff : ∀ other, store.lookupEff other = none →
      (updated other).effOf = (base other).effOf := by
    intro other hlookupEff
    simp only [updated]
    cases hlookup : store.lookup other with
    | some sol =>
        simp only
        rw [baseNe other (neTy _ _ hlookup), models.equation other sol hlookup]
        rfl
    | none =>
        simp only [hlookupEff]
        cases hlookupMode : store.lookupMode other with
        | none => rfl
        | some m =>
            simp only
            rw [baseNe other (neMode _ _ hlookupMode), models.equationMode other m hlookupMode]
            rfl
  have updMode : ∀ other, store.lookupMode other = none →
      (updated other).modeOf = (base other).modeOf := by
    intro other hlookupMode
    simp only [updated]
    cases hlookup : store.lookup other with
    | some sol =>
        simp only
        rw [baseNe other (neTy _ _ hlookup), models.equation other sol hlookup]
        rfl
    | none =>
        simp only
        cases hlookupEff : store.lookupEff other with
        | some e =>
            simp only
            rw [baseNe other (neEff _ _ hlookupEff), models.equationEff other e hlookupEff]
            rfl
        | none => simp only [hlookupMode]
  have baseWF : ∀ m u (bound : Nat), u < store.length → store.levelOf u ≤ bound →
      store.levelOf m = bound → (base u).WF bound := by
    intro _ u bound halloc hle _
    by_cases huId : u = id
    · subst huId
      rw [baseId]
      exact SSolution.WF.mono wf hle
    · rw [baseNe u huId]
      exact SSolution.WF.mono (models.image_wf halloc) hle
  refine ⟨updated, ?_, updatedId, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m entry hget
      have hm' := MStore.levelOf_eq_of_getElem? hget
      cases hsol : entry.solution with
      | none =>
          rw [updEq m (MStore.lookup_eq_none_of_getElem?_solution_none hget hsol)
            (MStore.lookupEff_eq_none_of_getElem?_solution_none hget hsol)
            (MStore.lookupMode_eq_none_of_getElem?_solution_none hget hsol)]
          by_cases hm : m = id
          · subst hm
            rw [baseId, ← hm']
            exact wf
          · rw [baseNe m hm]
            exact models.wf m entry hget
      | some sol =>
          have hlevel := safe.leveled m entry sol hget hsol
          cases sol with
          | type solved =>
              have lookupSome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
              have hupdated : updated m = .type (solved.realize base) := by
                simp only [updated, lookupSome]
              rw [hupdated]
              exact Ty.realize_wf hlevel.1 fun u hu =>
                baseWF m u entry.level (safe.allocated m solved lookupSome u hu)
                  (hlevel.2 u hu) hm'
          | effect e =>
              have lookupSome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
              have hupdated : updated m = .effect (e.realize base) := by
                simp only [updated,
                  MStore.lookup_eq_none_of_getElem?_solution_effect hget hsol, lookupSome]
              rw [hupdated]
              exact Eff.realize_wf hlevel.1 fun u hu =>
                baseWF m u entry.level (safe.allocatedEff m e lookupSome u hu)
                  (hlevel.2 u hu) hm'
          | mode md =>
              have lookupSome := MStore.lookupMode_eq_some_of_getElem?_solution_some hget hsol
              have hupdated : updated m = .mode (md.realize base) := by
                simp only [updated,
                  MStore.lookup_eq_none_of_getElem?_solution_mode hget hsol,
                  MStore.lookupEff_eq_none_of_getElem?_solution_mode hget hsol, lookupSome]
              rw [hupdated]
              exact Mode.realize_wf hlevel.1 fun u hu =>
                baseWF m u entry.level (safe.allocatedMode m md lookupSome u hu)
                  (hlevel.2 u hu) hm'
    · intro m entry hget hnone
      rw [updEq m (MStore.lookup_eq_none_of_getElem?_solution_none hget hnone)
        (MStore.lookupEff_eq_none_of_getElem?_solution_none hget hnone)
        (MStore.lookupMode_eq_none_of_getElem?_solution_none hget hnone)]
      by_cases hm : m = id
      · subst hm
        rw [baseId]
        have hsort : entry.sort = sort := by
          have h := sorted
          dsimp only [MStore.sortOf] at h
          rw [hget] at h
          simpa using h
        rw [hsort]
        exact hasSort
      · rw [baseNe m hm]
        exact models.sorted m entry hget hnone
    · intro m solved lookupSome
      have hupdated : updated m = .type (solved.realize base) := by
        simp only [updated, lookupSome]
      have hreal : solved.realize base = solved.realize updated := by
        rw [Ty.realize, Ty.realize]
        apply Ty.bind_congr
        · intro u hu
          exact (updTy u ((safe.normalized m solved lookupSome).1 u hu)).symm
        · intro u hu
          exact (updEff u ((safe.normalized m solved lookupSome).2.1 u hu)).symm
        · intro u hu
          exact (updMode u ((safe.normalized m solved lookupSome).2.2 u hu)).symm
      rw [hupdated, hreal]
    · intro m effect lookupSome
      obtain ⟨entry, hget, hsol⟩ := MStore.lookupEff_some_getElem? lookupSome
      have hupdated : updated m = .effect (effect.realize base) := by
        simp only [updated,
          MStore.lookup_eq_none_of_getElem?_solution_effect hget hsol, lookupSome]
      have hreal : effect.realize base = effect.realize updated := by
        rw [Eff.realize, Eff.realize]
        apply Ty.Eff.bind_congr
        · intro u hu
          exact (updTy u ((safe.normalizedEff m effect lookupSome).1 u hu)).symm
        · intro u hu
          exact (updEff u ((safe.normalizedEff m effect lookupSome).2.1 u hu)).symm
        · intro u hu
          exact (updMode u ((safe.normalizedEff m effect lookupSome).2.2 u hu)).symm
      rw [hupdated, hreal]
    · intro m mode lookupSome
      obtain ⟨entry, hget, hsol⟩ := MStore.lookupMode_some_getElem? lookupSome
      have hupdated : updated m = .mode (mode.realize base) := by
        simp only [updated,
          MStore.lookup_eq_none_of_getElem?_solution_mode hget hsol,
          MStore.lookupEff_eq_none_of_getElem?_solution_mode hget hsol, lookupSome]
      have hreal : mode.realize base = mode.realize updated := by
        rw [Mode.realize, Mode.realize]
        apply Ty.Mode.bind_congr
        intro u hu
        exact (updMode u (safe.normalizedMode m mode lookupSome u hu)).symm
      rw [hupdated, hreal]
  · intro other hlookup hlookupEff hlookupMode hne
    rw [updEq other hlookup hlookupEff hlookupMode, baseNe other hne]

/-- An unsolved type metavariable can be given any type well-formed at its
level; the other unsolved metavariables keep their values. -/
theorem MStore.Models.reassign {store : MStore} {id : Nat} {valuation : Valuation}
    (safe : store.Safe) (models : store.Models valuation) (unsolved : store.lookup id = none)
    (unsolvedEff : store.lookupEff id = none) (unsolvedMode : store.lookupMode id = none)
    (sort : store.sortOf id = some .type) (wf : ty.WF (store.levelOf id)) :
    ∃ updated, store.Models updated ∧ updated id = .type ty ∧
      ∀ other, store.lookup other = none → store.lookupEff other = none →
        store.lookupMode other = none → other ≠ id → updated other = valuation other :=
  MStore.Models.reassign_unsolved safe models unsolved unsolvedEff unsolvedMode sort
    ⟨ty, rfl⟩ wf

/-- An unsolved effect metavariable can be given any effect well-formed at its
level; the other unsolved metavariables keep their values. -/
theorem MStore.Models.reassignEff {store : MStore} {id : Nat} {valuation : Valuation}
    (safe : store.Safe) (models : store.Models valuation) (unsolved : store.lookup id = none)
    (unsolvedEff : store.lookupEff id = none) (unsolvedMode : store.lookupMode id = none)
    (sort : store.sortOf id = some .effect) (wf : effect.WF (store.levelOf id)) :
    ∃ updated, store.Models updated ∧ updated id = .effect effect ∧
      ∀ other, store.lookup other = none → store.lookupEff other = none →
        store.lookupMode other = none → other ≠ id → updated other = valuation other :=
  MStore.Models.reassign_unsolved safe models unsolved unsolvedEff unsolvedMode sort
    ⟨effect, rfl⟩ wf

/-- An unsolved mode metavariable can be given any mode well-formed at its
level; the other unsolved metavariables keep their values. -/
theorem MStore.Models.reassignMode {store : MStore} {id : Nat} {valuation : Valuation}
    (safe : store.Safe) (models : store.Models valuation) (unsolved : store.lookup id = none)
    (unsolvedEff : store.lookupEff id = none) (unsolvedMode : store.lookupMode id = none)
    (sort : store.sortOf id = some .mode) (wf : mode.WF (store.levelOf id)) :
    ∃ updated, store.Models updated ∧ updated id = .mode mode ∧
      ∀ other, store.lookup other = none → store.lookupEff other = none →
        store.lookupMode other = none → other ≠ id → updated other = valuation other :=
  MStore.Models.reassign_unsolved safe models unsolved unsolvedEff unsolvedMode sort
    ⟨mode, rfl⟩ wf

/-- An unsolved type metavariable can always be given a different type. (One
of `Int` and `Char` differs from its current value.) -/
theorem MStore.Models.exists_different {store : MStore} {id : Nat} {valuation : Valuation}
    (safe : store.Safe) (models : store.Models valuation) (unsolved : store.lookup id = none)
    (unsolvedEff : store.lookupEff id = none) (unsolvedMode : store.lookupMode id = none)
    (sort : store.sortOf id = some .type) :
    ∃ updated, store.Models updated ∧ updated id ≠ valuation id ∧
      (updated id = .type (.prim .int) ∨ updated id = .type (.prim .char)) ∧
      ∀ other, store.lookup other = none → store.lookupEff other = none →
        store.lookupMode other = none → other ≠ id → updated other = valuation other := by
  obtain ⟨new, hnew, hne⟩ : ∃ new : SemTy,
      (new = .prim .int ∨ new = .prim .char) ∧ new ≠ (valuation id).tyOf := by
    by_cases h : (valuation id).tyOf = .prim .int
    · exact ⟨.prim .char, Or.inr rfl, by rw [h]; simp⟩
    · exact ⟨.prim .int, Or.inl rfl, Ne.symm h⟩
  have hwf : new.WF (store.levelOf id) := by
    rcases hnew with rfl | rfl <;> exact trivial
  obtain ⟨updated, hmodels, hid, hagree⟩ :=
    MStore.Models.reassign (ty := new) safe models unsolved unsolvedEff unsolvedMode sort hwf
  refine ⟨updated, hmodels, ?_, ?_, hagree⟩
  · intro heq
    rw [hid] at heq
    exact hne (congrArg SSolution.tyOf heq)
  · rw [hid]
    exact hnew.imp (congrArg SSolution.type) (congrArg SSolution.type)

/-- An unsolved effect metavariable can always be given a different effect.
(One of `pure` and reading `Unit` differs from its current value.) -/
theorem MStore.Models.exists_differentEff {store : MStore} {id : Nat} {valuation : Valuation}
    (safe : store.Safe) (models : store.Models valuation) (unsolved : store.lookup id = none)
    (unsolvedEff : store.lookupEff id = none) (unsolvedMode : store.lookupMode id = none)
    (sort : store.sortOf id = some .effect) :
    ∃ updated, store.Models updated ∧ updated id ≠ valuation id ∧
      ∀ other, store.lookup other = none → store.lookupEff other = none →
        store.lookupMode other = none → other ≠ id → updated other = valuation other := by
  obtain ⟨new, hwf, hne⟩ : ∃ new : SemEff,
      new.WF (store.levelOf id) ∧ new ≠ (valuation id).effOf := by
    by_cases h : (valuation id).effOf = .pure
    · exact ⟨.reads (.prim .unit), trivial, by rw [h]; simp⟩
    · exact ⟨.pure, trivial, Ne.symm h⟩
  obtain ⟨updated, hmodels, hid, hagree⟩ :=
    MStore.Models.reassignEff (effect := new) safe models unsolved unsolvedEff unsolvedMode
      sort hwf
  refine ⟨updated, hmodels, ?_, hagree⟩
  intro heq
  rw [hid] at heq
  exact hne (congrArg SSolution.effOf heq)

/-- An unsolved mode metavariable can always be given a different mode. (One
of `borrow` and `own` differs from its current value.) -/
theorem MStore.Models.exists_differentMode {store : MStore} {id : Nat} {valuation : Valuation}
    (safe : store.Safe) (models : store.Models valuation) (unsolved : store.lookup id = none)
    (unsolvedEff : store.lookupEff id = none) (unsolvedMode : store.lookupMode id = none)
    (sort : store.sortOf id = some .mode) :
    ∃ updated, store.Models updated ∧ updated id ≠ valuation id ∧
      ∀ other, store.lookup other = none → store.lookupEff other = none →
        store.lookupMode other = none → other ≠ id → updated other = valuation other := by
  obtain ⟨new, hwf, hne⟩ : ∃ new : SemMode,
      new.WF (store.levelOf id) ∧ new ≠ (valuation id).modeOf := by
    by_cases h : (valuation id).modeOf = .borrow
    · exact ⟨.own, trivial, by rw [h]; simp⟩
    · exact ⟨.borrow, trivial, Ne.symm h⟩
  obtain ⟨updated, hmodels, hid, hagree⟩ :=
    MStore.Models.reassignMode (mode := new) safe models unsolved unsolvedEff unsolvedMode
      sort hwf
  refine ⟨updated, hmodels, ?_, hagree⟩
  intro heq
  rw [hid] at heq
  exact hne (congrArg SSolution.modeOf heq)

/-- Agreement on the type value of an allocated metavariable that is not
solved as a type. -/
private theorem tyProjection_agree {store : MStore} {first second : Valuation} {level : Nat}
    (firstModels : store.Models first) (secondModels : store.Models second)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.lookupMode m = none → store.levelOf m ≤ level → first m = second m)
    {m : Nat} (halloc : m < store.length) (hmLevel : store.levelOf m ≤ level)
    (hlookup : store.lookup m = none) : first.ty m = second.ty m := by
  obtain ⟨entry, hget⟩ := MStore.getElem?_of_lt halloc
  cases hsol : entry.solution with
  | none =>
      exact congrArg SSolution.tyOf (agree m halloc hlookup
        (MStore.lookupEff_eq_none_of_getElem?_solution_none hget hsol)
        (MStore.lookupMode_eq_none_of_getElem?_solution_none hget hsol) hmLevel)
  | some sol =>
      cases sol with
      | type ty =>
          have hsome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
          rw [hlookup] at hsome
          simp at hsome
      | effect e =>
          have hsome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
          change (first m).tyOf = (second m).tyOf
          rw [firstModels.equationEff m e hsome, secondModels.equationEff m e hsome]
          rfl
      | mode md =>
          have hsome := MStore.lookupMode_eq_some_of_getElem?_solution_some hget hsol
          change (first m).tyOf = (second m).tyOf
          rw [firstModels.equationMode m md hsome, secondModels.equationMode m md hsome]
          rfl

/-- Agreement on the effect value of an allocated metavariable that is not
solved as an effect. -/
private theorem effProjection_agree {store : MStore} {first second : Valuation} {level : Nat}
    (firstModels : store.Models first) (secondModels : store.Models second)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.lookupMode m = none → store.levelOf m ≤ level → first m = second m)
    {m : Nat} (halloc : m < store.length) (hmLevel : store.levelOf m ≤ level)
    (hlookup : store.lookupEff m = none) : first.eff m = second.eff m := by
  obtain ⟨entry, hget⟩ := MStore.getElem?_of_lt halloc
  cases hsol : entry.solution with
  | none =>
      exact congrArg SSolution.effOf (agree m halloc
        (MStore.lookup_eq_none_of_getElem?_solution_none hget hsol) hlookup
        (MStore.lookupMode_eq_none_of_getElem?_solution_none hget hsol) hmLevel)
  | some sol =>
      cases sol with
      | effect e =>
          have hsome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
          rw [hlookup] at hsome
          simp at hsome
      | type ty =>
          have hsome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
          change (first m).effOf = (second m).effOf
          rw [firstModels.equation m ty hsome, secondModels.equation m ty hsome]
          rfl
      | mode md =>
          have hsome := MStore.lookupMode_eq_some_of_getElem?_solution_some hget hsol
          change (first m).effOf = (second m).effOf
          rw [firstModels.equationMode m md hsome, secondModels.equationMode m md hsome]
          rfl

/-- Agreement on the mode value of an allocated metavariable that is not
solved as a mode. -/
private theorem modeProjection_agree {store : MStore} {first second : Valuation} {level : Nat}
    (firstModels : store.Models first) (secondModels : store.Models second)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.lookupMode m = none → store.levelOf m ≤ level → first m = second m)
    {m : Nat} (halloc : m < store.length) (hmLevel : store.levelOf m ≤ level)
    (hlookup : store.lookupMode m = none) : first.mode m = second.mode m := by
  obtain ⟨entry, hget⟩ := MStore.getElem?_of_lt halloc
  cases hsol : entry.solution with
  | none =>
      exact congrArg SSolution.modeOf (agree m halloc
        (MStore.lookup_eq_none_of_getElem?_solution_none hget hsol)
        (MStore.lookupEff_eq_none_of_getElem?_solution_none hget hsol) hlookup hmLevel)
  | some sol =>
      cases sol with
      | mode md =>
          have hsome := MStore.lookupMode_eq_some_of_getElem?_solution_some hget hsol
          rw [hlookup] at hsome
          simp at hsome
      | type ty =>
          have hsome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
          change (first m).modeOf = (second m).modeOf
          rw [firstModels.equation m ty hsome, secondModels.equation m ty hsome]
          rfl
      | effect e =>
          have hsome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
          change (first m).modeOf = (second m).modeOf
          rw [firstModels.equationEff m e hsome, secondModels.equationEff m e hsome]
          rfl

/-- Two models agree on a type solution once they agree on the unsolved
metavariables at or below `level`. -/
private theorem realize_solution_eq {store : MStore} {first second : Valuation}
    (safe : store.Safe) (firstModels : store.Models first) (secondModels : store.Models second)
    {id : Nat} {entry : MEntry} {solved : InfTy} {level : Nat}
    (hget : store[id]? = some entry) (hsol : entry.solution = some (.type solved))
    (hlevel : store.levelOf id ≤ level)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.lookupMode m = none → store.levelOf m ≤ level → first m = second m) :
    solved.realize first = solved.realize second := by
  have lookupSome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
  have hlevel' : store.levelOf id ≤ level := hlevel
  rw [MStore.levelOf_eq_of_getElem? hget] at hlevel'
  have bounded : ∀ m ∈ solved.vars, store.levelOf m ≤ level := fun m hm =>
    le_trans ((safe.leveled id entry (.type solved) hget hsol).2 m hm) hlevel'
  rw [Ty.realize, Ty.realize]
  apply Ty.bind_congr
  · intro m hm
    exact tyProjection_agree firstModels secondModels agree
      (safe.allocated id solved lookupSome m (mem_vars_of_mem_typeVars hm))
      (bounded m (mem_vars_of_mem_typeVars hm))
      ((safe.normalized id solved lookupSome).1 m hm)
  · intro m hm
    exact effProjection_agree firstModels secondModels agree
      (safe.allocated id solved lookupSome m (mem_vars_of_mem_effectVars hm))
      (bounded m (mem_vars_of_mem_effectVars hm))
      ((safe.normalized id solved lookupSome).2.1 m hm)
  · intro m hm
    exact modeProjection_agree firstModels secondModels agree
      (safe.allocated id solved lookupSome m (mem_vars_of_mem_modeVars hm))
      (bounded m (mem_vars_of_mem_modeVars hm))
      ((safe.normalized id solved lookupSome).2.2 m hm)

/-- Two models agree on an effect solution once they agree on the unsolved
metavariables at or below `level`. -/
private theorem realize_solution_eqEff {store : MStore} {first second : Valuation}
    (safe : store.Safe) (firstModels : store.Models first) (secondModels : store.Models second)
    {id : Nat} {entry : MEntry} {solved : InfEff} {level : Nat}
    (hget : store[id]? = some entry) (hsol : entry.solution = some (.effect solved))
    (hlevel : store.levelOf id ≤ level)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.lookupMode m = none → store.levelOf m ≤ level → first m = second m) :
    solved.realize first = solved.realize second := by
  have lookupSome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
  have hlevel' : store.levelOf id ≤ level := hlevel
  rw [MStore.levelOf_eq_of_getElem? hget] at hlevel'
  have bounded : ∀ m ∈ solved.vars, store.levelOf m ≤ level := fun m hm =>
    le_trans ((safe.leveled id entry (.effect solved) hget hsol).2 m hm) hlevel'
  rw [Eff.realize, Eff.realize]
  apply Ty.Eff.bind_congr
  · intro m hm
    exact tyProjection_agree firstModels secondModels agree
      (safe.allocatedEff id solved lookupSome m (Eff.mem_vars_of_mem_typeVars hm))
      (bounded m (Eff.mem_vars_of_mem_typeVars hm))
      ((safe.normalizedEff id solved lookupSome).1 m hm)
  · intro m hm
    exact effProjection_agree firstModels secondModels agree
      (safe.allocatedEff id solved lookupSome m (Eff.mem_vars_of_mem_effectVars hm))
      (bounded m (Eff.mem_vars_of_mem_effectVars hm))
      ((safe.normalizedEff id solved lookupSome).2.1 m hm)
  · intro m hm
    exact modeProjection_agree firstModels secondModels agree
      (safe.allocatedEff id solved lookupSome m (Eff.mem_vars_of_mem_modeVars hm))
      (bounded m (Eff.mem_vars_of_mem_modeVars hm))
      ((safe.normalizedEff id solved lookupSome).2.2 m hm)

/-- Two models agree on a mode solution once they agree on the unsolved
metavariables at or below `level`. -/
private theorem realize_solution_eqMode {store : MStore} {first second : Valuation}
    (safe : store.Safe) (firstModels : store.Models first) (secondModels : store.Models second)
    {id : Nat} {entry : MEntry} {solved : InfMode} {level : Nat}
    (hget : store[id]? = some entry) (hsol : entry.solution = some (.mode solved))
    (hlevel : store.levelOf id ≤ level)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.lookupMode m = none → store.levelOf m ≤ level → first m = second m) :
    solved.realize first = solved.realize second := by
  have lookupSome := MStore.lookupMode_eq_some_of_getElem?_solution_some hget hsol
  have hlevel' : store.levelOf id ≤ level := hlevel
  rw [MStore.levelOf_eq_of_getElem? hget] at hlevel'
  rw [Mode.realize, Mode.realize]
  apply Ty.Mode.bind_congr
  intro m hm
  exact modeProjection_agree firstModels secondModels agree
    (safe.allocatedMode id solved lookupSome m hm)
    (le_trans ((safe.leveled id entry (.mode solved) hget hsol).2 m hm) hlevel')
    (safe.normalizedMode id solved lookupSome m hm)

/-- Models agree at a metavariable whose solution lives at or below `level`,
given agreement on the unsolved metavariables there. -/
private theorem agree_of_lookup {store : MStore} {first second : Valuation}
    (safe : store.Safe) (firstModels : store.Models first) (secondModels : store.Models second)
    {id level : Nat} {entry : MEntry} (hget : store[id]? = some entry)
    (hlevel : store.levelOf id ≤ level)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.lookupMode m = none → store.levelOf m ≤ level → first m = second m) :
    first id = second id := by
  cases hsol : entry.solution with
  | none =>
      exact agree id (MStore.lt_of_getElem? hget)
        (MStore.lookup_eq_none_of_getElem?_solution_none hget hsol)
        (MStore.lookupEff_eq_none_of_getElem?_solution_none hget hsol)
        (MStore.lookupMode_eq_none_of_getElem?_solution_none hget hsol) hlevel
  | some sol =>
      cases sol with
      | type solved =>
          have lookupSome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
          rw [firstModels.equation id solved lookupSome,
            secondModels.equation id solved lookupSome,
            realize_solution_eq safe firstModels secondModels hget hsol hlevel agree]
      | effect solved =>
          have lookupSome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
          rw [firstModels.equationEff id solved lookupSome,
            secondModels.equationEff id solved lookupSome,
            realize_solution_eqEff safe firstModels secondModels hget hsol hlevel agree]
      | mode solved =>
          have lookupSome := MStore.lookupMode_eq_some_of_getElem?_solution_some hget hsol
          rw [firstModels.equationMode id solved lookupSome,
            secondModels.equationMode id solved lookupSome,
            realize_solution_eqMode safe firstModels secondModels hget hsol hlevel agree]

/-- Two models that agree on the unsolved metavariables at or below `level`
agree on all of them there. -/
theorem MStore.Models.agree_of_unsolved {store : MStore} {first second : Valuation} {level : Nat}
    (safe : store.Safe) (firstModels : store.Models first) (secondModels : store.Models second)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.lookupMode m = none → store.levelOf m ≤ level → first m = second m) :
    ∀ id < store.length, store.levelOf id ≤ level → first id = second id := by
  intro id lt bound
  obtain ⟨entry, found⟩ := MStore.getElem?_of_lt lt
  exact agree_of_lookup safe firstModels secondModels found bound agree

/-- Anchored metavariables are determined by the older ones: models that
agree before `start` agree on every metavariable at or below `level`. -/
theorem MStore.Anchored.agree {store : MStore} {first second : Valuation} (safe : store.Safe)
    (anchored : store.Anchored start level)
    (firstModels : store.Models first) (secondModels : store.Models second)
    (agree : Agree start first second) :
    ∀ id < store.length, store.levelOf id ≤ level → first id = second id := by
  have unsolvedAgree : ∀ id, id < store.length → store.lookup id = none →
      store.lookupEff id = none → store.lookupMode id = none → store.levelOf id ≤ level →
      first id = second id := by
    intro id hid hlookup hlookupEff hlookupMode hlevel
    by_cases below : id < start
    · exact agree id below
    · obtain ⟨entry, hget⟩ := MStore.getElem?_of_lt hid
      have hsolNone : entry.solution = none :=
        MStore.solution_eq_none hget hlookup hlookupEff hlookupMode
      have hsorted := firstModels.sorted id entry hget hsolNone
      have hsorted₂ := secondModels.sorted id entry hget hsolNone
      have hsortOf : store.sortOf id = some entry.sort := by
        dsimp only [MStore.sortOf]
        rw [hget]
        rfl
      cases hsort : entry.sort with
      | type =>
          have hsortOf' : store.sortOf id = some .type := by rw [hsortOf, hsort]
          rw [hsort] at hsorted hsorted₂
          obtain ⟨ty₁, hfirst⟩ := hsorted
          obtain ⟨ty₂, hsecond⟩ := hsorted₂
          have hty : (first id).tyOf = (second id).tyOf := by
            rcases anchored.1 id (by omega) hid hlevel hlookup hsortOf' with
              ⟨outer, ty, outerLt, outerLookup, idMem⟩ |
              ⟨outer, e, outerLt, outerLookup, idMem⟩
            · have hproj : (first outer).tyOf = (second outer).tyOf :=
                congrArg SSolution.tyOf (agree outer outerLt)
              rw [firstModels.equation outer ty outerLookup,
                secondModels.equation outer ty outerLookup] at hproj
              exact (Ty.realize_eq_vars hproj).1 id idMem
            · have hproj : (first outer).effOf = (second outer).effOf :=
                congrArg SSolution.effOf (agree outer outerLt)
              rw [firstModels.equationEff outer e outerLookup,
                secondModels.equationEff outer e outerLookup] at hproj
              exact (Eff.realize_eq_vars hproj).1 id idMem
          rw [hfirst, hsecond] at hty ⊢
          exact congrArg SSolution.type hty
      | effect =>
          have hsortOf' : store.sortOf id = some .effect := by rw [hsortOf, hsort]
          rw [hsort] at hsorted hsorted₂
          obtain ⟨e₁, hfirst⟩ := hsorted
          obtain ⟨e₂, hsecond⟩ := hsorted₂
          have he : (first id).effOf = (second id).effOf := by
            obtain ⟨outer, htype | heff⟩ :=
              anchored.2.1 id (by omega) hid hlevel hlookupEff hsortOf'
            · obtain ⟨ty, outerLt, outerLookup, idMem⟩ := htype
              have hproj : (first outer).tyOf = (second outer).tyOf :=
                congrArg SSolution.tyOf (agree outer outerLt)
              rw [firstModels.equation outer ty outerLookup,
                secondModels.equation outer ty outerLookup] at hproj
              exact (Ty.realize_eq_vars hproj).2.1 id idMem
            · obtain ⟨e, outerLt, outerLookup, idMem⟩ := heff
              have hproj : (first outer).effOf = (second outer).effOf :=
                congrArg SSolution.effOf (agree outer outerLt)
              rw [firstModels.equationEff outer e outerLookup,
                secondModels.equationEff outer e outerLookup] at hproj
              exact (Eff.realize_eq_vars hproj).2.1 id idMem
          rw [hfirst, hsecond] at he ⊢
          exact congrArg SSolution.effect he
      | mode =>
          have hsortOf' : store.sortOf id = some .mode := by rw [hsortOf, hsort]
          rw [hsort] at hsorted hsorted₂
          obtain ⟨m₁, hfirst⟩ := hsorted
          obtain ⟨m₂, hsecond⟩ := hsorted₂
          have hm : (first id).modeOf = (second id).modeOf := by
            obtain ⟨outer, htype | heff | hmode⟩ :=
              anchored.2.2 id (by omega) hid hlevel hlookupMode hsortOf'
            · obtain ⟨ty, outerLt, outerLookup, idMem⟩ := htype
              have hproj : (first outer).tyOf = (second outer).tyOf :=
                congrArg SSolution.tyOf (agree outer outerLt)
              rw [firstModels.equation outer ty outerLookup,
                secondModels.equation outer ty outerLookup] at hproj
              exact (Ty.realize_eq_vars hproj).2.2 id idMem
            · obtain ⟨e, outerLt, outerLookup, idMem⟩ := heff
              have hproj : (first outer).effOf = (second outer).effOf :=
                congrArg SSolution.effOf (agree outer outerLt)
              rw [firstModels.equationEff outer e outerLookup,
                secondModels.equationEff outer e outerLookup] at hproj
              exact (Eff.realize_eq_vars hproj).2.2 id idMem
            · obtain ⟨md, outerLt, outerLookup, idMem⟩ := hmode
              have hproj : (first outer).modeOf = (second outer).modeOf :=
                congrArg SSolution.modeOf (agree outer outerLt)
              rw [firstModels.equationMode outer md outerLookup,
                secondModels.equationMode outer md outerLookup] at hproj
              exact Mode.realize_eq_vars hproj id idMem
          rw [hfirst, hsecond] at hm ⊢
          exact congrArg SSolution.mode hm
  intro id hid hlevel
  cases hget : store[id]? with
  | none =>
      rw [List.getElem?_eq_none_iff] at hget
      omega
  | some entry => exact agree_of_lookup safe firstModels secondModels hget hlevel unsolvedAgree

/-- Models that agree on the unsolved metavariables at or below `level` agree
on every metavariable at or below `level`. -/
theorem MStore.Models.agree_below {store : MStore} {first second : Valuation} (safe : store.Safe)
    (firstModels : store.Models first) (secondModels : store.Models second)
    (agree : ∀ id, store.lookup id = none → store.lookupEff id = none →
      store.lookupMode id = none → store.levelOf id ≤ level → first id = second id) :
    ∀ id, store.levelOf id ≤ level → first id = second id := by
  intro id hlevel
  cases hget : store[id]? with
  | none =>
      have hlookup : store.lookup id = none := by simp [MStore.lookup, hget]
      have hlookupEff : store.lookupEff id = none := by simp [MStore.lookupEff, hget]
      have hlookupMode : store.lookupMode id = none := by simp [MStore.lookupMode, hget]
      exact agree id hlookup hlookupEff hlookupMode hlevel
  | some entry =>
      exact agree_of_lookup safe firstModels secondModels hget hlevel
        (fun m _ hlookup hlookupEff hlookupMode hlevel =>
          agree m hlookup hlookupEff hlookupMode hlevel)

end EPL
