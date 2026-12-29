import EPL.Spec.InferLet

/-!
# Correctness of `inferAt`

`inferAt_spec`: every run of `inferAt` meets `InferSpec`. By recursion on the
source, one lemma per syntactic form, each taking the specifications of the
parts as hypotheses. The explicit let is in `EPL.Spec.InferLet`.
-/

namespace EPL

/-! ## What inference makes -/

/-- A type that a run at depth `k` may hold. -/
private structure TyG (k : Nat) (store : MStore) (ty : InfTy) : Prop where
  wf : ty.WF k
  allocated : ty.Allocated store
  levels : ty.LevelBounded store k
  sorted : ty.WellSorted store

private structure EffG (k : Nat) (store : MStore) (effect : InfEff) : Prop where
  wf : effect.WF k
  allocated : effect.Allocated store
  levels : effect.LevelBounded store k
  sorted : effect.WellSorted store

private structure ModeG (k : Nat) (store : MStore) (mode : InfMode) : Prop where
  wf : mode.WF k
  allocated : mode.Allocated store
  levels : mode.LevelBounded store k
  sorted : mode.WellSorted store

private theorem tyG_arrow {k : Nat} {store : MStore} {d c : InfTy} {m : InfMode} {e : InfEff} :
    TyG k store (.arrow d m e c) ↔
      TyG k store d ∧ ModeG k store m ∧ EffG k store e ∧ TyG k store c := by
  constructor
  · rintro ⟨wf, al, lv, so⟩
    obtain ⟨w1, w2, w3, w4⟩ := wf
    simp only [Ty.Allocated, Ty.LevelBounded, Ty.WellSorted, Ty.vars, Ty.typeVars,
      Ty.effectVars, Ty.modeVars, List.mem_append, or_imp, forall_and] at al lv so
    refine ⟨⟨w1, ?_, ?_, ?_⟩, ⟨w2, ?_, ?_, ?_⟩, ⟨w3, ?_, ?_, ?_⟩, ⟨w4, ?_, ?_, ?_⟩⟩ <;>
      simp only [Ty.Allocated, Ty.LevelBounded, Ty.WellSorted, Eff.Allocated, Eff.LevelBounded,
        Eff.WellSorted, Mode.Allocated, Mode.LevelBounded, Mode.WellSorted] <;> tauto
  · rintro ⟨⟨w1, a1, l1, s1⟩, ⟨w2, a2, l2, s2⟩, ⟨w3, a3, l3, s3⟩, ⟨w4, a4, l4, s4⟩⟩
    simp only [Ty.Allocated, Ty.LevelBounded, Ty.WellSorted, Eff.Allocated, Eff.LevelBounded,
      Eff.WellSorted, Mode.Allocated, Mode.LevelBounded, Mode.WellSorted] at *
    refine ⟨⟨w1, w2, w3, w4⟩, ?_, ?_, ?_⟩ <;>
      simp only [Ty.Allocated, Ty.LevelBounded, Ty.WellSorted, Ty.vars, Ty.typeVars,
        Ty.effectVars, Ty.modeVars, List.mem_append, or_imp, forall_and] <;> tauto

private theorem tyG_app {k : Nat} {store : MStore} {f a : InfTy} :
    TyG k store (.app f a) ↔ TyG k store f ∧ TyG k store a := by
  constructor
  · rintro ⟨wf, al, lv, so⟩
    obtain ⟨w1, w2⟩ := wf
    simp only [Ty.Allocated, Ty.LevelBounded, Ty.WellSorted, Ty.vars, Ty.typeVars,
      Ty.effectVars, Ty.modeVars, List.mem_append, or_imp, forall_and] at al lv so
    refine ⟨⟨w1, ?_, ?_, ?_⟩, ⟨w2, ?_, ?_, ?_⟩⟩ <;>
      simp only [Ty.Allocated, Ty.LevelBounded, Ty.WellSorted] <;> tauto
  · rintro ⟨⟨w1, a1, l1, s1⟩, ⟨w2, a2, l2, s2⟩⟩
    simp only [Ty.Allocated, Ty.LevelBounded, Ty.WellSorted] at *
    refine ⟨⟨w1, w2⟩, ?_, ?_, ?_⟩ <;>
      simp only [Ty.Allocated, Ty.LevelBounded, Ty.WellSorted, Ty.vars, Ty.typeVars,
        Ty.effectVars, Ty.modeVars, List.mem_append, or_imp, forall_and] <;> tauto

private theorem tyG_reads {k : Nat} {store : MStore} {v : InfTy} :
    EffG k store (.reads v) ↔ TyG k store v :=
  ⟨fun h => ⟨h.wf, h.allocated, h.levels, h.sorted⟩,
    fun h => ⟨h.wf, h.allocated, h.levels, h.sorted⟩⟩

/-- A type without metavariables. -/
private theorem tyG_closed {k : Nat} {store : MStore} {ty : InfTy} (wf : ty.WF k)
    (types : ty.typeVars = []) (effects : ty.effectVars = []) (modes : ty.modeVars = [])
    (vars : ty.vars = []) : TyG k store ty := by
  refine ⟨wf, ?_, ?_, ?_, ?_, ?_⟩
  · intro id h; rw [vars] at h; simp at h
  · intro id h; rw [vars] at h; simp at h
  · intro id h; rw [types] at h; simp at h
  · intro id h; rw [effects] at h; simp at h
  · intro id h; rw [modes] at h; simp at h

private theorem tyG_rigid {k l : Nat} {store : MStore} (lt : l < k) :
    TyG k store (.rigid l) :=
  tyG_closed (ty := .rigid l) lt (by simp [Ty.typeVars]) (by simp [Ty.effectVars])
    (by simp [Ty.modeVars]) (by simp [Ty.vars])

private theorem tyG_con {k : Nat} {store : MStore} {id : DeclId} : TyG k store (.con id) :=
  tyG_closed (ty := .con id) trivial (by simp [Ty.typeVars]) (by simp [Ty.effectVars])
    (by simp [Ty.modeVars]) (by simp [Ty.vars])

private theorem tyG_prim {k : Nat} {store : MStore} (literal : PrimLit) :
    TyG k store literal.ty := by
  refine tyG_closed (PrimLit.ty_wf literal) ?_ ?_ ?_ ?_ <;>
    cases literal <;> simp [PrimLit.ty, Ty.typeVars, Ty.effectVars, Ty.modeVars, Ty.vars]

private theorem tyG_apps {k : Nat} {store : MStore} {head : InfTy} {args : List InfTy}
    (h : TyG k store head) (each : ∀ a ∈ args, TyG k store a) :
    TyG k store (Ty.apps head args) := by
  induction args generalizing head with
  | nil => exact h
  | cons a args ih =>
      exact ih (head := .app head a) (tyG_app.mpr ⟨h, each a (by simp)⟩)
        fun x hx => each x (by simp [hx])

private theorem effG_pure {k : Nat} {store : MStore} : EffG k store .pure := by
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩ <;> intro id h <;>
    simp [Eff.vars, Eff.typeVars, Eff.effectVars, Eff.modeVars] at h

private theorem modeG_borrow {k : Nat} {store : MStore} : ModeG k store .borrow := by
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> intro id h <;> simp [Mode.vars] at h

/-! ### Resolving -/

private theorem solution_of_lookup {store : MStore} {id : Nat} {ty : InfTy}
    (found : store.lookup id = some ty) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.type ty) := by
  unfold MStore.lookup at found
  cases h : store[id]? with
  | none => simp [h] at found
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      rw [h] at found
      simp only [Option.bind_some] at found
      split at found
      · rename_i eq; rw [eq]; simp_all
      · cases found

private theorem solution_of_lookupEff {store : MStore} {id : Nat} {effect : InfEff}
    (found : store.lookupEff id = some effect) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.effect effect) := by
  unfold MStore.lookupEff at found
  cases h : store[id]? with
  | none => simp [h] at found
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      rw [h] at found
      simp only [Option.bind_some] at found
      split at found
      · rename_i eq; rw [eq]; simp_all
      · cases found

private theorem solution_of_lookupMode {store : MStore} {id : Nat} {mode : InfMode}
    (found : store.lookupMode id = some mode) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.mode mode) := by
  unfold MStore.lookupMode at found
  cases h : store[id]? with
  | none => simp [h] at found
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      rw [h] at found
      simp only [Option.bind_some] at found
      split at found
      · rename_i eq; rw [eq]; simp_all
      · cases found

private theorem sorted_applyMode {store : MStore} (safe : store.Safe) {mode : InfMode}
    (good : mode.Allocated store ∧ mode.WellSorted store) :
    (store.applyMode mode).Allocated store ∧ (store.applyMode mode).WellSorted store := by
  cases mode with
  | borrow | own | bvar | rigid => exact good
  | var id =>
      change ((store.lookupMode id).getD (.var id)).Allocated store ∧
        ((store.lookupMode id).getD (.var id)).WellSorted store
      cases found : store.lookupMode id with
      | none => exact good
      | some solution =>
          obtain ⟨entry, get, sol⟩ := solution_of_lookupMode found
          exact ⟨safe.allocatedMode _ _ found, safe.solutionsSorted _ _ _ get sol⟩

mutual
private theorem sorted_apply {store : MStore} (safe : store.Safe) (ty : InfTy)
    (good : ty.WellSorted store) : (store.apply ty).WellSorted store := by
  cases ty with
  | prim | bvar | rigid | con => exact good
  | var id =>
      change ((store.lookup id).getD (.var id)).WellSorted store
      cases found : store.lookup id with
      | none => exact good
      | some solution =>
          obtain ⟨entry, get, sol⟩ := solution_of_lookup found
          exact safe.solutionsSorted _ _ _ get sol
  | arrow domain mode effect codomain =>
      change (Ty.arrow (store.apply domain) (store.applyMode mode) (store.applyEff effect)
        (store.apply codomain)).WellSorted store
      simp only [Ty.WellSorted, Ty.typeVars, Ty.effectVars, Ty.modeVars, List.mem_append,
        or_imp, forall_and] at good
      have hd : domain.WellSorted store := ⟨by tauto, by tauto, by tauto⟩
      have hc : codomain.WellSorted store := ⟨by tauto, by tauto, by tauto⟩
      have he : effect.WellSorted store := ⟨by tauto, by tauto, by tauto⟩
      have hm : mode.WellSorted store := by
        unfold Mode.WellSorted; tauto
      have d' := sorted_apply safe domain hd
      have c' := sorted_apply safe codomain hc
      have e' := sortedEff_apply safe effect he
      have m' : (store.applyMode mode).WellSorted store := by
        cases mode with
        | borrow | own | bvar | rigid => exact hm
        | var id =>
            change ((store.lookupMode id).getD (.var id)).WellSorted store
            cases found : store.lookupMode id with
            | none => exact hm
            | some solution =>
                obtain ⟨entry, get, sol⟩ := solution_of_lookupMode found
                exact safe.solutionsSorted _ _ _ get sol
      simp only [Ty.WellSorted, Eff.WellSorted, Mode.WellSorted, Ty.typeVars, Ty.effectVars,
        Ty.modeVars, List.mem_append, or_imp, forall_and] at d' c' e' m' ⊢
      tauto
  | app function argument =>
      change (Ty.app (store.apply function) (store.apply argument)).WellSorted store
      simp only [Ty.WellSorted, Ty.typeVars, Ty.effectVars, Ty.modeVars, List.mem_append,
        or_imp, forall_and] at good
      have hd : function.WellSorted store := ⟨by tauto, by tauto, by tauto⟩
      have hc : argument.WellSorted store := ⟨by tauto, by tauto, by tauto⟩
      have d' := sorted_apply safe function hd
      have c' := sorted_apply safe argument hc
      simp only [Ty.WellSorted, Ty.typeVars, Ty.effectVars, Ty.modeVars, List.mem_append,
        or_imp, forall_and] at d' c' ⊢
      tauto

private theorem sortedEff_apply {store : MStore} (safe : store.Safe) (effect : InfEff)
    (good : effect.WellSorted store) : (store.applyEff effect).WellSorted store := by
  cases effect with
  | pure | bvar | rigid => exact good
  | var id =>
      change ((store.lookupEff id).getD (.var id)).WellSorted store
      cases found : store.lookupEff id with
      | none => exact good
      | some solution =>
          obtain ⟨entry, get, sol⟩ := solution_of_lookupEff found
          exact safe.solutionsSorted _ _ _ get sol
  | reads version =>
      exact sorted_apply safe version good
end

private theorem tyG_apply {k : Nat} {store : MStore} (safe : store.Safe) {ty : InfTy}
    (good : TyG k store ty) : TyG k store (store.apply ty) := by
  obtain ⟨wf, levels⟩ := MStore.apply_wf safe good.wf good.levels
  exact ⟨wf, MStore.apply_allocated safe good.allocated, levels, sorted_apply safe ty good.sorted⟩

/-! ## Later states of the store -/

/-- `store'` is a later state of `store` in a run at depth `k`. -/
private structure Later (k : Nat) (store store' : MStore) : Prop where
  safe : store'.Safe
  grows : store.length ≤ store'.length
  levels : ∀ id < store.length, store'.levelOf id ≤ store.levelOf id
  sorts : ∀ id < store.length, store'.sortOf id = store.sortOf id
  models : ∀ valuation, store'.Models valuation → store.Models valuation
  anchored : ∀ start level, level < k → start ≤ store.length →
    store.Anchored start level → store'.Anchored start level

private theorem Later.refl {store : MStore} (safe : store.Safe) : Later k store store :=
  ⟨safe, Nat.le_refl _, fun _ _ => Nat.le_refl _, fun _ _ => rfl, fun _ h => h,
    fun _ _ _ _ h => h⟩

private theorem Later.trans {first second third : MStore} (one : Later k first second)
    (two : Later k second third) : Later k first third where
  safe := two.safe
  grows := Nat.le_trans one.grows two.grows
  levels id h := Nat.le_trans (two.levels id (Nat.lt_of_lt_of_le h one.grows)) (one.levels id h)
  sorts id h := (two.sorts id (Nat.lt_of_lt_of_le h one.grows)).trans (one.sorts id h)
  models v h := one.models v (two.models v h)
  anchored start level lt le h :=
    two.anchored start level lt (Nat.le_trans le one.grows) (one.anchored start level lt le h)

private theorem Later.shallower {store store' : MStore} (later : Later k' store store')
    (le : k ≤ k') : Later k store store' :=
  { later with anchored := fun s l lt => later.anchored s l (Nat.lt_of_lt_of_le lt le) }

private theorem Later.append {store : MStore} (safe : store.Safe) {entries : List MEntry}
    (new : ∀ entry ∈ entries, entry.level = k ∧ entry.solution = none) :
    Later k store (store ++ entries) where
  safe := MStore.append_safe safe fun e h => (new e h).2
  grows := by simp
  levels id h := Nat.le_of_eq (MStore.levelOf_append_left _ h)
  sorts id h := MStore.sortOf_append_left _ h
  models v h := MStore.Models.of_append h fun e he => (new e he).2
  anchored start level lt _ h := h.append fun e he => by rw [(new e he).1]; exact lt

private theorem Later.block {store : MStore} (safe : store.Safe) (count : Nat) (sort : MSort) :
    Later k store (store ++ List.replicate count ⟨sort, k, none⟩) :=
  Later.append safe fun entry h => by rw [List.eq_of_mem_replicate h]; exact ⟨rfl, rfl⟩

private theorem Later.unify {store result : MStore} {l r : InfTy} (safe : store.Safe)
    (left : TyG k' store l) (right : TyG k'' store r) (run : store.unify l r = .ok result) :
    Later k store result where
  safe := MStore.unify_safe safe left.allocated right.allocated left.sorted right.sorted run
  grows := Nat.le_of_eq (MStore.unify_length run).symm
  levels id _ := MStore.unify_levelOf_le run id
  sorts id _ := MStore.unify_sortOf run id
  models _ h := (MStore.unify_sound run h).1
  anchored _ _ _ _ h := MStore.unify_anchored h safe left.allocated right.allocated left.sorted
    right.sorted run

private theorem sortOf_old {k : Nat} {store store' : MStore} (later : Later k store store')
    {id : Nat} {sort : MSort} (found : store.sortOf id = some sort) :
    store'.sortOf id = some sort := by
  rw [later.sorts id (MStore.lt_length_of_sortOf found), found]

private theorem ty_later {store store' : MStore} {ty : InfTy} (later : Later k store store')
    (h : ty.Allocated store ∧ ty.WellSorted store) :
    ty.Allocated store' ∧ ty.WellSorted store' :=
  ⟨fun id m => Nat.lt_of_lt_of_le (h.1 id m) later.grows,
    fun id m => sortOf_old later (h.2.1 id m), fun id m => sortOf_old later (h.2.2.1 id m),
    fun id m => sortOf_old later (h.2.2.2 id m)⟩

private theorem eff_later {store store' : MStore} {e : InfEff} (later : Later k store store')
    (h : e.Allocated store ∧ e.WellSorted store) :
    e.Allocated store' ∧ e.WellSorted store' :=
  ⟨fun id m => Nat.lt_of_lt_of_le (h.1 id m) later.grows,
    fun id m => sortOf_old later (h.2.1 id m), fun id m => sortOf_old later (h.2.2.1 id m),
    fun id m => sortOf_old later (h.2.2.2 id m)⟩

private theorem mode_later {store store' : MStore} {m : InfMode} (later : Later k store store')
    (h : m.Allocated store ∧ m.WellSorted store) :
    m.Allocated store' ∧ m.WellSorted store' :=
  ⟨fun id i => Nat.lt_of_lt_of_le (h.1 id i) later.grows,
    fun id i => sortOf_old later (h.2 id i)⟩

private theorem TyG.later {store store' : MStore} {ty : InfTy} (good : TyG k store ty)
    (later : Later k' store store') (le : k ≤ k'' := by omega) : TyG k'' store' ty :=
  have h := ty_later later ⟨good.allocated, good.sorted⟩
  ⟨Ty.Scoped.mono good.wf le (le_refl _) (le_refl _) (le_refl _), h.1,
    fun id m => Nat.le_trans (later.levels id (good.allocated id m))
      (Nat.le_trans (good.levels id m) le), h.2⟩

private theorem EffG.later {store store' : MStore} {e : InfEff} (good : EffG k store e)
    (later : Later k' store store') (le : k ≤ k'' := by omega) : EffG k'' store' e :=
  have h := eff_later later ⟨good.allocated, good.sorted⟩
  ⟨Ty.Eff.Scoped.mono good.wf le (le_refl _) (le_refl _) (le_refl _), h.1,
    fun id m => Nat.le_trans (later.levels id (good.allocated id m))
      (Nat.le_trans (good.levels id m) le), h.2⟩

private theorem ModeG.later {store store' : MStore} {e : InfMode} (good : ModeG k store e)
    (later : Later k' store store') (le : k ≤ k'' := by omega) : ModeG k'' store' e :=
  have h := mode_later later ⟨good.allocated, good.sorted⟩
  ⟨Ty.Mode.Scoped.mono good.wf le (le_refl _), h.1,
    fun id m => Nat.le_trans (later.levels id (good.allocated id m))
      (Nat.le_trans (good.levels id m) le), h.2⟩

private theorem TyG.realize_wf {store : MStore} {ty : InfTy} {v : Valuation}
    (good : TyG k store ty) (models : store.Models v) : (ty.realize v).WF k :=
  Ty.realize_wf good.wf fun id m =>
    (MStore.Models.image_wf models (good.allocated id m)).mono (good.levels id m)

private theorem EffG.realize_wf {store : MStore} {e : InfEff} {v : Valuation}
    (good : EffG k store e) (models : store.Models v) : (e.realize v).WF k :=
  Eff.realize_wf good.wf fun id m =>
    (MStore.Models.image_wf models (good.allocated id m)).mono (good.levels id m)

private theorem ModeG.realize_wf {store : MStore} {e : InfMode} {v : Valuation}
    (good : ModeG k store e) (models : store.Models v) : (e.realize v).WF k :=
  Mode.realize_wf good.wf fun id m =>
    (MStore.Models.image_wf models (good.allocated id m)).mono (good.levels id m)

private theorem agree_trans {n m : Nat} {a b c : Valuation} (one : Agree n a b)
    (two : Agree m b c) (le : n ≤ m) : Agree n a c :=
  fun id h => (one id h).trans (two id (Nat.lt_of_lt_of_le h le))

private theorem ty_agree {store : MStore} {ty : InfTy} {a b : Valuation}
    (allocated : ty.Allocated store) (agree : Agree store.length a b) :
    ty.realize b = ty.realize a :=
  (Ty.realize_congr allocated agree).symm

private theorem eff_agree {store : MStore} {e : InfEff} {a b : Valuation}
    (allocated : e.Allocated store) (agree : Agree store.length a b) :
    e.realize b = e.realize a :=
  (Eff.realize_congr allocated agree).symm

/-! ### The context and the effect -/

private theorem InferPre.later {store store' : MStore} (pre : InferPre k ctx locals eff store)
    (later : Later k' store store') : InferPre k ctx locals eff store' :=
  pre.extend later.safe later.grows later.levels later.sorts

private theorem InferPre.effG {store : MStore} (pre : InferPre k ctx locals eff store) :
    EffG k store eff :=
  ⟨pre.effWF, pre.effAllocated, pre.effLevels, pre.effSorted⟩

private theorem InferPre.ctxG {store : MStore} (pre : InferPre k ctx locals eff store)
    {scheme : Scheme Nat} (mem : scheme ∈ ctx) :
    scheme.body.Allocated store ∧ scheme.body.WellSorted store :=
  ⟨pre.ctxAllocated scheme mem, pre.ctxSorted scheme mem⟩

private theorem InferPre.ctx_agree {store : MStore} (pre : InferPre k ctx locals eff store)
    {a b : Valuation} (agree : Agree store.length a b) : ctx.realize b = ctx.realize a :=
  (Ctx.realize_congr (fun scheme mem id h => pre.ctxAllocated scheme mem id h) agree).symm

private theorem InferPre.ctx_wf {store : MStore} (pre : InferPre k ctx locals eff store)
    {v : Valuation} (models : store.Models v) : (ctx.realize v).WF k :=
  Ctx.realize_wf models pre.ctxWF pre.ctxAllocated pre.ctxLevels

/-- Bind a variable of type `ty`. -/
private theorem InferPre.consTy {store : MStore} (pre : InferPre k ctx locals eff store)
    {ty : InfTy} (good : TyG k store ty) {locals' : Nat} (le : locals' ≤ ctx.length + 1)
    {eff' : InfEff} (effG : EffG k store eff') :
    InferPre k (.mono ty :: ctx) locals' eff' store :=
  pre.cons (scheme := .mono ty) good.wf good.allocated good.levels good.sorted le effG.wf
    effG.allocated effG.levels effG.sorted

private theorem ctxOk_cons {sig : Signature} {ctx : Ctx Empty} {ty : SemTy}
    (ok : ty.ModesOk sig) (rest : ctx.ModesOk sig) : Ctx.ModesOk sig (.mono ty :: ctx) := by
  intro s h
  rcases List.mem_cons.mp h with rfl | h
  · exact ok
  · exact rest s h

/-! ## Pending items -/

private structure PendingGood (sig : Signature) (store : MStore) (p : Pending) : Prop where
  calls : ∀ call ∈ p.calls, call.InStore sig store ∧ call.Settled sig store
  types : ∀ t ∈ p.types, ∀ ty ∈ t.types, ty.Allocated store ∧ ty.WellSorted store
  lambdas : ∀ l ∈ p.lambdas, l.InStore store

/-- Put every pending item under other paths. -/
private def Pending.relabel (f : List ExprStep → List ExprStep) (p : Pending) : Pending :=
  ⟨p.calls.map fun c => { c with path := f c.path },
    p.types.map fun t => { t with path := f t.path },
    p.lambdas.map fun l => { l with path := f l.path }⟩

private theorem Pending.under_eq (step : ExprStep) (p : Pending) :
    p.under step = p.relabel (step :: ·) := rfl

private theorem Pending.nextBranch_eq (p : Pending) :
    p.nextBranch = p.relabel nextBranchPath := rfl

private theorem calls_append (p q : Pending) : (p ++ q).calls = p.calls ++ q.calls := rfl
private theorem types_append (p q : Pending) : (p ++ q).types = p.types ++ q.types := rfl
private theorem lambdas_append (p q : Pending) :
    (p ++ q).lambdas = p.lambdas ++ q.lambdas := rfl

private theorem relabel_modes (f : List ExprStep → List ExprStep) (p : Pending)
    (v : Valuation) :
    (p.relabel f).lambdas.map (·.mode.realize v) = p.lambdas.map (·.mode.realize v) := by
  simp [Pending.relabel, Function.comp_def]

private theorem relabel_calls_length (f : List ExprStep → List ExprStep) (p : Pending) :
    (p.relabel f).calls.length = p.calls.length := by
  simp [Pending.relabel]

private theorem relabel_lambdas_length (f : List ExprStep → List ExprStep) (p : Pending) :
    (p.relabel f).lambdas.length = p.lambdas.length := by
  simp [Pending.relabel]

private theorem PendingGood.empty {sig : Signature} {store : MStore} :
    PendingGood sig store .empty :=
  ⟨by simp [Pending.empty], by simp [Pending.empty], by simp [Pending.empty]⟩

private theorem PendingGood.append {sig : Signature} {store : MStore} {p q : Pending}
    (a : PendingGood sig store p) (b : PendingGood sig store q) :
    PendingGood sig store (p ++ q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [calls_append]
    exact fun c h => (List.mem_append.mp h).elim (a.calls c) (b.calls c)
  · rw [types_append]
    exact fun c h => (List.mem_append.mp h).elim (a.types c) (b.types c)
  · rw [lambdas_append]
    exact fun c h => (List.mem_append.mp h).elim (a.lambdas c) (b.lambdas c)

private theorem PendingGood.relabel {sig : Signature} {store : MStore} {p : Pending}
    (good : PendingGood sig store p) (f : List ExprStep → List ExprStep) :
    PendingGood sig store (p.relabel f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c h
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, s⟩ := good.calls old mem
    exact ⟨⟨i.mode, i.effect, i.argumentTy, i.locals, i.eff, i.lendable, i.localsDb⟩,
      ⟨s.argument, s.via⟩⟩
  · intro t h
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp h
    exact good.types old mem
  · intro l h
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp h
    have i := good.lambdas old mem
    exact ⟨i.mode, i.paramTy, i.written⟩

private theorem PendingGood.later {sig : Signature} {store store' : MStore} {p : Pending}
    (good : PendingGood sig store p) (later : Later k store store') :
    PendingGood sig store' p := by
  refine ⟨?_, fun t h ty m => ty_later later (good.types t h ty m), ?_⟩
  · intro c h
    obtain ⟨i, s⟩ := good.calls c h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, i.lendable, i.localsDb⟩, ⟨?_, ?_⟩⟩
    · obtain ⟨a, s', w⟩ := i.mode
      have := mode_later later ⟨a, s'⟩
      exact ⟨this.1, this.2, w⟩
    · obtain ⟨a, s', w⟩ := i.effect
      have := eff_later later ⟨a, s'⟩
      exact ⟨this.1, this.2, w⟩
    · exact ty_later later i.argumentTy
    · exact fun ty m => ty_later later (i.locals ty m)
    · exact eff_later later i.eff
    · exact fun d v m => s.argument d v (later.models v m)
    · exact fun via d v m => s.via via d v (later.models v m)
  · intro l h
    have i := good.lambdas l h
    exact ⟨mode_later later i.mode, ty_later later i.paramTy, i.written⟩

private theorem ok_empty {sig : Signature} {v : Valuation} {notes : List Note} :
    Pending.Ok sig v .empty notes ↔ notes = [] := by
  constructor
  · intro h
    have := h.calls
    simpa [CallsOk, Pending.empty] using this
  · rintro rfl
    exact ⟨List.Forall₂.nil, by simp [Pending.empty], by simp [Pending.empty]⟩

private theorem forall₂_append_split {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α}
    {u : List β} (h : List.Forall₂ R (l₁ ++ l₂) u) :
    ∃ u₁ u₂, u = u₁ ++ u₂ ∧ List.Forall₂ R l₁ u₁ ∧ List.Forall₂ R l₂ u₂ := by
  induction l₁ generalizing u with
  | nil => exact ⟨[], u, rfl, .nil, h⟩
  | cons a l₁ ih =>
      cases h with
      | cons hab rest =>
          obtain ⟨u₁, u₂, rfl, one, two⟩ := ih rest
          exact ⟨_ :: u₁, u₂, rfl, .cons hab one, two⟩

private theorem ok_append {sig : Signature} {v : Valuation} {p q : Pending}
    {notes : List Note} :
    Pending.Ok sig v (p ++ q) notes ↔
      ∃ first second, notes = first ++ second ∧ first.length = p.calls.length ∧
        Pending.Ok sig v p first ∧ Pending.Ok sig v q second := by
  constructor
  · intro ok
    have calls := ok.calls
    rw [calls_append] at calls
    obtain ⟨first, second, rfl, one, two⟩ := forall₂_append_split calls
    have types := ok.types
    have lambdas := ok.lambdas
    rw [types_append] at types
    rw [lambdas_append] at lambdas
    exact ⟨first, second, rfl, one.length_eq.symm,
      ⟨one, fun t h => types t (List.mem_append_left _ h),
        fun l h => lambdas l (List.mem_append_left _ h)⟩,
      ⟨two, fun t h => types t (List.mem_append_right _ h),
        fun l h => lambdas l (List.mem_append_right _ h)⟩⟩
  · rintro ⟨first, second, rfl, _, one, two⟩
    refine ⟨List.rel_append one.calls two.calls, ?_, ?_⟩
    · rw [types_append]
      exact fun t h => (List.mem_append.mp h).elim (one.types t) (two.types t)
    · rw [lambdas_append]
      exact fun t h => (List.mem_append.mp h).elim (one.lambdas t) (two.lambdas t)

private theorem ok_relabel {sig : Signature} {v : Valuation} {p : Pending}
    {notes : List Note} (f : List ExprStep → List ExprStep) :
    Pending.Ok sig v (p.relabel f) notes ↔ Pending.Ok sig v p notes := by
  have calls : CallsOk sig v (p.relabel f).calls notes ↔ CallsOk sig v p.calls notes := by
    unfold CallsOk Pending.relabel
    rw [List.forall₂_map_left_iff]
    rfl
  constructor
  · intro ok
    refine ⟨calls.mp ok.calls, fun t h => ?_, fun l h => ?_⟩
    · exact ok.types { t with path := f t.path } (List.mem_map.mpr ⟨t, h, rfl⟩)
    · exact ok.lambdas { l with path := f l.path } (List.mem_map.mpr ⟨l, h, rfl⟩)
  · intro ok
    refine ⟨calls.mpr ok.calls, fun t h => ?_, fun l h => ?_⟩
    · obtain ⟨old, mem, rfl⟩ := List.mem_map.mp h
      exact ok.types old mem
    · obtain ⟨old, mem, rfl⟩ := List.mem_map.mp h
      exact ok.lambdas old mem

private theorem checks_append {p q : Pending} {v : Valuation} {first second : List Note}
    (length : first.length = p.calls.length) :
    (p ++ q).checks v (first ++ second) = p.checks v first ++ q.checks v second := by
  show Checks.mk _ _ _ = Checks.mk _ _ _
  simp only [Pending.checks, calls_append, types_append, lambdas_append, List.map_append]
  rw [List.zip_append (by simpa using length.symm)]

private theorem checks_relabel (f : List ExprStep → List ExprStep) (p : Pending) (v : Valuation)
    (notes : List Note) : (p.relabel f).checks v notes = p.checks v notes := by
  simp only [Pending.checks, Pending.relabel, List.map_map]
  rfl

/-- The notes of two parts, one after the other. -/
private theorem split_notes {p q : Pending} {notes : List Note}
    (length : notes.length = (p ++ q).calls.length) :
    ∃ first second, notes = first ++ second ∧ first.length = p.calls.length ∧
      second.length = q.calls.length := by
  rw [calls_append, List.length_append] at length
  exact ⟨notes.take p.calls.length, notes.drop p.calls.length, (List.take_append_drop _ _).symm,
    by simp [length], by simp [length]⟩

private theorem call_agree {sig : Signature} {store : MStore} {call : PendingCall}
    (good : call.InStore sig store) {a b : Valuation} (agree : Agree store.length a b) :
    call.realize b = call.realize a := by
  have locals : call.locals.map (·.map (·.realize b)) =
      call.locals.map (·.map (·.realize a)) := by
    apply List.map_congr_left
    intro o h
    cases o with
    | none => rfl
    | some ty => exact congrArg some (ty_agree (good.locals ty h).1 agree)
  unfold PendingCall.realize
  rw [locals, ← Mode.realize_congr good.mode.1 agree, eff_agree good.effect.1 agree,
    ty_agree good.argumentTy.1 agree, eff_agree good.eff.1 agree]

/-- Valuations that agree on the store agree on what is pending. -/
private theorem ok_agree {sig : Signature} {store : MStore} {p : Pending}
    (good : PendingGood sig store p) {a b : Valuation} (agree : Agree store.length a b)
    {notes : List Note} (ok : Pending.Ok sig a p notes) : Pending.Ok sig b p notes := by
  refine ⟨?_, ?_, ?_⟩
  · have each : ∀ (list : List PendingCall) (notes : List Note),
        CallsOk sig a list notes → (∀ c ∈ list, c.InStore sig store) →
        CallsOk sig b list notes := by
      intro list notes calls
      unfold CallsOk at calls ⊢
      induction calls with
      | nil => exact fun _ => .nil
      | cons h _ ih =>
          intro inStore
          refine .cons ?_ (ih fun c m => inStore c (List.mem_cons_of_mem _ m))
          rw [call_agree (inStore _ List.mem_cons_self) agree]
          exact h
    exact each _ _ ok.calls fun c h => (good.calls c h).1
  · intro t h ty m
    rw [ty_agree (good.types t h ty m).1 agree]
    exact ok.types t h ty m
  · intro l h
    have i := good.lambdas l h
    have := ok.lambdas l h
    unfold PendingLambda.Ok at this ⊢
    rw [← Mode.realize_congr i.mode.1 agree, ty_agree i.paramTy.1 agree]
    exact this

private theorem modes_agree {sig : Signature} {store : MStore} {p : Pending}
    (good : PendingGood sig store p) {a b : Valuation} (agree : Agree store.length a b) :
    p.lambdas.map (·.mode.realize b) = p.lambdas.map (·.mode.realize a) :=
  List.map_congr_left fun l h => (Mode.realize_congr (good.lambdas l h).mode.1 agree).symm

/-! ### Annotations and counts -/

private def AnnsGood (store : MStore) (anns : List InfTy) : Prop :=
  ∀ ann ∈ anns, ann.Allocated store ∧ ann.WellSorted store

private theorem AnnsGood.later {store store' : MStore} {anns : List InfTy}
    (good : AnnsGood store anns) (later : Later k store store') : AnnsGood store' anns :=
  fun a h => ty_later later (good a h)

private theorem annsGood_append {store : MStore} {a b : List InfTy} :
    AnnsGood store (a ++ b) ↔ AnnsGood store a ∧ AnnsGood store b := by
  constructor
  · exact fun h => ⟨fun x m => h x (List.mem_append_left _ m),
      fun x m => h x (List.mem_append_right _ m)⟩
  · exact fun h x m => (List.mem_append.mp m).elim (h.1 x) (h.2 x)

private theorem annsGood_cons {store : MStore} {a : InfTy} {b : List InfTy} :
    AnnsGood store (a :: b) ↔
      (a.Allocated store ∧ a.WellSorted store) ∧ AnnsGood store b := by
  simp only [AnnsGood, List.forall_mem_cons]

private theorem expr_agree {store : MStore} {e : Expr InfTy} (good : AnnsGood store e.anns)
    {a b : Valuation} (agree : Agree store.length a b) : e.realize b = e.realize a :=
  (Expr.realize_congr (fun ann h id m => (good ann h).1 id m) agree).symm

private theorem counts_mapAnn {A B : Type} (f : A → B) (e : Expr A) :
    (e.mapAnn f).callCount = e.callCount ∧ (e.mapAnn f).lambdaCount = e.lambdaCount := by
  induction e using Expr.induction with
  | lit | primOp | ctor | var | versioned => exact ⟨rfl, rfl⟩
  | lambda _ _ _ ih => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, ih]
  | app function argument passing via ihf iha _ =>
      cases via <;> simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, ihf, iha]
  | letIn _ _ _ ihr ihb => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, ihr, ihb]
  | fix _ _ ih => simpa [Expr.mapAnn, Expr.callCount, Expr.lambdaCount] using ih
  | «match» scrutinee branches ihs ihb =>
      have each : Expr.callCountBranches (Expr.mapAnnBranches f branches) =
            Expr.callCountBranches branches ∧
          Expr.lambdaCountBranches (Expr.mapAnnBranches f branches) =
            Expr.lambdaCountBranches branches := by
        clear ihs
        induction branches with
        | nil => exact ⟨rfl, rfl⟩
        | cons head rest ih =>
            obtain ⟨pattern, body⟩ := head
            have h := ihb (pattern, body) List.mem_cons_self
            have r := ih fun b m => ihb b (List.mem_cons_of_mem _ m)
            simp only [Expr.mapAnnBranches, Expr.callCountBranches, Expr.lambdaCountBranches]
            simp only at h
            omega
      simp only [Expr.mapAnn, Expr.callCount, Expr.lambdaCount]
      rw [each.1, each.2, ihs.1, ihs.2]
      exact ⟨rfl, rfl⟩

private theorem callCount_realize (e : Expr InfTy) (v : Valuation) :
    (e.realize v).callCount = e.callCount := (counts_mapAnn _ e).1

private theorem lambdaCount_realize (e : Expr InfTy) (v : Valuation) :
    (e.realize v).lambdaCount = e.lambdaCount := (counts_mapAnn _ e).2

/-! ## Assembling a run -/

private theorem mk_post {sig : Signature} {k : Nat} {ctx : Ctx Nat} {locals : Nat}
    {eff : InfEff} {src : Source} {store : MStore} {result : Inferred}
    (later : Later k store result.store) (ty : TyG k result.store result.ty)
    (anns : AnnsGood result.store result.elaboration.anns)
    (pending : PendingGood sig result.store result.pending)
    (callCount : result.pending.calls.length = result.elaboration.callCount)
    (lambdaCount : result.pending.lambdas.length = result.elaboration.lambdaCount)
    (sound : ∀ valuation, result.store.Models valuation → ∀ notes,
      (ctx.realize valuation).ModesOk sig → result.pending.Ok sig valuation notes →
        Elaborates sig k (ctx.realize valuation) locals (eff.realize valuation) src
          (result.realize valuation notes) (result.ty.realize valuation))
    (loose : ∀ valuation, result.store.Models valuation → ∀ notes,
      notes.length = result.pending.calls.length →
        LooseTyping sig k (ctx.realize valuation) locals (eff.realize valuation) src
          (result.realize valuation notes) (result.pending.checks valuation notes)
          (result.ty.realize valuation))
    (principal : ∀ valuation, store.Models valuation → (ctx.realize valuation).ModesOk sig →
      ∀ elaboration ty,
        Typing sig k (ctx.realize valuation) locals (eff.realize valuation) src elaboration ty →
        ∃ extended notes, result.store.Models extended ∧
          Agree store.length valuation extended ∧ result.pending.Ok sig extended notes ∧
          result.realize extended notes = elaboration ∧ result.ty.realize extended = ty) :
    InferPost sig k ctx locals eff src store result where
  safe := later.safe
  grows := later.grows
  levels := later.levels
  sorts := later.sorts
  tyWF := ty.wf
  tyAllocated := ty.allocated
  tyLevels := ty.levels
  tySorted := ty.sorted
  annsAllocated a h := (anns a h).1
  annsSorted a h := (anns a h).2
  callsInStore c h := (pending.calls c h).1
  callsSettled c h := (pending.calls c h).2
  typesInStore := pending.types
  lambdasInStore := pending.lambdas
  callCount := callCount
  lambdaCount := lambdaCount
  anchored := later.anchored
  sound v m := ⟨later.models v m, sound v m⟩
  loose := loose
  principal := principal

private theorem InferPost.later' {sig : Signature} {src : Source} {result : Inferred}
    (post : InferPost sig k ctx locals eff src store result) : Later k store result.store :=
  ⟨post.safe, post.grows, post.levels, post.sorts, fun v m => (post.sound v m).1,
    post.anchored⟩

private theorem InferPost.tyG {sig : Signature} {src : Source} {result : Inferred}
    (post : InferPost sig k ctx locals eff src store result) : TyG k result.store result.ty :=
  ⟨post.tyWF, post.tyAllocated, post.tyLevels, post.tySorted⟩

private theorem InferPost.annsG {sig : Signature} {src : Source} {result : Inferred}
    (post : InferPost sig k ctx locals eff src store result) :
    AnnsGood result.store result.elaboration.anns :=
  fun a h => ⟨post.annsAllocated a h, post.annsSorted a h⟩

private theorem InferPost.pendingG {sig : Signature} {src : Source} {result : Inferred}
    (post : InferPost sig k ctx locals eff src store result) :
    PendingGood sig result.store result.pending :=
  ⟨fun c h => ⟨post.callsInStore c h, post.callsSettled c h⟩, post.typesInStore,
    post.lambdasInStore⟩

private theorem spec_ok {sig : Signature} {src : Source} {result : Inferred}
    (run : inferAt sig k ctx locals eff src store = .ok result)
    (post : InferPost sig k ctx locals eff src store result) :
    InferSpec sig k ctx locals eff src store := by
  unfold InferSpec; rw [run]; exact post

private theorem spec_error {sig : Signature} {src : Source} {error : InferError}
    (run : inferAt sig k ctx locals eff src store = .error error)
    (fails : InferFails sig k ctx locals eff src store error) :
    InferSpec sig k ctx locals eff src store := by
  unfold InferSpec; rw [run]; exact fails

/-- A specification, as the two outcomes. -/
private theorem spec_cases {sig : Signature} {src : Source}
    (spec : InferSpec sig k ctx locals eff src store) :
    (∃ result, inferAt sig k ctx locals eff src store = .ok result ∧
      InferPost sig k ctx locals eff src store result) ∨
    (∃ error, inferAt sig k ctx locals eff src store = .error error ∧
      InferFails sig k ctx locals eff src store error) := by
  unfold InferSpec at spec
  cases run : inferAt sig k ctx locals eff src store with
  | ok result => rw [run] at spec; exact .inl ⟨result, rfl, spec⟩
  | error error => rw [run] at spec; exact .inr ⟨error, rfl, spec⟩

/-! ## Leaves -/

private theorem lit_spec {sig : Signature} {literal : PrimLit}
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.lit literal) store := by
  have run : inferAt sig k ctx locals eff (.lit literal) store =
      .ok ⟨literal.ty, .lit literal, store, .node literal.ty [], .empty⟩ := by
    rw [inferAt]; rfl
  have real : ∀ v : Valuation, (literal.ty : InfTy).realize v = literal.ty :=
    fun v => PrimLit.ty_bind literal _ _ _
  refine spec_ok run (mk_post (Later.refl pre.safe) (tyG_prim literal)
    (by simp [AnnsGood, Expr.anns]) PendingGood.empty (by simp [Pending.empty, Expr.callCount])
    (by simp [Pending.empty, Expr.lambdaCount]) ?_ ?_ ?_)
  · intro v _ notes _ _
    show Elaborates sig k (ctx.realize v) locals (eff.realize v) (.lit literal)
      (.lit literal) ((literal.ty : InfTy).realize v)
    rw [real]
    exact .lit
  · intro v _ notes length
    obtain rfl : notes = [] := List.eq_nil_of_length_eq_zero length
    show LooseTyping sig k (ctx.realize v) locals (eff.realize v) (.lit literal)
      (.lit literal) .empty ((literal.ty : InfTy).realize v)
    rw [real]
    exact .lit
  · intro v models _ elaboration ty typing
    cases typing with
    | lit => exact ⟨v, [], models, fun _ _ => rfl, ok_empty.mpr rfl, rfl, real v⟩

/-- A leaf whose type is an instance of a scheme. -/
private theorem leaf_spec {sig : Signature} {src : Source} (pre : InferPre k ctx locals eff store)
    (scheme : Scheme Nat) (wf : scheme.WF k) (allocated : scheme.body.Allocated store)
    (levels : scheme.body.LevelBounded store k) (sorted : scheme.body.WellSorted store)
    (leaf : Expr InfTy)
    (run : ∀ ty args store', store.instantiate k scheme = (ty, args, store') →
      inferAt sig k ctx locals eff src store =
        .ok ⟨ty, leaf, store', .node ty [], .instance args⟩)
    (anns : leaf.anns = []) (calls : leaf.callCount = 0) (lambdas : leaf.lambdaCount = 0)
    (fill : ∀ (v : Valuation) notes modes, (leaf.realize v).fill notes modes = leaf.realize v)
    (rule : ∀ v ty, store.Models v → (scheme.realize v).InstanceIn sig k ty →
      Elaborates sig k (ctx.realize v) locals (eff.realize v) src (leaf.realize v) ty)
    (looseRule : ∀ v args ty, store.Models v → (scheme.realize v).LooseInstance k args ty →
      LooseTyping sig k (ctx.realize v) locals (eff.realize v) src (leaf.realize v)
        ⟨[], [(.instantiation, args)], []⟩ ty)
    (inv : ∀ v e ty, store.Models v →
      Typing sig k (ctx.realize v) locals (eff.realize v) src e ty →
        e = leaf.realize v ∧ (scheme.realize v).InstanceIn sig k ty) :
    InferSpec sig k ctx locals eff src store := by
  rcases h : store.instantiate k scheme with ⟨ty, args, store'⟩
  have inst := MStore.instantiate_spec pre.safe wf allocated sorted h
  obtain ⟨entries, eq, new⟩ := inst.extended
  have later : Later k store store' := eq ▸ Later.append pre.safe new
  have good : PendingGood sig store' (.instance args) := by
    refine ⟨by simp [Pending.instance], fun t m ty' m' => ?_, by simp [Pending.instance]⟩
    simp only [Pending.instance, List.mem_singleton] at m
    subst m
    have := inst.argsSpec ty' m'
    exact ⟨this.2.1, this.2.2.2⟩
  refine spec_ok (run ty args store' h) (mk_post later
    ⟨inst.tyWF, inst.tyAllocated, inst.tyLevels levels, inst.tySorted⟩
    (by simp [AnnsGood, anns]) good (by simp [Pending.instance, calls])
    (by simp [Pending.instance, lambdas]) ?_ ?_ ?_)
  · intro v models notes _ ok
    obtain ⟨old, effects, modes, effectsLength, modesLength, argsWF, effectsWF, modesWF, eqTy⟩ :=
      inst.sound v models
    have types := ok.types ⟨[], .instantiation, args⟩ (by simp [Pending.instance])
    show Elaborates sig k (ctx.realize v) locals (eff.realize v) src
      ((leaf.realize v).fill notes []) (ty.realize v)
    rw [fill]
    refine rule v _ old ⟨args.map (·.realize v), effects, modes, ?_, effectsLength, modesLength,
      ?_, effectsWF, modesWF, eqTy.symm⟩
    · simpa [Scheme.realize, Scheme.bind] using inst.argsLength
    · intro a m
      obtain ⟨orig, mem, rfl⟩ := List.mem_map.mp m
      have := types orig mem
      exact ⟨argsWF _ m, this.2 (by simp), this.1⟩
  · intro v models notes length
    obtain rfl : notes = [] := List.eq_nil_of_length_eq_zero length
    obtain ⟨old, effects, modes, effectsLength, modesLength, argsWF, effectsWF, modesWF, eqTy⟩ :=
      inst.sound v models
    show LooseTyping sig k (ctx.realize v) locals (eff.realize v) src
      ((leaf.realize v).fill [] []) ⟨[], [(.instantiation, args.map (·.realize v))], []⟩
      (ty.realize v)
    rw [fill]
    refine looseRule v _ _ old ⟨effects, modes, ?_, effectsLength, modesLength,
      argsWF, effectsWF, modesWF, eqTy.symm⟩
    simpa [Scheme.realize, Scheme.bind] using inst.argsLength
  · intro v models _ e t typing
    obtain ⟨rfl, argsSem, effects, modes, length, effectsLength, modesLength, argsOk, effectsWF,
      modesWF, rfl⟩ := inv v e t models typing
    obtain ⟨v', models', agree, argsEq, tyEq⟩ := inst.principal v models argsSem effects modes
      (by simpa [Scheme.realize, Scheme.bind] using length)
      (by simpa [Scheme.realize, Scheme.bind] using effectsLength)
      (by simpa [Scheme.realize, Scheme.bind] using modesLength)
      (fun a m => (argsOk a m).1) effectsWF modesWF
    refine ⟨v', [], models', agree, ⟨List.Forall₂.nil, ?_, by simp [Pending.instance]⟩, ?_, tyEq⟩
    · intro t m a am
      simp only [Pending.instance, List.mem_singleton] at m
      subst m
      have mem : a.realize v' ∈ argsSem := argsEq ▸ List.mem_map_of_mem am
      have := argsOk _ mem
      exact ⟨this.2.2, fun _ => this.2.1⟩
    · show (leaf.realize v').fill [] [] = leaf.realize v
      rw [fill]
      exact expr_agree (store := store) (by simp [AnnsGood, anns]) agree

/-- A lifted type has no metavariables, in any position. -/
private theorem lift_positions (ty : SemTy) :
    (ty.lift : InfTy).typeVars = [] ∧ (ty.lift : InfTy).effectVars = [] ∧
      (ty.lift : InfTy).modeVars = [] := by
  have none : ∀ (id : Nat) (w : InfTy) (e : InfEff) (m : InfMode),
      id ∈ ((ty.lift : InfTy).bind .var .var .var).vars → False := by
    intro id _ _ _ h
    rw [Ty.bind_var, Ty.vars_lift] at h
    simp at h
  refine ⟨?_, ?_, ?_⟩ <;> refine List.eq_nil_iff_forall_not_mem.mpr fun id h => ?_
  · exact none id (.prim .unit) .pure .borrow
      (Ty.mem_vars_bind.mpr (.inl ⟨id, h, by simp [Ty.vars]⟩))
  · exact none id (.prim .unit) .pure .borrow
      (Ty.mem_vars_bind.mpr (.inr (.inl ⟨id, h, by simp [Eff.vars]⟩)))
  · exact none id (.prim .unit) .pure .borrow
      (Ty.mem_vars_bind.mpr (.inr (.inr ⟨id, h, by simp [Mode.vars]⟩)))

/-- A signature's scheme, as inference instantiates it. -/
private theorem lift_wf {scheme : Scheme Empty} (wf : scheme.WF 0) :
    (scheme.lift : Scheme Nat).WF k ∧
      ∀ store : MStore, (scheme.lift : Scheme Nat).body.Allocated store ∧
        (scheme.lift : Scheme Nat).body.LevelBounded store k ∧
        (scheme.lift : Scheme Nat).body.WellSorted store := by
  have vars : (scheme.lift : Scheme Nat).body.vars = [] := Ty.vars_lift _
  have positions := lift_positions scheme.body
  constructor
  · exact Ty.Scoped.mono ((Ty.scoped_lift).2 wf) (Nat.zero_le _) (le_refl _) (le_refl _)
      (le_refl _)
  · intro store
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro id h
    · rw [vars] at h; simp at h
    · rw [vars] at h; simp at h
    · change id ∈ (scheme.body.lift : InfTy).typeVars at h
      rw [positions.1] at h; simp at h
    · change id ∈ (scheme.body.lift : InfTy).effectVars at h
      rw [positions.2.1] at h; simp at h
    · change id ∈ (scheme.body.lift : InfTy).modeVars at h
      rw [positions.2.2] at h; simp at h

private theorem primOp_spec {sig : Signature} {op : PrimOp}
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.primOp op) store := by
  cases found : op.scheme sig with
  | none =>
      obtain ⟨reason, run⟩ : ∃ reason, inferAt sig k ctx locals eff (.primOp op) store =
          .error (.here reason) := by
        unfold inferAt; rw [found]; exact ⟨_, rfl⟩
      refine spec_error run (.of_none fun v _ _ e t typing => ?_)
      cases typing with
      | primOp h _ => rw [found] at h; cases h
  | some scheme =>
      obtain ⟨wf, ok⟩ := lift_wf (k := k) (PrimOp.scheme_ok found).1
      obtain ⟨al, lv, so⟩ := ok store
      refine leaf_spec pre scheme.lift wf al lv so (.primOp op) ?_ (by simp [Expr.anns])
        (by simp [Expr.callCount]) (by simp [Expr.lambdaCount])
        (fun _ _ _ => by simp [Expr.realize, Expr.mapAnn, Expr.fill]) ?_ ?_ ?_
      · intro ty args store' h
        unfold inferAt; rw [found]
        simp only [Option.getDM, pure_bind, h]
        rfl
      · intro v ty _ inst
        rw [Scheme.realize_lift] at inst
        exact .primOp found inst
      · intro v args ty _ inst
        rw [Scheme.realize_lift] at inst
        exact .primOp found inst
      · intro v e t _ typing
        cases typing with
        | primOp h inst =>
            rw [found] at h
            cases h
            exact ⟨rfl, by rw [Scheme.realize_lift]; exact inst⟩

private theorem ctor_spec {sig : Signature} {ref : CtorRef}
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.ctor ref) store := by
  cases found : sig.ctorScheme ref with
  | none =>
      have run : inferAt sig k ctx locals eff (.ctor ref) store =
          .error (.here .unknownCtor) := by
        unfold inferAt; rw [found]; rfl
      refine spec_error run (.of_none fun v _ _ e t typing => ?_)
      cases typing with
      | ctor h _ => rw [found] at h; cases h
  | some scheme =>
      obtain ⟨wf, ok⟩ := lift_wf (k := k) (Signature.ctorScheme_ok found).1
      obtain ⟨al, lv, so⟩ := ok store
      refine leaf_spec pre scheme.lift wf al lv so (.ctor ref) ?_ (by simp [Expr.anns])
        (by simp [Expr.callCount]) (by simp [Expr.lambdaCount])
        (fun _ _ _ => by simp [Expr.realize, Expr.mapAnn, Expr.fill]) ?_ ?_ ?_
      · intro ty args store' h
        unfold inferAt; rw [found]
        simp only [Option.getDM, pure_bind, h]
        rfl
      · intro v ty _ inst
        rw [Scheme.realize_lift] at inst
        exact .ctor found inst
      · intro v args ty _ inst
        rw [Scheme.realize_lift] at inst
        exact .ctor found inst
      · intro v e t _ typing
        cases typing with
        | ctor h inst =>
            rw [found] at h
            cases h
            exact ⟨rfl, by rw [Scheme.realize_lift]; exact inst⟩

private theorem var_spec {sig : Signature} {index : Nat}
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.var index) store := by
  cases found : ctx[index]? with
  | none =>
      have run : inferAt sig k ctx locals eff (.var index) store =
          .error (.here .unboundVar) := by
        unfold inferAt; rw [found]; rfl
      refine spec_error run (.of_none fun v _ _ e t typing => ?_)
      cases typing with
      | var h _ => rw [Ctx.realize_getElem?, found] at h; cases h
  | some scheme =>
      have mem := List.mem_of_getElem? found
      refine leaf_spec pre scheme (pre.ctxWF _ mem) (pre.ctxAllocated _ mem)
        (pre.ctxLevels _ mem) (pre.ctxSorted _ mem) (.var index) ?_ (by simp [Expr.anns])
        (by simp [Expr.callCount]) (by simp [Expr.lambdaCount])
        (fun _ _ _ => by simp [Expr.realize, Expr.mapAnn, Expr.fill]) ?_ ?_ ?_
      · intro ty args store' h
        unfold inferAt; rw [found]
        simp only [Option.getDM, pure_bind, h]
        rfl
      · intro v ty _ inst
        exact .var (by rw [Ctx.realize_getElem?, found]; rfl) inst
      · intro v args ty _ inst
        exact .var (by rw [Ctx.realize_getElem?, found]; rfl) inst
      · intro v e t _ typing
        cases typing with
        | var h inst =>
            rw [Ctx.realize_getElem?, found] at h
            cases h
            exact ⟨rfl, inst⟩

private theorem versioned_spec {sig : Signature} {value : Versioned}
    (run : inferAt sig k ctx locals eff (.versioned value) store =
      .error (.here .elaborationOnly)) :
    InferSpec sig k ctx locals eff (.versioned value) store := by
  refine spec_error run (.of_none fun v _ _ e t typing => ?_)
  cases typing

/-! ## Lambdas -/

private theorem affinity_realize {sig : Signature} {ty : InfTy} {b : Bool}
    (h : InfTy.affinity sig ty = some b) (v : Valuation) :
    (ty.realize v).Affine sig ↔ b = true := by
  induction ty using InfTy.affinity.induct with
  | case1 => simp [InfTy.affinity] at h
  | case2 f a ih =>
      simp only [InfTy.affinity] at h
      exact ih h
  | case3 id =>
      simp only [InfTy.affinity, Option.some.injEq] at h
      subst h
      change (Ty.con id : SemTy).Affine sig ↔ _
      simp [Ty.Affine, Ty.head?]
  | case4 ty hv happ hcon =>
      have : InfTy.affinity sig ty = some false := by
        cases ty with
        | var x => exact absurd rfl (hv x)
        | app f a => exact absurd rfl (happ f a)
        | con x => exact absurd rfl (hcon x)
        | _ => rfl
      rw [this] at h
      cases h
      refine iff_of_false ?_ (by simp)
      cases ty with
      | var x => exact absurd rfl (hv x)
      | app f a => exact absurd rfl (happ f a)
      | con x => exact absurd rfl (hcon x)
      | prim _ | bvar _ | rigid _ => intro a; exact absurd a (by
          show ¬ (Ty.head? _).map sig.isAffine = some true
          simp [Ty.realize, Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.head?])
      | arrow _ _ _ _ => intro a; exact absurd a (by
          show ¬ (Ty.head? _).map sig.isAffine = some true
          simp [Ty.realize, Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.head?])

/-- The mode of a lambda's arrow, as `inferAt` chooses it. -/
private def lambdaMode (sig : Signature) (k : Nat) (written : SemMode) (paramTy : InfTy)
    (s : MStore) : InfMode × MStore :=
  match written with
  | .borrow =>
      if InfTy.affinity sig (s.apply paramTy) = some false then (.borrow, s) else s.freshMode k
  | written => (written.lift, s)

private theorem lambdaMode_spec {sig : Signature} {written : SemMode} {paramTy : InfTy}
    {s : MStore} (safe : s.Safe) (wf : written.WF k) {mode : InfMode} {s' : MStore}
    (run : lambdaMode sig k written paramTy s = (mode, s')) :
    Later k s s' ∧ ModeG k s' mode ∧ (written = .borrow ∨ mode = written.lift) ∧
      ∀ v modeSem, s.Models v → modeSem.WF k →
        (modeSem = written ∨ (written = .borrow ∧ ∃ level, modeSem = .rigid level)) →
        (modeSem.IsBorrow ∨ (paramTy.realize v).Affine sig) →
        ∃ v', s'.Models v' ∧ Agree s.length v v' ∧ mode.realize v' = modeSem := by
  have lifted : written ≠ .borrow → Later k s s ∧ ModeG k s written.lift ∧
      (written = .borrow ∨ (written.lift : InfMode) = written.lift) ∧
      ∀ v modeSem, s.Models v → modeSem.WF k →
        (modeSem = written ∨ (written = .borrow ∧ ∃ level, modeSem = .rigid level)) →
        (modeSem.IsBorrow ∨ (paramTy.realize v).Affine sig) →
        ∃ v', s.Models v' ∧ Agree s.length v v' ∧ (written.lift : InfMode).realize v' = modeSem := by
    intro ne
    have real : ∀ v : Valuation, (written.lift : InfMode).realize v = written := by
      intro v
      cases written with
      | var x => exact x.elim
      | _ => rfl
    have vars : (written.lift : InfMode).vars = [] := by
      cases written with
      | var x => exact x.elim
      | _ => rfl
    refine ⟨Later.refl safe, ⟨?_, ?_, ?_, ?_⟩, .inr rfl, fun v modeSem models _ choice _ => ?_⟩
    · cases written with
      | var x => exact x.elim
      | _ => exact wf
    · intro id h; rw [vars] at h; simp at h
    · intro id h; rw [vars] at h; simp at h
    · intro id h; rw [vars] at h; simp at h
    · rcases choice with rfl | ⟨rfl, _⟩
      · exact ⟨v, models, fun _ _ => rfl, real v⟩
      · exact absurd rfl ne
  unfold lambdaMode at run
  cases written with
  | borrow =>
      dsimp only at run
      split at run
      · rename_i notAffine
        cases run
        refine ⟨Later.refl safe, modeG_borrow, .inl rfl, fun v modeSem models _ choice kind => ?_⟩
        refine ⟨v, models, fun _ _ => rfl, ?_⟩
        rcases kind with borrow | affine
        · cases modeSem <;> first | rfl | exact borrow.elim
        · have := (affinity_realize notAffine v).mp (by rwa [models.realize_apply])
          cases this
      · have h := MStore.freshMode_wf s k k
        rw [run] at h
        have eq := MStore.freshMode_eq s k
        rw [run] at eq
        obtain ⟨-, rfl⟩ := Prod.mk.inj eq
        refine ⟨Later.block safe 1 .mode, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, .inl rfl,
          fun v modeSem models modeWF _ _ => ?_⟩
        obtain ⟨v', models', agree, real⟩ := MStore.freshMode_principal safe models modeWF
        rw [run] at models' real
        exact ⟨v', models', agree, real⟩
  | own => cases run; exact lifted (by simp)
  | bvar i => cases run; exact lifted (by simp)
  | rigid l => cases run; exact lifted (by simp)
  | var x => exact x.elim

private theorem lambda_spec {sig : Signature} {param : Option Template} {written : SemMode}
    {body : Source}
    (bodySpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff body store)
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.lambda param written body) store := by
  have shape := paramTy_spec (k := k) (param := param) pre.safe
  cases hparam : paramTy k store param with
  | none =>
      rw [hparam] at shape
      have run : inferAt sig k ctx locals eff (.lambda param written body) store =
          .error (.here .illScopedAnnotation) := by
        unfold inferAt; rw [hparam]; rfl
      refine spec_error run (.of_none fun v _ _ e t typing => ?_)
      cases typing with
      | lambda paramWF _ _ _ _ _ matched _ => exact shape _ matched paramWF
  | some pair =>
  obtain ⟨p, store1⟩ := pair
  rw [hparam] at shape
  obtain ⟨⟨entries, eq1, new1⟩, pWF, pAlloc, pNew, pSorted, pMatches, pPrincipal⟩ := shape
  have later1 : Later k store store1 := eq1 ▸ Later.append pre.safe new1
  have pG : TyG k store1 p := by
    refine ⟨pWF, pAlloc, fun id h => ?_, pSorted⟩
    have al := pAlloc id h
    have ge := pNew id h
    subst eq1
    obtain ⟨i, rfl⟩ : ∃ i, id = store.length + i := ⟨id - store.length, by omega⟩
    have lt : i < entries.length := by
      rw [List.length_append] at al; omega
    have : (store ++ entries).levelOf (store.length + i) = k := by
      unfold MStore.levelOf
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem lt]
      exact (new1 _ (List.getElem_mem lt)).1
    omega
  by_cases writtenWF : written.WF k
  swap
  · have run : inferAt sig k ctx locals eff (.lambda param written body) store =
        .error (.here .illScopedAnnotation) := by
      unfold inferAt; rw [hparam]
      simp only [Option.getDM, pure_bind]
      rw [if_pos writtenWF]; rfl
    refine spec_error run (.of_none fun v _ _ e t typing => ?_)
    cases typing with
    | lambda _ _ _ modeWF choice _ _ _ =>
        rcases choice with rfl | ⟨rfl, _⟩
        · exact writtenWF modeWF
        · exact writtenWF trivial
  rcases hfresh : store1.freshEff k with ⟨bodyEff, store2⟩
  have effFacts := MStore.freshEff_wf store1 k k
  rw [hfresh] at effFacts
  have later2 : Later k store1 store2 := by
    have eq := MStore.freshEff_eq store1 k
    rw [hfresh] at eq
    obtain ⟨-, rfl⟩ := Prod.mk.inj eq
    exact Later.block later1.safe 1 .effect
  have effG2 : EffG k store2 bodyEff := ⟨effFacts.1, effFacts.2.1, effFacts.2.2.1, effFacts.2.2.2⟩
  have pG2 : TyG k store2 p := pG.later later2
  have pre2 : InferPre k (.mono p :: ctx) 1 bodyEff store2 :=
    (pre.later (later1.trans later2)).consTy pG2 (by omega) effG2
  have run : inferAt sig k ctx locals eff (.lambda param written body) store =
      ((inferAt sig k (.mono p :: ctx) 1 bodyEff body store2).mapError
        (.under .lambdaBody)) >>= fun r =>
      pure ⟨.arrow p (lambdaMode sig k written p r.store).1 bodyEff r.ty,
        .lambda (some p) written r.elaboration, (lambdaMode sig k written p r.store).2,
        .node (.arrow p (lambdaMode sig k written p r.store).1 bodyEff r.ty) [r.types],
        ⟨[], [], [⟨[], written, (lambdaMode sig k written p r.store).1, p⟩]⟩ ++
          r.pending.under .lambdaBody⟩ := by
    conv_lhs => unfold inferAt
    rw [hparam]
    simp only [Option.getDM, pure_bind]
    rw [if_neg (not_not_intro writtenWF), hfresh]
    rfl
  -- what a typing gives, run through the parameter and the body
  have chain : ∀ v, store.Models v → (ctx.realize v).ModesOk sig →
      ∀ sem bodyEffSem, sem.WF k → sem.ModesOk sig → bodyEffSem.WF k →
        Template.MatchesOpt param sem →
      ∃ v', store2.Models v' ∧ Agree store.length v v' ∧ p.realize v' = sem ∧
        bodyEff.realize v' = bodyEffSem ∧
        Ctx.realize (.mono p :: ctx) v' = .mono sem :: ctx.realize v ∧
        (Ctx.realize (.mono p :: ctx) v').ModesOk sig := by
    intro v models ok sem bodyEffSem semWF semOk effWF matched
    obtain ⟨v1, models1, agree1, real1⟩ := pPrincipal v sem models matched semWF
    obtain ⟨v2, models2, agree2, real2⟩ :=
      MStore.freshEff_principal later1.safe models1 effWF
    rw [hfresh] at models2 real2
    have agree : Agree store.length v v2 := agree_trans agree1 agree2 later1.grows
    have preal : p.realize v2 = sem := (ty_agree pAlloc agree2).trans real1
    have ctxReal : Ctx.realize (.mono p :: ctx) v2 = .mono sem :: ctx.realize v := by
      rw [Ctx.realize_cons, Scheme.realize_mono, preal, pre.ctx_agree agree]
    exact ⟨v2, models2, agree, preal, real2, ctxReal, ctxReal ▸ ctxOk_cons semOk ok⟩
  rcases spec_cases (bodySpec pre2) with ⟨r, bodyRun, post⟩ | ⟨error, bodyRun, fails⟩
  swap
  · have run' : inferAt sig k ctx locals eff (.lambda param written body) store =
        .error (error.under .lambdaBody) := by
      rw [run, bodyRun]; rfl
    refine spec_error run' ?_
    refine fun Det strict v models ok e t typing => ?_
    have none := fails Det fun h => (strict h).imp_left fun complete => by
      simp only [Expr.signaturesComplete] at complete
      tauto
    cases typing with
    | lambda semWF semOk effWF _ _ _ matched bodyTyping =>
        obtain ⟨v', models', _, _, effReal, ctxReal, ctxOk'⟩ :=
          chain v models ok _ _ semWF semOk effWF matched
        rw [← ctxReal, ← effReal] at bodyTyping
        exact none v' models' ctxOk' _ _ bodyTyping
  rcases hmode : lambdaMode sig k written p r.store with ⟨mode, store3⟩
  obtain ⟨later3, modeG, writtenEq, modePrincipal⟩ :=
    lambdaMode_spec post.safe writtenWF hmode
  have laterBody := post.later'
  have later23 : Later k store2 store3 := laterBody.trans later3
  have later : Later k store store3 := (later1.trans later2).trans later23
  have pG3 : TyG k store3 p := pG2.later later23
  have effG3 : EffG k store3 bodyEff := effG2.later later23
  have tyG3 : TyG k store3 r.ty := post.tyG.later later3
  have bodyGood := post.pendingG
  have bodyGood3 : PendingGood sig store3 r.pending := bodyGood.later later3
  have lambdaGood : PendingGood sig store3 ⟨[], [], [⟨[], written, mode, p⟩]⟩ := by
    refine ⟨by simp, by simp, fun l h => ?_⟩
    obtain rfl := List.mem_singleton.mp h
    exact ⟨⟨modeG.allocated, modeG.sorted⟩, ⟨pG3.allocated, pG3.sorted⟩, writtenEq⟩
  have anns : AnnsGood store3 (p :: r.elaboration.anns) :=
    annsGood_cons.mpr ⟨⟨pG3.allocated, pG3.sorted⟩, post.annsG.later later3⟩
  rw [bodyRun] at run
  change inferAt sig k ctx locals eff (.lambda param written body) store =
    .ok ⟨.arrow p (lambdaMode sig k written p r.store).1 bodyEff r.ty,
      .lambda (some p) written r.elaboration, (lambdaMode sig k written p r.store).2,
      .node (.arrow p (lambdaMode sig k written p r.store).1 bodyEff r.ty) [r.types],
      ⟨[], [], [⟨[], written, (lambdaMode sig k written p r.store).1, p⟩]⟩ ++
        r.pending.under .lambdaBody⟩ at run
  rw [hmode] at run
  have realize : ∀ (v : Valuation) notes,
      Inferred.realize ⟨.arrow p mode bodyEff r.ty, .lambda (some p) written r.elaboration,
        store3, .node (.arrow p mode bodyEff r.ty) [r.types],
        ⟨[], [], [⟨[], written, mode, p⟩]⟩ ++ r.pending.under .lambdaBody⟩ v notes =
      .lambda (some (p.realize v)) (mode.realize v) (r.realize v notes) := by
    intro v notes
    unfold Inferred.realize
    simp only [lambdas_append, List.map_cons,
      List.singleton_append, Pending.under_eq, relabel_modes]
    rfl
  refine spec_ok run (mk_post later
    (tyG_arrow.mpr ⟨pG3, modeG, effG3, tyG3⟩) (by simpa [Expr.anns] using anns)
    (lambdaGood.append (bodyGood3.relabel _))
    (by simp [calls_append, Pending.under_eq, relabel_calls_length, post.callCount,
      Expr.callCount])
    (by simp [lambdas_append, Pending.under_eq, relabel_lambdas_length, post.lambdaCount,
      Expr.lambdaCount]) ?_ ?_ ?_)
  · intro v models notes ok pendingOk
    dsimp only at models pendingOk ⊢
    obtain ⟨first, second, rfl, length, lambdaOk, bodyOk⟩ := ok_append.mp pendingOk
    obtain rfl : first = [] := List.eq_nil_of_length_eq_zero length
    have own := lambdaOk.lambdas _ (List.mem_singleton_self _)
    obtain ⟨choice, kind, paramOk⟩ := own
    dsimp only at choice kind paramOk
    have models3 := later3.models v models
    have bodyOk' : r.pending.Ok sig v second := (ok_relabel _).mp bodyOk
    have ctxOk' : (Ctx.realize (.mono p :: ctx) v).ModesOk sig := ctxOk_cons paramOk ok
    have typed := (post.sound v models3).2 second ctxOk' bodyOk'
    rw [realize, List.nil_append]
    exact TypingWith.lambda (pG3.realize_wf models) paramOk (effG3.realize_wf models)
      (modeG.realize_wf models) choice kind (pMatches v) typed
  · intro v models notes length
    dsimp only at models length ⊢
    obtain ⟨first, second, rfl, firstLength, secondLength⟩ := split_notes length
    rw [checks_append firstLength, Pending.under_eq, checks_relabel, ← Pending.under_eq]
    obtain rfl : first = [] := List.eq_nil_of_length_eq_zero firstLength
    rw [Pending.under_eq, relabel_calls_length] at secondLength
    rw [realize, List.nil_append]
    exact LooseTyping.lambda (pG3.realize_wf models) (effG3.realize_wf models)
      (modeG.realize_wf models) (pMatches v)
      (post.loose v (later3.models v models) second secondLength)
  · intro v models ok e t typing
    cases typing with
    | lambda semWF semOk effWF modeWF choice kind matched bodyTyping =>
        obtain ⟨v2, models2, agree2, preal, effReal, ctxReal, ctxOk'⟩ :=
          chain v models ok _ _ semWF semOk effWF matched
        obtain ⟨v3, notes, models3, agree3, bodyOk, elabEq, tyEq⟩ :=
          post.principal v2 models2 ctxOk' _ _ (by rw [ctxReal, effReal]; exact bodyTyping)
        have preal3 := (ty_agree pG2.allocated agree3).trans preal
        obtain ⟨v4, models4, agree4, modeReal⟩ :=
          modePrincipal v3 _ models3 modeWF choice (by rw [preal3]; exact kind)
        have bodyOk4 := ok_agree bodyGood agree4 bodyOk
        have preal4 := (ty_agree (pG2.later laterBody (le_refl k)).allocated agree4).trans preal3
        have effReal4 := (eff_agree (effG2.later laterBody (le_refl k)).allocated agree4).trans
          ((eff_agree effG2.allocated agree3).trans effReal)
        have tyReal4 := (ty_agree post.tyAllocated agree4).trans tyEq
        refine ⟨v4, notes, models4, ?_, ?_, ?_, ?_⟩
        · exact agree_trans (agree_trans agree2 agree3 (later1.trans later2).grows) agree4
            (later1.trans (later2.trans laterBody)).grows
        · refine ok_append.mpr ⟨[], notes, rfl, rfl,
            ⟨List.Forall₂.nil, by simp, fun l h => ?_⟩, (ok_relabel _).mpr bodyOk4⟩
          obtain rfl := List.mem_singleton.mp h
          unfold PendingLambda.Ok
          dsimp only
          rw [modeReal, preal4]
          exact ⟨choice, kind, semOk⟩
        · rw [realize, preal4, modeReal]
          congr 1
          rw [← elabEq]
          unfold Inferred.realize
          rw [expr_agree post.annsG agree4, modes_agree bodyGood agree4]
        · show (Ty.arrow p mode bodyEff r.ty).realize v4 = _
          change Ty.arrow (p.realize v4) (mode.realize v4) (bodyEff.realize v4)
            (r.ty.realize v4) = _
          rw [preal4, modeReal, effReal4, tyReal4]

/-! ## `fix` and the unannotated `let` -/

/-- The parameter or binder type, as `paramTy_spec` gives it, at its level. -/
private theorem paramTy_facts {store store1 : MStore} {param : Option Template} {p : InfTy}
    (safe : store.Safe) (run : paramTy k store param = some (p, store1)) :
    Later k store store1 ∧ TyG k store1 p ∧
      (∀ v, Template.MatchesOpt param (p.realize v)) ∧
      ∀ v sem, store.Models v → Template.MatchesOpt param sem → sem.WF k →
        ∃ v', store1.Models v' ∧ Agree store.length v v' ∧ p.realize v' = sem := by
  have shape := paramTy_spec (k := k) (param := param) safe
  rw [run] at shape
  obtain ⟨⟨entries, eq1, new1⟩, pWF, pAlloc, pNew, pSorted, pMatches, pPrincipal⟩ := shape
  refine ⟨eq1 ▸ Later.append safe new1, ⟨pWF, pAlloc, fun id h => ?_, pSorted⟩, pMatches,
    pPrincipal⟩
  have al := pAlloc id h
  have ge := pNew id h
  subst eq1
  have lt : id - store.length < entries.length := by
    rw [List.length_append] at al; omega
  have : (store ++ entries).levelOf id = k := by
    unfold MStore.levelOf
    rw [List.getElem?_append_right ge, List.getElem?_eq_getElem lt]
    exact (new1 _ (List.getElem_mem lt)).1
  omega

private theorem fix_spec {sig : Signature} {self : Option Template} {body : Source}
    (bodySpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff body store)
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.fix self body) store := by
  cases hparam : paramTy k store self with
  | none =>
      have shape := paramTy_spec (k := k) (param := self) pre.safe
      rw [hparam] at shape
      have run : inferAt sig k ctx locals eff (.fix self body) store =
          .error (.here .illScopedAnnotation) := by
        unfold inferAt; rw [hparam]; rfl
      refine spec_error run (.of_none fun v _ _ e t typing => ?_)
      cases typing with
      | fix selfWF _ _ matched _ => exact shape _ matched selfWF
  | some pair =>
  obtain ⟨p, store1⟩ := pair
  obtain ⟨later1, pG, pMatches, pPrincipal⟩ := paramTy_facts pre.safe hparam
  have pre1 : InferPre k (.mono p :: ctx) 1 .pure store1 :=
    (pre.later later1).consTy pG (by omega) effG_pure
  have run : inferAt sig k ctx locals eff (.fix self body) store =
      ((inferAt sig k (.mono p :: ctx) 1 .pure body store1).mapError (.under .fixBody)) >>=
      fun r => (r.store.unifyAt [] r.ty p) >>= fun store2 =>
      pure ⟨p, .fix (some p) r.elaboration, store2, .node p [r.types],
        ⟨[], [⟨[], .fix, [p]⟩], []⟩ ++ r.pending.under .fixBody⟩ := by
    conv_lhs => unfold inferAt
    rw [hparam]
    rfl
  have pureReal : ∀ v : Valuation, (Eff.pure : InfEff).realize v = .pure := fun _ => rfl
  have chain : ∀ v, store.Models v → (ctx.realize v).ModesOk sig →
      ∀ sem, sem.WF k → sem.ModesOk sig → Template.MatchesOpt self sem →
      ∃ v', store1.Models v' ∧ Agree store.length v v' ∧ p.realize v' = sem ∧
        Ctx.realize (.mono p :: ctx) v' = .mono sem :: ctx.realize v ∧
        (Ctx.realize (.mono p :: ctx) v').ModesOk sig := by
    intro v models ok sem semWF semOk matched
    obtain ⟨v1, models1, agree1, real1⟩ := pPrincipal v sem models matched semWF
    have ctxReal : Ctx.realize (.mono p :: ctx) v1 = .mono sem :: ctx.realize v := by
      rw [Ctx.realize_cons, Scheme.realize_mono, real1, pre.ctx_agree agree1]
    exact ⟨v1, models1, agree1, real1, ctxReal, ctxReal ▸ ctxOk_cons semOk ok⟩
  rcases spec_cases (bodySpec pre1) with ⟨r, bodyRun, post⟩ | ⟨error, bodyRun, fails⟩
  swap
  · have run' : inferAt sig k ctx locals eff (.fix self body) store =
        .error (error.under .fixBody) := by
      rw [run, bodyRun]; rfl
    refine spec_error run' ?_
    refine fun Det strict v models ok e t typing => ?_
    have none := fails Det fun h => (strict h).imp_left fun complete => by
      simp only [Expr.signaturesComplete] at complete
      tauto
    cases typing with
    | fix semWF semOk _ matched bodyTyping =>
        obtain ⟨v', models', _, _, ctxReal, ctxOk'⟩ := chain v models ok _ semWF semOk matched
        rw [← ctxReal, ← pureReal v'] at bodyTyping
        exact none v' models' ctxOk' _ _ bodyTyping
  have laterBody := post.later'
  have pGr : TyG k r.store p := pG.later laterBody
  have bodyG : TyG k r.store r.ty := post.tyG
  -- a typing solves the unification
  have complete : ∀ v, store.Models v → (ctx.realize v).ModesOk sig → ∀ e t,
      Typing sig k (ctx.realize v) locals (eff.realize v) (.fix self body) e t →
      ∃ store2 v' notes, r.store.unify r.ty p = .ok store2 ∧ store2.Models v' ∧
        Agree store.length v v' ∧ r.pending.Ok sig v' notes ∧ p.realize v' = t ∧
        t.ModesOk sig ∧ ¬ t.Affine sig ∧
        Expr.fix (some (p.realize v')) (r.realize v' notes) = e := by
    intro v models ok e t typing
    cases typing with
    | fix semWF semOk notAffine matched bodyTyping =>
        obtain ⟨v1, models1, agree1, preal, ctxReal, ctxOk'⟩ :=
          chain v models ok _ semWF semOk matched
        obtain ⟨v2, notes, models2, agree2, bodyOk, elabEq, tyEq⟩ :=
          post.principal v1 models1 ctxOk' _ _ (by rw [ctxReal, pureReal]; exact bodyTyping)
        have preal2 := (ty_agree pG.allocated agree2).trans preal
        obtain ⟨store2, unified, models3⟩ := MStore.unify_complete post.safe bodyG.allocated
          pGr.allocated bodyG.sorted pGr.sorted models2 (tyEq.trans preal2.symm)
        exact ⟨store2, v2, notes, unified, models3, agree_trans agree1 agree2 later1.grows,
          bodyOk, preal2, semOk, notAffine, by rw [preal2, elabEq]⟩
  cases unified : r.store.unify r.ty p with
  | error cause =>
      have run' : inferAt sig k ctx locals eff (.fix self body) store =
          .error ⟨[], .mismatch (r.store.apply p) (r.store.apply r.ty) cause⟩ := by
        rw [run, bodyRun]
        show (r.store.unifyAt [] r.ty p >>= _) = _
        rw [MStore.unifyAt_eq_error unified]; rfl
      refine spec_error run' (.of_none fun v models ok e t typing => ?_)
      obtain ⟨_, _, _, contra, _⟩ := complete v models ok e t typing
      rw [unified] at contra
      cases contra
  | ok store2 =>
  have run' : inferAt sig k ctx locals eff (.fix self body) store =
      .ok ⟨p, .fix (some p) r.elaboration, store2, .node p [r.types],
        ⟨[], [⟨[], .fix, [p]⟩], []⟩ ++ r.pending.under .fixBody⟩ := by
    rw [run, bodyRun]
    show (r.store.unifyAt [] r.ty p >>= _) = _
    rw [MStore.unifyAt_eq_ok_iff.mpr unified]; rfl
  have later3 : Later k r.store store2 := Later.unify post.safe bodyG pGr unified
  have later : Later k store store2 := (later1.trans laterBody).trans later3
  have pG2 : TyG k store2 p := pGr.later later3
  have bodyGood := post.pendingG
  have checkGood : PendingGood sig store2 ⟨[], [⟨[], .fix, [p]⟩], []⟩ := by
    refine ⟨by simp, fun t h ty m => ?_, by simp⟩
    obtain rfl := List.mem_singleton.mp h
    obtain rfl := List.mem_singleton.mp m
    exact ⟨pG2.allocated, pG2.sorted⟩
  have anns : AnnsGood store2 (p :: r.elaboration.anns) :=
    annsGood_cons.mpr ⟨⟨pG2.allocated, pG2.sorted⟩, post.annsG.later later3⟩
  have realize : ∀ (v : Valuation) notes,
      Inferred.realize ⟨p, .fix (some p) r.elaboration, store2, .node p [r.types],
        ⟨[], [⟨[], .fix, [p]⟩], []⟩ ++ r.pending.under .fixBody⟩ v notes =
      .fix (some (p.realize v)) (r.realize v notes) := by
    intro v notes
    unfold Inferred.realize
    simp only [lambdas_append, List.nil_append, Pending.under_eq, relabel_modes]
    simp [Expr.realize, Expr.mapAnn, Expr.fill]
  refine spec_ok run' (mk_post later pG2 (by simpa [Expr.anns] using anns)
    (checkGood.append ((bodyGood.later later3).relabel _))
    (by simp [calls_append, Pending.under_eq, relabel_calls_length, post.callCount,
      Expr.callCount])
    (by simp [lambdas_append, Pending.under_eq, relabel_lambdas_length, post.lambdaCount,
      Expr.lambdaCount]) ?_ ?_ ?_)
  · intro v models notes ok pendingOk
    dsimp only at models pendingOk ⊢
    obtain ⟨first, second, rfl, length, checkOk, bodyOk⟩ := ok_append.mp pendingOk
    obtain rfl : first = [] := List.eq_nil_of_length_eq_zero length
    have own := checkOk.types _ (List.mem_singleton_self _) p (List.mem_singleton_self _)
    have selfOk := own.1
    have notAffine := own.2 (by simp)
    have bodyOk' : r.pending.Ok sig v second := (ok_relabel _).mp bodyOk
    have modelsBody := later3.models v models
    have ctxOk' : (Ctx.realize (.mono p :: ctx) v).ModesOk sig := ctxOk_cons selfOk ok
    have typed := (post.sound v modelsBody).2 second ctxOk' bodyOk'
    have same := (MStore.unify_sound unified models).2
    rw [same, pureReal] at typed
    rw [realize, List.nil_append]
    exact TypingWith.fix (pG2.realize_wf models) selfOk notAffine (pMatches v) typed
  · intro v models notes length
    dsimp only at models length ⊢
    obtain ⟨first, second, rfl, firstLength, secondLength⟩ := split_notes length
    rw [checks_append firstLength, Pending.under_eq, checks_relabel, ← Pending.under_eq]
    obtain rfl : first = [] := List.eq_nil_of_length_eq_zero firstLength
    rw [Pending.under_eq, relabel_calls_length] at secondLength
    have typed := post.loose v (later3.models v models) second secondLength
    rw [(MStore.unify_sound unified models).2, pureReal] at typed
    rw [realize, List.nil_append]
    exact LooseTyping.fix (pG2.realize_wf models) (pMatches v) typed
  · intro v models ok e t typing
    obtain ⟨store2', v', notes, unified', models', agree, bodyOk, preal, semOk, notAffine,
      elabEq⟩ := complete v models ok e t typing
    rw [unified] at unified'
    cases unified'
    refine ⟨v', notes, models', agree, ok_append.mpr ⟨[], notes, rfl, rfl,
      ⟨List.Forall₂.nil, fun c h a m => ?_, by simp⟩, (ok_relabel _).mpr bodyOk⟩,
      (realize _ _).trans elabEq, preal⟩
    obtain rfl := List.mem_singleton.mp h
    obtain rfl := List.mem_singleton.mp m
    rw [preal]
    exact ⟨semOk, fun _ => notAffine⟩

private theorem letNone_spec {sig : Signature} {rhs body : Source}
    (rhsSpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff rhs store)
    (bodySpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff body store)
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.letIn none rhs body) store := by
  have run : inferAt sig k ctx locals eff (.letIn none rhs body) store =
      ((inferAt sig k ctx locals eff rhs store).mapError (InferError.under .letRhs)) >>= fun r =>
      ((inferAt sig k (.mono r.ty :: ctx) (locals + 1) eff body r.store).mapError
        (InferError.under .letBody)) >>= fun b =>
      pure ⟨b.ty, .letIn (some ⟨0, 0, 0, r.ty⟩) r.elaboration b.elaboration, b.store,
        .node b.ty [r.types, b.types],
        r.pending.under .letRhs ++ b.pending.under .letBody⟩ := by
    conv_lhs => unfold inferAt
  rcases spec_cases (rhsSpec pre) with ⟨r, rhsRun, post⟩ | ⟨error, rhsRun, fails⟩
  swap
  · have run' : inferAt sig k ctx locals eff (.letIn none rhs body) store =
        .error (error.under .letRhs) := by
      rw [run, rhsRun]; rfl
    refine spec_error run' ?_
    refine fun Det strict v models ok e t typing => ?_
    have none := fails Det fun h => (strict h).imp_left fun complete => by
      simp only [Expr.signaturesComplete, Bool.and_eq_true] at complete
      tauto
    cases typing with
    | letMono rhsTyping _ => exact none v models ok _ _ rhsTyping
  have later1 := post.later'
  have rG : TyG k r.store r.ty := post.tyG
  have pre1 := pre.later later1
  have pre2 : InferPre k (.mono r.ty :: ctx) (locals + 1) eff r.store :=
    pre1.consTy rG (Nat.succ_le_succ pre.locals_le) pre1.effG
  have chain : ∀ v, store.Models v → (ctx.realize v).ModesOk sig → ∀ rhsElab rhsSem,
      Typing sig k (ctx.realize v) locals (eff.realize v) rhs rhsElab rhsSem →
      ∃ v' notes, r.store.Models v' ∧ Agree store.length v v' ∧ r.pending.Ok sig v' notes ∧
        r.realize v' notes = rhsElab ∧ r.ty.realize v' = rhsSem ∧
        Ctx.realize (.mono r.ty :: ctx) v' = .mono rhsSem :: ctx.realize v ∧
        eff.realize v' = eff.realize v ∧
        (Ctx.realize (.mono r.ty :: ctx) v').ModesOk sig := by
    intro v models ok rhsElab rhsSem typing
    obtain ⟨v1, notes, models1, agree1, rhsOk, elabEq, tyEq⟩ :=
      post.principal v models ok _ _ typing
    have ctxReal : Ctx.realize (.mono r.ty :: ctx) v1 = .mono rhsSem :: ctx.realize v := by
      rw [Ctx.realize_cons, Scheme.realize_mono, tyEq, pre.ctx_agree agree1]
    exact ⟨v1, notes, models1, agree1, rhsOk, elabEq, tyEq, ctxReal,
      eff_agree pre.effAllocated agree1,
      ctxReal ▸ ctxOk_cons (TypingWith.modesOk ok typing) ok⟩
  rcases spec_cases (bodySpec pre2) with ⟨b, bodyRun, bpost⟩ | ⟨error, bodyRun, fails⟩
  swap
  · have run' : inferAt sig k ctx locals eff (.letIn none rhs body) store =
        .error (error.under .letBody) := by
      rw [run, rhsRun]
      show (((inferAt sig k (.mono r.ty :: ctx) (locals + 1) eff body r.store).mapError
        (InferError.under .letBody)) >>= _) = _
      rw [bodyRun]; rfl
    refine spec_error run' ?_
    refine fun Det strict v models ok e t typing => ?_
    have none := fails Det fun h => (strict h).imp_left fun complete => by
      simp only [Expr.signaturesComplete, Bool.and_eq_true] at complete
      tauto
    cases typing with
    | letMono rhsTyping bodyTyping =>
        obtain ⟨v1, _, models1, _, _, _, _, ctxReal, effReal, ctxOk'⟩ :=
          chain v models ok _ _ (TypingWith.plain rhsTyping)
        rw [← ctxReal, ← effReal] at bodyTyping
        exact none v1 models1 ctxOk' _ _ bodyTyping
  have run' : inferAt sig k ctx locals eff (.letIn none rhs body) store =
      .ok ⟨b.ty, .letIn (some ⟨0, 0, 0, r.ty⟩) r.elaboration b.elaboration, b.store,
        .node b.ty [r.types, b.types],
        r.pending.under .letRhs ++ b.pending.under .letBody⟩ := by
    rw [run, rhsRun]
    show (((inferAt sig k (.mono r.ty :: ctx) (locals + 1) eff body r.store).mapError
      (InferError.under .letBody)) >>= _) = _
    rw [bodyRun]; rfl
  have later2 := bpost.later'
  have later := later1.trans later2
  have rG2 : TyG k b.store r.ty := rG.later later2
  have rhsGood := post.pendingG
  have bodyGood := bpost.pendingG
  have anns : AnnsGood b.store (r.ty :: (r.elaboration.anns ++ b.elaboration.anns)) :=
    annsGood_cons.mpr ⟨⟨rG2.allocated, rG2.sorted⟩,
      annsGood_append.mpr ⟨post.annsG.later later2, bpost.annsG⟩⟩
  have realize : ∀ (v : Valuation) first second, first.length = r.pending.calls.length →
      Inferred.realize ⟨b.ty, .letIn (some ⟨0, 0, 0, r.ty⟩) r.elaboration b.elaboration,
        b.store, .node b.ty [r.types, b.types],
        r.pending.under .letRhs ++ b.pending.under .letBody⟩ v (first ++ second) =
      .letIn (some ⟨0, 0, 0, r.ty.realize v⟩) (r.realize v first) (b.realize v second) := by
    intro v first second length
    have one : first.length = (r.elaboration.realize v).callCount := by
      rw [callCount_realize, length, post.callCount]
    have two : (r.pending.lambdas.map (·.mode.realize v)).length =
        (r.elaboration.realize v).lambdaCount := by
      rw [List.length_map, lambdaCount_realize, post.lambdaCount]
    unfold Inferred.realize
    simp only [lambdas_append, List.map_append, Pending.under_eq, relabel_modes]
    change Expr.fill (.letIn (some (PolyAnn.map (·.realize v) ⟨0, 0, 0, r.ty⟩))
      (r.elaboration.realize v) (b.elaboration.realize v)) _ _ = _
    simp only [Expr.fill]
    rw [List.take_left' one, List.drop_left' one, List.take_left' two, List.drop_left' two]
    rfl
  refine spec_ok run' (mk_post later bpost.tyG (by simpa [Expr.anns] using anns)
    (((rhsGood.later later2).relabel _).append (bodyGood.relabel _))
    (by simp [calls_append, Pending.under_eq, relabel_calls_length, post.callCount,
      bpost.callCount, Expr.callCount])
    (by simp [lambdas_append, Pending.under_eq, relabel_lambdas_length, post.lambdaCount,
      bpost.lambdaCount, Expr.lambdaCount]) ?_ ?_ ?_)
  · intro v models notes ok pendingOk
    dsimp only at models pendingOk ⊢
    obtain ⟨first, second, rfl, length, rhsOk, bodyOk⟩ := ok_append.mp pendingOk
    rw [Pending.under_eq, relabel_calls_length] at length
    have rhsOk' : r.pending.Ok sig v first := (ok_relabel _).mp rhsOk
    have bodyOk' : b.pending.Ok sig v second := (ok_relabel _).mp bodyOk
    have models1 := later2.models v models
    have rhsTyped := (post.sound v models1).2 first ok rhsOk'
    have ctxOk' : (Ctx.realize (.mono r.ty :: ctx) v).ModesOk sig :=
      ctxOk_cons (TypingWith.modesOk ok rhsTyped) ok
    have bodyTyped := (bpost.sound v models).2 second ctxOk' bodyOk'
    rw [realize v first second length]
    exact TypingWith.letMono rhsTyped bodyTyped
  · intro v models notes length
    dsimp only at models length ⊢
    obtain ⟨first, second, rfl, firstLength, secondLength⟩ := split_notes length
    rw [checks_append firstLength]
    simp only [Pending.under_eq, checks_relabel]
    rw [Pending.under_eq, relabel_calls_length] at firstLength secondLength
    have := realize v first second firstLength
    simp only [Pending.under_eq] at this
    rw [this]
    exact LooseTyping.letMono (post.loose v (later2.models v models) first firstLength)
      (bpost.loose v models second secondLength)
  · intro v models ok e t typing
    cases typing with
    | letMono rhsTyping bodyTyping =>
        obtain ⟨v1, first, models1, agree1, rhsOk, elabEq, tyEq, ctxReal, effReal, ctxOk'⟩ :=
          chain v models ok _ _ rhsTyping
        rw [← ctxReal, ← effReal] at bodyTyping
        obtain ⟨v2, second, models2, agree2, bodyOk, bodyElabEq, bodyTyEq⟩ :=
          bpost.principal v1 models1 ctxOk' _ _ bodyTyping
        have rhsOk2 := ok_agree rhsGood agree2 rhsOk
        have length : first.length = r.pending.calls.length := rhsOk.calls.length_eq.symm
        have tyEq2 := (ty_agree rG.allocated agree2).trans tyEq
        refine ⟨v2, first ++ second, models2, agree_trans agree1 agree2 later1.grows,
          ok_append.mpr ⟨first, second, rfl, by rw [Pending.under_eq, relabel_calls_length, length],
            (ok_relabel _).mpr rhsOk2, (ok_relabel _).mpr bodyOk⟩, ?_, bodyTyEq⟩
        rw [realize v2 first second length, tyEq2, bodyElabEq]
        congr 1
        rw [← elabEq]
        unfold Inferred.realize
        rw [expr_agree post.annsG agree2, modes_agree rhsGood agree2]

/-! ## Application -/

/-- The arrow of an application's function, as `inferAt` reads it off the
function's type. -/
private def arrowParts (k : Nat) (store : MStore) (ty : InfTy) :
    InfMode × InfEff × InfTy × MStore :=
  match store.apply ty with
  | .arrow _ mode effect resultTy => (mode, effect, resultTy, store)
  | _ =>
      let (effect, store) := store.freshEff k
      let (resultTy, store) := store.fresh k
      let (mode, store) := store.freshMode k
      (mode, effect, resultTy, store)

private theorem arrowParts_spec {store store' : MStore} {ty : InfTy} {mode : InfMode}
    {effect : InfEff} {resultTy : InfTy} (safe : store.Safe) (good : TyG k store ty)
    (run : arrowParts k store ty = (mode, effect, resultTy, store')) :
    Later k store store' ∧ ModeG k store' mode ∧ EffG k store' effect ∧
      TyG k store' resultTy ∧
      ∀ v d m e c, store.Models v → ty.realize v = .arrow d m e c → m.WF k → e.WF k →
        c.WF k →
        ∃ v', store'.Models v' ∧ Agree store.length v v' ∧ mode.realize v' = m ∧
          effect.realize v' = e ∧ resultTy.realize v' = c := by
  have applied := tyG_apply safe good
  unfold arrowParts at run
  split at run
  · rename_i domain mode' effect' resultTy' equal
    cases run
    rw [equal, tyG_arrow] at applied
    obtain ⟨_, modeG, effG, resultG⟩ := applied
    refine ⟨Later.refl safe, modeG, effG, resultG, fun v d m e c models real _ _ _ => ?_⟩
    have : (store.apply ty).realize v = .arrow d m e c :=
      (models.realize_apply ty).trans real
    rw [equal] at this
    change Ty.arrow (domain.realize v) (mode.realize v) (effect.realize v)
      (resultTy.realize v) = _ at this
    injection this with _ one two three
    exact ⟨v, models, fun _ _ => rfl, one, two, three⟩
  · rcases h1 : store.freshEff k with ⟨effect1, store1⟩
    rcases h2 : store1.fresh k with ⟨result2, store2⟩
    rcases h3 : store2.freshMode k with ⟨mode3, store3⟩
    simp only [h1, h2, h3, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run
    have f1 := MStore.freshEff_wf store k k
    have f2 := MStore.fresh_wf store1 k k
    have f3 := MStore.freshMode_wf store2 k k
    rw [h1] at f1
    rw [h2] at f2
    rw [h3] at f3
    have later1 : Later k store store1 := by
      have eq := MStore.freshEff_eq store k
      rw [h1] at eq
      obtain ⟨-, rfl⟩ := Prod.mk.inj eq
      exact Later.block safe 1 .effect
    have later2 : Later k store1 store2 := by
      have eq := MStore.fresh_eq store1 k
      rw [h2] at eq
      obtain ⟨-, rfl⟩ := Prod.mk.inj eq
      exact Later.block later1.safe 1 .type
    have later3 : Later k store2 store3 := by
      have eq := MStore.freshMode_eq store2 k
      rw [h3] at eq
      obtain ⟨-, rfl⟩ := Prod.mk.inj eq
      exact Later.block later2.safe 1 .mode
    have effG1 : EffG k store1 effect1 := ⟨f1.1, f1.2.1, f1.2.2.1, f1.2.2.2⟩
    have tyG2 : TyG k store2 result2 := ⟨f2.1, f2.2.1, f2.2.2.1, f2.2.2.2⟩
    have modeG3 : ModeG k store3 mode3 := ⟨f3.1, f3.2.1, f3.2.2.1, f3.2.2.2⟩
    refine ⟨(later1.trans later2).trans later3, modeG3, effG1.later (later2.trans later3),
      tyG2.later later3, fun v d m e c models _ modeWF effWF resultWF => ?_⟩
    obtain ⟨v1, models1, agree1, real1⟩ := MStore.freshEff_principal safe models effWF
    rw [h1] at models1 real1
    obtain ⟨v2, models2, agree2, real2⟩ :=
      MStore.fresh_principal later1.safe models1 resultWF
    rw [h2] at models2 real2
    obtain ⟨v3, models3, agree3, real3⟩ :=
      MStore.freshMode_principal later2.safe models2 modeWF
    rw [h3] at models3 real3
    refine ⟨v3, models3, agree_trans (agree_trans agree1 agree2 later1.grows) agree3
      (later1.trans later2).grows, real3, ?_, ?_⟩
    · exact (eff_agree (effG1.later later2 (le_refl k)).allocated agree3).trans
        ((eff_agree effG1.allocated agree2).trans real1)
    · exact (ty_agree tyG2.allocated agree3).trans real2

private theorem argumentInfo_realize (sig : Signature) (ctx : Ctx Nat) (locals : Nat)
    (argument : Source) (v : Valuation) :
    argumentInfo sig (ctx.realize v) locals argument =
      argumentInfo sig ctx locals argument := by
  cases argument with
  | var index =>
      simp only [argumentInfo, Ctx.realize_getElem?]
      cases ctx[index]? <;> rfl
  | _ => rfl

private theorem localTys_realize (sig : Signature) (ctx : Ctx Nat) (locals : Nat)
    (v : Valuation) :
    (localTys sig ctx locals).map (·.map (·.realize v)) =
      semLocalTys sig (ctx.realize v) locals := by
  unfold localTys semLocalTys Ctx.realize
  rw [← List.map_take, List.map_map, List.map_map]
  apply List.map_congr_left
  intro scheme _
  have depth : (scheme.realize v).depth = scheme.depth := rfl
  simp only [Function.comp, depth]
  split <;> rfl

private theorem localTys_hasDb {sig : Signature} {ctx : Ctx Nat} {locals : Nat} {ty : InfTy}
    (h : some ty ∈ localTys sig ctx locals) : sig.HasDb := by
  unfold localTys at h
  obtain ⟨scheme, -, eq⟩ := List.mem_map.mp h
  split at eq
  · rename_i both; exact both.1
  · cases eq

private theorem localTys_good {sig : Signature} {store : MStore}
    (pre : InferPre k ctx locals eff store) {ty : InfTy}
    (h : some ty ∈ localTys sig ctx locals) :
    ty.Allocated store ∧ ty.WellSorted store := by
  unfold localTys at h
  obtain ⟨scheme, mem, eq⟩ := List.mem_map.mp h
  split at eq
  · cases eq
    exact pre.ctxG (List.mem_of_mem_take mem)
  · cases eq

private theorem app_spec {sig : Signature} {function argument : Source}
    (functionSpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff function store)
    (argumentSpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff argument store)
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.app function argument .own .pure) store := by
  have run : inferAt sig k ctx locals eff (.app function argument .own .pure) store =
      ((inferAt sig k ctx locals eff function store).mapError
        (InferError.under .appFunction)) >>= fun f =>
      ((inferAt sig k ctx locals eff argument f.store).mapError
        (InferError.under .appArgument)) >>= fun a =>
      ((arrowParts k a.store f.ty).2.2.2.unifyAt [] f.ty
        (.arrow a.ty (arrowParts k a.store f.ty).1 (arrowParts k a.store f.ty).2.1
          (arrowParts k a.store f.ty).2.2.1)) >>= fun unified =>
      pure ⟨(arrowParts k a.store f.ty).2.2.1,
        .app f.elaboration a.elaboration .own .pure, unified,
        .node (arrowParts k a.store f.ty).2.2.1 [f.types, a.types],
        ⟨[⟨[], (arrowParts k a.store f.ty).1, (arrowParts k a.store f.ty).2.1, a.ty,
            (argumentInfo sig ctx locals argument).1,
            (argumentInfo sig ctx locals argument).2, localTys sig ctx locals, eff, false,
            none⟩], [], []⟩ ++ f.pending.under .appFunction ++
          a.pending.under .appArgument⟩ := by
    conv_lhs => unfold inferAt
    cases argument <;> rfl
  rcases spec_cases (functionSpec pre) with ⟨f, fRun, fpost⟩ | ⟨error, fRun, fails⟩
  swap
  · have run' : inferAt sig k ctx locals eff (.app function argument .own .pure) store =
        .error (error.under .appFunction) := by
      rw [run, fRun]; rfl
    refine spec_error run' ?_
    refine fun Det strict v models ok e t typing => ?_
    have none := fails Det fun h => (strict h).imp_left fun complete => by
      simp only [Expr.signaturesComplete, Bool.and_eq_true] at complete
      tauto
    obtain ⟨_, _, _, _, _, _, functionTyping, _⟩ :=
      (typing_app_iff (pre.ctx_wf models) ok
        (by simpa [Ctx.realize] using pre.locals_le)).mp typing
    exact none v models ok _ _ functionTyping
  have later1 := fpost.later'
  have pre1 := pre.later later1
  have fG : TyG k f.store f.ty := fpost.tyG
  -- what a typing of the application gives, run through both parts
  have first : ∀ v, store.Models v → (ctx.realize v).ModesOk sig → ∀ e t,
      Typing sig k (ctx.realize v) locals (eff.realize v)
        (.app function argument .own .pure) e t →
      ∃ fElab aElab domain mode latent note v1 notes1,
        Typing sig k (ctx.realize v) locals (eff.realize v) function fElab
          (.arrow domain mode latent t) ∧
        Typing sig k (ctx.realize v) locals (eff.realize v) argument aElab domain ∧
        SemCall.Ok sig ⟨mode, latent, domain,
          (argumentInfo sig ctx locals argument).1,
          (argumentInfo sig ctx locals argument).2,
          semLocalTys sig (ctx.realize v) locals, eff.realize v⟩ note ∧
        e = .app fElab aElab note.1 (note.2.map .var) ∧
        f.store.Models v1 ∧ Agree store.length v v1 ∧ f.pending.Ok sig v1 notes1 ∧
        f.realize v1 notes1 = fElab ∧ f.ty.realize v1 = .arrow domain mode latent t ∧
        ctx.realize v1 = ctx.realize v ∧ eff.realize v1 = eff.realize v := by
    intro v models ok e t typing
    obtain ⟨fElab, aElab, domain, mode, latent, note, fTyping, aTyping, callOk, rfl⟩ :=
      (typing_app_iff (pre.ctx_wf models) ok
        (by simpa [Ctx.realize] using pre.locals_le)).mp typing
    rw [argumentInfo_realize] at callOk
    obtain ⟨v1, notes1, models1, agree1, ok1, elabEq, tyEq⟩ :=
      fpost.principal v models ok _ _ fTyping
    exact ⟨fElab, aElab, domain, mode, latent, note, v1, notes1, fTyping, aTyping, callOk, rfl,
      models1, agree1, ok1, elabEq, tyEq, pre.ctx_agree agree1,
      eff_agree pre.effAllocated agree1⟩
  rcases spec_cases (argumentSpec pre1) with ⟨a, aRun, apost⟩ | ⟨error, aRun, fails⟩
  swap
  · have run' : inferAt sig k ctx locals eff (.app function argument .own .pure) store =
        .error (error.under .appArgument) := by
      rw [run, fRun]
      show (((inferAt sig k ctx locals eff argument f.store).mapError
        (InferError.under .appArgument)) >>= _) = _
      rw [aRun]; rfl
    refine spec_error run' ?_
    refine fun Det strict v models ok e t typing => ?_
    have none := fails Det fun h => (strict h).imp_left fun complete => by
      simp only [Expr.signaturesComplete, Bool.and_eq_true] at complete
      tauto
    obtain ⟨_, _, _, _, _, _, functionTyping, aTyping, _⟩ :=
      (typing_app_iff (pre.ctx_wf models) ok
        (by simpa [Ctx.realize] using pre.locals_le)).mp typing
    obtain ⟨v1, _, models1, agree1, _⟩ :=
      fpost.principal v models ok _ _ (TypingWith.plain functionTyping)
    have ctxEq := pre.ctx_agree agree1
    rw [← ctxEq, ← eff_agree pre.effAllocated agree1] at aTyping
    exact none v1 models1 (by rw [ctxEq]; exact ok) _ _ aTyping
  have later2 := apost.later'
  have pre2 := pre1.later later2
  have fG2 : TyG k a.store f.ty := fG.later later2
  have aG : TyG k a.store a.ty := apost.tyG
  rcases parts : arrowParts k a.store f.ty with ⟨mode, latent, resultTy, store3⟩
  obtain ⟨later3, modeG, latentG, resultG, partsPrincipal⟩ :=
    arrowParts_spec apost.safe fG2 parts
  have fG3 : TyG k store3 f.ty := fG2.later later3
  have aG3 : TyG k store3 a.ty := aG.later later3
  have arrowG : TyG k store3 (.arrow a.ty mode latent resultTy) :=
    tyG_arrow.mpr ⟨aG3, modeG, latentG, resultG⟩
  have run3 : inferAt sig k ctx locals eff (.app function argument .own .pure) store =
      (store3.unifyAt [] f.ty (.arrow a.ty mode latent resultTy)) >>= fun unified =>
      pure ⟨resultTy, .app f.elaboration a.elaboration .own .pure, unified,
        .node resultTy [f.types, a.types],
        ⟨[⟨[], mode, latent, a.ty, (argumentInfo sig ctx locals argument).1,
            (argumentInfo sig ctx locals argument).2, localTys sig ctx locals, eff, false,
            none⟩], [], []⟩ ++ f.pending.under .appFunction ++
          a.pending.under .appArgument⟩ := by
    rw [run, fRun]
    show (((inferAt sig k ctx locals eff argument f.store).mapError
      (InferError.under .appArgument)) >>= _) = _
    rw [aRun]
    show ((arrowParts k a.store f.ty).2.2.2.unifyAt [] f.ty
        (.arrow a.ty (arrowParts k a.store f.ty).1 (arrowParts k a.store f.ty).2.1
          (arrowParts k a.store f.ty).2.2.1) >>= _) = _
    rw [parts]
  have fGood := fpost.pendingG
  have aGood := apost.pendingG
  -- a typing solves the unification
  have complete : ∀ v, store.Models v → (ctx.realize v).ModesOk sig → ∀ e t,
      Typing sig k (ctx.realize v) locals (eff.realize v)
        (.app function argument .own .pure) e t →
      ∃ unified v' note notes1 notes2,
        store3.unify f.ty (.arrow a.ty mode latent resultTy) = .ok unified ∧
        unified.Models v' ∧ Agree store.length v v' ∧
        f.pending.Ok sig v' notes1 ∧ a.pending.Ok sig v' notes2 ∧
        SemCall.Ok sig ⟨mode.realize v', latent.realize v', a.ty.realize v',
          (argumentInfo sig ctx locals argument).1,
          (argumentInfo sig ctx locals argument).2,
          semLocalTys sig (ctx.realize v') locals, eff.realize v'⟩ note ∧
        Expr.app (f.realize v' notes1) (a.realize v' notes2) note.1 (note.2.map .var) = e ∧
        resultTy.realize v' = t := by
    intro v models ok e t typing
    obtain ⟨fElab, aElab, domain, mode', latent', note, v1, notes1, fTyping, aTyping, callOk,
      rfl, models1, agree1, ok1, elabEq1, tyEq1, ctxEq1, effEq1⟩ := first v models ok e t typing
    rw [← ctxEq1, ← effEq1] at aTyping
    obtain ⟨v2, notes2, models2, agree2, ok2, elabEq2, tyEq2⟩ :=
      apost.principal v1 models1 (by rw [ctxEq1]; exact ok) _ _ aTyping
    have arrowWF := TypingWith.regular (pre.ctx_wf models) fTyping
    obtain ⟨_, modeWF, latentWF, resultWF⟩ := arrowWF
    have fTy2 := (ty_agree fG.allocated agree2).trans tyEq1
    obtain ⟨v3, models3, agree3, modeReal, latentReal, resultReal⟩ :=
      partsPrincipal v2 _ _ _ _ models2 fTy2 modeWF latentWF resultWF
    have aTy3 := (ty_agree aG.allocated agree3).trans tyEq2
    have fTy3 := (ty_agree fG2.allocated agree3).trans fTy2
    have equal : f.ty.realize v3 = (Ty.arrow a.ty mode latent resultTy).realize v3 := by
      change f.ty.realize v3 = Ty.arrow (a.ty.realize v3) (mode.realize v3)
        (latent.realize v3) (resultTy.realize v3)
      rw [fTy3, aTy3, modeReal, latentReal, resultReal]
    obtain ⟨unified, run4, models4⟩ := MStore.unify_complete later3.safe fG3.allocated
      arrowG.allocated fG3.sorted arrowG.sorted models3 equal
    have agree13 : Agree f.store.length v1 v3 := agree_trans agree2 agree3 later2.grows
    have agree03 : Agree store.length v v3 := agree_trans agree1 agree13 later1.grows
    have ok13 := ok_agree fGood agree13 ok1
    have ok23 := ok_agree aGood agree3 ok2
    refine ⟨unified, v3, note, notes1, notes2, run4, models4, agree03, ok13, ok23, ?_, ?_,
      resultReal⟩
    · rw [modeReal, latentReal, aTy3, pre.ctx_agree agree03, eff_agree pre.effAllocated agree03]
      exact callOk
    · have e1 : f.realize v3 notes1 = fElab := by
        rw [← elabEq1]
        unfold Inferred.realize
        rw [expr_agree fpost.annsG agree13, modes_agree fGood agree13]
      have e2 : a.realize v3 notes2 = aElab := by
        rw [← elabEq2]
        unfold Inferred.realize
        rw [expr_agree apost.annsG agree3, modes_agree aGood agree3]
      rw [e1, e2]
  cases unified : store3.unify f.ty (.arrow a.ty mode latent resultTy) with
  | error cause =>
      have run' : inferAt sig k ctx locals eff (.app function argument .own .pure) store =
          .error ⟨[], .mismatch (store3.apply (.arrow a.ty mode latent resultTy))
            (store3.apply f.ty) cause⟩ := by
        rw [run3, MStore.unifyAt_eq_error unified]; rfl
      refine spec_error run' (.of_none fun v models ok e t typing => ?_)
      obtain ⟨_, _, _, _, _, contra, _⟩ := complete v models ok e t typing
      rw [unified] at contra
      cases contra
  | ok store4 =>
  have run' : inferAt sig k ctx locals eff (.app function argument .own .pure) store =
      .ok ⟨resultTy, .app f.elaboration a.elaboration .own .pure, store4,
        .node resultTy [f.types, a.types],
        ⟨[⟨[], mode, latent, a.ty, (argumentInfo sig ctx locals argument).1,
            (argumentInfo sig ctx locals argument).2, localTys sig ctx locals, eff, false,
            none⟩], [], []⟩ ++ f.pending.under .appFunction ++
          a.pending.under .appArgument⟩ := by
    rw [run3, MStore.unifyAt_eq_ok_iff.mpr unified]; rfl
  have later4 : Later k store3 store4 := Later.unify later3.safe fG3 arrowG unified
  have later34 := later3.trans later4
  have later24 := later2.trans later34
  have later := later1.trans later24
  have modeG4 : ModeG k store4 mode := modeG.later later4
  have latentG4 : EffG k store4 latent := latentG.later later4
  have aG4 : TyG k store4 a.ty := aG3.later later4
  have effG4 : EffG k store4 eff := pre.effG.later later
  have callGood : PendingGood sig store4
      ⟨[⟨[], mode, latent, a.ty, (argumentInfo sig ctx locals argument).1,
        (argumentInfo sig ctx locals argument).2, localTys sig ctx locals, eff, false,
        none⟩], [], []⟩ := by
    refine ⟨fun c h => ?_, by simp, by simp⟩
    obtain rfl := List.mem_singleton.mp h
    refine ⟨⟨⟨modeG4.allocated, modeG4.sorted, _, modeG4.wf⟩,
      ⟨latentG4.allocated, latentG4.sorted, _, latentG4.wf⟩,
      ⟨aG4.allocated, aG4.sorted⟩, fun ty m => ?_, ⟨effG4.allocated, effG4.sorted⟩, ?_,
        fun ty m => localTys_hasDb m⟩,
      ⟨fun d => (by cases d), fun via d => (by cases d)⟩⟩
    · exact localTys_good (pre.later later) m
    · intro lendable
      dsimp only at lendable ⊢
      cases argument with
      | var index =>
          simp only [argumentInfo, Bool.and_eq_true, decide_eq_true_eq] at lendable
          exact ⟨lendable.1, rfl⟩
      | _ => simp [argumentInfo] at lendable
  have anns : AnnsGood store4 (f.elaboration.anns ++ a.elaboration.anns) :=
    annsGood_append.mpr ⟨fpost.annsG.later later24, apost.annsG.later later34⟩
  have realize : ∀ (v : Valuation) note first second,
      first.length = f.pending.calls.length →
      Inferred.realize ⟨resultTy, .app f.elaboration a.elaboration .own .pure, store4,
        .node resultTy [f.types, a.types],
        ⟨[⟨[], mode, latent, a.ty, (argumentInfo sig ctx locals argument).1,
            (argumentInfo sig ctx locals argument).2, localTys sig ctx locals, eff, false,
            none⟩], [], []⟩ ++ f.pending.under .appFunction ++
          a.pending.under .appArgument⟩ v (note :: (first ++ second)) =
      .app (f.realize v first) (a.realize v second) note.1 (note.2.map .var) := by
    intro v note first second length
    have one : first.length = (f.elaboration.realize v).callCount := by
      rw [callCount_realize, length, fpost.callCount]
    have two : (f.pending.lambdas.map (·.mode.realize v)).length =
        (f.elaboration.realize v).lambdaCount := by
      rw [List.length_map, lambdaCount_realize, fpost.lambdaCount]
    unfold Inferred.realize
    simp only [lambdas_append, List.map_append, List.nil_append, Pending.under_eq,
      relabel_modes]
    change Expr.fill (.app (f.elaboration.realize v) (a.elaboration.realize v) .own .pure) _ _ = _
    obtain ⟨passing, via⟩ := note
    simp only [Expr.fill]
    rw [List.take_left' one, List.drop_left' one, List.take_left' two, List.drop_left' two]
  refine spec_ok run' (mk_post later (resultG.later later4) (by simpa [Expr.anns] using anns)
    ((callGood.append ((fGood.later later24).relabel _)).append
      ((aGood.later later34).relabel _))
    (by simp [calls_append, Pending.under_eq, relabel_calls_length, fpost.callCount,
      apost.callCount, Expr.callCount])
    (by simp [lambdas_append, Pending.under_eq, relabel_lambdas_length, fpost.lambdaCount,
      apost.lambdaCount, Expr.lambdaCount]) ?_ ?_ ?_)
  · intro v models notes ok pendingOk
    dsimp only at models pendingOk ⊢
    obtain ⟨front, second, rfl, frontLength, frontOk, aOk⟩ := ok_append.mp pendingOk
    obtain ⟨own, first, rfl, ownLength, callOk, fOk⟩ := ok_append.mp frontOk
    have fLength : first.length = f.pending.calls.length := by
      have := fOk.calls.length_eq
      rw [Pending.under_eq, relabel_calls_length] at this
      exact this.symm
    have fOk' : f.pending.Ok sig v first := (ok_relabel _).mp fOk
    have aOk' : a.pending.Ok sig v second := (ok_relabel _).mp aOk
    obtain ⟨note, rfl, noteOk⟩ : ∃ note, own = [note] ∧
        SemCall.Ok sig ⟨mode.realize v, latent.realize v, a.ty.realize v,
          (argumentInfo sig ctx locals argument).1,
          (argumentInfo sig ctx locals argument).2,
          semLocalTys sig (ctx.realize v) locals, eff.realize v⟩ note := by
      have calls := callOk.calls
      unfold CallsOk at calls
      dsimp only at calls
      cases calls with
      | cons h rest =>
          cases rest
          refine ⟨_, rfl, ?_⟩
          unfold PendingCall.realize at h
          dsimp only at h
          rwa [localTys_realize] at h
    have models3 := later4.models v models
    have modelsA := later3.models v models3
    have modelsF := later2.models v modelsA
    have fTyped := (fpost.sound v modelsF).2 first ok fOk'
    have aTyped := (apost.sound v modelsA).2 second ok aOk'
    have same := (MStore.unify_sound unified models).2
    change f.ty.realize v = Ty.arrow (a.ty.realize v) (mode.realize v)
      (latent.realize v) (resultTy.realize v) at same
    rw [same] at fTyped
    rw [show ([note] ++ first) ++ second = note :: (first ++ second) by simp,
      realize v note first second fLength]
    refine (typing_app_iff (pre.ctx_wf (later.models v models)) ok
      (by simpa [Ctx.realize] using pre.locals_le)).mpr
      ⟨_, _, _, _, _, note, fTyped, aTyped, ?_, rfl⟩
    rw [argumentInfo_realize]
    exact noteOk
  · intro v models notes length
    dsimp only at models length ⊢
    obtain ⟨front, second, rfl, frontLength, secondLength⟩ := split_notes length
    obtain ⟨own, first, rfl, ownLength, firstLength⟩ := split_notes frontLength
    obtain ⟨note, rfl⟩ : ∃ note, own = [note] := List.length_eq_one_iff.mp ownLength
    rw [checks_append frontLength, checks_append ownLength]
    simp only [Pending.under_eq, checks_relabel]
    rw [Pending.under_eq, relabel_calls_length] at firstLength secondLength
    have shape := realize v note first second firstLength
    simp only [Pending.under_eq] at shape
    rw [show ([note] ++ first) ++ second = note :: (first ++ second) by simp, shape]
    have models3 := later4.models v models
    have modelsA := later3.models v models3
    have fTyped := fpost.loose v (later2.models v modelsA) first firstLength
    have aTyped := apost.loose v modelsA second secondLength
    rw [(MStore.unify_sound unified models).2] at fTyped
    have typed := LooseTyping.app (note := note) fTyped aTyped
    rw [argumentInfo_realize, ← localTys_realize] at typed
    exact typed
  · intro v models ok e t typing
    obtain ⟨store4', v', note, notes1, notes2, unified', models', agree, ok1, ok2, callOk,
      elabEq, tyEq⟩ := complete v models ok e t typing
    rw [unified] at unified'
    cases unified'
    have length : notes1.length = f.pending.calls.length := ok1.calls.length_eq.symm
    refine ⟨v', note :: (notes1 ++ notes2), models', agree, ?_,
      (realize _ _ _ _ length).trans elabEq, tyEq⟩
    refine ok_append.mpr ⟨[note] ++ notes1, notes2, by simp, ?_, ok_append.mpr
      ⟨[note], notes1, rfl, rfl, ⟨?_, by simp, by simp⟩, (ok_relabel _).mpr ok1⟩,
      (ok_relabel _).mpr ok2⟩
    · simp [calls_append, Pending.under_eq, relabel_calls_length, length]
    · refine List.Forall₂.cons ?_ List.Forall₂.nil
      unfold PendingCall.realize
      dsimp only
      rw [localTys_realize]
      exact callOk

private theorem app_noted_spec {sig : Signature} {function argument : Source}
    {passing : SemMode} {via : Via Source}
    (noted : ¬ (passing = .own ∧ via = .pure)) :
    InferSpec sig k ctx locals eff (.app function argument passing via) store := by
  have run : inferAt sig k ctx locals eff (.app function argument passing via) store =
      .error (.here .elaborationOnly) := by
    unfold inferAt
    cases passing <;> cases via <;> first | rfl | exact absurd ⟨rfl, rfl⟩ noted
  refine spec_error run (.of_none fun v _ _ e t typing => ?_)
  cases typing <;> exact noted ⟨rfl, rfl⟩

/-! ## Match

`inferBranches` threads the store through the branches, so its specification
is `InferSpec` lifted to a list: each branch body is checked, one rigid level
deeper per existential of its constructor and with its fields
`fields[args ++ fresh levels]` in the context (`CtorDecl.fieldCtx`), against
`resultTy`. -/

private theorem modeG_own {k : Nat} {store : MStore} : ModeG k store .own := by
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> intro id h <;> simp [Mode.vars] at h

mutual
/-- A declared field, instantiated at types that inference holds, is one. -/
private theorem fieldG {k : Nat} {store : MStore} {args : List InfTy}
    (each : ∀ a ∈ args, TyG k store a) (field : SemTy)
    (scoped_ : field.Scoped 0 args.length 0 0) :
    TyG k store ((field.lift : InfTy).instantiate args [] []) := by
  cases field with
  | prim name =>
      change TyG k store (.prim name)
      exact tyG_closed trivial (by simp [Ty.typeVars]) (by simp [Ty.effectVars])
        (by simp [Ty.modeVars]) (by simp [Ty.vars])
  | con id => exact tyG_con
  | var v => exact v.elim
  | rigid l => exact absurd scoped_ (Nat.not_lt_zero l)
  | bvar i =>
      have lt : i < args.length := scoped_
      change TyG k store (args.getD i (.bvar i))
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
      exact each _ (List.getElem_mem lt)
  | app f a =>
      change TyG k store (.app ((f.lift : InfTy).instantiate args [] [])
        ((a.lift : InfTy).instantiate args [] []))
      exact tyG_app.mpr ⟨fieldG each f scoped_.1, fieldG each a scoped_.2⟩
  | arrow d m e c =>
      change TyG k store (.arrow ((d.lift : InfTy).instantiate args [] [])
        ((m.bind Empty.elim Empty.elim Empty.elim : InfMode).instantiate args [] [])
        ((e.lift : InfEff).instantiate args [] [])
        ((c.lift : InfTy).instantiate args [] []))
      obtain ⟨sd, sm, se, sc⟩ := scoped_
      refine tyG_arrow.mpr ⟨fieldG each d sd, ?_, fieldEffG each e se, fieldG each c sc⟩
      cases m with
      | borrow => exact modeG_borrow
      | own => exact modeG_own
      | bvar i => exact absurd sm (Nat.not_lt_zero i)
      | rigid l => exact absurd sm (Nat.not_lt_zero l)
      | var v => exact v.elim

private theorem fieldEffG {k : Nat} {store : MStore} {args : List InfTy}
    (each : ∀ a ∈ args, TyG k store a) (effect : SemEff)
    (scoped_ : effect.Scoped 0 args.length 0 0) :
    EffG k store ((effect.lift : InfEff).instantiate args [] []) := by
  cases effect with
  | pure => exact effG_pure
  | var v => exact v.elim
  | bvar i => exact absurd scoped_ (Nat.not_lt_zero i)
  | rigid l => exact absurd scoped_ (Nat.not_lt_zero l)
  | reads version =>
      change EffG k store (.reads ((version.lift : InfTy).instantiate args [] []))
      exact tyG_reads.mpr (fieldG each version scoped_)
end

private theorem field_realize (field : SemTy) (args : List InfTy) (v : Valuation) :
    ((field.lift : InfTy).instantiate args [] []).realize v =
      field.instantiate (args.map (·.realize v)) [] [] := by
  have vars : (field.lift : InfTy).vars = [] := Ty.vars_lift _
  rw [Ty.realize, Ty.instantiate_bind (rigids := 0) args [] [] (ty := (field.lift : InfTy))
    (f := v.ty) (g := v.eff) (h := v.mode) (by rw [vars]; simp) (by rw [vars]; simp)
    (by rw [vars]; simp), Ty.lift_bind, Ty.lift_self]
  rfl

private theorem rigidBlock_realize (k n : Nat) (v : Valuation) :
    (rigidBlock k n : List InfTy).map (·.realize v) = rigidBlock k n := by
  unfold rigidBlock
  rw [List.map_map]
  rfl

private theorem rigidBlock_tyG {k n : Nat} {store : MStore} :
    ∀ a ∈ (rigidBlock k n : List InfTy), TyG (k + n) store a := by
  intro a h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hi
  exact tyG_rigid (by omega)

private theorem apps_realize (head : InfTy) (args : List InfTy) (v : Valuation) :
    (Ty.apps head args).realize v =
      Ty.apps (head.realize v) (args.map (·.realize v)) := by
  induction args generalizing head with
  | nil => rfl
  | cons arg rest ih => exact ih (.app head arg)

/-- A branch, as the `match` rule types it. -/
private def BranchTyped (sig : Signature) (Det : LetCondition) (k : Nat) (ctx : Ctx Empty)
    (locals : Nat) (eff : SemEff) (decl : DataDecl) (args : List SemTy) (resultTy : SemTy)
    (branch : Pattern × Source) (elab0 : Pattern × Elab) : Prop :=
  elab0.1 = branch.1 ∧ ∀ ctor, decl.ctors[branch.1.ctor.index]? = some ctor →
    TypingWith sig Det (k + ctor.existentials)
      (ctor.fieldCtx args (rigidBlock k ctor.existentials) ++ ctx) (locals + ctor.fields.length)
      eff branch.2 elab0.2 resultTy

/-- The scrutinee's type arguments may be bound by patterns. -/
private def ArgsOk (sig : Signature) (args : List InfTy) (v : Valuation) : Prop :=
  ∀ a ∈ args, ¬ (a.realize v).Affine sig ∧ (a.realize v).ModesOk sig

/-- What a successful `inferBranches` run guarantees, given the scrutinee's
type arguments `args` and the shared `resultTy`. -/
private structure BranchesPost (sig : Signature) (k : Nat) (ctx : Ctx Nat) (locals : Nat)
    (eff : InfEff) (decl : DataDecl) (args : List InfTy) (resultTy : InfTy)
    (branches : List (Pattern × Source)) (store : MStore)
    (elabs : List (Pattern × Expr InfTy)) (store' : MStore) (pending : Pending) : Prop where
  later : Later k store store'
  anns : AnnsGood store' (Expr.annsBranches elabs)
  pendingGood : PendingGood sig store' pending
  callCount : pending.calls.length = Expr.callCountBranches elabs
  lambdaCount : pending.lambdas.length = Expr.lambdaCountBranches elabs
  sound : ∀ v, store'.Models v → ∀ notes, (ctx.realize v).ModesOk sig → ArgsOk sig args v →
    pending.Ok sig v notes →
    List.Forall₂ (BranchTyped sig (Determined sig) k (ctx.realize v) locals (eff.realize v) decl
        (args.map (·.realize v)) (resultTy.realize v)) branches
      (Expr.fillBranches (Expr.mapAnnBranches (·.realize v) elabs) notes
        (pending.lambdas.map (·.mode.realize v)))
  loose : ∀ v, store'.Models v → ∀ notes, notes.length = pending.calls.length →
    LooseBranches sig k (ctx.realize v) locals (eff.realize v) decl (args.map (·.realize v))
      (resultTy.realize v) branches
      (Expr.fillBranches (Expr.mapAnnBranches (·.realize v) elabs) notes
        (pending.lambdas.map (·.mode.realize v)))
      (pending.checks v notes)
  principal : ∀ v, store.Models v → (ctx.realize v).ModesOk sig → ArgsOk sig args v →
    ∀ branchesElab, List.Forall₂ (BranchTyped sig (fun _ _ _ _ _ _ _ => True) k (ctx.realize v)
        locals (eff.realize v) decl (args.map (·.realize v)) (resultTy.realize v)) branches
        branchesElab →
      ∃ v' notes, store'.Models v' ∧ Agree store.length v v' ∧ pending.Ok sig v' notes ∧
        Expr.fillBranches (Expr.mapAnnBranches (·.realize v') elabs) notes
          (pending.lambdas.map (·.mode.realize v')) = branchesElab

private def BranchesSpec (sig : Signature) (k : Nat) (ctx : Ctx Nat) (locals : Nat)
    (eff : InfEff) (decl : DataDecl) (args : List InfTy) (resultTy : InfTy)
    (branches : List (Pattern × Source)) (store : MStore) : Prop :=
  match inferBranches sig k ctx locals eff decl args resultTy branches store with
  | .ok result => BranchesPost sig k ctx locals eff decl args resultTy branches store
      result.1.1.1 result.1.1.2 result.2
  | .error error =>
      ∀ Det : LetCondition,
        (error.reason.IsAmbiguity → Expr.signaturesCompleteBranches branches = true ∨
          ∀ k ctx locals eff ann rhs scheme,
            Det k ctx locals eff ann rhs scheme → Settled sig k ctx locals eff ann rhs scheme) →
        ∀ v, store.Models v → (ctx.realize v).ModesOk sig → ArgsOk sig args v →
          ∀ branchesElab, ¬ List.Forall₂ (BranchTyped sig Det k
            (ctx.realize v) locals (eff.realize v) decl (args.map (·.realize v))
            (resultTy.realize v)) branches branchesElab

private theorem branches_spec {sig : Signature} {decl : DataDecl} {args : List InfTy}
    {resultTy : InfTy} {branches : List (Pattern × Source)}
    (bodies : ∀ branch ∈ branches, ∀ {k ctx locals eff store},
      InferPre k ctx locals eff store → InferSpec sig k ctx locals eff branch.2 store)
    (declWF : ∀ ctor ∈ decl.ctors, ∀ field ∈ ctor.fields,
      field.Scoped 0 (decl.params + ctor.existentials) 0 0)
    (declOk : ∀ ctor ∈ decl.ctors, ∀ field ∈ ctor.fields, field.ModesOk sig)
    (arity : args.length = decl.params)
    (indices : ∀ branch ∈ branches, branch.1.ctor.index < decl.ctors.length)
    (pre : InferPre k ctx locals eff store)
    (argsG : ∀ a ∈ args, TyG k store a) (resultG : TyG k store resultTy) :
    BranchesSpec sig k ctx locals eff decl args resultTy branches store := by
  induction branches generalizing store with
  | nil =>
      unfold BranchesSpec
      have run : inferBranches sig k ctx locals eff decl args resultTy [] store =
          .ok ((([], store), []), .empty) := by
        unfold inferBranches; rfl
      rw [run]
      refine ⟨Later.refl pre.safe, by simp [AnnsGood, Expr.annsBranches], PendingGood.empty,
        rfl, rfl, ?_, ?_, ?_⟩
      · intro v _ notes _ _ _
        exact .nil
      · intro v _ notes length
        obtain rfl : notes = [] := List.eq_nil_of_length_eq_zero length
        exact .nil
      · intro v models _ _ branchesElab typed
        cases typed
        exact ⟨v, [], models, fun _ _ => rfl, ok_empty.mpr rfl, rfl⟩
  | cons head rest ih =>
      obtain ⟨pattern, body⟩ := head
      have index : pattern.ctor.index < decl.ctors.length :=
        indices (pattern, body) List.mem_cons_self
      obtain ⟨ctor, hctor⟩ : ∃ ctor, decl.ctors[pattern.ctor.index]? = some ctor :=
        ⟨_, List.getElem?_eq_getElem index⟩
      have ctorMem := List.mem_of_getElem? hctor
      generalize hfields : (ctor.fields.map fun field =>
        (field.lift : InfTy).instantiate (args ++ rigidBlock k ctor.existentials) [] []) =
        fieldTys
      have fieldsG : ∀ ty ∈ fieldTys, TyG (k + ctor.existentials) store ty := by
        intro ty h
        rw [← hfields] at h
        obtain ⟨field, mem, rfl⟩ := List.mem_map.mp h
        refine fieldG (fun a m => ?_) field ?_
        · rcases List.mem_append.mp m with m | m
          · exact (argsG a m).later (Later.refl (k := k) pre.safe) (by omega)
          · exact rigidBlock_tyG a m
        · have : (args ++ (rigidBlock k ctor.existentials : List InfTy)).length =
              decl.params + ctor.existentials := by
            simp [rigidBlock, arity]
          rw [this]
          exact declWF ctor ctorMem field mem
      have fieldsLength : fieldTys.length = ctor.fields.length := by
        rw [← hfields, List.length_map]
      have preDeep := pre.deeper (Nat.le_add_right k ctor.existentials)
      have preBody : InferPre (k + ctor.existentials) ((fieldTys.map .mono).reverse ++ ctx)
          (locals + ctor.fields.length) eff store := by
        have member : ∀ scheme ∈ (fieldTys.map Scheme.mono).reverse,
            ∃ ty ∈ fieldTys, scheme = .mono ty := by
          intro scheme h
          rw [List.mem_reverse] at h
          obtain ⟨ty, mem, rfl⟩ := List.mem_map.mp h
          exact ⟨ty, mem, rfl⟩
        refine ⟨pre.safe, ?_, ?_, ?_, ?_, ?_, preDeep.effWF, preDeep.effAllocated,
          preDeep.effLevels, preDeep.effSorted⟩
        · intro scheme h
          rcases List.mem_append.mp h with h | h
          · obtain ⟨ty, mem, rfl⟩ := member _ h
            exact (fieldsG ty mem).wf
          · exact preDeep.ctxWF _ h
        · intro scheme h
          rcases List.mem_append.mp h with h | h
          · obtain ⟨ty, mem, rfl⟩ := member _ h
            exact (fieldsG ty mem).allocated
          · exact preDeep.ctxAllocated _ h
        · intro scheme h
          rcases List.mem_append.mp h with h | h
          · obtain ⟨ty, mem, rfl⟩ := member _ h
            exact (fieldsG ty mem).levels
          · exact preDeep.ctxLevels _ h
        · intro scheme h
          rcases List.mem_append.mp h with h | h
          · obtain ⟨ty, mem, rfl⟩ := member _ h
            exact (fieldsG ty mem).sorted
          · exact preDeep.ctxSorted _ h
        · have := pre.locals_le
          simp [fieldsLength]
          omega
      have ctxReal : ∀ v : Valuation,
          Ctx.realize ((fieldTys.map .mono).reverse ++ ctx) v =
            ctor.fieldCtx (args.map (·.realize v)) (rigidBlock k ctor.existentials) ++
              ctx.realize v := by
        intro v
        unfold Ctx.realize CtorDecl.fieldCtx
        rw [List.map_append, List.map_reverse, List.map_map, ← hfields, List.map_map]
        congr 2
        apply List.map_congr_left
        intro field _
        simp only [Function.comp_apply, Scheme.realize_mono]
        rw [field_realize, List.map_append, rigidBlock_realize]
      have bodyCtxOk : ∀ v : Valuation, (ctx.realize v).ModesOk sig → ArgsOk sig args v →
          (Ctx.realize ((fieldTys.map .mono).reverse ++ ctx) v).ModesOk sig := by
        intro v ok argsOk scheme h
        rw [ctxReal] at h
        rcases List.mem_append.mp h with h | h
        · simp only [CtorDecl.fieldCtx, List.mem_reverse, List.mem_map] at h
          obtain ⟨field, mem, rfl⟩ := h
          refine Ty.modesOk_instantiate (fun a m => ?_) (fun a m => ?_)
            (declOk ctor ctorMem field mem)
          all_goals
            rcases List.mem_append.mp m with m | m
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp m
            exact (argsOk b hb).1
          · simp only [rigidBlock, List.mem_map] at m
            obtain ⟨_, _, rfl⟩ := m
            simp [Ty.Affine, Ty.head?]
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp m
            exact (argsOk b hb).2
          · simp only [rigidBlock, List.mem_map] at m
            obtain ⟨_, _, rfl⟩ := m
            simp [Ty.ModesOk]
        · exact ok _ h
      have run : inferBranches sig k ctx locals eff decl args resultTy
            ((pattern, body) :: rest) store =
          ((inferAt sig (k + ctor.existentials) ((fieldTys.map .mono).reverse ++ ctx)
            (locals + ctor.fields.length) eff body store).mapError
            (InferError.under (.matchBranch 0))) >>= fun r =>
          (r.store.unifyAt [.matchBranch 0] r.ty resultTy) >>= fun unified =>
          ((inferBranches sig k ctx locals eff decl args resultTy rest unified).mapError
            InferError.nextBranch) >>= fun x =>
          pure ((((pattern, r.elaboration) :: x.1.1.1, x.1.1.2),
              .node resultTy (fieldTys.map (.node · []) ++ [r.types]) :: x.1.2),
            r.pending.under (.matchBranch 0) ++ x.2.nextBranch) := by
        conv_lhs => unfold inferBranches
        rw [hctor, ← hfields]
        rfl
      have realEff : ∀ (a b : Valuation), Agree store.length a b →
          eff.realize b = eff.realize a := fun _ _ h => eff_agree pre.effAllocated h
      rcases spec_cases (bodies (pattern, body) List.mem_cons_self preBody) with
        ⟨r, bodyRun, post⟩ | ⟨error, bodyRun, fails⟩
      swap
      · dsimp only at bodyRun fails
        have run' : inferBranches sig k ctx locals eff decl args resultTy
            ((pattern, body) :: rest) store = .error (error.under (.matchBranch 0)) := by
          rw [run, bodyRun]; rfl
        unfold BranchesSpec
        rw [run']
        refine fun Det strict v models ok argsOk branchesElab typed => ?_
        have none := fails Det fun h => (strict h).imp_left fun complete => by
          simp only [Expr.signaturesCompleteBranches, Bool.and_eq_true] at complete
          tauto
        cases typed with
        | cons headTyped _ =>
            have typing := headTyped.2 ctor hctor
            rw [← ctxReal] at typing
            exact none v models (bodyCtxOk v ok argsOk) _ _ typing
      dsimp only at bodyRun post
      have laterBody : Later k store r.store := post.later'.shallower (Nat.le_add_right _ _)
      have resultG' : TyG k r.store resultTy := resultG.later laterBody
      have bodyG : TyG (k + ctor.existentials) r.store r.ty := post.tyG
      have bodyGood := post.pendingG
      -- a typing of this branch solves its unification
      have complete : ∀ v, store.Models v → (ctx.realize v).ModesOk sig → ArgsOk sig args v →
          ∀ bodyElab, TypingWith sig (fun _ _ _ _ _ _ _ => True) (k + ctor.existentials)
            (ctor.fieldCtx (args.map (·.realize v)) (rigidBlock k ctor.existentials) ++
              ctx.realize v) (locals + ctor.fields.length) (eff.realize v) body bodyElab
            (resultTy.realize v) →
          ∃ unified v' notes, r.store.unify r.ty resultTy = .ok unified ∧ unified.Models v' ∧
            Agree store.length v v' ∧ r.pending.Ok sig v' notes ∧
            r.realize v' notes = bodyElab := by
        intro v models ok argsOk bodyElab typing
        rw [← ctxReal] at typing
        obtain ⟨v1, notes, models1, agree1, bodyOk, elabEq, tyEq⟩ :=
          post.principal v models (bodyCtxOk v ok argsOk) _ _ typing
        have resultReal := (ty_agree resultG.allocated agree1).trans rfl
        obtain ⟨unified, run4, models4⟩ := MStore.unify_complete post.safe bodyG.allocated
          resultG'.allocated bodyG.sorted resultG'.sorted models1 (tyEq.trans resultReal.symm)
        exact ⟨unified, v1, notes, run4, models4, agree1, bodyOk, elabEq⟩
      cases unified : r.store.unify r.ty resultTy with
      | error cause =>
          have run' : inferBranches sig k ctx locals eff decl args resultTy
              ((pattern, body) :: rest) store = .error ⟨[.matchBranch 0],
                .mismatch (r.store.apply resultTy) (r.store.apply r.ty) cause⟩ := by
            rw [run, bodyRun]
            show (r.store.unifyAt [.matchBranch 0] r.ty resultTy >>= _) = _
            rw [MStore.unifyAt_eq_error unified]; rfl
          unfold BranchesSpec
          rw [run']
          refine fun Det _ v models ok argsOk branchesElab typed => ?_
          cases typed with
          | cons headTyped _ =>
              obtain ⟨_, _, _, contra, _⟩ :=
                complete v models ok argsOk _ (TypingWith.plain (headTyped.2 ctor hctor))
              rw [unified] at contra
              cases contra
      | ok store2 =>
      have later2 : Later k r.store store2 := Later.unify post.safe bodyG resultG' unified
      have later02 : Later k store store2 := laterBody.trans later2
      have restSpec := ih (store := store2)
        (fun b m => bodies b (List.mem_cons_of_mem _ m))
        (fun b m => indices b (List.mem_cons_of_mem _ m))
        (pre.later later02) (fun a m => (argsG a m).later later02) (resultG.later later02)
      have argsAgree : ∀ (a b : Valuation), Agree store.length a b → ArgsOk sig args a →
          ArgsOk sig args b := by
        intro a b agree h x m
        rw [ty_agree (argsG x m).allocated agree]
        exact h x m
      have argsMap : ∀ (a b : Valuation), Agree store.length a b →
          args.map (·.realize b) = args.map (·.realize a) := fun a b agree =>
        List.map_congr_left fun x m => ty_agree (argsG x m).allocated agree
      -- a typing of all the branches, as far as the rest
      have restChain : ∀ Det : LetCondition, ∀ v, store.Models v → (ctx.realize v).ModesOk sig → ArgsOk sig args v →
          ∀ bodyElab restElab,
          TypingWith sig (fun _ _ _ _ _ _ _ => True) (k + ctor.existentials)
            (ctor.fieldCtx (args.map (·.realize v)) (rigidBlock k ctor.existentials) ++
              ctx.realize v) (locals + ctor.fields.length) (eff.realize v) body bodyElab
            (resultTy.realize v) →
          List.Forall₂ (BranchTyped sig Det k (ctx.realize v) locals
            (eff.realize v) decl (args.map (·.realize v)) (resultTy.realize v)) rest restElab →
          ∃ v' notes, store2.Models v' ∧ Agree store.length v v' ∧ r.pending.Ok sig v' notes ∧
            r.realize v' notes = bodyElab ∧ (ctx.realize v').ModesOk sig ∧ ArgsOk sig args v' ∧
            List.Forall₂ (BranchTyped sig Det k (ctx.realize v') locals
              (eff.realize v') decl (args.map (·.realize v')) (resultTy.realize v')) rest
              restElab := by
        intro Det v models ok argsOk bodyElab restElab typing restTyped
        obtain ⟨store2', v1, notes, unified', models1, agree1, bodyOk, elabEq⟩ :=
          complete v models ok argsOk bodyElab typing
        rw [unified] at unified'
        cases unified'
        refine ⟨v1, notes, models1, agree1, bodyOk, elabEq, by rwa [pre.ctx_agree agree1],
          argsAgree _ _ agree1 argsOk, ?_⟩
        rw [pre.ctx_agree agree1, realEff _ _ agree1, argsMap _ _ agree1,
          ty_agree resultG.allocated agree1]
        exact restTyped
      unfold BranchesSpec at restSpec
      cases restRun : inferBranches sig k ctx locals eff decl args resultTy rest store2 with
      | error error =>
          rw [restRun] at restSpec
          have run' : inferBranches sig k ctx locals eff decl args resultTy
              ((pattern, body) :: rest) store = .error error.nextBranch := by
            rw [run, bodyRun]
            show (r.store.unifyAt [.matchBranch 0] r.ty resultTy >>= _) = _
            rw [MStore.unifyAt_eq_ok_iff.mpr unified]
            show (((inferBranches sig k ctx locals eff decl args resultTy rest store2).mapError
              InferError.nextBranch) >>= _) = _
            rw [restRun]; rfl
          unfold BranchesSpec
          rw [run']
          refine fun Det strict v models ok argsOk branchesElab typed => ?_
          have none := restSpec Det fun h => (strict h).imp_left fun complete => by
            simp only [Expr.signaturesCompleteBranches, Bool.and_eq_true] at complete
            tauto
          cases typed with
          | cons headTyped restTyped =>
              obtain ⟨v1, _, models1, _, _, _, ok1, argsOk1, restTyped1⟩ :=
                restChain Det v models ok argsOk _ _ (TypingWith.plain (headTyped.2 ctor hctor))
                  restTyped
              exact none v1 models1 ok1 argsOk1 _ restTyped1
      | ok x =>
      rw [restRun] at restSpec
      have run' : inferBranches sig k ctx locals eff decl args resultTy
          ((pattern, body) :: rest) store = .ok ((((pattern, r.elaboration) :: x.1.1.1, x.1.1.2),
              .node resultTy (fieldTys.map (.node · []) ++ [r.types]) :: x.1.2),
            r.pending.under (.matchBranch 0) ++ x.2.nextBranch) := by
        rw [run, bodyRun]
        show (r.store.unifyAt [.matchBranch 0] r.ty resultTy >>= _) = _
        rw [MStore.unifyAt_eq_ok_iff.mpr unified]
        show (((inferBranches sig k ctx locals eff decl args resultTy rest store2).mapError
          InferError.nextBranch) >>= _) = _
        rw [restRun]; rfl
      unfold BranchesSpec
      rw [run']
      dsimp only
      have later3 := restSpec.later
      have later13 := later2.trans later3
      have later := laterBody.trans later13
      have anns : AnnsGood x.1.1.2 (r.elaboration.anns ++ Expr.annsBranches x.1.1.1) :=
        annsGood_append.mpr ⟨post.annsG.later later13, restSpec.anns⟩
      have realize : ∀ (v : Valuation) first second, first.length = r.pending.calls.length →
          Expr.fillBranches
            (Expr.mapAnnBranches (·.realize v) ((pattern, r.elaboration) :: x.1.1.1))
            (first ++ second)
            ((r.pending.under (.matchBranch 0) ++ x.2.nextBranch).lambdas.map
              (·.mode.realize v)) =
          (pattern, r.realize v first) ::
            Expr.fillBranches (Expr.mapAnnBranches (·.realize v) x.1.1.1) second
              (x.2.lambdas.map (·.mode.realize v)) := by
        intro v first second length
        have one : first.length = (r.elaboration.realize v).callCount := by
          rw [callCount_realize, length, post.callCount]
        have two : (r.pending.lambdas.map (·.mode.realize v)).length =
            (r.elaboration.realize v).lambdaCount := by
          rw [List.length_map, lambdaCount_realize, post.lambdaCount]
        simp only [lambdas_append, List.map_append, Pending.under_eq, Pending.nextBranch_eq,
          relabel_modes]
        change Expr.fillBranches ((pattern, r.elaboration.realize v) ::
          Expr.mapAnnBranches (·.realize v) x.1.1.1) _ _ = _
        simp only [Expr.fillBranches]
        rw [List.take_left' one, List.drop_left' one, List.take_left' two, List.drop_left' two]
        rfl
      refine ⟨later, anns, ((bodyGood.later later13).relabel _).append
        (restSpec.pendingGood.relabel _), ?_, ?_, ?_, ?_, ?_⟩
      · simp only [calls_append, Pending.under_eq, Pending.nextBranch_eq, List.length_append,
          relabel_calls_length, post.callCount, restSpec.callCount, Expr.callCountBranches]
      · simp only [lambdas_append, Pending.under_eq, Pending.nextBranch_eq, List.length_append,
          relabel_lambdas_length, post.lambdaCount, restSpec.lambdaCount,
          Expr.lambdaCountBranches]
      · intro v models notes ok argsOk pendingOk
        obtain ⟨first, second, rfl, length, bodyOk, restOk⟩ := ok_append.mp pendingOk
        rw [Pending.under_eq, relabel_calls_length] at length
        have bodyOk' : r.pending.Ok sig v first := (ok_relabel _).mp bodyOk
        have restOk' : x.2.Ok sig v second := (ok_relabel _).mp restOk
        have models2 := later3.models v models
        have models1 := later2.models v models2
        have bodyTyped := (post.sound v models1).2 first (bodyCtxOk v ok argsOk) bodyOk'
        rw [ctxReal, (MStore.unify_sound unified models2).2] at bodyTyped
        rw [realize v first second length]
        refine .cons ⟨rfl, fun ctor' found => ?_⟩
          (restSpec.sound v models second ok argsOk restOk')
        obtain rfl : ctor = ctor' := Option.some.inj (hctor.symm.trans found)
        exact bodyTyped
      · intro v models notes length
        dsimp only at length ⊢
        obtain ⟨first, second, rfl, firstLength, secondLength⟩ := split_notes length
        rw [checks_append firstLength]
        rw [Pending.under_eq, relabel_calls_length] at firstLength
        rw [Pending.nextBranch_eq, relabel_calls_length] at secondLength
        have models2 := later3.models v models
        have bodyTyped := post.loose v (later2.models v models2) first firstLength
        rw [ctxReal, (MStore.unify_sound unified models2).2] at bodyTyped
        rw [realize v first second firstLength]
        rw [Pending.under_eq, Pending.nextBranch_eq, checks_relabel, checks_relabel]
        exact .cons hctor bodyTyped (restSpec.loose v models second secondLength)
      · intro v models ok argsOk branchesElab typed
        cases typed with
        | @cons _ elabHead _ restElab headTyped restTyped =>
            obtain ⟨pattern', bodyElab⟩ := elabHead
            obtain rfl : pattern' = pattern := headTyped.1
            obtain ⟨v1, first, models1, agree1, bodyOk, elabEq, ok1, argsOk1, restTyped1⟩ :=
              restChain _ v models ok argsOk _ _ (headTyped.2 ctor hctor) restTyped
            obtain ⟨v2, second, models2, agree2, restOk, restEq⟩ :=
              restSpec.principal v1 models1 ok1 argsOk1 _ restTyped1
            have agree12 : Agree r.store.length v1 v2 :=
              fun id h => agree2 id (Nat.lt_of_lt_of_le h later2.grows)
            have bodyOk2 := ok_agree bodyGood agree12 bodyOk
            have length : first.length = r.pending.calls.length := bodyOk.calls.length_eq.symm
            refine ⟨v2, first ++ second, models2,
              agree_trans agree1 agree2 later02.grows,
              ok_append.mpr ⟨first, second, rfl,
                by rw [Pending.under_eq, relabel_calls_length, length],
                (ok_relabel _).mpr bodyOk2, (ok_relabel _).mpr restOk⟩, ?_⟩
            rw [realize v2 first second length, restEq]
            congr 2
            show r.realize v2 first = bodyElab
            refine Eq.trans ?_ elabEq
            unfold Inferred.realize
            rw [expr_agree post.annsG agree12, modes_agree bodyGood agree12]

private theorem forall₂_branchTyped_iff {sig : Signature} {Det : LetCondition} {k : Nat}
    {ctx : Ctx Empty} {locals : Nat} {eff : SemEff} {decl : DataDecl} {args : List SemTy}
    {resultTy : SemTy} {branches : List (Pattern × Source)}
    {branchesElab : List (Pattern × Elab)} :
    List.Forall₂ (BranchTyped sig Det k ctx locals eff decl args resultTy) branches
        branchesElab ↔
      branchesElab.map (·.1) = branches.map (·.1) ∧
        ∀ (i : Nat) pattern body bodyElab ctor,
          branches[i]? = some (pattern, body) →
          branchesElab[i]? = some (pattern, bodyElab) →
          decl.ctors[pattern.ctor.index]? = some ctor →
          TypingWith sig Det (k + ctor.existentials)
            (ctor.fieldCtx args (rigidBlock k ctor.existentials) ++ ctx)
            (locals + ctor.fields.length) eff body bodyElab resultTy := by
  induction branches generalizing branchesElab with
  | nil =>
      constructor
      · intro h
        cases h
        exact ⟨rfl, fun i _ _ _ _ h => by simp at h⟩
      · rintro ⟨aligned, _⟩
        obtain rfl : branchesElab = [] := List.map_eq_nil_iff.mp aligned
        exact .nil
  | cons head rest ih =>
      constructor
      · intro h
        cases h with
        | @cons _ elabHead _ restElab headTyped restTyped =>
            obtain ⟨aligned, typed⟩ := ih.mp restTyped
            refine ⟨by simp [headTyped.1, aligned], fun i pattern body bodyElab ctor hb he hc => ?_⟩
            cases i with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hb he
                subst hb he
                exact headTyped.2 ctor hc
            | succ i =>
                exact typed i pattern body bodyElab ctor (by simpa using hb) (by simpa using he) hc
      · rintro ⟨aligned, typed⟩
        cases branchesElab with
        | nil => simp at aligned
        | cons elabHead restElab =>
            simp only [List.map_cons, List.cons.injEq] at aligned
            obtain ⟨first, aligned⟩ := aligned
            obtain ⟨pattern, body⟩ := head
            obtain ⟨pattern', bodyElab⟩ := elabHead
            dsimp only at first
            subst first
            refine .cons ⟨rfl, fun ctor hc => typed 0 _ _ _ ctor rfl rfl hc⟩
              (ih.mpr ⟨aligned, fun i p b e c hb he hc =>
                typed (i + 1) p b e c (by simpa using hb) (by simpa using he) hc⟩)

private theorem match_spec {sig : Signature} {scrutinee : Source}
    {branches : List (Pattern × Source)}
    (scrutineeSpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff scrutinee store)
    (bodies : ∀ branch ∈ branches, ∀ {k ctx locals eff store},
      InferPre k ctx locals eff store → InferSpec sig k ctx locals eff branch.2 store)
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.match scrutinee branches) store := by
  cases hhead : branches.head? with
  | none =>
      have run : inferAt sig k ctx locals eff (.match scrutinee branches) store =
          .error (.here .emptyMatch) := by
        unfold inferAt; rw [hhead]; rfl
      refine spec_error run (.of_none fun v _ _ e t typing => ?_)
      cases typing with
      | «match» _ _ _ _ nonempty _ _ _ _ _ =>
          exact nonempty (List.head?_eq_none_iff.mp hhead)
  | some first =>
  obtain ⟨firstPattern, firstBody⟩ := first
  have firstMem : (firstPattern, firstBody) ∈ branches := List.mem_of_head? hhead
  have firstMem' : firstPattern ∈ branches.map (·.1) :=
    List.mem_map.mpr ⟨_, firstMem, rfl⟩
  cases hdata : sig.data? firstPattern.ctor.type with
  | none =>
      have run : inferAt sig k ctx locals eff (.match scrutinee branches) store =
          .error ⟨[.matchBranch 0], .unknownType⟩ := by
        unfold inferAt; rw [hhead]
        simp only [Option.getDM, pure_bind]
        rw [hdata]; rfl
      refine spec_error run (.of_none fun v _ _ e t typing => ?_)
      cases typing with
      | «match» _ found _ _ _ patterns _ _ _ _ =>
          rw [(patterns _ firstMem').1, found] at hdata
          cases hdata
  | some decl =>
  obtain ⟨_, declWF, closed⟩ := Signature.data?_eq_some hdata
  by_cases ctors : branches.all (fun branch =>
      branch.1.ctor.type == firstPattern.ctor.type &&
        decide (branch.1.ctor.index < decl.ctors.length)) = true
  swap
  · have run : ∃ error, inferAt sig k ctx locals eff (.match scrutinee branches) store =
        .error error := by
      unfold inferAt; rw [hhead]
      simp only [Option.getDM, pure_bind]
      rw [hdata]
      try simp only [pure_bind]
      rw [if_pos ctors]
      exact ⟨_, rfl⟩
    obtain ⟨error, run⟩ := run
    refine spec_error run (.of_none fun v _ _ e t typing => ?_)
    cases typing with
    | «match» _ found _ _ _ patterns _ _ _ _ =>
        have type := (patterns _ firstMem').1
        refine ctors (List.all_eq_true.mpr fun branch mem => ?_)
        have h := patterns branch.1 (List.mem_map.mpr ⟨_, mem, rfl⟩)
        rw [← type, hdata] at found
        cases found
        simp [h.1, h.2, type]
  by_cases arities : branches.all (fun branch =>
      decl.ctors[branch.1.ctor.index]?.all fun ctor =>
        branch.1.binders == ctor.fields.length) = true
  swap
  · have run : ∃ error, inferAt sig k ctx locals eff (.match scrutinee branches) store =
        .error error := by
      unfold inferAt; rw [hhead]
      simp only [Option.getDM, pure_bind]
      rw [hdata]
      try simp only [pure_bind]
      rw [if_neg (not_not_intro ctors)]
      try simp only [pure_bind]
      rw [if_pos arities]
      exact ⟨_, rfl⟩
    obtain ⟨error, run⟩ := run
    refine spec_error run (.of_none fun v _ _ e t typing => ?_)
    cases typing with
    | «match» _ found _ _ _ patterns binders _ _ _ =>
        have type := (patterns _ firstMem').1
        rw [← type, hdata] at found
        cases found
        refine arities (List.all_eq_true.mpr fun branch mem => ?_)
        cases hc : decl.ctors[branch.1.ctor.index]? with
        | none => rfl
        | some ctor =>
            simp [binders branch.1 (List.mem_map.mpr ⟨_, mem, rfl⟩) ctor hc]
  have indices : ∀ branch ∈ branches, branch.1.ctor.type = firstPattern.ctor.type ∧
      branch.1.ctor.index < decl.ctors.length := by
    intro branch mem
    have := List.all_eq_true.mp ctors branch mem
    simpa using this
  have binderCounts : ∀ pattern ∈ branches.map (·.1), ∀ ctor,
      decl.ctors[pattern.ctor.index]? = some ctor → pattern.binders = ctor.fields.length := by
    intro pattern mem' ctor hc
    obtain ⟨branch, mem, rfl⟩ := List.mem_map.mp mem'
    have := List.all_eq_true.mp arities branch mem
    rw [hc] at this
    simpa using this
  have patternsOk : ∀ pattern ∈ branches.map (·.1),
      pattern.ctor.type = firstPattern.ctor.type ∧ pattern.ctor.index < decl.ctors.length := by
    intro pattern mem'
    obtain ⟨branch, mem, rfl⟩ := List.mem_map.mp mem'
    exact indices branch mem
  have nonempty : branches ≠ [] := List.ne_nil_of_mem firstMem
  have run : inferAt sig k ctx locals eff (.match scrutinee branches) store =
      ((inferAt sig k ctx locals eff scrutinee store).mapError
        (InferError.under .matchScrutinee)) >>= fun s =>
      ((s.store.freshMany k decl.params).2.unifyAt [.matchScrutinee] s.ty
        (Ty.apps (.con firstPattern.ctor.type) (s.store.freshMany k decl.params).1))
      >>= fun unified =>
      (inferBranches sig k ctx locals eff decl (s.store.freshMany k decl.params).1
        (unified.fresh k).1 branches (unified.fresh k).2) >>= fun x =>
      pure ⟨(unified.fresh k).1, .match s.elaboration x.1.1.1, x.1.1.2,
        .node (unified.fresh k).1 (s.types :: x.1.2),
        .instance (s.store.freshMany k decl.params).1 ++
          s.pending.under .matchScrutinee ++ x.2⟩ := by
    conv_lhs => unfold inferAt
    rw [hhead]
    simp only [Option.getDM, pure_bind]
    rw [hdata]
    try simp only [pure_bind]
    rw [if_neg (not_not_intro ctors)]
    try simp only [pure_bind]
    rw [if_neg (not_not_intro arities)]
    try rfl
  -- what a typing of the match gives
  have invert : ∀ (Det : LetCondition) (v : Valuation), store.Models v → (ctx.realize v).ModesOk sig → ∀ e t,
      TypingWith sig Det k (ctx.realize v) locals (eff.realize v) (.match scrutinee branches) e t →
      ∃ args scrutineeElab branchesElab,
        TypingWith sig Det k (ctx.realize v) locals (eff.realize v) scrutinee scrutineeElab
          (Ty.apps (.con firstPattern.ctor.type) args) ∧
        args.length = decl.params ∧ (∀ a ∈ args, a.WF k ∧ ¬ a.Affine sig ∧ a.ModesOk sig) ∧
        List.Forall₂ (BranchTyped sig Det k (ctx.realize v) locals
          (eff.realize v) decl args t) branches branchesElab ∧
        t.WF k ∧ e = .match scrutineeElab branchesElab := by
    intro Det v models ok e t typing
    cases typing with
    | «match» scrutTyping found length notAffine _ patterns _ aligned typed resultWF =>
        have type_eq := (patterns _ firstMem').1
        subst type_eq
        rw [hdata] at found
        cases found
        have argsWF := (Ty.apps_wf.mp (TypingWith.regular (pre.ctx_wf models) scrutTyping)).2
        exact ⟨_, _, _, scrutTyping, length, fun a m => ⟨argsWF a m, notAffine a m,
          (Ty.apps_modesOk.mp (TypingWith.modesOk ok scrutTyping)).2 a m⟩,
          forall₂_branchTyped_iff.mpr ⟨aligned, typed⟩, resultWF, rfl⟩
  rcases spec_cases (scrutineeSpec pre) with ⟨s, sRun, post⟩ | ⟨error, sRun, fails⟩
  swap
  · have run' : inferAt sig k ctx locals eff (.match scrutinee branches) store =
        .error (error.under .matchScrutinee) := by
      rw [run, sRun]; rfl
    refine spec_error run' ?_
    refine fun Det strict v models ok e t typing => ?_
    have none := fails Det fun h => (strict h).imp_left fun complete => by
      simp only [Expr.signaturesComplete, Bool.and_eq_true] at complete
      tauto
    obtain ⟨_, _, _, scrutTyping, _⟩ := invert Det v models ok e t typing
    exact none v models ok _ _ scrutTyping
  rcases hmany : s.store.freshMany k decl.params with ⟨args, store1⟩
  have argsFacts := MStore.freshMany_wf (store := s.store) (level := k) (count := decl.params)
    (k := k)
  rw [hmany] at argsFacts
  have argsLength : args.length = decl.params := by
    have := congrArg (fun p => p.1.length) hmany
    simpa [MStore.freshMany_fst] using this.symm
  have argsG : ∀ a ∈ args, TyG k store1 a := fun a m =>
    ⟨(argsFacts a m).1, (argsFacts a m).2.1, (argsFacts a m).2.2.1, (argsFacts a m).2.2.2⟩
  have laterS := post.later'
  have later1 : Later k s.store store1 := by
    have eq := MStore.freshMany_snd s.store k decl.params
    rw [hmany] at eq
    dsimp only at eq
    subst eq
    exact Later.block post.safe _ _
  have scrutG : TyG k store1 s.ty := post.tyG.later later1
  have appsG : TyG k store1 (Ty.apps (.con firstPattern.ctor.type) args) :=
    tyG_apps tyG_con argsG
  rw [sRun] at run
  change inferAt sig k ctx locals eff (.match scrutinee branches) store =
    ((s.store.freshMany k decl.params).2.unifyAt [.matchScrutinee] s.ty
        (Ty.apps (.con firstPattern.ctor.type) (s.store.freshMany k decl.params).1))
      >>= fun unified =>
      (inferBranches sig k ctx locals eff decl (s.store.freshMany k decl.params).1
        (unified.fresh k).1 branches (unified.fresh k).2) >>= fun x =>
      pure ⟨(unified.fresh k).1, .match s.elaboration x.1.1.1, x.1.1.2,
        .node (unified.fresh k).1 (s.types :: x.1.2),
        .instance (s.store.freshMany k decl.params).1 ++
          s.pending.under .matchScrutinee ++ x.2⟩ at run
  rw [hmany] at run
  dsimp only at run
  have scrutGood := post.pendingG
  -- a typing of the match solves the unification
  have complete : ∀ (Det : LetCondition) (v : Valuation), store.Models v → (ctx.realize v).ModesOk sig → ∀ e t,
      TypingWith sig Det k (ctx.realize v) locals (eff.realize v) (.match scrutinee branches) e t →
      ∃ unified v' notes scrutineeElab branchesElab,
        store1.unify s.ty (Ty.apps (.con firstPattern.ctor.type) args) = .ok unified ∧
        unified.Models v' ∧ Agree store.length v v' ∧ s.pending.Ok sig v' notes ∧
        s.realize v' notes = scrutineeElab ∧ ArgsOk sig args v' ∧ t.WF k ∧
        List.Forall₂ (BranchTyped sig Det k (ctx.realize v') locals
          (eff.realize v') decl (args.map (·.realize v')) t) branches branchesElab ∧
        e = .match scrutineeElab branchesElab := by
    intro Det v models ok e t typing
    obtain ⟨argsSem, scrutElab, branchesElab, scrutTyping, length, argsSemOk, typed, tWF, rfl⟩ :=
      invert Det v models ok e t typing
    obtain ⟨v1, notes, models1, agree1, scrutOk, elabEq, tyEq⟩ :=
      post.principal v models ok _ _ (TypingWith.plain scrutTyping)
    obtain ⟨v2, models2, agree2, argsEq⟩ := MStore.freshMany_principal (level := k)
      (count := decl.params) post.safe models1 length (fun a m => (argsSemOk a m).1)
    rw [hmany] at models2 argsEq
    dsimp only at models2 argsEq
    have equal : s.ty.realize v2 =
        (Ty.apps (.con firstPattern.ctor.type) args).realize v2 := by
      rw [apps_realize, argsEq, ty_agree post.tyAllocated agree2, tyEq]
      rfl
    obtain ⟨unified, run4, models4⟩ := MStore.unify_complete later1.safe scrutG.allocated
      appsG.allocated scrutG.sorted appsG.sorted models2 equal
    have agree02 : Agree store.length v v2 := agree_trans agree1 agree2 laterS.grows
    have scrutOk2 := ok_agree scrutGood agree2 scrutOk
    refine ⟨unified, v2, notes, scrutElab, branchesElab, run4, models4, agree02, scrutOk2,
      ?_, ?_, tWF, ?_, rfl⟩
    · rw [← elabEq]
      unfold Inferred.realize
      rw [expr_agree post.annsG agree2, modes_agree scrutGood agree2]
    · intro a m
      have mem : a.realize v2 ∈ argsSem := argsEq ▸ List.mem_map_of_mem m
      exact ⟨(argsSemOk _ mem).2.1, (argsSemOk _ mem).2.2⟩
    · rw [pre.ctx_agree agree02, eff_agree pre.effAllocated agree02, argsEq]
      exact typed
  cases unified : store1.unify s.ty (Ty.apps (.con firstPattern.ctor.type) args) with
  | error cause =>
      have run' : inferAt sig k ctx locals eff (.match scrutinee branches) store =
          .error ⟨[.matchScrutinee], .mismatch
            (store1.apply (Ty.apps (.con firstPattern.ctor.type) args)) (store1.apply s.ty)
            cause⟩ := by
        rw [run, MStore.unifyAt_eq_error unified]; rfl
      refine spec_error run' (.of_none fun v models ok e t typing => ?_)
      obtain ⟨_, _, _, _, _, contra, _⟩ := complete _ v models ok e t typing
      rw [unified] at contra
      cases contra
  | ok store2 =>
  have later2 : Later k store1 store2 := Later.unify later1.safe scrutG appsG unified
  rcases hfresh : store2.fresh k with ⟨resultTy, store3⟩
  have resultFacts := MStore.fresh_wf store2 k k
  rw [hfresh] at resultFacts
  have later3 : Later k store2 store3 := by
    have eq := MStore.fresh_eq store2 k
    rw [hfresh] at eq
    obtain ⟨-, rfl⟩ := Prod.mk.inj eq
    exact Later.block later2.safe 1 .type
  have resultG : TyG k store3 resultTy :=
    ⟨resultFacts.1, resultFacts.2.1, resultFacts.2.2.1, resultFacts.2.2.2⟩
  have later03 : Later k store store3 := ((laterS.trans later1).trans later2).trans later3
  have later13 : Later k store1 store3 := later2.trans later3
  have argsG3 : ∀ a ∈ args, TyG k store3 a := fun a m => (argsG a m).later later13
  rw [MStore.unifyAt_eq_ok_iff.mpr unified] at run
  change inferAt sig k ctx locals eff (.match scrutinee branches) store =
    (inferBranches sig k ctx locals eff decl args (store2.fresh k).1 branches
        (store2.fresh k).2) >>= fun x =>
      pure ⟨(store2.fresh k).1, .match s.elaboration x.1.1.1, x.1.1.2,
        .node (store2.fresh k).1 (s.types :: x.1.2),
        .instance args ++ s.pending.under .matchScrutinee ++ x.2⟩ at run
  rw [hfresh] at run
  dsimp only at run
  have branchSpec := branches_spec (sig := sig) (decl := decl) (args := args)
    (resultTy := resultTy) (branches := branches) bodies declWF closed.2.2 argsLength
    (fun b m => (indices b m).2) (pre.later later03) argsG3 resultG
  unfold BranchesSpec at branchSpec
  -- a typing of the match, as far as the branches
  have chain : ∀ (Det : LetCondition) (v : Valuation), store.Models v → (ctx.realize v).ModesOk sig → ∀ e t,
      TypingWith sig Det k (ctx.realize v) locals (eff.realize v) (.match scrutinee branches) e t →
      ∃ v' notes scrutineeElab branchesElab,
        store3.Models v' ∧ Agree store.length v v' ∧ s.pending.Ok sig v' notes ∧
        s.realize v' notes = scrutineeElab ∧ ArgsOk sig args v' ∧
        (ctx.realize v').ModesOk sig ∧ resultTy.realize v' = t ∧
        List.Forall₂ (BranchTyped sig Det k (ctx.realize v') locals
          (eff.realize v') decl (args.map (·.realize v')) (resultTy.realize v')) branches
          branchesElab ∧
        e = .match scrutineeElab branchesElab := by
    intro Det v models ok e t typing
    obtain ⟨unified', v1, notes, scrutElab, branchesElab, run4, models1, agree1, scrutOk,
      elabEq, argsOk, tWF, typed, rfl⟩ := complete Det v models ok e t typing
    rw [unified] at run4
    cases run4
    obtain ⟨v2, models2, agree2, real⟩ := MStore.fresh_principal later2.safe models1 tWF
    rw [hfresh] at models2 real
    dsimp only at models2 real
    have grows : store.length ≤ store2.length :=
      ((laterS.trans later1).trans later2).grows
    have agree02 : Agree store.length v v2 := agree_trans agree1 agree2 grows
    have agreeS : Agree s.store.length v1 v2 :=
      fun id h => agree2 id (Nat.lt_of_lt_of_le h (later1.trans later2).grows)
    have argsMap : args.map (·.realize v2) = args.map (·.realize v1) :=
      List.map_congr_left fun a m =>
        ty_agree ((argsG a m).later (k'' := k) later2).allocated agree2
    refine ⟨v2, notes, scrutElab, branchesElab, models2, agree02,
      ok_agree scrutGood agreeS scrutOk, ?_, ?_, by rwa [pre.ctx_agree agree02], real, ?_, rfl⟩
    · rw [← elabEq]
      unfold Inferred.realize
      rw [expr_agree post.annsG agreeS, modes_agree scrutGood agreeS]
    · intro a m
      rw [ty_agree ((argsG a m).later (k'' := k) later2).allocated agree2]
      exact argsOk a m
    · rw [argsMap, real, pre.ctx_agree agree02, eff_agree pre.effAllocated agree02,
        ← pre.ctx_agree agree1, ← eff_agree pre.effAllocated agree1]
      exact typed
  cases branchRun : inferBranches sig k ctx locals eff decl args resultTy branches store3 with
  | error error =>
      rw [branchRun] at branchSpec
      have run' : inferAt sig k ctx locals eff (.match scrutinee branches) store =
          .error error := by
        rw [run, branchRun]; rfl
      refine spec_error run' ?_
      refine fun Det strict v models ok e t typing => ?_
      have none := branchSpec Det fun h => (strict h).imp_left fun complete => by
        simp only [Expr.signaturesComplete, Bool.and_eq_true] at complete
        tauto
      obtain ⟨v', _, _, _, models', _, _, _, argsOk, ok', _, typed, _⟩ :=
        chain Det v models ok e t typing
      exact none v' models' ok' argsOk _ typed
  | ok x =>
  rw [branchRun] at branchSpec run
  dsimp only at branchSpec
  change inferAt sig k ctx locals eff (.match scrutinee branches) store =
    .ok ⟨resultTy, .match s.elaboration x.1.1.1, x.1.1.2, .node resultTy (s.types :: x.1.2),
      .instance args ++ s.pending.under .matchScrutinee ++ x.2⟩ at run
  have later4 := branchSpec.later
  have later34 := later13.trans later4
  have later := later03.trans later4
  have laterS4 : Later k s.store x.1.1.2 := later1.trans later34
  have instGood : PendingGood sig x.1.1.2 (.instance args) := by
    refine ⟨by simp [Pending.instance], fun t m ty m' => ?_, by simp [Pending.instance]⟩
    simp only [Pending.instance, List.mem_singleton] at m
    subst m
    have := (argsG ty m').later (k'' := k) later34
    exact ⟨this.allocated, this.sorted⟩
  have anns : AnnsGood x.1.1.2 (s.elaboration.anns ++ Expr.annsBranches x.1.1.1) :=
    annsGood_append.mpr ⟨post.annsG.later laterS4, branchSpec.anns⟩
  have realize : ∀ (v : Valuation) first second, first.length = s.pending.calls.length →
      Inferred.realize ⟨resultTy, .match s.elaboration x.1.1.1, x.1.1.2,
        .node resultTy (s.types :: x.1.2),
        .instance args ++ s.pending.under .matchScrutinee ++ x.2⟩ v (first ++ second) =
      .match (s.realize v first)
        (Expr.fillBranches (Expr.mapAnnBranches (·.realize v) x.1.1.1) second
          (x.2.lambdas.map (·.mode.realize v))) := by
    intro v first second length
    have one : first.length = (s.elaboration.realize v).callCount := by
      rw [callCount_realize, length, post.callCount]
    have two : (s.pending.lambdas.map (·.mode.realize v)).length =
        (s.elaboration.realize v).lambdaCount := by
      rw [List.length_map, lambdaCount_realize, post.lambdaCount]
    have modes : (Pending.instance args ++ s.pending.under .matchScrutinee ++ x.2).lambdas.map
          (·.mode.realize v) =
        s.pending.lambdas.map (·.mode.realize v) ++ x.2.lambdas.map (·.mode.realize v) := by
      simp only [lambdas_append, List.map_append, Pending.under_eq, relabel_modes]
      rfl
    unfold Inferred.realize
    dsimp only
    rw [modes]
    change Expr.fill (.match (s.elaboration.realize v)
      (Expr.mapAnnBranches (·.realize v) x.1.1.1)) _ _ = _
    simp only [Expr.fill]
    rw [List.take_left' one, List.drop_left' one, List.take_left' two, List.drop_left' two]
  refine spec_ok run (mk_post later (resultG.later later4) (by simpa [Expr.anns] using anns)
    ((instGood.append ((scrutGood.later laterS4).relabel _)).append branchSpec.pendingGood)
    ?_ ?_ ?_ ?_ ?_)
  · simp only [calls_append, Pending.under_eq, List.length_append, relabel_calls_length,
      post.callCount, branchSpec.callCount, Expr.callCount]
    simp [Pending.instance]
  · simp only [lambdas_append, Pending.under_eq, List.length_append, relabel_lambdas_length,
      post.lambdaCount, branchSpec.lambdaCount, Expr.lambdaCount]
    simp [Pending.instance]
  · intro v models notes ok pendingOk
    dsimp only at models pendingOk ⊢
    obtain ⟨front, second, rfl, _, frontOk, branchOk⟩ := ok_append.mp pendingOk
    obtain ⟨own, first, rfl, ownLength, instOk, scrutOk⟩ := ok_append.mp frontOk
    obtain rfl : own = [] := List.eq_nil_of_length_eq_zero ownLength
    have scrutOk' : s.pending.Ok sig v first := (ok_relabel _).mp scrutOk
    have length : first.length = s.pending.calls.length := scrutOk'.calls.length_eq.symm
    have argsOk : ArgsOk sig args v := by
      intro a m
      have := instOk.types ⟨[], .instantiation, args⟩ (by simp [Pending.instance]) a m
      exact ⟨this.2 (by simp), this.1⟩
    have models3 := later4.models v models
    have models2 := later3.models v models3
    have models1 := later2.models v models2
    have modelsS := later1.models v models1
    have scrutTyped := (post.sound v modelsS).2 first ok scrutOk'
    rw [(MStore.unify_sound unified models2).2, apps_realize,
      show (Ty.con firstPattern.ctor.type : InfTy).realize v = .con firstPattern.ctor.type
        from rfl] at scrutTyped
    have branchesTyped := forall₂_branchTyped_iff.mp
      (branchSpec.sound v models second ok argsOk branchOk)
    rw [List.nil_append, realize v first second length]
    refine TypingWith.«match» (type := firstPattern.ctor.type) (decl := decl)
      (args := args.map (·.realize v)) scrutTyped hdata (by simpa using argsLength)
      (fun a m => ?_) nonempty patternsOk binderCounts branchesTyped.1 branchesTyped.2
      ((resultG.later later4).realize_wf (k := k) models)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp m
    exact (argsOk b hb).1
  · intro v models notes length
    dsimp only at models length ⊢
    obtain ⟨front, second, rfl, frontLength, secondLength⟩ := split_notes length
    obtain ⟨own, first, rfl, ownLength, firstLength⟩ := split_notes frontLength
    rw [checks_append frontLength, checks_append ownLength]
    obtain rfl : own = [] := List.eq_nil_of_length_eq_zero ownLength
    rw [Pending.under_eq, relabel_calls_length] at firstLength
    have models3 := later4.models v models
    have models2 := later3.models v models3
    have scrutTyped := post.loose v (later1.models v (later2.models v models2)) first firstLength
    rw [(MStore.unify_sound unified models2).2, apps_realize,
      show (Ty.con firstPattern.ctor.type : InfTy).realize v = .con firstPattern.ctor.type
        from rfl] at scrutTyped
    rw [List.nil_append, realize v first second firstLength, Pending.under_eq, checks_relabel]
    exact LooseTyping.«match» scrutTyped hdata (by simpa using argsLength) nonempty patternsOk
      binderCounts (branchSpec.loose v models second secondLength)
      ((resultG.later later4).realize_wf (k := k) models)
  · intro v models ok e t typing
    obtain ⟨v3, first, scrutElab, branchesElab, models3, agree3, scrutOk, elabEq, argsOk, ok3,
      tyEq, typed, rfl⟩ := chain _ v models ok e t typing
    obtain ⟨v4, second, models4, agree4, branchOk, branchEq⟩ :=
      branchSpec.principal v3 models3 ok3 argsOk _ typed
    have agreeS : Agree s.store.length v3 v4 :=
      fun id h => agree4 id (Nat.lt_of_lt_of_le h (later1.trans later13).grows)
    have scrutOk4 := ok_agree scrutGood agreeS scrutOk
    have length : first.length = s.pending.calls.length := scrutOk.calls.length_eq.symm
    refine ⟨v4, first ++ second, models4, agree_trans agree3 agree4 later03.grows,
      ok_append.mpr ⟨first, second, rfl,
        by simp [Pending.instance, calls_append, Pending.under_eq, relabel_calls_length, length],
        ok_append.mpr ⟨[], first, rfl, rfl, ⟨List.Forall₂.nil, fun t m a am => ?_,
          by simp [Pending.instance]⟩, (ok_relabel _).mpr scrutOk4⟩, branchOk⟩, ?_, ?_⟩
    · simp only [Pending.instance, List.mem_singleton] at m
      subst m
      rw [ty_agree ((argsG a am).later (k'' := k) later13).allocated agree4]
      exact ⟨(argsOk a am).2, fun _ => (argsOk a am).1⟩
    · rw [realize v4 first second length, branchEq]
      congr 1
      rw [← elabEq]
      unfold Inferred.realize
      rw [expr_agree post.annsG agreeS, modes_agree scrutGood agreeS]
    · exact (ty_agree resultG.allocated agree4).trans tyEq

/-! ## The recursion -/

private theorem all_spec {sig : Signature} (src : Source) :
    ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff src store := by
  induction src using Expr.induction with
  | lit literal => exact fun pre => lit_spec pre
  | primOp op => exact fun pre => primOp_spec pre
  | ctor ref => exact fun pre => ctor_spec pre
  | var index => exact fun pre => var_spec pre
  | versioned value =>
      intro k ctx locals eff store _
      exact versioned_spec (by unfold inferAt; rfl)
  | lambda param mode body ih => exact fun pre => lambda_spec ih pre
  | app function argument passing via ihf iha _ =>
      intro k ctx locals eff store pre
      by_cases plain : passing = .own ∧ via = .pure
      · obtain ⟨rfl, rfl⟩ := plain
        exact app_spec ihf iha pre
      · exact app_noted_spec plain
  | letIn ann rhs body ihr ihb =>
      intro k ctx locals eff store pre
      cases ann with
      | none => exact letNone_spec ihr ihb pre
      | some ann => exact inferAt_letPoly_spec ihr ihb pre
  | fix self body ih => exact fun pre => fix_spec ih pre
  | «match» scrutinee branches ihs ihb => exact fun pre => match_spec ihs ihb pre

/-- **Every run of inference meets its specification.** -/
theorem inferAt_spec {sig : Signature} {src : Source} (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff src store :=
  all_spec src pre

end EPL
