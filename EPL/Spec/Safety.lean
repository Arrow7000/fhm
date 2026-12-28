import EPL.Programs
import EPL.Spec.Eval
import EPL.Spec.Exhaustive
import EPL.Spec.OwnedSubst

/-!
# Safety: an owned program never gets stuck

`Config sig k ty store expr` is what holds all along a run: the store is well
formed, and the program is `Owned` at the current version. Every step keeps it
(`Config.step`), and it can always step, unless the program is a value
(`Config.progress`). A read of a stale entity would be stuck, so there is none.
-/

namespace EPL

/-! ## Values by type -/

namespace Owned

/-- A value of a data type is a constructor applied to its fields, each owned
at its field type, for some choice `hidden` of the constructor's own
variables. -/
theorem data_value (value : Eval.Value expr) (found : sig.data? type = some decl)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr (Ty.apps (.con type) args) after) :
    ∃ (index : Nat) (ctor : CtorDecl) (hidden : List SemTy) (fields : List Elab),
      decl.ctors[index]? = some ctor ∧ expr.spine = (.ctor ⟨type, index⟩, fields) ∧
      hidden.length = ctor.existentials ∧
      (∀ ty ∈ hidden, ty.WF k ∧ ¬ ty.Affine sig ∧ ty.ModesOk sig) ∧
      List.Forall₂ (fun field ty => Eval.Value field ∧ ∃ state after,
        Owned sig cur k [] 0 .pure ⟨[], state⟩ field (ty.instantiate (args ++ hidden) [] [])
          after) fields ctor.fields ∧
      (∀ field ∈ fields.dropLast, field.holdsDb = false) := by
  sorry

/-- A value of an entity type is a row of it, read at that version. -/
theorem entity_value {entity : DeclId} (value : Eval.Value expr) (found : sig.entity? entity = some decl)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr (Ty.entity entity version) after) :
    ∃ row tag, expr = .versioned (.entity entity row tag) ∧ version = .rigid tag ∧ tag < k := by
  sorry

/-- A value of type `Db version` is the current db, at the current version. -/
theorem db_value (hasDb : sig.HasDb) (value : Eval.Value expr)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr (Ty.db version) after) :
    expr = .versioned (.db cur) ∧ version = .rigid cur ∧ state = .live := by
  sorry

/-- A value of a storable type, at whatever version, is plain data. -/
theorem storable_value (value : Eval.Value expr) (storable : (ty : SemTy).Storable sig)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr (ty.instantiate [version] [] [])
      after) :
    expr.IsData := by
  sorry

end Owned

/-! ## Data in the store -/

/-- Plain data of a storable type at one version has that type at any other,
once it is retagged. -/
theorem Expr.IsData.retag_typing {expr : Elab} (data : expr.IsData) {ty : SemTy}
    (storable : ty.Storable sig) (closed : ty.Scoped 0 1 0 0)
    (typing : RuntimeTyping sig k [] .pure expr (ty.instantiate [version] [] []))
    (inScope : tag' < k') :
    RuntimeTyping sig k' [] .pure (expr.retag tag') (ty.instantiate [.rigid tag'] [] []) := by
  sorry

/-- Plain data of a type that is not affine is owned, in any state. -/
theorem Expr.IsData.owned {expr : Elab} (data : expr.IsData) {ty : SemTy}
    (notAffine : ¬ ty.Affine sig)
    (typing : RuntimeTyping sig k [] .pure expr ty) (cur : VersionTag) (state : DbState) :
    Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty ⟨[], state⟩ := by
  sorry

/-! ## Configurations -/

/-- What holds all along a run, at rigid depth `k`: one level per version so
far, and nothing else. -/
structure Config (sig : Signature) (k : Nat) (ty : SemTy) (store : DbStore SemTy)
    (expr : Elab) : Prop where
  storeWF : store.WF sig
  /-- The next version is the next rigid level. -/
  fresh : store.fresh = k
  current : store.current < k
  /-- The program's links are to rows that exist. -/
  rows : ∀ entity row, (entity, row) ∈ expr.entityRows → row < store.count entity
  exhaustive : Exhaustive sig expr
  owned : ∃ state after, Owned sig store.current k [] 0 .pure ⟨[], state⟩ expr ty after

/-- A draft of the current version can be applied, and leaves the store well
formed, with every row that was there. -/
theorem DbStore.applyDraft_ok {sig : Signature} {store : DbStore SemTy} {draft : Elab}
    (hasDb : sig.HasDb) (storeWF : store.WF sig) (value : Eval.Value draft)
    (rows : ∀ entity row, (entity, row) ∈ draft.entityRows → row < store.count entity)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ draft (Ty.draft version) after) :
    ∃ store', store.applyDraft draft = some store' ∧ store'.WF sig ∧
      store'.current = store.current ∧ store'.fresh = store.fresh ∧
      ∀ entity, store.count entity ≤ store'.count entity := by
  sorry

/-- Every step keeps the configuration, one version deeper if it is a write. -/
theorem Config.step (config : Config sig k ty store expr)
    (step : Eval.Step store expr store' next) :
    ∃ k', k ≤ k' ∧ Config sig k' ty store' next := by
  sorry

/-- A program that is not a value can step. -/
theorem Config.progress (config : Config sig k ty store expr) :
    Eval.Value expr ∨ ∃ store' next, Eval.Step store expr store' next := by
  sorry

/-- So the whole run is safe. -/
theorem Config.steps (config : Config sig k ty store expr)
    (steps : Eval.Steps (store, expr) (store', next)) :
    ∃ k', k ≤ k' ∧ Config sig k' ty store' next := by
  generalize start : (store, expr) = first at steps
  generalize finish : (store', next) = last at steps
  induction steps generalizing store' next with
  | refl =>
      subst start
      cases finish
      exact ⟨k, le_refl k, config⟩
  | tail _ step ih =>
      subst finish
      obtain ⟨k', le, config'⟩ := ih rfl
      obtain ⟨k'', le', config''⟩ := config'.step step
      exact ⟨k'', le.trans le', config''⟩

end EPL
