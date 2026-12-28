import EPL.Spec.Eval
import EPL.Spec.Syntax
import EPL.Programs

/-!
# Erasure

Types do not affect what a program computes. Evaluating an expression and
evaluating its erasure (`Expr.erase`: no annotations, notes or modes) go
through the same steps (`Eval.run_erase`), and a source program and its
elaboration have the same erasure (`TypingWith.erase`).
-/

namespace EPL

/-! ## Erasure and the operations of evaluation -/

@[simp] theorem Expr.erase_shift (expr : Expr A) :
    ∀ cutoff amount, (expr.shift cutoff amount).erase = expr.erase.shift cutoff amount := by
  induction expr with
  | app function argument passing via ihFunction ihArgument _ =>
      intro cutoff amount
      cases via <;> simp [Expr.shift, Expr.erase, ihFunction, ihArgument]
  | «match» scrutinee branches ih ihs =>
      intro cutoff amount
      simp only [Expr.shift, Expr.erase, Expr.shiftBranches_eq, Expr.eraseBranches_eq, ih,
        List.map_map]
      congr 1
      exact List.map_congr_left fun branch mem => by simp [ihs branch mem]
  | _ => intros; simp_all [Expr.shift, Expr.erase]

@[simp] theorem Expr.erase_substAt (expr : Expr A) :
    ∀ depth value, (expr.substAt depth value).erase = expr.erase.substAt depth value.erase := by
  induction expr with
  | var index =>
      intro depth value
      simp only [Expr.substAt, Expr.erase]
      split
      · rfl
      · split <;> simp [Expr.erase]
  | app function argument passing via ihFunction ihArgument _ =>
      intro depth value
      cases via <;> simp [Expr.substAt, Expr.erase, ihFunction, ihArgument]
  | «match» scrutinee branches ih ihs =>
      intro depth value
      simp only [Expr.substAt, Expr.erase, Expr.substAtBranches_eq, Expr.eraseBranches_eq, ih,
        List.map_map]
      congr 1
      exact List.map_congr_left fun branch mem => by simp [ihs branch mem]
  | _ => intros; simp_all [Expr.substAt, Expr.erase]

@[simp] theorem Expr.erase_subst1 (body value : Expr A) :
    (body.subst1 value).erase = body.erase.subst1 value.erase :=
  body.erase_substAt 0 value

@[simp] theorem Expr.erase_substMany (values : List (Expr A)) :
    ∀ body : Expr A, (body.substMany values).erase = body.erase.substMany (values.map .erase) := by
  induction values with
  | nil => intro body; rfl
  | cons value rest ih => intro body; simp [Expr.substMany, ih]

@[simp] theorem Expr.erase_spine (expr : Expr A) :
    expr.erase.spine = (expr.spine.1.erase, expr.spine.2.map .erase) := by
  induction expr with
  | app function argument passing via ihFunction _ _ =>
      simp [Expr.erase, Expr.spine, ihFunction]
  | _ => simp [Expr.erase, Expr.spine]

@[simp] theorem Expr.erase_retag (tag : VersionTag) (expr : Expr A) :
    (expr.retag tag).erase = expr.erase.retag tag := by
  induction expr with
  | app function argument passing via ihFunction ihArgument _ =>
      cases via <;> simp [Expr.retag, Expr.erase, ihFunction, ihArgument]
  | versioned value => cases value <;> simp [Expr.retag, Expr.erase]
  | «match» scrutinee branches ih ihs =>
      have branchesEq : ∀ branches : List (Pattern × Expr A),
          (∀ branch ∈ branches, (branch.2.retag tag).erase = branch.2.erase.retag tag) →
          Expr.eraseBranches (Expr.retagBranches tag branches) =
            Expr.retagBranches tag (Expr.eraseBranches branches) := by
        intro branches
        induction branches with
        | nil => intro _; simp [Expr.retagBranches, Expr.eraseBranches]
        | cons branch rest ih =>
            intro all
            simp only [Expr.retagBranches, Expr.eraseBranches]
            rw [all branch List.mem_cons_self, ih fun b mem => all b (List.mem_cons_of_mem _ mem)]
      simp only [Expr.retag, Expr.erase, ih, branchesEq branches ihs]
  | _ => simp_all [Expr.retag, Expr.erase]

theorem Expr.erase_findBranch (ref : CtorRef) (branches : List (Pattern × Expr A)) :
    Expr.findBranch ref (Expr.eraseBranches branches) =
      (Expr.findBranch ref branches).map .erase := by
  induction branches with
  | nil => rfl
  | cons branch rest ih =>
      simp only [Expr.findBranch, Expr.eraseBranches_eq, List.map_cons, List.find?_cons] at ih ⊢
      cases branch.1.ctor == ref <;> simp_all

/-! ## Erasing a store -/

/-- The store with every value in it erased. -/
def DbStore.erase (store : DbStore A) : DbStore Empty :=
  ⟨store.current, store.fresh, store.rows.map (List.map (List.map .erase))⟩

@[simp] theorem DbStore.erase_empty : (DbStore.empty : DbStore A).erase = .empty := rfl

@[simp] theorem DbStore.erase_current (store : DbStore A) : store.erase.current = store.current :=
  rfl

@[simp] theorem DbStore.erase_fresh (store : DbStore A) : store.erase.fresh = store.fresh := rfl

@[simp] theorem DbStore.erase_column? (store : DbStore A) (entity : DeclId) (row : RowId)
    (column : ColumnIndex) :
    store.erase.column? entity row column = (store.column? entity row column).map .erase := by
  simp only [DbStore.column?, DbStore.erase, List.getElem?_map]
  cases store.rows[entity]? with
  | none => rfl
  | some rows =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, List.getElem?_map]
      cases rows[row]? with
      | none => rfl
      | some values => simp

@[simp] theorem DbStore.erase_count (store : DbStore A) (entity : DeclId) :
    store.erase.count entity = store.count entity := by
  simp only [DbStore.count, DbStore.erase, List.getElem?_map]
  cases store.rows[entity]? <;> simp

private theorem map_modify {α β : Type} (f : α → β) (g : α → α) (g' : β → β)
    (comm : ∀ x, f (g x) = g' (f x)) (l : List α) :
    ∀ i, (l.modify i g).map f = (l.map f).modify i g' := by
  induction l with
  | nil => intro i; simp
  | cons head tail ih =>
      intro i
      cases i with
      | zero => simp [comm]
      | succ i => simp [ih]

@[simp] theorem DbStore.erase_set (store : DbStore A) (entity : DeclId) (row : RowId)
    (column : ColumnIndex) (value : Expr A) :
    (store.set entity row column value).erase =
      store.erase.set entity row column value.erase := by
  simp only [DbStore.set, DbStore.erase, DbStore.mk.injEq, true_and]
  exact map_modify _ _ _ (fun rows => map_modify _ _ _ (fun values => by simp) rows row) _ _

@[simp] theorem DbStore.erase_insert (store : DbStore A) (entity : DeclId)
    (values : List (Expr A)) :
    (store.insert entity values).erase = store.erase.insert entity (values.map .erase) := by
  simp only [DbStore.insert, DbStore.erase, DbStore.mk.injEq, true_and, List.length_map]
  rw [map_modify _ _ (· ++ [values.map .erase]) (fun rows => by simp)]
  split <;> simp

private theorem Expr.erase_eq_app {expr : Expr A} {function argument : ErasedExpr}
    {passing : SemMode} {via : Via ErasedExpr}
    (eq : expr.erase = .app function argument passing via) :
    ∃ function' argument' passing' via', expr = .app function' argument' passing' via' ∧
      function'.erase = function ∧ argument'.erase = argument := by
  cases expr <;> cases eq
  exact ⟨_, _, _, _, rfl, rfl, rfl⟩

private theorem Expr.erase_eq_primOp {expr : Expr A} {op : PrimOp}
    (eq : expr.erase = .primOp op) : expr = .primOp op := by
  cases expr <;> cases eq
  rfl

private theorem Expr.erase_eq_versioned {expr : Expr A} {value : Versioned}
    (eq : expr.erase = .versioned value) : expr = .versioned value := by
  cases expr <;> cases eq
  rfl

private theorem applyDraft_insert {store : DbStore A} {draft : Expr A} {entity : DeclId}
    {values : List (Expr A)} (spine : draft.spine = (.primOp (.db (.insert entity)), values)) :
    store.applyDraft draft = some (store.insert entity values) := by
  fun_cases DbStore.applyDraft store draft <;> simp_all [Expr.spine]

private theorem applyDraft_eq_none {store : DbStore A} {draft : Expr A}
    (notAssign : ∀ entity column entity' row tag passing via value passing' via',
      draft ≠ .app (.app (.primOp (.db (.assign entity column)))
        (.versioned (.entity entity' row tag)) passing via) value passing' via')
    (notAndThen : ∀ first passing via second passing' via',
      draft ≠ .app (.app (.primOp (.db .andThen)) first passing via) second passing' via')
    (notInsert : ∀ entity values, draft.spine ≠ (.primOp (.db (.insert entity)), values)) :
    store.applyDraft draft = none := by
  fun_cases DbStore.applyDraft store draft with
  | case1 | case2 => exact (notAssign _ _ _ _ _ _ _ _ _ _ rfl).elim
  | case3 => exact (notAndThen _ _ _ _ _ _ rfl).elim
  | case4 _ _ _ entity values spine => exact (notInsert entity values spine).elim
  | case5 => rfl

theorem DbStore.erase_applyDraft (draft : Expr A) :
    ∀ store : DbStore A,
      store.erase.applyDraft draft.erase = (store.applyDraft draft).map .erase := by
  intro store
  fun_induction DbStore.applyDraft store draft with
  | case1 store entity column entity' row tag _ _ value _ _ same =>
      simp only [Expr.erase, DbStore.applyDraft, DbStore.erase_column?, Option.isSome_map]
      rw [if_pos same]
      simp
  | case2 store entity column entity' row tag _ _ value _ _ differ =>
      simp only [Expr.erase, DbStore.applyDraft, DbStore.erase_column?, Option.isSome_map]
      rw [if_neg differ]
      rfl
  | case3 store first _ _ second _ _ ihFirst ihSecond =>
      simp only [Expr.erase, DbStore.applyDraft, ihFirst]
      cases found : store.applyDraft first with
      | none => rfl
      | some store' => simpa using ihSecond store'
  | case4 store draft notAssign notAndThen entity values spine =>
      rw [applyDraft_insert (entity := entity) (values := values.map .erase)
        (by simp [spine, Expr.erase])]
      simp
  | case5 store draft notAssign notAndThen notInsert =>
      refine (applyDraft_eq_none ?_ ?_ ?_).trans rfl
      · intro entity column entity' row tag passing via value passing' via' eq
        obtain ⟨function, _, _, _, rfl, functionEq, _⟩ := Expr.erase_eq_app eq
        obtain ⟨op, target, _, _, rfl, opEq, targetEq⟩ := Expr.erase_eq_app functionEq
        cases Expr.erase_eq_primOp opEq
        cases Expr.erase_eq_versioned targetEq
        exact notAssign _ _ _ _ _ _ _ _ _ _ rfl
      · intro first passing via second passing' via' eq
        obtain ⟨function, _, _, _, rfl, functionEq, _⟩ := Expr.erase_eq_app eq
        obtain ⟨op, _, _, _, rfl, opEq, _⟩ := Expr.erase_eq_app functionEq
        cases Expr.erase_eq_primOp opEq
        exact notAndThen _ _ _ _ _ _ rfl
      · intro entity values eq
        rw [Expr.erase_spine] at eq
        obtain ⟨headEq, _⟩ := Prod.mk.inj eq
        exact notInsert entity draft.spine.2 (Prod.ext (Expr.erase_eq_primOp headEq) rfl)

theorem DbStore.erase_persist (store : DbStore A) (draft : Expr A) :
    store.erase.persist draft.erase = (store.persist draft).map .erase := by
  simp only [DbStore.persist, DbStore.erase_applyDraft]
  cases store.applyDraft draft with
  | none => rfl
  | some store' => rfl

/-! ## Erasure and steps -/

namespace Eval

/-- Erase a state of evaluation: the store and the expression. -/
def eraseState (state : DbStore A × Expr A) : DbStore Empty × ErasedExpr :=
  (state.1.erase, state.2.erase)

@[simp] theorem isValue_erase (expr : Expr A) : isValue expr.erase = isValue expr := by
  induction expr with
  | app function argument passing via ihFunction ihArgument _ =>
      simp only [Expr.erase, isValue, ihFunction, ihArgument, Expr.erase_spine]
      rcases function.spine with ⟨head, args⟩
      cases head <;> simp [Expr.erase]
  | _ => rfl

theorem value_erase {expr : Expr A} : Value expr.erase ↔ Value expr := by
  rw [← isValue_iff, ← isValue_iff, isValue_erase]

private theorem erase_eval (op : PrimOp) (left right : PrimLit) :
    (op.eval left right : Option ErasedExpr) =
      (op.eval left right : Option (Expr A)).map .erase := by
  cases op <;> cases left <;> cases right <;> rfl

private theorem erase_foldRows (entity : DeclId) (tag : VersionTag) (count : Nat)
    (function init : Expr A) :
    (foldRows entity tag count function init).erase =
      foldRows entity tag count function.erase init.erase := by
  unfold foldRows
  induction List.range count generalizing init with
  | nil => rfl
  | cons row rest ih => simp [ih, Expr.erase]

private theorem reduceApp_persist (store : DbStore A) (draft : Expr A) (tag : VersionTag)
    (passing : SemMode) (via : Via (Expr A)) :
    reduceApp store (.app (.primOp (.db .persist)) draft passing via) (.versioned (.db tag)) =
      if tag = store.current then
        (store.persist draft).map fun store' =>
          (store', .app (.ctor ⟨2, 0⟩) (.versioned (.db store.fresh)) .own .pure)
      else none := by
  cases draft <;> rfl

private theorem erase_reduceApp (store : DbStore A) (function argument : Expr A) :
    reduceApp store.erase function.erase argument.erase =
      (reduceApp store function argument).map eraseState := by
  cases function with
  | lambda => simp [Expr.erase, reduceApp, eraseState]
  | primOp op =>
      cases argument with
      | versioned value =>
          cases op with
          | db op =>
              cases op <;> cases value <;>
                simp only [Expr.erase, reduceApp, DbStore.erase_current, DbStore.erase_column?] <;>
                first
                | rfl
                | split <;> first | rfl | simp [eraseState, Function.comp_def]
          | _ => rfl
      | _ => cases op with
        | db op => cases op <;> rfl
        | _ => rfl
  | app inner first _ _ =>
      cases inner with
      | primOp op =>
          cases argument with
          | lit right =>
              cases first with
              | lit left =>
                  simp only [Expr.erase, reduceApp, erase_eval (A := A) op left right]
                  cases (op.eval left right : Option (Expr A)) <;> rfl
              | _ => cases op with
                | db op => cases op <;> rfl
                | _ => rfl
          | versioned value =>
              cases op with
              | db op =>
                  cases op with
                  | persist =>
                      cases value with
                      | db tag =>
                          simp only [Expr.erase, reduceApp_persist, DbStore.erase_persist,
                            DbStore.erase_current]
                          split
                          · cases store.persist first <;> rfl
                          · rfl
                      | entity => cases first <;> rfl
                  | _ => cases value <;> cases first <;> rfl
              | _ => cases value <;> cases first <;> rfl
          | _ => cases op with
            | db op => cases op <;> cases first <;> rfl
            | _ => cases first <;> rfl
      | app innermost db _ _ =>
          cases innermost with
          | primOp op =>
              cases op with
              | db op =>
                  cases op <;> cases db with
                  | versioned value =>
                      cases value <;> simp only [Expr.erase, reduceApp, Option.map_none,
                        DbStore.erase_current]
                      all_goals
                        split <;> simp [eraseState, erase_foldRows]
                  | _ => rfl
              | _ => cases db <;> rfl
          | _ => cases db <;> rfl
      | _ => cases first <;> cases argument <;> rfl
  | _ => cases argument <;> rfl

private theorem erase_reduceMatch (scrutinee : Expr A) (branches : List (Pattern × Expr A)) :
    reduceMatch scrutinee.erase (Expr.eraseBranches branches) =
      (reduceMatch scrutinee branches).map .erase := by
  simp only [reduceMatch, Expr.erase_spine]
  rcases scrutinee.spine with ⟨head, args⟩
  cases head with
  | ctor ref =>
      simp only [Expr.erase, Expr.erase_findBranch]
      cases Expr.findBranch ref branches <;> simp
  | _ => rfl

/-- An expression and its erasure take the same step. -/
theorem step?_erase (store : DbStore A) (expr : Expr A) :
    step? store.erase expr.erase = (step? store expr).map eraseState := by
  induction expr with
  | app function argument passing via ihFunction ihArgument _ =>
      simp only [Expr.erase, step?, ihFunction, ihArgument, isValue_erase]
      cases step? store function with
      | some next => rfl
      | none =>
          simp only [Option.map_none]
          split
          · cases step? store argument with
            | some next => rfl
            | none =>
                simp only [Option.map_none]
                split
                · exact erase_reduceApp store function argument
                · rfl
          · rfl
  | letIn ann rhs body ihRhs _ =>
      simp only [Expr.erase, step?, ihRhs, isValue_erase]
      cases step? store rhs with
      | some next => rfl
      | none =>
          simp only [Option.map_none]
          split <;> simp [eraseState]
  | «match» scrutinee branches ihScrutinee _ =>
      simp only [Expr.erase, step?, ihScrutinee, isValue_erase, erase_reduceMatch]
      cases step? store scrutinee with
      | some next => rfl
      | none =>
          simp only [Option.map_none]
          split
          · cases reduceMatch scrutinee branches <;> rfl
          · rfl
  | fix self body _ => simp [Expr.erase, step?, eraseState]
  | _ => rfl

/-- **Types do not affect running.** Running an expression and then erasing is
running its erasure. -/
theorem run_erase (fuel : Nat) (store : DbStore A) (expr : Expr A) :
    run fuel store.erase expr.erase = eraseState (run fuel store expr) := by
  induction fuel generalizing store expr with
  | zero => rfl
  | succ fuel ih =>
      simp only [run, step?_erase]
      cases step? store expr with
      | none => rfl
      | some next => exact ih next.1 next.2

end Eval

/-! ## Elaboration and erasure -/

private theorem branches_erase {branches : List (Pattern × Source)}
    {branchesElab : List (Pattern × Elab)}
    (same : branchesElab.map (·.1) = branches.map (·.1))
    (bodies : ∀ (i : Nat) pattern body bodyElab, branches[i]? = some (pattern, body) →
      branchesElab[i]? = some (pattern, bodyElab) → bodyElab.erase = body.erase) :
    (branchesElab.map fun branch => (branch.1, branch.2.erase)) =
      branches.map fun branch => (branch.1, branch.2.erase) := by
  induction branches generalizing branchesElab with
  | nil => simp_all
  | cons branch rest ih =>
      cases branchesElab with
      | nil => simp at same
      | cons branchElab restElab =>
          obtain ⟨pattern, body⟩ := branch
          obtain ⟨pattern', bodyElab⟩ := branchElab
          simp only [List.map_cons, List.cons.injEq] at same
          obtain ⟨rfl, same⟩ := same
          simp only [List.map_cons]
          rw [bodies 0 _ body bodyElab rfl rfl,
            ih same fun i pattern body bodyElab source elaborated =>
              bodies (i + 1) pattern body bodyElab (by simpa) (by simpa)]

/-- Elaboration only fills in what erasure forgets. -/
theorem TypingWith.erase {sig : Signature} {Det : LetCondition} {k : Nat} {ctx : Ctx Empty}
    {locals : Nat} {eff : SemEff} {src : Source} {elab_ : Elab} {ty : SemTy}
    (typing : TypingWith sig Det k ctx locals eff src elab_ ty) : elab_.erase = src.erase := by
  induction typing with
  | «match» _ _ _ _ _ patterns _ same _ _ ihScrutinee ihBranches =>
      simp only [Expr.erase, Expr.eraseBranches_eq, ihScrutinee]
      congr 1
      exact branches_erase same fun i pattern body bodyElab source elaborated =>
        ihBranches i pattern body bodyElab _ source elaborated
          (List.getElem?_eq_getElem (patterns pattern
            (List.mem_map.mpr ⟨_, List.mem_of_getElem? source, rfl⟩)).2)
  | _ => simp_all [Expr.erase]

end EPL
