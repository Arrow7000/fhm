import EPL.Spec.Declarative
import EPL.Spec.Safety

/-!
# Where runs start

A checked program starts in a `Config`, so by `Config.steps` and
`Config.progress` its run stays typed and never gets stuck.
-/

namespace EPL

/-! ## Programs mention no rows

An elaboration has no entity values: programs get rows only by reading. -/

private theorem Expr.mem_entityRowsBranches {branches : List (Pattern × Expr A)}
    {link : DeclId × RowId} :
    link ∈ Expr.entityRowsBranches branches ↔ ∃ branch ∈ branches, link ∈ branch.2.entityRows := by
  induction branches with
  | nil => simp [Expr.entityRowsBranches]
  | cons branch rest ih =>
      obtain ⟨pattern, body⟩ := branch
      simp [Expr.entityRowsBranches, ih]

private theorem Expr.entityRowsBranches_eq_nil {branches : List (Pattern × Expr A)} :
    Expr.entityRowsBranches branches = [] ↔ ∀ branch ∈ branches, branch.2.entityRows = [] := by
  simp only [List.eq_nil_iff_forall_not_mem, Expr.mem_entityRowsBranches]
  exact ⟨fun h branch mem link inside => h link ⟨branch, mem, inside⟩,
    fun h link ⟨branch, mem, inside⟩ => h branch mem link inside⟩

private theorem Expr.entityRowsBranches_elaboration {branches : List (Pattern × Source)}
    {branchesElab : List (Pattern × Elab)} {decl : DataDecl}
    (aligned : branchesElab.map (·.1) = branches.map (·.1))
    (patternsOk : ∀ pattern ∈ branches.map (·.1), pattern.ctor.index < decl.ctors.length)
    (bodies : ∀ (i : Nat) (pattern : Pattern) (body : Source) (bodyElab : Elab) (ctor : CtorDecl),
      branches[i]? = some (pattern, body) → branchesElab[i]? = some (pattern, bodyElab) →
        decl.ctors[pattern.ctor.index]? = some ctor → bodyElab.entityRows = []) :
    Expr.entityRowsBranches branchesElab = [] := by
  rw [Expr.entityRowsBranches_eq_nil]
  rintro ⟨pattern, bodyElab⟩ mem
  obtain ⟨i, bound, found⟩ := List.mem_iff_getElem.mp mem
  have foundElab : branchesElab[i]? = some (pattern, bodyElab) := by
    rw [List.getElem?_eq_getElem bound, found]
  have samePattern : (branches.map (·.1))[i]? = some pattern := by
    rw [← aligned, List.getElem?_map, foundElab]; rfl
  rw [List.getElem?_map, Option.map_eq_some_iff] at samePattern
  obtain ⟨⟨pattern', body⟩, foundSource, rfl⟩ := samePattern
  exact bodies i pattern' body bodyElab _ foundSource foundElab (List.getElem?_eq_getElem
    (patternsOk pattern' (List.mem_map.mpr ⟨_, List.mem_of_getElem? foundSource, rfl⟩)))

private theorem Expr.entityRows_elaboration
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty) :
    elaboration.entityRows = [] := by
  induction typing with
  | lit | primOp | ctor | var => rfl
  | lambda _ _ _ _ _ _ _ _ ih => exact ih
  | app _ _ _ _ _ functionIh argumentIh => simp [Expr.entityRows, functionIh, argumentIh]
  | appLent _ _ _ _ _ ih | appAt _ _ _ _ _ ih => simp [Expr.entityRows, ih]
  | letMono _ _ rhsIh bodyIh => simp [Expr.entityRows, rhsIh, bodyIh]
  | letPoly _ _ _ _ rhsIh bodyIh => simp [Expr.entityRows, rhsIh, bodyIh]
  | fix _ _ _ _ _ ih => exact ih
  | «match» _ _ _ _ _ patternsOk _ aligned _ _ scrutineeIh branchIh =>
      simp only [Expr.entityRows, scrutineeIh, List.nil_append]
      exact entityRowsBranches_elaboration aligned (fun pattern mem => (patternsOk pattern mem).2)
        branchIh

private theorem Expr.entityRows_shift (expr : Expr A) (cutoff amount : Nat) :
    (expr.shift cutoff amount).entityRows = expr.entityRows := by
  induction expr using Expr.induction generalizing cutoff with
  | lit _ | primOp _ | ctor _ | var _ | versioned _ => rfl
  | lambda _ _ body ih => simp [Expr.shift, Expr.entityRows, ih]
  | app function argument _ via functionIh argumentIh =>
      cases via <;> simp [Expr.shift, Expr.entityRows, functionIh, argumentIh]
  | letIn _ rhs body rhsIh bodyIh => simp [Expr.shift, Expr.entityRows, rhsIh, bodyIh]
  | fix _ body ih => simp [Expr.shift, Expr.entityRows, ih]
  | «match» scrutinee branches scrutineeIh branchesIh =>
      simp only [Expr.shift, Expr.entityRows, scrutineeIh]
      congr 1
      induction branches with
      | nil => rfl
      | cons branch rest ih =>
          obtain ⟨pattern, body⟩ := branch
          simp only [Expr.shiftBranches, Expr.entityRowsBranches]
          rw [branchesIh (pattern, body) (by simp),
            ih fun branch mem => branchesIh branch (List.mem_cons_of_mem _ mem)]

private theorem Expr.entityRows_substAt {expr value : Expr A} (none : expr.entityRows = [])
    (valueNone : value.entityRows = []) (depth : Nat) :
    (expr.substAt depth value).entityRows = [] := by
  induction expr using Expr.induction generalizing depth with
  | lit _ | primOp _ | ctor _ => rfl
  | versioned _ => exact none
  | var index =>
      simp only [Expr.substAt]
      split
      · rfl
      · split
        · rw [Expr.entityRows_shift, valueNone]
        · rfl
  | lambda _ _ body ih => exact ih none _
  | app function argument _ via functionIh argumentIh =>
      simp only [Expr.entityRows, List.append_eq_nil_iff] at none
      cases via <;> simp [Expr.substAt, Expr.entityRows, functionIh none.1, argumentIh none.2]
  | letIn _ rhs body rhsIh bodyIh =>
      simp only [Expr.entityRows, List.append_eq_nil_iff] at none
      simp [Expr.substAt, Expr.entityRows, rhsIh none.1, bodyIh none.2]
  | fix _ body ih => exact ih none _
  | «match» scrutinee branches scrutineeIh branchesIh =>
      simp only [Expr.entityRows, List.append_eq_nil_iff] at none
      simp only [Expr.substAt, Expr.entityRows, scrutineeIh none.1, List.nil_append]
      replace none := none.2
      induction branches with
      | nil => rfl
      | cons branch rest ih =>
          obtain ⟨pattern, body⟩ := branch
          simp only [Expr.entityRowsBranches, List.append_eq_nil_iff] at none
          simp only [Expr.substAtBranches, Expr.entityRowsBranches, List.append_eq_nil_iff]
          exact ⟨branchesIh (pattern, body) (by simp) none.1 _,
            ih (fun branch mem => branchesIh branch (List.mem_cons_of_mem _ mem)) none.2⟩

/-! ## Starting configurations -/

/-- Where every variable is local, it does not matter how many there are said
to be. -/
private theorem Owned.all_local
    (owned : Owned sig cur k ctx locals eff before expr ty after) (all : ctx.length ≤ locals)
    (locals' : Nat) (all' : ctx.length ≤ locals') :
    Owned sig cur k ctx locals' eff before expr ty after := by
  have bound : ∀ {ctx : Ctx Empty} {index : Nat} {scheme : Scheme Empty},
      ctx[index]? = some scheme → index < ctx.length := fun found =>
    (List.getElem?_eq_some_iff.mp found).1
  have callOk : ∀ {k ctx locals locals' eff held function effect}, ctx.length ≤ locals' →
      CallOk sig cur k ctx locals eff held function effect →
      CallOk sig cur k ctx locals' eff held function effect := by
    rintro k ctx locals locals' eff held function effect all' (waiting | reads)
    · exact .inl waiting
    · refine .inr ?_
      cases reads with
      | pure => exact .pure
      | caller => exact .caller
      | var hasDb _ found usage live =>
          exact .var hasDb ((bound found).trans_le all') found usage live
      | live state inScope => exact .live state inScope
  induction owned generalizing locals' with
  | lit => exact .lit
  | primOp found inst => exact .primOp found inst
  | ctor found inst => exact .ctor found inst
  | entity found inScope => exact .entity found inScope
  | db hasDb state inScope => exact .db hasDb state inScope
  | varFree found inst free usage => exact .varFree found inst free usage
  | varConsume found inst affine usage => exact .varConsume found inst affine usage
  | lambda wf ok effWF modeWF kind body _ => exact .lambda wf ok effWF modeWF kind body
  | app _ _ given call functionIh argumentIh =>
      exact .app (functionIh all locals' all') (argumentIh all locals' all') given (callOk all' call)
  | appLend _ hasDb lends call le functionIh =>
      refine .appLend (functionIh all locals' all') hasDb ?_ (callOk all' call) le
      cases lends with
      | var found usage live _ =>
          exact .var found usage live fun outside =>
            absurd ((bound found).trans_le all') (Nat.not_lt.mpr outside)
      | live state inScope => exact .live state inScope
      | inside state inScope reads => exact .inside state inScope reads
  | appWaiting found inst waiting inScope reads => exact .appWaiting found inst waiting inScope reads
  | appAt _ hasDb passes call functionIh =>
      refine .appAt (functionIh all locals' all') hasDb ?_ (callOk all' call)
      cases passes with
      | var found _ usage passAt => exact .var found ((bound found).trans_le all') usage passAt
      | live state inScope => exact .live state inScope
  | letIn wf _ _ rhsIh bodyIh =>
      exact .letIn wf (fun k' le ty inst => rhsIh k' le ty inst all locals' all')
        (bodyIh (by simpa using all) _ (by simpa using all'))
  | fix wf ok free body _ => exact .fix wf ok free body
  | «match» _ found length free nonempty patternsOk binders _ le scrutineeIh branchIh =>
      refine .match (scrutineeIh all locals' all') found length free nonempty patternsOk binders
        (fun i pattern body ctor foundBranch foundCtor k' le' hidden hiddenLength hiddenOk =>
          branchIh i pattern body ctor foundBranch foundCtor k' le' hidden hiddenLength hiddenOk
            ?_ _ ?_) le
      · simp only [List.length_append, CtorDecl.fieldCtx, List.length_reverse, List.length_map]
        omega
      · simp only [List.length_append, CtorDecl.fieldCtx, List.length_reverse, List.length_map]
        omega

/-- A closed program that is typed, affine and exhaustive starts in a
configuration, with any well-formed store at version 0. -/
theorem Config.start {src : Source} {elaboration : Elab} {store : DbStore SemTy}
    (typing : TypingWith sig Det 0 [] 0 .pure src elaboration ty)
    (exhaustive : Exhaustive sig src) (affine : Affine sig [] elaboration after)
    (storeWF : store.WF sig) (initial : store.current = 0 ∧ store.fresh = 1) :
    Config sig 1 ty store elaboration where
  storeWF := storeWF
  fresh := initial.2
  current := by rw [initial.1]; exact Nat.one_pos
  rows := by simp [Expr.entityRows_elaboration typing]
  exhaustive := exhaustive.of_typing typing
  owned := ⟨.used, _, (TypingWith.owned (by simp [Ctx.WF]) (by simp [Eff.WF, Eff.Scoped]) typing affine .nil
    (by simp) store.current .used (by decide)).mono_depth (Nat.zero_le 1)⟩

/-- A whole program that is typed, affine (its db owned) and exhaustive starts
in a configuration, with its db the current one of any well-formed store at
version 0. -/
theorem Config.startProgram {src : Source} {elaboration : Elab} {store : DbStore SemTy}
    (hasDb : sig.HasDb) (typing : TypingWith sig Det 1 programCtx 1 .pure src elaboration ty)
    (exhaustive : Exhaustive sig src)
    (affine : Affine sig [.affine (.owned false)] elaboration after)
    (storeWF : store.WF sig) (initial : store.current = 0 ∧ store.fresh = 1) :
    Config sig 1 ty store (elaboration.subst1 (.versioned (.db store.current))) where
  storeWF := storeWF
  fresh := initial.2
  current := by rw [initial.1]; exact Nat.one_pos
  rows := by
    simp [Expr.subst1, Expr.entityRows_substAt (Expr.entityRows_elaboration typing)
      (value := .versioned (.db store.current)) rfl]
  exhaustive := (exhaustive.of_typing typing).substAt .versioned 0
  owned := by
    have ctxWF : programCtx.WF 1 := by
      intro scheme mem
      simp only [programCtx, List.mem_singleton] at mem
      subst mem
      simp [Scheme.WF, Scheme.mono, Ty.db, Ty.Scoped]
    have agrees : programCtx.Agrees sig [.affine (.owned false)] :=
      .cons (by simp [Scheme.mono, hasDb.affine]) .nil
    have owned := TypingWith.owned ctxWF (by simp [Eff.WF, Eff.Scoped]) typing affine agrees (by simp)
      store.current .used (by decide)
    have length := owned.le.1.length_eq
    obtain ⟨usage', rfl⟩ : ∃ usage', after = [usage'] := List.length_eq_one_iff.mp length.symm
    have substituted := Owned.subst_holds (inner := []) (scheme := .mono (Ty.db (.rigid 0)))
      (usages := []) (usage := .affine (.owned false)) (usages' := []) (usage' := usage')
      (value := .versioned (.db store.current)) (state := .used) (state' := .used) owned
      ⟨rfl, rfl⟩ (by decide) (fun _ => ⟨_, rfl, by decide⟩) (fun h => by cases h)
      .versioned rfl fun k' le ty inst => by
        rw [Scheme.instanceIn_mono.mp inst]
        have inScope : store.current < k' := by rw [initial.1]; exact le
        have live : Owned sig store.current k' [] 0 .pure ⟨[], .live⟩
            (.versioned (.db store.current)) (Ty.db (.rigid store.current)) ⟨[], .used⟩ :=
          .db hasDb rfl inScope
        rw [initial.1] at live ⊢
        exact live
    exact ⟨_, _, substituted.all_local (Nat.zero_le _) 0 (Nat.le_refl _)⟩

end EPL
