import EPL.Spec.Owned
import EPL.Spec.Exhaustive

/-!
# Declarative metatheory

About `TypingWith sig Det`, generically in the let condition `Det`, so for both
`Typing` and `Elaborates`: types are well formed, an elaboration has the shape
of its source, and an elaboration that is `Affine` is `Owned`, which is where
the runtime proofs start.
-/

namespace EPL

theorem PrimLit.ty_wf (literal : PrimLit) : (literal.ty : Ty V).WF k := by
  cases literal <;> exact trivial

theorem PrimLit.ty_bind (literal : PrimLit) (f : V → Ty W) (g : V → Eff W) (h : V → Mode W) :
    (literal.ty : Ty V).bind f g h = literal.ty := by
  cases literal <;> rfl

/-- Every type in the context follows the kind rule for modes. -/
def Ctx.ModesOk (sig : Signature) (ctx : Ctx V) : Prop :=
  ∀ scheme ∈ ctx, scheme.body.ModesOk sig

private theorem ctxWF_cons {ctx : Ctx V} {k : Nat} {scheme : Scheme V}
    (hs : scheme.WF k) (hc : ctx.WF k) : Ctx.WF k (scheme :: ctx) := by
  intro s hmem
  rcases List.mem_cons.mp hmem with rfl | h
  · exact hs
  · exact hc s h

/-- A match branch's context is well formed one block deeper. -/
private theorem branchCtxWF {sig : Signature} {decl : DataDecl} {ctor : CtorDecl}
    {ctx : Ctx Empty} {args : List SemTy} {k : Nat} (found : sig.data? type = some decl)
    (mem : ctor ∈ decl.ctors) (length : args.length = decl.params)
    (argsWF : ∀ arg ∈ args, arg.WF k) (ctxWF : ctx.WF k) :
    (ctor.fieldCtx args (rigidBlock k ctor.existentials) ++ ctx).WF (k + ctor.existentials) := by
  intro scheme hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · refine CtorDecl.fieldCtx_wf (hidden := rigidBlock k ctor.existentials) found mem
      ⟨length, by simp [rigidBlock]⟩ (fun ty hty => ?_) scheme hmem
    rcases List.mem_append.mp hty with hty | hty
    · exact Ty.Scoped.mono (argsWF ty hty) (by omega) (le_refl _) (le_refl _) (le_refl _)
    · simp only [rigidBlock, List.mem_map, List.mem_range] at hty
      obtain ⟨i, hi, rfl⟩ := hty
      show k + i < k + ctor.existentials
      omega
  · exact Ctx.WF.mono ctxWF (Nat.le_add_right _ _) scheme hmem

/-- Branch lists with the same patterns line up by index. -/
private theorem exists_branch_of_map_fst {A B : Type} {branches : List (Pattern × Expr A)}
    {branchesElab : List (Pattern × Expr B)} {i : Nat} {pattern : Pattern} {body : Expr A}
    (aligned : branchesElab.map (·.1) = branches.map (·.1))
    (found : branches[i]? = some (pattern, body)) :
    ∃ bodyElab, branchesElab[i]? = some (pattern, bodyElab) := by
  have hpattern : (branchesElab.map (·.1))[i]? = some pattern := by
    rw [aligned, List.getElem?_map, found]
    rfl
  rw [List.getElem?_map] at hpattern
  obtain ⟨⟨pattern', bodyElab⟩, hbranch, hfst⟩ := Option.map_eq_some_iff.mp hpattern
  simp only at hfst
  subst hfst
  exact ⟨bodyElab, hbranch⟩

private theorem sameShapeBranches_of {A B : Type} :
    ∀ (branches : List (Pattern × Expr A)) (branchesElab : List (Pattern × Expr B)),
      branchesElab.map (·.1) = branches.map (·.1) →
      (∀ (i : Nat) pattern body bodyElab, branches[i]? = some (pattern, body) →
        branchesElab[i]? = some (pattern, bodyElab) → body.sameShape bodyElab) →
      Expr.sameShapeBranches branches branchesElab
  | [], [], _, _ => by simp [Expr.sameShapeBranches]
  | [], _ :: _, aligned, _ => by simp at aligned
  | _ :: _, [], aligned, _ => by simp at aligned
  | (pattern, body) :: rest, (pattern', body') :: rest', aligned, bodies => by
      simp only [List.map_cons, List.cons.injEq] at aligned
      obtain ⟨rfl, aligned⟩ := aligned
      simp only [Expr.sameShapeBranches, true_and]
      exact ⟨bodies 0 _ _ _ rfl rfl,
        sameShapeBranches_of rest rest' aligned fun i p b b' hb hb' =>
          bodies (i + 1) p b b' (by simpa using hb) (by simpa using hb')⟩

private theorem notesAreVarsBranches_of {A : Type} :
    ∀ (branches : List (Pattern × Expr A)),
      (∀ (i : Nat) pattern body, branches[i]? = some (pattern, body) → body.NotesAreVars) →
      Expr.NotesAreVarsBranches branches
  | [], _ => by simp [Expr.NotesAreVarsBranches]
  | (pattern, body) :: rest, bodies => by
      simp only [Expr.NotesAreVarsBranches]
      exact ⟨bodies 0 _ _ rfl,
        notesAreVarsBranches_of rest fun i p b hb => bodies (i + 1) p b (by simpa using hb)⟩

namespace TypingWith

/-- A weaker let condition admits more derivations. -/
theorem mono {Det Det' : LetCondition}
    (weaker : ∀ k ctx locals eff ann rhs scheme, Det k ctx locals eff ann rhs scheme →
      Det' k ctx locals eff ann rhs scheme)
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty) :
    TypingWith sig Det' k ctx locals eff src elaboration ty := by
  induction typing with
  | lit => exact .lit
  | primOp found inst => exact .primOp found inst
  | ctor found inst => exact .ctor found inst
  | var found inst => exact .var found inst
  | lambda h1 h2 h3 h4 h5 h6 h7 _ ih => exact .lambda h1 h2 h3 h4 h5 h6 h7 ih
  | app _ _ h1 h2 h3 ihf iha => exact .app ihf iha h1 h2 h3
  | appLent _ h1 h2 h3 h4 ih => exact .appLent ih h1 h2 h3 h4
  | appAt _ h1 h2 h3 h4 ih => exact .appAt ih h1 h2 h3 h4
  | letMono _ _ ihr ihb => exact .letMono ihr ihb
  | letPoly comp _ det _ ihr ihb => exact .letPoly comp ihr (weaker _ _ _ _ _ _ _ det) ihb
  | fix h1 h2 h3 h4 _ ih => exact .fix h1 h2 h3 h4 ih
  | «match» _ h1 h2 h3 h4 h5 h6 h7 _ h8 ihs ihb => exact .«match» ihs h1 h2 h3 h4 h5 h6 h7 ihb h8

/-- Types are well formed. -/
theorem regular (ctxWF : ctx.WF k)
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty) : ty.WF k := by
  induction typing with
  | lit => exact PrimLit.ty_wf _
  | primOp found inst => exact inst.wf (PrimOp.scheme_ok found).1 (Nat.zero_le _)
  | ctor found inst => exact inst.wf (Signature.ctorScheme_ok found).1 (Nat.zero_le _)
  | var found inst => exact inst.wf (ctxWF _ (List.mem_of_getElem? found)) (le_refl _)
  | lambda paramWF _ effWF modeWF _ _ _ _ ih =>
      exact ⟨paramWF, modeWF, effWF, ih (ctxWF_cons paramWF ctxWF)⟩
  | app _ _ _ _ _ ihf _ => exact (ihf ctxWF).2.2.2
  | appLent _ _ _ _ _ ih => exact (ih ctxWF).2.2.2
  | appAt _ _ _ _ _ ih => exact (ih ctxWF).2.2.2
  | letMono _ _ ihr ihb => exact ihb (ctxWF_cons (ihr ctxWF) ctxWF)
  | letPoly comp _ _ _ _ ihb => exact ihb (ctxWF_cons comp.wf ctxWF)
  | fix selfWF => exact selfWF
  | «match» _ _ _ _ _ _ _ _ _ resultWF => exact resultWF

/-- Types follow the kind rule for modes. -/
theorem modesOk (ctxOk : ctx.ModesOk sig)
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty) : ty.ModesOk sig := by
  have cons : ∀ {ctx : Ctx Empty} {scheme : Scheme Empty}, scheme.body.ModesOk sig →
      ctx.ModesOk sig → Ctx.ModesOk sig (scheme :: ctx) := by
    intro ctx scheme hs hc s hmem
    rcases List.mem_cons.mp hmem with rfl | h
    · exact hs
    · exact hc s h
  induction typing with
  | @lit _ _ _ _ literal => cases literal <;> simp [PrimLit.ty, Ty.ModesOk]
  | primOp found inst => exact inst.modesOk (PrimOp.scheme_ok found).2
  | ctor found inst => exact inst.modesOk (Signature.ctorScheme_ok found).2
  | var found inst => exact inst.modesOk (ctxOk _ (List.mem_of_getElem? found))
  | lambda _ paramOk _ _ _ kind _ _ ih => exact ⟨kind, paramOk, ih (cons paramOk ctxOk)⟩
  | app _ _ _ _ _ ihf _ => exact (ihf ctxOk).2.2
  | appLent _ _ _ _ _ ih => exact (ih ctxOk).2.2
  | appAt _ _ _ _ _ ih => exact (ih ctxOk).2.2
  | letMono _ _ ihr ihb => exact ihb (cons (ihr ctxOk) ctxOk)
  | letPoly comp _ _ _ _ ihb => exact ihb (cons comp.modes_ok ctxOk)
  | fix _ selfOk => exact selfOk
  | @«match» k ctx locals eff scrutinee scrutineeElab type args decl branches branchesElab
      resultTy _ found argsLen notAffine nonempty patterns _ aligned _ _ ihs ihb =>
      cases branches with
      | nil => exact absurd rfl nonempty
      | cons branch rest =>
          obtain ⟨pattern, body⟩ := branch
          obtain ⟨bodyElab, hElab⟩ :=
            exists_branch_of_map_fst (i := 0) aligned (List.getElem?_cons_zero)
          have index := (patterns pattern (by simp)).2
          have hctor := List.getElem?_eq_getElem index
          have mem := List.mem_of_getElem? hctor
          refine ihb 0 pattern body bodyElab _ rfl hElab hctor (fun scheme hmem => ?_)
          rcases List.mem_append.mp hmem with hmem | hmem
          · simp only [CtorDecl.fieldCtx, List.mem_reverse, List.mem_map] at hmem
            obtain ⟨field, hfield, rfl⟩ := hmem
            have argsOk := (Ty.apps_modesOk.mp (ihs ctxOk)).2
            refine Ty.modesOk_instantiate (fun arg harg => ?_) (fun arg harg => ?_)
              ((Signature.data?_eq_some found).2.2.2.2 _ mem _ hfield)
            all_goals
              rcases List.mem_append.mp harg with harg | harg
            · exact notAffine _ harg
            · simp only [rigidBlock, List.mem_map] at harg
              obtain ⟨_, _, rfl⟩ := harg
              simp [Ty.Affine, Ty.head?]
            · exact argsOk _ harg
            · simp only [rigidBlock, List.mem_map] at harg
              obtain ⟨_, _, rfl⟩ := harg
              simp [Ty.ModesOk]
          · exact ctxOk _ hmem

/-- An elaboration is its source with annotations and notes. -/
theorem sameShape (typing : TypingWith sig Det k ctx locals eff src elaboration ty) :
    src.sameShape elaboration := by
  induction typing with
  | lit | primOp | ctor | var => simp [Expr.sameShape]
  | lambda _ _ _ _ _ _ _ _ ih => simpa [Expr.sameShape] using ih
  | app _ _ _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | appLent _ _ _ _ _ ih => exact ⟨ih, by simp [Expr.sameShape]⟩
  | appAt _ _ _ _ _ ih => exact ⟨ih, by simp [Expr.sameShape]⟩
  | letMono _ _ ihr ihb => exact ⟨ihr, ihb⟩
  | letPoly _ _ _ _ ihr ihb => exact ⟨ihr, ihb⟩
  | fix _ _ _ _ _ ih => simpa [Expr.sameShape] using ih
  | @«match» k ctx locals eff scrutinee scrutineeElab type args decl branches branchesElab
      resultTy _ _ _ _ _ patterns _ aligned _ _ ihs ihb =>
      refine ⟨ihs, sameShapeBranches_of _ _ aligned fun i pattern body bodyElab hb hElab => ?_⟩
      have index := (patterns pattern
        (List.mem_map.mpr ⟨_, List.mem_of_getElem? hb, rfl⟩)).2
      exact ihb i pattern body bodyElab _ hb hElab (List.getElem?_eq_getElem index)

/-- The dbs in an elaboration's notes are variables. -/
theorem notesAreVars (typing : TypingWith sig Det k ctx locals eff src elaboration ty) :
    elaboration.NotesAreVars := by
  have app : ∀ {ctx : Ctx Empty} {locals : Nat} {eff effect : SemEff} {via : Via Elab}
      {function argument : Elab} {passing : SemMode}, CallEffect sig ctx locals eff effect via →
      function.NotesAreVars → argument.NotesAreVars →
      (Expr.app function argument passing via).NotesAreVars := by
    intro ctx locals eff effect via function argument passing call hf ha
    cases call with
    | pure => simp only [Expr.NotesAreVars]; exact ⟨hf, ha⟩
    | caught => simp only [Expr.NotesAreVars]; exact ⟨hf, ha, _, rfl⟩
    | ambient => simp only [Expr.NotesAreVars]; exact ⟨hf, ha⟩
  induction typing with
  | lit | primOp | ctor | var => simp [Expr.NotesAreVars]
  | lambda _ _ _ _ _ _ _ _ ih => simpa [Expr.NotesAreVars] using ih
  | app _ _ _ _ call ihf iha => exact app call ihf iha
  | appLent _ _ _ _ call ih => exact app call ih (by simp [Expr.NotesAreVars])
  | appAt _ _ _ _ call ih => exact app call ih (by simp [Expr.NotesAreVars])
  | letMono _ _ ihr ihb => simp only [Expr.NotesAreVars]; exact ⟨ihr, ihb⟩
  | letPoly _ _ _ _ ihr ihb => simp only [Expr.NotesAreVars]; exact ⟨ihr, ihb⟩
  | fix _ _ _ _ _ ih => simpa [Expr.NotesAreVars] using ih
  | @«match» k ctx locals eff scrutinee scrutineeElab type args decl branches branchesElab
      resultTy _ _ _ _ _ patterns _ aligned _ _ ihs ihb =>
      simp only [Expr.NotesAreVars]
      refine ⟨ihs, notesAreVarsBranches_of _ fun i pattern bodyElab hElab => ?_⟩
      obtain ⟨body, hb⟩ := exists_branch_of_map_fst aligned.symm hElab
      have index := (patterns pattern
        (List.mem_map.mpr ⟨_, List.mem_of_getElem? hb, rfl⟩)).2
      exact ihb i pattern body bodyElab _ hb hElab (List.getElem?_eq_getElem index)

end TypingWith

theorem Elaborates.typing (elaborates : Elaborates sig k ctx locals eff src elaboration ty) :
    Typing sig k ctx locals eff src elaboration ty :=
  TypingWith.mono (fun _ _ _ _ _ _ _ _ => trivial) elaborates

/-- An elaboration's matches are exhaustive if its source's are. -/
theorem Exhaustive.of_typing {src : Source} {elaboration : Elab}
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty)
    (exhaustive : Exhaustive sig src) : Exhaustive sig elaboration :=
  exhaustive.of_sameShape typing.sameShape typing.notesAreVars

/-! ## From checking to owning -/

/-- The usages say of each variable whether it is affine, as its type does. -/
def Ctx.Agrees (sig : Signature) (ctx : Ctx Empty) (usages : List Usage) : Prop :=
  List.Forall₂ (fun scheme usage => scheme.body.Affine sig ↔ usage ≠ .unrestricted) ctx usages

/-- What a usage becomes when each mode variable `level` is replaced by
`h level`: a parameter taken at `level` is then owned, borrowed, or taken at
another mode variable. -/
def Usage.substModes (h : Nat → SemMode) : Usage → Usage
  | .affine (.atMode level consumed) =>
      match h level with
      | .own => .affine (.owned consumed)
      | .rigid level' => .affine (.atMode level' consumed)
      | .borrow | .bvar _ => .affine .borrowed
  | usage => usage

/-! ### Usages -/

private theorem Usage.Le.refl (usage : Usage) : usage.Le usage := Or.inl rfl

private theorem Usage.Le.trans {a b c : Usage} (ab : a.Le b) (bc : b.Le c) : a.Le c := by
  rcases ab with rfl | ⟨rfl, rfl⟩ | ⟨level, rfl, rfl⟩
  · exact bc
  · rcases bc with rfl | ⟨h, _⟩ | ⟨_, h, _⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · simp at h
    · simp at h
  · rcases bc with rfl | ⟨h, _⟩ | ⟨_, h, _⟩
    · exact Or.inr (Or.inr ⟨level, rfl, rfl⟩)
    · simp at h
    · simp at h

private theorem usagesLe_refl : ∀ usages : List Usage, List.Forall₂ Usage.Le usages usages
  | [] => .nil
  | _ :: rest => .cons (Usage.Le.refl _) (usagesLe_refl rest)

private theorem usagesLe_trans {a b c : List Usage} (ab : List.Forall₂ Usage.Le a b)
    (bc : List.Forall₂ Usage.Le b c) : List.Forall₂ Usage.Le a c := by
  induction ab generalizing c with
  | nil => exact bc
  | cons head _ ih =>
      cases bc with
      | cons head' tail' => exact .cons (head.trans head') (ih tail')

private theorem usagesLe_set {usages : List Usage} {index : Nat} {usage next : Usage}
    (found : usages[index]? = some usage) (le : usage.Le next) :
    List.Forall₂ Usage.Le usages (usages.set index next) := by
  induction usages generalizing index with
  | nil => simp at found
  | cons head rest ih =>
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          exact .cons le (usagesLe_refl _)
      | succ index => exact .cons (Usage.Le.refl _) (ih (by simpa using found))

private theorem Usage.PassAt.le {level : Nat} {usage passed : Usage}
    (pass : Usage.PassAt level usage passed) : usage.Le passed := by
  unfold Usage.PassAt at pass
  split at pass
  · exact Or.inr (Or.inl ⟨rfl, pass⟩)
  · obtain ⟨rfl, rfl⟩ := pass
    exact Or.inr (Or.inr ⟨_, rfl, rfl⟩)
  · exact pass.elim

/-- Every mode level that the usages mention is below `k`. -/
private def LevelsBelow (k : Nat) (usages : List Usage) : Prop :=
  ∀ level consumed, .affine (.atMode level consumed) ∈ usages → level < k

private theorem LevelsBelow.cons {usage : Usage} {usages : List Usage}
    (head : ∀ level consumed, usage = .affine (.atMode level consumed) → level < k)
    (tail : LevelsBelow k usages) : LevelsBelow k (usage :: usages) := by
  intro level consumed mem
  rcases List.mem_cons.mp mem with h | h
  · exact head level consumed h.symm
  · exact tail level consumed h

private theorem LevelsBelow.mono {usages : List Usage} (levels : LevelsBelow k usages)
    (le : k ≤ k') : LevelsBelow k' usages :=
  fun level consumed mem => Nat.lt_of_lt_of_le (levels level consumed mem) le

private theorem LevelsBelow.of_le {usages after : List Usage} (levels : LevelsBelow k usages)
    (le : List.Forall₂ Usage.Le usages after) : LevelsBelow k after := by
  induction le with
  | nil => exact levels
  | @cons a b _ _ head _ ih =>
      refine .cons (fun level consumed eq => ?_) (ih fun level consumed mem =>
        levels level consumed (List.mem_cons_of_mem _ mem))
      subst eq
      rcases head with rfl | ⟨_, h⟩ | ⟨level', rfl, h⟩
      · exact levels level consumed (by simp)
      · simp at h
      · simp only [Usage.affine.injEq, Access.atMode.injEq] at h
        exact levels level false (by simp [h.1])

private theorem ofTy_levels {sig : Signature} {ty : SemTy} :
    ∀ level consumed, Usage.ofTy sig ty = .affine (.atMode level consumed) → level < k := by
  intro level consumed eq
  unfold Usage.ofTy at eq
  split at eq <;> simp at eq

private theorem substModes_congr {h h' : Nat → SemMode} {usages : List Usage}
    (levels : LevelsBelow k usages) (agree : ∀ l < k, h' l = h l) :
    usages.map (·.substModes h') = usages.map (·.substModes h) := by
  refine List.map_congr_left fun usage mem => ?_
  cases usage with
  | unrestricted => rfl
  | affine access =>
      cases access with
      | borrowed => rfl
      | owned => rfl
      | atMode level consumed =>
          simp only [Usage.substModes, agree level (levels level consumed mem)]

private theorem substModes_ofTy (h : Nat → SemMode) (sig : Signature) (ty : SemTy) :
    (Usage.ofTy sig ty).substModes h = Usage.ofTy sig ty := by
  unfold Usage.ofTy
  split <;> rfl

private theorem substModes_enter (h : Nat → SemMode) (usage : Usage) :
    usage.enter.substModes h = (usage.substModes h).enter := by
  cases usage with
  | unrestricted => rfl
  | affine access =>
      cases access with
      | borrowed => rfl
      | owned => rfl
      | atMode level consumed =>
          simp only [Usage.substModes, Usage.enter]
          cases h level with
          | var v => exact v.elim
          | _ => rfl

private theorem substModes_live {h : Nat → SemMode} {usage : Usage} (live : usage.Live) :
    (usage.substModes h).Live := by
  cases usage with
  | unrestricted => exact live.elim
  | affine access =>
      cases access with
      | borrowed => trivial
      | owned => exact live
      | atMode level consumed =>
          cases consumed with
          | true => exact live.elim
          | false =>
              simp only [Usage.substModes]
              split <;> trivial

private theorem substModes_le {h : Nat → SemMode} {a b : Usage} (le : a.Le b) :
    (a.substModes h).Le (b.substModes h) := by
  rcases le with rfl | ⟨rfl, rfl⟩ | ⟨level, rfl, rfl⟩
  · exact Usage.Le.refl _
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · simp only [Usage.substModes]
    cases h level with
    | own => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | rigid level' => exact Or.inr (Or.inr ⟨level', rfl, rfl⟩)
    | borrow => exact Usage.Le.refl _
    | bvar => exact Usage.Le.refl _
    | var v => exact v.elim

private theorem usagesLe_substModes {h : Nat → SemMode} {a b : List Usage}
    (le : List.Forall₂ Usage.Le a b) :
    List.Forall₂ Usage.Le (a.map (·.substModes h)) (b.map (·.substModes h)) := by
  induction le with
  | nil => exact .nil
  | cons head _ ih => exact .cons (substModes_le head) ih

/-! ### Agreement -/

private theorem Ctx.Agrees.of_le {sig : Signature} {ctx : Ctx Empty} {usages after : List Usage}
    (agrees : ctx.Agrees sig usages) (le : List.Forall₂ Usage.Le usages after) :
    ctx.Agrees sig after := by
  induction agrees generalizing after with
  | nil => cases le; exact .nil
  | @cons _ usage _ _ head _ ih =>
      cases le with
      | @cons _ next _ _ headLe tailLe =>
          refine .cons (head.trans ?_) (ih tailLe)
          rcases headLe with rfl | ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp

private theorem Ctx.Agrees.get {sig : Signature} {ctx : Ctx Empty} {usages : List Usage}
    {index : Nat} {scheme : Scheme Empty} {usage : Usage} (agrees : ctx.Agrees sig usages)
    (found : ctx[index]? = some scheme) (held : usages[index]? = some usage) :
    scheme.body.Affine sig ↔ usage ≠ .unrestricted := by
  induction agrees generalizing index with
  | nil => simp at found
  | cons head _ ih =>
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found held
          subst found held
          exact head
      | succ index => exact ih (by simpa using found) (by simpa using held)

private theorem ofTy_agrees (sig : Signature) (ty : SemTy) :
    ty.Affine sig ↔ Usage.ofTy sig ty ≠ .unrestricted := by
  unfold Usage.ofTy
  split <;> simp [*]

private theorem Ctx.Agrees.enter {sig : Signature} {ctx : Ctx Empty} {usages : List Usage}
    (agrees : ctx.Agrees sig usages) : ctx.Agrees sig (usages.map Usage.enter) := by
  induction agrees with
  | nil => exact .nil
  | @cons _ usage _ _ head _ ih =>
      refine .cons (head.trans ?_) ih
      cases usage <;> simp [Usage.enter]

private theorem Ctx.Agrees.append {sig : Signature} {front ctx : Ctx Empty}
    {frontUsages usages : List Usage} (first : front.Agrees sig frontUsages)
    (rest : ctx.Agrees sig usages) : (front ++ ctx).Agrees sig (frontUsages ++ usages) := by
  induction first with
  | nil => exact rest
  | cons head _ ih => exact .cons head ih

private theorem fields_agree {sig : Signature} {ctor : CtorDecl} {args hidden : List SemTy}
    (notAffine : ∀ arg ∈ args ++ hidden, ¬ arg.Affine sig) :
    (ctor.fieldCtx args hidden).Agrees sig (ctor.fieldUsages sig) := by
  refine List.rel_reverse ?_
  induction ctor.fields with
  | nil => exact .nil
  | cons field rest ih =>
      exact .cons ((Ty.affine_instantiate notAffine).trans (ofTy_agrees sig field)) ih

private theorem ofParam_agrees (sig : Signature) (ty : SemTy) (mode : SemMode) :
    ty.Affine sig ↔ Usage.ofParam sig ty mode ≠ .unrestricted := by
  unfold Usage.ofParam
  split
  · exact ofTy_agrees sig ty
  · split <;> simp [*]
  all_goals split <;> simp [*]

private theorem ofParam_levels {sig : Signature} {ty : SemTy} {mode : SemMode}
    (wf : mode.WF k) :
    ∀ level consumed, Usage.ofParam sig ty mode = .affine (.atMode level consumed) →
      level < k := by
  intro level consumed eq
  unfold Usage.ofParam at eq
  split at eq
  · exact ofTy_levels level consumed eq
  · split at eq
    · simp only [Usage.affine.injEq, Access.atMode.injEq] at eq
      rw [← eq.1]
      exact wf
    · simp at eq
  all_goals split at eq <;> simp at eq

/-! ### Substituting rigid variables -/

private theorem substRigids_ty_wf {ty : SemTy} {f : Nat → SemTy} {g : Nat → SemEff}
    {h : Nat → SemMode} (wf : ty.WF k) (images : ∀ l < k, (f l).WF k')
    (effectImages : ∀ l < k, (g l).WF k') (modeImages : ∀ l < k, (h l).WF k') :
    (ty.substRigids f g h).WF k' :=
  Scheme.substRigids_wf (scheme := Scheme.mono ty) wf images effectImages modeImages

private theorem substRigids_ty_congr {ty : SemTy} {f f' : Nat → SemTy} {g g' : Nat → SemEff}
    {h h' : Nat → SemMode} (wf : ty.WF k)
    (agree : ∀ l < k, f' l = f l ∧ g' l = g l ∧ h' l = h l) :
    ty.substRigids f' g' h' = ty.substRigids f g h :=
  congrArg Scheme.body (Scheme.substRigids_congr (scheme := Scheme.mono ty) wf
    (fun l hl => (agree l hl).1) (fun l hl => (agree l hl).2.1) (fun l hl => (agree l hl).2.2))

private theorem substRigids_eff_congr {eff : SemEff} {f f' : Nat → SemTy} {g g' : Nat → SemEff}
    {h h' : Nat → SemMode} (wf : eff.WF k)
    (agree : ∀ l < k, f' l = f l ∧ g' l = g l ∧ h' l = h l) :
    eff.substRigids f' g' h' = eff.substRigids f g h := by
  have arrowWF : (Ty.arrow (.prim .unit) .borrow eff (.prim .unit) : SemTy).WF k :=
    ⟨trivial, trivial, wf, trivial⟩
  exact (Ty.arrow.inj (substRigids_ty_congr arrowWF agree)).2.2.1

private theorem substRigids_ctx_congr {ctx : Ctx Empty} {f f' : Nat → SemTy}
    {g g' : Nat → SemEff} {h h' : Nat → SemMode} (wf : ctx.WF k)
    (agree : ∀ l < k, f' l = f l ∧ g' l = g l ∧ h' l = h l) :
    ctx.map (·.substRigids f' g' h') = ctx.map (·.substRigids f g h) :=
  List.map_congr_left fun scheme mem => Scheme.substRigids_congr (wf scheme mem)
    (fun l hl => (agree l hl).1) (fun l hl => (agree l hl).2.1) (fun l hl => (agree l hl).2.2)

/-- A closed scheme's instance, substituted, is still an instance of it. -/
private theorem instanceIn_closed {sig : Signature} {scheme : Scheme Empty} {ty : SemTy}
    {f : Nat → SemTy} {g : Nat → SemEff} {h : Nat → SemMode} (closed : scheme.WF 0)
    (inst : scheme.InstanceIn sig k ty)
    (images : ∀ l < k, (f l).WF k' ∧ ¬ (f l).Affine sig ∧ (f l).ModesOk sig)
    (effectImages : ∀ l < k, (g l).WF k') (modeImages : ∀ l < k, (h l).WF k') :
    scheme.InstanceIn sig k' (ty.substRigids f g h) := by
  have wf : scheme.WF k :=
    Ty.Scoped.mono closed (Nat.zero_le _) (le_refl _) (le_refl _) (le_refl _)
  have result := inst.substRigids wf images effectImages modeImages
  rwa [Scheme.substRigids_eq_self closed (fun l hl => absurd hl (Nat.not_lt_zero l))
    (fun l hl => absurd hl (Nat.not_lt_zero l))
    (fun l hl => absurd hl (Nat.not_lt_zero l))] at result

/-- A constructor's field context, with its fresh levels replaced by `hidden`. -/
private theorem fieldCtx_substRigids {sig : Signature} {decl : DataDecl} {ctor : CtorDecl}
    {args hidden : List SemTy} {f : Nat → SemTy} {g : Nat → SemEff} {h : Nat → SemMode}
    (found : sig.data? type = some decl) (mem : ctor ∈ decl.ctors)
    (length : args.length = decl.params)
    (block : (rigidBlock k ctor.existentials).map (·.substRigids f g h) = hidden) :
    (ctor.fieldCtx args (rigidBlock k ctor.existentials)).map (·.substRigids f g h) =
      ctor.fieldCtx (args.map (·.substRigids f g h)) hidden := by
  unfold CtorDecl.fieldCtx
  rw [List.map_reverse, List.map_map]
  refine congrArg List.reverse (List.map_congr_left fun field hfield => ?_)
  have scoped_ : field.Scoped 0 (args ++ rigidBlock k ctor.existentials).length 0 0 := by
    have := (Signature.data?_eq_some found).2.1 ctor mem field hfield
    simpa [rigidBlock, length] using this
  have key := Scheme.inst_substRigids
    (scheme := ⟨(args ++ rigidBlock k ctor.existentials).length, 0, 0, field⟩)
    (args ++ rigidBlock k ctor.existentials) [] [] (k := 0) (rigids := 0) scoped_
    (f := f) (g := g) (h := h) (fun l hl => absurd hl (Nat.not_lt_zero l))
    (fun l hl => absurd hl (Nat.not_lt_zero l)) (fun l hl => absurd hl (Nat.not_lt_zero l))
  rw [Scheme.substRigids_eq_self scoped_ (fun l hl => absurd hl (Nat.not_lt_zero l))
    (fun l hl => absurd hl (Nat.not_lt_zero l))
    (fun l hl => absurd hl (Nat.not_lt_zero l))] at key
  simp only [Scheme.inst, List.map_append, List.map_nil, block] at key
  exact congrArg Scheme.mono key

/-- The note on a call makes its read one that can happen here. -/
private theorem readsLive {sig : Signature} {ctx : Ctx Empty} {locals : Nat}
    {eff effect : SemEff} {via : Via Elab} {usages : List Usage}
    (call : CallEffect sig ctx locals eff effect via) (live : Usage.ViaLive usages via)
    (cur : VersionTag) (k' : Nat) (f : Nat → SemTy) (g : Nat → SemEff) (h : Nat → SemMode)
    (state : DbState) :
    ReadsLive sig cur k' (ctx.map (·.substRigids f g h)) locals (eff.substRigids f g h)
      ⟨usages.map (·.substModes h), state⟩ (effect.substRigids f g h) := by
  cases call with
  | pure => exact .pure
  | ambient => exact .caller
  | @caught version index hasDb catches =>
      obtain ⟨usage, held, usageLive⟩ := live
      refine ReadsLive.var (version := version.substRigids f g h) (index := index)
        (usage := usage.substModes h) hasDb catches.1 ?_ ?_ (substModes_live usageLive)
      · rw [List.getElem?_map, catches.2.1]; rfl
      · simp only [List.getElem?_map, held, Option.map_some]

/-- The induction behind `TypingWith.owned_subst`: checking only uses things up,
and the program is owned under every substitution. -/
private theorem owned_aux (typing : TypingWith sig Det k ctx locals eff src elaboration ty) :
    ∀ {usages after : List Usage}, ctx.WF k → eff.WF k → Affine sig usages elaboration after →
      ctx.Agrees sig usages →
      List.Forall₂ Usage.Le usages after ∧
        (LevelsBelow k usages →
          ∀ (k' : Nat) (f : Nat → SemTy) (g : Nat → SemEff) (h : Nat → SemMode),
            (∀ l < k, (f l).WF k' ∧ ¬ (f l).Affine sig ∧ (f l).ModesOk sig) →
            (∀ l < k, (g l).WF k') → (∀ l < k, (h l).WF k') →
            ∀ (cur : VersionTag) (state : DbState), state ≠ .live →
              Owned sig cur k' (ctx.map (·.substRigids f g h)) locals (eff.substRigids f g h)
                ⟨usages.map (·.substModes h), state⟩ elaboration (ty.substRigids f g h)
                ⟨after.map (·.substModes h), state⟩) := by
  induction typing with
  | @lit k ctx locals eff literal =>
      intro usages after _ _ affine _
      cases affine
      refine ⟨usagesLe_refl _, fun _ k' f g h _ _ _ cur state _ => ?_⟩
      rw [show (literal.ty : SemTy).substRigids f g h = literal.ty by cases literal <;> rfl]
      exact .lit
  | primOp found inst =>
      intro usages after _ _ affine _
      cases affine
      exact ⟨usagesLe_refl _, fun _ k' f g h images effectImages modeImages cur state _ =>
        .primOp found (instanceIn_closed (PrimOp.scheme_ok found).1 inst images effectImages
          modeImages)⟩
  | ctor found inst =>
      intro usages after _ _ affine _
      cases affine
      exact ⟨usagesLe_refl _, fun _ k' f g h images effectImages modeImages cur state _ =>
        .ctor found (instanceIn_closed (Signature.ctorScheme_ok found).1 inst images
          effectImages modeImages)⟩
  | @var ctx index scheme k locals eff ty found inst =>
      intro usages after ctxWF _ affine agrees
      have schemeWF := ctxWF _ (List.mem_of_getElem? found)
      have tyWF := inst.wf schemeWF (le_refl _)
      have found' : ∀ (f : Nat → SemTy) (g : Nat → SemEff) (h : Nat → SemMode),
          (ctx.map (·.substRigids f g h))[index]? = some (scheme.substRigids f g h) := by
        intro f g h
        simp [found]
      cases affine with
      | varFree held =>
          refine ⟨usagesLe_refl _, fun _ k' f g h images effectImages modeImages cur state _ => ?_⟩
          have notAffine : ¬ ty.Affine sig := fun isAffine =>
            (agrees.get found held).mp (inst.affine_iff.mp isAffine) rfl
          refine .varFree (found' f g h)
            (inst.substRigids schemeWF images effectImages modeImages) ?_ ?_
          · exact (Ty.affine_substRigids tyWF (fun l hl => (images l hl).2.1)).not.mpr notAffine
          · simp only [List.getElem?_map, held, Option.map_some]; rfl
      | varConsume held =>
          refine ⟨usagesLe_set held (Or.inr (Or.inl ⟨rfl, rfl⟩)),
            fun _ k' f g h images effectImages modeImages cur state _ => ?_⟩
          have isAffine : ty.Affine sig :=
            inst.affine_iff.mpr ((agrees.get found held).mpr (by simp))
          rw [List.map_set]
          refine .varConsume (found' f g h)
            (inst.substRigids schemeWF images effectImages modeImages) ?_ ?_
          · exact (Ty.affine_substRigids tyWF (fun l hl => (images l hl).2.1)).mpr isAffine
          · simp only [List.getElem?_map, held, Option.map_some]; rfl
  | @lambda mode written param paramTy k ctx bodyEff body bodyElab bodyTy locals eff paramWF
      paramOk effWF' modeWF _ kind _ _ ih =>
      intro usages after ctxWF _ affine agrees
      cases affine with
      | lambda bodyAffine =>
          have inner := ih (ctxWF_cons paramWF ctxWF) effWF' bodyAffine
            (.cons (ofParam_agrees _ _ _) agrees.enter)
          refine ⟨usagesLe_refl _, fun levels k' f g h images effectImages modeImages cur state
            _ => ?_⟩
          have arrowWF : (Ty.arrow paramTy mode bodyEff (.prim .unit) : SemTy).WF k :=
            ⟨paramWF, modeWF, effWF', trivial⟩
          have arrowWF' := substRigids_ty_wf arrowWF (fun l hl => (images l hl).1) effectImages
            modeImages
          have affineIff : (paramTy.substRigids f g h).Affine sig ↔ paramTy.Affine sig :=
            Ty.affine_substRigids paramWF (fun l hl => (images l hl).2.1)
          have enterLevels : LevelsBelow k (usages.map Usage.enter) := by
            intro level consumed mem
            obtain ⟨usage, _, h⟩ := List.mem_map.mp mem
            cases usage <;> simp [Usage.enter] at h
          have body' := inner.2 (.cons (ofParam_levels modeWF) enterLevels) k' f g h images
            effectImages modeImages cur .inside (by decide)
          have usageEq : (Usage.ofParam sig paramTy mode).substModes h =
              Usage.ofParam sig (paramTy.substRigids f g h) (mode.substRigids f g h) := by
            have ofTyEq : Usage.ofTy sig (paramTy.substRigids f g h) =
                Usage.ofTy sig paramTy := by
              simp only [Usage.ofTy, affineIff]
            cases mode with
            | own => exact (substModes_ofTy _ _ _).trans ofTyEq.symm
            | borrow =>
                show Usage.substModes h (if _ then _ else _) = if _ then _ else _
                simp only [affineIff]
                split <;> rfl
            | bvar i => exact absurd modeWF (Nat.not_lt_zero i)
            | var v => exact v.elim
            | rigid level =>
                have modeWF' := modeImages level modeWF
                change Usage.substModes h (if _ then _ else _) = Usage.ofParam sig _ (h level)
                revert modeWF'
                cases eq : h level with
                | own =>
                    intro _
                    simp only [Usage.ofParam, Usage.ofTy, affineIff]
                    split <;> simp [Usage.substModes, eq]
                | rigid level' =>
                    intro _
                    simp only [Usage.ofParam, affineIff]
                    split <;> simp [Usage.substModes, eq]
                | borrow =>
                    intro _
                    simp only [Usage.ofParam, affineIff]
                    split <;> simp [Usage.substModes, eq]
                | bvar i => intro wf; exact absurd wf (Nat.not_lt_zero i)
                | var v => exact v.elim
          have enterEq : (usages.map Usage.enter).map (·.substModes h) =
              (usages.map (·.substModes h)).map Usage.enter := by
            simp only [List.map_map]
            exact List.map_congr_left fun usage _ => substModes_enter h usage
          rw [List.map_cons, List.map_cons, usageEq, enterEq] at body'
          refine Owned.lambda (bodyAfter := _) arrowWF'.1 ?_ arrowWF'.2.2.1 arrowWF'.2.1 ?_ body'
          · exact Ty.modesOk_substRigids paramWF (fun l hl => (images l hl).2.1)
              (fun l hl => (images l hl).2.2) paramOk
          · rcases kind with borrow | isAffine
            · cases mode <;> first | exact borrow.elim | exact Or.inl trivial
            · exact Or.inr (affineIff.mpr isAffine)
  | @app k ctx locals eff function functionElab domain mode effect resultTy argument argumentElab
      via functionTyping _ kind _ call ihf iha =>
      intro usages after ctxWF effWF affine agrees
      cases affine with
      | app functionAffine argumentAffine live =>
          have first := ihf ctxWF effWF functionAffine agrees
          have second := iha ctxWF effWF argumentAffine (agrees.of_le first.1)
          refine ⟨usagesLe_trans first.1 second.1,
            fun levels k' f g h images effectImages modeImages cur state notLive => ?_⟩
          have domainWF := (functionTyping.regular ctxWF).1
          refine Owned.app
            (first.2 levels k' f g h images effectImages modeImages cur state notLive)
            (second.2 (levels.of_le first.1) k' f g h images effectImages modeImages cur state
              notLive) ?_
            (Or.inr (readsLive call live cur k' f g h state))
          rcases kind with rfl | notAffine
          · exact Or.inl rfl
          · exact Or.inr ((Ty.affine_substRigids domainWF
              (fun l hl => (images l hl).2.1)).not.mpr notAffine)
  | @appLent k ctx locals eff function functionElab version effect resultTy index via _ hasDb
      found outer call ih =>
      intro usages after ctxWF effWF affine agrees
      cases affine with
      | appLent functionAffine lent live =>
          have first := ih ctxWF effWF functionAffine agrees
          refine ⟨first.1, fun levels k' f g h images effectImages modeImages cur state
            notLive => ?_⟩
          obtain ⟨usage, held, usageLive⟩ := lent
          refine Owned.appLend
            (first.2 levels k' f g h images effectImages modeImages cur state notLive) hasDb
            (Lends.var (version := version.substRigids f g h) (usage := usage.substModes h)
              ?_ ?_ (substModes_live usageLive) (fun le => ?_))
            (Or.inr (readsLive call live cur k' f g h state))
            ⟨usagesLe_refl _, Or.inl rfl⟩
          · rw [List.getElem?_map, found]; rfl
          · simp only [List.getElem?_map, held, Option.map_some]
          · rw [outer le]; rfl
  | @appAt k ctx locals eff function functionElab version level effect resultTy index via
      functionTyping hasDb found isLocal call ih =>
      intro usages after ctxWF effWF affine agrees
      cases affine with
      | @appAt _ _ middle _ usage _ passed _ functionAffine held pass live =>
          have first := ih ctxWF effWF functionAffine agrees
          refine ⟨usagesLe_trans first.1 (usagesLe_set held pass.le),
            fun levels k' f g h images effectImages modeImages cur state notLive => ?_⟩
          have levelLt : level < k := (functionTyping.regular ctxWF).2.1
          have function' := first.2 levels k' f g h images effectImages modeImages cur state
            notLive
          have found' : (ctx.map (·.substRigids f g h))[index]? =
              some (.mono (Ty.db (version.substRigids f g h))) := by
            rw [List.getElem?_map, found]; rfl
          have held' : (middle.map (·.substModes h))[index]? = some (usage.substModes h) := by
            simp only [List.getElem?_map, held, Option.map_some]
          have modeWF := modeImages level levelLt
          have arrowEq : (Ty.arrow (Ty.db version) (.rigid level) effect resultTy).substRigids
              f g h = .arrow (Ty.db (version.substRigids f g h)) (h level)
                (effect.substRigids f g h) (resultTy.substRigids f g h) := rfl
          rw [arrowEq] at function'
          have shapes : (usage = .affine (.owned false) ∧ passed = .affine (.owned true)) ∨
              (usage = .affine (.atMode level false) ∧
                passed = .affine (.atMode level true)) := by
            unfold Usage.PassAt at pass
            split at pass
            · exact Or.inl ⟨rfl, pass⟩
            · obtain ⟨rfl, rfl⟩ := pass
              exact Or.inr ⟨rfl, rfl⟩
            · exact pass.elim
          have callOk := Or.inr (a := (functionElab.substAt 0 functionElab).Waiting ∧ False)
            (readsLive call live cur k' f g h state)
          rcases callOk with ⟨_, impossible⟩ | reads
          · exact impossible.elim
          cases eq : h level with
          | own =>
              rw [eq] at function'
              have owned : usage.substModes h = .affine (.owned false) ∧
                  passed.substModes h = .affine (.owned true) := by
                rcases shapes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨rfl, rfl⟩
                · simp [Usage.substModes, eq]
              have argument' : Owned sig cur k' (ctx.map (·.substRigids f g h)) locals
                  (eff.substRigids f g h) ⟨middle.map (·.substModes h), state⟩ (.var index)
                  (Ty.db (version.substRigids f g h))
                  ⟨(middle.set index passed).map (·.substModes h), state⟩ := by
                rw [List.map_set, owned.2]
                exact .varConsume found' (Scheme.instanceIn_mono.mpr rfl)
                  (Signature.HasDb.affine hasDb _) (owned.1 ▸ held')
              exact .app function' argument' (Or.inl rfl) (Or.inr reads)
          | rigid level' =>
              rw [eq] at function'
              have pass' : Usage.PassAt level' (usage.substModes h) (passed.substModes h) := by
                rcases shapes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact rfl
                · simp [Usage.substModes, eq, Usage.PassAt]
              refine .appAt function' hasDb ?_ (Or.inr reads)
              rw [List.map_set]
              exact PassesOn.var (held := ⟨_, state⟩) found' isLocal held' pass'
          | borrow =>
              rw [eq] at function'
              have usageLive : (usage.substModes h).Live := by
                rcases shapes with ⟨rfl, _⟩ | ⟨rfl, _⟩
                · trivial
                · simp [Usage.substModes, eq, Usage.Live]
              have liveBefore : Usage.ViaLive middle via := by
                cases via with
                | pure => trivial
                | caller => trivial
                | db db =>
                    cases db with
                    | var other =>
                        obtain ⟨u, hu, uLive⟩ := live
                        by_cases same : index = other
                        · subst same
                          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp held).1,
                            Option.some.injEq] at hu
                          subst hu
                          rcases shapes with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact uLive.elim
                        · rw [List.getElem?_set_ne same] at hu
                          exact ⟨u, hu, uLive⟩
                    | _ => exact live.elim
              refine .appLend function' hasDb
                (Lends.var found' held' usageLive (fun le => absurd isLocal (not_lt.mpr le)))
                (Or.inr (readsLive call liveBefore cur k' f g h state))
                ⟨usagesLe_substModes (usagesLe_set held pass.le), Or.inl rfl⟩
          | bvar i => rw [eq] at modeWF; exact absurd modeWF (Nat.not_lt_zero i)
          | var v => exact v.elim
  | @letMono k ctx locals eff rhs rhsElab rhsTy body bodyElab bodyTy rhsTyping _ ihr ihb =>
      intro usages after ctxWF effWF affine agrees
      cases affine with
      | @letIn _ _ middle _ bound _ _ rhsAffine bodyAffine =>
          have rhsWF := rhsTyping.regular ctxWF
          have first := ihr ctxWF effWF rhsAffine agrees
          have second := ihb (ctxWF_cons rhsWF ctxWF) effWF bodyAffine
            (.cons (ofTy_agrees _ _) (agrees.of_le first.1))
          have tail : List.Forall₂ Usage.Le middle after := by
            cases second.1 with
            | cons _ tail => exact tail
          refine ⟨usagesLe_trans first.1 tail,
            fun levels k' f g h images effectImages modeImages cur state notLive => ?_⟩
          have rhsWF' := substRigids_ty_wf rhsWF (fun l hl => (images l hl).1) effectImages
            modeImages
          have rhs' := first.2 levels k' f g h images effectImages modeImages cur state notLive
          have body' := second.2 (.cons ofTy_levels (levels.of_le first.1)) k' f g h images
            effectImages modeImages cur state notLive
          have usageEq : (Usage.ofTy sig rhsTy).substModes h =
              Usage.ofTy sig (rhsTy.substRigids f g h) := by
            rw [substModes_ofTy]
            simp only [Usage.ofTy,
              Ty.affine_substRigids rhsWF (fun l hl => (images l hl).2.1)]
          change Owned _ _ _ _ _ _ ⟨(Usage.ofTy sig rhsTy :: middle).map _, _⟩ _ _
            ⟨(bound :: after).map _, _⟩ at body'
          rw [List.map_cons, List.map_cons, usageEq] at body'
          refine .letIn (scheme := Scheme.mono (rhsTy.substRigids f g h))
            (middle := ⟨middle.map (Usage.substModes h), state⟩) (bound := bound.substModes h)
            rhsWF' (fun k'' le ty inst => ?_) body'
          rw [Scheme.instanceIn_mono.mp inst]
          exact rhs'.mono_depth le
  | @letPoly k ctx locals eff rhs rhsElab ann scheme body bodyElab bodyTy comp _ _ _ ihr ihb =>
      intro usages after ctxWF effWF affine agrees
      cases affine with
      | @letIn _ _ middle _ bound _ _ rhsAffine bodyAffine =>
          have deeper : k ≤ k + scheme.depth := Nat.le_add_right _ _
          have first := ihr (Ctx.WF.mono ctxWF deeper)
            (Ty.Eff.Scoped.mono effWF deeper (le_refl _) (le_refl _) (le_refl _)) rhsAffine agrees
          have bodyAgrees : (scheme.skolemize k).Affine sig ↔ scheme.body.Affine sig :=
            (Scheme.InstanceIn.skolemize sig scheme k).affine_iff
          have second := ihb (ctxWF_cons comp.wf ctxWF) effWF bodyAffine
            (.cons (bodyAgrees.symm.trans (ofTy_agrees sig (scheme.skolemize k)))
              (agrees.of_le first.1))
          have tail : List.Forall₂ Usage.Le middle after := by
            cases second.1 with
            | cons _ tail => exact tail
          refine ⟨usagesLe_trans first.1 tail,
            fun levels k' f g h images effectImages modeImages cur state notLive => ?_⟩
          have schemeWF' := Scheme.substRigids_wf comp.wf (fun l hl => (images l hl).1)
            effectImages modeImages
          have middleLevels := levels.of_le first.1
          -- The generic check, at the substitution behind one instance.
          have instanceOf : ∀ k'', k' ≤ k'' → ∀ ty,
              (scheme.substRigids f g h).InstanceIn sig k'' ty →
              ∃ f' g' h', (∀ l < k, f' l = f l ∧ g' l = g l ∧ h' l = h l) ∧
                (∀ l < k + scheme.depth,
                  (f' l).WF k'' ∧ ¬ (f' l).Affine sig ∧ (f' l).ModesOk sig) ∧
                (∀ l < k + scheme.depth, (g' l).WF k'') ∧
                (∀ l < k + scheme.depth, (h' l).WF k'') ∧
                (scheme.skolemize k).substRigids f' g' h' = ty := by
            intro k'' le ty inst
            exact Scheme.InstanceIn.of_substRigids comp.wf inst
              (fun l hl => ⟨Ty.Scoped.mono (images l hl).1 le (le_refl _) (le_refl _)
                (le_refl _), (images l hl).2⟩)
              (fun l hl => Ty.Eff.Scoped.mono (effectImages l hl) le (le_refl _) (le_refl _)
                (le_refl _))
              (fun l hl => Ty.Mode.Scoped.mono (modeImages l hl) le (le_refl _))
          have affineIff : (scheme.substRigids f g h).body.Affine sig ↔
              scheme.body.Affine sig := by
            obtain ⟨ty, inst⟩ := Scheme.InstanceIn.exists sig k' (scheme.substRigids f g h)
            obtain ⟨f', g', h', _, images', _, _, rfl⟩ := instanceOf k' (le_refl _) ty inst
            exact inst.affine_iff.symm.trans
              ((Ty.affine_substRigids (Scheme.skolemize_wf comp.wf)
                (fun l hl => (images' l hl).2.1)).trans bodyAgrees)
          have rhs' : ∀ k'', k' ≤ k'' → ∀ ty, (scheme.substRigids f g h).InstanceIn sig k'' ty →
              Owned sig cur k'' (ctx.map (·.substRigids f g h)) locals (eff.substRigids f g h)
                ⟨usages.map (·.substModes h), state⟩ rhsElab ty
                ⟨middle.map (·.substModes h), state⟩ := by
            intro k'' le ty inst
            obtain ⟨f', g', h', agree, images', effectImages', modeImages', rfl⟩ :=
              instanceOf k'' le ty inst
            have generic := first.2 (levels.mono deeper) k'' f' g' h' images' effectImages'
              modeImages' cur state notLive
            rwa [substRigids_ctx_congr ctxWF agree, substRigids_eff_congr effWF agree,
              substModes_congr levels (fun l hl => (agree l hl).2.2),
              substModes_congr middleLevels (fun l hl => (agree l hl).2.2)] at generic
          have body' := second.2 (.cons ofTy_levels middleLevels) k' f g h images effectImages
            modeImages cur state notLive
          have usageEq : (Usage.ofTy sig (scheme.skolemize k)).substModes h =
              Usage.ofTy sig (scheme.substRigids f g h).body := by
            rw [substModes_ofTy]
            simp only [Usage.ofTy, affineIff, bodyAgrees]
          change Owned _ _ _ _ _ _ ⟨(Usage.ofTy sig (scheme.skolemize k) :: middle).map _, _⟩ _ _
            ⟨(bound :: after).map _, _⟩ at body'
          rw [List.map_cons, List.map_cons, usageEq] at body'
          exact .letIn (scheme := scheme.substRigids f g h)
            (middle := ⟨middle.map (Usage.substModes h), state⟩) (bound := bound.substModes h)
            schemeWF' rhs' body'
  | @fix self selfTy k ctx body bodyElab locals eff selfWF selfOk notAffine _ _ ih =>
      intro usages after ctxWF _ affine agrees
      cases affine with
      | fix bodyAffine =>
          have unrestricted : Usage.ofTy sig selfTy = .unrestricted := if_neg notAffine
          rw [unrestricted] at bodyAffine
          have inner := ih (ctxWF_cons selfWF ctxWF) trivial bodyAffine
            (.cons (iff_of_false notAffine (by simp)) agrees.enter)
          refine ⟨usagesLe_refl _, fun levels k' f g h images effectImages modeImages cur state
            _ => ?_⟩
          have enterLevels : LevelsBelow k (usages.map Usage.enter) := by
            intro level consumed mem
            obtain ⟨usage, _, h⟩ := List.mem_map.mp mem
            cases usage <;> simp [Usage.enter] at h
          have body' := inner.2 (.cons (by simp) enterLevels) k' f g h images effectImages
            modeImages cur .inside (by decide)
          have enterEq : (usages.map Usage.enter).map (·.substModes h) =
              (usages.map (·.substModes h)).map Usage.enter := by
            simp only [List.map_map]
            exact List.map_congr_left fun usage _ => substModes_enter h usage
          rw [List.map_cons, List.map_cons, enterEq] at body'
          refine Owned.fix (bodyAfter := _)
            (substRigids_ty_wf selfWF (fun l hl => (images l hl).1) effectImages modeImages)
            (Ty.modesOk_substRigids selfWF (fun l hl => (images l hl).2.1)
              (fun l hl => (images l hl).2.2) selfOk)
            ((Ty.affine_substRigids selfWF (fun l hl => (images l hl).2.1)).not.mpr notAffine)
            body'
  | @«match» k ctx locals eff scrutinee scrutineeElab type args decl branches branchesElab
      resultTy scrutineeTyping found argsLen notAffine nonempty patterns arity aligned _ resultWF
      ihs ihb =>
      intro usages after ctxWF effWF affine agrees
      cases affine with
      | @«match» _ _ middle _ _ branchAfter scrutineeAffine branchAffine le =>
          have first := ihs ctxWF effWF scrutineeAffine agrees
          have argsWF := (Ty.apps_wf.mp (scrutineeTyping.regular ctxWF)).2
          have middleAgrees := agrees.of_le first.1
          have branch : ∀ (i : Nat) pattern body bodyElab ctor,
              branches[i]? = some (pattern, body) →
              branchesElab[i]? = some (pattern, bodyElab) →
              decl.ctors[pattern.ctor.index]? = some ctor →
              (List.Forall₂ Usage.Le (ctor.fieldUsages sig ++ middle) (branchAfter i) ∧
                (LevelsBelow (k + ctor.existentials) (ctor.fieldUsages sig ++ middle) →
                  ∀ (k' : Nat) (f : Nat → SemTy) (g : Nat → SemEff) (h : Nat → SemMode),
                    (∀ l < k + ctor.existentials,
                      (f l).WF k' ∧ ¬ (f l).Affine sig ∧ (f l).ModesOk sig) →
                    (∀ l < k + ctor.existentials, (g l).WF k') →
                    (∀ l < k + ctor.existentials, (h l).WF k') →
                    ∀ (cur : VersionTag) (state : DbState), state ≠ .live →
                      Owned sig cur k'
                        ((ctor.fieldCtx args (rigidBlock k ctor.existentials) ++ ctx).map
                          (·.substRigids f g h))
                        (locals + ctor.fields.length) (eff.substRigids f g h)
                        ⟨(ctor.fieldUsages sig ++ middle).map (·.substModes h), state⟩ bodyElab
                        (resultTy.substRigids f g h)
                        ⟨(branchAfter i).map (·.substModes h), state⟩)) ∧
                List.Forall₂ Usage.Le middle after := by
            intro i pattern body bodyElab ctor hb hElab hctor
            have mem := List.mem_of_getElem? hctor
            have data : sig.data? pattern.ctor.type = some decl := by
              rw [(patterns pattern (List.mem_map.mpr ⟨_, List.mem_of_getElem? hb, rfl⟩)).1]
              exact found
            have blockNotAffine : ∀ arg ∈ args ++ rigidBlock k ctor.existentials,
                ¬ arg.Affine sig := by
              intro arg harg
              rcases List.mem_append.mp harg with harg | harg
              · exact notAffine arg harg
              · simp only [rigidBlock, List.mem_map] at harg
                obtain ⟨_, _, rfl⟩ := harg
                simp [Ty.Affine, Ty.head?]
            have deeper : k ≤ k + ctor.existentials := Nat.le_add_right _ _
            have inner := ihb i pattern body bodyElab ctor hb hElab hctor
              (branchCtxWF found mem argsLen argsWF ctxWF)
              (Ty.Eff.Scoped.mono effWF deeper (le_refl _) (le_refl _) (le_refl _))
              (branchAffine i pattern bodyElab decl ctor hElab data hctor)
              (Ctx.Agrees.append (fields_agree blockNotAffine) middleAgrees)
            have dropped : List.Forall₂ Usage.Le middle
                ((branchAfter i).drop ctor.fields.length) := by
              have := List.forall₂_drop ctor.fields.length inner.1
              rwa [List.drop_left' (by simp [CtorDecl.fieldUsages])] at this
            exact And.intro inner
              (usagesLe_trans dropped (le i pattern bodyElab decl ctor hElab data hctor))
          have whole : List.Forall₂ Usage.Le middle after := by
            cases branches with
            | nil => exact absurd rfl nonempty
            | cons head rest =>
                obtain ⟨pattern, body⟩ := head
                obtain ⟨bodyElab, hElab⟩ :=
                  exists_branch_of_map_fst (i := 0) aligned (List.getElem?_cons_zero)
                have index := (patterns pattern (by simp)).2
                exact (branch 0 pattern body bodyElab _ rfl hElab
                  (List.getElem?_eq_getElem index)).2
          refine ⟨usagesLe_trans first.1 whole,
            fun levels k' f g h images effectImages modeImages cur state notLive => ?_⟩
          have scrutinee' := first.2 levels k' f g h images effectImages modeImages cur state
            notLive
          rw [Ty.substRigids_apps] at scrutinee'
          refine Owned.«match» (middle := ⟨middle.map (Usage.substModes h), state⟩)
            (branchAfter := fun i => ⟨(branchAfter i).map (Usage.substModes h), state⟩)
            (type := type) (args := args.map (Ty.substRigids f g h)) (decl := decl)
            scrutinee' found (by simpa using argsLen) ?_ ?_ ?_ ?_ ?_ ?_
          · intro arg harg
            obtain ⟨arg', harg', rfl⟩ := List.mem_map.mp harg
            exact (Ty.affine_substRigids (argsWF _ harg')
              (fun l hl => (images l hl).2.1)).not.mpr (notAffine _ harg')
          · intro empty
            apply nonempty
            rw [empty] at aligned
            exact List.map_eq_nil_iff.mp aligned.symm
          · rw [aligned]; exact patterns
          · rw [aligned]; exact arity
          · intro i pattern bodyElab ctor hElab hctor k'' le' hidden hiddenLen hiddenOk
            obtain ⟨body, hb⟩ := exists_branch_of_map_fst aligned.symm hElab
            have mem := List.mem_of_getElem? hctor
            let f' : Nat → SemTy := fun l =>
              if l < k then f l else hidden.getD (l - k) (.rigid l)
            let g' : Nat → SemEff := fun l => if l < k then g l else .pure
            let h' : Nat → SemMode := fun l => if l < k then h l else .borrow
            have agree : ∀ l < k, f' l = f l ∧ g' l = g l ∧ h' l = h l := by
              intro l hl
              simp [f', g', h', hl]
            have images' : ∀ l < k + ctor.existentials,
                (f' l).WF k'' ∧ ¬ (f' l).Affine sig ∧ (f' l).ModesOk sig := by
              intro l hl
              by_cases below : l < k
              · rw [(agree l below).1]
                exact ⟨Ty.Scoped.mono (images l below).1 le' (le_refl _) (le_refl _) (le_refl _),
                  (images l below).2⟩
              · have inRange : l - k < hidden.length := by omega
                have value : f' l = hidden[l - k] := by
                  simp only [f', if_neg below, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem inRange, Option.getD_some]
                rw [value]
                exact hiddenOk _ (List.getElem_mem inRange)
            have effectImages' : ∀ l < k + ctor.existentials, (g' l).WF k'' := by
              intro l _
              by_cases below : l < k
              · rw [(agree l below).2.1]
                exact Ty.Eff.Scoped.mono (effectImages l below) le' (le_refl _) (le_refl _)
                  (le_refl _)
              · simp only [g', if_neg below]; trivial
            have modeImages' : ∀ l < k + ctor.existentials, (h' l).WF k'' := by
              intro l _
              by_cases below : l < k
              · rw [(agree l below).2.2]
                exact Ty.Mode.Scoped.mono (modeImages l below) le' (le_refl _)
              · simp only [h', if_neg below]; trivial
            have branchLevels : LevelsBelow k (ctor.fieldUsages sig ++ middle) := by
              intro level consumed hmem
              rcases List.mem_append.mp hmem with hmem | hmem
              · simp only [CtorDecl.fieldUsages, List.mem_reverse, List.mem_map] at hmem
                obtain ⟨field, _, eq⟩ := hmem
                exact ofTy_levels level consumed eq
              · exact levels.of_le first.1 level consumed hmem
            have inner := (branch i pattern body bodyElab ctor hb hElab hctor).1
            have body' := inner.2 (branchLevels.mono (Nat.le_add_right _ _))
              k'' f' g' h' images' effectImages' modeImages' cur state notLive
            have block : (rigidBlock k ctor.existentials).map (·.substRigids f' g' h') =
                hidden := by
              apply List.ext_getElem
              · simp [rigidBlock, hiddenLen]
              · intro j _ hj
                simp only [rigidBlock, List.getElem_map, List.getElem_range]
                show f' (k + j) = hidden[j]
                simp only [f', if_neg (show ¬ k + j < k by omega), Nat.add_sub_cancel_left,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
            have argsEq : args.map (·.substRigids f' g' h') = args.map (·.substRigids f g h) :=
              List.map_congr_left fun a ha => substRigids_ty_congr (argsWF a ha) agree
            have fieldsEq : (ctor.fieldUsages sig).map (·.substModes h') =
                ctor.fieldUsages sig := by
              simp only [CtorDecl.fieldUsages, List.map_reverse, List.map_map]
              exact congrArg _ (List.map_congr_left fun field _ => substModes_ofTy _ _ _)
            rw [List.map_append, fieldCtx_substRigids found mem argsLen block, argsEq,
              substRigids_ctx_congr ctxWF agree, substRigids_eff_congr effWF agree,
              substRigids_ty_congr resultWF agree, List.map_append, fieldsEq,
              substModes_congr (levels.of_le first.1) (fun l hl => (agree l hl).2.2),
              substModes_congr (branchLevels.of_le inner.1) (fun l hl => (agree l hl).2.2)]
              at body'
            exact body'
          · intro i pattern bodyElab ctor hElab hctor
            obtain ⟨body, hb⟩ := exists_branch_of_map_fst aligned.symm hElab
            have data : sig.data? pattern.ctor.type = some decl := by
              rw [(patterns pattern (List.mem_map.mpr ⟨_, List.mem_of_getElem? hb, rfl⟩)).1]
              exact found
            refine ⟨?_, Or.inl rfl⟩
            show List.Forall₂ Usage.Le (((branchAfter i).map _).drop _) _
            rw [← List.map_drop]
            exact usagesLe_substModes (le i pattern bodyElab decl ctor hElab data hctor)

/-- An elaboration that is `Affine` is `Owned`, whatever its type, effect and
mode variables are replaced by. Proof: induction on the typing. An explicit
let's right-hand side is checked once, for generic binders; the induction
hypothesis, at the substitution that `Scheme.InstanceIn.of_substRigids` gives
for an instance, turns that into every instance, as `Owned.letIn` asks. The
branches of a match are the same, for the constructor's own variables.

The mode variables that the usages mention are in scope (`levels`).

The elaboration holds no db value, so it does not matter whether it is running
code that has given the current db to a variable (`used`), or not running
(`inside`). -/
theorem TypingWith.owned_subst
    (ctxWF : ctx.WF k) (effWF : eff.WF k)
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty)
    (affine : Affine sig usages elaboration after) (agrees : ctx.Agrees sig usages)
    (levels : ∀ level consumed, .affine (.atMode level consumed) ∈ usages → level < k)
    {f : Nat → SemTy} {g : Nat → SemEff} {h : Nat → SemMode}
    (images : ∀ l < k, (f l).WF k' ∧ ¬ (f l).Affine sig ∧ (f l).ModesOk sig)
    (effectImages : ∀ l < k, (g l).WF k') (modeImages : ∀ l < k, (h l).WF k')
    (cur : VersionTag) (state : DbState) (notLive : state ≠ .live) :
    Owned sig cur k' (ctx.map (·.substRigids f g h)) locals (eff.substRigids f g h)
      ⟨usages.map (·.substModes h), state⟩ elaboration (ty.substRigids f g h)
      ⟨after.map (·.substModes h), state⟩ :=
  (owned_aux typing ctxWF effWF affine agrees).2 levels k' f g h images effectImages modeImages
    cur state notLive

/-- An elaboration that is `Affine` is `Owned`, if the mode variables that the
usages mention are in scope. -/
theorem TypingWith.owned
    (ctxWF : ctx.WF k) (effWF : eff.WF k)
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty)
    (affine : Affine sig usages elaboration after) (agrees : ctx.Agrees sig usages)
    (levels : ∀ level consumed, .affine (.atMode level consumed) ∈ usages → level < k)
    (cur : VersionTag) (state : DbState) (notLive : state ≠ .live) :
    Owned sig cur k ctx locals eff ⟨usages, state⟩ elaboration ty ⟨after, state⟩ := by
  have owned := TypingWith.owned_subst (k' := k) (f := .rigid) (g := .rigid) (h := .rigid)
    ctxWF effWF typing affine agrees levels
    (fun l hl => ⟨hl, by simp [Ty.Affine, Ty.head?], by simp [Ty.ModesOk]⟩)
    (fun _ hl => hl) (fun _ hl => hl) cur state notLive
  have identity : ∀ usage : Usage, usage.substModes .rigid = usage := by
    intro usage
    cases usage with
    | unrestricted => rfl
    | affine access => cases access <;> rfl
  have usagesEq : ∀ list : List Usage, list.map (·.substModes .rigid) = list := fun list =>
    (List.map_congr_left fun usage _ => identity usage).trans (List.map_id' list)
  have ctxEq : ctx.map (·.substRigids .rigid .rigid .rigid) = ctx :=
    (List.map_congr_left fun scheme mem => Scheme.substRigids_eq_self (ctxWF scheme mem)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).trans (List.map_id' ctx)
  have tyEq : ∀ {ty : SemTy}, ty.WF k → ty.substRigids .rigid .rigid .rigid = ty := fun wf =>
    congrArg Scheme.body (Scheme.substRigids_eq_self (scheme := Scheme.mono _) wf
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))
  have effEq : eff.substRigids .rigid .rigid .rigid = eff := by
    have arrowWF : (Ty.arrow (.prim .unit) .borrow eff (.prim .unit) : SemTy).WF k :=
      ⟨trivial, trivial, effWF, trivial⟩
    exact (Ty.arrow.inj (tyEq arrowWF)).2.2.1
  rwa [ctxEq, effEq, tyEq (typing.regular ctxWF), usagesEq, usagesEq] at owned

end EPL
