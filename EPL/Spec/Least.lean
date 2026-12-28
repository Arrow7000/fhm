import EPL.Least
import EPL.Spec.Declarative
import EPL.Spec.Exhaustive
import EPL.Spec.Models

/-!
# The order on typings

`Ty.Le` and `Expr.Le` are orders, so a program has at most one least typing;
and lowering what a valuation gives to effect and mode metavariables lowers
what types and elaborations realize to.
-/

namespace EPL

theorem Ty.Le.refl (ty : SemTy) : ty.Le ty := by
  match ty with
  | .prim _ => exact .prim
  | .arrow domain _ _ codomain =>
      exact .arrow (Ty.Le.refl domain) .refl .refl (Ty.Le.refl codomain)
  | .con _ => exact .con
  | .app function argument => exact .app (Ty.Le.refl function) (Ty.Le.refl argument)
  | .bvar _ => exact .bvar
  | .rigid _ => exact .rigid
  | .var v => exact v.elim

private theorem Mode.Le.antisymm {left right : SemMode} (le : Mode.Le left right)
    (ge : Mode.Le right left) : left = right := by
  cases le <;> cases ge <;> rfl

mutual
private theorem Ty.Le.antisymm_aux : (left : SemTy) → {right : SemTy} → left.Le right →
    right.Le left → left = right
  | .prim _, _, le, _ => by cases le; rfl
  | .arrow domain _ effect codomain, _, le, ge => by
      cases le with
      | arrow domainLe modeLe effectLe codomainLe =>
          cases ge with
          | arrow domainGe modeGe effectGe codomainGe =>
              rw [Ty.Le.antisymm_aux domain domainLe domainGe, modeLe.antisymm modeGe,
                Eff.Le.antisymm_aux effect effectLe effectGe,
                Ty.Le.antisymm_aux codomain codomainLe codomainGe]
  | .con _, _, le, _ => by cases le; rfl
  | .app function argument, _, le, ge => by
      cases le with
      | app functionLe argumentLe =>
          cases ge with
          | app functionGe argumentGe =>
              rw [Ty.Le.antisymm_aux function functionLe functionGe,
                Ty.Le.antisymm_aux argument argumentLe argumentGe]
  | .bvar _, _, le, _ => by cases le; rfl
  | .rigid _, _, le, _ => by cases le; rfl
  | .var v, _, _, _ => v.elim

private theorem Eff.Le.antisymm_aux : (left : SemEff) → {right : SemEff} → Eff.Le left right →
    Eff.Le right left → left = right
  | .pure, _, _, ge => by cases ge <;> rfl
  | .reads version, _, le, ge => by
      cases le with
      | refl => rfl
      | reads versionLe =>
          cases ge with
          | refl => rfl
          | reads versionGe => rw [Ty.Le.antisymm_aux version versionLe versionGe]
  | .bvar _, _, le, _ => by cases le; rfl
  | .rigid _, _, le, _ => by cases le; rfl
  | .var v, _, _, _ => v.elim
end

theorem Ty.Le.antisymm {left right : SemTy} (le : left.Le right) (ge : right.Le left) :
    left = right :=
  Ty.Le.antisymm_aux left le ge

private theorem Ty.LeOpt.antisymm {left right : Option SemTy} (le : Ty.LeOpt left right)
    (ge : Ty.LeOpt right left) : left = right := by
  cases left <;> cases right <;> simp only [Ty.LeOpt] at le ge
  · rfl
  · rw [le.antisymm ge]

private theorem PolyAnn.LeOpt.antisymm {left right : Option (PolyAnn SemTy)}
    (le : PolyAnn.LeOpt left right) (ge : PolyAnn.LeOpt right left) : left = right := by
  cases left with
  | none => cases right <;> simp only [PolyAnn.LeOpt] at le; rfl
  | some left =>
      cases right with
      | none => simp only [PolyAnn.LeOpt] at le
      | some right =>
          obtain ⟨arity, effects, modes, body⟩ := left
          obtain ⟨arity', effects', modes', body'⟩ := right
          simp only [PolyAnn.LeOpt] at le ge
          obtain ⟨rfl, rfl, rfl, bodyLe⟩ := le
          rw [bodyLe.antisymm ge.2.2.2]

private theorem Expr.LeBranches.antisymm {left right : List (Pattern × Elab)}
    (ih : ∀ branch ∈ left, ∀ other : Elab, branch.2.Le other → other.Le branch.2 →
      branch.2 = other)
    (le : Expr.LeBranches left right) (ge : Expr.LeBranches right left) : left = right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons => simp only [Expr.LeBranches] at le
  | cons branch rest restIh =>
      cases right with
      | nil => simp only [Expr.LeBranches] at le
      | cons branch' rest' =>
          obtain ⟨pattern, body⟩ := branch
          obtain ⟨pattern', body'⟩ := branch'
          simp only [Expr.LeBranches] at le ge
          obtain ⟨rfl, bodyLe, restLe⟩ := le
          have bodies : body = body' := ih (pattern, body) (by simp) body' bodyLe ge.2.1
          rw [bodies,
            restIh (fun next mem => ih next (List.mem_cons_of_mem _ mem)) restLe ge.2.2]

theorem Expr.Le.antisymm {left right : Elab} (le : left.Le right) (ge : right.Le left) :
    left = right := by
  induction left using Expr.induction generalizing right with
  | lit => cases right <;> simp only [Expr.Le] at le; rw [le]
  | primOp => cases right <;> simp only [Expr.Le] at le; rw [le]
  | ctor => cases right <;> simp only [Expr.Le] at le; rw [le]
  | var => cases right <;> simp only [Expr.Le] at le; rw [le]
  | versioned => cases right <;> simp only [Expr.Le] at le; rw [le]
  | lambda param mode body ih =>
      cases right <;> simp only [Expr.Le] at le ge
      rw [le.1.antisymm ge.1, le.2.1.antisymm ge.2.1, ih le.2.2 ge.2.2]
  | app function argument passing via functionIh argumentIh _ =>
      cases right <;> simp only [Expr.Le] at le ge
      obtain ⟨functionLe, argumentLe, passingLe, viaLe⟩ := le
      obtain ⟨functionGe, argumentGe, passingGe, viaGe⟩ := ge
      rw [functionIh functionLe functionGe, argumentIh argumentLe argumentGe,
        passingLe.antisymm passingGe]
      rcases viaLe with rfl | rfl
      · rcases viaGe with rfl | rfl <;> rfl
      · rfl
  | letIn ann rhs body rhsIh bodyIh =>
      cases right <;> simp only [Expr.Le] at le ge
      rw [le.1.antisymm ge.1, rhsIh le.2.1 ge.2.1, bodyIh le.2.2 ge.2.2]
  | fix self body ih =>
      cases right <;> simp only [Expr.Le] at le ge
      rw [le.1.antisymm ge.1, ih le.2 ge.2]
  | «match» scrutinee branches scrutineeIh branchesIh =>
      cases right <;> simp only [Expr.Le] at le ge
      rw [scrutineeIh le.1 ge.1,
        Expr.LeBranches.antisymm (fun branch mem _ => branchesIh branch mem) le.2 ge.2]

/-- A program has at most one least typing. -/
theorem IsLeastTyping.unique {first second : InferenceResult}
    (isFirst : IsLeastTyping sig k ctx src first) (isSecond : IsLeastTyping sig k ctx src second) :
    first = second := by
  have le := isFirst.2 _ _ isSecond.1.typing
  have ge := isSecond.2 _ _ isFirst.1.typing
  have elaborations := le.1.antisymm ge.1
  have types := le.2.antisymm ge.2
  cases first
  cases second
  cases elaborations
  cases types
  rfl

/-- A variable db has no annotations. -/
private theorem Expr.anns_app {function argument : Expr A} {passing : SemMode}
    {via : Via (Expr A)} (vars : (Expr.app function argument passing via).NotesAreVars) :
    (Expr.app function argument passing via).anns = function.anns ++ argument.anns := by
  cases via with
  | pure => simp [Expr.anns]
  | caller => simp [Expr.anns]
  | db db =>
      simp only [Expr.NotesAreVars] at vars
      obtain ⟨_, _, index, rfl⟩ := vars
      simp [Expr.anns]

private theorem Expr.notesAreVars_app {function argument : Expr A} {passing : SemMode}
    {via : Via (Expr A)} (vars : (Expr.app function argument passing via).NotesAreVars) :
    function.NotesAreVars ∧ argument.NotesAreVars := by
  cases via <;> simp only [Expr.NotesAreVars] at vars
  · exact vars
  · exact vars
  · exact ⟨vars.1, vars.2.1⟩

private theorem Expr.LeBranches.anns {left right : List (Pattern × Elab)}
    (ih : ∀ branch ∈ left, ∀ other : Elab, branch.2.Le other → branch.2.NotesAreVars →
      other.NotesAreVars → List.Forall₂ Ty.Le branch.2.anns other.anns)
    (le : Expr.LeBranches left right) (leftVars : Expr.NotesAreVarsBranches left)
    (rightVars : Expr.NotesAreVarsBranches right) :
    List.Forall₂ Ty.Le (Expr.annsBranches left) (Expr.annsBranches right) := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => exact .nil
      | cons => simp only [Expr.LeBranches] at le
  | cons branch rest restIh =>
      cases right with
      | nil => simp only [Expr.LeBranches] at le
      | cons branch' rest' =>
          obtain ⟨pattern, body⟩ := branch
          obtain ⟨pattern', body'⟩ := branch'
          simp only [Expr.LeBranches] at le
          simp only [Expr.NotesAreVarsBranches] at leftVars rightVars
          simp only [Expr.annsBranches]
          exact List.rel_append
            (ih (pattern, body) (by simp) body' le.2.1 leftVars.1 rightVars.1)
            (restIh (fun next mem => ih next (List.mem_cons_of_mem _ mem)) le.2.2 leftVars.2
              rightVars.2)

/-- Related expressions have related annotations. -/
theorem Expr.Le.anns {left right : Elab} (le : left.Le right) (leftVars : left.NotesAreVars)
    (rightVars : right.NotesAreVars) : List.Forall₂ Ty.Le left.anns right.anns := by
  induction left using Expr.induction generalizing right with
  | lit => cases right <;> simp only [Expr.Le] at le; simp [Expr.anns]
  | primOp => cases right <;> simp only [Expr.Le] at le; simp [Expr.anns]
  | ctor => cases right <;> simp only [Expr.Le] at le; simp [Expr.anns]
  | var => cases right <;> simp only [Expr.Le] at le; simp [Expr.anns]
  | versioned => cases right <;> simp only [Expr.Le] at le; simp [Expr.anns]
  | lambda param mode body ih =>
      cases right <;> simp only [Expr.Le] at le
      rename_i param' _ _
      simp only [Expr.NotesAreVars] at leftVars rightVars
      have bodies := ih le.2.2 leftVars rightVars
      cases param <;> cases param' <;> simp only [Ty.LeOpt, false_and] at le
      · simpa only [Expr.anns] using bodies
      · simp only [Expr.anns]
        exact .cons le.1 bodies
  | app function argument passing via functionIh argumentIh _ =>
      cases right <;> simp only [Expr.Le] at le
      rw [Expr.anns_app leftVars, Expr.anns_app rightVars]
      have leftParts := Expr.notesAreVars_app leftVars
      have rightParts := Expr.notesAreVars_app rightVars
      exact List.rel_append (functionIh le.1 leftParts.1 rightParts.1)
        (argumentIh le.2.1 leftParts.2 rightParts.2)
  | letIn ann rhs body rhsIh bodyIh =>
      cases right <;> simp only [Expr.Le] at le
      rename_i ann' _ _
      simp only [Expr.NotesAreVars] at leftVars rightVars
      have parts := List.rel_append (rhsIh le.2.1 leftVars.1 rightVars.1)
        (bodyIh le.2.2 leftVars.2 rightVars.2)
      cases ann <;> cases ann' <;> simp only [PolyAnn.LeOpt, false_and] at le
      · simpa only [Expr.anns] using parts
      · simp only [Expr.anns]
        exact .cons le.1.2.2.2 parts
  | fix self body ih =>
      cases right <;> simp only [Expr.Le] at le
      rename_i self' _
      simp only [Expr.NotesAreVars] at leftVars rightVars
      have bodies := ih le.2 leftVars rightVars
      cases self <;> cases self' <;> simp only [Ty.LeOpt, false_and] at le
      · simpa only [Expr.anns] using bodies
      · simp only [Expr.anns]
        exact .cons le.1 bodies
  | «match» scrutinee branches scrutineeIh branchesIh =>
      cases right <;> simp only [Expr.Le] at le
      simp only [Expr.NotesAreVars] at leftVars rightVars
      simp only [Expr.anns]
      exact List.rel_append (scrutineeIh le.1 leftVars.1 rightVars.1)
        (Expr.LeBranches.anns (fun branch mem _ => branchesIh branch mem) le.2 leftVars.2
          rightVars.2)

/-- `first` gives each metavariable what `second` does, with some effects and
modes lowered. -/
def Valuation.Le (first second : Valuation) (id : Nat) : Prop :=
  (first.ty id).Le (second.ty id) ∧ (first.eff id).Le (second.eff id) ∧
    (first.mode id).Le (second.mode id)

private theorem Mode.realize_le {mode : InfMode} {first second : Valuation}
    (le : ∀ id ∈ mode.vars, first.Le second id) :
    Mode.Le (mode.realize first) (mode.realize second) := by
  cases mode with
  | borrow => exact .refl
  | own => exact .refl
  | bvar => exact .refl
  | rigid => exact .refl
  | var id => exact (le id (by simp [Mode.vars])).2.2

mutual
private theorem Ty.realize_le_aux {first second : Valuation} :
    (ty : InfTy) → (∀ id ∈ ty.vars, first.Le second id) →
      (ty.realize first).Le (ty.realize second)
  | .prim _, _ => .prim
  | .arrow domain mode effect codomain, le => by
      simp only [Ty.vars, List.mem_append] at le
      exact .arrow (Ty.realize_le_aux domain fun id mem => le id (.inl (.inl (.inl mem))))
        (Mode.realize_le fun id mem => le id (.inl (.inl (.inr mem))))
        (Eff.realize_le_aux effect fun id mem => le id (.inl (.inr mem)))
        (Ty.realize_le_aux codomain fun id mem => le id (.inr mem))
  | .con _, _ => .con
  | .app function argument, le => by
      simp only [Ty.vars, List.mem_append] at le
      exact .app (Ty.realize_le_aux function fun id mem => le id (.inl mem))
        (Ty.realize_le_aux argument fun id mem => le id (.inr mem))
  | .bvar _, _ => .bvar
  | .rigid _, _ => .rigid
  | .var id, le => (le id (by simp [Ty.vars])).1

private theorem Eff.realize_le_aux {first second : Valuation} :
    (effect : InfEff) → (∀ id ∈ effect.vars, first.Le second id) →
      Eff.Le (effect.realize first) (effect.realize second)
  | .pure, _ => .refl
  | .reads version, le =>
      .reads (Ty.realize_le_aux version fun id mem => le id (by simpa [Eff.vars] using mem))
  | .bvar _, _ => .refl
  | .rigid _, _ => .refl
  | .var id, le => (le id (by simp [Eff.vars])).2.1
end

theorem Ty.realize_le {ty : InfTy} {first second : Valuation}
    (le : ∀ id ∈ ty.vars, first.Le second id) :
    (ty.realize first).Le (ty.realize second) :=
  Ty.realize_le_aux ty le

private theorem Expr.anns_fillBranches {branches : List (Pattern × Expr A)}
    (ih : ∀ branch ∈ branches, branch.2.NotesAreVars → ∀ (notes : List Note)
      (modes : List SemMode), (branch.2.fill notes modes).anns = branch.2.anns ∧
        (branch.2.fill notes modes).NotesAreVars)
    (vars : Expr.NotesAreVarsBranches branches) (notes : List Note) (modes : List SemMode) :
    Expr.annsBranches (Expr.fillBranches branches notes modes) = Expr.annsBranches branches ∧
      Expr.NotesAreVarsBranches (Expr.fillBranches branches notes modes) := by
  induction branches generalizing notes modes with
  | nil => simp [Expr.fillBranches, Expr.NotesAreVarsBranches]
  | cons branch rest restIh =>
      obtain ⟨pattern, body⟩ := branch
      simp only [Expr.NotesAreVarsBranches] at vars
      have head := ih (pattern, body) (by simp) vars.1 (notes.take body.callCount)
        (modes.take body.lambdaCount)
      have tail := restIh (fun next mem => ih next (List.mem_cons_of_mem _ mem)) vars.2
        (notes.drop body.callCount) (modes.drop body.lambdaCount)
      simp only [Expr.fillBranches, Expr.annsBranches, Expr.NotesAreVarsBranches]
      exact ⟨by rw [head.1, tail.1], head.2, tail.2⟩

private theorem Expr.fill_spec {expr : Expr A} (vars : expr.NotesAreVars) (notes : List Note)
    (modes : List SemMode) :
    (expr.fill notes modes).anns = expr.anns ∧ (expr.fill notes modes).NotesAreVars := by
  induction expr using Expr.induction generalizing notes modes with
  | lit => exact ⟨by simp [Expr.fill], by simpa [Expr.fill] using vars⟩
  | primOp => exact ⟨by simp [Expr.fill], by simpa [Expr.fill] using vars⟩
  | ctor => exact ⟨by simp [Expr.fill], by simpa [Expr.fill] using vars⟩
  | var => exact ⟨by simp [Expr.fill], by simpa [Expr.fill] using vars⟩
  | versioned => exact ⟨by simp [Expr.fill], by simpa [Expr.fill] using vars⟩
  | lambda param mode body ih =>
      cases modes with
      | nil => exact ⟨by simp [Expr.fill], by simpa [Expr.fill] using vars⟩
      | cons next modes =>
          simp only [Expr.NotesAreVars] at vars
          have filled := ih vars notes modes
          simp only [Expr.fill, Expr.NotesAreVars]
          exact ⟨by cases param <;> simp only [Expr.anns, filled.1], filled.2⟩
  | app function argument passing via functionIh argumentIh _ =>
      cases notes with
      | nil => exact ⟨by simp [Expr.fill], by simpa [Expr.fill] using vars⟩
      | cons note notes =>
          obtain ⟨newPassing, newVia⟩ := note
          have parts := Expr.notesAreVars_app vars
          have filledFunction := functionIh parts.1 (notes.take function.callCount)
            (modes.take function.lambdaCount)
          have filledArgument := argumentIh parts.2 (notes.drop function.callCount)
            (modes.drop function.lambdaCount)
          have filledVars : (Expr.fill (.app function argument passing via)
              ((newPassing, newVia) :: notes) modes).NotesAreVars := by
            cases newVia <;> simp [Expr.fill, Via.map, Expr.NotesAreVars, filledFunction.2,
              filledArgument.2]
          refine ⟨?_, filledVars⟩
          rw [Expr.anns_app vars]
          simp only [Expr.fill] at filledVars ⊢
          rw [Expr.anns_app filledVars, filledFunction.1, filledArgument.1]
  | letIn ann rhs body rhsIh bodyIh =>
      simp only [Expr.NotesAreVars] at vars
      have filledRhs := rhsIh vars.1 (notes.take rhs.callCount) (modes.take rhs.lambdaCount)
      have filledBody := bodyIh vars.2 (notes.drop rhs.callCount) (modes.drop rhs.lambdaCount)
      simp only [Expr.fill, Expr.NotesAreVars]
      exact ⟨by cases ann <;> simp only [Expr.anns, filledRhs.1, filledBody.1],
        filledRhs.2, filledBody.2⟩
  | fix self body ih =>
      simp only [Expr.NotesAreVars] at vars
      have filled := ih vars notes modes
      simp only [Expr.fill, Expr.NotesAreVars]
      exact ⟨by cases self <;> simp only [Expr.anns, filled.1], filled.2⟩
  | «match» scrutinee branches scrutineeIh branchesIh =>
      simp only [Expr.NotesAreVars] at vars
      have filled := scrutineeIh vars.1 (notes.take scrutinee.callCount)
        (modes.take scrutinee.lambdaCount)
      have filledBranches := Expr.anns_fillBranches
        (fun branch mem vars notes modes => branchesIh branch mem vars notes modes) vars.2
        (notes.drop scrutinee.callCount) (modes.drop scrutinee.lambdaCount)
      simp only [Expr.fill, Expr.anns, Expr.NotesAreVars]
      exact ⟨by rw [filled.1, filledBranches.1], filled.2, filledBranches.2⟩

/-- Filling in notes and modes keeps the annotations. -/
theorem Expr.anns_fill {expr : Expr A} (vars : expr.NotesAreVars) (notes : List Note)
    (modes : List SemMode) : (expr.fill notes modes).anns = expr.anns :=
  (Expr.fill_spec vars notes modes).1

theorem Expr.notesAreVars_fill {expr : Expr A} (vars : expr.NotesAreVars) (notes : List Note)
    (modes : List SemMode) : (expr.fill notes modes).NotesAreVars :=
  (Expr.fill_spec vars notes modes).2

private theorem Expr.callCountBranches_mapAnn (f : A → B) {branches : List (Pattern × Expr A)}
    (ih : ∀ branch ∈ branches, (branch.2.mapAnn f).callCount = branch.2.callCount ∧
      (branch.2.mapAnn f).lambdaCount = branch.2.lambdaCount) :
    Expr.callCountBranches (Expr.mapAnnBranches f branches) = Expr.callCountBranches branches ∧
      Expr.lambdaCountBranches (Expr.mapAnnBranches f branches) =
        Expr.lambdaCountBranches branches := by
  induction branches with
  | nil => simp [Expr.mapAnnBranches, Expr.callCountBranches, Expr.lambdaCountBranches]
  | cons branch rest restIh =>
      obtain ⟨pattern, body⟩ := branch
      have head := ih (pattern, body) (by simp)
      have tail := restIh (fun next mem => ih next (List.mem_cons_of_mem _ mem))
      simp only [Expr.mapAnnBranches, Expr.callCountBranches, Expr.lambdaCountBranches]
      exact ⟨by rw [head.1, tail.1], by rw [head.2, tail.2]⟩

/-- Mapping the annotations keeps the numbers of applications and lambdas. -/
private theorem Expr.counts_mapAnn (f : A → B) (expr : Expr A) :
    (expr.mapAnn f).callCount = expr.callCount ∧
      (expr.mapAnn f).lambdaCount = expr.lambdaCount := by
  induction expr using Expr.induction with
  | lit => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount]
  | primOp => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount]
  | ctor => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount]
  | var => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount]
  | versioned => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount]
  | lambda _ _ _ ih => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, ih.1, ih.2]
  | app _ _ _ via functionIh argumentIh _ =>
      cases via <;> simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, functionIh.1,
        functionIh.2, argumentIh.1, argumentIh.2]
  | letIn _ _ _ rhsIh bodyIh =>
      simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, rhsIh.1, rhsIh.2, bodyIh.1, bodyIh.2]
  | fix _ _ ih => simp [Expr.mapAnn, Expr.callCount, Expr.lambdaCount, ih.1, ih.2]
  | «match» _ _ scrutineeIh branchesIh =>
      have branches := Expr.callCountBranches_mapAnn f branchesIh
      simp only [Expr.mapAnn, Expr.callCount, Expr.lambdaCount]
      exact ⟨by rw [scrutineeIh.1, branches.1], by rw [scrutineeIh.2, branches.2]⟩

private theorem Expr.fillBranches_le {branches : List (Pattern × Expr InfTy)}
    {first second : Valuation}
    (ih : ∀ branch ∈ branches,
      (∀ ann ∈ branch.2.anns, (ann.realize first).Le (ann.realize second)) →
      branch.2.NotesAreVars → ∀ (notes notes' : List Note) (modes modes' : List SemMode),
      notes.length = branch.2.callCount → modes.length = branch.2.lambdaCount →
      List.Forall₂ (fun (left right : Note) => left.1.Le right.1 ∧
        (left.2 = .pure ∨ left.2 = right.2)) notes notes' →
      List.Forall₂ Mode.Le modes modes' →
      ((branch.2.realize first).fill notes modes).Le
        ((branch.2.realize second).fill notes' modes'))
    (anns : ∀ ann ∈ Expr.annsBranches branches, (ann.realize first).Le (ann.realize second))
    (vars : Expr.NotesAreVarsBranches branches) {notes notes' : List Note}
    {modes modes' : List SemMode}
    (callCount : notes.length = Expr.callCountBranches branches)
    (lambdaCount : modes.length = Expr.lambdaCountBranches branches)
    (notesLe : List.Forall₂ (fun (left right : Note) => left.1.Le right.1 ∧
      (left.2 = .pure ∨ left.2 = right.2)) notes notes')
    (modesLe : List.Forall₂ Mode.Le modes modes') :
    Expr.LeBranches
      (Expr.fillBranches (Expr.mapAnnBranches (·.realize first) branches) notes modes)
      (Expr.fillBranches (Expr.mapAnnBranches (·.realize second) branches) notes' modes') := by
  induction branches generalizing notes notes' modes modes' with
  | nil => simp [Expr.mapAnnBranches, Expr.fillBranches, Expr.LeBranches]
  | cons branch rest restIh =>
      obtain ⟨pattern, body⟩ := branch
      simp only [Expr.annsBranches, List.mem_append] at anns
      simp only [Expr.NotesAreVarsBranches] at vars
      simp only [Expr.callCountBranches] at callCount
      simp only [Expr.lambdaCountBranches] at lambdaCount
      simp only [Expr.mapAnnBranches, Expr.fillBranches, Expr.LeBranches,
        (Expr.counts_mapAnn _ body).1, (Expr.counts_mapAnn _ body).2, true_and]
      refine ⟨?_, ?_⟩
      · exact ih (pattern, body) (by simp) (fun ann mem => anns ann (.inl mem)) vars.1 _ _ _ _
          (by simp; omega) (by simp; omega) (List.forall₂_take _ notesLe)
          (List.forall₂_take _ modesLe)
      · exact restIh (fun next mem => ih next (List.mem_cons_of_mem _ mem))
          (fun ann mem => anns ann (.inr mem)) vars.2 (by simp; omega) (by simp; omega)
          (List.forall₂_drop _ notesLe) (List.forall₂_drop _ modesLe)

/-- Elaborations of one program with related annotations, notes and modes are
related. -/
theorem Expr.fill_le {expr : Expr InfTy} {first second : Valuation} {notes notes' : List Note}
    {modes modes' : List SemMode}
    (anns : ∀ ann ∈ expr.anns, (ann.realize first).Le (ann.realize second))
    (vars : expr.NotesAreVars)
    (callCount : notes.length = expr.callCount) (lambdaCount : modes.length = expr.lambdaCount)
    (notesLe : List.Forall₂ (fun (left right : Note) => left.1.Le right.1 ∧
      (left.2 = .pure ∨ left.2 = right.2)) notes notes')
    (modesLe : List.Forall₂ Mode.Le modes modes') :
    ((expr.realize first).fill notes modes).Le ((expr.realize second).fill notes' modes') := by
  induction expr using Expr.induction generalizing notes notes' modes modes' with
  | lit => simp [Expr.realize, Expr.mapAnn, Expr.fill, Expr.Le]
  | primOp => simp [Expr.realize, Expr.mapAnn, Expr.fill, Expr.Le]
  | ctor => simp [Expr.realize, Expr.mapAnn, Expr.fill, Expr.Le]
  | var => simp [Expr.realize, Expr.mapAnn, Expr.fill, Expr.Le]
  | versioned => simp [Expr.realize, Expr.mapAnn, Expr.fill, Expr.Le]
  | lambda param mode body ih =>
      simp only [Expr.lambdaCount] at lambdaCount
      cases modesLe with
      | nil => simp at lambdaCount
      | cons modeLe modesLe =>
          simp only [Expr.NotesAreVars] at vars
          simp only [Expr.callCount] at callCount
          simp only [Expr.realize, Expr.mapAnn, Expr.fill, Expr.Le]
          refine ⟨?_, modeLe, ih ?_ vars callCount (by simpa using lambdaCount) notesLe modesLe⟩
          · cases param with
            | none => exact trivial
            | some param => exact anns param (by simp [Expr.anns])
          · intro ann mem
            exact anns ann (by cases param <;> simp [Expr.anns, mem])
  | app function argument passing via functionIh argumentIh _ =>
      simp only [Expr.callCount] at callCount
      simp only [Expr.lambdaCount] at lambdaCount
      cases notesLe with
      | nil => simp at callCount
      | @cons note note' notes notes' noteLe notesLe =>
          obtain ⟨notePassing, noteVia⟩ := note
          obtain ⟨notePassing', noteVia'⟩ := note'
          simp only [List.length_cons, Nat.add_right_cancel_iff] at callCount
          have parts := Expr.notesAreVars_app vars
          have functionLe := functionIh
            (fun ann mem => anns ann (by rw [Expr.anns_app vars]; simp [mem])) parts.1
            (notes := notes.take function.callCount) (notes' := notes'.take function.callCount)
            (modes := modes.take function.lambdaCount)
            (modes' := modes'.take function.lambdaCount)
            (by simp; omega) (by simp; omega) (List.forall₂_take _ notesLe)
            (List.forall₂_take _ modesLe)
          have argumentLe := argumentIh
            (fun ann mem => anns ann (by rw [Expr.anns_app vars]; simp [mem])) parts.2
            (notes := notes.drop function.callCount) (notes' := notes'.drop function.callCount)
            (modes := modes.drop function.lambdaCount)
            (modes' := modes'.drop function.lambdaCount)
            (by simp; omega) (by simp; omega) (List.forall₂_drop _ notesLe)
            (List.forall₂_drop _ modesLe)
          have realized : ∀ valuation : Valuation,
              (Expr.app function argument passing via).realize valuation =
                .app (function.realize valuation) (argument.realize valuation) passing
                  (via.map (·.realize valuation)) := by
            intro valuation
            cases via <;> simp [Expr.realize, Expr.mapAnn, Via.map]
          have counts : ∀ (valuation : Valuation) (expr : Expr InfTy),
              (expr.realize valuation).callCount = expr.callCount ∧
                (expr.realize valuation).lambdaCount = expr.lambdaCount :=
            fun _ expr => Expr.counts_mapAnn _ expr
          simp only [realized, Expr.fill, Expr.Le, (counts _ _).1, (counts _ _).2]
          refine ⟨functionLe, argumentLe, noteLe.1, ?_⟩
          rcases noteLe.2 with pure | same
          · exact .inl (by simp only at pure; rw [pure]; rfl)
          · exact .inr (by simp only at same; rw [same])
  | letIn ann rhs body rhsIh bodyIh =>
      simp only [Expr.NotesAreVars] at vars
      simp only [Expr.callCount] at callCount
      simp only [Expr.lambdaCount] at lambdaCount
      have rhsLe := rhsIh (fun next mem => anns next (by cases ann <;> simp [Expr.anns, mem]))
        vars.1 (notes := notes.take rhs.callCount) (notes' := notes'.take rhs.callCount)
        (modes := modes.take rhs.lambdaCount) (modes' := modes'.take rhs.lambdaCount)
        (by simp; omega) (by simp; omega) (List.forall₂_take _ notesLe)
        (List.forall₂_take _ modesLe)
      have bodyLe := bodyIh (fun next mem => anns next (by cases ann <;> simp [Expr.anns, mem]))
        vars.2 (notes := notes.drop rhs.callCount) (notes' := notes'.drop rhs.callCount)
        (modes := modes.drop rhs.lambdaCount) (modes' := modes'.drop rhs.lambdaCount)
        (by simp; omega) (by simp; omega) (List.forall₂_drop _ notesLe)
        (List.forall₂_drop _ modesLe)
      simp only [Expr.realize] at rhsLe bodyLe
      simp only [Expr.realize, Expr.mapAnn, Expr.fill, Expr.Le,
        (Expr.counts_mapAnn _ rhs).1, (Expr.counts_mapAnn _ rhs).2]
      refine ⟨?_, rhsLe, bodyLe⟩
      cases ann with
      | none => exact trivial
      | some ann => exact ⟨rfl, rfl, rfl, anns ann.body (by simp [Expr.anns])⟩
  | fix self body ih =>
      simp only [Expr.NotesAreVars] at vars
      simp only [Expr.callCount] at callCount
      simp only [Expr.lambdaCount] at lambdaCount
      simp only [Expr.realize, Expr.mapAnn, Expr.fill, Expr.Le]
      refine ⟨?_, ih (fun next mem => anns next (by cases self <;> simp [Expr.anns, mem])) vars
        callCount lambdaCount notesLe modesLe⟩
      cases self with
      | none => exact trivial
      | some self => exact anns self (by simp [Expr.anns])
  | «match» scrutinee branches scrutineeIh branchesIh =>
      simp only [Expr.NotesAreVars] at vars
      simp only [Expr.callCount] at callCount
      simp only [Expr.lambdaCount] at lambdaCount
      have scrutineeLe := scrutineeIh
        (fun next mem => anns next (by simp [Expr.anns, mem])) vars.1
        (notes := notes.take scrutinee.callCount) (notes' := notes'.take scrutinee.callCount)
        (modes := modes.take scrutinee.lambdaCount)
        (modes' := modes'.take scrutinee.lambdaCount)
        (by simp; omega) (by simp; omega) (List.forall₂_take _ notesLe)
        (List.forall₂_take _ modesLe)
      have branchesLe := Expr.fillBranches_le
        (fun branch mem anns vars _ _ _ _ callCount lambdaCount notesLe modesLe =>
          branchesIh branch mem anns vars callCount lambdaCount notesLe modesLe)
        (fun next mem => anns next (by simp only [Expr.anns, List.mem_append]; exact .inr mem)) vars.2
        (notes := notes.drop scrutinee.callCount) (notes' := notes'.drop scrutinee.callCount)
        (modes := modes.drop scrutinee.lambdaCount)
        (modes' := modes'.drop scrutinee.lambdaCount)
        (by simp; omega) (by simp; omega) (List.forall₂_drop _ notesLe)
        (List.forall₂_drop _ modesLe)
      simp only [Expr.realize] at scrutineeLe
      simp only [Expr.realize, Expr.mapAnn, Expr.fill, Expr.Le,
        (Expr.counts_mapAnn _ scrutinee).1, (Expr.counts_mapAnn _ scrutinee).2]
      exact ⟨scrutineeLe, branchesLe⟩

end EPL
