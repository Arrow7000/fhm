import EPL.Least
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
  sorry

theorem Ty.Le.antisymm {left right : SemTy} (le : left.Le right) (ge : right.Le left) :
    left = right := by
  sorry

theorem Expr.Le.antisymm {left right : Elab} (le : left.Le right) (ge : right.Le left) :
    left = right := by
  sorry

/-- A program has at most one least typing. -/
theorem IsLeastTyping.unique {first second : InferenceResult}
    (isFirst : IsLeastTyping sig k ctx src first) (isSecond : IsLeastTyping sig k ctx src second) :
    first = second := by
  sorry

/-- Related expressions have related annotations. -/
theorem Expr.Le.anns {left right : Elab} (le : left.Le right) (leftVars : left.NotesAreVars)
    (rightVars : right.NotesAreVars) : List.Forall₂ Ty.Le left.anns right.anns := by
  sorry

/-- `first` gives each metavariable what `second` does, with some effects and
modes lowered. -/
def Valuation.Le (first second : Valuation) (id : Nat) : Prop :=
  (first.ty id).Le (second.ty id) ∧ (first.eff id).Le (second.eff id) ∧
    (first.mode id).Le (second.mode id)

theorem Ty.realize_le {ty : InfTy} {first second : Valuation}
    (le : ∀ id ∈ ty.vars, first.Le second id) :
    (ty.realize first).Le (ty.realize second) := by
  sorry

/-- Filling in notes and modes keeps the annotations. -/
theorem Expr.anns_fill {expr : Expr A} (vars : expr.NotesAreVars) (notes : List Note)
    (modes : List SemMode) : (expr.fill notes modes).anns = expr.anns := by
  sorry

theorem Expr.notesAreVars_fill {expr : Expr A} (vars : expr.NotesAreVars) (notes : List Note)
    (modes : List SemMode) : (expr.fill notes modes).NotesAreVars := by
  sorry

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
  sorry

end EPL
