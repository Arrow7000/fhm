import EPL.Infer

/-!
# Least typings

A program can have several typings that differ only in what nothing
constrains: `fun (x : Int) => x` has type `Int -> Int`, but also
`Int ->{v} Int`, for any version `v`, since a function may always claim to read
more than it does. Inference returns the *least* one: every such effect is
`pure`, and every such mode is `borrow`. The choice does not matter when the
program runs, since evaluation ignores types.

`left.Le right` (`Ty.Le`, `Expr.Le`) says that `left` is `right` with some
effects lowered to `pure` and some modes lowered to `borrow`.
-/

namespace EPL

/-- `borrow` is below every mode; any other mode only below itself. -/
inductive Mode.Le : SemMode → SemMode → Prop
  | borrow : Mode.Le .borrow mode
  | refl : Mode.Le mode mode

mutual
/-- `left` is `right` with some of its effects lowered to `pure` and some of
its modes to `borrow`. -/
inductive Ty.Le : SemTy → SemTy → Prop
  | prim : Ty.Le (.prim name) (.prim name)
  | arrow :
      Ty.Le domain domain' →
      Mode.Le mode mode' →
      Eff.Le effect effect' →
      Ty.Le codomain codomain' →
      Ty.Le (.arrow domain mode effect codomain) (.arrow domain' mode' effect' codomain')
  | con : Ty.Le (.con decl) (.con decl)
  | app :
      Ty.Le function function' →
      Ty.Le argument argument' →
      Ty.Le (.app function argument) (.app function' argument')
  | bvar : Ty.Le (.bvar index) (.bvar index)
  | rigid : Ty.Le (.rigid level) (.rigid level)

/-- `pure` is below every effect. Any other effect is only below itself, and a
read below a read of a version with some effects and modes lowered (a version
is a type, so it can contain some). -/
inductive Eff.Le : SemEff → SemEff → Prop
  | pure : Eff.Le .pure effect
  | refl : Eff.Le effect effect
  | reads : Ty.Le version version' → Eff.Le (.reads version) (.reads version')
end

/-- `Ty.Le` on optional annotations. -/
def Ty.LeOpt : Option SemTy → Option SemTy → Prop
  | none, none => True
  | some left, some right => left.Le right
  | _, _ => False

/-- `Ty.Le` on the annotations of explicit lets, which have the same binders. -/
def PolyAnn.LeOpt : Option (PolyAnn SemTy) → Option (PolyAnn SemTy) → Prop
  | none, none => True
  | some left, some right =>
      left.arity = right.arity ∧ left.effects = right.effects ∧ left.modes = right.modes ∧
        left.body.Le right.body
  | _, _ => False

mutual
/-- `left` is `right` with some effects lowered to `pure` and some modes to
`borrow`: the same program, its annotations related by `Ty.Le`, and its notes
the same except where that follows. A db that `right` gives to a function may
be lent in `left`, and a call that reads in `right` may be pure in `left`. -/
def Expr.Le : Elab → Elab → Prop
  | .lit literal, .lit literal' => literal = literal'
  | .primOp op, .primOp op' => op = op'
  | .ctor ref, .ctor ref' => ref = ref'
  | .var index, .var index' => index = index'
  | .versioned value, .versioned value' => value = value'
  | .lambda param mode body, .lambda param' mode' body' =>
      Ty.LeOpt param param' ∧ mode.Le mode' ∧ Expr.Le body body'
  | .app function argument passing via, .app function' argument' passing' via' =>
      Expr.Le function function' ∧ Expr.Le argument argument' ∧ passing.Le passing' ∧
        (via = .pure ∨ via = via')
  | .letIn ann rhs body, .letIn ann' rhs' body' =>
      PolyAnn.LeOpt ann ann' ∧ Expr.Le rhs rhs' ∧ Expr.Le body body'
  | .fix self body, .fix self' body' => Ty.LeOpt self self' ∧ Expr.Le body body'
  | .match scrutinee branches, .match scrutinee' branches' =>
      Expr.Le scrutinee scrutinee' ∧ Expr.LeBranches branches branches'
  | _, _ => False

/-- `Expr.Le` on branch lists: the same patterns, bodies related. -/
def Expr.LeBranches : List (Pattern × Elab) → List (Pattern × Elab) → Prop
  | [], [] => True
  | (pattern, body) :: rest, (pattern', body') :: rest' =>
      pattern = pattern' ∧ Expr.Le body body' ∧ Expr.LeBranches rest rest'
  | _, _ => False
end

/-- `result` is the least typing of `src`, a program whose variables are `ctx`
and which itself reads nothing: it elaborates to `result`, and every other
typing is `result` with some effects and modes raised. A program that could be
used at several ordinary types, like `fun x => x`, has no least typing. -/
def IsLeastTyping (sig : Signature) (k : Nat) (ctx : Ctx Empty) (src : Source)
    (result : InferenceResult) : Prop :=
  Elaborates sig k ctx ctx.length .pure src result.elaboration result.ty ∧
    ∀ elaboration ty, Typing sig k ctx ctx.length .pure src elaboration ty →
      result.elaboration.Le elaboration ∧ result.ty.Le ty

/-- Inference gave up because something is ambiguous where it had to decide:
which db a call reads through, a hole in a signature, or whether something
that is taken with `!` is a db. These are the only
errors that a program with a least typing can get, when that typing only
shows by trying out the possibilities, which inference does not do. For
example, with `db : !Db v` a parameter and `p : Person _` another, in a
function whose signature says that it reads nothing, `p.age` can only read
through `db`, so `_` must be `v`; inference asks for `v` to be written.

`Ambiguous` and `Settled` (`EPL.Spec.Ambiguous`) say, without mentioning
inference, when something is ambiguous, and `infer_complete` that inference
reports one of these errors only then. -/
def InferErrorReason.IsAmbiguity : InferErrorReason → Prop
  | .ambiguousRead | .ambiguousSignature .. | .undeterminedOwned _ => True
  | _ => False

/-- The signature declares no affine type, so in particular no `Db`. -/
def Signature.NoAffine (sig : Signature) : Prop := ∀ id, sig.isAffine id = false

mutual
/-- Every signature that has binders is written out: `forall a. a -> Int`
rather than `forall a. _ -> Int`. Other annotations (of parameters, of a
`fix`, and of lets without binders) may have holes. -/
def Expr.signaturesComplete : Source → Bool
  | .lit _ | .primOp _ | .ctor _ | .var _ | .versioned _ => true
  | .lambda _ _ body | .fix _ body => body.signaturesComplete
  | .app function argument _ _ => function.signaturesComplete && argument.signaturesComplete
  | .letIn none rhs body => rhs.signaturesComplete && body.signaturesComplete
  | .letIn (some ann) rhs body =>
      (decide (ann.arity + ann.effects + ann.modes = 0) || ann.body.vars.isEmpty) &&
        rhs.signaturesComplete && body.signaturesComplete
  | .match scrutinee branches =>
      scrutinee.signaturesComplete && Expr.signaturesCompleteBranches branches

/-- `Expr.signaturesComplete` of all branch bodies. -/
def Expr.signaturesCompleteBranches : List (Pattern × Source) → Bool
  | [] => true
  | (_, body) :: rest => body.signaturesComplete && Expr.signaturesCompleteBranches rest
end

end EPL
