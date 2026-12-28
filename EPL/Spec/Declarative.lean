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
  sorry

theorem PrimLit.ty_bind (literal : PrimLit) (f : V → Ty W) (g : V → Eff W) (h : V → Mode W) :
    (literal.ty : Ty V).bind f g h = literal.ty := by
  sorry

/-- Every type in the context follows the kind rule for modes. -/
def Ctx.ModesOk (sig : Signature) (ctx : Ctx V) : Prop :=
  ∀ scheme ∈ ctx, scheme.body.ModesOk sig

namespace TypingWith

/-- A weaker let condition admits more derivations. -/
theorem mono {Det Det' : LetCondition}
    (weaker : ∀ k ctx locals eff ann rhs scheme, Det k ctx locals eff ann rhs scheme →
      Det' k ctx locals eff ann rhs scheme)
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty) :
    TypingWith sig Det' k ctx locals eff src elaboration ty := by
  sorry

/-- Types are well formed. -/
theorem regular (ctxWF : ctx.WF k)
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty) : ty.WF k := by
  sorry

/-- Types follow the kind rule for modes. -/
theorem modesOk (ctxOk : ctx.ModesOk sig)
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty) : ty.ModesOk sig := by
  sorry

/-- An elaboration is its source with annotations and notes. -/
theorem sameShape (typing : TypingWith sig Det k ctx locals eff src elaboration ty) :
    src.sameShape elaboration := by
  sorry

/-- The dbs in an elaboration's notes are variables. -/
theorem notesAreVars (typing : TypingWith sig Det k ctx locals eff src elaboration ty) :
    elaboration.NotesAreVars := by
  sorry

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

/-- An elaboration that is `Affine` is `Owned`, whatever its type, effect and
mode variables are replaced by. Proof: induction on the typing. An explicit
let's right-hand side is checked once, for generic binders; the induction
hypothesis, at the substitution that `Scheme.InstanceIn.of_substRigids` gives
for an instance, turns that into every instance, as `Owned.letIn` asks. The
branches of a match are the same, for the constructor's own variables.

The elaboration holds no db value, so it does not matter whether it is running
code that has given the current db to a variable (`used`), or not running
(`inside`). -/
theorem TypingWith.owned_subst
    (ctxWF : ctx.WF k) (effWF : eff.WF k)
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty)
    (affine : Affine sig usages elaboration after) (agrees : ctx.Agrees sig usages)
    {f : Nat → SemTy} {g : Nat → SemEff} {h : Nat → SemMode}
    (images : ∀ l < k, (f l).WF k' ∧ ¬ (f l).Affine sig ∧ (f l).ModesOk sig)
    (effectImages : ∀ l < k, (g l).WF k') (modeImages : ∀ l < k, (h l).WF k')
    (cur : VersionTag) (state : DbState) (notLive : state ≠ .live) :
    Owned sig cur k' (ctx.map (·.substRigids f g h)) locals (eff.substRigids f g h)
      ⟨usages.map (·.substModes h), state⟩ elaboration (ty.substRigids f g h)
      ⟨after.map (·.substModes h), state⟩ := by
  sorry

/-- An elaboration that is `Affine` is `Owned`. -/
theorem TypingWith.owned
    (ctxWF : ctx.WF k) (effWF : eff.WF k)
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty)
    (affine : Affine sig usages elaboration after) (agrees : ctx.Agrees sig usages)
    (cur : VersionTag) (state : DbState) (notLive : state ≠ .live) :
    Owned sig cur k ctx locals eff ⟨usages, state⟩ elaboration ty ⟨after, state⟩ := by
  sorry

end EPL
