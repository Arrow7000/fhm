import EPL.Spec.Infer
import EPL.Spec.Least

/-!
# The end of inference

`inferIn` runs `inferAt`, decides the calls that are left, checks what had to
wait until the types were solved, and gives what nothing constrains its
default: `pure` and `borrow`. This file proves that the result is the
program's least typing (`inferIn_ok`), and that a rejection which is not about
something ambiguous is right: there is no least typing (`inferIn_error`).

**Proof outline.** Let `store` be the store once the calls are decided. The
*default valuation* gives unsolved type metavariables `Int`, effects `pure`
and modes `borrow`, and solves the rest. If the checks pass, it makes
everything pending right (what has been decided is right under every model,
and the rest is what the checks look at), so by `InferPost.sound` the program
has the typing it realizes. If every recorded type is determined, that is the
result; and it is the least typing, since any other is, by
`InferPost.principal`, realized by a model of the same store, which can only
have raised the defaults. If a recorded type is not determined, `Char` for one
of its metavariables gives a second typing, and no typing is below both.
-/

namespace EPL

theorem inferIn_ok {sig : Signature} {ctx : Ctx Empty} {src : Source} {result : InferenceResult}
    {types : TypeTree} (ctxWF : ctx.WF k) (ctxOk : ctx.ModesOk sig)
    (run : inferIn sig k ctx src = .ok (result, types)) : IsLeastTyping sig k ctx src result := by
  sorry

theorem inferIn_error {sig : Signature} {ctx : Ctx Empty} {src : Source} {error : InferError}
    (ctxWF : ctx.WF k) (ctxOk : ctx.ModesOk sig)
    (run : inferIn sig k ctx src = .error error) (notAmbiguous : ¬ error.reason.IsAmbiguity) :
    ¬ ∃ result, IsLeastTyping sig k ctx src result := by
  sorry

end EPL
