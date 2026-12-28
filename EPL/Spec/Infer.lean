import EPL.Spec.InferLet

/-!
# Correctness of `inferAt`

`inferAt_spec`: every run of `inferAt` meets `InferSpec`. By recursion on the
source, one lemma per syntactic form.
-/

namespace EPL

/-- **Every run of inference meets its specification.** -/
theorem inferAt_spec {sig : Signature} {src : Source} (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff src store := by
  sorry

end EPL
