import EPL.Spec.InferSpec

/-!
# Inference of an explicit let

The one case of `inferAt_spec` that is not about one rule at a time: the
right-hand side is checked generically, one block of rigid levels deeper, its
calls are decided as far as possible, and the annotation's holes must then be
determined.
-/

namespace EPL

/-- The explicit-let case of `inferAt_spec`, given the specification of the
right-hand side and of the body. -/
theorem inferAt_letPoly_spec {sig : Signature} {ann : PolyAnn Template} {rhs body : Source}
    (rhsSpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff rhs store)
    (bodySpec : ∀ {k ctx locals eff store}, InferPre k ctx locals eff store →
      InferSpec sig k ctx locals eff body store)
    (pre : InferPre k ctx locals eff store) :
    InferSpec sig k ctx locals eff (.letIn (some ann) rhs body) store := by
  sorry

end EPL
