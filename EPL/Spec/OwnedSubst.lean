import EPL.Spec.Owned

/-!
# Substitution and calls in owned programs

What the steps of evaluation do to `Owned`: put a value in place of a variable
(`subst_free`, `subst_holds`, `subst_lent`, by what the value holds), and run
the body of a function (`enter`).
-/

namespace EPL

namespace Owned

/-! ## Substitution

Evaluation substitutes closed values, in terms whose only variables are the
ones being substituted (`inner` are those bound inside the term). -/

/-- Substitute a value that holds no db. -/
theorem subst_free
    (owned : Owned sig cur k (inner ++ [scheme]) locals eff ⟨usages ++ [usage], state⟩ expr ty
      ⟨usages' ++ [usage'], state'⟩)
    (lengths : usages.length = inner.length ∧ usages'.length = inner.length)
    (isValue : Eval.Value value) (holds : value.holdsDb = false)
    (instances : ∀ k', k ≤ k' → ∀ ty, scheme.InstanceIn sig k' ty →
      ∃ state after, Owned sig cur k' [] 0 .pure ⟨[], state⟩ value ty after) :
    Owned sig cur k inner locals eff ⟨usages, state⟩ (expr.substAt inner.length value) ty
      ⟨usages', state'⟩ := by
  sorry

/-- The state of the current db, once it has replaced a variable with this
usage. -/
def _root_.EPL.Usage.asState : Usage → DbState → DbState
  | _, .inside => .inside
  | .affine (.owned true), _ | .affine (.atMode _ true), _ => .used
  | _, _ => .live

/-- Substitute a value that holds the current db for a variable that owns it, or
that took it at a mode variable: while the term runs, the db is used up where
the variable was. -/
theorem subst_holds
    (owned : Owned sig cur k (inner ++ [scheme]) locals eff ⟨usages ++ [usage], state⟩ expr ty
      ⟨usages' ++ [usage'], state'⟩)
    (lengths : usages.length = inner.length ∧ usages'.length = inner.length)
    (notLive : state ≠ .live)
    (owns : state = .used → ∃ access, usage = .affine access ∧ access ≠ .borrowed)
    (outside : state = .inside → usage = .affine .borrowed ∧ locals ≤ inner.length)
    (isValue : Eval.Value value) (holds : value.holdsDb = true)
    (instances : ∀ k', k ≤ k' → ∀ ty, scheme.InstanceIn sig k' ty →
      Owned sig cur k' [] 0 .pure ⟨[], .live⟩ value ty ⟨[], .used⟩) :
    Owned sig cur k inner locals eff ⟨usages, usage.asState state⟩
      (expr.substAt inner.length value) ty ⟨usages', usage'.asState state'⟩ := by
  sorry

/-- Substitute the current db for a variable that borrows it: it is live all
along. -/
theorem subst_lent
    (owned : Owned sig cur k (inner ++ [.mono (Ty.db (.rigid cur))]) locals eff
      ⟨usages ++ [.affine .borrowed], state⟩ expr ty ⟨usages' ++ [usage'], state⟩)
    (lengths : usages.length = inner.length ∧ usages'.length = inner.length)
    (notUsed : state ≠ .used) (outside : state = .inside → locals ≤ inner.length)
    (inScope : cur < k) :
    Owned sig cur k inner locals eff ⟨usages, state⟩
      (expr.substAt inner.length (.versioned (.db cur))) ty ⟨usages', state⟩ := by
  sorry

/-! ## Calling a function -/

/-- The body of a function that is called where it may be (`ReadsLive`) runs in
the calling program, which itself reads nothing: if the function reads
nothing, in any state; if it reads the current version, while the db is
live. All of `ctx` is local. -/
theorem enter
    (owned : Owned sig cur k ctx ctx.length bodyEff ⟨usages, .inside⟩ body ty after)
    (state : DbState)
    (ready : bodyEff = .pure ∨ (bodyEff = .reads (.rigid cur) ∧ state = .live ∧ cur < k)) :
    after.db = .inside ∧
      Owned sig cur k ctx ctx.length .pure ⟨usages, state⟩ body ty ⟨after.usages, state⟩ := by
  sorry

end Owned

end EPL
