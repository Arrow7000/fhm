import EPL.Unify

set_option linter.unusedSimpArgs false

/-!
# The store: semantics and invariants

A *valuation* gives every metavariable a semantic value: a type for a type
metavariable, an effect for an effect metavariable (`MSolution`). It *models*
a store when it gives each allocated metavariable a value well-formed at that
metavariable's level, of the metavariable's sort, and satisfies every
solution. Everything inference does is specified by how it changes the set of
models.
-/

namespace EPL

/-! ## The type-level library

`EPL.Spec.Syntax` defines the laws of `Ty.subst` (`subst_subst`, `subst_congr`,
`scoped_subst`) and the derived lemmas the rest of this file uses.  This file
imports `EPL.Unify` — the changed store — and `EPL.Unify` already defines
`Ty.typeVars`/`Ty.effectVars`; importing `EPL.Spec.Syntax` as well clashes on
those names.  The handful of substitution laws are therefore restated here,
privately, so that the ported statements below refer to the *actual* store. -/

namespace ModelsLib

namespace Ty

/-- Membership in an appended list, split into the two summands. -/
private theorem exists_mem_append {α : Type} {l₁ l₂ : List α} {p : α → Prop} :
    (∃ v ∈ l₁ ++ l₂, p v) ↔ (∃ v ∈ l₁, p v) ∨ (∃ v ∈ l₂, p v) := by
  simp only [List.mem_append, or_and_right, exists_or]

/-- Indexing a list with a proof of the bound. -/
private theorem getD_eq_getElem {α : Type} {l : List α} {i : Nat} {d : α} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-! ### The variables of a type, by position

`Ty.vars` lists all flexible variables; these two split them by the position
they occur in, so that a lemma can say which of the two maps of a bind acts on
a given variable. -/

mutual
theorem subst_subst (σ : Ty.Subst U V) (τ : Ty.Subst V W) (ty : Ty U) :
    (ty.subst σ).subst τ = ty.subst (σ.comp τ) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ | var _ => rfl
  | arrow domain mode effect codomain =>
      simp only [Ty.subst, subst_subst σ τ domain, Eff.subst_subst σ τ effect,
        subst_subst σ τ codomain]
  | app domain codomain =>
      simp only [Ty.subst, subst_subst σ τ domain, subst_subst σ τ codomain]

theorem Eff.subst_subst (σ : Ty.Subst U V) (τ : Ty.Subst V W) (effect : Eff U) :
    (effect.subst σ).subst τ = effect.subst (σ.comp τ) := by
  cases effect with
  | pure | bvar _ | rigid _ | var _ => rfl
  | reads version =>
      simp only [Eff.subst, subst_subst σ τ version]
end

mutual
theorem subst_id (ty : Ty V) : ty.subst Ty.Subst.id = ty := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ | var _ => rfl
  | arrow domain mode effect codomain =>
      simp only [Ty.subst, subst_id domain, Eff.subst_id effect, subst_id codomain]
  | app domain codomain =>
      simp only [Ty.subst, subst_id domain, subst_id codomain]

theorem Eff.subst_id (effect : Eff V) : effect.subst Ty.Subst.id = effect := by
  cases effect with
  | pure | bvar _ | rigid _ | var _ => rfl
  | reads version =>
      simp only [Eff.subst, subst_id version]
end

/- Substitutions that agree on the variables a type mentions agree on it. -/
mutual
-- (type law; its effect analogue follows)
theorem subst_congr {σ τ : Ty.Subst V W} {ty : Ty V} (inScope : ty.Scoped rigids binders effects)
    (onBvar : ∀ i < binders, σ.bvar i = τ.bvar i)
    (onRigid : ∀ l < rigids, σ.rigid l = τ.rigid l)
    (onVar : ∀ v ∈ ty.vars, σ.var v = τ.var v)
    (onEffBvar : ∀ i < effects, σ.effBvar i = τ.effBvar i)
    (onEffRigid : ∀ l < rigids, σ.effRigid l = τ.effRigid l)
    (onEffVar : ∀ v ∈ ty.vars, σ.effVar v = τ.effVar v) :
    ty.subst σ = ty.subst τ := by
  cases ty with
  | prim _ | con _ => rfl
  | bvar index =>
      exact onBvar index inScope
  | rigid level =>
      exact onRigid level inScope
  | var v =>
      exact onVar v (by simp [Ty.vars])
  | arrow domain mode effect codomain =>
      have hd : domain.subst σ = domain.subst τ :=
        subst_congr inScope.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
      have he : effect.subst σ = effect.subst τ :=
        Eff.subst_congr inScope.2.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
      have hc : codomain.subst σ = codomain.subst τ :=
        subst_congr inScope.2.2 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
      simp only [Ty.subst, hd, he, hc]
  | app domain codomain =>
      have hd : domain.subst σ = domain.subst τ :=
        subst_congr inScope.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
      have hc : codomain.subst σ = codomain.subst τ :=
        subst_congr inScope.2 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
      simp only [Ty.subst, hd, hc]

theorem Eff.subst_congr {σ τ : Ty.Subst V W} {effect : Eff V} (inScope : effect.Scoped rigids binders effects)
    (onBvar : ∀ i < binders, σ.bvar i = τ.bvar i)
    (onRigid : ∀ l < rigids, σ.rigid l = τ.rigid l)
    (onVar : ∀ v ∈ effect.vars, σ.var v = τ.var v)
    (onEffBvar : ∀ i < effects, σ.effBvar i = τ.effBvar i)
    (onEffRigid : ∀ l < rigids, σ.effRigid l = τ.effRigid l)
    (onEffVar : ∀ v ∈ effect.vars, σ.effVar v = τ.effVar v) :
    effect.subst σ = effect.subst τ := by
  cases effect with
  | pure => rfl
  | bvar index => exact onEffBvar index inScope
  | rigid level => exact onEffRigid level inScope
  | var v => exact onEffVar v (by simp [Eff.vars])
  | reads version =>
      have hv : version.subst σ = version.subst τ :=
        subst_congr inScope onBvar onRigid
          (fun v hv => onVar v (by simp [Eff.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Eff.vars, hv]))
      simp only [Eff.subst, hv]
end

/- `subst_congr` for a type of unknown scope. -/
mutual
theorem subst_ext {σ τ : Ty.Subst V W} {ty : Ty V}
    (onBvar : ∀ i, σ.bvar i = τ.bvar i) (onRigid : ∀ l, σ.rigid l = τ.rigid l)
    (onVar : ∀ v ∈ ty.vars, σ.var v = τ.var v)
    (onEffBvar : ∀ i, σ.effBvar i = τ.effBvar i)
    (onEffRigid : ∀ l, σ.effRigid l = τ.effRigid l)
    (onEffVar : ∀ v ∈ ty.vars, σ.effVar v = τ.effVar v) :
    ty.subst σ = ty.subst τ := by
  cases ty with
  | prim _ | con _ => rfl
  | bvar index => exact onBvar index
  | rigid level => exact onRigid level
  | var v => exact onVar v (by simp [Ty.vars])
  | arrow domain mode effect codomain =>
      have hd : domain.subst σ = domain.subst τ :=
        subst_ext onBvar onRigid (fun v hv => onVar v (by simp [Ty.vars, hv]))
          onEffBvar onEffRigid (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
      have he : effect.subst σ = effect.subst τ :=
        Eff.subst_ext onBvar onRigid (fun v hv => onVar v (by simp [Ty.vars, hv]))
          onEffBvar onEffRigid (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
      have hc : codomain.subst σ = codomain.subst τ :=
        subst_ext onBvar onRigid (fun v hv => onVar v (by simp [Ty.vars, hv]))
          onEffBvar onEffRigid (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
      simp only [Ty.subst, hd, he, hc]
  | app domain codomain =>
      have hd : domain.subst σ = domain.subst τ :=
        subst_ext onBvar onRigid (fun v hv => onVar v (by simp [Ty.vars, hv]))
          onEffBvar onEffRigid (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
      have hc : codomain.subst σ = codomain.subst τ :=
        subst_ext onBvar onRigid (fun v hv => onVar v (by simp [Ty.vars, hv]))
          onEffBvar onEffRigid (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
      simp only [Ty.subst, hd, hc]

theorem Eff.subst_ext {σ τ : Ty.Subst V W} {effect : Eff V}
    (onBvar : ∀ i, σ.bvar i = τ.bvar i) (onRigid : ∀ l, σ.rigid l = τ.rigid l)
    (onVar : ∀ v ∈ effect.vars, σ.var v = τ.var v)
    (onEffBvar : ∀ i, σ.effBvar i = τ.effBvar i)
    (onEffRigid : ∀ l, σ.effRigid l = τ.effRigid l)
    (onEffVar : ∀ v ∈ effect.vars, σ.effVar v = τ.effVar v) :
    effect.subst σ = effect.subst τ := by
  cases effect with
  | pure => rfl
  | bvar index => exact onEffBvar index
  | rigid level => exact onEffRigid level
  | var v => exact onEffVar v (by simp [Eff.vars])
  | reads version =>
      have hv : version.subst σ = version.subst τ :=
        subst_ext onBvar onRigid (fun v hv => onVar v (by simp [Eff.vars, hv]))
          onEffBvar onEffRigid (fun v hv => onEffVar v (by simp [Eff.vars, hv]))
      simp only [Eff.subst, hv]
end

mutual
theorem scoped_subst {σ : Ty.Subst V W} {ty : Ty V} (inScope : ty.Scoped rigids binders effects)
    (onBvar : ∀ i < binders, (σ.bvar i).Scoped rigids' binders' effects')
    (onRigid : ∀ l < rigids, (σ.rigid l).Scoped rigids' binders' effects')
    (onVar : ∀ v ∈ ty.vars, (σ.var v).Scoped rigids' binders' effects')
    (onEffBvar : ∀ i < effects, (σ.effBvar i).Scoped rigids' binders' effects')
    (onEffRigid : ∀ l < rigids, (σ.effRigid l).Scoped rigids' binders' effects')
    (onEffVar : ∀ v ∈ ty.vars, (σ.effVar v).Scoped rigids' binders' effects') :
    (ty.subst σ).Scoped rigids' binders' effects' := by
  cases ty with
  | prim _ | con _ => trivial
  | bvar index => exact onBvar index inScope
  | rigid level => exact onRigid level inScope
  | var v => exact onVar v (by simp [Ty.vars])
  | arrow domain mode effect codomain =>
      exact ⟨scoped_subst inScope.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])),
        Eff.scoped_subst inScope.2.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])),
        scoped_subst inScope.2.2 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv]))⟩
  | app domain codomain =>
      exact ⟨scoped_subst inScope.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])),
        scoped_subst inScope.2 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv]))⟩

theorem Eff.scoped_subst {σ : Ty.Subst V W} {effect : Eff V} (inScope : effect.Scoped rigids binders effects)
    (onBvar : ∀ i < binders, (σ.bvar i).Scoped rigids' binders' effects')
    (onRigid : ∀ l < rigids, (σ.rigid l).Scoped rigids' binders' effects')
    (onVar : ∀ v ∈ effect.vars, (σ.var v).Scoped rigids' binders' effects')
    (onEffBvar : ∀ i < effects, (σ.effBvar i).Scoped rigids' binders' effects')
    (onEffRigid : ∀ l < rigids, (σ.effRigid l).Scoped rigids' binders' effects')
    (onEffVar : ∀ v ∈ effect.vars, (σ.effVar v).Scoped rigids' binders' effects') :
    (effect.subst σ).Scoped rigids' binders' effects' := by
  cases effect with
  | pure => trivial
  | bvar index => exact onEffBvar index inScope
  | rigid level => exact onEffRigid level inScope
  | var v => exact onEffVar v (by simp [Eff.vars])
  | reads version =>
      exact scoped_subst inScope onBvar onRigid
        (fun v hv => onVar v (by simp [Eff.vars, hv])) onEffBvar onEffRigid
        (fun v hv => onEffVar v (by simp [Eff.vars, hv]))
end

mutual
theorem Scoped.mono {ty : Ty V} (inScope : ty.Scoped rigids binders effects)
    (rigidsLe : rigids ≤ rigids') (bindersLe : binders ≤ binders')
    (effectsLe : effects ≤ effects') :
    ty.Scoped rigids' binders' effects' := by
  cases ty with
  | prim _ | con _ | var _ => trivial
  | bvar index => exact Nat.lt_of_lt_of_le inScope bindersLe
  | rigid level => exact Nat.lt_of_lt_of_le inScope rigidsLe
  | arrow domain mode effect codomain =>
      exact ⟨Scoped.mono inScope.1 rigidsLe bindersLe effectsLe,
        Eff.Scoped.mono inScope.2.1 rigidsLe bindersLe effectsLe,
        Scoped.mono inScope.2.2 rigidsLe bindersLe effectsLe⟩
  | app domain codomain =>
      exact ⟨Scoped.mono inScope.1 rigidsLe bindersLe effectsLe,
        Scoped.mono inScope.2 rigidsLe bindersLe effectsLe⟩

theorem Eff.Scoped.mono {effect : Eff V} (inScope : effect.Scoped rigids binders effects)
    (rigidsLe : rigids ≤ rigids') (bindersLe : binders ≤ binders')
    (effectsLe : effects ≤ effects') :
    effect.Scoped rigids' binders' effects' := by
  cases effect with
  | pure | var _ => trivial
  | bvar index => exact Nat.lt_of_lt_of_le inScope effectsLe
  | rigid level => exact Nat.lt_of_lt_of_le inScope rigidsLe
  | reads version =>
      exact Scoped.mono inScope rigidsLe bindersLe effectsLe
end

mutual
theorem mem_vars_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W} {w : W} :
    w ∈ (ty.bind f g).vars ↔
      (∃ v ∈ ty.typeVars, w ∈ (f v).vars) ∨ (∃ v ∈ ty.effectVars, w ∈ (g v).vars) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.vars, Ty.typeVars, Ty.effectVars]
  | var v =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.vars, Ty.typeVars, Ty.effectVars]
  | arrow domain mode effect codomain =>
      change w ∈ ((domain.bind f g).vars ++ (effect.bind f g).vars ++ (codomain.bind f g).vars) ↔
        (∃ v ∈ domain.typeVars ++ effect.typeVars ++ codomain.typeVars, w ∈ (f v).vars) ∨
        (∃ v ∈ domain.effectVars ++ effect.effectVars ++ codomain.effectVars, w ∈ (g v).vars)
      rw [List.mem_append, List.mem_append, mem_vars_bind, Eff.mem_vars_bind, mem_vars_bind,
        exists_mem_append, exists_mem_append, exists_mem_append, exists_mem_append]
      simp only [or_assoc, or_comm, or_left_comm]
  | app domain codomain =>
      change w ∈ ((domain.bind f g).vars ++ (codomain.bind f g).vars) ↔
        (∃ v ∈ domain.typeVars ++ codomain.typeVars, w ∈ (f v).vars) ∨
        (∃ v ∈ domain.effectVars ++ codomain.effectVars, w ∈ (g v).vars)
      rw [List.mem_append, mem_vars_bind, mem_vars_bind,
        exists_mem_append, exists_mem_append]
      simp only [or_assoc, or_comm, or_left_comm]

theorem Eff.mem_vars_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W} {w : W} :
    w ∈ (effect.bind f g).vars ↔
      (∃ v ∈ effect.typeVars, w ∈ (f v).vars) ∨ (∃ v ∈ effect.effectVars, w ∈ (g v).vars) := by
  cases effect with
  | pure | bvar _ | rigid _ =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.vars, Eff.typeVars, Eff.effectVars]
  | var v =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.vars, Eff.typeVars, Eff.effectVars]
  | reads version =>
      change w ∈ (version.bind f g).vars ↔
        (∃ v ∈ version.typeVars, w ∈ (f v).vars) ∨
        (∃ v ∈ version.effectVars, w ∈ (g v).vars)
      exact mem_vars_bind
end

theorem bind_bind (ty : Ty U) (f : U → Ty V) (g : U → Eff V)
    (f' : V → Ty W) (g' : V → Eff W) :
    (ty.bind f g).bind f' g' =
      ty.bind (fun u => (f u).bind f' g') (fun u => (g u).bind f' g') :=
  Ty.subst_subst (.ofVars f g) (.ofVars f' g') ty

theorem bind_var (ty : Ty V) : ty.bind .var .var = ty :=
  Ty.subst_id ty

mutual
theorem bind_congr {ty : Ty V} {f f' : V → Ty W} {g g' : V → Eff W}
    (agree : ∀ v ∈ ty.typeVars, f v = f' v)
    (agreeEff : ∀ v ∈ ty.effectVars, g v = g' v) :
    ty.bind f g = ty.bind f' g' := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ => rfl
  | var v =>
      exact agree v (by simp [Ty.typeVars])
  | arrow domain mode effect codomain =>
      change Ty.arrow (domain.bind f g) mode (effect.bind f g) (codomain.bind f g) =
        Ty.arrow (domain.bind f' g') mode (effect.bind f' g') (codomain.bind f' g')
      rw [bind_congr (fun v hv => agree v (by simp [Ty.typeVars, hv]))
          (fun v hv => agreeEff v (by simp [Ty.effectVars, hv])),
        Eff.bind_congr (fun v hv => agree v (by simp [Ty.typeVars, hv]))
          (fun v hv => agreeEff v (by simp [Ty.effectVars, hv])),
        bind_congr (fun v hv => agree v (by simp [Ty.typeVars, hv]))
          (fun v hv => agreeEff v (by simp [Ty.effectVars, hv]))]
  | app domain codomain =>
      change Ty.app (domain.bind f g) (codomain.bind f g) =
        Ty.app (domain.bind f' g') (codomain.bind f' g')
      rw [bind_congr (fun v hv => agree v (by simp [Ty.typeVars, hv]))
          (fun v hv => agreeEff v (by simp [Ty.effectVars, hv])),
        bind_congr (fun v hv => agree v (by simp [Ty.typeVars, hv]))
          (fun v hv => agreeEff v (by simp [Ty.effectVars, hv]))]

theorem Eff.bind_congr {effect : Eff V} {f f' : V → Ty W} {g g' : V → Eff W}
    (agree : ∀ v ∈ effect.typeVars, f v = f' v)
    (agreeEff : ∀ v ∈ effect.effectVars, g v = g' v) :
    effect.bind f g = effect.bind f' g' := by
  cases effect with
  | pure | bvar _ | rigid _ => rfl
  | var v =>
      exact agreeEff v (by simp [Eff.effectVars])
  | reads version =>
      change Eff.reads (version.bind f g) = Eff.reads (version.bind f' g')
      rw [bind_congr (fun v hv => agree v (by simp [Eff.typeVars, hv]))
        (fun v hv => agreeEff v (by simp [Eff.effectVars, hv]))]
end

mutual
theorem scoped_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W}
    (inScope : ty.Scoped rigids binders effects)
    (images : ∀ v ∈ ty.typeVars, (f v).Scoped rigids binders effects)
    (effectImages : ∀ v ∈ ty.effectVars, (g v).Scoped rigids binders effects) :
    (ty.bind f g).Scoped rigids binders effects := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ => exact inScope
  | var v => exact images v (by simp [Ty.typeVars])
  | arrow domain mode effect codomain =>
      exact ⟨scoped_bind inScope.1 (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv])),
        Eff.scoped_bind inScope.2.1 (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv])),
        scoped_bind inScope.2.2 (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))⟩
  | app domain codomain =>
      exact ⟨scoped_bind inScope.1 (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv])),
        scoped_bind inScope.2 (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))⟩

theorem Eff.scoped_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W}
    (inScope : effect.Scoped rigids binders effects)
    (images : ∀ v ∈ effect.typeVars, (f v).Scoped rigids binders effects)
    (effectImages : ∀ v ∈ effect.effectVars, (g v).Scoped rigids binders effects) :
    (effect.bind f g).Scoped rigids binders effects := by
  cases effect with
  | pure | bvar _ | rigid _ => exact inScope
  | var v => exact effectImages v (by simp [Eff.effectVars])
  | reads version =>
      exact scoped_bind inScope (fun v hv => images v (by simp [Eff.typeVars, hv]))
        (fun v hv => effectImages v (by simp [Eff.effectVars, hv]))
end

mutual
/-- A bind keeps bound and rigid variables and embeds every image, so the
scope of the result bounds the scope of the type and of every image. -/
theorem scoped_of_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W}
    (inScope : (ty.bind f g).Scoped rigids binders effects) :
    ty.Scoped rigids binders effects ∧
      (∀ v ∈ ty.typeVars, (f v).Scoped rigids binders effects) ∧
      (∀ v ∈ ty.effectVars, (g v).Scoped rigids binders effects) := by
  cases ty with
  | prim _ | con _ =>
      refine ⟨trivial, ?_, ?_⟩
      · intro v hv
        simp [Ty.typeVars] at hv
      · intro v hv
        simp [Ty.effectVars] at hv
  | bvar _ | rigid _ =>
      refine ⟨inScope, ?_, ?_⟩
      · intro v hv
        simp [Ty.typeVars] at hv
      · intro v hv
        simp [Ty.effectVars] at hv
  | var v =>
      refine ⟨trivial, ?_, ?_⟩
      · intro w hw
        simp [Ty.typeVars] at hw
        subst hw
        exact inScope
      · intro w hw
        simp [Ty.effectVars] at hw
  | arrow domain mode effect codomain =>
      obtain ⟨hd1, hd2, hd3⟩ := scoped_of_bind inScope.1
      obtain ⟨he1, he2, he3⟩ := Eff.scoped_of_bind inScope.2.1
      obtain ⟨hc1, hc2, hc3⟩ := scoped_of_bind inScope.2.2
      refine ⟨⟨hd1, he1, hc1⟩, ?_, ?_⟩
      · intro v hv
        simp only [Ty.typeVars, List.mem_append] at hv
        rcases hv with hv | hv
        · rcases hv with hv | hv
          · exact hd2 v hv
          · exact he2 v hv
        · exact hc2 v hv
      · intro v hv
        simp only [Ty.effectVars, List.mem_append] at hv
        rcases hv with hv | hv
        · rcases hv with hv | hv
          · exact hd3 v hv
          · exact he3 v hv
        · exact hc3 v hv
  | app domain codomain =>
      obtain ⟨hd1, hd2, hd3⟩ := scoped_of_bind inScope.1
      obtain ⟨hc1, hc2, hc3⟩ := scoped_of_bind inScope.2
      refine ⟨⟨hd1, hc1⟩, ?_, ?_⟩
      · intro v hv
        simp only [Ty.typeVars, List.mem_append] at hv
        rcases hv with hv | hv
        · exact hd2 v hv
        · exact hc2 v hv
      · intro v hv
        simp only [Ty.effectVars, List.mem_append] at hv
        rcases hv with hv | hv
        · exact hd3 v hv
        · exact hc3 v hv

theorem Eff.scoped_of_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W}
    (inScope : (effect.bind f g).Scoped rigids binders effects) :
    effect.Scoped rigids binders effects ∧
      (∀ v ∈ effect.typeVars, (f v).Scoped rigids binders effects) ∧
      (∀ v ∈ effect.effectVars, (g v).Scoped rigids binders effects) := by
  cases effect with
  | pure =>
      refine ⟨trivial, ?_, ?_⟩
      · intro v hv
        simp [Eff.typeVars] at hv
      · intro v hv
        simp [Eff.effectVars] at hv
  | bvar _ | rigid _ =>
      refine ⟨inScope, ?_, ?_⟩
      · intro v hv
        simp [Eff.typeVars] at hv
      · intro v hv
        simp [Eff.effectVars] at hv
  | var v =>
      refine ⟨trivial, ?_, ?_⟩
      · intro w hw
        simp [Eff.typeVars] at hw
      · intro w hw
        simp [Eff.effectVars] at hw
        subst hw
        exact inScope
  | reads version =>
      obtain ⟨hv1, hv2, hv3⟩ := scoped_of_bind inScope
      exact ⟨hv1, hv2, hv3⟩
end

mutual
/-- If two binds agree, the maps agree on every variable of the type. -/
theorem bind_eq_bind_vars {ty : Ty V} {f f' : V → Ty W} {g g' : V → Eff W}
    (equal : ty.bind f g = ty.bind f' g') :
    (∀ v ∈ ty.typeVars, f v = f' v) ∧ (∀ v ∈ ty.effectVars, g v = g' v) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ =>
      refine ⟨?_, ?_⟩
      · intro v hv; simp [Ty.typeVars] at hv
      · intro v hv; simp [Ty.effectVars] at hv
  | var v =>
      refine ⟨?_, ?_⟩
      · intro w hw
        simp [Ty.typeVars] at hw
        subst hw
        exact equal
      · intro w hw
        simp [Ty.effectVars] at hw
  | arrow domain mode effect codomain =>
      simp only [Ty.bind, Ty.subst] at equal
      injection equal with hd _ he hc
      obtain ⟨hd1, hd2⟩ := bind_eq_bind_vars (f := f) (f' := f') (g := g) (g' := g') hd
      obtain ⟨he1, he2⟩ := Eff.bind_eq_bind_vars (f := f) (f' := f') (g := g) (g' := g') he
      obtain ⟨hc1, hc2⟩ := bind_eq_bind_vars (f := f) (f' := f') (g := g) (g' := g') hc
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [Ty.typeVars, List.mem_append] at hv
        rcases hv with hv | hv
        · rcases hv with hv | hv
          · exact hd1 v hv
          · exact he1 v hv
        · exact hc1 v hv
      · intro v hv
        simp only [Ty.effectVars, List.mem_append] at hv
        rcases hv with hv | hv
        · rcases hv with hv | hv
          · exact hd2 v hv
          · exact he2 v hv
        · exact hc2 v hv
  | app domain codomain =>
      simp only [Ty.bind, Ty.subst] at equal
      injection equal with hd hc
      obtain ⟨hd1, hd2⟩ := bind_eq_bind_vars (f := f) (f' := f') (g := g) (g' := g') hd
      obtain ⟨hc1, hc2⟩ := bind_eq_bind_vars (f := f) (f' := f') (g := g) (g' := g') hc
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [Ty.typeVars, List.mem_append] at hv
        rcases hv with hv | hv
        · exact hd1 v hv
        · exact hc1 v hv
      · intro v hv
        simp only [Ty.effectVars, List.mem_append] at hv
        rcases hv with hv | hv
        · exact hd2 v hv
        · exact hc2 v hv

theorem Eff.bind_eq_bind_vars {effect : Eff V} {f f' : V → Ty W} {g g' : V → Eff W}
    (equal : effect.bind f g = effect.bind f' g') :
    (∀ v ∈ effect.typeVars, f v = f' v) ∧ (∀ v ∈ effect.effectVars, g v = g' v) := by
  cases effect with
  | pure | bvar _ | rigid _ =>
      refine ⟨?_, ?_⟩
      · intro v hv; simp [Eff.typeVars] at hv
      · intro v hv; simp [Eff.effectVars] at hv
  | var v =>
      refine ⟨?_, ?_⟩
      · intro w hw; simp [Eff.typeVars] at hw
      · intro w hw
        simp [Eff.effectVars] at hw
        subst hw
        exact equal
  | reads version =>
      simp only [Eff.bind, Eff.subst] at equal
      injection equal with hv
      exact bind_eq_bind_vars (f := f) (f' := f') (g := g) (g' := g') hv
end

theorem lift_bind (ty : SemTy) (f : V → Ty W) (g : V → Eff W) :
    (ty.lift : Ty V).bind f g = ty.lift := by
  change (ty.bind Empty.elim Empty.elim).bind f g =
    ty.bind (Empty.elim : Empty → Ty W) (Empty.elim : Empty → Eff W)
  rw [Ty.bind_bind]
  exact Ty.bind_congr (fun v _ => Empty.elim v) (fun v _ => Empty.elim v)

theorem lift_self (ty : SemTy) : (ty.lift : SemTy) = ty := by
  change ty.bind (Empty.elim : Empty → Ty Empty) Empty.elim = ty
  have h : ty.bind (Empty.elim : Empty → Ty Empty) (Empty.elim : Empty → Eff Empty) =
      ty.bind (fun v => .var v) (fun v => .var v) :=
    Ty.bind_congr (fun v _ => Empty.elim v) (fun v _ => Empty.elim v)
  rw [h, Ty.bind_var]


mutual
/-- Membership in the type variables of a bind: a type position of the body
reaches a type position of a type image or of an effect image. -/
theorem mem_typeVars_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W} {w : W} :
    w ∈ (ty.bind f g).typeVars ↔
      (∃ v ∈ ty.typeVars, w ∈ (f v).typeVars) ∨
        (∃ v ∈ ty.effectVars, w ∈ (g v).typeVars) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.typeVars, Ty.effectVars]
  | var v =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.typeVars, Ty.effectVars]
  | arrow d mode e c =>
      change w ∈ ((d.bind f g).typeVars ++ (e.bind f g).typeVars ++ (c.bind f g).typeVars) ↔
        (∃ v ∈ d.typeVars ++ e.typeVars ++ c.typeVars, w ∈ (f v).typeVars) ∨
        (∃ v ∈ d.effectVars ++ e.effectVars ++ c.effectVars, w ∈ (g v).typeVars)
      rw [List.mem_append, List.mem_append, mem_typeVars_bind, Eff.mem_typeVars_bind,
        mem_typeVars_bind, exists_mem_append, exists_mem_append, exists_mem_append,
        exists_mem_append]
      simp only [or_assoc, or_comm, or_left_comm]
  | app d c =>
      change w ∈ ((d.bind f g).typeVars ++ (c.bind f g).typeVars) ↔
        (∃ v ∈ d.typeVars ++ c.typeVars, w ∈ (f v).typeVars) ∨
        (∃ v ∈ d.effectVars ++ c.effectVars, w ∈ (g v).typeVars)
      rw [List.mem_append, mem_typeVars_bind, mem_typeVars_bind,
        exists_mem_append, exists_mem_append]
      simp only [or_assoc, or_comm, or_left_comm]

/-- `Ty.mem_typeVars_bind` on an effect. -/
theorem Eff.mem_typeVars_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W} {w : W} :
    w ∈ (effect.bind f g).typeVars ↔
      (∃ v ∈ effect.typeVars, w ∈ (f v).typeVars) ∨
        (∃ v ∈ effect.effectVars, w ∈ (g v).typeVars) := by
  cases effect with
  | pure | bvar _ | rigid _ =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.typeVars, Eff.effectVars]
  | var v =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.typeVars, Eff.effectVars]
  | reads version =>
      change w ∈ (version.bind f g).typeVars ↔
        (∃ v ∈ version.typeVars, w ∈ (f v).typeVars) ∨
        (∃ v ∈ version.effectVars, w ∈ (g v).typeVars)
      exact mem_typeVars_bind
end

mutual
/-- Membership in the effect variables of a bind. -/
theorem mem_effectVars_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W} {w : W} :
    w ∈ (ty.bind f g).effectVars ↔
      (∃ v ∈ ty.typeVars, w ∈ (f v).effectVars) ∨
        (∃ v ∈ ty.effectVars, w ∈ (g v).effectVars) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.typeVars, Ty.effectVars]
  | var v =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.typeVars, Ty.effectVars]
  | arrow d mode e c =>
      change w ∈ ((d.bind f g).effectVars ++ (e.bind f g).effectVars ++ (c.bind f g).effectVars) ↔
        (∃ v ∈ d.typeVars ++ e.typeVars ++ c.typeVars, w ∈ (f v).effectVars) ∨
        (∃ v ∈ d.effectVars ++ e.effectVars ++ c.effectVars, w ∈ (g v).effectVars)
      rw [List.mem_append, List.mem_append, mem_effectVars_bind, Eff.mem_effectVars_bind,
        mem_effectVars_bind, exists_mem_append, exists_mem_append, exists_mem_append,
        exists_mem_append]
      simp only [or_assoc, or_comm, or_left_comm]
  | app d c =>
      change w ∈ ((d.bind f g).effectVars ++ (c.bind f g).effectVars) ↔
        (∃ v ∈ d.typeVars ++ c.typeVars, w ∈ (f v).effectVars) ∨
        (∃ v ∈ d.effectVars ++ c.effectVars, w ∈ (g v).effectVars)
      rw [List.mem_append, mem_effectVars_bind, mem_effectVars_bind,
        exists_mem_append, exists_mem_append]
      simp only [or_assoc, or_comm, or_left_comm]

/-- `Ty.mem_effectVars_bind` on an effect. -/
theorem Eff.mem_effectVars_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W} {w : W} :
    w ∈ (effect.bind f g).effectVars ↔
      (∃ v ∈ effect.typeVars, w ∈ (f v).effectVars) ∨
        (∃ v ∈ effect.effectVars, w ∈ (g v).effectVars) := by
  cases effect with
  | pure | bvar _ | rigid _ =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.typeVars, Eff.effectVars]
  | var v =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.typeVars, Eff.effectVars]
  | reads version =>
      change w ∈ (version.bind f g).effectVars ↔
        (∃ v ∈ version.typeVars, w ∈ (f v).effectVars) ∨
        (∃ v ∈ version.effectVars, w ∈ (g v).effectVars)
      exact mem_effectVars_bind
end

end Ty

namespace Expr

/-! ### Branch lists

Each `…Branches` companion is the obvious `List.map` (or `flatMap`); these
`simp` lemmas let proofs work with `List` lemmas instead of the mutual
recursion. -/

@[simp] theorem mapAnnBranches_eq (f : A → B) (branches : List (Pattern × Expr A)) :
    Expr.mapAnnBranches f branches = branches.map fun branch => (branch.1, branch.2.mapAnn f) := by
  induction branches with
  | nil => rfl
  | cons branch rest ih => simp [Expr.mapAnnBranches, ih]

@[simp] theorem annsBranches_eq (branches : List (Pattern × Expr A)) :
    Expr.annsBranches branches = branches.flatMap (·.2.anns) := by
  induction branches with
  | nil => rfl
  | cons branch rest ih => simp [Expr.annsBranches, ih]

/-- A branch body's annotations are among the annotations of the branch list. -/
private theorem mem_annsBranches_of_mem {branch : Pattern × Expr A}
    {branches : List (Pattern × Expr A)} {ann : A} (mem : branch ∈ branches)
    (inBody : ann ∈ branch.2.anns) : ann ∈ Expr.annsBranches branches := by
  rw [Expr.annsBranches_eq]
  exact List.mem_flatMap_of_mem mem inBody

/-- The branch-list form of `anns_mapAnn`. -/
private theorem annsBranches_mapAnnBranches {f : A → B} {branches : List (Pattern × Expr A)}
    (hbranch : ∀ branch ∈ branches, (branch.2.mapAnn f).anns = branch.2.anns.map f) :
    Expr.annsBranches (Expr.mapAnnBranches f branches) = (Expr.annsBranches branches).map f := by
  induction branches with
  | nil => rfl
  | cons branch rest ihrest =>
      obtain ⟨pattern, body⟩ := branch
      have ih := ihrest fun branch mem => hbranch branch (List.mem_cons_of_mem _ mem)
      simp only [Expr.annsBranches_eq, Expr.mapAnnBranches_eq, List.map_cons, List.flatMap_cons,
        List.map_append]
      rw [hbranch (pattern, body) (by simp)]
      congr 1
      simpa only [← Expr.annsBranches_eq, ← Expr.mapAnnBranches_eq] using ih

/-- Pointwise equality of mapped branch bodies is equality of the branch lists. -/
private theorem mapAnnBranches_congr {f g : A → B} {branches : List (Pattern × Expr A)}
    (hbranch : ∀ branch ∈ branches, branch.2.mapAnn f = branch.2.mapAnn g) :
    Expr.mapAnnBranches f branches = Expr.mapAnnBranches g branches := by
  induction branches with
  | nil => rfl
  | cons branch rest ihrest =>
      obtain ⟨pattern, body⟩ := branch
      have ih := ihrest fun branch mem => hbranch branch (List.mem_cons_of_mem _ mem)
      simp only [Expr.mapAnnBranches_eq, List.map_cons]
      rw [hbranch (pattern, body) (by simp)]
      congr 1
      simpa only [← Expr.mapAnnBranches_eq] using ih

/-- Equality of mapped branch lists makes the maps agree on the branch bodies'
annotations. -/
private theorem annsBranches_mapAnn_eq {f g : A → B} {branches : List (Pattern × Expr A)}
    (equal : Expr.mapAnnBranches f branches = Expr.mapAnnBranches g branches)
    (hbranch : ∀ branch ∈ branches, branch.2.mapAnn f = branch.2.mapAnn g →
      ∀ ann ∈ branch.2.anns, f ann = g ann) :
    ∀ ann ∈ Expr.annsBranches branches, f ann = g ann := by
  induction branches with
  | nil => intro ann mem; simp at mem
  | cons branch rest ihrest =>
      obtain ⟨pattern, body⟩ := branch
      simp only [Expr.mapAnnBranches_eq, List.map_cons, List.cons.injEq] at equal
      obtain ⟨hhead, htail⟩ := equal
      have hbody : body.mapAnn f = body.mapAnn g := congrArg Prod.snd hhead
      have ih := ihrest (by simpa only [Expr.mapAnnBranches_eq] using htail)
        fun branch mem => hbranch branch (List.mem_cons_of_mem _ mem)
      intro ann mem
      rw [show Expr.annsBranches ((pattern, body) :: rest) =
        body.anns ++ Expr.annsBranches rest by
          simp only [Expr.annsBranches_eq, List.flatMap_cons]] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact hbranch (pattern, body) (by simp) hbody ann mem
      · exact ih ann mem
theorem mapAnn_congr {f g : A → B} {expr : Expr A} (agree : ∀ ann ∈ expr.anns, f ann = g ann) :
    expr.mapAnn f = expr.mapAnn g := by
  induction expr with
  | «match» scrutinee branches ih ihs =>
      have hscrutinee : scrutinee.mapAnn f = scrutinee.mapAnn g :=
        ih fun ann mem => agree ann (by simp [Expr.anns, mem])
      have hbranches : Expr.mapAnnBranches f branches = Expr.mapAnnBranches g branches :=
        mapAnnBranches_congr fun branch mem =>
          ihs branch mem fun ann hann => agree ann (by
            rw [Expr.anns, List.mem_append]
            exact Or.inr (mem_annsBranches_of_mem mem hann))
      simp only [Expr.mapAnn, hscrutinee, hbranches]
  | lit _ | primOp _ | ctor _ | var _ | versioned _ => rfl
  | lambda param mode body ih =>
      cases param with
      | none =>
          simp [Expr.mapAnn, ih (fun ann hann => agree ann (by simp [Expr.anns, hann]))]
      | some a =>
          simp [Expr.mapAnn, agree a (by simp [Expr.anns]),
            ih (fun ann hann => agree ann (by simp [Expr.anns, hann]))]
  | app fn arg lent via ihf iha ihdb =>
      cases via with
      | none =>
          simp [Expr.mapAnn, ihf (fun ann hann => agree ann (by simp [Expr.anns, hann])),
            iha (fun ann hann => agree ann (by simp [Expr.anns, hann]))]
      | some db =>
          simp [Expr.mapAnn, ihf (fun ann hann => agree ann (by simp [Expr.anns, hann])),
            iha (fun ann hann => agree ann (by simp [Expr.anns, hann])),
            ihdb db rfl (fun ann hann => agree ann (by simp [Expr.anns, hann]))]
  | letIn ann rhs body ihr ihb =>
      cases ann with
      | none =>
          simp [Expr.mapAnn, ihr (fun ann hann => agree ann (by simp [Expr.anns, hann])),
            ihb (fun ann hann => agree ann (by simp [Expr.anns, hann]))]
      | some a =>
          simp [Expr.mapAnn, PolyAnn.map, agree a.body (by simp [Expr.anns]),
            ihr (fun ann hann => agree ann (by simp [Expr.anns, hann])),
            ihb (fun ann hann => agree ann (by simp [Expr.anns, hann]))]
  | fix self body ih =>
      cases self with
      | none =>
          simp [Expr.mapAnn, ih (fun ann hann => agree ann (by simp [Expr.anns, hann]))]
      | some a =>
          simp [Expr.mapAnn, agree a (by simp [Expr.anns]),
            ih (fun ann hann => agree ann (by simp [Expr.anns, hann]))]

/-- If two maps of an expression agree, the functions agree on every
annotation. -/
theorem mapAnn_eq_anns {f g : A → B} {expr : Expr A} (equal : expr.mapAnn f = expr.mapAnn g) :
    ∀ ann ∈ expr.anns, f ann = g ann := by
  induction expr with
  | «match» scrutinee branches ih ihs =>
      injection equal with hscrutinee hbranches
      have hbodies := annsBranches_mapAnn_eq hbranches fun branch mem => ihs branch mem
      intro ann mem
      rw [Expr.anns, List.mem_append] at mem
      rcases mem with mem | mem
      · exact ih hscrutinee ann mem
      · exact hbodies ann mem
  | lit _ | primOp _ | ctor _ | var _ | versioned _ => intro ann h; simp [Expr.anns] at h
  | lambda param mode body ih =>
      intro ann hmem
      cases param with
      | none =>
          simp only [Expr.anns] at hmem
          have hb : body.mapAnn f = body.mapAnn g := by
            injection equal with _ _ _
          exact ih hb ann hmem
      | some a =>
          simp only [Expr.anns, List.mem_cons] at hmem
          rcases hmem with h | h
          · subst h
            injection equal with hp _ _
            exact Option.some.inj hp
          · have hb : body.mapAnn f = body.mapAnn g := by
              injection equal with _ _ _
            exact ih hb ann h
  | app fn arg lent via ihf iha ihdb =>
      intro ann hmem
      cases via with
      | none =>
          have hf : fn.mapAnn f = fn.mapAnn g := by injection equal with _ _ _ _
          have ha : arg.mapAnn f = arg.mapAnn g := by injection equal with _ _ _ _
          simp only [Expr.anns, List.mem_append] at hmem
          rcases hmem with h | h
          · exact ihf hf ann h
          · exact iha ha ann h
      | some db =>
          have hf : fn.mapAnn f = fn.mapAnn g := by injection equal with _ _ _ _
          have ha : arg.mapAnn f = arg.mapAnn g := by injection equal with _ _ _ _
          have hd : db.mapAnn f = db.mapAnn g := by
            injection equal with _ _ _ hv
            exact Option.some.inj hv
          simp only [Expr.anns, List.mem_append] at hmem
          rcases hmem with (h | h) | h
          · exact ihf hf ann h
          · exact iha ha ann h
          · exact ihdb db rfl hd ann h
  | letIn ann rhs body ihr ihb =>
      have hr : rhs.mapAnn f = rhs.mapAnn g := by injection equal with _ _ _
      have hb : body.mapAnn f = body.mapAnn g := by injection equal with _ _ _
      cases ann with
      | none =>
          intro ann' hmem
          simp only [Expr.anns, List.mem_append] at hmem
          rcases hmem with h | h
          · exact ihr hr ann' h
          · exact ihb hb ann' h
      | some a =>
          have hann : f a.body = g a.body := by
            injection equal with hann _ _
            have h1 : (⟨a.arity, a.effects, f a.body⟩ : PolyAnn B) =
                ⟨a.arity, a.effects, g a.body⟩ :=
              Option.some.inj hann
            injection h1 with _ _ _
          intro ann' hmem
          simp only [Expr.anns, List.mem_cons, List.mem_append] at hmem
          rcases hmem with h | h | h
          · subst h; exact hann
          · exact ihr hr ann' h
          · exact ihb hb ann' h
  | fix self body ih =>
      intro ann hmem
      cases self with
      | none =>
          simp only [Expr.anns] at hmem
          have hb : body.mapAnn f = body.mapAnn g := by
            injection equal with _ _
          exact ih hb ann hmem
      | some a =>
          simp only [Expr.anns, List.mem_cons] at hmem
          rcases hmem with h | h
          · subst h
            injection equal with hp _
            exact Option.some.inj hp
          · have hb : body.mapAnn f = body.mapAnn g := by
              injection equal with _ _
            exact ih hb ann h

end Expr

end ModelsLib

open ModelsLib

/-! ## Valuations -/

/-- A *semantic* solution: a metavariable's meaning, with no inference
metavariables left. -/
inductive SSolution where
  /-- The meaning of a type metavariable. -/
  | type (ty : SemTy)
  /-- The meaning of an effect metavariable. -/
  | effect (effect : SemEff)

/-- A valuation assigns a semantic solution to every metavariable: a type to
a type metavariable, an effect to an effect metavariable. -/
abbrev Valuation := Nat → SSolution

/-- Every metavariable of `ty` is allocated. -/
def Ty.Allocated (store : MStore) (ty : InfTy) : Prop := ∀ id ∈ ty.vars, id < store.length

/-- Every metavariable of an effect is allocated. -/
def Eff.Allocated (store : MStore) (effect : InfEff) : Prop :=
  ∀ id ∈ effect.vars, id < store.length

/-- Every metavariable of `ty` lives at or below `level`. -/
def Ty.LevelBounded (store : MStore) (level : Nat) (ty : InfTy) : Prop :=
  ∀ id ∈ ty.vars, store.levelOf id ≤ level

/-- Every metavariable of an effect lives at or below `level`. -/
def Eff.LevelBounded (store : MStore) (level : Nat) (effect : InfEff) : Prop :=
  ∀ id ∈ effect.vars, store.levelOf id ≤ level

/-- Every type variable of `ty` is unsolved as a type, and every effect
variable as an effect. -/
def Ty.Unsolved (store : MStore) (ty : InfTy) : Prop :=
  (∀ id ∈ ty.typeVars, store.lookup id = none) ∧
    (∀ id ∈ ty.effectVars, store.lookupEff id = none)

/-- `Ty.Unsolved` for an effect. -/
def Eff.Unsolved (store : MStore) (effect : InfEff) : Prop :=
  (∀ id ∈ effect.typeVars, store.lookup id = none) ∧
    (∀ id ∈ effect.effectVars, store.lookupEff id = none)

/-- `?id`'s sort (none if unallocated). -/
def MStore.sortOf (store : MStore) (id : Nat) : Option MSort := (store[id]?).map (·.sort)

/-- Every type variable of `ty` has type sort and every effect variable has
effect sort. Inference never builds a store where a metavariable is used in a
position of the other sort. -/
def Ty.WellSorted (store : MStore) (ty : InfTy) : Prop :=
  (∀ id ∈ ty.typeVars, store.sortOf id = some .type) ∧
    (∀ id ∈ ty.effectVars, store.sortOf id = some .effect)

/-- `Ty.WellSorted` for an effect. -/
def Eff.WellSorted (store : MStore) (effect : InfEff) : Prop :=
  (∀ id ∈ effect.typeVars, store.sortOf id = some .type) ∧
    (∀ id ∈ effect.effectVars, store.sortOf id = some .effect)

/-- `Ty.WellSorted` for a solution. -/
def MSolution.WellSorted (store : MStore) : MSolution → Prop
  | .type ty => ty.WellSorted store
  | .effect e => e.WellSorted store

/-- `Ty.Unsolved` for a solution. -/
def MSolution.Unsolved (store : MStore) : MSolution → Prop
  | .type ty => ty.Unsolved store
  | .effect e => e.Unsolved store

/-- The semantic type a solution contributes. -/
def SSolution.tyOf : SSolution → SemTy
  | .type ty => ty
  | .effect _ => .prim .unit

/-- The semantic effect a solution contributes. -/
def SSolution.effOf : SSolution → SemEff
  | .type _ => .pure
  | .effect e => e

/-- A semantic solution is well formed at a level. -/
def SSolution.WF (level : Nat) : SSolution → Prop
  | .type ty => ty.WF level
  | .effect e => e.WF level

/-- A semantic solution has the sort of the metavariable it is assigned to. -/
def SSolution.HasSort (sol : SSolution) : MSort → Prop
  | .type => ∃ ty, sol = .type ty
  | .effect => ∃ e, sol = .effect e

/-- A store solution is well formed at a level. -/
def MSolution.WF (level : Nat) : MSolution → Prop
  | .type ty => ty.WF level
  | .effect e => e.WF level

/-- Every metavariable of a store solution lives at or below `level`. -/
def MSolution.LevelBounded (store : MStore) (level : Nat) : MSolution → Prop
  | .type ty => ty.LevelBounded store level
  | .effect e => e.LevelBounded store level

theorem SSolution.WF.tyOf {sol : SSolution} {k : Nat} (h : sol.WF k) : sol.tyOf.WF k := by
  cases sol with
  | type ty => exact h
  | effect e => exact trivial

theorem SSolution.WF.effOf {sol : SSolution} {k : Nat} (h : sol.WF k) : sol.effOf.WF k := by
  cases sol with
  | type ty => exact trivial
  | effect e => exact h

theorem SSolution.WF.mono {sol : SSolution} {a b : Nat} (h : sol.WF a) (le : a ≤ b) :
    sol.WF b := by
  cases sol with
  | type ty => exact ModelsLib.Ty.Scoped.mono h le (le_refl 0) (le_refl 0)
  | effect e => exact ModelsLib.Ty.Eff.Scoped.mono h le (le_refl 0) (le_refl 0)

/-- The type map of a valuation. -/
def Valuation.ty (valuation : Valuation) : Nat → SemTy := fun id => (valuation id).tyOf

/-- The effect map of a valuation. -/
def Valuation.eff (valuation : Valuation) : Nat → SemEff := fun id => (valuation id).effOf

def Ty.realize (ty : InfTy) (valuation : Valuation) : SemTy :=
  ty.bind valuation.ty valuation.eff

def Eff.realize (effect : InfEff) (valuation : Valuation) : SemEff :=
  effect.bind valuation.ty valuation.eff

def Scheme.realize (scheme : Scheme Nat) (valuation : Valuation) : Scheme Empty :=
  scheme.bind valuation.ty valuation.eff

def Ctx.realize (ctx : Ctx Nat) (valuation : Valuation) : Ctx Empty :=
  ctx.map (·.realize valuation)

def Expr.realize (expr : Expr InfTy) (valuation : Valuation) : Elab :=
  expr.mapAnn (·.realize valuation)

/-- Two valuations agree on the metavariables allocated before `frontier`. -/
def Agree (frontier : Nat) (first second : Valuation) : Prop :=
  ∀ id < frontier, first id = second id

structure MStore.Models (store : MStore) (valuation : Valuation) : Prop where
  wf : ∀ (id : Nat) (entry : MEntry), store[id]? = some entry →
    (valuation id).WF entry.level
  sorted : ∀ (id : Nat) (entry : MEntry), store[id]? = some entry →
    entry.solution = none → (valuation id).HasSort entry.sort
  equation : ∀ (id : Nat) (ty : InfTy), store.lookup id = some ty →
    valuation id = .type (ty.realize valuation)
  equationEff : ∀ (id : Nat) (effect : InfEff), store.lookupEff id = some effect →
    valuation id = .effect (effect.realize valuation)

/-- The store's invariants. -/
structure MStore.Safe (store : MStore) : Prop where
  /-- A solution respects its metavariable's level: it mentions only rigid
  variables below it and only metavariables at or below it. -/
  leveled : ∀ (id : Nat) (entry : MEntry) (sol : MSolution), store[id]? = some entry →
    entry.solution = some sol →
    sol.WF entry.level ∧ sol.LevelBounded store entry.level
  /-- Solutions mention only allocated metavariables... -/
  allocated : ∀ (id : Nat) (ty : InfTy), store.lookup id = some ty → ty.Allocated store
  allocatedEff : ∀ (id : Nat) (effect : InfEff), store.lookupEff id = some effect →
    effect.Allocated store
  /-- ...which are unsolved. -/
  normalized : ∀ (id : Nat) (ty : InfTy), store.lookup id = some ty → ty.Unsolved store
  normalizedEff : ∀ (id : Nat) (effect : InfEff), store.lookupEff id = some effect →
    effect.Unsolved store
  /-- A solution has the sort of its entry. -/
  sorted : ∀ (id : Nat) (entry : MEntry) (sol : MSolution),
    store[id]? = some entry → entry.solution = some sol →
    (entry.sort = .type ∧ ∃ ty, sol = .type ty) ∨
      (entry.sort = .effect ∧ ∃ e, sol = .effect e)
  /-- A solution is well-sorted under the store. -/
  solutionsSorted : ∀ (id : Nat) (entry : MEntry) (sol : MSolution),
    store[id]? = some entry → entry.solution = some sol → sol.WellSorted store

/-- Every unsolved type metavariable allocated from `start` on, at or below
`level`, occurs in a type position of an older metavariable's type solution or
of an older metavariable's effect solution (a version it reads); every unsolved
effect metavariable occurs in an effect position of an older type or effect
solution. (Inside an explicit let's right-hand side, at depth above `level`,
every new metavariable starts above `level`; it can only reach `level` by being
unified into an older metavariable's solution.) -/
def MStore.Anchored (store : MStore) (start level : Nat) : Prop :=
  (∀ id, start ≤ id → id < store.length → store.levelOf id ≤ level →
      store.lookup id = none → store.sortOf id = some .type →
      (∃ outer ty, outer < start ∧ store.lookup outer = some ty ∧
        id ∈ ty.typeVars) ∨
      (∃ outer effect, outer < start ∧ store.lookupEff outer = some effect ∧
        id ∈ effect.typeVars)) ∧
  (∀ id, start ≤ id → id < store.length → store.levelOf id ≤ level →
      store.lookupEff id = none → store.sortOf id = some .effect →
      ∃ outer,
        (∃ ty, outer < start ∧ store.lookup outer = some ty ∧ id ∈ ty.effectVars) ∨
        (∃ effect, outer < start ∧ store.lookupEff outer = some effect ∧
          id ∈ effect.effectVars))

namespace MStore

private theorem lt_of_getElem? {store : MStore} {id : Nat} {entry : MEntry}
    (h : store[id]? = some entry) : id < store.length := by
  by_contra hlt
  rw [List.getElem?_eq_none_iff.mpr (by omega)] at h
  simp at h

private theorem getElem?_of_lt {store : MStore} {id : Nat} (lt : id < store.length) :
    ∃ entry, store[id]? = some entry := by
  cases h : store[id]? with
  | none =>
      rw [List.getElem?_eq_none_iff] at h
      omega
  | some entry => exact ⟨entry, rfl⟩

private theorem levelOf_eq_of_getElem? {store : MStore} {id : Nat} {entry : MEntry}
    (h : store[id]? = some entry) : store.levelOf id = entry.level := by
  simp [MStore.levelOf, h]

private theorem lookup_some_getElem? {store : MStore} {id : Nat} {ty : InfTy}
    (h : store.lookup id = some ty) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.type ty) := by
  unfold MStore.lookup at h
  cases hg : store[id]? with
  | none => simp [hg] at h
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      cases hs : entry.solution with
      | none => simp [hg, hs] at h
      | some sol =>
          cases sol with
          | type ty' =>
              have h' : ty' = ty := by simpa [hg, hs] using h
              rw [h']
          | effect e => simp [hg, hs] at h

private theorem lookupEff_some_getElem? {store : MStore} {id : Nat} {effect : InfEff}
    (h : store.lookupEff id = some effect) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.effect effect) := by
  unfold MStore.lookupEff at h
  cases hg : store[id]? with
  | none => simp [hg] at h
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      cases hs : entry.solution with
      | none => simp [hg, hs] at h
      | some sol =>
          cases sol with
          | type ty => simp [hg, hs] at h
          | effect e =>
              have h' : e = effect := by simpa [hg, hs] using h
              rw [h']

private theorem lookup_eq_none_of_getElem?_solution_none {store : MStore} {id : Nat}
    {entry : MEntry} (h : store[id]? = some entry) (sol : entry.solution = none) :
    store.lookup id = none := by
  simp [MStore.lookup, h, sol]

private theorem lookup_eq_none_of_getElem?_solution_effect {store : MStore} {id : Nat}
    {entry : MEntry} {effect : InfEff} (h : store[id]? = some entry)
    (sol : entry.solution = some (.effect effect)) : store.lookup id = none := by
  simp [MStore.lookup, h, sol]

private theorem lookup_eq_some_of_getElem?_solution_some {store : MStore} {id : Nat}
    {entry : MEntry} {ty : InfTy} (h : store[id]? = some entry)
    (sol : entry.solution = some (.type ty)) : store.lookup id = some ty := by
  simp [MStore.lookup, h, sol]

private theorem lookupEff_eq_none_of_getElem?_solution_none {store : MStore} {id : Nat}
    {entry : MEntry} (h : store[id]? = some entry) (sol : entry.solution = none) :
    store.lookupEff id = none := by
  simp [MStore.lookupEff, h, sol]

private theorem lookupEff_eq_none_of_getElem?_solution_type {store : MStore} {id : Nat}
    {entry : MEntry} {ty : InfTy} (h : store[id]? = some entry)
    (sol : entry.solution = some (.type ty)) : store.lookupEff id = none := by
  simp [MStore.lookupEff, h, sol]

private theorem lookupEff_eq_some_of_getElem?_solution_some {store : MStore} {id : Nat}
    {entry : MEntry} {effect : InfEff} (h : store[id]? = some entry)
    (sol : entry.solution = some (.effect effect)) : store.lookupEff id = some effect := by
  simp [MStore.lookupEff, h, sol]

private theorem lt_of_lookup_some {store : MStore} {id : Nat} {ty : InfTy}
    (h : store.lookup id = some ty) : id < store.length := by
  obtain ⟨entry, hget, _⟩ := lookup_some_getElem? h
  exact lt_of_getElem? hget

private theorem lt_of_lookupEff_some {store : MStore} {id : Nat} {effect : InfEff}
    (h : store.lookupEff id = some effect) : id < store.length := by
  obtain ⟨entry, hget, _⟩ := lookupEff_some_getElem? h
  exact lt_of_getElem? hget

private theorem lt_of_sortOf {store : MStore} {id : Nat} {sort : MSort}
    (h : store.sortOf id = some sort) : id < store.length := by
  unfold MStore.sortOf at h
  cases hg : store[id]? with
  | none => simp [hg] at h
  | some entry => exact lt_of_getElem? hg

/-- Looking up an index of an extended store: either in the original store or
one of the appended unsolved entries. -/
private theorem getElem?_append_replicate {store : MStore} {count level : Nat} {sort : MSort}
    {id : Nat} :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry))[id]? =
      if id < store.length then store[id]?
      else if id - store.length < count then some ⟨sort, level, none⟩ else none := by
  rw [List.getElem?_append]
  by_cases h : id < store.length
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, List.getElem?_replicate]

private theorem lookup_append_replicate {store : MStore} {count level : Nat} {sort : MSort}
    {id : Nat} :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).lookup id =
      if id < store.length then store.lookup id else none := by
  unfold MStore.lookup
  rw [getElem?_append_replicate]
  by_cases h : id < store.length
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases hc : id - store.length < count
    · rw [if_pos hc]
      simp
    · rw [if_neg hc]
      rfl

private theorem lookupEff_append_replicate {store : MStore} {count level : Nat} {sort : MSort}
    {id : Nat} :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).lookupEff id =
      if id < store.length then store.lookupEff id else none := by
  unfold MStore.lookupEff
  rw [getElem?_append_replicate]
  by_cases h : id < store.length
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases hc : id - store.length < count
    · rw [if_pos hc]
      simp
    · rw [if_neg hc]
      rfl

end MStore

theorem MStore.safe_nil : MStore.Safe [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id entry sol h; simp at h
  · intro id ty h; unfold MStore.lookup at h; simp at h
  · intro id effect h; unfold MStore.lookupEff at h; simp at h
  · intro id ty h; unfold MStore.lookup at h; simp at h
  · intro id effect h; unfold MStore.lookupEff at h; simp at h
  · intro id entry sol h; simp at h
  · intro id entry sol h; simp at h

/-! ## Valuations -/

/-- A type variable of a type, read as a flexible variable. -/
private theorem mem_vars_of_mem_typeVars {ty : Ty V} {id : V} (h : id ∈ ty.typeVars) :
    id ∈ ty.vars := by
  have := (ModelsLib.Ty.mem_vars_bind (ty := ty) (f := fun v => Ty.var v) (g := fun v => Eff.var v)
    (w := id)).mpr (Or.inl ⟨id, h, by simp [Ty.vars]⟩)
  rwa [ModelsLib.Ty.bind_var] at this

/-- An effect variable of a type, read as a flexible variable. -/
private theorem mem_vars_of_mem_effectVars {ty : Ty V} {id : V} (h : id ∈ ty.effectVars) :
    id ∈ ty.vars := by
  have := (ModelsLib.Ty.mem_vars_bind (ty := ty) (f := fun v => Ty.var v) (g := fun v => Eff.var v)
    (w := id)).mpr (Or.inr ⟨id, h, by simp [Eff.vars]⟩)
  rwa [ModelsLib.Ty.bind_var] at this

private theorem Eff.bind_var (effect : Eff V) : effect.bind .var .var = effect :=
  ModelsLib.Ty.Eff.subst_id effect

/-- A type variable of an effect, read as a flexible variable. -/
private theorem Eff.mem_vars_of_mem_typeVars {effect : Eff V} {id : V}
    (h : id ∈ effect.typeVars) : id ∈ effect.vars := by
  have := (ModelsLib.Ty.Eff.mem_vars_bind (effect := effect) (f := fun v => Ty.var v)
    (g := fun v => Eff.var v) (w := id)).mpr (Or.inl ⟨id, h, by simp [Ty.vars]⟩)
  rwa [Eff.bind_var] at this

/-- An effect variable of an effect, read as a flexible variable. -/
private theorem Eff.mem_vars_of_mem_effectVars {effect : Eff V} {id : V}
    (h : id ∈ effect.effectVars) : id ∈ effect.vars := by
  have := (ModelsLib.Ty.Eff.mem_vars_bind (effect := effect) (f := fun v => Ty.var v)
    (g := fun v => Eff.var v) (w := id)).mpr (Or.inr ⟨id, h, by simp [Eff.vars]⟩)
  rwa [Eff.bind_var] at this

theorem Ty.realize_lift (ty : SemTy) (valuation : Valuation) :
    (ty.lift : InfTy).realize valuation = ty := by
  rw [Ty.realize, ModelsLib.Ty.lift_bind, ModelsLib.Ty.lift_self]

theorem Ty.realize_congr {ty : InfTy} {first second : Valuation} {frontier : Nat}
    (allocated : ∀ id ∈ ty.vars, id < frontier) (agree : Agree frontier first second) :
    ty.realize first = ty.realize second := by
  rw [Ty.realize, Ty.realize]
  exact ModelsLib.Ty.bind_congr
    (fun id hid => congrArg SSolution.tyOf
      (agree id (allocated id (mem_vars_of_mem_typeVars hid))))
    (fun id hid => congrArg SSolution.effOf
      (agree id (allocated id (mem_vars_of_mem_effectVars hid))))

/-- If two realizations coincide, the valuations agree on the type values of
the type's type variables and on the effect values of its effect variables. -/
theorem Ty.realize_eq_vars {ty : InfTy} {first second : Valuation}
    (equal : ty.realize first = ty.realize second) :
    (∀ id ∈ ty.typeVars, first.ty id = second.ty id) ∧
      (∀ id ∈ ty.effectVars, first.eff id = second.eff id) :=
  ModelsLib.Ty.bind_eq_bind_vars equal

theorem Eff.realize_congr {effect : InfEff} {first second : Valuation} {frontier : Nat}
    (allocated : ∀ id ∈ effect.vars, id < frontier) (agree : Agree frontier first second) :
    effect.realize first = effect.realize second := by
  rw [Eff.realize, Eff.realize]
  exact ModelsLib.Ty.Eff.bind_congr
    (fun id hid => congrArg SSolution.tyOf
      (agree id (allocated id (Eff.mem_vars_of_mem_typeVars hid))))
    (fun id hid => congrArg SSolution.effOf
      (agree id (allocated id (Eff.mem_vars_of_mem_effectVars hid))))

theorem Eff.realize_eq_vars {effect : InfEff} {first second : Valuation}
    (equal : effect.realize first = effect.realize second) :
    (∀ id ∈ effect.typeVars, first.ty id = second.ty id) ∧
      (∀ id ∈ effect.effectVars, first.eff id = second.eff id) :=
  ModelsLib.Ty.Eff.bind_eq_bind_vars equal

theorem Expr.realize_congr {expr : Expr InfTy} {first second : Valuation} {frontier : Nat}
    (allocated : ∀ ann ∈ expr.anns, ∀ id ∈ ann.vars, id < frontier)
    (agree : Agree frontier first second) : expr.realize first = expr.realize second := by
  unfold Expr.realize
  exact ModelsLib.Expr.mapAnn_congr fun ann hann =>
    Ty.realize_congr (fun id hid => allocated ann hann id hid) agree

/-- If two realizations of an elaboration coincide, the valuations agree on
the type variables and effect variables of every annotation. -/
theorem Expr.realize_eq_vars {expr : Expr InfTy} {first second : Valuation}
    (equal : expr.realize first = expr.realize second) :
    ∀ ann ∈ expr.anns,
      (∀ id ∈ ann.typeVars, first.ty id = second.ty id) ∧
        (∀ id ∈ ann.effectVars, first.eff id = second.eff id) := by
  unfold Expr.realize at equal
  intro ann hann
  exact Ty.realize_eq_vars (ModelsLib.Expr.mapAnn_eq_anns equal ann hann)

theorem Ty.realize_wf {ty : InfTy} {valuation : Valuation} (wf : ty.WF k)
    (images : ∀ id ∈ ty.vars, (valuation id).WF k) : (ty.realize valuation).WF k := by
  rw [Ty.realize]
  exact ModelsLib.Ty.scoped_bind wf
    (fun id hid => (images id (mem_vars_of_mem_typeVars hid)).tyOf)
    (fun id hid => (images id (mem_vars_of_mem_effectVars hid)).effOf)

theorem Eff.realize_wf {effect : InfEff} {valuation : Valuation} (wf : effect.WF k)
    (images : ∀ id ∈ effect.vars, (valuation id).WF k) :
    (effect.realize valuation).WF k := by
  rw [Eff.realize]
  exact ModelsLib.Ty.Eff.scoped_bind wf
    (fun id hid => (images id (Eff.mem_vars_of_mem_typeVars hid)).tyOf)
    (fun id hid => (images id (Eff.mem_vars_of_mem_effectVars hid)).effOf)

theorem MStore.Models.realize_apply {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (ty : InfTy) :
    (store.apply ty).realize valuation = ty.realize valuation := by
  rw [Ty.realize, MStore.apply, MStore.subst, Ty.bind, ModelsLib.Ty.subst_subst]
  refine ModelsLib.Ty.subst_ext (fun i => ?_) (fun l => ?_) (fun v _ => ?_)
    (fun i => ?_) (fun l => ?_) (fun v _ => ?_)
  · rfl
  · rfl
  · show ((store.lookup v).getD (.var v)).subst
      (Ty.Subst.ofVars valuation.ty valuation.eff) = valuation.ty v
    cases h : store.lookup v with
    | none => rfl
    | some sol =>
        have heq : valuation.ty v = sol.realize valuation :=
          congrArg SSolution.tyOf (models.equation v sol h)
        exact heq.symm
  · rfl
  · rfl
  · show ((store.lookupEff v).getD (.var v)).subst
      (Ty.Subst.ofVars valuation.ty valuation.eff) = valuation.eff v
    cases h : store.lookupEff v with
    | none => rfl
    | some e =>
        have heq : valuation.eff v = e.realize valuation :=
          congrArg SSolution.effOf (models.equationEff v e h)
        exact heq.symm

theorem MStore.Models.realize_applyEff {store : MStore} {valuation : Valuation}
    (models : store.Models valuation) (effect : InfEff) :
    (store.applyEff effect).realize valuation = effect.realize valuation := by
  rw [Eff.realize, MStore.applyEff, MStore.subst, Eff.bind, ModelsLib.Ty.Eff.subst_subst]
  refine ModelsLib.Ty.Eff.subst_ext (fun i => ?_) (fun l => ?_) (fun v _ => ?_)
    (fun i => ?_) (fun l => ?_) (fun v _ => ?_)
  · rfl
  · rfl
  · show ((store.lookup v).getD (.var v)).subst
      (Ty.Subst.ofVars valuation.ty valuation.eff) = valuation.ty v
    cases h : store.lookup v with
    | none => rfl
    | some sol =>
        have heq : valuation.ty v = sol.realize valuation :=
          congrArg SSolution.tyOf (models.equation v sol h)
        exact heq.symm
  · rfl
  · rfl
  · show ((store.lookupEff v).getD (.var v)).subst
      (Ty.Subst.ofVars valuation.ty valuation.eff) = valuation.eff v
    cases h : store.lookupEff v with
    | none => rfl
    | some e =>
        have heq : valuation.eff v = e.realize valuation :=
          congrArg SSolution.effOf (models.equationEff v e h)
        exact heq.symm

/-- A metavariable of a resolved type comes from one of the original
metavariables, either unchanged (unsolved) or through its solution. -/
private theorem exists_of_mem_vars_apply {store : MStore} {ty : InfTy} {id : Nat}
    (h : id ∈ (store.apply ty).vars) :
    (∃ v ∈ ty.typeVars,
        (store.lookup v = none ∧ id = v) ∨
          ∃ sol, store.lookup v = some sol ∧ id ∈ sol.vars) ∨
    (∃ v ∈ ty.effectVars,
        (store.lookupEff v = none ∧ id = v) ∨
          ∃ e, store.lookupEff v = some e ∧ id ∈ e.vars) := by
  have h' : id ∈ (ty.bind (fun v => (store.lookup v).getD (.var v))
      (fun v => (store.lookupEff v).getD (.var v))).vars := h
  rw [ModelsLib.Ty.mem_vars_bind] at h'
  rcases h' with ⟨v, hv, hidv⟩ | ⟨v, hv, hidv⟩
  · refine Or.inl ⟨v, hv, ?_⟩
    cases hlookup : store.lookup v with
    | none => exact Or.inl ⟨rfl, by simpa [hlookup, Ty.vars] using hidv⟩
    | some sol => exact Or.inr ⟨sol, rfl, by simpa [hlookup] using hidv⟩
  · refine Or.inr ⟨v, hv, ?_⟩
    cases hlookup : store.lookupEff v with
    | none => exact Or.inl ⟨rfl, by simpa [hlookup, Eff.vars] using hidv⟩
    | some e => exact Or.inr ⟨e, rfl, by simpa [hlookup] using hidv⟩

private theorem exists_of_mem_typeVars_apply {store : MStore} {ty : InfTy} {id : Nat}
    (h : id ∈ (store.apply ty).typeVars) :
    (∃ v ∈ ty.typeVars,
        (store.lookup v = none ∧ id = v) ∨
          ∃ sol, store.lookup v = some sol ∧ id ∈ sol.typeVars) ∨
    (∃ v ∈ ty.effectVars, ∃ e, store.lookupEff v = some e ∧ id ∈ e.typeVars) := by
  have h' : id ∈ (ty.bind (fun v => (store.lookup v).getD (.var v))
      (fun v => (store.lookupEff v).getD (.var v))).typeVars := h
  rw [ModelsLib.Ty.mem_typeVars_bind] at h'
  rcases h' with ⟨v, hv, hidv⟩ | ⟨v, hv, hidv⟩
  · refine Or.inl ⟨v, hv, ?_⟩
    cases hlookup : store.lookup v with
    | none => exact Or.inl ⟨rfl, by simpa [hlookup, Ty.typeVars] using hidv⟩
    | some sol => exact Or.inr ⟨sol, rfl, by simpa [hlookup] using hidv⟩
  · refine Or.inr ⟨v, hv, ?_⟩
    cases hlookup : store.lookupEff v with
    | none => exact absurd hidv (by simp [hlookup, Eff.typeVars])
    | some e => exact ⟨e, rfl, by simpa [hlookup] using hidv⟩

private theorem exists_of_mem_effectVars_apply {store : MStore} {ty : InfTy} {id : Nat}
    (h : id ∈ (store.apply ty).effectVars) :
    (∃ v ∈ ty.typeVars, ∃ sol, store.lookup v = some sol ∧ id ∈ sol.effectVars) ∨
    (∃ v ∈ ty.effectVars,
        (store.lookupEff v = none ∧ id = v) ∨
          ∃ e, store.lookupEff v = some e ∧ id ∈ e.effectVars) := by
  have h' : id ∈ (ty.bind (fun v => (store.lookup v).getD (.var v))
      (fun v => (store.lookupEff v).getD (.var v))).effectVars := h
  rw [ModelsLib.Ty.mem_effectVars_bind] at h'
  rcases h' with ⟨v, hv, hidv⟩ | ⟨v, hv, hidv⟩
  · refine Or.inl ⟨v, hv, ?_⟩
    cases hlookup : store.lookup v with
    | none => exact absurd hidv (by simp [hlookup, Ty.effectVars])
    | some sol => exact ⟨sol, rfl, by simpa [hlookup] using hidv⟩
  · refine Or.inr ⟨v, hv, ?_⟩
    cases hlookup : store.lookupEff v with
    | none => exact Or.inl ⟨rfl, by simpa [hlookup, Eff.effectVars] using hidv⟩
    | some e => exact Or.inr ⟨e, rfl, by simpa [hlookup] using hidv⟩

/-- Resolving keeps a type's scope and level, and leaves only unsolved,
allocated metavariables. -/
theorem MStore.apply_wf {store : MStore} {ty : InfTy} (safe : store.Safe) (wf : ty.WF k)
    (levels : ty.LevelBounded store k) :
    (store.apply ty).WF k ∧ (store.apply ty).LevelBounded store k := by
  constructor
  · rw [MStore.apply, MStore.subst, ← Ty.bind]
    apply ModelsLib.Ty.scoped_bind wf
    · intro v hv
      cases h : store.lookup v with
      | none => exact trivial
      | some sol =>
          obtain ⟨entry, hget, hsol⟩ := MStore.lookup_some_getElem? h
          have hle : entry.level ≤ k := by
            rw [← MStore.levelOf_eq_of_getElem? hget]
            exact levels v (mem_vars_of_mem_typeVars hv)
          exact ModelsLib.Ty.Scoped.mono (safe.leveled v entry (.type sol) hget hsol).1 hle
            (Nat.zero_le 0) (Nat.zero_le 0)
    · intro v hv
      cases h : store.lookupEff v with
      | none => exact trivial
      | some e =>
          obtain ⟨entry, hget, hsol⟩ := MStore.lookupEff_some_getElem? h
          have hle : entry.level ≤ k := by
            rw [← MStore.levelOf_eq_of_getElem? hget]
            exact levels v (mem_vars_of_mem_effectVars hv)
          exact ModelsLib.Ty.Eff.Scoped.mono (safe.leveled v entry (.effect e) hget hsol).1 hle
            (Nat.zero_le 0) (Nat.zero_le 0)
  · intro id hid
    rcases exists_of_mem_vars_apply hid with ⟨v, hv, hcase⟩ | ⟨v₂, hv₂, hcase⟩
    · rcases hcase with ⟨hlookup, hidEq⟩ | ⟨sol, hlookup, hidv⟩
      · rw [hidEq]
        exact levels v (mem_vars_of_mem_typeVars hv)
      · obtain ⟨entry, hget, hsol⟩ := MStore.lookup_some_getElem? hlookup
        have hle : entry.level ≤ k := by
          rw [← MStore.levelOf_eq_of_getElem? hget]
          exact levels v (mem_vars_of_mem_typeVars hv)
        exact le_trans ((safe.leveled v entry (.type sol) hget hsol).2 id hidv) hle
    · rcases hcase with ⟨hlookup, hidEq⟩ | ⟨e, hlookup, hidv⟩
      · rw [hidEq]
        exact levels v₂ (mem_vars_of_mem_effectVars hv₂)
      · obtain ⟨entry, hget, hsol⟩ := MStore.lookupEff_some_getElem? hlookup
        have hle : entry.level ≤ k := by
          rw [← MStore.levelOf_eq_of_getElem? hget]
          exact levels v₂ (mem_vars_of_mem_effectVars hv₂)
        exact le_trans ((safe.leveled v₂ entry (.effect e) hget hsol).2 id hidv) hle

theorem MStore.apply_allocated {store : MStore} {ty : InfTy} (safe : store.Safe)
    (allocated : ty.Allocated store) : (store.apply ty).Allocated store := by
  intro id hid
  rcases exists_of_mem_vars_apply hid with ⟨v, hv, hcase⟩ | ⟨v₂, hv₂, hcase⟩
  · rcases hcase with ⟨_, hidEq⟩ | ⟨sol, hlookup, hidv⟩
    · rw [hidEq]
      exact allocated v (mem_vars_of_mem_typeVars hv)
    · exact safe.allocated v sol hlookup id hidv
  · rcases hcase with ⟨_, hidEq⟩ | ⟨e, hlookup, hidv⟩
    · rw [hidEq]
      exact allocated v₂ (mem_vars_of_mem_effectVars hv₂)
    · exact safe.allocatedEff v₂ e hlookup id hidv

/-- Resolving leaves only unsolved metavariables: type positions are unsolved
as types, effect positions as effects. -/
theorem MStore.apply_vars_unsolved {store : MStore} {ty : InfTy} (safe : store.Safe) :
    (∀ id ∈ (store.apply ty).typeVars, store.lookup id = none) ∧
      (∀ id ∈ (store.apply ty).effectVars, store.lookupEff id = none) := by
  constructor
  · intro id hid
    rcases exists_of_mem_typeVars_apply hid with ⟨v, _, hcase⟩ | ⟨v₂, _, e, hlookup, hidv⟩
    · rcases hcase with ⟨hlookup, hidEq⟩ | ⟨sol, hlookup, hidv⟩
      · rw [hidEq]
        exact hlookup
      · exact (safe.normalized v sol hlookup).1 id hidv
    · exact (safe.normalizedEff v₂ e hlookup).1 id hidv
  · intro id hid
    rcases exists_of_mem_effectVars_apply hid with ⟨v, _, sol, hlookup, hidv⟩ | ⟨v₂, _, hcase⟩
    · exact (safe.normalized v sol hlookup).2 id hidv
    · rcases hcase with ⟨hlookup, hidEq⟩ | ⟨e, hlookup, hidv⟩
      · rw [hidEq]
        exact hlookup
      · exact (safe.normalizedEff v₂ e hlookup).2 id hidv

/-- A metavariable's image is well-formed at its level. -/
theorem MStore.Models.image_wf {store : MStore} {id : Nat} {valuation : Valuation}
    (models : store.Models valuation) (allocated : id < store.length) :
    (valuation id).WF (store.levelOf id) := by
  obtain ⟨entry, hget⟩ := MStore.getElem?_of_lt allocated
  have hlevel := MStore.levelOf_eq_of_getElem? hget
  rw [hlevel]
  exact models.wf id entry hget

/-- Models only see allocated metavariables. -/
theorem MStore.Models.congr {store : MStore} {first second : Valuation} (safe : store.Safe)
    (models : store.Models first) (agree : Agree store.length first second) :
    store.Models second := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id entry hget
    rw [← agree id (MStore.lt_of_getElem? hget)]
    exact models.wf id entry hget
  · intro id entry hget hsol
    rw [← agree id (MStore.lt_of_getElem? hget)]
    exact models.sorted id entry hget hsol
  · intro id ty lookup
    rw [← agree id (MStore.lt_of_lookup_some lookup), models.equation id ty lookup]
    exact congrArg SSolution.type
      (Ty.realize_congr (fun m hm => safe.allocated id ty lookup m hm) agree)
  · intro id effect lookup
    rw [← agree id (MStore.lt_of_lookupEff_some lookup), models.equationEff id effect lookup]
    exact congrArg SSolution.effect
      (Eff.realize_congr (fun m hm => safe.allocatedEff id effect lookup m hm) agree)

/-- Appending unsolved metavariables at `level` adds exactly their
well-formedness and sort constraints. (Covers `fresh`, `freshMany` and
`allocate`.) -/
theorem MStore.models_append_unsolved {store : MStore} {valuation : Valuation}
    {sort : MSort} :
    (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry)).Models valuation ↔
      store.Models valuation ∧
        ∀ i < count,
          (valuation (store.length + i)).WF level ∧
            (valuation (store.length + i)).HasSort sort := by
  constructor
  · intro models
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro id entry hget
      exact models.wf id entry
        (by rwa [MStore.getElem?_append_replicate, if_pos (MStore.lt_of_getElem? hget)])
    · intro id entry hget hsol
      exact models.sorted id entry
        (by rwa [MStore.getElem?_append_replicate, if_pos (MStore.lt_of_getElem? hget)]) hsol
    · intro id ty lookup
      exact models.equation id ty
        (by rwa [MStore.lookup_append_replicate, if_pos (MStore.lt_of_lookup_some lookup)])
    · intro id effect lookup
      exact models.equationEff id effect
        (by rwa [MStore.lookupEff_append_replicate, if_pos (MStore.lt_of_lookupEff_some lookup)])
    · intro i hi
      have hget : (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry))[store.length + i]? =
          some (⟨sort, level, none⟩ : MEntry) := by
        rw [List.getElem?_append_right (by omega), List.getElem?_replicate, if_pos (by omega)]
      exact ⟨models.wf (store.length + i) _ hget, models.sorted (store.length + i) _ hget rfl⟩
  · intro ⟨models, fresh⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro id entry hget
      by_cases hlt : id < store.length
      · have hstore : store[id]? = some entry := by
          rwa [MStore.getElem?_append_replicate, if_pos hlt] at hget
        exact models.wf id entry hstore
      · have hidx : id - store.length < count := by
          by_contra hcount
          rw [MStore.getElem?_append_replicate, if_neg hlt, if_neg hcount] at hget
          simp at hget
        have hsample : (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry))[id]? =
            some (⟨sort, level, none⟩ : MEntry) := by
          rw [MStore.getElem?_append_replicate, if_neg hlt, if_pos hidx]
        rw [hsample] at hget
        cases hget
        have hidEq : id = store.length + (id - store.length) := by omega
        rw [hidEq]
        exact (fresh (id - store.length) hidx).1
    · intro id entry hget hsol
      by_cases hlt : id < store.length
      · have hstore : store[id]? = some entry := by
          rwa [MStore.getElem?_append_replicate, if_pos hlt] at hget
        exact models.sorted id entry hstore hsol
      · have hidx : id - store.length < count := by
          by_contra hcount
          rw [MStore.getElem?_append_replicate, if_neg hlt, if_neg hcount] at hget
          simp at hget
        have hsample : (store ++ List.replicate count (⟨sort, level, none⟩ : MEntry))[id]? =
            some (⟨sort, level, none⟩ : MEntry) := by
          rw [MStore.getElem?_append_replicate, if_neg hlt, if_pos hidx]
        rw [hsample] at hget
        cases hget
        have hidEq : id = store.length + (id - store.length) := by omega
        rw [hidEq]
        exact (fresh (id - store.length) hidx).2
    · intro id ty lookup
      have hlt : id < store.length := by
        by_contra hlt
        rw [MStore.lookup_append_replicate, if_neg hlt] at lookup
        simp at lookup
      have hstore : store.lookup id = some ty := by
        rwa [MStore.lookup_append_replicate, if_pos hlt] at lookup
      exact models.equation id ty hstore
    · intro id effect lookup
      have hlt : id < store.length := by
        by_contra hlt
        rw [MStore.lookupEff_append_replicate, if_neg hlt] at lookup
        simp at lookup
      have hstore : store.lookupEff id = some effect := by
        rwa [MStore.lookupEff_append_replicate, if_pos hlt] at lookup
      exact models.equationEff id effect hstore

/-- Every safe store has a model: map each unsolved metavariable to a default
value of its sort. -/
theorem MStore.has_model {store : MStore} (safe : store.Safe) :
    ∃ valuation, store.Models valuation := by
  let dty : SemTy := .prim .unit
  let deff : SemEff := .pure
  let valuation : Valuation := fun id =>
    match store[id]? with
    | some entry =>
        match entry.solution with
        | some (.type sol) => .type (sol.bind (fun _ => dty) (fun _ => deff))
        | some (.effect e) => .effect (e.bind (fun _ => dty) (fun _ => deff))
        | none =>
            match entry.sort with
            | .type => .type dty
            | .effect => .effect deff
    | none => .type dty
  have valTy : ∀ m, store.lookup m = none → (valuation m).tyOf = dty := by
    intro m hlookup
    simp only [valuation]
    cases hget : store[m]? with
    | none =>
        simp only [hget]
        rfl
    | some entry =>
        simp only [hget]
        cases hsol : entry.solution with
        | none =>
            simp only [hsol]
            cases hsort : entry.sort <;> simp only [hsort] <;> rfl
        | some sol =>
            cases sol with
            | type ty =>
                simp [MStore.lookup, hget, hsol] at hlookup
            | effect e =>
                simp only [hsol]
                rfl
  have valEff : ∀ m, store.lookupEff m = none → (valuation m).effOf = deff := by
    intro m hlookup
    simp only [valuation]
    cases hget : store[m]? with
    | none =>
        simp only [hget]
        rfl
    | some entry =>
        simp only [hget]
        cases hsol : entry.solution with
        | none =>
            simp only [hsol]
            cases hsort : entry.sort <;> simp only [hsort] <;> rfl
        | some sol =>
            cases sol with
            | type ty =>
                simp only [hsol]
                rfl
            | effect e =>
                simp [MStore.lookupEff, hget, hsol] at hlookup
  refine ⟨valuation, ?_, ?_, ?_, ?_⟩
  · intro id entry hget
    simp only [valuation, hget]
    cases hsol : entry.solution with
    | none =>
        simp only [hsol]
        cases hsort : entry.sort <;> exact trivial
    | some sol =>
        cases sol with
        | type ty =>
            have hlevel : ty.WF entry.level := (safe.leveled id entry (.type ty) hget hsol).1
            simp only [hsol]
            exact ModelsLib.Ty.scoped_bind (f := fun _ => dty) (g := fun _ => deff) hlevel
              (fun _ _ => trivial) (fun _ _ => trivial)
        | effect e =>
            have hlevel : e.WF entry.level := (safe.leveled id entry (.effect e) hget hsol).1
            simp only [hsol]
            exact ModelsLib.Ty.Eff.scoped_bind (f := fun _ => dty) (g := fun _ => deff) hlevel
              (fun _ _ => trivial) (fun _ _ => trivial)
  · intro id entry hget hnone
    simp only [valuation, hget, hnone]
    cases hsort : entry.sort <;> simp only [hsort] <;> exact ⟨_, rfl⟩
  · intro id ty lookup
    obtain ⟨entry, hget, hsol⟩ := MStore.lookup_some_getElem? lookup
    have hval : valuation id = .type (ty.bind (fun _ => dty) (fun _ => deff)) := by
      simp only [valuation, hget, hsol]
    rw [hval]
    congr 1
    symm
    apply ModelsLib.Ty.bind_congr
    · intro m hm
      exact valTy m ((safe.normalized id ty lookup).1 m hm)
    · intro m hm
      exact valEff m ((safe.normalized id ty lookup).2 m hm)
  · intro id effect lookup
    obtain ⟨entry, hget, hsol⟩ := MStore.lookupEff_some_getElem? lookup
    have hval : valuation id = .effect (effect.bind (fun _ => dty) (fun _ => deff)) := by
      simp only [valuation, hget, hsol]
    rw [hval]
    congr 1
    symm
    apply ModelsLib.Ty.Eff.bind_congr
    · intro m hm
      exact valTy m ((safe.normalizedEff id effect lookup).1 m hm)
    · intro m hm
      exact valEff m ((safe.normalizedEff id effect lookup).2 m hm)

/-- An unsolved type metavariable can be given any type well-formed at its
level; the other unsolved metavariables keep their values. -/
theorem MStore.Models.reassign {store : MStore} {id : Nat} {valuation : Valuation}
    (safe : store.Safe) (models : store.Models valuation) (unsolved : store.lookup id = none)
    (unsolvedEff : store.lookupEff id = none) (sort : store.sortOf id = some .type)
    (wf : ty.WF (store.levelOf id)) :
    ∃ updated, store.Models updated ∧ updated id = .type ty ∧
      ∀ other, store.lookup other = none → store.lookupEff other = none → other ≠ id →
        updated other = valuation other := by
  let base : Valuation := fun other => if other = id then .type ty else valuation other
  let updated : Valuation := fun other =>
    match store.lookup other with
    | some solution => .type (solution.realize base)
    | none =>
        match store.lookupEff other with
        | some e => .effect (e.realize base)
        | none => base other
  have baseNe : ∀ other, other ≠ id → base other = valuation other := by
    intro other hne
    dsimp only [base]
    rw [if_neg hne]
  have baseId : base id = .type ty := by
    dsimp only [base]
    rw [if_pos rfl]
  have updatedId : updated id = .type ty := by
    dsimp only [updated]
    rw [unsolved, unsolvedEff]
    exact baseId
  have updEq : ∀ other, store.lookup other = none → store.lookupEff other = none →
      updated other = base other := by
    intro other hlookup hlookupEff
    simp only [updated, hlookup, hlookupEff]
  have updTy : ∀ other, store.lookup other = none → (updated other).tyOf = (base other).tyOf := by
    intro other hlookup
    simp only [updated, hlookup]
    cases hlookupEff : store.lookupEff other with
    | none => simp only [hlookupEff]
    | some e =>
        have hne : other ≠ id := by
          intro h
          rw [h] at hlookupEff
          rw [unsolvedEff] at hlookupEff
          simp at hlookupEff
        have heq := models.equationEff other e hlookupEff
        have hbase : (base other).tyOf = (SSolution.effect (e.realize valuation)).tyOf := by
          rw [baseNe other hne, heq]
        rw [hbase]
        rfl
  have updEff : ∀ other, store.lookupEff other = none → (updated other).effOf = (base other).effOf := by
    intro other hlookupEff
    simp only [updated]
    cases hlookup : store.lookup other with
    | none => simp only [hlookup, hlookupEff]
    | some sol =>
        simp only [hlookup]
        have hne : other ≠ id := by
          intro h
          rw [h] at hlookup
          rw [unsolved] at hlookup
          simp at hlookup
        have heq := models.equation other sol hlookup
        have hbase : (base other).effOf = (SSolution.type (sol.realize valuation)).effOf := by
          rw [baseNe other hne, heq]
        rw [hbase]
        rfl
  refine ⟨updated, ?_, updatedId, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro m entry hget
      cases hsol : entry.solution with
      | none =>
          have hlookup : store.lookup m = none :=
            MStore.lookup_eq_none_of_getElem?_solution_none hget hsol
          have hlookupEff : store.lookupEff m = none :=
            MStore.lookupEff_eq_none_of_getElem?_solution_none hget hsol
          rw [updEq m hlookup hlookupEff]
          by_cases hm : m = id
          · subst hm
            rw [baseId]
            have hlevel := MStore.levelOf_eq_of_getElem? hget
            rw [← hlevel]
            exact wf
          · rw [baseNe m hm]
            exact models.wf m entry hget
      | some sol =>
          cases sol with
          | type solved =>
              have lookupSome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
              have hlevel := (safe.leveled m entry (.type solved) hget hsol)
              have hupdated : updated m = .type (solved.realize base) := by
                dsimp only [updated]
                rw [lookupSome]
              rw [hupdated]
              refine Ty.realize_wf hlevel.1 ?_
              intro u hu
              by_cases huId : u = id
              · subst huId
                rw [baseId]
                exact SSolution.WF.mono wf (hlevel.2 u hu)
              · rw [baseNe u huId]
                exact SSolution.WF.mono
                  (models.image_wf (safe.allocated m solved lookupSome u hu)) (hlevel.2 u hu)
          | effect e =>
              have lookupSome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
              have hlevel := (safe.leveled m entry (.effect e) hget hsol)
              have hupdated : updated m = .effect (e.realize base) := by
                simp only [updated,
                  MStore.lookup_eq_none_of_getElem?_solution_effect hget hsol, lookupSome]
              rw [hupdated]
              refine Eff.realize_wf hlevel.1 ?_
              intro u hu
              by_cases huId : u = id
              · subst huId
                rw [baseId]
                exact SSolution.WF.mono wf (hlevel.2 u hu)
              · rw [baseNe u huId]
                exact SSolution.WF.mono
                  (models.image_wf (safe.allocatedEff m e lookupSome u hu)) (hlevel.2 u hu)
    · intro m entry hget hnone
      have hlookup : store.lookup m = none :=
        MStore.lookup_eq_none_of_getElem?_solution_none hget hnone
      have hlookupEff : store.lookupEff m = none :=
        MStore.lookupEff_eq_none_of_getElem?_solution_none hget hnone
      rw [updEq m hlookup hlookupEff]
      by_cases hm : m = id
      · subst hm
        rw [baseId]
        have hsort : entry.sort = .type := by
          have h := sort
          dsimp only [MStore.sortOf] at h
          rw [hget] at h
          simpa using h
        rw [hsort]
        exact ⟨ty, rfl⟩
      · rw [baseNe m hm]
        exact models.sorted m entry hget hnone
    · intro m solved lookupSome
      have hupdated : updated m = .type (solved.realize base) := by
        dsimp only [updated]
        rw [lookupSome]
      have hreal : solved.realize base = solved.realize updated := by
        rw [Ty.realize, Ty.realize]
        apply ModelsLib.Ty.bind_congr
        · intro u hu
          exact (updTy u ((safe.normalized m solved lookupSome).1 u hu)).symm
        · intro u hu
          exact (updEff u ((safe.normalized m solved lookupSome).2 u hu)).symm
      rw [hupdated, hreal]
    · intro m effect lookupSome
      obtain ⟨entry, hget, hsol⟩ := MStore.lookupEff_some_getElem? lookupSome
      have hupdated : updated m = .effect (effect.realize base) := by
        simp only [updated,
          MStore.lookup_eq_none_of_getElem?_solution_effect hget hsol, lookupSome]
      have hreal : effect.realize base = effect.realize updated := by
        rw [Eff.realize, Eff.realize]
        apply ModelsLib.Ty.Eff.bind_congr
        · intro u hu
          exact (updTy u ((safe.normalizedEff m effect lookupSome).1 u hu)).symm
        · intro u hu
          exact (updEff u ((safe.normalizedEff m effect lookupSome).2 u hu)).symm
      rw [hupdated, hreal]
  · intro other hlookup hlookupEff hne
    rw [updEq other hlookup hlookupEff, baseNe other hne]

/-- An unsolved type metavariable can always be given a different type. (One
of `Unit` and `Unit -> Unit` differs from its current value.) -/
theorem MStore.Models.exists_different {store : MStore} {id : Nat} {valuation : Valuation}
    (safe : store.Safe) (models : store.Models valuation) (unsolved : store.lookup id = none)
    (unsolvedEff : store.lookupEff id = none) (sort : store.sortOf id = some .type) :
    ∃ updated, store.Models updated ∧ updated id ≠ valuation id ∧
      ∀ other, store.lookup other = none → store.lookupEff other = none → other ≠ id →
        updated other = valuation other := by
  let oldTy : SemTy := (valuation id).tyOf
  let newTy : SemTy :=
    if oldTy = .prim .unit then .arrow (.prim .unit) .borrow .pure (.prim .unit) else .prim .unit
  have hwf : newTy.WF (store.levelOf id) := by
    dsimp only [newTy]
    split
    · exact ⟨trivial, trivial, trivial⟩
    · exact trivial
  obtain ⟨updated, hmodels, hid, hagree⟩ :=
    MStore.Models.reassign (ty := newTy) safe models unsolved unsolvedEff sort hwf
  have hvalSort : ∃ oldty, valuation id = .type oldty := by
    obtain ⟨entry, hget⟩ := MStore.getElem?_of_lt (MStore.lt_of_sortOf sort)
    have hsolNone : entry.solution = none := by
      cases hsol : entry.solution with
      | none => rfl
      | some sol =>
          cases sol with
          | type ty =>
              have hsome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
              rw [unsolved] at hsome
              simp at hsome
          | effect e =>
              have hsome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
              rw [unsolvedEff] at hsome
              simp at hsome
    have hsorted := models.sorted id entry hget hsolNone
    have hs : entry.sort = .type := by
      have h := sort
      dsimp only [MStore.sortOf] at h
      rw [hget] at h
      simpa using h
    rw [hs] at hsorted
    exact hsorted
  obtain ⟨oldty, hold⟩ := hvalSort
  have holdTy : oldTy = oldty := by
    dsimp only [oldTy]
    rw [hold]
    rfl
  have hnew : newTy ≠ oldTy := by
    dsimp only [newTy]
    by_cases h : oldTy = .prim .unit
    · rw [if_pos h]
      intro heq
      rw [h] at heq
      exact absurd heq (by simp)
    · rw [if_neg h]
      intro heq
      exact h heq.symm
  refine ⟨updated, hmodels, ?_, hagree⟩
  intro heq
  apply hnew
  rw [holdTy]
  rw [hid] at heq
  rw [hold] at heq
  exact SSolution.type.inj heq

/-- Agreement on the type value of an allocated metavariable that is not
solved as a type. -/
private theorem tyProjection_agree {store : MStore} {first second : Valuation} {level : Nat}
    (firstModels : store.Models first) (secondModels : store.Models second)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.levelOf m ≤ level → first m = second m)
    {m : Nat} (halloc : m < store.length) (hmLevel : store.levelOf m ≤ level)
    (hlookup : store.lookup m = none) : first.ty m = second.ty m := by
  obtain ⟨entry, hget⟩ := MStore.getElem?_of_lt halloc
  cases hsol : entry.solution with
  | none =>
      have hlookupEff : store.lookupEff m = none :=
        MStore.lookupEff_eq_none_of_getElem?_solution_none hget hsol
      exact congrArg SSolution.tyOf (agree m halloc hlookup hlookupEff hmLevel)
  | some sol =>
      cases sol with
      | type ty =>
          have hsome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
          rw [hlookup] at hsome
          simp at hsome
      | effect e =>
          have hlookupEff := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
          have hfirst := congrArg SSolution.tyOf
            (firstModels.equationEff m e hlookupEff)
          have hsecond := congrArg SSolution.tyOf
            (secondModels.equationEff m e hlookupEff)
          change (first m).tyOf = (second m).tyOf
          rw [hfirst, hsecond]
          rfl

/-- Agreement on the effect value of an allocated metavariable that is not
solved as an effect. -/
private theorem effProjection_agree {store : MStore} {first second : Valuation} {level : Nat}
    (firstModels : store.Models first) (secondModels : store.Models second)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.levelOf m ≤ level → first m = second m)
    {m : Nat} (halloc : m < store.length) (hmLevel : store.levelOf m ≤ level)
    (hlookup : store.lookupEff m = none) : first.eff m = second.eff m := by
  obtain ⟨entry, hget⟩ := MStore.getElem?_of_lt halloc
  cases hsol : entry.solution with
  | none =>
      have hlookupTy : store.lookup m = none :=
        MStore.lookup_eq_none_of_getElem?_solution_none hget hsol
      exact congrArg SSolution.effOf (agree m halloc hlookupTy hlookup hmLevel)
  | some sol =>
      cases sol with
      | effect e =>
          have hsome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
          rw [hlookup] at hsome
          simp at hsome
      | type ty =>
          have hlookupTy := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
          have hfirst := congrArg SSolution.effOf
            (firstModels.equation m ty hlookupTy)
          have hsecond := congrArg SSolution.effOf
            (secondModels.equation m ty hlookupTy)
          change (first m).effOf = (second m).effOf
          rw [hfirst, hsecond]
          rfl

/-- Two models agree on a type solution once they agree on the unsolved
metavariables at or below `level`. -/
private theorem realize_solution_eq {store : MStore} {first second : Valuation}
    (safe : store.Safe) (firstModels : store.Models first) (secondModels : store.Models second)
    {id : Nat} {entry : MEntry} {solved : InfTy} {level : Nat}
    (hget : store[id]? = some entry) (hsol : entry.solution = some (.type solved))
    (hlevel : store.levelOf id ≤ level)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.levelOf m ≤ level → first m = second m) :
    solved.realize first = solved.realize second := by
  have lookupSome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
  have hlevel' : store.levelOf id ≤ level := hlevel
  rw [MStore.levelOf_eq_of_getElem? hget] at hlevel'
  rw [Ty.realize, Ty.realize]
  apply ModelsLib.Ty.bind_congr
  · intro m hm
    exact tyProjection_agree firstModels secondModels agree
      (safe.allocated id solved lookupSome m (mem_vars_of_mem_typeVars hm))
      (le_trans ((safe.leveled id entry (.type solved) hget hsol).2 m
        (mem_vars_of_mem_typeVars hm)) hlevel')
      ((safe.normalized id solved lookupSome).1 m hm)
  · intro m hm
    exact effProjection_agree firstModels secondModels agree
      (safe.allocated id solved lookupSome m (mem_vars_of_mem_effectVars hm))
      (le_trans ((safe.leveled id entry (.type solved) hget hsol).2 m
        (mem_vars_of_mem_effectVars hm)) hlevel')
      ((safe.normalized id solved lookupSome).2 m hm)

/-- Two models agree on an effect solution once they agree on the unsolved
metavariables at or below `level`. -/
private theorem realize_solution_eqEff {store : MStore} {first second : Valuation}
    (safe : store.Safe) (firstModels : store.Models first) (secondModels : store.Models second)
    {id : Nat} {entry : MEntry} {solved : InfEff} {level : Nat}
    (hget : store[id]? = some entry) (hsol : entry.solution = some (.effect solved))
    (hlevel : store.levelOf id ≤ level)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.levelOf m ≤ level → first m = second m) :
    solved.realize first = solved.realize second := by
  have lookupSome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
  have hlevel' : store.levelOf id ≤ level := hlevel
  rw [MStore.levelOf_eq_of_getElem? hget] at hlevel'
  rw [Eff.realize, Eff.realize]
  apply ModelsLib.Ty.Eff.bind_congr
  · intro m hm
    exact tyProjection_agree firstModels secondModels agree
      (safe.allocatedEff id solved lookupSome m (Eff.mem_vars_of_mem_typeVars hm))
      (le_trans ((safe.leveled id entry (.effect solved) hget hsol).2 m
        (Eff.mem_vars_of_mem_typeVars hm)) hlevel')
      ((safe.normalizedEff id solved lookupSome).1 m hm)
  · intro m hm
    exact effProjection_agree firstModels secondModels agree
      (safe.allocatedEff id solved lookupSome m (Eff.mem_vars_of_mem_effectVars hm))
      (le_trans ((safe.leveled id entry (.effect solved) hget hsol).2 m
        (Eff.mem_vars_of_mem_effectVars hm)) hlevel')
      ((safe.normalizedEff id solved lookupSome).2 m hm)

/-- Models agree at a metavariable whose solution lives at or below `level`,
given agreement on the unsolved metavariables there. -/
private theorem agree_of_lookup {store : MStore} {first second : Valuation}
    (safe : store.Safe) (firstModels : store.Models first) (secondModels : store.Models second)
    {id level : Nat} {entry : MEntry} (hget : store[id]? = some entry)
    (hlevel : store.levelOf id ≤ level)
    (agree : ∀ m, m < store.length → store.lookup m = none → store.lookupEff m = none →
      store.levelOf m ≤ level → first m = second m) :
    first id = second id := by
  cases hsol : entry.solution with
  | none =>
      exact agree id (MStore.lt_of_getElem? hget)
        (MStore.lookup_eq_none_of_getElem?_solution_none hget hsol)
        (MStore.lookupEff_eq_none_of_getElem?_solution_none hget hsol) hlevel
  | some sol =>
      cases sol with
      | type solved =>
          have lookupSome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
          have firstEq := firstModels.equation id solved lookupSome
          have secondEq := secondModels.equation id solved lookupSome
          have realizeEq := realize_solution_eq safe firstModels secondModels hget hsol hlevel agree
          rw [firstEq, secondEq, realizeEq]
      | effect solved =>
          have lookupSome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
          have firstEq := firstModels.equationEff id solved lookupSome
          have secondEq := secondModels.equationEff id solved lookupSome
          have realizeEq :=
            realize_solution_eqEff safe firstModels secondModels hget hsol hlevel agree
          rw [firstEq, secondEq, realizeEq]

/-- Anchored metavariables are determined by the older ones: models that
agree before `start` agree on every metavariable at or below `level`. -/
theorem MStore.Anchored.agree {store : MStore} {first second : Valuation} (safe : store.Safe)
    (anchored : store.Anchored start level)
    (firstModels : store.Models first) (secondModels : store.Models second)
    (agree : Agree start first second) :
    ∀ id < store.length, store.levelOf id ≤ level → first id = second id := by
  have unsolvedAgree : ∀ id, id < store.length → store.lookup id = none →
      store.lookupEff id = none → store.levelOf id ≤ level → first id = second id := by
    intro id hid hlookup hlookupEff hlevel
    by_cases below : id < start
    · exact agree id below
    · obtain ⟨entry, hget⟩ := MStore.getElem?_of_lt hid
      have hsolNone : entry.solution = none := by
        cases hsol : entry.solution with
        | none => rfl
        | some sol =>
            cases sol with
            | type ty =>
                have hsome := MStore.lookup_eq_some_of_getElem?_solution_some hget hsol
                rw [hlookup] at hsome
                simp at hsome
            | effect e =>
                have hsome := MStore.lookupEff_eq_some_of_getElem?_solution_some hget hsol
                rw [hlookupEff] at hsome
                simp at hsome
      have hsorted := firstModels.sorted id entry hget hsolNone
      have hsorted₂ := secondModels.sorted id entry hget hsolNone
      have hsortOf : store.sortOf id = some entry.sort := by
        dsimp only [MStore.sortOf]
        rw [hget]
        rfl
      cases hsort : entry.sort with
      | type =>
          have hsortOf' : store.sortOf id = some .type := by rw [hsortOf, hsort]
          rw [hsort] at hsorted hsorted₂
          obtain ⟨ty₁, hfirst⟩ := hsorted
          obtain ⟨ty₂, hsecond⟩ := hsorted₂
          rcases anchored.1 id (by omega) hid hlevel hlookup hsortOf' with
            ⟨outer, ty, outerLt, outerLookup, idMem⟩ |
            ⟨outer, e, outerLt, outerLookup, idMem⟩
          · have hproj : (first outer).tyOf = (second outer).tyOf :=
              congrArg SSolution.tyOf (agree outer outerLt)
            rw [firstModels.equation outer ty outerLookup,
              secondModels.equation outer ty outerLookup] at hproj
            have hprojId := (Ty.realize_eq_vars hproj).1 id idMem
            have hty : ty₁ = ty₂ := by
              change (first id).tyOf = (second id).tyOf at hprojId
              rw [hfirst, hsecond] at hprojId
              simpa [SSolution.tyOf] using hprojId
            rw [hfirst, hsecond, hty]
          · have hproj : (first outer).effOf = (second outer).effOf :=
              congrArg SSolution.effOf (agree outer outerLt)
            rw [firstModels.equationEff outer e outerLookup,
              secondModels.equationEff outer e outerLookup] at hproj
            have hprojId := (Eff.realize_eq_vars hproj).1 id idMem
            have hty : ty₁ = ty₂ := by
              change (first id).tyOf = (second id).tyOf at hprojId
              rw [hfirst, hsecond] at hprojId
              simpa [SSolution.tyOf] using hprojId
            rw [hfirst, hsecond, hty]
      | effect =>
          have hsortOf' : store.sortOf id = some .effect := by rw [hsortOf, hsort]
          rw [hsort] at hsorted hsorted₂
          obtain ⟨e₁, hfirst⟩ := hsorted
          obtain ⟨e₂, hsecond⟩ := hsorted₂
          obtain ⟨outer, htype | heff⟩ :=
            anchored.2 id (by omega) hid hlevel hlookupEff hsortOf'
          · obtain ⟨ty, outerLt, outerLookup, idMem⟩ := htype
            have hproj : (first outer).tyOf = (second outer).tyOf :=
              congrArg SSolution.tyOf (agree outer outerLt)
            rw [firstModels.equation outer ty outerLookup,
              secondModels.equation outer ty outerLookup] at hproj
            have hprojId := (Ty.realize_eq_vars hproj).2 id idMem
            have he : e₁ = e₂ := by
              change (first id).effOf = (second id).effOf at hprojId
              rw [hfirst, hsecond] at hprojId
              simpa [SSolution.effOf] using hprojId
            rw [hfirst, hsecond, he]
          · obtain ⟨e, outerLt, outerLookup, idMem⟩ := heff
            have hproj : (first outer).effOf = (second outer).effOf :=
              congrArg SSolution.effOf (agree outer outerLt)
            rw [firstModels.equationEff outer e outerLookup,
              secondModels.equationEff outer e outerLookup] at hproj
            have hprojId := (Eff.realize_eq_vars hproj).2 id idMem
            have he : e₁ = e₂ := by
              change (first id).effOf = (second id).effOf at hprojId
              rw [hfirst, hsecond] at hprojId
              simpa [SSolution.effOf] using hprojId
            rw [hfirst, hsecond, he]
  intro id hid hlevel
  cases hget : store[id]? with
  | none =>
      rw [List.getElem?_eq_none_iff] at hget
      omega
  | some entry => exact agree_of_lookup safe firstModels secondModels hget hlevel unsolvedAgree

/-- Models that agree on the unsolved metavariables at or below `level` agree
on every metavariable at or below `level`. -/
theorem MStore.Models.agree_below {store : MStore} {first second : Valuation} (safe : store.Safe)
    (firstModels : store.Models first) (secondModels : store.Models second)
    (agree : ∀ id, store.lookup id = none → store.lookupEff id = none →
      store.levelOf id ≤ level → first id = second id) :
    ∀ id, store.levelOf id ≤ level → first id = second id := by
  intro id hlevel
  cases hget : store[id]? with
  | none =>
      have hlookup : store.lookup id = none := by simp [MStore.lookup, hget]
      have hlookupEff : store.lookupEff id = none := by simp [MStore.lookupEff, hget]
      exact agree id hlookup hlookupEff hlevel
  | some entry =>
      exact agree_of_lookup safe firstModels secondModels hget hlevel
        (fun m _ hlookup hlookupEff hlevel => agree m hlookup hlookupEff hlevel)

end EPL
