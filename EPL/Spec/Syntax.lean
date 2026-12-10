import EPL.Syntax

set_option linter.unusedSimpArgs false

/-!
# The type-level library

Every variable-replacing operation is `Ty.subst`, so this file is short:
three laws of `subst` (`subst_subst`, `subst_congr`, `scoped_subst`), and the
facts about the derived operations that the rest of the development uses,
each provable from those laws plus `simp`/`omega` on the pointwise maps.

The laws of `subst` are proved by induction on the type. Types and effects are
mutually defined, so each law about types comes with its effect analogue
(`Eff.subst_subst`, ...), proved in the same `mutual` block. Most other lemmas
follow by rewriting with them (`Ty.bind`, `Ty.instantiate`, ... are all
`subst` by definition), a few by a fresh induction where that is shorter.

`Ty.vars` lists the flexible variables of a type in *both* positions (a type
variable of a version inside an effect counts). Where it matters which map
replaces a variable, the lemmas use `Ty.typeVars` and `Ty.effectVars`, which
split the variables by the position they occur in.

Substitution under a scheme's binders is not capture-avoiding (`bvar`s are
not shifted), so the lemmas that push a substitution through `instantiate`
ask the substituted images to be free of `bvar`s (`Scoped _ 0 0`). Images are
always semantic types well-formed at some depth, so this always holds.
-/

namespace EPL

namespace Eff

/-- `Ty.substRigids` on an effect. -/
def substRigids (f : Nat → Ty V) (g : Nat → Eff V) (effect : Eff V) : Eff V :=
  effect.subst (.rigids f g)

/-- `Ty.instantiate` on an effect. -/
def instantiate (args : List (Ty V)) (effects : List (Eff V)) (effect : Eff V) : Eff V :=
  effect.subst (.instantiate args effects)

/-- `Ty.closeRigids` on an effect. -/
def closeRigids (k n m : Nat) (effect : Eff V) : Eff V :=
  effect.substRigids (fun l => if k ≤ l ∧ l < k + n then .bvar (l - k) else .rigid l)
    (fun l => if k + n ≤ l ∧ l < k + n + m then .bvar (l - k - n) else .rigid l)

end Eff

mutual
/-- The flexible variables of a type that occur in type positions (including
the versions named inside effects). -/
def Ty.typeVars : Ty V → List V
  | .prim _ | .con _ | .bvar _ | .rigid _ => []
  | .arrow domain _ effect codomain =>
      domain.typeVars ++ effect.typeVars ++ codomain.typeVars
  | .app function argument => function.typeVars ++ argument.typeVars
  | .var v => [v]

/-- `Ty.typeVars` of an effect. -/
def Eff.typeVars : Eff V → List V
  | .pure | .bvar _ | .rigid _ | .var _ => []
  | .reads version => version.typeVars
end

mutual
/-- The flexible variables of a type that occur in effect positions. -/
def Ty.effectVars : Ty V → List V
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => []
  | .arrow domain _ effect codomain =>
      domain.effectVars ++ effect.effectVars ++ codomain.effectVars
  | .app function argument => function.effectVars ++ argument.effectVars

/-- `Ty.effectVars` of an effect. -/
def Eff.effectVars : Eff V → List V
  | .pure | .bvar _ | .rigid _ => []
  | .reads version => version.effectVars
  | .var v => [v]
end

mutual
/-- Block scoping: the form of a type obtained by opening a scheme at depth
`k`. Type rigid levels are below `k + n`; effect rigid levels are below `k`
or inside the effect block `[k + n, k + n + m)`. No bound variables. -/
def Ty.BlockScoped (k n m : Nat) : Ty V → Prop
  | .prim _ | .con _ | .var _ => True
  | .arrow domain _ effect codomain =>
      domain.BlockScoped k n m ∧ effect.BlockScoped k n m ∧ codomain.BlockScoped k n m
  | .app function argument =>
      function.BlockScoped k n m ∧ argument.BlockScoped k n m
  | .bvar _ => False
  | .rigid level => level < k + n

/-- `Ty.BlockScoped` on an effect. -/
def Eff.BlockScoped (k n m : Nat) : Eff V → Prop
  | .pure | .var _ => True
  | .reads version => version.BlockScoped k n m
  | .bvar _ => False
  | .rigid level => level < k ∨ (k + n ≤ level ∧ level < k + n + m)
end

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
theorem subst_subst (σ : Subst U V) (τ : Subst V W) (ty : Ty U) :
    (ty.subst σ).subst τ = ty.subst (σ.comp τ) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ | var _ => rfl
  | arrow domain mode effect codomain =>
      simp only [Ty.subst, subst_subst σ τ domain, Eff.subst_subst σ τ effect,
        subst_subst σ τ codomain]
  | app domain codomain =>
      simp only [Ty.subst, subst_subst σ τ domain, subst_subst σ τ codomain]

theorem Eff.subst_subst (σ : Subst U V) (τ : Subst V W) (effect : Eff U) :
    (effect.subst σ).subst τ = effect.subst (σ.comp τ) := by
  cases effect with
  | pure | bvar _ | rigid _ | var _ => rfl
  | reads version =>
      simp only [Eff.subst, subst_subst σ τ version]
end

mutual
theorem subst_id (ty : Ty V) : ty.subst Subst.id = ty := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ | var _ => rfl
  | arrow domain mode effect codomain =>
      simp only [Ty.subst, subst_id domain, Eff.subst_id effect, subst_id codomain]
  | app domain codomain =>
      simp only [Ty.subst, subst_id domain, subst_id codomain]

theorem Eff.subst_id (effect : Eff V) : effect.subst Subst.id = effect := by
  cases effect with
  | pure | bvar _ | rigid _ | var _ => rfl
  | reads version =>
      simp only [Eff.subst, subst_id version]
end

/- Substitutions that agree on the variables a type mentions agree on it. -/
mutual
-- (type law; its effect analogue follows)
theorem subst_congr {σ τ : Subst V W} {ty : Ty V} (inScope : ty.Scoped rigids binders effects)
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

theorem Eff.subst_congr {σ τ : Subst V W} {effect : Eff V} (inScope : effect.Scoped rigids binders effects)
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
theorem subst_ext {σ τ : Subst V W} {ty : Ty V}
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

theorem Eff.subst_ext {σ τ : Subst V W} {effect : Eff V}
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
theorem scoped_subst {σ : Subst V W} {ty : Ty V} (inScope : ty.Scoped rigids binders effects)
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

theorem Eff.scoped_subst {σ : Subst V W} {effect : Eff V} (inScope : effect.Scoped rigids binders effects)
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

mutual
theorem vars_lift (ty : SemTy) : (ty.lift : Ty V).vars = [] := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ => rfl
  | var v => exact Empty.elim v
  | arrow domain mode effect codomain =>
      change (domain.lift : Ty V).vars ++ (effect.lift : Eff V).vars ++
        (codomain.lift : Ty V).vars = []
      rw [vars_lift domain, Eff.vars_lift effect, vars_lift codomain]
      rfl
  | app domain codomain =>
      change (domain.lift : Ty V).vars ++ (codomain.lift : Ty V).vars = []
      rw [vars_lift domain, vars_lift codomain]
      rfl

theorem Eff.vars_lift (effect : SemEff) : (effect.lift : Eff V).vars = [] := by
  cases effect with
  | pure | bvar _ | rigid _ => rfl
  | var v => exact Empty.elim v
  | reads version =>
      change (version.lift : Ty V).vars = []
      exact vars_lift version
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
theorem scoped_lift {ty : SemTy} :
    (ty.lift : Ty V).Scoped rigids binders effects ↔ ty.Scoped rigids binders effects := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ => rfl
  | var v => exact Empty.elim v
  | arrow domain mode effect codomain =>
      change ((domain.lift : Ty V).Scoped rigids binders effects ∧
        (effect.lift : Eff V).Scoped rigids binders effects ∧
        (codomain.lift : Ty V).Scoped rigids binders effects) ↔
        (domain.Scoped rigids binders effects ∧ effect.Scoped rigids binders effects ∧
          codomain.Scoped rigids binders effects)
      exact and_congr (scoped_lift (ty := domain))
        (and_congr (Eff.scoped_lift (effect := effect)) (scoped_lift (ty := codomain)))
  | app domain codomain =>
      change ((domain.lift : Ty V).Scoped rigids binders effects ∧
        (codomain.lift : Ty V).Scoped rigids binders effects) ↔
        (domain.Scoped rigids binders effects ∧ codomain.Scoped rigids binders effects)
      exact and_congr (scoped_lift (ty := domain)) (scoped_lift (ty := codomain))

theorem Eff.scoped_lift {effect : SemEff} :
    (effect.lift : Eff V).Scoped rigids binders effects ↔ effect.Scoped rigids binders effects := by
  cases effect with
  | pure | bvar _ | rigid _ => rfl
  | var v => exact Empty.elim v
  | reads version =>
      change (version.lift : Ty V).Scoped rigids binders effects ↔
        version.Scoped rigids binders effects
      exact scoped_lift (ty := version)
end

mutual
private theorem lift_ground (sem : SemTy) : (sem.lift : Ty V).ground = some sem := by
  cases sem with
  | prim _ => rfl
  | con _ => rfl
  | bvar _ => rfl
  | rigid _ => rfl
  | var v => exact Empty.elim v
  | arrow d mode e c =>
      change ((d.lift : Ty V).ground >>= fun x =>
        ((e.lift : Eff V).ground >>= fun y =>
          ((c.lift : Ty V).ground >>= fun z =>
            some (Ty.arrow x mode y z)))) = some (Ty.arrow d mode e c)
      rw [lift_ground d, Eff.lift_ground e, lift_ground c]
      rfl
  | app fn arg =>
      change ((fn.lift : Ty V).ground >>= fun x =>
        ((arg.lift : Ty V).ground >>= fun y => some (Ty.app x y))) = some (Ty.app fn arg)
      rw [lift_ground fn, lift_ground arg]
      rfl

private theorem Eff.lift_ground (sem : SemEff) : (sem.lift : Eff V).ground = some sem := by
  cases sem with
  | pure => rfl
  | bvar _ => rfl
  | rigid _ => rfl
  | var v => exact Empty.elim v
  | reads version =>
      change ((version.lift : Ty V).ground >>= fun x => some (Eff.reads x)) =
        some (Eff.reads version)
      rw [lift_ground version]
      rfl
end

private theorem option_bind_some_eq_none {α β : Type} {o : Option α} {g : α → β} :
    (o >>= fun a => some (g a)) = none ↔ o = none := by
  cases o <;> simp

private theorem option_bind2_none {α β γ : Type} {o1 : Option α} {o2 : Option β}
    {g : α → β → γ} :
    (o1 >>= fun x => o2 >>= fun y => some (g x y)) = none ↔ o1 = none ∨ o2 = none := by
  cases o1 <;> cases o2 <;> simp

private theorem option_bind3_none {α β γ δ : Type} {o1 : Option α} {o2 : Option β}
    {o3 : Option γ} {g : α → β → γ → δ} :
    (o1 >>= fun x => o2 >>= fun y => o3 >>= fun z => some (g x y z)) = none ↔
      o1 = none ∨ o2 = none ∨ o3 = none := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp

mutual
private theorem ground_eq_some_aux (ty : Ty V) :
    ∀ sem : SemTy, ty.ground = some sem ↔ ty = sem.lift := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ =>
      intro sem
      exact ⟨fun h => by rw [← Option.some.inj h]; rfl,
        fun h => by rw [h]; exact lift_ground sem⟩
  | var _ =>
      intro sem
      constructor
      · intro h
        change none = some sem at h
        cases h
      · intro h; rw [h]; exact lift_ground sem
  | arrow d mode e c =>
      intro sem
      constructor
      · intro h
        simp only [Ty.ground] at h
        obtain ⟨ds, hd, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨es, he, h3⟩ := Option.bind_eq_some_iff.mp h2
        obtain ⟨cs, hc, h4⟩ := Option.bind_eq_some_iff.mp h3
        obtain rfl := Option.some.inj h4
        rw [(ground_eq_some_aux d ds).mp hd, (Eff.ground_eq_some_aux e es).mp he,
          (ground_eq_some_aux c cs).mp hc]
        rfl
      · intro h; rw [h]; exact lift_ground sem
  | app fn arg =>
      intro sem
      constructor
      · intro h
        simp only [Ty.ground] at h
        obtain ⟨ds, hd, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨cs, hc, h3⟩ := Option.bind_eq_some_iff.mp h2
        obtain rfl := Option.some.inj h3
        rw [(ground_eq_some_aux fn ds).mp hd, (ground_eq_some_aux arg cs).mp hc]
        rfl
      · intro h; rw [h]; exact lift_ground sem

private theorem Eff.ground_eq_some_aux (effect : Eff V) :
    ∀ sem : SemEff, effect.ground = some sem ↔ effect = sem.lift := by
  cases effect with
  | pure | bvar _ | rigid _ =>
      intro sem
      exact ⟨fun h => by rw [← Option.some.inj h]; rfl,
        fun h => by rw [h]; exact Eff.lift_ground sem⟩
  | var _ =>
      intro sem
      constructor
      · intro h
        change none = some sem at h
        cases h
      · intro h; rw [h]; exact Eff.lift_ground sem
  | reads version =>
      intro sem
      constructor
      · intro h
        simp only [Eff.ground] at h
        obtain ⟨vs, hv, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain rfl := Option.some.inj h2
        rw [(ground_eq_some_aux version vs).mp hv]
        rfl
      · intro h; rw [h]; exact Eff.lift_ground sem
end

theorem ground_eq_some {ty : Ty V} {sem : SemTy} : ty.ground = some sem ↔ ty = sem.lift :=
  ground_eq_some_aux ty sem

mutual
theorem ground_eq_none {ty : Ty V} : ty.ground = none ↔ ty.vars ≠ [] := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ | var _ => simp [Ty.ground, Ty.vars]
  | arrow d mode e c =>
      simp only [Ty.ground, Ty.vars, option_bind3_none, ground_eq_none, Eff.ground_eq_none,
        ne_eq, List.append_eq_nil_iff, not_and_or]
      tauto
  | app d c =>
      simp only [Ty.ground, Ty.vars, option_bind2_none, ground_eq_none, ne_eq,
        List.append_eq_nil_iff, not_and_or]

theorem Eff.ground_eq_none {effect : Eff V} : effect.ground = none ↔ effect.vars ≠ [] := by
  cases effect with
  | pure | bvar _ | rigid _ | var _ => simp [Eff.ground, Eff.vars]
  | reads version =>
      simp only [Eff.ground, Eff.vars, option_bind_some_eq_none, ground_eq_none]
end

theorem instantiate_nil (ty : Ty V) : ty.instantiate [] [] = ty := by
  change ty.subst ⟨fun i => ([] : List (Ty V)).getD i (.bvar i), .rigid, .var,
    fun i => ([] : List (Eff V)).getD i (.bvar i), .rigid, .var⟩ = ty
  exact Ty.subst_id ty

mutual
/-- A type with no bound variables is unchanged by `instantiate`. -/
private theorem instantiate_closed {ty : Ty V} {args : List (Ty V)} {effects : List (Eff V)}
    {rigids : Nat} (h : ty.Scoped rigids 0 0) : ty.instantiate args effects = ty := by
  cases ty with
  | prim _ | con _ | rigid _ | var _ => rfl
  | bvar i => exact absurd h (Nat.not_lt_zero i)
  | arrow d mode e c =>
      change Ty.arrow (d.instantiate args effects) mode
        (e.instantiate args effects) (c.instantiate args effects) = Ty.arrow d mode e c
      rw [instantiate_closed h.1, Eff.instantiate_closed h.2.1, instantiate_closed h.2.2]
  | app fn arg =>
      change Ty.app (fn.instantiate args effects) (arg.instantiate args effects) = Ty.app fn arg
      rw [instantiate_closed h.1, instantiate_closed h.2]

private theorem Eff.instantiate_closed {effect : Eff V} {args : List (Ty V)}
    {effects : List (Eff V)} {rigids : Nat} (h : effect.Scoped rigids 0 0) :
    effect.instantiate args effects = effect := by
  cases effect with
  | pure | rigid _ | var _ => rfl
  | bvar i => exact absurd h (Nat.not_lt_zero i)
  | reads version =>
      change Eff.reads (version.instantiate args effects) = Eff.reads version
      rw [instantiate_closed h]
end

private theorem getD_map_bind (args : List (Ty V)) (f : V → Ty W) (g : V → Eff W) (i : Nat) :
    (args.getD i (.bvar i)).bind f g = (args.map (·.bind f g)).getD i (.bvar i) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases args[i]? <;> simp [Ty.bind, Ty.subst, Ty.Subst.ofVars]

private theorem getD_map_bind_eff (effects : List (Eff V)) (f : V → Ty W) (g : V → Eff W)
    (i : Nat) :
    (effects.getD i (.bvar i)).bind f g = (effects.map (·.bind f g)).getD i (.bvar i) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases effects[i]? <;> simp [Eff.bind, Eff.subst, Ty.Subst.ofVars]

theorem instantiate_bind (args : List (Ty V)) (effects : List (Eff V)) {ty : Ty V}
    {f : V → Ty W} {g : V → Eff W}
    (closed : ∀ v ∈ ty.vars, (f v).Scoped rigids 0 0)
    (closedEff : ∀ v ∈ ty.vars, (g v).Scoped rigids 0 0) :
    (ty.instantiate args effects).bind f g =
      (ty.bind f g).instantiate (args.map (·.bind f g)) (effects.map (·.bind f g)) := by
  rw [Ty.bind, Ty.bind, Ty.instantiate, Ty.instantiate, Ty.subst_subst, Ty.subst_subst]
  refine Ty.subst_ext (fun i => getD_map_bind args f g i) (fun _ => rfl) ?_
    (fun i => getD_map_bind_eff effects f g i) (fun _ => rfl) ?_
  · intro v hv
    show f v = (f v).instantiate (args.map (fun a => a.bind f g))
      (effects.map (fun e => e.bind f g))
    exact (instantiate_closed (closed v hv)).symm
  · intro v hv
    show g v = (g v).instantiate (args.map (fun a => a.bind f g))
      (effects.map (fun e => e.bind f g))
    exact (Eff.instantiate_closed (closedEff v hv)).symm

mutual
theorem instantiate_scoped {ty : Ty V} {args : List (Ty V)} {effects : List (Eff V)}
    (inScope : ty.Scoped rigids args.length effects.length)
    (argsScoped : ∀ arg ∈ args, arg.Scoped rigids binders' effects')
    (effectsScoped : ∀ effect ∈ effects, effect.Scoped rigids binders' effects') :
    (ty.instantiate args effects).Scoped rigids binders' effects' := by
  cases ty with
  | prim _ | con _ | var _ => trivial
  | bvar i =>
      show (args.getD i (.bvar i)).Scoped rigids binders' effects'
      rw [getD_eq_getElem inScope]
      exact argsScoped _ (List.getElem_mem inScope)
  | rigid _ => exact inScope
  | arrow d mode e c =>
      exact ⟨instantiate_scoped inScope.1 argsScoped effectsScoped,
        Eff.instantiate_scoped inScope.2.1 argsScoped effectsScoped,
        instantiate_scoped inScope.2.2 argsScoped effectsScoped⟩
  | app d c =>
      exact ⟨instantiate_scoped inScope.1 argsScoped effectsScoped,
        instantiate_scoped inScope.2 argsScoped effectsScoped⟩

theorem Eff.instantiate_scoped {effect : Eff V} {args : List (Ty V)} {effects : List (Eff V)}
    (inScope : effect.Scoped rigids args.length effects.length)
    (argsScoped : ∀ arg ∈ args, arg.Scoped rigids binders' effects')
    (effectsScoped : ∀ effect ∈ effects, effect.Scoped rigids binders' effects') :
    (effect.instantiate args effects).Scoped rigids binders' effects' := by
  cases effect with
  | pure | var _ => trivial
  | bvar i =>
      show (effects.getD i (.bvar i)).Scoped rigids binders' effects'
      rw [getD_eq_getElem inScope]
      exact effectsScoped _ (List.getElem_mem inScope)
  | rigid _ => exact inScope
  | reads version =>
      exact instantiate_scoped inScope argsScoped effectsScoped
end

mutual
theorem vars_closeRigids (k n m : Nat) (ty : Ty V) :
    (ty.closeRigids k n m).vars = ty.vars := by
  cases ty with
  | prim _ | con _ | bvar _ | var _ => rfl
  | rigid level =>
      by_cases h : k ≤ level ∧ level < k + n <;>
        simp [Ty.closeRigids, Ty.substRigids, Ty.Subst.rigids, Ty.subst, Ty.vars, h]
  | arrow d mode e c =>
      change ((d.closeRigids k n m).vars ++ (e.closeRigids k n m).vars ++
        (c.closeRigids k n m).vars) = d.vars ++ e.vars ++ c.vars
      rw [vars_closeRigids, Eff.vars_closeRigids, vars_closeRigids]
  | app d c =>
      change ((d.closeRigids k n m).vars ++ (c.closeRigids k n m).vars) = d.vars ++ c.vars
      rw [vars_closeRigids, vars_closeRigids]

theorem Eff.vars_closeRigids (k n m : Nat) (effect : Eff V) :
    (effect.closeRigids k n m).vars = effect.vars := by
  cases effect with
  | pure | bvar _ | var _ => rfl
  | rigid level =>
      by_cases h : k + n ≤ level ∧ level < k + n + m <;>
        simp [Eff.closeRigids, Eff.substRigids, Ty.Subst.rigids, Eff.subst, Eff.vars, h]
  | reads version =>
      change (version.closeRigids k n m).vars = version.vars
      exact vars_closeRigids k n m version
end

theorem substRigids_wf {ty : Ty V} {f : Nat → Ty V} {g : Nat → Eff V} (wf : ty.WF k)
    (images : ∀ l < k, (f l).WF k') (effectImages : ∀ l < k, (g l).WF k') :
    (ty.substRigids f g).WF k' :=
  Ty.scoped_subst (rigids := k) (binders := 0) (effects := 0)
    (rigids' := k') (binders' := 0) (effects' := 0)
    wf (fun i hi => absurd hi (Nat.not_lt_zero i)) images (fun _ _ => trivial)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) effectImages (fun _ _ => trivial)

mutual
/-- Closing rigid levels absent from a type leaves it unchanged. -/
private theorem closeRigids_closed {ty : Ty V} (h : ty.WF k) (n m : Nat) :
    ty.closeRigids k n m = ty := by
  change ty.subst ⟨.bvar, (fun l => if k ≤ l ∧ l < k + n then .bvar (l - k) else .rigid l),
    .var, .bvar, (fun l => if k + n ≤ l ∧ l < k + n + m then .bvar (l - k - n) else .rigid l),
    .var⟩ = ty
  have hcongr : ty.subst ⟨.bvar,
      (fun l => if k ≤ l ∧ l < k + n then .bvar (l - k) else .rigid l), .var,
      .bvar, (fun l => if k + n ≤ l ∧ l < k + n + m then .bvar (l - k - n) else .rigid l),
      .var⟩ = ty.subst Subst.id := by
    refine Ty.subst_congr h ?_ ?_ ?_ ?_ ?_ ?_
    · intro i hi; exact absurd hi (Nat.not_lt_zero i)
    · intro l hl
      have hnot : ¬ (k ≤ l ∧ l < k + n) := by omega
      change (if k ≤ l ∧ l < k + n then Ty.bvar (l - k) else Ty.rigid l) = Ty.rigid l
      rw [if_neg hnot]
    · intro v hv; rfl
    · intro i hi; exact absurd hi (Nat.not_lt_zero i)
    · intro l hl
      have hnot : ¬ (k + n ≤ l ∧ l < k + n + m) := by omega
      change (if k + n ≤ l ∧ l < k + n + m then Eff.bvar (l - k - n) else Eff.rigid l) =
        Eff.rigid l
      rw [if_neg hnot]
    · intro v hv; rfl
  rw [hcongr, Ty.subst_id]

private theorem Eff.closeRigids_closed {effect : Eff V} (h : effect.WF k) (n m : Nat) :
    effect.closeRigids k n m = effect := by
  change effect.subst ⟨.bvar, (fun l => if k ≤ l ∧ l < k + n then .bvar (l - k) else .rigid l),
    .var, .bvar, (fun l => if k + n ≤ l ∧ l < k + n + m then .bvar (l - k - n) else .rigid l),
    .var⟩ = effect
  have hcongr : effect.subst ⟨.bvar,
      (fun l => if k ≤ l ∧ l < k + n then .bvar (l - k) else .rigid l), .var,
      .bvar, (fun l => if k + n ≤ l ∧ l < k + n + m then .bvar (l - k - n) else .rigid l),
      .var⟩ = effect.subst Subst.id := by
    refine Eff.subst_congr h ?_ ?_ ?_ ?_ ?_ ?_
    · intro i hi; exact absurd hi (Nat.not_lt_zero i)
    · intro l hl
      have hnot : ¬ (k ≤ l ∧ l < k + n) := by omega
      change (if k ≤ l ∧ l < k + n then Ty.bvar (l - k) else Ty.rigid l) = Ty.rigid l
      rw [if_neg hnot]
    · intro v hv; rfl
    · intro i hi; exact absurd hi (Nat.not_lt_zero i)
    · intro l hl
      have hnot : ¬ (k + n ≤ l ∧ l < k + n + m) := by omega
      change (if k + n ≤ l ∧ l < k + n + m then Eff.bvar (l - k - n) else Eff.rigid l) =
        Eff.rigid l
      rw [if_neg hnot]
    · intro v hv; rfl
  rw [hcongr, Eff.subst_id]
end

mutual
/-- Closing a block commutes with a bind whose images do not mention the
block. -/
theorem closeRigids_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W}
    (images : ∀ v ∈ ty.typeVars, (f v).WF k)
    (effectImages : ∀ v ∈ ty.effectVars, (g v).WF k) :
    (ty.closeRigids k n m).bind f g = (ty.bind f g).closeRigids k n m := by
  cases ty with
  | prim _ | con _ | bvar _ => rfl
  | rigid level =>
      by_cases h : k ≤ level ∧ level < k + n <;>
        simp [Ty.closeRigids, Ty.substRigids, Ty.bind, Ty.subst, Ty.Subst.rigids,
          Ty.Subst.ofVars, h]
  | var v =>
      show f v = (f v).closeRigids k n m
      exact (closeRigids_closed (images v (by simp [Ty.typeVars])) n m).symm
  | arrow d mode e c =>
      change Ty.arrow ((d.closeRigids k n m).bind f g) mode
        ((e.closeRigids k n m).bind f g) ((c.closeRigids k n m).bind f g) =
        Ty.arrow ((d.bind f g).closeRigids k n m) mode
          ((e.bind f g).closeRigids k n m) ((c.bind f g).closeRigids k n m)
      rw [closeRigids_bind (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv])),
        Eff.closeRigids_bind (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv])),
        closeRigids_bind (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))]
  | app d c =>
      change Ty.app ((d.closeRigids k n m).bind f g) ((c.closeRigids k n m).bind f g) =
        Ty.app ((d.bind f g).closeRigids k n m) ((c.bind f g).closeRigids k n m)
      rw [closeRigids_bind (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv])),
        closeRigids_bind (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))]

theorem Eff.closeRigids_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W}
    (images : ∀ v ∈ effect.typeVars, (f v).WF k)
    (effectImages : ∀ v ∈ effect.effectVars, (g v).WF k) :
    (effect.closeRigids k n m).bind f g = (effect.bind f g).closeRigids k n m := by
  cases effect with
  | pure | bvar _ => rfl
  | rigid level =>
      by_cases h : k + n ≤ level ∧ level < k + n + m <;>
        simp [Eff.closeRigids, Eff.substRigids, Eff.bind, Eff.subst, Ty.Subst.rigids,
          Ty.Subst.ofVars, h]
  | var v =>
      show g v = (g v).closeRigids k n m
      exact (Eff.closeRigids_closed (effectImages v (by simp [Eff.effectVars])) n m).symm
  | reads version =>
      change Eff.reads ((version.closeRigids k n m).bind f g) =
        Eff.reads ((version.bind f g).closeRigids k n m)
      rw [closeRigids_bind (fun w hw => images w (by simp [Eff.typeVars, hw]))
        (fun w hw => effectImages w (by simp [Eff.effectVars, hw]))]
end

end Ty

/-- Rigid levels below `k` are kept; level `k + i` becomes `args[i]`. -/
def blockSubst (k : Nat) (args : List (Ty V)) : Nat → Ty V :=
  fun l => if l < k then .rigid l else args.getD (l - k) (.rigid l)

/-- Effect analogue of `blockSubst`: effect levels below `k` are kept, level
`k + i` becomes `effects[i]`. -/
def blockSubstEff (k : Nat) (effects : List (Eff V)) : Nat → Eff V :=
  fun l => if l < k then .rigid l else effects.getD (l - k) (.rigid l)

/-- A level of the block is replaced by the corresponding argument; the value
substituted below `k` is irrelevant. -/
private theorem blockSubst_add {k i : Nat} {args : List (Ty V)} {g : Nat → Ty V}
    (h : i < args.length) :
    (if k + i < k then g (k + i) else args.getD (k + i - k) (.rigid (k + i))) =
      args.getD i (.bvar i) := by
  rw [if_neg (by omega : ¬ k + i < k), show k + i - k = i by omega,
    Ty.getD_eq_getElem h, Ty.getD_eq_getElem h]

/-- The effect analogue of `blockSubst_add`. -/
private theorem blockSubstEff_add {k i : Nat} {effects : List (Eff V)} {g : Nat → Eff V}
    (h : i < effects.length) :
    (if k + i < k then g (k + i) else effects.getD (k + i - k) (.rigid (k + i))) =
      effects.getD i (.bvar i) := by
  rw [if_neg (by omega : ¬ k + i < k), show k + i - k = i by omega,
    Ty.getD_eq_getElem h, Ty.getD_eq_getElem h]

/-- Levels below `k` are untouched by `blockSubst`. -/
private theorem blockSubst_lt {k l : Nat} {args : List (Ty V)} (h : l < k) :
    blockSubst k args l = .rigid l := by
  unfold blockSubst
  rw [if_pos h]

/-- Levels below `k` are untouched by `blockSubstEff`. -/
private theorem blockSubstEff_lt {k l : Nat} {effects : List (Eff V)} (h : l < k) :
    blockSubstEff k effects l = .rigid l := by
  unfold blockSubstEff
  rw [if_pos h]

private theorem rigidBlock_length (k n : Nat) : (rigidBlock k n : List (Ty V)).length = n := by
  simp [rigidBlock]

private theorem rigidBlock_getD {k n i : Nat} {d : Ty V} (h : i < n) :
    (rigidBlock k n).getD i d = .rigid (k + i) := by
  simp only [rigidBlock, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

private theorem rigidBlock_mem {k n : Nat} {ty : Ty V} :
    ty ∈ rigidBlock k n ↔ ∃ i, i < n ∧ ty = .rigid (k + i) := by
  simp only [rigidBlock, List.mem_map, List.mem_range]
  constructor <;> rintro ⟨i, hi, rfl⟩ <;> exact ⟨i, hi, rfl⟩

/-- Every member of a rigid block is a rigid variable below `k + n`. -/
private theorem rigidBlock_wf {k n : Nat} {arg : Ty V} (harg : arg ∈ rigidBlock k n) :
    arg.WF (k + n) := by
  rw [rigidBlock_mem] at harg
  obtain ⟨i, hi, rfl⟩ := harg
  show k + i < k + n
  omega

private theorem rigidBlock_bind (k n : Nat) (f : V → Ty W) (g : V → Eff W) :
    (rigidBlock k n).map (·.bind f g) = (rigidBlock k n : List (Ty W)) := by
  simp [rigidBlock, Ty.bind, Ty.subst, Ty.Subst.ofVars]

private theorem effRigidBlock_length (k n : Nat) :
    (effRigidBlock k n : List (Eff V)).length = n := by
  simp [effRigidBlock]

private theorem effRigidBlock_getD {k n i : Nat} {d : Eff V} (h : i < n) :
    (effRigidBlock k n).getD i d = .rigid (k + i) := by
  simp only [effRigidBlock, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

private theorem effRigidBlock_mem {k n : Nat} {effect : Eff V} :
    effect ∈ effRigidBlock k n ↔ ∃ i, i < n ∧ effect = .rigid (k + i) := by
  simp only [effRigidBlock, List.mem_map, List.mem_range]
  constructor <;> rintro ⟨i, hi, rfl⟩ <;> exact ⟨i, hi, rfl⟩

/-- Every member of an effect rigid block is a rigid variable below `k + n`. -/
private theorem effRigidBlock_wf {k n : Nat} {effect : Eff V} (h : effect ∈ effRigidBlock k n) :
    effect.WF (k + n) := by
  rw [effRigidBlock_mem] at h
  obtain ⟨i, hi, rfl⟩ := h
  show k + i < k + n
  omega

private theorem effRigidBlock_bind (k n : Nat) (f : V → Ty W) (g : V → Eff W) :
    (effRigidBlock k n).map (·.bind f g) = (effRigidBlock k n : List (Eff W)) := by
  simp [effRigidBlock, Eff.bind, Eff.subst, Ty.Subst.ofVars]

namespace Scheme

theorem skolemize_wf {scheme : Scheme V} (wf : scheme.WF k) :
    (scheme.skolemize k).WF (k + scheme.depth) := by
  show (scheme.body.instantiate (rigidBlock k scheme.arity)
    (effRigidBlock (k + scheme.arity) scheme.effects)).Scoped (k + scheme.depth) 0 0
  refine Ty.instantiate_scoped (rigids := k + scheme.depth) (binders' := 0) (effects' := 0)
    ?_ ?_ ?_
  · rw [rigidBlock_length, effRigidBlock_length, Scheme.depth]
    exact Ty.Scoped.mono wf (by omega) (by omega) (by omega)
  · exact fun _ harg => Ty.Scoped.mono (rigidBlock_wf (n := scheme.arity) harg)
      (by simp only [Scheme.depth]; omega) (le_refl _) (le_refl _)
  · exact fun _ heff => Ty.Eff.Scoped.mono
      (effRigidBlock_wf (k := k + scheme.arity) (n := scheme.effects) heff)
      (by simp only [Scheme.depth]; omega) (le_refl _) (le_refl _)

theorem inst_wf {scheme : Scheme V} (args : List (Ty V)) (effects : List (Eff V))
    (wf : scheme.WF k) (le : k ≤ k')
    (length : args.length = scheme.arity) (effectsLength : effects.length = scheme.effects)
    (argsWF : ∀ arg ∈ args, arg.WF k') (effectsWF : ∀ effect ∈ effects, effect.WF k') :
    (scheme.inst args effects).WF k' := by
  show (scheme.body.instantiate args effects).Scoped k' 0 0
  refine Ty.instantiate_scoped (rigids := k') (binders' := 0) (effects' := 0) ?_ ?_ ?_
  · rw [length, effectsLength]
    exact Ty.Scoped.mono wf le (le_refl _) (le_refl _)
  · exact argsWF
  · exact effectsWF

/-- The generic instance is an instance, one block deeper. -/
theorem skolemize_instance (scheme : Scheme V) (k : Nat) :
    scheme.Instance (k + scheme.depth) (scheme.skolemize k) :=
  ⟨rigidBlock k scheme.arity, effRigidBlock (k + scheme.arity) scheme.effects,
    rigidBlock_length k scheme.arity, effRigidBlock_length (k + scheme.arity) scheme.effects,
    fun _ harg => Ty.Scoped.mono (rigidBlock_wf (k := k) (n := scheme.arity) harg)
      (by simp only [Scheme.depth]; omega) (le_refl _) (le_refl _),
    fun _ heff => Ty.Eff.Scoped.mono
      (effRigidBlock_wf (k := k + scheme.arity) (n := scheme.effects) heff)
      (by simp only [Scheme.depth]; omega) (le_refl _) (le_refl _),
    rfl⟩

theorem Instance.mono {scheme : Scheme V} {ty : Ty V} (inst : scheme.Instance k ty)
    (le : k ≤ k') : scheme.Instance k' ty := by
  obtain ⟨args, effects, length, effectsLength, wf, effectsWF, h⟩ := inst
  exact ⟨args, effects, length, effectsLength,
    fun arg harg => Ty.Scoped.mono (wf arg harg) le (le_refl _) (le_refl _),
    fun effect heffect => Ty.Eff.Scoped.mono (effectsWF effect heffect) le (le_refl _) (le_refl _),
    h⟩

/-- A monomorphic scheme's only instance is its type. -/
theorem instance_mono {ty ty' : Ty V} : (Scheme.mono ty').Instance k ty ↔ ty = ty' := by
  constructor
  · rintro ⟨args, effects, length, effectsLength, _, _, h⟩
    cases args with
    | nil =>
        cases effects with
        | nil => simpa [Scheme.inst, Scheme.mono, Ty.instantiate_nil] using h.symm
        | cons e es => simp [Scheme.mono] at effectsLength
    | cons a as => simp [Scheme.mono] at length
  · rintro rfl
    exact ⟨[], [], rfl, rfl, by simp, by simp,
      by simp [Scheme.inst, Scheme.mono, Ty.instantiate_nil]⟩

theorem skolemize_bind (scheme : Scheme V) {f : V → Ty W} {g : V → Eff W} (k : Nat)
    (closed : ∀ v ∈ scheme.body.vars, (f v).Scoped rigids 0 0)
    (closedEff : ∀ v ∈ scheme.body.vars, (g v).Scoped rigids 0 0) :
    (scheme.bind f g).skolemize k = (scheme.skolemize k).bind f g := by
  show (scheme.body.bind f g).instantiate (rigidBlock k scheme.arity)
      (effRigidBlock (k + scheme.arity) scheme.effects) =
    (scheme.body.instantiate (rigidBlock k scheme.arity)
      (effRigidBlock (k + scheme.arity) scheme.effects)).bind f g
  rw [Ty.instantiate_bind (args := rigidBlock k scheme.arity)
    (effects := effRigidBlock (k + scheme.arity) scheme.effects) (ty := scheme.body)
    (f := f) (g := g) closed closedEff]
  rw [rigidBlock_bind, effRigidBlock_bind]

theorem inst_bind (scheme : Scheme V) (args : List (Ty V)) (effects : List (Eff V))
    {f : V → Ty W} {g : V → Eff W}
    (closed : ∀ v ∈ scheme.body.vars, (f v).Scoped rigids 0 0)
    (closedEff : ∀ v ∈ scheme.body.vars, (g v).Scoped rigids 0 0) :
    (scheme.inst args effects).bind f g =
      (scheme.bind f g).inst (args.map (·.bind f g)) (effects.map (·.bind f g)) := by
  show (scheme.body.instantiate args effects).bind f g =
    (scheme.body.bind f g).instantiate (args.map (·.bind f g)) (effects.map (·.bind f g))
  exact Ty.instantiate_bind args effects closed closedEff

/-- Every instance is a type substitution of the generic instance. -/
theorem skolemize_substRigids {scheme : Scheme V} (args : List (Ty V)) (effects : List (Eff V))
    (wf : scheme.WF k)
    (length : args.length = scheme.arity) (effectsLength : effects.length = scheme.effects) :
    (scheme.skolemize k).substRigids (blockSubst k args)
        (blockSubstEff (k + scheme.arity) effects) = scheme.inst args effects := by
  show (scheme.body.subst ⟨fun i => (rigidBlock k scheme.arity).getD i (.bvar i), .rigid, .var,
      fun i => (effRigidBlock (k + scheme.arity) scheme.effects).getD i (.bvar i), .rigid,
      .var⟩).subst
      ⟨.bvar, blockSubst k args, .var, .bvar, blockSubstEff (k + scheme.arity) effects, .var⟩ =
    scheme.body.subst ⟨fun i => args.getD i (.bvar i), .rigid, .var,
      fun i => effects.getD i (.bvar i), .rigid, .var⟩
  rw [Ty.subst_subst]
  refine Ty.subst_congr wf ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    show ((rigidBlock k scheme.arity).getD i (.bvar i)).subst
      ⟨.bvar, blockSubst k args, .var, .bvar, blockSubstEff (k + scheme.arity) effects, .var⟩ =
      args.getD i (.bvar i)
    rw [rigidBlock_getD (k := k) (n := scheme.arity) (i := i) (d := .bvar i) (by omega)]
    show blockSubst k args (k + i) = args.getD i (.bvar i)
    exact blockSubst_add (by omega)
  · intro l hl
    show blockSubst k args l = Ty.rigid l
    exact blockSubst_lt hl
  · intro v hv; rfl
  · intro i hi
    show ((effRigidBlock (k + scheme.arity) scheme.effects).getD i (.bvar i)).subst
      ⟨.bvar, blockSubst k args, .var, .bvar, blockSubstEff (k + scheme.arity) effects, .var⟩ =
      effects.getD i (.bvar i)
    rw [effRigidBlock_getD (k := k + scheme.arity) (n := scheme.effects) (i := i) (d := .bvar i)
      (by omega)]
    show blockSubstEff (k + scheme.arity) effects (k + scheme.arity + i) =
      effects.getD i (.bvar i)
    exact blockSubstEff_add (by omega)
  · intro l hl
    show blockSubstEff (k + scheme.arity) effects l = Eff.rigid l
    exact blockSubstEff_lt (by omega)
  · intro v hv; rfl

/-- Every instance of a type substitution of a scheme is one type
substitution of the generic instance: `f` below `k`, the instance's arguments
on the block. (`skolemize_substRigids` is the case `f = .rigid`.) -/
theorem skolemize_substRigids_inst {scheme : Scheme V} (args : List (Ty V))
    (effects : List (Eff V)) {f : Nat → Ty V} {g : Nat → Eff V}
    (wf : scheme.WF k) (length : args.length = scheme.arity)
    (effectsLength : effects.length = scheme.effects)
    (closed : ∀ l < k, (f l).Scoped rigids 0 0)
    (closedEff : ∀ l < k, (g l).Scoped rigids 0 0) :
    (scheme.skolemize k).substRigids
        (fun l => if l < k then f l else args.getD (l - k) (.rigid l))
        (fun l => if l < k + scheme.arity then g l else effects.getD (l - k - scheme.arity)
          (.rigid l)) =
      (scheme.substRigids f g).inst args effects := by
  show (scheme.body.subst ⟨fun i => (rigidBlock k scheme.arity).getD i (.bvar i), .rigid, .var,
      fun i => (effRigidBlock (k + scheme.arity) scheme.effects).getD i (.bvar i), .rigid,
      .var⟩).subst
      ⟨.bvar, (fun l => if l < k then f l else args.getD (l - k) (.rigid l)), .var,
      .bvar, (fun l => if l < k + scheme.arity then g l
        else effects.getD (l - k - scheme.arity) (.rigid l)), .var⟩ =
    (scheme.body.subst ⟨.bvar, f, .var, .bvar, g, .var⟩).subst
      ⟨fun i => args.getD i (.bvar i), .rigid, .var,
      fun i => effects.getD i (.bvar i), .rigid, .var⟩
  rw [Ty.subst_subst, Ty.subst_subst]
  refine Ty.subst_congr wf ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    show ((rigidBlock k scheme.arity).getD i (.bvar i)).subst
      ⟨.bvar, (fun l => if l < k then f l else args.getD (l - k) (.rigid l)), .var,
      .bvar, (fun l => if l < k + scheme.arity then g l
        else effects.getD (l - k - scheme.arity) (.rigid l)), .var⟩ =
      args.getD i (.bvar i)
    rw [rigidBlock_getD (k := k) (n := scheme.arity) (i := i) (d := .bvar i) (by omega)]
    show (if k + i < k then f (k + i) else args.getD (k + i - k) (.rigid (k + i))) =
      args.getD i (.bvar i)
    exact blockSubst_add (by omega)
  · intro l hl
    show (if l < k then f l else args.getD (l - k) (.rigid l)) =
      (f l).instantiate args effects
    rw [if_pos hl]
    exact (Ty.instantiate_closed (args := args) (effects := effects) (closed l hl)).symm
  · intro v hv; rfl
  · intro i hi
    show ((effRigidBlock (k + scheme.arity) scheme.effects).getD i (.bvar i)).subst
      ⟨.bvar, (fun l => if l < k then f l else args.getD (l - k) (.rigid l)), .var,
      .bvar, (fun l => if l < k + scheme.arity then g l
        else effects.getD (l - k - scheme.arity) (.rigid l)), .var⟩ =
      effects.getD i (.bvar i)
    rw [effRigidBlock_getD (k := k + scheme.arity) (n := scheme.effects) (i := i) (d := .bvar i)
      (by omega)]
    simp only [Eff.subst]
    rw [if_neg (by omega), show k + scheme.arity + i - k - scheme.arity = i by omega]
    exact (Ty.getD_eq_getElem (l := effects) (i := i)
      (d := Eff.rigid (k + scheme.arity + i)) (by omega)).trans
      (Ty.getD_eq_getElem (l := effects) (i := i) (d := Eff.bvar i) (by omega)).symm
  · intro l hl
    show (if l < k + scheme.arity then g l
      else effects.getD (l - k - scheme.arity) (.rigid l)) = (g l).instantiate args effects
    rw [if_pos (by omega)]
    exact (Ty.Eff.instantiate_closed (args := args) (effects := effects) (closedEff l hl)).symm
  · intro v hv; rfl

theorem substRigids_congr {scheme : Scheme V} {f f' : Nat → Ty V} {g g' : Nat → Eff V}
    (wf : scheme.WF k) (agree : ∀ l < k, f l = f' l)
    (agreeEff : ∀ l < k, g l = g' l) :
    scheme.substRigids f g = scheme.substRigids f' g' := by
  have h : scheme.body.substRigids f g = scheme.body.substRigids f' g' := by
    show scheme.body.subst ⟨.bvar, f, .var, .bvar, g, .var⟩ =
      scheme.body.subst ⟨.bvar, f', .var, .bvar, g', .var⟩
    exact Ty.subst_congr wf (fun _ _ => rfl) (fun l hl => agree l hl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun l hl => agreeEff l hl) (fun _ _ => rfl)
  cases scheme with
  | mk arity effects body => simp only [Scheme.substRigids, h]

theorem substRigids_wf {scheme : Scheme V} {f : Nat → Ty V} {g : Nat → Eff V}
    (wf : scheme.WF k) (images : ∀ l < k, (f l).WF k')
    (effectImages : ∀ l < k, (g l).WF k') : (scheme.substRigids f g).WF k' := by
  show (scheme.body.subst ⟨.bvar, f, .var, .bvar, g, .var⟩).Scoped k' scheme.arity scheme.effects
  refine Ty.scoped_subst (rigids := k) (binders := scheme.arity) (effects := scheme.effects)
    (rigids' := k') (binders' := scheme.arity) (effects' := scheme.effects) wf ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact hi
  · intro l hl
    exact Ty.Scoped.mono (images l hl) (le_refl k') (Nat.zero_le scheme.arity)
      (Nat.zero_le scheme.effects)
  · intro v hv; trivial
  · intro i hi; exact hi
  · intro l hl
    exact Ty.Eff.Scoped.mono (effectImages l hl) (le_refl k') (Nat.zero_le scheme.arity)
      (Nat.zero_le scheme.effects)
  · intro v hv; trivial

/-- A scheme well-formed at `k` is untouched by a type substitution that is
the identity below `k`. -/
theorem substRigids_eq_self {scheme : Scheme V} (wf : scheme.WF k)
    (identity : ∀ l < k, f l = .rigid l) (identityEff : ∀ l < k, g l = .rigid l) :
    scheme.substRigids f g = scheme := by
  have h : scheme.body.substRigids f g = scheme.body := by
    show scheme.body.subst ⟨.bvar, f, .var, .bvar, g, .var⟩ = scheme.body
    have hc : scheme.body.subst ⟨.bvar, f, .var, .bvar, g, .var⟩ =
        scheme.body.subst Ty.Subst.id :=
      Ty.subst_congr wf (fun _ _ => rfl) (fun l hl => identity l hl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun l hl => identityEff l hl) (fun _ _ => rfl)
    rw [hc, Ty.subst_id]
  cases scheme with
  | mk arity effects body => simp only [Scheme.substRigids, h]

private theorem getD_map_substRigids (args : List (Ty V)) (f : Nat → Ty V) (g : Nat → Eff V)
    (i : Nat) :
    (args.getD i (.bvar i)).substRigids f g =
      (args.map (·.substRigids f g)).getD i (.bvar i) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases args[i]? <;> simp [Ty.substRigids, Ty.subst, Ty.Subst.rigids]

private theorem getD_map_substRigids_eff (effects : List (Eff V)) (f : Nat → Ty V)
    (g : Nat → Eff V) (i : Nat) :
    (effects.getD i (.bvar i)).substRigids f g =
      (effects.map (·.substRigids f g)).getD i (.bvar i) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases effects[i]? <;> simp [Eff.substRigids, Eff.subst, Ty.Subst.rigids]

theorem inst_substRigids {scheme : Scheme V} (args : List (Ty V)) (effects : List (Eff V))
    {f : Nat → Ty V} {g : Nat → Eff V} (wf : scheme.WF k)
    (closed : ∀ l < k, (f l).Scoped rigids 0 0)
    (closedEff : ∀ l < k, (g l).Scoped rigids 0 0) :
    (scheme.inst args effects).substRigids f g =
      (scheme.substRigids f g).inst (args.map (·.substRigids f g))
        (effects.map (·.substRigids f g)) := by
  show (scheme.body.subst ⟨fun i => args.getD i (.bvar i), .rigid, .var,
      fun i => effects.getD i (.bvar i), .rigid, .var⟩).subst ⟨.bvar, f, .var, .bvar, g, .var⟩ =
    (scheme.body.subst ⟨.bvar, f, .var, .bvar, g, .var⟩).subst
      ⟨fun i => (args.map (·.substRigids f g)).getD i (.bvar i), .rigid, .var,
      fun i => (effects.map (·.substRigids f g)).getD i (.bvar i), .rigid, .var⟩
  rw [Ty.subst_subst, Ty.subst_subst]
  refine Ty.subst_congr wf ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    show (args.getD i (.bvar i)).substRigids f g =
      (args.map (·.substRigids f g)).getD i (.bvar i)
    exact getD_map_substRigids args f g i
  · intro l hl
    show f l = (f l).instantiate (args.map (·.substRigids f g))
      (effects.map (·.substRigids f g))
    exact (Ty.instantiate_closed (args := args.map (·.substRigids f g))
      (effects := effects.map (·.substRigids f g)) (closed l hl)).symm
  · intro v hv; rfl
  · intro i hi
    show (effects.getD i (.bvar i)).substRigids f g =
      (effects.map (·.substRigids f g)).getD i (.bvar i)
    exact getD_map_substRigids_eff effects f g i
  · intro l hl
    show g l = (g l).instantiate (args.map (·.substRigids f g))
      (effects.map (·.substRigids f g))
    exact (Ty.Eff.instantiate_closed (args := args.map (·.substRigids f g))
      (effects := effects.map (·.substRigids f g)) (closedEff l hl)).symm
  · intro v hv; rfl

/-- Closing a generic type and reopening it at the same depth is the identity. -/
theorem skolemize_closeRigids {ty : Ty V} (wf : ty.WF (k + n + m)) :
    (⟨n, m, ty.closeRigids k n m⟩ : Scheme V).skolemize k = ty := by
  let σ : Ty.Subst V V :=
    ⟨.bvar, (fun l => if k ≤ l ∧ l < k + n then .bvar (l - k) else .rigid l), .var,
      .bvar, (fun l => if k + n ≤ l ∧ l < k + n + m then .bvar (l - k - n) else .rigid l), .var⟩
  let τ : Ty.Subst V V := ⟨fun i => (rigidBlock k n).getD i (.bvar i), .rigid, .var,
    fun i => (effRigidBlock (k + n) m).getD i (.bvar i), .rigid, .var⟩
  show (ty.subst σ).subst τ = ty
  rw [Ty.subst_subst]
  have h : ty.subst (σ.comp τ) = ty.subst Ty.Subst.id := by
    refine Ty.subst_congr wf ?_ ?_ ?_ ?_ ?_ ?_
    · intro i hi; exact absurd hi (Nat.not_lt_zero i)
    · intro l hl
      show ((if k ≤ l ∧ l < k + n then Ty.bvar (l - k) else Ty.rigid l) : Ty V).subst τ =
        Ty.rigid l
      split_ifs with hcond
      · show (rigidBlock k n).getD (l - k) (.bvar (l - k)) = Ty.rigid l
        rw [rigidBlock_getD (k := k) (n := n) (i := l - k) (d := .bvar (l - k)) (by omega),
          show k + (l - k) = l by omega]
      · rfl
    · intro v hv; rfl
    · intro i hi; exact absurd hi (Nat.not_lt_zero i)
    · intro l hl
      show ((if k + n ≤ l ∧ l < k + n + m then Eff.bvar (l - k - n) else Eff.rigid l) : Eff V).subst τ =
        Eff.rigid l
      split_ifs with hcond
      · show (effRigidBlock (k + n) m).getD (l - k - n) (.bvar (l - k - n)) = Eff.rigid l
        rw [effRigidBlock_getD (k := k + n) (n := m) (i := l - k - n)
          (d := .bvar (l - k - n)) (by omega),
          show k + n + (l - k - n) = l by omega]
      · rfl
    · intro v hv; rfl
  rw [h, Ty.subst_id]

mutual
/-- Closing a block-scoped type gives a well-formed scheme. -/
theorem closeRigids_wf {ty : Ty V} (wf : ty.BlockScoped k n m) :
    (⟨n, m, ty.closeRigids k n m⟩ : Scheme V).WF k := by
  cases ty with
  | prim _ | con _ | var _ => trivial
  | bvar _ => exact wf.elim
  | rigid level =>
      by_cases h : k ≤ level ∧ level < k + n
      · have hc : (Ty.closeRigids k n m (Ty.rigid level) : Ty V) = Ty.bvar (level - k) := by
          simp [Ty.closeRigids, Ty.substRigids, Ty.Subst.rigids, Ty.subst, h]
        rw [hc]
        show level - k < n
        omega
      · have hc : (Ty.closeRigids k n m (Ty.rigid level) : Ty V) = Ty.rigid level := by
          have hnot : ¬ (k ≤ level ∧ level < k + n) := h
          simp [Ty.closeRigids, Ty.substRigids, Ty.Subst.rigids, Ty.subst, hnot]
        rw [hc]
        show level < k
        have hl : level < k + n := wf
        omega
  | arrow domain mode effect codomain =>
      exact ⟨closeRigids_wf wf.1, Eff.closeRigids_wf wf.2.1, closeRigids_wf wf.2.2⟩
  | app domain codomain =>
      exact ⟨closeRigids_wf wf.1, closeRigids_wf wf.2⟩

/-- Closing a block-scoped effect gives a well-formed effect. -/
theorem Eff.closeRigids_wf {effect : Eff V} (wf : effect.BlockScoped k n m) :
    (effect.closeRigids k n m).Scoped k n m := by
  cases effect with
  | pure | var _ => trivial
  | bvar _ => exact wf.elim
  | rigid level =>
      by_cases h : k + n ≤ level ∧ level < k + n + m
      · have hc : (Eff.closeRigids k n m (Eff.rigid level) : Eff V) =
            Eff.bvar (level - k - n) := by
          simp [Eff.closeRigids, Eff.substRigids, Ty.Subst.rigids, Eff.subst, h]
        rw [hc]
        show level - k - n < m
        omega
      · have hc : (Eff.closeRigids k n m (Eff.rigid level) : Eff V) = Eff.rigid level := by
          have hnot : ¬ (k + n ≤ level ∧ level < k + n + m) := h
          simp [Eff.closeRigids, Eff.substRigids, Ty.Subst.rigids, Eff.subst, hnot]
        rw [hc]
        show level < k
        rcases wf with hlt | hlt
        · omega
        · omega
  | reads version =>
      exact closeRigids_wf wf
end

/-- Opening a well-formed scheme and closing it at the same depth is the
identity. -/
theorem closeRigids_skolemize {scheme : Scheme V} (wf : scheme.WF k) :
    (scheme.skolemize k).closeRigids k scheme.arity scheme.effects = scheme.body := by
  let σ : Ty.Subst V V := ⟨fun i => (rigidBlock k scheme.arity).getD i (.bvar i), .rigid, .var,
    fun i => (effRigidBlock (k + scheme.arity) scheme.effects).getD i (.bvar i), .rigid, .var⟩
  let τ : Ty.Subst V V :=
    ⟨.bvar, (fun l => if k ≤ l ∧ l < k + scheme.arity then .bvar (l - k) else .rigid l), .var,
      .bvar, (fun l => if k + scheme.arity ≤ l ∧ l < k + scheme.arity + scheme.effects then
        .bvar (l - k - scheme.arity) else .rigid l), .var⟩
  show (scheme.body.subst σ).subst τ = scheme.body
  rw [Ty.subst_subst]
  have h : scheme.body.subst (σ.comp τ) = scheme.body.subst Ty.Subst.id := by
    refine Ty.subst_congr wf ?_ ?_ ?_ ?_ ?_ ?_
    · intro i hi
      show ((rigidBlock k scheme.arity).getD i (.bvar i)).subst τ = Ty.bvar i
      by_cases hlt : i < scheme.arity
      · rw [rigidBlock_getD (k := k) (n := scheme.arity) (i := i) (d := .bvar i) hlt]
        show (if k ≤ k + i ∧ k + i < k + scheme.arity then Ty.bvar (k + i - k)
          else Ty.rigid (k + i)) = Ty.bvar i
        rw [if_pos (by omega)]
        rw [show k + i - k = i by omega]
      · have hge : (rigidBlock k scheme.arity : List (Ty V)).length ≤ i := by
          rw [rigidBlock_length]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        rfl
    · intro l hl
      show (if k ≤ l ∧ l < k + scheme.arity then Ty.bvar (l - k) else Ty.rigid l) = Ty.rigid l
      rw [if_neg (by omega)]
    · intro v hv; rfl
    · intro i hi
      show ((effRigidBlock (k + scheme.arity) scheme.effects).getD i (.bvar i)).subst τ = Eff.bvar i
      by_cases hlt : i < scheme.effects
      · rw [effRigidBlock_getD (k := k + scheme.arity) (n := scheme.effects) (i := i)
          (d := .bvar i) hlt]
        simp only [Eff.subst, τ]
        rw [if_pos (by omega)]
        rw [show k + scheme.arity + i - k - scheme.arity = i by omega]
      · have hge : (effRigidBlock (k + scheme.arity) scheme.effects : List (Eff V)).length ≤ i := by
          rw [effRigidBlock_length]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        rfl
    · intro l hl
      show (if k + scheme.arity ≤ l ∧ l < k + scheme.arity + scheme.effects then
        Eff.bvar (l - k - scheme.arity) else Eff.rigid l) = Eff.rigid l
      rw [if_neg (by omega)]
    · intro v hv; rfl
  rw [h, Ty.subst_id]

/-- A well-formed scheme is determined by its generic instance. -/
theorem skolemize_injective {first second : Scheme V} (firstWF : first.WF k)
    (secondWF : second.WF k) (arity : first.arity = second.arity)
    (effects : first.effects = second.effects)
    (equal : first.skolemize k = second.skolemize k) : first = second := by
  have hfirst := Scheme.closeRigids_skolemize firstWF
  have hsecond := Scheme.closeRigids_skolemize secondWF
  have hbody : first.body = second.body := by
    rw [← hfirst, ← hsecond, equal, arity, effects]
  obtain ⟨fa, fe, fb⟩ := first
  obtain ⟨sa, se, sb⟩ := second
  simp_all

end Scheme

theorem Ctx.WF.mono {ctx : Ctx V} (wf : ctx.WF k) (le : k ≤ k') : ctx.WF k' := by
  intro scheme hmem
  exact Ty.Scoped.mono (wf scheme hmem) le (le_refl _) (le_refl _)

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

@[simp] theorem eraseBranches_eq (branches : List (Pattern × Expr A)) :
    Expr.eraseBranches branches = branches.map fun branch => (branch.1, branch.2.erase) := by
  induction branches with
  | nil => rfl
  | cons branch rest ih => simp [Expr.eraseBranches, ih]

@[simp] theorem shiftBranches_eq (cutoff amount : Nat) (branches : List (Pattern × Expr A)) :
    Expr.shiftBranches cutoff amount branches =
      branches.map fun branch => (branch.1, branch.2.shift (cutoff + branch.1.binders) amount) := by
  induction branches with
  | nil => rfl
  | cons branch rest ih => simp [Expr.shiftBranches, ih]

@[simp] theorem substAtBranches_eq (branches : List (Pattern × Expr A)) (depth : Nat)
    (value : Expr A) :
    Expr.substAtBranches branches depth value =
      branches.map fun branch => (branch.1, branch.2.substAt (depth + branch.1.binders) value) := by
  induction branches with
  | nil => rfl
  | cons branch rest ih => simp [Expr.substAtBranches, ih]

theorem traverseAnnBranches_eq (f : A → Option B) (branches : List (Pattern × Expr A)) :
    Expr.traverseAnnBranches f branches =
      branches.mapM fun branch => (branch.2.traverseAnn f).map (branch.1, ·) := by
  induction branches with
  | nil => rfl
  | cons branch rest ih =>
      obtain ⟨pattern, body⟩ := branch
      simp only [Expr.traverseAnnBranches, ih, List.mapM_cons]
      cases body.traverseAnn f <;> simp

/-- Mapping the bodies commutes with looking up a branch. -/
theorem findBranch_map (g : Expr A → Expr B) (ref : CtorRef) (branches : List (Pattern × Expr A)) :
    findBranch ref (branches.map fun branch => (branch.1, g branch.2)) =
      (findBranch ref branches).map g := by
  induction branches with
  | nil => rfl
  | cons branch rest ih =>
      by_cases h : branch.1.ctor = ref <;> simp_all [findBranch]

/-- The branch found is one of the branches, and its pattern is for `ref`. -/
theorem findBranch_mem {ref : CtorRef} {branches : List (Pattern × Expr A)} {body : Expr A}
    (found : findBranch ref branches = some body) :
    ∃ pattern, pattern.ctor = ref ∧ (pattern, body) ∈ branches := by
  simp only [findBranch, Option.map_eq_some_iff] at found
  obtain ⟨⟨pattern, body'⟩, find, rfl⟩ := found
  have := List.find?_some find
  simp at this
  exact ⟨pattern, this, List.mem_of_find?_eq_some find⟩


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

theorem anns_mapAnn (f : A → B) (expr : Expr A) : (expr.mapAnn f).anns = expr.anns.map f := by
  induction expr with
  | «match» scrutinee branches ih ihs =>
      have hbranches := annsBranches_mapAnnBranches (f := f) (branches := branches)
        fun branch mem => ihs branch mem
      rw [Expr.mapAnn, Expr.anns, Expr.anns, ih, hbranches, List.map_append]
  | lit _ | primOp _ | ctor _ | var _ | versioned _ => rfl
  | lambda param mode body ih =>
      cases param <;> simp [Expr.mapAnn, Expr.anns, ih]
  | app fn arg lent via ihf iha ihdb =>
      cases via with
      | none => simp [Expr.mapAnn, Expr.anns, ihf, iha, List.map_append]
      | some db => simp [Expr.mapAnn, Expr.anns, ihf, iha, ihdb db rfl, List.map_append]
  | letIn ann rhs body ihr ihb =>
      cases ann with
      | none => simp [Expr.mapAnn, Expr.anns, ihr, ihb, List.map_append]
      | some a => simp [Expr.mapAnn, Expr.anns, ihr, ihb, List.map_append, PolyAnn.map]
  | fix self body ih =>
      cases self <;> simp [Expr.mapAnn, Expr.anns, ih]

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

private theorem option_bind_some_eq_some {α γ : Type} {o : Option α} {g : α → γ} {c : γ} :
    (o >>= fun a => some (g a)) = some c ↔ ∃ a, o = some a ∧ g a = c := by
  cases o <;> simp [eq_comm]

private theorem option_bind2_some {α β γ : Type} {o1 : Option α} {o2 : Option β}
    {g : α → β → γ} {c : γ} :
    (o1 >>= fun x => o2 >>= fun y => some (g x y)) = some c ↔
      ∃ x y, o1 = some x ∧ o2 = some y ∧ g x y = c := by
  cases o1 <;> cases o2 <;> simp [eq_comm]

private theorem option_bind3_some {α β γ δ : Type} {o1 : Option α} {o2 : Option β} {o3 : Option γ}
    {g : α → β → γ → δ} {c : δ} :
    (o1 >>= fun x => o2 >>= fun y => o3 >>= fun z => some (g x y z)) = some c ↔
      ∃ x y z, o1 = some x ∧ o2 = some y ∧ o3 = some z ∧ g x y z = c := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp [eq_comm]

/-- The branch-list form of `traverseAnn_eq_none_iff`. -/
private theorem traverseAnnBranches_eq_none_iff {f : Ty V → Option SemTy}
    {branches : List (Pattern × Expr (Ty V))}
    (hbranch : ∀ branch ∈ branches,
      branch.2.traverseAnn f = none ↔ ∃ ann ∈ branch.2.anns, f ann = none) :
    Expr.traverseAnnBranches f branches = none ↔
      ∃ ann ∈ Expr.annsBranches branches, f ann = none := by
  induction branches with
  | nil => simp [Expr.traverseAnnBranches, Expr.annsBranches]
  | cons branch rest ihrest =>
      obtain ⟨pattern, body⟩ := branch
      have ih := ihrest fun branch mem => hbranch branch (List.mem_cons_of_mem _ mem)
      have hstep : Expr.traverseAnnBranches f ((pattern, body) :: rest) =
          (body.traverseAnn f >>= fun b =>
            Expr.traverseAnnBranches f rest >>= fun bs => some ((pattern, b) :: bs)) := rfl
      rw [hstep, Ty.option_bind2_none, hbranch (pattern, body) (by simp), ih,
        show Expr.annsBranches ((pattern, body) :: rest) = body.anns ++ Expr.annsBranches rest by
          simp only [Expr.annsBranches_eq, List.flatMap_cons],
        Ty.exists_mem_append]

private theorem traverseAnn_eq_none_iff {f : Ty V → Option SemTy} :
    ∀ (expr : Expr (Ty V)), expr.traverseAnn f = none ↔ ∃ ann ∈ expr.anns, f ann = none := by
  intro expr
  induction expr with
  | «match» scrutinee branches ih ihs =>
      have hbranches := traverseAnnBranches_eq_none_iff (f := f) (branches := branches)
        fun branch mem => ihs branch mem
      rw [Expr.traverseAnn, Ty.option_bind2_none, ih, hbranches, Expr.anns, Ty.exists_mem_append]
  | lit _ | primOp _ | ctor _ | var _ | versioned _ => simp [Expr.traverseAnn, Expr.anns]
  | lambda param mode body ih =>
      cases param with
      | none =>
          simp only [Expr.traverseAnn, Expr.anns]
          rw [Ty.option_bind_some_eq_none, ih]
      | some a =>
          simp only [Expr.traverseAnn, Expr.anns]
          rw [Ty.option_bind2_none, ih, List.exists_mem_cons_iff]
  | app fn arg lent via ihf iha ihdb =>
      cases via with
      | none =>
          simp only [Expr.traverseAnn, Expr.anns, Ty.option_bind2_none, ihf, iha,
            Ty.exists_mem_append]
      | some db =>
          simp only [Expr.traverseAnn, Expr.anns, Ty.option_bind3_none, ihf, iha, ihdb db rfl,
            Ty.exists_mem_append]
          simp only [or_assoc, or_comm, or_left_comm]
  | letIn ann rhs body ihr ihb =>
      cases ann with
      | none =>
          simp only [Expr.traverseAnn, Expr.anns, Ty.option_bind2_none, ihr, ihb,
            Ty.exists_mem_append]
      | some a =>
          simp only [Expr.traverseAnn, Expr.anns, Ty.option_bind3_none, ihr, ihb,
            List.exists_mem_cons_iff, Ty.exists_mem_append]
  | fix self body ih =>
      cases self with
      | none =>
          simp only [Expr.traverseAnn, Expr.anns]
          rw [Ty.option_bind_some_eq_none, ih]
      | some a =>
          simp only [Expr.traverseAnn, Expr.anns]
          rw [Ty.option_bind2_none, ih, List.exists_mem_cons_iff]

/-- The branch-list form of `traverseAnn_eq_some_iff`. -/
private theorem traverseAnnBranches_eq_some_iff {f : Ty V → Option SemTy} {r : SemTy → Ty V}
    {branches : List (Pattern × Expr (Ty V))}
    (hbranch : ∀ branch ∈ branches, ∀ el : Elab,
      branch.2.traverseAnn f = some el ↔ branch.2 = el.mapAnn r) :
    ∀ ys : List (Pattern × Elab),
      Expr.traverseAnnBranches f branches = some ys ↔ branches = Expr.mapAnnBranches r ys := by
  induction branches with
  | nil =>
      intro ys
      rw [Expr.mapAnnBranches_eq]
      simp [Expr.traverseAnnBranches]
  | cons branch rest ihrest =>
      obtain ⟨pattern, body⟩ := branch
      have hhead : ∀ el : Elab, body.traverseAnn f = some el ↔ body = el.mapAnn r :=
        hbranch (pattern, body) (by simp)
      have hrest := ihrest fun branch mem => hbranch branch (List.mem_cons_of_mem _ mem)
      have hstep : Expr.traverseAnnBranches f ((pattern, body) :: rest) =
          (body.traverseAnn f >>= fun b =>
            Expr.traverseAnnBranches f rest >>= fun bs => some ((pattern, b) :: bs)) := rfl
      intro ys
      constructor
      · intro h
        rw [hstep] at h
        obtain ⟨b, bs, hb, hbs, rfl⟩ := option_bind2_some.mp h
        rw [(hhead b).mp hb, (hrest bs).mp hbs]
        simp only [Expr.mapAnnBranches_eq, List.map_cons]
      · intro h
        cases ys with
        | nil =>
            rw [Expr.mapAnnBranches_eq, List.map_nil] at h
            cases h
        | cons y ys' =>
            rw [Expr.mapAnnBranches_eq, List.map_cons, List.cons.injEq] at h
            obtain ⟨hpair, htail⟩ := h
            have hbody : body = y.2.mapAnn r := congrArg Prod.snd hpair
            have hpat : pattern = y.1 := congrArg Prod.fst hpair
            have htail' : rest = Expr.mapAnnBranches r ys' := by
              simpa only [Expr.mapAnnBranches_eq] using htail
            rw [hstep, (hhead y.2).mpr hbody, (hrest ys').mpr htail', hpat]
            rfl

/-- `traverseAnn` inverts `mapAnn`: mapping a complete elaboration and then
reading its annotations back gives it again. -/
private theorem traverseAnn_mapAnn {f : Ty V → Option SemTy} {r : SemTy → Ty V}
    (hf : ∀ (ty : Ty V) (sem : SemTy), f ty = some sem ↔ ty = r sem) :
    ∀ (el : Expr SemTy), (el.mapAnn r).traverseAnn f = some el := by
  intro el
  induction el using Expr.induction with
  | lit _ | primOp _ | ctor _ | var _ | versioned _ => rfl
  | lambda param mode body ih =>
      cases param with
      | none => simp [Expr.mapAnn, Expr.traverseAnn, ih]
      | some a =>
          simp [Expr.mapAnn, Expr.traverseAnn, (hf (r a) a).mpr rfl, ih]
  | app fn arg lent via ihf iha ihdb =>
      cases via with
      | none => simp [Expr.mapAnn, Expr.traverseAnn, ihf, iha]
      | some db => simp [Expr.mapAnn, Expr.traverseAnn, ihf, iha, ihdb db rfl]
  | letIn ann rhs body ihr ihb =>
      cases ann with
      | none => simp [Expr.mapAnn, Expr.traverseAnn, ihr, ihb]
      | some a =>
          simp [Expr.mapAnn, Expr.traverseAnn, PolyAnn.map,
            (hf (r a.body) a.body).mpr rfl, ihr, ihb]
  | fix self body ih =>
      cases self with
      | none => simp [Expr.mapAnn, Expr.traverseAnn, ih]
      | some a => simp [Expr.mapAnn, Expr.traverseAnn, (hf (r a) a).mpr rfl, ih]
  | «match» scrutinee branches ih ihs =>
      have hlist : ∀ (bs : List (Pattern × Expr SemTy)),
          (∀ branch ∈ bs, (branch.2.mapAnn r).traverseAnn f = some branch.2) →
          Expr.traverseAnnBranches f
            (bs.map fun branch => (branch.1, branch.2.mapAnn r)) = some bs := by
        intro bs
        induction bs with
        | nil => intro _; rfl
        | cons branch rest ihrest =>
            intro hbody
            obtain ⟨pattern, body⟩ := branch
            simp [List.map_cons, Expr.traverseAnnBranches,
              hbody (pattern, body) (by simp),
              ihrest (fun branch mem => hbody branch (List.mem_cons_of_mem _ mem))]
      have hbranches : Expr.traverseAnnBranches f
          (List.map (fun branch => (branch.1, branch.2.mapAnn r)) branches) = some branches :=
        hlist branches (fun branch mem => ihs branch mem)
      simp [Expr.mapAnn, Expr.traverseAnn, ih, hbranches]

private theorem traverseAnn_eq_some_iff {f : Ty V → Option SemTy} {r : SemTy → Ty V}
    (hf : ∀ (ty : Ty V) (sem : SemTy), f ty = some sem ↔ ty = r sem) :
    ∀ (expr : Expr (Ty V)) (el : Elab),
      expr.traverseAnn f = some el ↔ expr = el.mapAnn r := by
  intro expr
  induction expr with
  | «match» scrutinee branches ih ihs =>
      intro el
      constructor
      · intro h
        rw [Expr.traverseAnn] at h
        obtain ⟨s, bs, hs, hbs, rfl⟩ := option_bind2_some.mp h
        have hscrutinee : scrutinee = s.mapAnn r := (ih s).mp hs
        have hbranches : branches = Expr.mapAnnBranches r bs :=
          (traverseAnnBranches_eq_some_iff (f := f) (r := r) (branches := branches)
            (fun branch mem => ihs branch mem) bs).mp hbs
        simp only [Expr.mapAnn, hscrutinee, hbranches]
      · intro h
        rw [h]
        exact traverseAnn_mapAnn hf el
  | lit l | primOp l | ctor l | var l | versioned l =>
      intro el
      constructor
      · intro h
        rw [Expr.traverseAnn] at h
        obtain rfl := (Option.some.inj h).symm
        simp [Expr.mapAnn]
      · intro h
        rw [h]
        exact traverseAnn_mapAnn hf el
  | lambda param mode body ih =>
      intro el
      cases param with
      | none =>
          constructor
          · intro h
            rw [Expr.traverseAnn] at h
            obtain ⟨e, hb, he⟩ := option_bind_some_eq_some.mp h
            have hbody : body = e.mapAnn r := (ih e).mp hb
            subst he
            simp [Expr.mapAnn, hbody]
          · intro h
            rw [h]
            exact traverseAnn_mapAnn hf el
      | some a =>
          constructor
          · intro h
            rw [Expr.traverseAnn] at h
            obtain ⟨x, y, ha, hb, he⟩ := option_bind2_some.mp h
            have hax : a = r x := (hf a x).mp ha
            have hbody : body = y.mapAnn r := (ih y).mp hb
            subst he
            simp [Expr.mapAnn, hax, hbody]
          · intro h
            rw [h]
            exact traverseAnn_mapAnn hf el
  | app fn arg lent via ihf iha ihdb =>
      intro el
      cases via with
      | none =>
          constructor
          · intro h
            rw [Expr.traverseAnn] at h
            obtain ⟨x, y, hx, hy, he⟩ := option_bind2_some.mp h
            have hfn : fn = x.mapAnn r := (ihf x).mp hx
            have harg : arg = y.mapAnn r := (iha y).mp hy
            subst he
            simp [Expr.mapAnn, hfn, harg]
          · intro h
            rw [h]
            exact traverseAnn_mapAnn hf el
      | some db =>
          constructor
          · intro h
            rw [Expr.traverseAnn] at h
            obtain ⟨x, y, z, hx, hy, hz, he⟩ := option_bind3_some.mp h
            have hfn : fn = x.mapAnn r := (ihf x).mp hx
            have harg : arg = y.mapAnn r := (iha y).mp hy
            have hd : db = z.mapAnn r := (ihdb db rfl z).mp hz
            subst he
            simp [Expr.mapAnn, hfn, harg, hd]
          · intro h
            rw [h]
            exact traverseAnn_mapAnn hf el
  | letIn ann rhs body ihr ihb =>
      intro el
      cases ann with
      | none =>
          constructor
          · intro h
            rw [Expr.traverseAnn] at h
            obtain ⟨x, y, hx, hy, he⟩ := option_bind2_some.mp h
            have hr : rhs = x.mapAnn r := (ihr x).mp hx
            have hb : body = y.mapAnn r := (ihb y).mp hy
            subst he
            simp [Expr.mapAnn, hr, hb]
          · intro h
            rw [h]
            exact traverseAnn_mapAnn hf el
      | some a =>
          cases a with
          | mk ar ef bd =>
            constructor
            · intro h
              rw [Expr.traverseAnn] at h
              obtain ⟨x, y, z, ha, hr, hb, he⟩ := option_bind3_some.mp h
              have hbd : bd = r x := (hf bd x).mp ha
              have hrhs : rhs = y.mapAnn r := (ihr y).mp hr
              have hbody : body = z.mapAnn r := (ihb z).mp hb
              subst he
              simp [Expr.mapAnn, PolyAnn.map, hbd, hrhs, hbody]
            · intro h
              rw [h]
              exact traverseAnn_mapAnn hf el
  | fix self body ih =>
      intro el
      cases self with
      | none =>
          constructor
          · intro h
            rw [Expr.traverseAnn] at h
            obtain ⟨e, hb, he⟩ := option_bind_some_eq_some.mp h
            have hbody : body = e.mapAnn r := (ih e).mp hb
            subst he
            simp [Expr.mapAnn, hbody]
          · intro h
            rw [h]
            exact traverseAnn_mapAnn hf el
      | some a =>
          constructor
          · intro h
            rw [Expr.traverseAnn] at h
            obtain ⟨x, y, ha, hb, he⟩ := option_bind2_some.mp h
            have hax : a = r x := (hf a x).mp ha
            have hbody : body = y.mapAnn r := (ih y).mp hb
            subst he
            simp [Expr.mapAnn, hax, hbody]
          · intro h
            rw [h]
            exact traverseAnn_mapAnn hf el

theorem traverseAnn_ground_eq_some {expr : Expr (Ty V)} {elaboration : Elab} :
    expr.traverseAnn Ty.ground = some elaboration ↔ expr = elaboration.mapAnn Ty.lift :=
  traverseAnn_eq_some_iff (f := Ty.ground) (r := Ty.lift)
    (fun _ _ => Ty.ground_eq_some) expr elaboration

theorem traverseAnn_ground_eq_none {expr : Expr (Ty V)} :
    expr.traverseAnn Ty.ground = none ↔ ∃ ann ∈ expr.anns, ann.vars ≠ [] := by
  simp only [traverseAnn_eq_none_iff, Ty.ground_eq_none]

end Expr

namespace Template

/-- A completed annotation's type determines the annotation's scope. -/
theorem Matches.wf {template : Template} {ty : SemTy} (fits : template.Matches ty)
    (wf : ty.WF k) : template.WF k := by
  obtain ⟨holes, effectHoles, h⟩ := fits
  rw [← h] at wf
  exact (Ty.scoped_of_bind wf).1

/-- An annotation matches any realization of itself. -/
theorem matches_bind {template : Template} (f : String → SemTy) (g : String → SemEff) :
    template.Matches (template.bind f g) :=
  ⟨f, g, rfl⟩

end Template

end EPL
