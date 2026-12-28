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

Modes are not recursive, so their analogues (`Mode.subst_subst`, ...) are
proved by cases, ahead of the `mutual` block that uses them.

`Ty.vars` lists the flexible variables of a type in *all* positions (a type
variable of a version inside an effect counts). Where it matters which map
replaces a variable, the lemmas use `Ty.typeVars`, `Ty.effectVars` and
`Ty.modeVars`, which split the variables by the position they occur in.

Substitution under a scheme's binders is not capture-avoiding (`bvar`s are
not shifted), so the lemmas that push a substitution through `instantiate`
ask the substituted images to be free of `bvar`s (`Scoped _ 0 0`). Images are
always semantic types well-formed at some depth, so this always holds.
-/

namespace EPL

namespace Eff

/-- `Ty.substRigids` on an effect. -/
def substRigids (f : Nat → Ty V) (g : Nat → Eff V) (h : Nat → Mode V) (effect : Eff V) : Eff V :=
  effect.subst (.rigids f g h)

/-- `Ty.instantiate` on an effect. -/
def instantiate (args : List (Ty V)) (effects : List (Eff V)) (modes : List (Mode V))
    (effect : Eff V) : Eff V :=
  effect.subst (.instantiate args effects modes)

/-- `Ty.closeRigids` on an effect. -/
def closeRigids (k n m p : Nat) (effect : Eff V) : Eff V :=
  effect.substRigids (fun l => if k ≤ l ∧ l < k + n then .bvar (l - k) else .rigid l)
    (fun l => if k + n ≤ l ∧ l < k + n + m then .bvar (l - k - n) else .rigid l)
    (fun l => if k + n + m ≤ l ∧ l < k + n + m + p then .bvar (l - k - n - m) else .rigid l)

end Eff

namespace Mode

/-- `Ty.bind` on a mode. -/
def bind (mode : Mode V) (f : V → Ty W) (g : V → Eff W) (h : V → Mode W) : Mode W :=
  mode.subst (.ofVars f g h)

/-- `Ty.substRigids` on a mode. -/
def substRigids (f : Nat → Ty V) (g : Nat → Eff V) (h : Nat → Mode V) (mode : Mode V) : Mode V :=
  mode.subst (.rigids f g h)

/-- `Ty.instantiate` on a mode. -/
def instantiate (args : List (Ty V)) (effects : List (Eff V)) (modes : List (Mode V))
    (mode : Mode V) : Mode V :=
  mode.subst (.instantiate args effects modes)

/-- `Ty.closeRigids` on a mode. -/
def closeRigids (k n m p : Nat) (mode : Mode V) : Mode V :=
  mode.substRigids (fun l => if k ≤ l ∧ l < k + n then .bvar (l - k) else .rigid l)
    (fun l => if k + n ≤ l ∧ l < k + n + m then .bvar (l - k - n) else .rigid l)
    (fun l => if k + n + m ≤ l ∧ l < k + n + m + p then .bvar (l - k - n - m) else .rigid l)

end Mode

/-- `Ty.BlockScoped` on a mode: mode rigid levels are below `k` or inside the
mode block `[k + n + m, k + n + m + p)`. -/
def Mode.BlockScoped (k n m p : Nat) : Mode V → Prop
  | .borrow | .own | .var _ => True
  | .bvar _ => False
  | .rigid level => level < k ∨ (k + n + m ≤ level ∧ level < k + n + m + p)

mutual
/-- Block scoping: the form of a type obtained by opening a scheme at depth
`k`. Type rigid levels are below `k + n`; effect rigid levels are below `k`
or inside the effect block `[k + n, k + n + m)`; mode rigid levels are below
`k` or inside the mode block `[k + n + m, k + n + m + p)`. No bound
variables. -/
def Ty.BlockScoped (k n m p : Nat) : Ty V → Prop
  | .prim _ | .con _ | .var _ => True
  | .arrow domain mode effect codomain =>
      domain.BlockScoped k n m p ∧ mode.BlockScoped k n m p ∧ effect.BlockScoped k n m p ∧
        codomain.BlockScoped k n m p
  | .app function argument =>
      function.BlockScoped k n m p ∧ argument.BlockScoped k n m p
  | .bvar _ => False
  | .rigid level => level < k + n

/-- `Ty.BlockScoped` on an effect. -/
def Eff.BlockScoped (k n m p : Nat) : Eff V → Prop
  | .pure | .var _ => True
  | .reads version => version.BlockScoped k n m p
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

`Ty.vars` lists all flexible variables; `Ty.typeVars`, `Ty.effectVars` and
`Ty.modeVars` split them by the position they occur in, so that a lemma can say
which of the three maps of a bind acts on a given variable. -/

theorem Mode.subst_subst (σ : Subst U V) (τ : Subst V W) (mode : Mode U) :
    (mode.subst σ).subst τ = mode.subst (σ.comp τ) := by
  cases mode <;> rfl

mutual
theorem subst_subst (σ : Subst U V) (τ : Subst V W) (ty : Ty U) :
    (ty.subst σ).subst τ = ty.subst (σ.comp τ) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ | var _ => rfl
  | arrow domain mode effect codomain =>
      simp only [Ty.subst, subst_subst σ τ domain, Mode.subst_subst σ τ mode,
        Eff.subst_subst σ τ effect, subst_subst σ τ codomain]
  | app domain codomain =>
      simp only [Ty.subst, subst_subst σ τ domain, subst_subst σ τ codomain]

theorem Eff.subst_subst (σ : Subst U V) (τ : Subst V W) (effect : Eff U) :
    (effect.subst σ).subst τ = effect.subst (σ.comp τ) := by
  cases effect with
  | pure | bvar _ | rigid _ | var _ => rfl
  | reads version =>
      simp only [Eff.subst, subst_subst σ τ version]
end

theorem Mode.subst_id (mode : Mode V) : mode.subst Subst.id = mode := by
  cases mode <;> rfl

mutual
theorem subst_id (ty : Ty V) : ty.subst Subst.id = ty := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ | var _ => rfl
  | arrow domain mode effect codomain =>
      simp only [Ty.subst, subst_id domain, Mode.subst_id mode, Eff.subst_id effect,
        subst_id codomain]
  | app domain codomain =>
      simp only [Ty.subst, subst_id domain, subst_id codomain]

theorem Eff.subst_id (effect : Eff V) : effect.subst Subst.id = effect := by
  cases effect with
  | pure | bvar _ | rigid _ | var _ => rfl
  | reads version =>
      simp only [Eff.subst, subst_id version]
end

theorem Mode.subst_congr {σ τ : Subst V W} {mode : Mode V} (inScope : mode.Scoped rigids modes)
    (onModeBvar : ∀ i < modes, σ.modeBvar i = τ.modeBvar i)
    (onModeRigid : ∀ l < rigids, σ.modeRigid l = τ.modeRigid l)
    (onModeVar : ∀ v ∈ mode.vars, σ.modeVar v = τ.modeVar v) :
    mode.subst σ = mode.subst τ := by
  cases mode with
  | borrow | own => rfl
  | bvar index => exact onModeBvar index inScope
  | rigid level => exact onModeRigid level inScope
  | var v => exact onModeVar v (by simp [Mode.vars])

/- Substitutions that agree on the variables a type mentions agree on it. -/
mutual
-- (type law; its effect analogue follows)
theorem subst_congr {σ τ : Subst V W} {ty : Ty V}
    (inScope : ty.Scoped rigids binders effects modes)
    (onBvar : ∀ i < binders, σ.bvar i = τ.bvar i)
    (onRigid : ∀ l < rigids, σ.rigid l = τ.rigid l)
    (onVar : ∀ v ∈ ty.vars, σ.var v = τ.var v)
    (onEffBvar : ∀ i < effects, σ.effBvar i = τ.effBvar i)
    (onEffRigid : ∀ l < rigids, σ.effRigid l = τ.effRigid l)
    (onEffVar : ∀ v ∈ ty.vars, σ.effVar v = τ.effVar v)
    (onModeBvar : ∀ i < modes, σ.modeBvar i = τ.modeBvar i)
    (onModeRigid : ∀ l < rigids, σ.modeRigid l = τ.modeRigid l)
    (onModeVar : ∀ v ∈ ty.vars, σ.modeVar v = τ.modeVar v) :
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
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      have hm : mode.subst σ = mode.subst τ :=
        Mode.subst_congr inScope.2.1 onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      have he : effect.subst σ = effect.subst τ :=
        Eff.subst_congr inScope.2.2.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      have hc : codomain.subst σ = codomain.subst τ :=
        subst_congr inScope.2.2.2 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      simp only [Ty.subst, hd, hm, he, hc]
  | app domain codomain =>
      have hd : domain.subst σ = domain.subst τ :=
        subst_congr inScope.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      have hc : codomain.subst σ = codomain.subst τ :=
        subst_congr inScope.2 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      simp only [Ty.subst, hd, hc]

theorem Eff.subst_congr {σ τ : Subst V W} {effect : Eff V}
    (inScope : effect.Scoped rigids binders effects modes)
    (onBvar : ∀ i < binders, σ.bvar i = τ.bvar i)
    (onRigid : ∀ l < rigids, σ.rigid l = τ.rigid l)
    (onVar : ∀ v ∈ effect.vars, σ.var v = τ.var v)
    (onEffBvar : ∀ i < effects, σ.effBvar i = τ.effBvar i)
    (onEffRigid : ∀ l < rigids, σ.effRigid l = τ.effRigid l)
    (onEffVar : ∀ v ∈ effect.vars, σ.effVar v = τ.effVar v)
    (onModeBvar : ∀ i < modes, σ.modeBvar i = τ.modeBvar i)
    (onModeRigid : ∀ l < rigids, σ.modeRigid l = τ.modeRigid l)
    (onModeVar : ∀ v ∈ effect.vars, σ.modeVar v = τ.modeVar v) :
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
          (fun v hv => onEffVar v (by simp [Eff.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Eff.vars, hv]))
      simp only [Eff.subst, hv]
end

theorem Mode.subst_ext {σ τ : Subst V W} {mode : Mode V}
    (onModeBvar : ∀ i, σ.modeBvar i = τ.modeBvar i)
    (onModeRigid : ∀ l, σ.modeRigid l = τ.modeRigid l)
    (onModeVar : ∀ v ∈ mode.vars, σ.modeVar v = τ.modeVar v) :
    mode.subst σ = mode.subst τ := by
  cases mode with
  | borrow | own => rfl
  | bvar index => exact onModeBvar index
  | rigid level => exact onModeRigid level
  | var v => exact onModeVar v (by simp [Mode.vars])

/- `subst_congr` for a type of unknown scope. -/
mutual
theorem subst_ext {σ τ : Subst V W} {ty : Ty V}
    (onBvar : ∀ i, σ.bvar i = τ.bvar i) (onRigid : ∀ l, σ.rigid l = τ.rigid l)
    (onVar : ∀ v ∈ ty.vars, σ.var v = τ.var v)
    (onEffBvar : ∀ i, σ.effBvar i = τ.effBvar i)
    (onEffRigid : ∀ l, σ.effRigid l = τ.effRigid l)
    (onEffVar : ∀ v ∈ ty.vars, σ.effVar v = τ.effVar v)
    (onModeBvar : ∀ i, σ.modeBvar i = τ.modeBvar i)
    (onModeRigid : ∀ l, σ.modeRigid l = τ.modeRigid l)
    (onModeVar : ∀ v ∈ ty.vars, σ.modeVar v = τ.modeVar v) :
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
          onModeBvar onModeRigid (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      have hm : mode.subst σ = mode.subst τ :=
        Mode.subst_ext onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      have he : effect.subst σ = effect.subst τ :=
        Eff.subst_ext onBvar onRigid (fun v hv => onVar v (by simp [Ty.vars, hv]))
          onEffBvar onEffRigid (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
          onModeBvar onModeRigid (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      have hc : codomain.subst σ = codomain.subst τ :=
        subst_ext onBvar onRigid (fun v hv => onVar v (by simp [Ty.vars, hv]))
          onEffBvar onEffRigid (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
          onModeBvar onModeRigid (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      simp only [Ty.subst, hd, hm, he, hc]
  | app domain codomain =>
      have hd : domain.subst σ = domain.subst τ :=
        subst_ext onBvar onRigid (fun v hv => onVar v (by simp [Ty.vars, hv]))
          onEffBvar onEffRigid (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
          onModeBvar onModeRigid (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      have hc : codomain.subst σ = codomain.subst τ :=
        subst_ext onBvar onRigid (fun v hv => onVar v (by simp [Ty.vars, hv]))
          onEffBvar onEffRigid (fun v hv => onEffVar v (by simp [Ty.vars, hv]))
          onModeBvar onModeRigid (fun v hv => onModeVar v (by simp [Ty.vars, hv]))
      simp only [Ty.subst, hd, hc]

theorem Eff.subst_ext {σ τ : Subst V W} {effect : Eff V}
    (onBvar : ∀ i, σ.bvar i = τ.bvar i) (onRigid : ∀ l, σ.rigid l = τ.rigid l)
    (onVar : ∀ v ∈ effect.vars, σ.var v = τ.var v)
    (onEffBvar : ∀ i, σ.effBvar i = τ.effBvar i)
    (onEffRigid : ∀ l, σ.effRigid l = τ.effRigid l)
    (onEffVar : ∀ v ∈ effect.vars, σ.effVar v = τ.effVar v)
    (onModeBvar : ∀ i, σ.modeBvar i = τ.modeBvar i)
    (onModeRigid : ∀ l, σ.modeRigid l = τ.modeRigid l)
    (onModeVar : ∀ v ∈ effect.vars, σ.modeVar v = τ.modeVar v) :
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
          onModeBvar onModeRigid (fun v hv => onModeVar v (by simp [Eff.vars, hv]))
      simp only [Eff.subst, hv]
end

theorem Mode.scoped_subst {σ : Subst V W} {mode : Mode V} (inScope : mode.Scoped rigids modes)
    (onModeBvar : ∀ i < modes, (σ.modeBvar i).Scoped rigids' modes')
    (onModeRigid : ∀ l < rigids, (σ.modeRigid l).Scoped rigids' modes')
    (onModeVar : ∀ v ∈ mode.vars, (σ.modeVar v).Scoped rigids' modes') :
    (mode.subst σ).Scoped rigids' modes' := by
  cases mode with
  | borrow | own => trivial
  | bvar index => exact onModeBvar index inScope
  | rigid level => exact onModeRigid level inScope
  | var v => exact onModeVar v (by simp [Mode.vars])

mutual
theorem scoped_subst {σ : Subst V W} {ty : Ty V} (inScope : ty.Scoped rigids binders effects modes)
    (onBvar : ∀ i < binders, (σ.bvar i).Scoped rigids' binders' effects' modes')
    (onRigid : ∀ l < rigids, (σ.rigid l).Scoped rigids' binders' effects' modes')
    (onVar : ∀ v ∈ ty.vars, (σ.var v).Scoped rigids' binders' effects' modes')
    (onEffBvar : ∀ i < effects, (σ.effBvar i).Scoped rigids' binders' effects' modes')
    (onEffRigid : ∀ l < rigids, (σ.effRigid l).Scoped rigids' binders' effects' modes')
    (onEffVar : ∀ v ∈ ty.vars, (σ.effVar v).Scoped rigids' binders' effects' modes')
    (onModeBvar : ∀ i < modes, (σ.modeBvar i).Scoped rigids' modes')
    (onModeRigid : ∀ l < rigids, (σ.modeRigid l).Scoped rigids' modes')
    (onModeVar : ∀ v ∈ ty.vars, (σ.modeVar v).Scoped rigids' modes') :
    (ty.subst σ).Scoped rigids' binders' effects' modes' := by
  cases ty with
  | prim _ | con _ => trivial
  | bvar index => exact onBvar index inScope
  | rigid level => exact onRigid level inScope
  | var v => exact onVar v (by simp [Ty.vars])
  | arrow domain mode effect codomain =>
      exact ⟨scoped_subst inScope.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv])),
        Mode.scoped_subst inScope.2.1 onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv])),
        Eff.scoped_subst inScope.2.2.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv])),
        scoped_subst inScope.2.2.2 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv]))⟩
  | app domain codomain =>
      exact ⟨scoped_subst inScope.1 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv])),
        scoped_subst inScope.2 onBvar onRigid
          (fun v hv => onVar v (by simp [Ty.vars, hv])) onEffBvar onEffRigid
          (fun v hv => onEffVar v (by simp [Ty.vars, hv])) onModeBvar onModeRigid
          (fun v hv => onModeVar v (by simp [Ty.vars, hv]))⟩

theorem Eff.scoped_subst {σ : Subst V W} {effect : Eff V}
    (inScope : effect.Scoped rigids binders effects modes)
    (onBvar : ∀ i < binders, (σ.bvar i).Scoped rigids' binders' effects' modes')
    (onRigid : ∀ l < rigids, (σ.rigid l).Scoped rigids' binders' effects' modes')
    (onVar : ∀ v ∈ effect.vars, (σ.var v).Scoped rigids' binders' effects' modes')
    (onEffBvar : ∀ i < effects, (σ.effBvar i).Scoped rigids' binders' effects' modes')
    (onEffRigid : ∀ l < rigids, (σ.effRigid l).Scoped rigids' binders' effects' modes')
    (onEffVar : ∀ v ∈ effect.vars, (σ.effVar v).Scoped rigids' binders' effects' modes')
    (onModeBvar : ∀ i < modes, (σ.modeBvar i).Scoped rigids' modes')
    (onModeRigid : ∀ l < rigids, (σ.modeRigid l).Scoped rigids' modes')
    (onModeVar : ∀ v ∈ effect.vars, (σ.modeVar v).Scoped rigids' modes') :
    (effect.subst σ).Scoped rigids' binders' effects' modes' := by
  cases effect with
  | pure => trivial
  | bvar index => exact onEffBvar index inScope
  | rigid level => exact onEffRigid level inScope
  | var v => exact onEffVar v (by simp [Eff.vars])
  | reads version =>
      exact scoped_subst inScope onBvar onRigid
        (fun v hv => onVar v (by simp [Eff.vars, hv])) onEffBvar onEffRigid
        (fun v hv => onEffVar v (by simp [Eff.vars, hv])) onModeBvar onModeRigid
        (fun v hv => onModeVar v (by simp [Eff.vars, hv]))
end

theorem Mode.Scoped.mono {mode : Mode V} (inScope : mode.Scoped rigids modes)
    (rigidsLe : rigids ≤ rigids') (modesLe : modes ≤ modes') :
    mode.Scoped rigids' modes' := by
  cases mode with
  | borrow | own | var _ => trivial
  | bvar index => exact Nat.lt_of_lt_of_le inScope modesLe
  | rigid level => exact Nat.lt_of_lt_of_le inScope rigidsLe

mutual
theorem Scoped.mono {ty : Ty V} (inScope : ty.Scoped rigids binders effects modes)
    (rigidsLe : rigids ≤ rigids') (bindersLe : binders ≤ binders')
    (effectsLe : effects ≤ effects') (modesLe : modes ≤ modes') :
    ty.Scoped rigids' binders' effects' modes' := by
  cases ty with
  | prim _ | con _ | var _ => trivial
  | bvar index => exact Nat.lt_of_lt_of_le inScope bindersLe
  | rigid level => exact Nat.lt_of_lt_of_le inScope rigidsLe
  | arrow domain mode effect codomain =>
      exact ⟨Scoped.mono inScope.1 rigidsLe bindersLe effectsLe modesLe,
        Mode.Scoped.mono inScope.2.1 rigidsLe modesLe,
        Eff.Scoped.mono inScope.2.2.1 rigidsLe bindersLe effectsLe modesLe,
        Scoped.mono inScope.2.2.2 rigidsLe bindersLe effectsLe modesLe⟩
  | app domain codomain =>
      exact ⟨Scoped.mono inScope.1 rigidsLe bindersLe effectsLe modesLe,
        Scoped.mono inScope.2 rigidsLe bindersLe effectsLe modesLe⟩

theorem Eff.Scoped.mono {effect : Eff V} (inScope : effect.Scoped rigids binders effects modes)
    (rigidsLe : rigids ≤ rigids') (bindersLe : binders ≤ binders')
    (effectsLe : effects ≤ effects') (modesLe : modes ≤ modes') :
    effect.Scoped rigids' binders' effects' modes' := by
  cases effect with
  | pure | var _ => trivial
  | bvar index => exact Nat.lt_of_lt_of_le inScope effectsLe
  | rigid level => exact Nat.lt_of_lt_of_le inScope rigidsLe
  | reads version =>
      exact Scoped.mono inScope rigidsLe bindersLe effectsLe modesLe
end

theorem Mode.mem_vars_bind {mode : Mode V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    {w : W} : w ∈ (mode.bind f g h).vars ↔ ∃ v ∈ mode.vars, w ∈ (h v).vars := by
  cases mode <;> simp [Mode.bind, Mode.subst, Ty.Subst.ofVars, Mode.vars]

mutual
theorem mem_vars_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W} {w : W} :
    w ∈ (ty.bind f g h).vars ↔
      (∃ v ∈ ty.typeVars, w ∈ (f v).vars) ∨ (∃ v ∈ ty.effectVars, w ∈ (g v).vars) ∨
        (∃ v ∈ ty.modeVars, w ∈ (h v).vars) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.vars, Ty.typeVars, Ty.effectVars, Ty.modeVars]
  | var v =>
      simp [Ty.bind, Ty.subst, Ty.Subst.ofVars, Ty.vars, Ty.typeVars, Ty.effectVars, Ty.modeVars]
  | arrow domain mode effect codomain =>
      change w ∈ ((domain.bind f g h).vars ++ (mode.bind f g h).vars ++
          (effect.bind f g h).vars ++ (codomain.bind f g h).vars) ↔
        (∃ v ∈ domain.typeVars ++ effect.typeVars ++ codomain.typeVars, w ∈ (f v).vars) ∨
        (∃ v ∈ domain.effectVars ++ effect.effectVars ++ codomain.effectVars, w ∈ (g v).vars) ∨
        (∃ v ∈ domain.modeVars ++ mode.vars ++ effect.modeVars ++ codomain.modeVars,
          w ∈ (h v).vars)
      rw [List.mem_append, List.mem_append, List.mem_append, mem_vars_bind, Mode.mem_vars_bind,
        Eff.mem_vars_bind, mem_vars_bind]
      simp only [exists_mem_append]
      exact iff_of_eq (by ac_rfl)
  | app domain codomain =>
      change w ∈ ((domain.bind f g h).vars ++ (codomain.bind f g h).vars) ↔
        (∃ v ∈ domain.typeVars ++ codomain.typeVars, w ∈ (f v).vars) ∨
        (∃ v ∈ domain.effectVars ++ codomain.effectVars, w ∈ (g v).vars) ∨
        (∃ v ∈ domain.modeVars ++ codomain.modeVars, w ∈ (h v).vars)
      rw [List.mem_append, mem_vars_bind, mem_vars_bind]
      simp only [exists_mem_append]
      exact iff_of_eq (by ac_rfl)

theorem Eff.mem_vars_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    {w : W} :
    w ∈ (effect.bind f g h).vars ↔
      (∃ v ∈ effect.typeVars, w ∈ (f v).vars) ∨ (∃ v ∈ effect.effectVars, w ∈ (g v).vars) ∨
        (∃ v ∈ effect.modeVars, w ∈ (h v).vars) := by
  cases effect with
  | pure | bvar _ | rigid _ =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.vars, Eff.typeVars, Eff.effectVars,
        Eff.modeVars]
  | var v =>
      simp [Eff.bind, Eff.subst, Ty.Subst.ofVars, Eff.vars, Eff.typeVars, Eff.effectVars,
        Eff.modeVars]
  | reads version =>
      change w ∈ (version.bind f g h).vars ↔
        (∃ v ∈ version.typeVars, w ∈ (f v).vars) ∨
        (∃ v ∈ version.effectVars, w ∈ (g v).vars) ∨
        (∃ v ∈ version.modeVars, w ∈ (h v).vars)
      exact mem_vars_bind
end

theorem bind_bind (ty : Ty U) (f : U → Ty V) (g : U → Eff V) (h : U → Mode V)
    (f' : V → Ty W) (g' : V → Eff W) (h' : V → Mode W) :
    (ty.bind f g h).bind f' g' h' =
      ty.bind (fun u => (f u).bind f' g' h') (fun u => (g u).bind f' g' h')
        (fun u => (h u).bind f' g' h') :=
  Ty.subst_subst (.ofVars f g h) (.ofVars f' g' h') ty

theorem bind_var (ty : Ty V) : ty.bind .var .var .var = ty :=
  Ty.subst_id ty

theorem Mode.bind_congr {mode : Mode V} {f f' : V → Ty W} {g g' : V → Eff W}
    {h h' : V → Mode W} (agreeMode : ∀ v ∈ mode.vars, h v = h' v) :
    mode.bind f g h = mode.bind f' g' h' := by
  cases mode with
  | borrow | own | bvar _ | rigid _ => rfl
  | var v => exact agreeMode v (by simp [Mode.vars])

mutual
theorem bind_congr {ty : Ty V} {f f' : V → Ty W} {g g' : V → Eff W} {h h' : V → Mode W}
    (agree : ∀ v ∈ ty.typeVars, f v = f' v)
    (agreeEff : ∀ v ∈ ty.effectVars, g v = g' v)
    (agreeMode : ∀ v ∈ ty.modeVars, h v = h' v) :
    ty.bind f g h = ty.bind f' g' h' := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ => rfl
  | var v =>
      exact agree v (by simp [Ty.typeVars])
  | arrow domain mode effect codomain =>
      change Ty.arrow (domain.bind f g h) (mode.bind f g h) (effect.bind f g h)
          (codomain.bind f g h) =
        Ty.arrow (domain.bind f' g' h') (mode.bind f' g' h') (effect.bind f' g' h')
          (codomain.bind f' g' h')
      rw [bind_congr (ty := domain) (fun v hv => agree v (by simp [Ty.typeVars, hv]))
          (fun v hv => agreeEff v (by simp [Ty.effectVars, hv]))
          (fun v hv => agreeMode v (by simp [Ty.modeVars, hv])),
        Mode.bind_congr (mode := mode) (fun v hv => agreeMode v (by simp [Ty.modeVars, hv])),
        Eff.bind_congr (effect := effect) (fun v hv => agree v (by simp [Ty.typeVars, hv]))
          (fun v hv => agreeEff v (by simp [Ty.effectVars, hv]))
          (fun v hv => agreeMode v (by simp [Ty.modeVars, hv])),
        bind_congr (ty := codomain) (fun v hv => agree v (by simp [Ty.typeVars, hv]))
          (fun v hv => agreeEff v (by simp [Ty.effectVars, hv]))
          (fun v hv => agreeMode v (by simp [Ty.modeVars, hv]))]
  | app domain codomain =>
      change Ty.app (domain.bind f g h) (codomain.bind f g h) =
        Ty.app (domain.bind f' g' h') (codomain.bind f' g' h')
      rw [bind_congr (ty := domain) (fun v hv => agree v (by simp [Ty.typeVars, hv]))
          (fun v hv => agreeEff v (by simp [Ty.effectVars, hv]))
          (fun v hv => agreeMode v (by simp [Ty.modeVars, hv])),
        bind_congr (ty := codomain) (fun v hv => agree v (by simp [Ty.typeVars, hv]))
          (fun v hv => agreeEff v (by simp [Ty.effectVars, hv]))
          (fun v hv => agreeMode v (by simp [Ty.modeVars, hv]))]

theorem Eff.bind_congr {effect : Eff V} {f f' : V → Ty W} {g g' : V → Eff W}
    {h h' : V → Mode W}
    (agree : ∀ v ∈ effect.typeVars, f v = f' v)
    (agreeEff : ∀ v ∈ effect.effectVars, g v = g' v)
    (agreeMode : ∀ v ∈ effect.modeVars, h v = h' v) :
    effect.bind f g h = effect.bind f' g' h' := by
  cases effect with
  | pure | bvar _ | rigid _ => rfl
  | var v =>
      exact agreeEff v (by simp [Eff.effectVars])
  | reads version =>
      change Eff.reads (version.bind f g h) = Eff.reads (version.bind f' g' h')
      rw [bind_congr (ty := version) (fun v hv => agree v (by simp [Eff.typeVars, hv]))
        (fun v hv => agreeEff v (by simp [Eff.effectVars, hv]))
        (fun v hv => agreeMode v (by simp [Eff.modeVars, hv]))]
end

theorem Mode.scoped_bind {mode : Mode V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (inScope : mode.Scoped rigids modes)
    (modeImages : ∀ v ∈ mode.vars, (h v).Scoped rigids modes) :
    (mode.bind f g h).Scoped rigids modes := by
  cases mode with
  | borrow | own | bvar _ | rigid _ => exact inScope
  | var v => exact modeImages v (by simp [Mode.vars])

mutual
theorem scoped_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (inScope : ty.Scoped rigids binders effects modes)
    (images : ∀ v ∈ ty.typeVars, (f v).Scoped rigids binders effects modes)
    (effectImages : ∀ v ∈ ty.effectVars, (g v).Scoped rigids binders effects modes)
    (modeImages : ∀ v ∈ ty.modeVars, (h v).Scoped rigids modes) :
    (ty.bind f g h).Scoped rigids binders effects modes := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ => exact inScope
  | var v => exact images v (by simp [Ty.typeVars])
  | arrow domain mode effect codomain =>
      exact ⟨scoped_bind inScope.1 (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv])),
        Mode.scoped_bind inScope.2.1 (fun v hv => modeImages v (by simp [Ty.modeVars, hv])),
        Eff.scoped_bind inScope.2.2.1 (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv])),
        scoped_bind inScope.2.2.2 (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv]))⟩
  | app domain codomain =>
      exact ⟨scoped_bind inScope.1 (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv])),
        scoped_bind inScope.2 (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv]))⟩

theorem Eff.scoped_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (inScope : effect.Scoped rigids binders effects modes)
    (images : ∀ v ∈ effect.typeVars, (f v).Scoped rigids binders effects modes)
    (effectImages : ∀ v ∈ effect.effectVars, (g v).Scoped rigids binders effects modes)
    (modeImages : ∀ v ∈ effect.modeVars, (h v).Scoped rigids modes) :
    (effect.bind f g h).Scoped rigids binders effects modes := by
  cases effect with
  | pure | bvar _ | rigid _ => exact inScope
  | var v => exact effectImages v (by simp [Eff.effectVars])
  | reads version =>
      exact scoped_bind inScope (fun v hv => images v (by simp [Eff.typeVars, hv]))
        (fun v hv => effectImages v (by simp [Eff.effectVars, hv]))
        (fun v hv => modeImages v (by simp [Eff.modeVars, hv]))
end

theorem Mode.scoped_of_bind {mode : Mode V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (inScope : (mode.bind f g h).Scoped rigids modes) :
    mode.Scoped rigids modes ∧ (∀ v ∈ mode.vars, (h v).Scoped rigids modes) := by
  cases mode with
  | borrow | own => exact ⟨trivial, fun v hv => by simp [Mode.vars] at hv⟩
  | bvar _ | rigid _ => exact ⟨inScope, fun v hv => by simp [Mode.vars] at hv⟩
  | var v =>
      refine ⟨trivial, fun w hw => ?_⟩
      simp [Mode.vars] at hw
      subst hw
      exact inScope

mutual
/-- A bind keeps bound and rigid variables and embeds every image, so the
scope of the result bounds the scope of the type and of every image. -/
theorem scoped_of_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (inScope : (ty.bind f g h).Scoped rigids binders effects modes) :
    ty.Scoped rigids binders effects modes ∧
      (∀ v ∈ ty.typeVars, (f v).Scoped rigids binders effects modes) ∧
      (∀ v ∈ ty.effectVars, (g v).Scoped rigids binders effects modes) ∧
      (∀ v ∈ ty.modeVars, (h v).Scoped rigids modes) := by
  cases ty with
  | prim _ | con _ =>
      refine ⟨trivial, ?_, ?_, ?_⟩
      · intro v hv
        simp [Ty.typeVars] at hv
      · intro v hv
        simp [Ty.effectVars] at hv
      · intro v hv
        simp [Ty.modeVars] at hv
  | bvar _ | rigid _ =>
      refine ⟨inScope, ?_, ?_, ?_⟩
      · intro v hv
        simp [Ty.typeVars] at hv
      · intro v hv
        simp [Ty.effectVars] at hv
      · intro v hv
        simp [Ty.modeVars] at hv
  | var v =>
      refine ⟨trivial, ?_, ?_, ?_⟩
      · intro w hw
        simp [Ty.typeVars] at hw
        subst hw
        exact inScope
      · intro w hw
        simp [Ty.effectVars] at hw
      · intro w hw
        simp [Ty.modeVars] at hw
  | arrow domain mode effect codomain =>
      obtain ⟨hd1, hd2, hd3, hd4⟩ := scoped_of_bind inScope.1
      obtain ⟨hm1, hm2⟩ := Mode.scoped_of_bind inScope.2.1
      obtain ⟨he1, he2, he3, he4⟩ := Eff.scoped_of_bind inScope.2.2.1
      obtain ⟨hc1, hc2, hc3, hc4⟩ := scoped_of_bind inScope.2.2.2
      refine ⟨⟨hd1, hm1, he1, hc1⟩, ?_, ?_, ?_⟩
      · intro v hv
        simp only [Ty.typeVars, List.mem_append] at hv
        rcases hv with (hv | hv) | hv
        · exact hd2 v hv
        · exact he2 v hv
        · exact hc2 v hv
      · intro v hv
        simp only [Ty.effectVars, List.mem_append] at hv
        rcases hv with (hv | hv) | hv
        · exact hd3 v hv
        · exact he3 v hv
        · exact hc3 v hv
      · intro v hv
        simp only [Ty.modeVars, List.mem_append] at hv
        rcases hv with ((hv | hv) | hv) | hv
        · exact hd4 v hv
        · exact hm2 v hv
        · exact he4 v hv
        · exact hc4 v hv
  | app domain codomain =>
      obtain ⟨hd1, hd2, hd3, hd4⟩ := scoped_of_bind inScope.1
      obtain ⟨hc1, hc2, hc3, hc4⟩ := scoped_of_bind inScope.2
      refine ⟨⟨hd1, hc1⟩, ?_, ?_, ?_⟩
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
      · intro v hv
        simp only [Ty.modeVars, List.mem_append] at hv
        rcases hv with hv | hv
        · exact hd4 v hv
        · exact hc4 v hv

theorem Eff.scoped_of_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (inScope : (effect.bind f g h).Scoped rigids binders effects modes) :
    effect.Scoped rigids binders effects modes ∧
      (∀ v ∈ effect.typeVars, (f v).Scoped rigids binders effects modes) ∧
      (∀ v ∈ effect.effectVars, (g v).Scoped rigids binders effects modes) ∧
      (∀ v ∈ effect.modeVars, (h v).Scoped rigids modes) := by
  cases effect with
  | pure =>
      refine ⟨trivial, ?_, ?_, ?_⟩
      · intro v hv
        simp [Eff.typeVars] at hv
      · intro v hv
        simp [Eff.effectVars] at hv
      · intro v hv
        simp [Eff.modeVars] at hv
  | bvar _ | rigid _ =>
      refine ⟨inScope, ?_, ?_, ?_⟩
      · intro v hv
        simp [Eff.typeVars] at hv
      · intro v hv
        simp [Eff.effectVars] at hv
      · intro v hv
        simp [Eff.modeVars] at hv
  | var v =>
      refine ⟨trivial, ?_, ?_, ?_⟩
      · intro w hw
        simp [Eff.typeVars] at hw
      · intro w hw
        simp [Eff.effectVars] at hw
        subst hw
        exact inScope
      · intro w hw
        simp [Eff.modeVars] at hw
  | reads version =>
      obtain ⟨hv1, hv2, hv3, hv4⟩ := scoped_of_bind inScope
      exact ⟨hv1, hv2, hv3, hv4⟩
end

theorem Mode.bind_eq_bind_vars {mode : Mode V} {f f' : V → Ty W} {g g' : V → Eff W}
    {h h' : V → Mode W} (equal : mode.bind f g h = mode.bind f' g' h') :
    ∀ v ∈ mode.vars, h v = h' v := by
  cases mode with
  | borrow | own | bvar _ | rigid _ => intro v hv; simp [Mode.vars] at hv
  | var v =>
      intro w hw
      simp [Mode.vars] at hw
      subst hw
      exact equal

mutual
/-- If two binds agree, the maps agree on every variable of the type. -/
theorem bind_eq_bind_vars {ty : Ty V} {f f' : V → Ty W} {g g' : V → Eff W}
    {h h' : V → Mode W} (equal : ty.bind f g h = ty.bind f' g' h') :
    (∀ v ∈ ty.typeVars, f v = f' v) ∧ (∀ v ∈ ty.effectVars, g v = g' v) ∧
      (∀ v ∈ ty.modeVars, h v = h' v) := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ =>
      refine ⟨?_, ?_, ?_⟩
      · intro v hv; simp [Ty.typeVars] at hv
      · intro v hv; simp [Ty.effectVars] at hv
      · intro v hv; simp [Ty.modeVars] at hv
  | var v =>
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        simp [Ty.typeVars] at hw
        subst hw
        exact equal
      · intro w hw
        simp [Ty.effectVars] at hw
      · intro w hw
        simp [Ty.modeVars] at hw
  | arrow domain mode effect codomain =>
      simp only [Ty.bind, Ty.subst] at equal
      injection equal with hd hm he hc
      obtain ⟨hd1, hd2, hd3⟩ := bind_eq_bind_vars (ty := domain) (f := f) (f' := f') (g := g)
        (g' := g') (h := h) (h' := h') hd
      have hm1 := Mode.bind_eq_bind_vars (mode := mode) (f := f) (f' := f') (g := g)
        (g' := g') (h := h) (h' := h') hm
      obtain ⟨he1, he2, he3⟩ := Eff.bind_eq_bind_vars (effect := effect) (f := f) (f' := f')
        (g := g) (g' := g') (h := h) (h' := h') he
      obtain ⟨hc1, hc2, hc3⟩ := bind_eq_bind_vars (ty := codomain) (f := f) (f' := f') (g := g)
        (g' := g') (h := h) (h' := h') hc
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        simp only [Ty.typeVars, List.mem_append] at hv
        rcases hv with (hv | hv) | hv
        · exact hd1 v hv
        · exact he1 v hv
        · exact hc1 v hv
      · intro v hv
        simp only [Ty.effectVars, List.mem_append] at hv
        rcases hv with (hv | hv) | hv
        · exact hd2 v hv
        · exact he2 v hv
        · exact hc2 v hv
      · intro v hv
        simp only [Ty.modeVars, List.mem_append] at hv
        rcases hv with ((hv | hv) | hv) | hv
        · exact hd3 v hv
        · exact hm1 v hv
        · exact he3 v hv
        · exact hc3 v hv
  | app domain codomain =>
      simp only [Ty.bind, Ty.subst] at equal
      injection equal with hd hc
      obtain ⟨hd1, hd2, hd3⟩ := bind_eq_bind_vars (ty := domain) (f := f) (f' := f') (g := g)
        (g' := g') (h := h) (h' := h') hd
      obtain ⟨hc1, hc2, hc3⟩ := bind_eq_bind_vars (ty := codomain) (f := f) (f' := f') (g := g)
        (g' := g') (h := h) (h' := h') hc
      refine ⟨?_, ?_, ?_⟩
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
      · intro v hv
        simp only [Ty.modeVars, List.mem_append] at hv
        rcases hv with hv | hv
        · exact hd3 v hv
        · exact hc3 v hv

theorem Eff.bind_eq_bind_vars {effect : Eff V} {f f' : V → Ty W} {g g' : V → Eff W}
    {h h' : V → Mode W} (equal : effect.bind f g h = effect.bind f' g' h') :
    (∀ v ∈ effect.typeVars, f v = f' v) ∧ (∀ v ∈ effect.effectVars, g v = g' v) ∧
      (∀ v ∈ effect.modeVars, h v = h' v) := by
  cases effect with
  | pure | bvar _ | rigid _ =>
      refine ⟨?_, ?_, ?_⟩
      · intro v hv; simp [Eff.typeVars] at hv
      · intro v hv; simp [Eff.effectVars] at hv
      · intro v hv; simp [Eff.modeVars] at hv
  | var v =>
      refine ⟨?_, ?_, ?_⟩
      · intro w hw; simp [Eff.typeVars] at hw
      · intro w hw
        simp [Eff.effectVars] at hw
        subst hw
        exact equal
      · intro w hw; simp [Eff.modeVars] at hw
  | reads version =>
      simp only [Eff.bind, Eff.subst] at equal
      injection equal with hv
      exact bind_eq_bind_vars (ty := version) (f := f) (f' := f') (g := g) (g' := g')
        (h := h) (h' := h') hv
end

theorem Mode.vars_lift (mode : SemMode) : (mode.lift : Mode V).vars = [] := by
  cases mode with
  | var v => exact Empty.elim v
  | _ => rfl

/-- Binding a semantic mode's (absent) variables is `Mode.lift`. -/
theorem Mode.bind_empty (mode : SemMode) :
    (mode.bind Empty.elim Empty.elim Empty.elim : Mode V) = mode.lift := by
  cases mode with
  | var v => exact Empty.elim v
  | _ => rfl

mutual
theorem vars_lift (ty : SemTy) : (ty.lift : Ty V).vars = [] := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ => rfl
  | var v => exact Empty.elim v
  | arrow domain mode effect codomain =>
      change (domain.lift : Ty V).vars ++
        (mode.bind Empty.elim Empty.elim Empty.elim : Mode V).vars ++
        (effect.lift : Eff V).vars ++ (codomain.lift : Ty V).vars = []
      rw [vars_lift domain, Mode.bind_empty, Mode.vars_lift, Eff.vars_lift effect,
        vars_lift codomain]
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

theorem lift_bind (ty : SemTy) (f : V → Ty W) (g : V → Eff W) (h : V → Mode W) :
    (ty.lift : Ty V).bind f g h = ty.lift := by
  change (ty.bind Empty.elim Empty.elim Empty.elim).bind f g h =
    ty.bind (Empty.elim : Empty → Ty W) (Empty.elim : Empty → Eff W)
      (Empty.elim : Empty → Mode W)
  rw [Ty.bind_bind]
  exact Ty.bind_congr (fun v _ => Empty.elim v) (fun v _ => Empty.elim v)
    (fun v _ => Empty.elim v)

theorem lift_self (ty : SemTy) : (ty.lift : SemTy) = ty := by
  change ty.bind (Empty.elim : Empty → Ty Empty) Empty.elim Empty.elim = ty
  have h : ty.bind (Empty.elim : Empty → Ty Empty) (Empty.elim : Empty → Eff Empty)
      (Empty.elim : Empty → Mode Empty) =
      ty.bind (fun v => .var v) (fun v => .var v) (fun v => .var v) :=
    Ty.bind_congr (fun v _ => Empty.elim v) (fun v _ => Empty.elim v)
      (fun v _ => Empty.elim v)
  rw [h, Ty.bind_var]

theorem Mode.scoped_lift {mode : SemMode} :
    (mode.lift : Mode V).Scoped rigids modes ↔ mode.Scoped rigids modes := by
  cases mode with
  | var v => exact Empty.elim v
  | _ => rfl

mutual
theorem scoped_lift {ty : SemTy} :
    (ty.lift : Ty V).Scoped rigids binders effects modes ↔
      ty.Scoped rigids binders effects modes := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ => rfl
  | var v => exact Empty.elim v
  | arrow domain mode effect codomain =>
      change ((domain.lift : Ty V).Scoped rigids binders effects modes ∧
        (mode.bind Empty.elim Empty.elim Empty.elim : Mode V).Scoped rigids modes ∧
        (effect.lift : Eff V).Scoped rigids binders effects modes ∧
        (codomain.lift : Ty V).Scoped rigids binders effects modes) ↔
        (domain.Scoped rigids binders effects modes ∧ mode.Scoped rigids modes ∧
          effect.Scoped rigids binders effects modes ∧
          codomain.Scoped rigids binders effects modes)
      rw [Mode.bind_empty]
      exact and_congr (scoped_lift (ty := domain))
        (and_congr Mode.scoped_lift
          (and_congr (Eff.scoped_lift (effect := effect)) (scoped_lift (ty := codomain))))
  | app domain codomain =>
      change ((domain.lift : Ty V).Scoped rigids binders effects modes ∧
        (codomain.lift : Ty V).Scoped rigids binders effects modes) ↔
        (domain.Scoped rigids binders effects modes ∧
          codomain.Scoped rigids binders effects modes)
      exact and_congr (scoped_lift (ty := domain)) (scoped_lift (ty := codomain))

theorem Eff.scoped_lift {effect : SemEff} :
    (effect.lift : Eff V).Scoped rigids binders effects modes ↔
      effect.Scoped rigids binders effects modes := by
  cases effect with
  | pure | bvar _ | rigid _ => rfl
  | var v => exact Empty.elim v
  | reads version =>
      change (version.lift : Ty V).Scoped rigids binders effects modes ↔
        version.Scoped rigids binders effects modes
      exact scoped_lift (ty := version)
end

private theorem Mode.lift_ground (sem : SemMode) : (sem.lift : Mode V).ground = some sem := by
  cases sem with
  | var v => exact Empty.elim v
  | _ => rfl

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
        ((mode.bind Empty.elim Empty.elim Empty.elim : Mode V).ground >>= fun m =>
          ((e.lift : Eff V).ground >>= fun y =>
            ((c.lift : Ty V).ground >>= fun z =>
              some (Ty.arrow x m y z))))) = some (Ty.arrow d mode e c)
      rw [lift_ground d, Mode.bind_empty, Mode.lift_ground, Eff.lift_ground e, lift_ground c]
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

private theorem option_bind4_none {α β γ δ ε : Type} {o1 : Option α} {o2 : Option β}
    {o3 : Option γ} {o4 : Option δ} {g : α → β → γ → δ → ε} :
    (o1 >>= fun x => o2 >>= fun y => o3 >>= fun z => o4 >>= fun w => some (g x y z w)) = none ↔
      o1 = none ∨ o2 = none ∨ o3 = none ∨ o4 = none := by
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> simp

private theorem Mode.ground_eq_some_aux (mode : Mode V) (sem : SemMode) :
    mode.ground = some sem ↔ mode = sem.lift := by
  cases mode <;> rcases sem with _ | _ | _ | _ | ⟨⟨⟩⟩ <;> simp [Mode.ground, Mode.lift]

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
        obtain ⟨ms, hm, h3⟩ := Option.bind_eq_some_iff.mp h2
        obtain ⟨es, he, h4⟩ := Option.bind_eq_some_iff.mp h3
        obtain ⟨cs, hc, h5⟩ := Option.bind_eq_some_iff.mp h4
        obtain rfl := Option.some.inj h5
        rw [(ground_eq_some_aux d ds).mp hd, (Mode.ground_eq_some_aux mode ms).mp hm,
          (Eff.ground_eq_some_aux e es).mp he, (ground_eq_some_aux c cs).mp hc]
        change _ = Ty.arrow (ds.lift) (ms.bind Empty.elim Empty.elim Empty.elim) es.lift cs.lift
        rw [Mode.bind_empty]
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

theorem Mode.ground_eq_some {mode : Mode V} {sem : SemMode} :
    mode.ground = some sem ↔ mode = sem.lift :=
  Mode.ground_eq_some_aux mode sem

theorem ground_eq_some {ty : Ty V} {sem : SemTy} : ty.ground = some sem ↔ ty = sem.lift :=
  ground_eq_some_aux ty sem

theorem Mode.ground_eq_none {mode : Mode V} : mode.ground = none ↔ mode.vars ≠ [] := by
  cases mode <;> simp [Mode.ground, Mode.vars]

mutual
theorem ground_eq_none {ty : Ty V} : ty.ground = none ↔ ty.vars ≠ [] := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ | var _ => simp [Ty.ground, Ty.vars]
  | arrow d mode e c =>
      simp only [Ty.ground, Ty.vars, option_bind4_none, ground_eq_none, Mode.ground_eq_none,
        Eff.ground_eq_none, ne_eq, List.append_eq_nil_iff, not_and_or]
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

theorem instantiate_nil (ty : Ty V) : ty.instantiate [] [] [] = ty := by
  change ty.subst ⟨fun i => ([] : List (Ty V)).getD i (.bvar i), .rigid, .var,
    fun i => ([] : List (Eff V)).getD i (.bvar i), .rigid, .var,
    fun i => ([] : List (Mode V)).getD i (.bvar i), .rigid, .var⟩ = ty
  exact Ty.subst_id ty

/-- A mode with no bound variables is unchanged by `instantiate`. -/
private theorem Mode.instantiate_closed {mode : Mode V} {args : List (Ty V)}
    {effects : List (Eff V)} {modes : List (Mode V)} {rigids : Nat}
    (h : mode.Scoped rigids 0) : mode.instantiate args effects modes = mode := by
  cases mode with
  | borrow | own | rigid _ | var _ => rfl
  | bvar i => exact absurd h (Nat.not_lt_zero i)

mutual
/-- A type with no bound variables is unchanged by `instantiate`. -/
private theorem instantiate_closed {ty : Ty V} {args : List (Ty V)} {effects : List (Eff V)}
    {modes : List (Mode V)} {rigids : Nat} (h : ty.Scoped rigids 0 0 0) :
    ty.instantiate args effects modes = ty := by
  cases ty with
  | prim _ | con _ | rigid _ | var _ => rfl
  | bvar i => exact absurd h (Nat.not_lt_zero i)
  | arrow d mode e c =>
      change Ty.arrow (d.instantiate args effects modes) (mode.instantiate args effects modes)
        (e.instantiate args effects modes) (c.instantiate args effects modes) =
        Ty.arrow d mode e c
      rw [instantiate_closed h.1, Mode.instantiate_closed h.2.1, Eff.instantiate_closed h.2.2.1,
        instantiate_closed h.2.2.2]
  | app fn arg =>
      change Ty.app (fn.instantiate args effects modes) (arg.instantiate args effects modes) =
        Ty.app fn arg
      rw [instantiate_closed h.1, instantiate_closed h.2]

private theorem Eff.instantiate_closed {effect : Eff V} {args : List (Ty V)}
    {effects : List (Eff V)} {modes : List (Mode V)} {rigids : Nat}
    (h : effect.Scoped rigids 0 0 0) : effect.instantiate args effects modes = effect := by
  cases effect with
  | pure | rigid _ | var _ => rfl
  | bvar i => exact absurd h (Nat.not_lt_zero i)
  | reads version =>
      change Eff.reads (version.instantiate args effects modes) = Eff.reads version
      rw [instantiate_closed h]
end

private theorem getD_map_bind (args : List (Ty V)) (f : V → Ty W) (g : V → Eff W)
    (h : V → Mode W) (i : Nat) :
    (args.getD i (.bvar i)).bind f g h = (args.map (·.bind f g h)).getD i (.bvar i) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases args[i]? <;> simp [Ty.bind, Ty.subst, Ty.Subst.ofVars]

private theorem getD_map_bind_eff (effects : List (Eff V)) (f : V → Ty W) (g : V → Eff W)
    (h : V → Mode W) (i : Nat) :
    (effects.getD i (.bvar i)).bind f g h = (effects.map (·.bind f g h)).getD i (.bvar i) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases effects[i]? <;> simp [Eff.bind, Eff.subst, Ty.Subst.ofVars]

private theorem getD_map_bind_mode (modes : List (Mode V)) (f : V → Ty W) (g : V → Eff W)
    (h : V → Mode W) (i : Nat) :
    (modes.getD i (.bvar i)).bind f g h = (modes.map (·.bind f g h)).getD i (.bvar i) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases modes[i]? <;> simp [Mode.bind, Mode.subst, Ty.Subst.ofVars]

theorem instantiate_bind (args : List (Ty V)) (effects : List (Eff V)) (modes : List (Mode V))
    {ty : Ty V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (closed : ∀ v ∈ ty.vars, (f v).Scoped rigids 0 0 0)
    (closedEff : ∀ v ∈ ty.vars, (g v).Scoped rigids 0 0 0)
    (closedMode : ∀ v ∈ ty.vars, (h v).Scoped rigids 0) :
    (ty.instantiate args effects modes).bind f g h =
      (ty.bind f g h).instantiate (args.map (·.bind f g h)) (effects.map (·.bind f g h))
        (modes.map (·.bind f g h)) := by
  rw [Ty.bind, Ty.bind, Ty.instantiate, Ty.instantiate, Ty.subst_subst, Ty.subst_subst]
  refine Ty.subst_ext (fun i => getD_map_bind args f g h i) (fun _ => rfl) ?_
    (fun i => getD_map_bind_eff effects f g h i) (fun _ => rfl) ?_
    (fun i => getD_map_bind_mode modes f g h i) (fun _ => rfl) ?_
  · intro v hv
    show f v = (f v).instantiate (args.map (fun a => a.bind f g h))
      (effects.map (fun e => e.bind f g h)) (modes.map (fun m => m.bind f g h))
    exact (instantiate_closed (closed v hv)).symm
  · intro v hv
    show g v = (g v).instantiate (args.map (fun a => a.bind f g h))
      (effects.map (fun e => e.bind f g h)) (modes.map (fun m => m.bind f g h))
    exact (Eff.instantiate_closed (closedEff v hv)).symm
  · intro v hv
    show h v = (h v).instantiate (args.map (fun a => a.bind f g h))
      (effects.map (fun e => e.bind f g h)) (modes.map (fun m => m.bind f g h))
    exact (Mode.instantiate_closed (closedMode v hv)).symm

theorem Mode.instantiate_scoped {mode : Mode V} {args : List (Ty V)} {effects : List (Eff V)}
    {modes : List (Mode V)} (inScope : mode.Scoped rigids modes.length)
    (modesScoped : ∀ mode ∈ modes, mode.Scoped rigids modes') :
    (mode.instantiate args effects modes).Scoped rigids modes' := by
  cases mode with
  | borrow | own | var _ => trivial
  | bvar i =>
      show (modes.getD i (.bvar i)).Scoped rigids modes'
      rw [getD_eq_getElem inScope]
      exact modesScoped _ (List.getElem_mem inScope)
  | rigid _ => exact inScope

mutual
theorem instantiate_scoped {ty : Ty V} {args : List (Ty V)} {effects : List (Eff V)}
    {modes : List (Mode V)}
    (inScope : ty.Scoped rigids args.length effects.length modes.length)
    (argsScoped : ∀ arg ∈ args, arg.Scoped rigids binders' effects' modes')
    (effectsScoped : ∀ effect ∈ effects, effect.Scoped rigids binders' effects' modes')
    (modesScoped : ∀ mode ∈ modes, mode.Scoped rigids modes') :
    (ty.instantiate args effects modes).Scoped rigids binders' effects' modes' := by
  cases ty with
  | prim _ | con _ | var _ => trivial
  | bvar i =>
      show (args.getD i (.bvar i)).Scoped rigids binders' effects' modes'
      rw [getD_eq_getElem inScope]
      exact argsScoped _ (List.getElem_mem inScope)
  | rigid _ => exact inScope
  | arrow d mode e c =>
      exact ⟨instantiate_scoped inScope.1 argsScoped effectsScoped modesScoped,
        Mode.instantiate_scoped inScope.2.1 modesScoped,
        Eff.instantiate_scoped inScope.2.2.1 argsScoped effectsScoped modesScoped,
        instantiate_scoped inScope.2.2.2 argsScoped effectsScoped modesScoped⟩
  | app d c =>
      exact ⟨instantiate_scoped inScope.1 argsScoped effectsScoped modesScoped,
        instantiate_scoped inScope.2 argsScoped effectsScoped modesScoped⟩

theorem Eff.instantiate_scoped {effect : Eff V} {args : List (Ty V)} {effects : List (Eff V)}
    {modes : List (Mode V)}
    (inScope : effect.Scoped rigids args.length effects.length modes.length)
    (argsScoped : ∀ arg ∈ args, arg.Scoped rigids binders' effects' modes')
    (effectsScoped : ∀ effect ∈ effects, effect.Scoped rigids binders' effects' modes')
    (modesScoped : ∀ mode ∈ modes, mode.Scoped rigids modes') :
    (effect.instantiate args effects modes).Scoped rigids binders' effects' modes' := by
  cases effect with
  | pure | var _ => trivial
  | bvar i =>
      show (effects.getD i (.bvar i)).Scoped rigids binders' effects' modes'
      rw [getD_eq_getElem inScope]
      exact effectsScoped _ (List.getElem_mem inScope)
  | rigid _ => exact inScope
  | reads version =>
      exact instantiate_scoped inScope argsScoped effectsScoped modesScoped
end

theorem Mode.vars_closeRigids (k n m p : Nat) (mode : Mode V) :
    (mode.closeRigids k n m p).vars = mode.vars := by
  cases mode with
  | borrow | own | bvar _ | var _ => rfl
  | rigid level =>
      by_cases h : k + n + m ≤ level ∧ level < k + n + m + p <;>
        simp [Mode.closeRigids, Mode.substRigids, Ty.Subst.rigids, Mode.subst, Mode.vars, h]

mutual
theorem vars_closeRigids (k n m p : Nat) (ty : Ty V) :
    (ty.closeRigids k n m p).vars = ty.vars := by
  cases ty with
  | prim _ | con _ | bvar _ | var _ => rfl
  | rigid level =>
      by_cases h : k ≤ level ∧ level < k + n <;>
        simp [Ty.closeRigids, Ty.substRigids, Ty.Subst.rigids, Ty.subst, Ty.vars, h]
  | arrow d mode e c =>
      change ((d.closeRigids k n m p).vars ++ (mode.closeRigids k n m p).vars ++
        (e.closeRigids k n m p).vars ++ (c.closeRigids k n m p).vars) =
        d.vars ++ mode.vars ++ e.vars ++ c.vars
      rw [vars_closeRigids, Mode.vars_closeRigids, Eff.vars_closeRigids, vars_closeRigids]
  | app d c =>
      change ((d.closeRigids k n m p).vars ++ (c.closeRigids k n m p).vars) = d.vars ++ c.vars
      rw [vars_closeRigids, vars_closeRigids]

theorem Eff.vars_closeRigids (k n m p : Nat) (effect : Eff V) :
    (effect.closeRigids k n m p).vars = effect.vars := by
  cases effect with
  | pure | bvar _ | var _ => rfl
  | rigid level =>
      by_cases h : k + n ≤ level ∧ level < k + n + m <;>
        simp [Eff.closeRigids, Eff.substRigids, Ty.Subst.rigids, Eff.subst, Eff.vars, h]
  | reads version =>
      change (version.closeRigids k n m p).vars = version.vars
      exact vars_closeRigids k n m p version
end

theorem substRigids_wf {ty : Ty V} {f : Nat → Ty V} {g : Nat → Eff V} {h : Nat → Mode V}
    (wf : ty.WF k) (images : ∀ l < k, (f l).WF k') (effectImages : ∀ l < k, (g l).WF k')
    (modeImages : ∀ l < k, (h l).WF k') :
    (ty.substRigids f g h).WF k' :=
  Ty.scoped_subst (rigids := k) (binders := 0) (effects := 0) (modes := 0)
    (rigids' := k') (binders' := 0) (effects' := 0) (modes' := 0)
    wf (fun i hi => absurd hi (Nat.not_lt_zero i)) images (fun _ _ => trivial)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) effectImages (fun _ _ => trivial)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) modeImages (fun _ _ => trivial)

/-- Closing rigid levels absent from a mode leaves it unchanged. -/
private theorem Mode.closeRigids_closed {mode : Mode V} (h : mode.WF k) (n m p : Nat) :
    mode.closeRigids k n m p = mode := by
  cases mode with
  | borrow | own | bvar _ | var _ => rfl
  | rigid level =>
      have hlt : level < k := h
      have hnot : ¬ (k + n + m ≤ level ∧ level < k + n + m + p) := by omega
      simp [Mode.closeRigids, Mode.substRigids, Ty.Subst.rigids, Mode.subst, hnot]

mutual
/-- Closing rigid levels absent from a type leaves it unchanged. -/
private theorem closeRigids_closed {ty : Ty V} (h : ty.WF k) (n m p : Nat) :
    ty.closeRigids k n m p = ty := by
  cases ty with
  | prim _ | con _ | bvar _ | var _ => rfl
  | rigid level =>
      have hlt : level < k := h
      have hnot : ¬ (k ≤ level ∧ level < k + n) := by omega
      simp [Ty.closeRigids, Ty.substRigids, Ty.Subst.rigids, Ty.subst, hnot]
  | arrow d mode e c =>
      change Ty.arrow (d.closeRigids k n m p) (mode.closeRigids k n m p)
        (e.closeRigids k n m p) (c.closeRigids k n m p) = Ty.arrow d mode e c
      rw [closeRigids_closed h.1, Mode.closeRigids_closed h.2.1, Eff.closeRigids_closed h.2.2.1,
        closeRigids_closed h.2.2.2]
  | app d c =>
      change Ty.app (d.closeRigids k n m p) (c.closeRigids k n m p) = Ty.app d c
      rw [closeRigids_closed h.1, closeRigids_closed h.2]

private theorem Eff.closeRigids_closed {effect : Eff V} (h : effect.WF k) (n m p : Nat) :
    effect.closeRigids k n m p = effect := by
  cases effect with
  | pure | bvar _ | var _ => rfl
  | rigid level =>
      have hlt : level < k := h
      have hnot : ¬ (k + n ≤ level ∧ level < k + n + m) := by omega
      simp [Eff.closeRigids, Eff.substRigids, Ty.Subst.rigids, Eff.subst, hnot]
  | reads version =>
      change Eff.reads (version.closeRigids k n m p) = Eff.reads version
      rw [closeRigids_closed h]
end

/-- `Ty.closeRigids_bind` on a mode. -/
theorem Mode.closeRigids_bind {mode : Mode V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (modeImages : ∀ v ∈ mode.vars, (h v).WF k) :
    (mode.closeRigids k n m p).bind f g h = (mode.bind f g h).closeRigids k n m p := by
  cases mode with
  | borrow | own | bvar _ => rfl
  | rigid level =>
      by_cases hl : k + n + m ≤ level ∧ level < k + n + m + p <;>
        simp [Mode.closeRigids, Mode.substRigids, Mode.bind, Mode.subst, Ty.Subst.rigids,
          Ty.Subst.ofVars, hl]
  | var v =>
      show h v = (h v).closeRigids k n m p
      exact (Mode.closeRigids_closed (modeImages v (by simp [Mode.vars])) n m p).symm

mutual
/-- Closing a block commutes with a bind whose images do not mention the
block. -/
theorem closeRigids_bind {ty : Ty V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (images : ∀ v ∈ ty.typeVars, (f v).WF k)
    (effectImages : ∀ v ∈ ty.effectVars, (g v).WF k)
    (modeImages : ∀ v ∈ ty.modeVars, (h v).WF k) :
    (ty.closeRigids k n m p).bind f g h = (ty.bind f g h).closeRigids k n m p := by
  cases ty with
  | prim _ | con _ | bvar _ => rfl
  | rigid level =>
      by_cases hl : k ≤ level ∧ level < k + n <;>
        simp [Ty.closeRigids, Ty.substRigids, Ty.bind, Ty.subst, Ty.Subst.rigids,
          Ty.Subst.ofVars, hl]
  | var v =>
      show f v = (f v).closeRigids k n m p
      exact (closeRigids_closed (images v (by simp [Ty.typeVars])) n m p).symm
  | arrow d mode e c =>
      change Ty.arrow ((d.closeRigids k n m p).bind f g h)
        ((mode.closeRigids k n m p).bind f g h) ((e.closeRigids k n m p).bind f g h)
        ((c.closeRigids k n m p).bind f g h) =
        Ty.arrow ((d.bind f g h).closeRigids k n m p) ((mode.bind f g h).closeRigids k n m p)
          ((e.bind f g h).closeRigids k n m p) ((c.bind f g h).closeRigids k n m p)
      rw [closeRigids_bind (ty := d) (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv])),
        Mode.closeRigids_bind (mode := mode)
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv])),
        Eff.closeRigids_bind (effect := e) (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv])),
        closeRigids_bind (ty := c) (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv]))]
  | app d c =>
      change Ty.app ((d.closeRigids k n m p).bind f g h) ((c.closeRigids k n m p).bind f g h) =
        Ty.app ((d.bind f g h).closeRigids k n m p) ((c.bind f g h).closeRigids k n m p)
      rw [closeRigids_bind (ty := d) (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv])),
        closeRigids_bind (ty := c) (fun v hv => images v (by simp [Ty.typeVars, hv]))
          (fun v hv => effectImages v (by simp [Ty.effectVars, hv]))
          (fun v hv => modeImages v (by simp [Ty.modeVars, hv]))]

theorem Eff.closeRigids_bind {effect : Eff V} {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (images : ∀ v ∈ effect.typeVars, (f v).WF k)
    (effectImages : ∀ v ∈ effect.effectVars, (g v).WF k)
    (modeImages : ∀ v ∈ effect.modeVars, (h v).WF k) :
    (effect.closeRigids k n m p).bind f g h = (effect.bind f g h).closeRigids k n m p := by
  cases effect with
  | pure | bvar _ => rfl
  | rigid level =>
      by_cases hl : k + n ≤ level ∧ level < k + n + m <;>
        simp [Eff.closeRigids, Eff.substRigids, Eff.bind, Eff.subst, Ty.Subst.rigids,
          Ty.Subst.ofVars, hl]
  | var v =>
      show g v = (g v).closeRigids k n m p
      exact (Eff.closeRigids_closed (effectImages v (by simp [Eff.effectVars])) n m p).symm
  | reads version =>
      change Eff.reads ((version.closeRigids k n m p).bind f g h) =
        Eff.reads ((version.bind f g h).closeRigids k n m p)
      rw [closeRigids_bind (ty := version) (fun w hw => images w (by simp [Eff.typeVars, hw]))
        (fun w hw => effectImages w (by simp [Eff.effectVars, hw]))
        (fun w hw => modeImages w (by simp [Eff.modeVars, hw]))]
end

end Ty

/-- Rigid levels below `k` are kept; level `k + i` becomes `args[i]`. -/
def blockSubst (k : Nat) (args : List (Ty V)) : Nat → Ty V :=
  fun l => if l < k then .rigid l else args.getD (l - k) (.rigid l)

/-- Effect analogue of `blockSubst`: effect levels below `k` are kept, level
`k + i` becomes `effects[i]`. For a scheme opened at depth `d`, its effect
levels start at `k = d + arity`. -/
def blockSubstEff (k : Nat) (effects : List (Eff V)) : Nat → Eff V :=
  fun l => if l < k then .rigid l else effects.getD (l - k) (.rigid l)

/-- Mode analogue of `blockSubst`: mode levels below `k` are kept, level
`k + i` becomes `modes[i]`. For a scheme opened at depth `d`, its mode levels
start at `k = d + arity + effects`. -/
def blockSubstMode (k : Nat) (modes : List (Mode V)) : Nat → Mode V :=
  fun l => if l < k then .rigid l else modes.getD (l - k) (.rigid l)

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

/-- The mode analogue of `blockSubst_add`. -/
private theorem blockSubstMode_add {k i : Nat} {modes : List (Mode V)} {g : Nat → Mode V}
    (h : i < modes.length) :
    (if k + i < k then g (k + i) else modes.getD (k + i - k) (.rigid (k + i))) =
      modes.getD i (.bvar i) := by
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

/-- Levels below `k` are untouched by `blockSubstMode`. -/
private theorem blockSubstMode_lt {k l : Nat} {modes : List (Mode V)} (h : l < k) :
    blockSubstMode k modes l = .rigid l := by
  unfold blockSubstMode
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

private theorem rigidBlock_bind (k n : Nat) (f : V → Ty W) (g : V → Eff W) (h : V → Mode W) :
    (rigidBlock k n).map (·.bind f g h) = (rigidBlock k n : List (Ty W)) := by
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

private theorem effRigidBlock_bind (k n : Nat) (f : V → Ty W) (g : V → Eff W) (h : V → Mode W) :
    (effRigidBlock k n).map (·.bind f g h) = (effRigidBlock k n : List (Eff W)) := by
  simp [effRigidBlock, Eff.bind, Eff.subst, Ty.Subst.ofVars]

private theorem modeRigidBlock_length (k n : Nat) :
    (modeRigidBlock k n : List (Mode V)).length = n := by
  simp [modeRigidBlock]

private theorem modeRigidBlock_getD {k n i : Nat} {d : Mode V} (h : i < n) :
    (modeRigidBlock k n).getD i d = .rigid (k + i) := by
  simp only [modeRigidBlock, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

private theorem modeRigidBlock_mem {k n : Nat} {mode : Mode V} :
    mode ∈ modeRigidBlock k n ↔ ∃ i, i < n ∧ mode = .rigid (k + i) := by
  simp only [modeRigidBlock, List.mem_map, List.mem_range]
  constructor <;> rintro ⟨i, hi, rfl⟩ <;> exact ⟨i, hi, rfl⟩

/-- Every member of a mode rigid block is a rigid variable below `k + n`. -/
private theorem modeRigidBlock_wf {k n : Nat} {mode : Mode V} (h : mode ∈ modeRigidBlock k n) :
    mode.WF (k + n) := by
  rw [modeRigidBlock_mem] at h
  obtain ⟨i, hi, rfl⟩ := h
  show k + i < k + n
  omega

private theorem modeRigidBlock_bind (k n : Nat) (f : V → Ty W) (g : V → Eff W)
    (h : V → Mode W) :
    (modeRigidBlock k n).map (·.bind f g h) = (modeRigidBlock k n : List (Mode W)) := by
  simp [modeRigidBlock, Mode.bind, Mode.subst, Ty.Subst.ofVars]

namespace Scheme

theorem skolemize_wf {scheme : Scheme V} (wf : scheme.WF k) :
    (scheme.skolemize k).WF (k + scheme.depth) := by
  show (scheme.body.instantiate (rigidBlock k scheme.arity)
    (effRigidBlock (k + scheme.arity) scheme.effects)
    (modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes)).Scoped
      (k + scheme.depth) 0 0 0
  refine Ty.instantiate_scoped (rigids := k + scheme.depth) (binders' := 0) (effects' := 0)
    (modes' := 0) ?_ ?_ ?_ ?_
  · rw [rigidBlock_length, effRigidBlock_length, modeRigidBlock_length, Scheme.depth]
    exact Ty.Scoped.mono wf (by omega) (by omega) (by omega) (by omega)
  · exact fun _ harg => Ty.Scoped.mono (rigidBlock_wf (n := scheme.arity) harg)
      (by simp only [Scheme.depth]; omega) (le_refl _) (le_refl _) (le_refl _)
  · exact fun _ heff => Ty.Eff.Scoped.mono
      (effRigidBlock_wf (k := k + scheme.arity) (n := scheme.effects) heff)
      (by simp only [Scheme.depth]; omega) (le_refl _) (le_refl _) (le_refl _)
  · exact fun _ hmode => Ty.Mode.Scoped.mono
      (modeRigidBlock_wf (k := k + scheme.arity + scheme.effects) (n := scheme.modes) hmode)
      (by simp only [Scheme.depth]; omega) (le_refl _)

theorem inst_wf {scheme : Scheme V} (args : List (Ty V)) (effects : List (Eff V))
    (modes : List (Mode V)) (wf : scheme.WF k) (le : k ≤ k')
    (length : args.length = scheme.arity) (effectsLength : effects.length = scheme.effects)
    (modesLength : modes.length = scheme.modes)
    (argsWF : ∀ arg ∈ args, arg.WF k') (effectsWF : ∀ effect ∈ effects, effect.WF k')
    (modesWF : ∀ mode ∈ modes, mode.WF k') :
    (scheme.inst args effects modes).WF k' := by
  show (scheme.body.instantiate args effects modes).Scoped k' 0 0 0
  refine Ty.instantiate_scoped (rigids := k') (binders' := 0) (effects' := 0) (modes' := 0)
    ?_ ?_ ?_ ?_
  · rw [length, effectsLength, modesLength]
    exact Ty.Scoped.mono wf le (le_refl _) (le_refl _) (le_refl _)
  · exact argsWF
  · exact effectsWF
  · exact modesWF

/-- The generic instance is an instance, one block deeper. -/
theorem skolemize_instance (scheme : Scheme V) (k : Nat) :
    scheme.Instance (k + scheme.depth) (scheme.skolemize k) :=
  ⟨rigidBlock k scheme.arity, effRigidBlock (k + scheme.arity) scheme.effects,
    modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes,
    rigidBlock_length k scheme.arity, effRigidBlock_length (k + scheme.arity) scheme.effects,
    modeRigidBlock_length (k + scheme.arity + scheme.effects) scheme.modes,
    fun _ harg => Ty.Scoped.mono (rigidBlock_wf (k := k) (n := scheme.arity) harg)
      (by simp only [Scheme.depth]; omega) (le_refl _) (le_refl _) (le_refl _),
    fun _ heff => Ty.Eff.Scoped.mono
      (effRigidBlock_wf (k := k + scheme.arity) (n := scheme.effects) heff)
      (by simp only [Scheme.depth]; omega) (le_refl _) (le_refl _) (le_refl _),
    fun _ hmode => Ty.Mode.Scoped.mono
      (modeRigidBlock_wf (k := k + scheme.arity + scheme.effects) (n := scheme.modes) hmode)
      (by simp only [Scheme.depth]; omega) (le_refl _),
    rfl⟩

theorem Instance.mono {scheme : Scheme V} {ty : Ty V} (inst : scheme.Instance k ty)
    (le : k ≤ k') : scheme.Instance k' ty := by
  obtain ⟨args, effects, modes, length, effectsLength, modesLength, wf, effectsWF, modesWF,
    h⟩ := inst
  exact ⟨args, effects, modes, length, effectsLength, modesLength,
    fun arg harg => Ty.Scoped.mono (wf arg harg) le (le_refl _) (le_refl _) (le_refl _),
    fun effect heffect => Ty.Eff.Scoped.mono (effectsWF effect heffect) le (le_refl _)
      (le_refl _) (le_refl _),
    fun mode hmode => Ty.Mode.Scoped.mono (modesWF mode hmode) le (le_refl _),
    h⟩

/-- A monomorphic scheme's only instance is its type. -/
theorem instance_mono {ty ty' : Ty V} : (Scheme.mono ty').Instance k ty ↔ ty = ty' := by
  constructor
  · rintro ⟨args, effects, modes, length, effectsLength, modesLength, _, _, _, h⟩
    cases args with
    | nil =>
        cases effects with
        | nil =>
            cases modes with
            | nil => simpa [Scheme.inst, Scheme.mono, Ty.instantiate_nil] using h.symm
            | cons m ms => simp [Scheme.mono] at modesLength
        | cons e es => simp [Scheme.mono] at effectsLength
    | cons a as => simp [Scheme.mono] at length
  · rintro rfl
    exact ⟨[], [], [], rfl, rfl, rfl, by simp, by simp, by simp,
      by simp [Scheme.inst, Scheme.mono, Ty.instantiate_nil]⟩

theorem skolemize_bind (scheme : Scheme V) {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (k : Nat)
    (closed : ∀ v ∈ scheme.body.vars, (f v).Scoped rigids 0 0 0)
    (closedEff : ∀ v ∈ scheme.body.vars, (g v).Scoped rigids 0 0 0)
    (closedMode : ∀ v ∈ scheme.body.vars, (h v).Scoped rigids 0) :
    (scheme.bind f g h).skolemize k = (scheme.skolemize k).bind f g h := by
  show (scheme.body.bind f g h).instantiate (rigidBlock k scheme.arity)
      (effRigidBlock (k + scheme.arity) scheme.effects)
      (modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes) =
    (scheme.body.instantiate (rigidBlock k scheme.arity)
      (effRigidBlock (k + scheme.arity) scheme.effects)
      (modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes)).bind f g h
  rw [Ty.instantiate_bind (args := rigidBlock k scheme.arity)
    (effects := effRigidBlock (k + scheme.arity) scheme.effects)
    (modes := modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes)
    (ty := scheme.body) (f := f) (g := g) (h := h) closed closedEff closedMode]
  rw [rigidBlock_bind, effRigidBlock_bind, modeRigidBlock_bind]

theorem inst_bind (scheme : Scheme V) (args : List (Ty V)) (effects : List (Eff V))
    (modes : List (Mode V)) {f : V → Ty W} {g : V → Eff W} {h : V → Mode W}
    (closed : ∀ v ∈ scheme.body.vars, (f v).Scoped rigids 0 0 0)
    (closedEff : ∀ v ∈ scheme.body.vars, (g v).Scoped rigids 0 0 0)
    (closedMode : ∀ v ∈ scheme.body.vars, (h v).Scoped rigids 0) :
    (scheme.inst args effects modes).bind f g h =
      (scheme.bind f g h).inst (args.map (·.bind f g h)) (effects.map (·.bind f g h))
        (modes.map (·.bind f g h)) := by
  show (scheme.body.instantiate args effects modes).bind f g h =
    (scheme.body.bind f g h).instantiate (args.map (·.bind f g h)) (effects.map (·.bind f g h))
      (modes.map (·.bind f g h))
  exact Ty.instantiate_bind args effects modes closed closedEff closedMode

/-- Every instance is a type substitution of the generic instance. -/
theorem skolemize_substRigids {scheme : Scheme V} (args : List (Ty V)) (effects : List (Eff V))
    (modes : List (Mode V)) (wf : scheme.WF k)
    (length : args.length = scheme.arity) (effectsLength : effects.length = scheme.effects)
    (modesLength : modes.length = scheme.modes) :
    (scheme.skolemize k).substRigids (blockSubst k args)
        (blockSubstEff (k + scheme.arity) effects)
        (blockSubstMode (k + scheme.arity + scheme.effects) modes) =
      scheme.inst args effects modes := by
  let τ : Ty.Subst V V := .rigids (blockSubst k args) (blockSubstEff (k + scheme.arity) effects)
    (blockSubstMode (k + scheme.arity + scheme.effects) modes)
  show (scheme.body.subst (.instantiate (rigidBlock k scheme.arity)
      (effRigidBlock (k + scheme.arity) scheme.effects)
      (modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes))).subst τ =
    scheme.body.subst (.instantiate args effects modes)
  rw [Ty.subst_subst]
  refine Ty.subst_congr wf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    show ((rigidBlock k scheme.arity).getD i (.bvar i)).subst τ = args.getD i (.bvar i)
    rw [rigidBlock_getD (k := k) (n := scheme.arity) (i := i) (d := .bvar i) (by omega)]
    show blockSubst k args (k + i) = args.getD i (.bvar i)
    exact blockSubst_add (by omega)
  · intro l hl
    show blockSubst k args l = Ty.rigid l
    exact blockSubst_lt hl
  · intro v hv; rfl
  · intro i hi
    show ((effRigidBlock (k + scheme.arity) scheme.effects).getD i (.bvar i)).subst τ =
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
  · intro i hi
    show ((modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes).getD i
      (.bvar i)).subst τ = modes.getD i (.bvar i)
    rw [modeRigidBlock_getD (k := k + scheme.arity + scheme.effects) (n := scheme.modes)
      (i := i) (d := .bvar i) (by omega)]
    show blockSubstMode (k + scheme.arity + scheme.effects) modes
      (k + scheme.arity + scheme.effects + i) = modes.getD i (.bvar i)
    exact blockSubstMode_add (by omega)
  · intro l hl
    show blockSubstMode (k + scheme.arity + scheme.effects) modes l = Mode.rigid l
    exact blockSubstMode_lt (by omega)
  · intro v hv; rfl

/-- Every instance of a type substitution of a scheme is one type
substitution of the generic instance: `f` below `k`, the instance's arguments
on the block. (`skolemize_substRigids` is the case `f = .rigid`.) -/
theorem skolemize_substRigids_inst {scheme : Scheme V} (args : List (Ty V))
    (effects : List (Eff V)) (modes : List (Mode V)) {f : Nat → Ty V} {g : Nat → Eff V}
    {h : Nat → Mode V}
    (wf : scheme.WF k) (length : args.length = scheme.arity)
    (effectsLength : effects.length = scheme.effects)
    (modesLength : modes.length = scheme.modes)
    (closed : ∀ l < k, (f l).Scoped rigids 0 0 0)
    (closedEff : ∀ l < k, (g l).Scoped rigids 0 0 0)
    (closedMode : ∀ l < k, (h l).Scoped rigids 0) :
    (scheme.skolemize k).substRigids
        (fun l => if l < k then f l else args.getD (l - k) (.rigid l))
        (fun l => if l < k + scheme.arity then g l else effects.getD (l - k - scheme.arity)
          (.rigid l))
        (fun l => if l < k + scheme.arity + scheme.effects then h l
          else modes.getD (l - k - scheme.arity - scheme.effects) (.rigid l)) =
      (scheme.substRigids f g h).inst args effects modes := by
  let τ : Ty.Subst V V := .rigids
    (fun l => if l < k then f l else args.getD (l - k) (.rigid l))
    (fun l => if l < k + scheme.arity then g l else effects.getD (l - k - scheme.arity)
      (.rigid l))
    (fun l => if l < k + scheme.arity + scheme.effects then h l
      else modes.getD (l - k - scheme.arity - scheme.effects) (.rigid l))
  show (scheme.body.subst (.instantiate (rigidBlock k scheme.arity)
      (effRigidBlock (k + scheme.arity) scheme.effects)
      (modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes))).subst τ =
    (scheme.body.subst (.rigids f g h)).subst (.instantiate args effects modes)
  rw [Ty.subst_subst, Ty.subst_subst]
  refine Ty.subst_congr wf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    show ((rigidBlock k scheme.arity).getD i (.bvar i)).subst τ = args.getD i (.bvar i)
    rw [rigidBlock_getD (k := k) (n := scheme.arity) (i := i) (d := .bvar i) (by omega)]
    show (if k + i < k then f (k + i) else args.getD (k + i - k) (.rigid (k + i))) =
      args.getD i (.bvar i)
    exact blockSubst_add (by omega)
  · intro l hl
    show (if l < k then f l else args.getD (l - k) (.rigid l)) =
      (f l).instantiate args effects modes
    rw [if_pos hl]
    exact (Ty.instantiate_closed (args := args) (effects := effects) (modes := modes)
      (closed l hl)).symm
  · intro v hv; rfl
  · intro i hi
    show ((effRigidBlock (k + scheme.arity) scheme.effects).getD i (.bvar i)).subst τ =
      effects.getD i (.bvar i)
    rw [effRigidBlock_getD (k := k + scheme.arity) (n := scheme.effects) (i := i) (d := .bvar i)
      (by omega)]
    simp only [Eff.subst, τ, Ty.Subst.rigids]
    rw [if_neg (by omega), show k + scheme.arity + i - k - scheme.arity = i by omega]
    exact (Ty.getD_eq_getElem (l := effects) (i := i)
      (d := Eff.rigid (k + scheme.arity + i)) (by omega)).trans
      (Ty.getD_eq_getElem (l := effects) (i := i) (d := Eff.bvar i) (by omega)).symm
  · intro l hl
    show (if l < k + scheme.arity then g l
      else effects.getD (l - k - scheme.arity) (.rigid l)) =
      (g l).instantiate args effects modes
    rw [if_pos (by omega)]
    exact (Ty.Eff.instantiate_closed (args := args) (effects := effects) (modes := modes)
      (closedEff l hl)).symm
  · intro v hv; rfl
  · intro i hi
    show ((modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes).getD i
      (.bvar i)).subst τ = modes.getD i (.bvar i)
    rw [modeRigidBlock_getD (k := k + scheme.arity + scheme.effects) (n := scheme.modes)
      (i := i) (d := .bvar i) (by omega)]
    simp only [Mode.subst, τ, Ty.Subst.rigids]
    rw [if_neg (by omega),
      show k + scheme.arity + scheme.effects + i - k - scheme.arity - scheme.effects = i by omega]
    exact (Ty.getD_eq_getElem (l := modes) (i := i)
      (d := Mode.rigid (k + scheme.arity + scheme.effects + i)) (by omega)).trans
      (Ty.getD_eq_getElem (l := modes) (i := i) (d := Mode.bvar i) (by omega)).symm
  · intro l hl
    show (if l < k + scheme.arity + scheme.effects then h l
      else modes.getD (l - k - scheme.arity - scheme.effects) (.rigid l)) =
      (h l).instantiate args effects modes
    rw [if_pos (by omega)]
    exact (Ty.Mode.instantiate_closed (args := args) (effects := effects) (modes := modes)
      (closedMode l hl)).symm
  · intro v hv; rfl

theorem substRigids_congr {scheme : Scheme V} {f f' : Nat → Ty V} {g g' : Nat → Eff V}
    {h h' : Nat → Mode V}
    (wf : scheme.WF k) (agree : ∀ l < k, f l = f' l)
    (agreeEff : ∀ l < k, g l = g' l) (agreeMode : ∀ l < k, h l = h' l) :
    scheme.substRigids f g h = scheme.substRigids f' g' h' := by
  have hb : scheme.body.substRigids f g h = scheme.body.substRigids f' g' h' := by
    show scheme.body.subst (.rigids f g h) = scheme.body.subst (.rigids f' g' h')
    exact Ty.subst_congr wf (fun _ _ => rfl) (fun l hl => agree l hl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun l hl => agreeEff l hl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun l hl => agreeMode l hl) (fun _ _ => rfl)
  cases scheme with
  | mk arity effects modes body => simp only [Scheme.substRigids, hb]

theorem substRigids_wf {scheme : Scheme V} {f : Nat → Ty V} {g : Nat → Eff V}
    {h : Nat → Mode V}
    (wf : scheme.WF k) (images : ∀ l < k, (f l).WF k')
    (effectImages : ∀ l < k, (g l).WF k') (modeImages : ∀ l < k, (h l).WF k') :
    (scheme.substRigids f g h).WF k' := by
  show (scheme.body.subst (.rigids f g h)).Scoped k' scheme.arity scheme.effects scheme.modes
  refine Ty.scoped_subst (rigids := k) (binders := scheme.arity) (effects := scheme.effects)
    (modes := scheme.modes) (rigids' := k') (binders' := scheme.arity)
    (effects' := scheme.effects) (modes' := scheme.modes) wf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact hi
  · intro l hl
    exact Ty.Scoped.mono (images l hl) (le_refl k') (Nat.zero_le scheme.arity)
      (Nat.zero_le scheme.effects) (Nat.zero_le scheme.modes)
  · intro v hv; trivial
  · intro i hi; exact hi
  · intro l hl
    exact Ty.Eff.Scoped.mono (effectImages l hl) (le_refl k') (Nat.zero_le scheme.arity)
      (Nat.zero_le scheme.effects) (Nat.zero_le scheme.modes)
  · intro v hv; trivial
  · intro i hi; exact hi
  · intro l hl
    exact Ty.Mode.Scoped.mono (modeImages l hl) (le_refl k') (Nat.zero_le scheme.modes)
  · intro v hv; trivial

/-- A scheme well-formed at `k` is untouched by a type substitution that is
the identity below `k`. -/
theorem substRigids_eq_self {scheme : Scheme V} (wf : scheme.WF k)
    (identity : ∀ l < k, f l = .rigid l) (identityEff : ∀ l < k, g l = .rigid l)
    (identityMode : ∀ l < k, h l = .rigid l) :
    scheme.substRigids f g h = scheme := by
  have hb : scheme.body.substRigids f g h = scheme.body := by
    show scheme.body.subst (.rigids f g h) = scheme.body
    have hc : scheme.body.subst (.rigids f g h) = scheme.body.subst Ty.Subst.id :=
      Ty.subst_congr wf (fun _ _ => rfl) (fun l hl => identity l hl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun l hl => identityEff l hl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun l hl => identityMode l hl) (fun _ _ => rfl)
    rw [hc, Ty.subst_id]
  cases scheme with
  | mk arity effects modes body => simp only [Scheme.substRigids, hb]

private theorem getD_map_substRigids (args : List (Ty V)) (f : Nat → Ty V) (g : Nat → Eff V)
    (h : Nat → Mode V) (i : Nat) :
    (args.getD i (.bvar i)).substRigids f g h =
      (args.map (·.substRigids f g h)).getD i (.bvar i) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases args[i]? <;> simp [Ty.substRigids, Ty.subst, Ty.Subst.rigids]

private theorem getD_map_substRigids_eff (effects : List (Eff V)) (f : Nat → Ty V)
    (g : Nat → Eff V) (h : Nat → Mode V) (i : Nat) :
    (effects.getD i (.bvar i)).substRigids f g h =
      (effects.map (·.substRigids f g h)).getD i (.bvar i) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases effects[i]? <;> simp [Eff.substRigids, Eff.subst, Ty.Subst.rigids]

private theorem getD_map_substRigids_mode (modes : List (Mode V)) (f : Nat → Ty V)
    (g : Nat → Eff V) (h : Nat → Mode V) (i : Nat) :
    (modes.getD i (.bvar i)).substRigids f g h =
      (modes.map (·.substRigids f g h)).getD i (.bvar i) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases modes[i]? <;> simp [Mode.substRigids, Mode.subst, Ty.Subst.rigids]

theorem inst_substRigids {scheme : Scheme V} (args : List (Ty V)) (effects : List (Eff V))
    (modes : List (Mode V)) {f : Nat → Ty V} {g : Nat → Eff V} {h : Nat → Mode V}
    (wf : scheme.WF k)
    (closed : ∀ l < k, (f l).Scoped rigids 0 0 0)
    (closedEff : ∀ l < k, (g l).Scoped rigids 0 0 0)
    (closedMode : ∀ l < k, (h l).Scoped rigids 0) :
    (scheme.inst args effects modes).substRigids f g h =
      (scheme.substRigids f g h).inst (args.map (·.substRigids f g h))
        (effects.map (·.substRigids f g h)) (modes.map (·.substRigids f g h)) := by
  show (scheme.body.subst (.instantiate args effects modes)).subst (.rigids f g h) =
    (scheme.body.subst (.rigids f g h)).subst
      (.instantiate (args.map (·.substRigids f g h)) (effects.map (·.substRigids f g h))
        (modes.map (·.substRigids f g h)))
  rw [Ty.subst_subst, Ty.subst_subst]
  refine Ty.subst_congr wf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    show (args.getD i (.bvar i)).substRigids f g h =
      (args.map (·.substRigids f g h)).getD i (.bvar i)
    exact getD_map_substRigids args f g h i
  · intro l hl
    show f l = (f l).instantiate (args.map (·.substRigids f g h))
      (effects.map (·.substRigids f g h)) (modes.map (·.substRigids f g h))
    exact (Ty.instantiate_closed (args := args.map (·.substRigids f g h))
      (effects := effects.map (·.substRigids f g h))
      (modes := modes.map (·.substRigids f g h)) (closed l hl)).symm
  · intro v hv; rfl
  · intro i hi
    show (effects.getD i (.bvar i)).substRigids f g h =
      (effects.map (·.substRigids f g h)).getD i (.bvar i)
    exact getD_map_substRigids_eff effects f g h i
  · intro l hl
    show g l = (g l).instantiate (args.map (·.substRigids f g h))
      (effects.map (·.substRigids f g h)) (modes.map (·.substRigids f g h))
    exact (Ty.Eff.instantiate_closed (args := args.map (·.substRigids f g h))
      (effects := effects.map (·.substRigids f g h))
      (modes := modes.map (·.substRigids f g h)) (closedEff l hl)).symm
  · intro v hv; rfl
  · intro i hi
    show (modes.getD i (.bvar i)).substRigids f g h =
      (modes.map (·.substRigids f g h)).getD i (.bvar i)
    exact getD_map_substRigids_mode modes f g h i
  · intro l hl
    show h l = (h l).instantiate (args.map (·.substRigids f g h))
      (effects.map (·.substRigids f g h)) (modes.map (·.substRigids f g h))
    exact (Ty.Mode.instantiate_closed (args := args.map (·.substRigids f g h))
      (effects := effects.map (·.substRigids f g h))
      (modes := modes.map (·.substRigids f g h)) (closedMode l hl)).symm
  · intro v hv; rfl

/-- Closing a generic type and reopening it at the same depth is the identity. -/
theorem skolemize_closeRigids {ty : Ty V} (wf : ty.WF (k + n + m + p)) :
    (⟨n, m, p, ty.closeRigids k n m p⟩ : Scheme V).skolemize k = ty := by
  let σ : Ty.Subst V V :=
    .rigids (fun l => if k ≤ l ∧ l < k + n then .bvar (l - k) else .rigid l)
      (fun l => if k + n ≤ l ∧ l < k + n + m then .bvar (l - k - n) else .rigid l)
      (fun l => if k + n + m ≤ l ∧ l < k + n + m + p then .bvar (l - k - n - m) else .rigid l)
  let τ : Ty.Subst V V := .instantiate (rigidBlock k n) (effRigidBlock (k + n) m)
    (modeRigidBlock (k + n + m) p)
  show (ty.subst σ).subst τ = ty
  rw [Ty.subst_subst]
  have h : ty.subst (σ.comp τ) = ty.subst Ty.Subst.id := by
    refine Ty.subst_congr wf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      show ((if k + n ≤ l ∧ l < k + n + m then Eff.bvar (l - k - n)
        else Eff.rigid l) : Eff V).subst τ = Eff.rigid l
      split_ifs with hcond
      · show (effRigidBlock (k + n) m).getD (l - k - n) (.bvar (l - k - n)) = Eff.rigid l
        rw [effRigidBlock_getD (k := k + n) (n := m) (i := l - k - n)
          (d := .bvar (l - k - n)) (by omega),
          show k + n + (l - k - n) = l by omega]
      · rfl
    · intro v hv; rfl
    · intro i hi; exact absurd hi (Nat.not_lt_zero i)
    · intro l hl
      show ((if k + n + m ≤ l ∧ l < k + n + m + p then Mode.bvar (l - k - n - m)
        else Mode.rigid l) : Mode V).subst τ = Mode.rigid l
      split_ifs with hcond
      · show (modeRigidBlock (k + n + m) p).getD (l - k - n - m) (.bvar (l - k - n - m)) =
          Mode.rigid l
        rw [modeRigidBlock_getD (k := k + n + m) (n := p) (i := l - k - n - m)
          (d := .bvar (l - k - n - m)) (by omega),
          show k + n + m + (l - k - n - m) = l by omega]
      · rfl
    · intro v hv; rfl
  rw [h, Ty.subst_id]

/-- Closing a block-scoped mode gives a well-formed mode. -/
theorem Mode.closeRigids_wf {mode : Mode V} (wf : mode.BlockScoped k n m p) :
    (mode.closeRigids k n m p).Scoped k p := by
  cases mode with
  | borrow | own | var _ => trivial
  | bvar _ => exact wf.elim
  | rigid level =>
      by_cases h : k + n + m ≤ level ∧ level < k + n + m + p
      · have hc : (Mode.closeRigids k n m p (Mode.rigid level) : Mode V) =
            Mode.bvar (level - k - n - m) := by
          simp [Mode.closeRigids, Mode.substRigids, Ty.Subst.rigids, Mode.subst, h]
        rw [hc]
        show level - k - n - m < p
        omega
      · have hc : (Mode.closeRigids k n m p (Mode.rigid level) : Mode V) = Mode.rigid level := by
          simp [Mode.closeRigids, Mode.substRigids, Ty.Subst.rigids, Mode.subst, h]
        rw [hc]
        show level < k
        rcases wf with hlt | hlt
        · omega
        · omega

mutual
/-- Closing a block-scoped type gives a well-formed scheme. -/
theorem closeRigids_wf {ty : Ty V} (wf : ty.BlockScoped k n m p) :
    (⟨n, m, p, ty.closeRigids k n m p⟩ : Scheme V).WF k := by
  cases ty with
  | prim _ | con _ | var _ => trivial
  | bvar _ => exact wf.elim
  | rigid level =>
      by_cases h : k ≤ level ∧ level < k + n
      · have hc : (Ty.closeRigids k n m p (Ty.rigid level) : Ty V) = Ty.bvar (level - k) := by
          simp [Ty.closeRigids, Ty.substRigids, Ty.Subst.rigids, Ty.subst, h]
        rw [hc]
        show level - k < n
        omega
      · have hc : (Ty.closeRigids k n m p (Ty.rigid level) : Ty V) = Ty.rigid level := by
          have hnot : ¬ (k ≤ level ∧ level < k + n) := h
          simp [Ty.closeRigids, Ty.substRigids, Ty.Subst.rigids, Ty.subst, hnot]
        rw [hc]
        show level < k
        have hl : level < k + n := wf
        omega
  | arrow domain mode effect codomain =>
      exact ⟨closeRigids_wf wf.1, Mode.closeRigids_wf wf.2.1, Eff.closeRigids_wf wf.2.2.1,
        closeRigids_wf wf.2.2.2⟩
  | app domain codomain =>
      exact ⟨closeRigids_wf wf.1, closeRigids_wf wf.2⟩

/-- Closing a block-scoped effect gives a well-formed effect. -/
theorem Eff.closeRigids_wf {effect : Eff V} (wf : effect.BlockScoped k n m p) :
    (effect.closeRigids k n m p).Scoped k n m p := by
  cases effect with
  | pure | var _ => trivial
  | bvar _ => exact wf.elim
  | rigid level =>
      by_cases h : k + n ≤ level ∧ level < k + n + m
      · have hc : (Eff.closeRigids k n m p (Eff.rigid level) : Eff V) =
            Eff.bvar (level - k - n) := by
          simp [Eff.closeRigids, Eff.substRigids, Ty.Subst.rigids, Eff.subst, h]
        rw [hc]
        show level - k - n < m
        omega
      · have hc : (Eff.closeRigids k n m p (Eff.rigid level) : Eff V) = Eff.rigid level := by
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
    (scheme.skolemize k).closeRigids k scheme.arity scheme.effects scheme.modes =
      scheme.body := by
  let σ : Ty.Subst V V := .instantiate (rigidBlock k scheme.arity)
    (effRigidBlock (k + scheme.arity) scheme.effects)
    (modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes)
  let τ : Ty.Subst V V :=
    .rigids (fun l => if k ≤ l ∧ l < k + scheme.arity then .bvar (l - k) else .rigid l)
      (fun l => if k + scheme.arity ≤ l ∧ l < k + scheme.arity + scheme.effects then
        .bvar (l - k - scheme.arity) else .rigid l)
      (fun l => if k + scheme.arity + scheme.effects ≤ l ∧
          l < k + scheme.arity + scheme.effects + scheme.modes then
        .bvar (l - k - scheme.arity - scheme.effects) else .rigid l)
  show (scheme.body.subst σ).subst τ = scheme.body
  rw [Ty.subst_subst]
  have h : scheme.body.subst (σ.comp τ) = scheme.body.subst Ty.Subst.id := by
    refine Ty.subst_congr wf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
      show ((effRigidBlock (k + scheme.arity) scheme.effects).getD i (.bvar i)).subst τ =
        Eff.bvar i
      by_cases hlt : i < scheme.effects
      · rw [effRigidBlock_getD (k := k + scheme.arity) (n := scheme.effects) (i := i)
          (d := .bvar i) hlt]
        simp only [Eff.subst, τ, Ty.Subst.rigids]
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
    · intro i hi
      show ((modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes).getD i
        (.bvar i)).subst τ = Mode.bvar i
      rw [modeRigidBlock_getD (k := k + scheme.arity + scheme.effects) (n := scheme.modes)
        (i := i) (d := .bvar i) hi]
      simp only [Mode.subst, τ, Ty.Subst.rigids]
      rw [if_pos (by omega)]
      rw [show k + scheme.arity + scheme.effects + i - k - scheme.arity - scheme.effects = i
        by omega]
    · intro l hl
      show (if k + scheme.arity + scheme.effects ≤ l ∧
          l < k + scheme.arity + scheme.effects + scheme.modes then
        Mode.bvar (l - k - scheme.arity - scheme.effects) else Mode.rigid l) = Mode.rigid l
      rw [if_neg (by omega)]
    · intro v hv; rfl
  rw [h, Ty.subst_id]

/-- A well-formed scheme is determined by its generic instance. -/
theorem skolemize_injective {first second : Scheme V} (firstWF : first.WF k)
    (secondWF : second.WF k) (arity : first.arity = second.arity)
    (effects : first.effects = second.effects) (modes : first.modes = second.modes)
    (equal : first.skolemize k = second.skolemize k) : first = second := by
  have hfirst := Scheme.closeRigids_skolemize firstWF
  have hsecond := Scheme.closeRigids_skolemize secondWF
  have hbody : first.body = second.body := by
    rw [← hfirst, ← hsecond, equal, arity, effects, modes]
  obtain ⟨fa, fe, fm, fb⟩ := first
  obtain ⟨sa, se, sm, sb⟩ := second
  simp_all

end Scheme

theorem Ctx.WF.mono {ctx : Ctx V} (wf : ctx.WF k) (le : k ≤ k') : ctx.WF k' := by
  intro scheme hmem
  exact Ty.Scoped.mono (wf scheme hmem) le (le_refl _) (le_refl _) (le_refl _)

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
  | app fn arg passing via ihf iha ihdb =>
      cases via with
      | pure => simp [Expr.mapAnn, Expr.anns, ihf, iha, List.map_append]
      | caller => simp [Expr.mapAnn, Expr.anns, ihf, iha, List.map_append]
      | db db => simp [Expr.mapAnn, Expr.anns, ihf, iha, ihdb db rfl, List.map_append]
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
  | app fn arg passing via ihf iha ihdb =>
      cases via with
      | pure =>
          simp [Expr.mapAnn, ihf (fun ann hann => agree ann (by simp [Expr.anns, hann])),
            iha (fun ann hann => agree ann (by simp [Expr.anns, hann]))]
      | caller =>
          simp [Expr.mapAnn, ihf (fun ann hann => agree ann (by simp [Expr.anns, hann])),
            iha (fun ann hann => agree ann (by simp [Expr.anns, hann]))]
      | db db =>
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
  | app fn arg passing via ihf iha ihdb =>
      intro ann hmem
      cases via with
      | pure =>
          simp only [Expr.mapAnn, Expr.app.injEq] at equal
          simp only [Expr.anns, List.mem_append] at hmem
          rcases hmem with h | h
          · exact ihf equal.1 ann h
          · exact iha equal.2.1 ann h
      | caller =>
          simp only [Expr.mapAnn, Expr.app.injEq] at equal
          simp only [Expr.anns, List.mem_append] at hmem
          rcases hmem with h | h
          · exact ihf equal.1 ann h
          · exact iha equal.2.1 ann h
      | db db =>
          simp only [Expr.mapAnn, Expr.app.injEq, Via.db.injEq] at equal
          simp only [Expr.anns, List.mem_append] at hmem
          rcases hmem with (h | h) | h
          · exact ihf equal.1 ann h
          · exact iha equal.2.1 ann h
          · exact ihdb db rfl equal.2.2.2 ann h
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
            have h1 : (⟨a.arity, a.effects, a.modes, f a.body⟩ : PolyAnn B) =
                ⟨a.arity, a.effects, a.modes, g a.body⟩ :=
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
  | app fn arg passing via ihf iha ihdb =>
      cases via with
      | pure =>
          simp only [Expr.traverseAnn, Expr.anns, Ty.option_bind2_none, ihf, iha,
            Ty.exists_mem_append]
      | caller =>
          simp only [Expr.traverseAnn, Expr.anns, Ty.option_bind2_none, ihf, iha,
            Ty.exists_mem_append]
      | db db =>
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
  | app fn arg passing via ihf iha ihdb =>
      cases via with
      | pure => simp [Expr.mapAnn, Expr.traverseAnn, ihf, iha]
      | caller => simp [Expr.mapAnn, Expr.traverseAnn, ihf, iha]
      | db db => simp [Expr.mapAnn, Expr.traverseAnn, ihf, iha, ihdb db rfl]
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
  | app fn arg passing via ihf iha ihdb =>
      intro el
      cases via with
      | pure =>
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
      | caller =>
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
      | db db =>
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
          | mk ar ef md bd =>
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
  obtain ⟨holes, effectHoles, modeHoles, h⟩ := fits
  rw [← h] at wf
  exact (Ty.scoped_of_bind wf).1

/-- An annotation matches any realization of itself. -/
theorem matches_bind {template : Template} (f : String → SemTy) (g : String → SemEff)
    (h : String → SemMode) : template.Matches (template.bind f g h) :=
  ⟨f, g, h, rfl⟩

end Template

end EPL
