import EPL.Affine
import EPL.Spec.Syntax

/-!
# Types, schemes and declarations

What the typing proofs need to know about particular types: how `Ty.apps` and
`Ty.arrows` take apart, how being affine and following the kind rule for modes
survive substitution, and what instances of schemes and constructors look like.
-/

namespace EPL

/-! ## Applied types and arrows -/

private theorem Ty.apps_append_singleton (head : Ty V) (args : List (Ty V)) (last : Ty V) :
    Ty.apps head (args ++ [last]) = .app (Ty.apps head args) last := by
  simp [Ty.apps]

private theorem Ty.head?_apps_aux (head : Ty V) (args : List (Ty V)) :
    (Ty.apps head args).head? = head.head? := by
  induction args generalizing head with
  | nil => rfl
  | cons arg args ih => exact ih (.app head arg)

theorem Ty.apps_con_inj {type type' : DeclId} {args args' : List (Ty V)}
    (equal : Ty.apps (.con type) args = Ty.apps (.con type') args') :
    type = type' ∧ args = args' := by
  have main : ∀ reversed reversed' : List (Ty V),
      Ty.apps (.con type) reversed.reverse = Ty.apps (.con type') reversed'.reverse →
      type = type' ∧ reversed = reversed' := by
    intro reversed
    induction reversed with
    | nil =>
        intro reversed' equal
        cases reversed' with
        | nil => simpa [Ty.apps] using equal
        | cons y ys =>
            rw [List.reverse_cons, Ty.apps_append_singleton] at equal
            simp [Ty.apps] at equal
    | cons x xs ih =>
        intro reversed' equal
        cases reversed' with
        | nil =>
            rw [List.reverse_cons, Ty.apps_append_singleton] at equal
            simp [Ty.apps] at equal
        | cons y ys =>
            rw [List.reverse_cons, List.reverse_cons, Ty.apps_append_singleton,
              Ty.apps_append_singleton] at equal
            injection equal with first last
            obtain ⟨rfl, rfl⟩ := ih ys first
            exact ⟨rfl, by rw [last]⟩
  obtain ⟨types, lists⟩ := main args.reverse args'.reverse (by simpa using equal)
  exact ⟨types, List.reverse_inj.1 lists⟩

theorem Ty.apps_con_ne_arrow {type : DeclId} {args : List (Ty V)} :
    Ty.apps (.con type) args ≠ .arrow domain mode effect codomain := by
  intro equal
  have := congrArg Ty.head? equal
  rw [Ty.head?_apps_aux] at this
  simp [Ty.head?] at this

theorem Ty.apps_con_ne_prim {type : DeclId} {args : List (Ty V)} :
    Ty.apps (.con type) args ≠ .prim name := by
  intro equal
  have := congrArg Ty.head? equal
  rw [Ty.head?_apps_aux] at this
  simp [Ty.head?] at this

theorem Ty.head?_apps {head : Ty V} {args : List (Ty V)} :
    (Ty.apps head args).head? = head.head? :=
  Ty.head?_apps_aux head args

theorem Ty.substRigids_apps (head : Ty V) (args : List (Ty V)) :
    (Ty.apps head args).substRigids f g h =
      Ty.apps (head.substRigids f g h) (args.map (·.substRigids f g h)) := by
  induction args generalizing head with
  | nil => rfl
  | cons arg args ih => exact ih (.app head arg)

theorem Ty.instantiate_apps (head : Ty V) (rest : List (Ty V)) :
    (Ty.apps head rest).instantiate args effects modes =
      Ty.apps (head.instantiate args effects modes)
        (rest.map (·.instantiate args effects modes)) := by
  induction rest generalizing head with
  | nil => rfl
  | cons arg rest ih => exact ih (.app head arg)

theorem Ty.apps_wf {head : Ty V} {args : List (Ty V)} :
    (Ty.apps head args).WF k ↔ head.WF k ∧ ∀ arg ∈ args, arg.WF k := by
  induction args generalizing head with
  | nil => simp [Ty.apps]
  | cons arg args ih =>
      change (Ty.apps (.app head arg) args).WF k ↔ _
      rw [ih]
      simp [Ty.WF, Ty.Scoped, and_assoc]

theorem Ty.apps_modesOk {head : Ty V} {args : List (Ty V)} :
    (Ty.apps head args).ModesOk sig ↔ head.ModesOk sig ∧ ∀ arg ∈ args, arg.ModesOk sig := by
  induction args generalizing head with
  | nil => simp [Ty.apps]
  | cons arg args ih =>
      change (Ty.apps (.app head arg) args).ModesOk sig ↔ _
      rw [ih]
      simp [Ty.ModesOk, and_assoc]

/-! ## Affine types and the kind rule for modes, under substitution -/

/-- With `Db` declared, `Db version` is affine. -/
theorem Signature.HasDb.affine {sig : Signature} (hasDb : sig.HasDb) (version : Ty V) :
    (Ty.db version).Affine sig := by
  show (Ty.head? (.app (.con 1) version)).map sig.isAffine = some true
  simp [Ty.head?, Signature.isAffine, hasDb.1, dbDecl]

private theorem Ty.affine_app {function argument : Ty V} :
    (Ty.app function argument).Affine sig ↔ function.Affine sig := Iff.rfl

theorem Ty.affine_substRigids {ty : Ty V} (wf : ty.WF k)
    (notAffine : ∀ l < k, ¬ (f l).Affine sig) :
    (ty.substRigids f g h).Affine sig ↔ ty.Affine sig := by
  cases ty with
  | prim _ | con _ | arrow _ _ _ _ | var _ => exact Iff.rfl
  | bvar index => exact absurd wf (Nat.not_lt_zero index)
  | rigid level =>
      exact iff_of_false (notAffine level wf) (by simp [Ty.Affine, Ty.head?])
  | app function argument =>
      exact Ty.affine_substRigids (ty := function) wf.1 notAffine

theorem Ty.modesOk_substRigids {ty : Ty V} (wf : ty.WF k)
    (notAffine : ∀ l < k, ¬ (f l).Affine sig) (modesOk : ∀ l < k, (f l).ModesOk sig)
    (ok : ty.ModesOk sig) : (ty.substRigids f g h).ModesOk sig := by
  cases ty with
  | prim _ | con _ | var _ => trivial
  | bvar index => exact absurd wf (Nat.not_lt_zero index)
  | rigid level => exact modesOk level wf
  | app function argument =>
      exact ⟨Ty.modesOk_substRigids wf.1 notAffine modesOk ok.1,
        Ty.modesOk_substRigids wf.2 notAffine modesOk ok.2⟩
  | arrow domain mode effect codomain =>
      refine ⟨?_, Ty.modesOk_substRigids wf.1 notAffine modesOk ok.2.1,
        Ty.modesOk_substRigids wf.2.2.2 notAffine modesOk ok.2.2⟩
      rcases ok.1 with borrow | affine
      · cases mode <;> first | exact .inl trivial | exact borrow.elim
      · exact .inr ((Ty.affine_substRigids wf.1 notAffine).2 affine)

private theorem getD_cases {α : Type} {P : α → Prop} {list : List α} {default : α}
    (mem : ∀ x ∈ list, P x) (other : P default) (i : Nat) : P (list.getD i default) := by
  rw [List.getD_eq_getElem?_getD]
  cases found : list[i]? with
  | none => exact other
  | some x => exact mem x (List.mem_of_getElem? found)

theorem Ty.affine_instantiate {ty : Ty V} {args : List (Ty V)}
    (notAffine : ∀ arg ∈ args, ¬ arg.Affine sig) :
    (ty.instantiate args effects modes).Affine sig ↔ ty.Affine sig := by
  cases ty with
  | prim _ | con _ | arrow _ _ _ _ | var _ | rigid _ => exact Iff.rfl
  | bvar index =>
      refine iff_of_false ?_ (by simp [Ty.Affine, Ty.head?])
      exact getD_cases (P := fun ty : Ty V => ¬ ty.Affine sig) notAffine
        (by simp [Ty.Affine, Ty.head?]) index
  | app function argument =>
      exact Ty.affine_instantiate (ty := function) notAffine

theorem Ty.modesOk_instantiate {ty : Ty V} {args : List (Ty V)}
    (notAffine : ∀ arg ∈ args, ¬ arg.Affine sig) (modesOk : ∀ arg ∈ args, arg.ModesOk sig)
    (ok : ty.ModesOk sig) : (ty.instantiate args effects modes).ModesOk sig := by
  cases ty with
  | prim _ | con _ | var _ | rigid _ => trivial
  | bvar index =>
      exact getD_cases (P := fun ty : Ty V => ty.ModesOk sig) modesOk
        (by simp [Ty.ModesOk]) index
  | app function argument =>
      exact ⟨Ty.modesOk_instantiate notAffine modesOk ok.1,
        Ty.modesOk_instantiate notAffine modesOk ok.2⟩
  | arrow domain mode effect codomain =>
      refine ⟨?_, Ty.modesOk_instantiate notAffine modesOk ok.2.1,
        Ty.modesOk_instantiate notAffine modesOk ok.2.2⟩
      rcases ok.1 with borrow | affine
      · cases mode <;> first | exact .inl trivial | exact borrow.elim
      · exact .inr ((Ty.affine_instantiate notAffine).2 affine)

/-! ## Instances of schemes -/

namespace Scheme

theorem instanceIn_mono {ty ty' : Ty V} :
    (Scheme.mono ty').InstanceIn sig k ty ↔ ty = ty' := by
  constructor
  · rintro ⟨args, effects, modes, length, effectsLength, modesLength, _, _, _, h⟩
    obtain rfl : args = [] := List.eq_nil_of_length_eq_zero length
    obtain rfl : effects = [] := List.eq_nil_of_length_eq_zero effectsLength
    obtain rfl : modes = [] := List.eq_nil_of_length_eq_zero modesLength
    simpa [Scheme.inst, Scheme.mono, Ty.instantiate_nil] using h.symm
  · rintro rfl
    exact ⟨[], [], [], rfl, rfl, rfl, by simp, by simp, by simp,
      by simp [Scheme.inst, Scheme.mono, Ty.instantiate_nil]⟩

theorem InstanceIn.mono_depth {scheme : Scheme V} (inst : scheme.InstanceIn sig k ty)
    (le : k ≤ k') : scheme.InstanceIn sig k' ty := by
  obtain ⟨args, effects, modes, length, effectsLength, modesLength, argsOk, effectsWF, modesWF,
    h⟩ := inst
  exact ⟨args, effects, modes, length, effectsLength, modesLength,
    fun arg harg => ⟨Ty.Scoped.mono (argsOk arg harg).1 le (le_refl _) (le_refl _) (le_refl _),
      (argsOk arg harg).2⟩,
    fun effect heffect => Ty.Eff.Scoped.mono (effectsWF effect heffect) le (le_refl _)
      (le_refl _) (le_refl _),
    fun mode hmode => Ty.Mode.Scoped.mono (modesWF mode hmode) le (le_refl _),
    h⟩

theorem InstanceIn.wf {scheme : Scheme V} (inst : scheme.InstanceIn sig k' ty)
    (wf : scheme.WF k) (le : k ≤ k') : ty.WF k' := by
  obtain ⟨args, effects, modes, length, effectsLength, modesLength, argsOk, effectsWF, modesWF,
    rfl⟩ := inst
  exact Scheme.inst_wf args effects modes wf le length effectsLength modesLength
    (fun arg harg => (argsOk arg harg).1) effectsWF modesWF

theorem InstanceIn.affine_iff {scheme : Scheme V} (inst : scheme.InstanceIn sig k ty) :
    ty.Affine sig ↔ scheme.body.Affine sig := by
  obtain ⟨args, effects, modes, _, _, _, argsOk, _, _, rfl⟩ := inst
  exact Ty.affine_instantiate fun arg harg => (argsOk arg harg).2.1

theorem InstanceIn.modesOk {scheme : Scheme V} (inst : scheme.InstanceIn sig k ty)
    (ok : scheme.body.ModesOk sig) : ty.ModesOk sig := by
  obtain ⟨args, effects, modes, _, _, _, argsOk, _, _, rfl⟩ := inst
  exact Ty.modesOk_instantiate (fun arg harg => (argsOk arg harg).2.1)
    (fun arg harg => (argsOk arg harg).2.2) ok

/-- Every scheme has an instance. -/
theorem InstanceIn.exists (sig : Signature) (k : Nat) (scheme : Scheme V) :
    ∃ ty, scheme.InstanceIn sig k ty := by
  refine ⟨_, List.replicate scheme.arity (.prim .int), List.replicate scheme.effects .pure,
    List.replicate scheme.modes .borrow, List.length_replicate, List.length_replicate,
    List.length_replicate, ?_, ?_, ?_, rfl⟩
  · intro arg harg
    obtain rfl := List.eq_of_mem_replicate harg
    exact ⟨by simp [Ty.WF, Ty.Scoped], by simp [Ty.Affine, Ty.head?], by simp [Ty.ModesOk]⟩
  · intro effect heffect
    obtain rfl := List.eq_of_mem_replicate heffect
    simp [Eff.WF, Eff.Scoped]
  · intro mode hmode
    obtain rfl := List.eq_of_mem_replicate hmode
    simp [Mode.WF, Mode.Scoped]

/-- The generic instance is one. -/
theorem InstanceIn.skolemize (sig : Signature) (scheme : Scheme V) (k : Nat) :
    scheme.InstanceIn sig (k + scheme.depth) (scheme.skolemize k) := by
  refine ⟨rigidBlock k scheme.arity, effRigidBlock (k + scheme.arity) scheme.effects,
    modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes,
    by simp [rigidBlock], by simp [effRigidBlock], by simp [modeRigidBlock], ?_, ?_, ?_, rfl⟩
  · intro arg harg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp harg
    rw [List.mem_range] at hi
    refine ⟨?_, by simp [Ty.Affine, Ty.head?], by simp [Ty.ModesOk]⟩
    simp only [Ty.WF, Ty.Scoped, Scheme.depth]
    omega
  · intro effect heffect
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp heffect
    rw [List.mem_range] at hi
    simp only [Eff.WF, Eff.Scoped, Scheme.depth]
    omega
  · intro mode hmode
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmode
    rw [List.mem_range] at hi
    simp only [Mode.WF, Mode.Scoped, Scheme.depth]
    omega

/-- Substituting for the rigid variables of an instance gives an instance of the
substituted scheme. -/
theorem InstanceIn.substRigids {scheme : Scheme V} (inst : scheme.InstanceIn sig k ty)
    (wf : scheme.WF k)
    (images : ∀ l < k, (f l).WF k' ∧ ¬ (f l).Affine sig ∧ (f l).ModesOk sig)
    (effectImages : ∀ l < k, (g l).WF k') (modeImages : ∀ l < k, (h l).WF k') :
    (scheme.substRigids f g h).InstanceIn sig k' (ty.substRigids f g h) := by
  obtain ⟨args, effects, modes, length, effectsLength, modesLength, argsOk, effectsWF, modesWF,
    rfl⟩ := inst
  refine ⟨args.map (·.substRigids f g h), effects.map (·.substRigids f g h),
    modes.map (·.substRigids f g h), by simpa [Scheme.substRigids] using length,
    by simpa [Scheme.substRigids] using effectsLength,
    by simpa [Scheme.substRigids] using modesLength, ?_, ?_, ?_,
    (Scheme.inst_substRigids args effects modes wf (fun l hl => (images l hl).1)
      effectImages modeImages).symm⟩
  · intro arg harg
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp harg
    obtain ⟨oldWF, _, oldOk⟩ := argsOk old hold
    have notAffine : ∀ l < k, ¬ (f l).Affine sig := fun l hl => (images l hl).2.1
    refine ⟨Ty.substRigids_wf oldWF (fun l hl => (images l hl).1) effectImages modeImages,
      fun affine => (argsOk old hold).2.1 ((Ty.affine_substRigids oldWF notAffine).1 affine),
      Ty.modesOk_substRigids oldWF notAffine (fun l hl => (images l hl).2.2) oldOk⟩
  · intro effect heffect
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp heffect
    exact Ty.Eff.scoped_subst (σ := .rigids f g h) (effectsWF old hold)
      (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun l hl => (images l hl).1)
      (fun _ _ => trivial) (fun i hi => absurd hi (Nat.not_lt_zero i)) effectImages
      (fun _ _ => trivial) (fun i hi => absurd hi (Nat.not_lt_zero i)) modeImages
      (fun _ _ => trivial)
  · intro mode hmode
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hmode
    exact Ty.Mode.scoped_subst (σ := .rigids f g h) (modesWF old hold)
      (fun i hi => absurd hi (Nat.not_lt_zero i)) modeImages (fun _ _ => trivial)

/-- Instantiating leaves a type without bound variables alone. -/
private theorem instantiate_wf_eq {ty : Ty V} (wf : ty.WF k) (args : List (Ty V))
    (effects : List (Eff V)) (modes : List (Mode V)) :
    ty.subst (.instantiate args effects modes) = ty := by
  refine (Ty.subst_congr (τ := Ty.Subst.id) wf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
    (Ty.subst_id ty) <;>
    first
      | exact fun i hi => absurd hi (Nat.not_lt_zero i)
      | exact fun _ _ => rfl

private theorem instantiate_wf_eq_eff {effect : Eff V} (wf : effect.WF k) (args : List (Ty V))
    (effects : List (Eff V)) (modes : List (Mode V)) :
    effect.subst (.instantiate args effects modes) = effect := by
  refine (Ty.Eff.subst_congr (τ := Ty.Subst.id) wf ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
    (Ty.Eff.subst_id effect) <;>
    first
      | exact fun i hi => absurd hi (Nat.not_lt_zero i)
      | exact fun _ _ => rfl

private theorem instantiate_wf_eq_mode {mode : Mode V} (wf : mode.WF k) (args : List (Ty V))
    (effects : List (Eff V)) (modes : List (Mode V)) :
    mode.subst (.instantiate args effects modes) = mode := by
  cases mode with
  | borrow | own | rigid _ | var _ => rfl
  | bvar i => exact absurd wf (Nat.not_lt_zero i)

private theorem getD_eq_getD {α : Type} {list : List α} {i : Nat} (lt : i < list.length)
    (first second : α) : list.getD i first = list.getD i second := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]

/-- Every instance of a substituted scheme comes from the generic instance, by a
substitution that extends the given one: `f'` is `f` below `k`. (This is what
turns the generic check of an explicit let into one for every instance.) -/
theorem InstanceIn.of_substRigids {scheme : Scheme V} (wf : scheme.WF k)
    (inst : (scheme.substRigids f g h).InstanceIn sig k' ty)
    (images : ∀ l < k, (f l).WF k' ∧ ¬ (f l).Affine sig ∧ (f l).ModesOk sig)
    (effectImages : ∀ l < k, (g l).WF k') (modeImages : ∀ l < k, (h l).WF k') :
    ∃ f' g' h', (∀ l < k, f' l = f l ∧ g' l = g l ∧ h' l = h l) ∧
      (∀ l < k + scheme.depth, (f' l).WF k' ∧ ¬ (f' l).Affine sig ∧ (f' l).ModesOk sig) ∧
      (∀ l < k + scheme.depth, (g' l).WF k') ∧ (∀ l < k + scheme.depth, (h' l).WF k') ∧
      (scheme.skolemize k).substRigids f' g' h' = ty := by
  obtain ⟨args, effects, modes, length, effectsLength, modesLength, argsOk, effectsWF, modesWF,
    rfl⟩ := inst
  change args.length = scheme.arity at length
  change effects.length = scheme.effects at effectsLength
  change modes.length = scheme.modes at modesLength
  let f' : Nat → Ty V := fun l => if l < k then f l else args.getD (l - k) (.prim .int)
  let g' : Nat → Eff V := fun l =>
    if l < k then g l else if l < k + scheme.arity then .pure
      else effects.getD (l - k - scheme.arity) .pure
  let h' : Nat → Mode V := fun l =>
    if l < k then h l else if l < k + scheme.arity + scheme.effects then .borrow
      else modes.getD (l - k - scheme.arity - scheme.effects) .borrow
  refine ⟨f', g', h', fun l hl => by simp [f', g', h', hl], ?_, ?_, ?_, ?_⟩
  · intro l _
    by_cases hl : l < k
    · simpa [f', hl] using images l hl
    · simp only [f', if_neg hl]
      exact getD_cases
        (P := fun ty : Ty V => ty.WF k' ∧ ¬ ty.Affine sig ∧ ty.ModesOk sig) argsOk
        ⟨by simp [Ty.WF, Ty.Scoped], by simp [Ty.Affine, Ty.head?], by simp [Ty.ModesOk]⟩ _
  · intro l _
    by_cases hl : l < k
    · simpa [g', hl] using effectImages l hl
    · simp only [g', if_neg hl]
      split
      · simp [Eff.WF, Eff.Scoped]
      · exact getD_cases (P := fun effect : Eff V => effect.WF k') effectsWF
          (by simp [Eff.WF, Eff.Scoped]) _
  · intro l _
    by_cases hl : l < k
    · simpa [h', hl] using modeImages l hl
    · simp only [h', if_neg hl]
      split
      · simp [Mode.WF, Mode.Scoped]
      · exact getD_cases (P := fun mode : Mode V => mode.WF k') modesWF
          (by simp [Mode.WF, Mode.Scoped]) _
  · show (scheme.body.subst (.instantiate (rigidBlock k scheme.arity)
        (effRigidBlock (k + scheme.arity) scheme.effects)
        (modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes))).subst
          (.rigids f' g' h') =
      (scheme.body.subst (.rigids f g h)).subst (.instantiate args effects modes)
    rw [Ty.subst_subst, Ty.subst_subst]
    refine Ty.subst_congr wf ?_ ?_ (fun _ _ => rfl) ?_ ?_ (fun _ _ => rfl) ?_ ?_
      (fun _ _ => rfl)
    · intro i hi
      have block : (rigidBlock k scheme.arity : List (Ty V)).getD i (.bvar i) = .rigid (k + i) := by
        simp [rigidBlock, List.getD_eq_getElem?_getD, hi]
      show ((rigidBlock k scheme.arity).getD i (.bvar i)).subst (.rigids f' g' h') =
        args.getD i (.bvar i)
      rw [block]
      show f' (k + i) = args.getD i (.bvar i)
      simp only [f', if_neg (show ¬ k + i < k by omega), Nat.add_sub_cancel_left]
      exact getD_eq_getD (by omega) _ _
    · intro l hl
      show f' l = (f l).subst (.instantiate args effects modes)
      rw [instantiate_wf_eq (images l hl).1]
      simp [f', hl]
    · intro i hi
      have block : (effRigidBlock (k + scheme.arity) scheme.effects : List (Eff V)).getD i
          (.bvar i) = .rigid (k + scheme.arity + i) := by
        simp [effRigidBlock, List.getD_eq_getElem?_getD, hi]
      show ((effRigidBlock (k + scheme.arity) scheme.effects).getD i (.bvar i)).subst
        (.rigids f' g' h') = effects.getD i (.bvar i)
      rw [block]
      show g' (k + scheme.arity + i) = effects.getD i (.bvar i)
      simp only [g', if_neg (show ¬ k + scheme.arity + i < k by omega),
        if_neg (show ¬ k + scheme.arity + i < k + scheme.arity by omega),
        show k + scheme.arity + i - k - scheme.arity = i by omega]
      exact getD_eq_getD (by omega) _ _
    · intro l hl
      show g' l = (g l).subst (.instantiate args effects modes)
      rw [instantiate_wf_eq_eff (effectImages l hl)]
      simp [g', hl]
    · intro i hi
      have block : (modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes :
          List (Mode V)).getD i (.bvar i) = .rigid (k + scheme.arity + scheme.effects + i) := by
        simp [modeRigidBlock, List.getD_eq_getElem?_getD, hi]
      show ((modeRigidBlock (k + scheme.arity + scheme.effects) scheme.modes).getD i
        (.bvar i)).subst (.rigids f' g' h') = modes.getD i (.bvar i)
      rw [block]
      show h' (k + scheme.arity + scheme.effects + i) = modes.getD i (.bvar i)
      simp only [h', if_neg (show ¬ k + scheme.arity + scheme.effects + i < k by omega),
        if_neg (show ¬ k + scheme.arity + scheme.effects + i <
          k + scheme.arity + scheme.effects by omega),
        show k + scheme.arity + scheme.effects + i - k - scheme.arity - scheme.effects = i by
          omega]
      exact getD_eq_getD (by omega) _ _
    · intro l hl
      show h' l = (h l).subst (.instantiate args effects modes)
      rw [instantiate_wf_eq_mode (modeImages l hl)]
      simp [h', hl]

end Scheme

/-! ## Declarations -/

theorem Signature.data?_eq_some {sig : Signature} (found : sig.data? type = some decl) :
    sig[type]? = some (.data decl) ∧ decl.WF ∧ decl.AffineClosed sig := by
  unfold Signature.data? at found
  split at found
  · rename_i other equal
    split at found
    · rename_i ok
      cases found
      exact ⟨equal, ok⟩
    · cases found
  · cases found

theorem Signature.entity?_eq_some {sig : Signature} (found : sig.entity? entity = some decl) :
    sig[entity]? = some (.entity decl) ∧ decl.WF sig := by
  unfold Signature.entity? at found
  split at found
  · rename_i other equal
    split at found
    · rename_i ok
      cases found
      exact ⟨equal, ok⟩
    · cases found
  · cases found

theorem Signature.ctorScheme_eq_some {sig : Signature}
    (found : sig.ctorScheme ref = some scheme) :
    ∃ decl ctor, sig.data? ref.type = some decl ∧ decl.ctors[ref.index]? = some ctor ∧
      scheme = decl.ctorScheme sig ref.type ctor := by
  simp only [Signature.ctorScheme, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at found
  obtain ⟨decl, data, ctor, at_, rfl⟩ := found
  exact ⟨decl, ctor, data, at_, rfl⟩

/-- Constructor schemes are closed, and follow the kind rule for modes. -/
theorem Signature.ctorScheme_ok {sig : Signature} (found : sig.ctorScheme ref = some scheme) :
    scheme.WF 0 ∧ scheme.body.ModesOk sig := by
  obtain ⟨decl, ctor, data, at_, rfl⟩ := Signature.ctorScheme_eq_some found
  have mem := List.mem_of_getElem? at_
  obtain ⟨_, wf, closed⟩ := Signature.data?_eq_some data
  have selfWF : (decl.selfTy ref.type).Scoped 0 (decl.params + ctor.existentials) 0 0 ∧
      (decl.selfTy ref.type).ModesOk sig := by
    unfold DataDecl.selfTy
    have : ∀ (args : List SemTy) (head : SemTy),
        head.Scoped 0 (decl.params + ctor.existentials) 0 0 → head.ModesOk sig →
        (∀ arg ∈ args, arg.Scoped 0 (decl.params + ctor.existentials) 0 0 ∧
          arg.ModesOk sig) →
        (Ty.apps head args).Scoped 0 (decl.params + ctor.existentials) 0 0 ∧
          (Ty.apps head args).ModesOk sig := by
      intro args
      induction args with
      | nil => exact fun head scoped_ ok _ => ⟨scoped_, ok⟩
      | cons arg args ih =>
          intro head scoped_ ok each
          have first := each arg (by simp)
          exact ih (.app head arg) ⟨scoped_, first.1⟩ ⟨ok, first.2⟩
            (fun x hx => each x (by simp [hx]))
    refine this _ _ trivial (by simp [Ty.ModesOk]) ?_
    intro arg harg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp harg
    rw [List.mem_range] at hi
    refine ⟨?_, by simp [Ty.ModesOk]⟩
    simp only [Ty.Scoped]
    omega
  have fields : ∀ field ∈ ctor.fields,
      field.Scoped 0 (decl.params + ctor.existentials) 0 0 ∧ field.ModesOk sig :=
    fun field hfield => ⟨wf ctor mem field hfield, closed.2.2 ctor mem field hfield⟩
  show (ctor.fields.foldr (fun field rest => .arrow field (field.fieldMode sig) .pure rest)
      (decl.selfTy ref.type)).Scoped 0 (decl.params + ctor.existentials) 0 0 ∧
    (ctor.fields.foldr (fun field rest => .arrow field (field.fieldMode sig) .pure rest)
      (decl.selfTy ref.type)).ModesOk sig
  generalize ctor.fields = list at fields ⊢
  induction list with
  | nil => exact selfWF
  | cons field list ih =>
      have first := fields field (by simp)
      have rest := ih (fun x hx => fields x (by simp [hx]))
      simp only [List.foldr_cons, Ty.Scoped, Ty.ModesOk, Ty.fieldMode, Eff.Scoped]
      split
      · rename_i affine
        exact ⟨⟨first.1, trivial, trivial, rest.1⟩, .inr affine, first.2, rest.2⟩
      · exact ⟨⟨first.1, trivial, trivial, rest.1⟩, .inl trivial, first.2, rest.2⟩

/-- Plain data has no arrows, so it follows the kind rule for modes. -/
private theorem Ty.modesOk_of_isPlain {ty : Ty V} (plain : ty.isPlain marked = true) :
    ty.ModesOk sig := by
  cases ty with
  | prim _ | con _ | bvar _ | rigid _ | var _ => simp [Ty.ModesOk]
  | arrow _ _ _ _ => simp [Ty.isPlain] at plain
  | app function argument =>
      simp only [Ty.isPlain, Bool.and_eq_true] at plain
      exact ⟨Ty.modesOk_of_isPlain plain.1, Ty.modesOk_of_isPlain plain.2⟩

/-- Borrowing arrows between well-scoped types that follow the kind rule. -/
private theorem Ty.arrows_ok {domains : List (Ty V)} {codomain : Ty V}
    (each : ∀ domain ∈ domains, domain.Scoped k n m p ∧ domain.ModesOk sig)
    (result : codomain.Scoped k n m p ∧ codomain.ModesOk sig) :
    (Ty.arrows domains codomain).Scoped k n m p ∧ (Ty.arrows domains codomain).ModesOk sig := by
  induction domains with
  | nil => exact result
  | cons domain domains ih =>
      have first := each domain (by simp)
      have rest := ih (fun x hx => each x (by simp [hx]))
      exact ⟨⟨first.1, trivial, trivial, rest.1⟩, .inl trivial, first.2, rest.2⟩

/-- The columns of a declared entity, as they occur in operator schemes. -/
private theorem Signature.entity?_columns {sig : Signature} (found : sig.entity? entity = some decl) :
    ∀ column ∈ decl.columns, column.Scoped 0 1 0 0 ∧ column.ModesOk sig := by
  intro column mem
  have ok := (Signature.entity?_eq_some found).2 column mem
  exact ⟨ok.1, Ty.modesOk_of_isPlain ok.2.1.2⟩

private theorem Signature.column?_ok {sig : Signature}
    (found : sig.column? entity column = some columnTy) :
    columnTy.Scoped 0 1 0 0 ∧ columnTy.ModesOk sig := by
  simp only [Signature.column?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨decl, data, at_⟩ := found
  exact Signature.entity?_columns data _ (List.mem_of_getElem? at_)

/-- Operator schemes are closed, and follow the kind rule for modes. -/
theorem PrimOp.scheme_ok {op : PrimOp} {scheme : Scheme Empty} (found : op.scheme sig = some scheme) :
    scheme.WF 0 ∧ scheme.body.ModesOk sig := by
  cases op with
  | intAdd | intSub =>
      cases found
      simp [Scheme.WF, Scheme.mono, Ty.arrows, Ty.Scoped, Ty.ModesOk, Mode.Scoped, Eff.Scoped,
        Mode.IsBorrow]
  | intLt | charLt =>
      simp only [PrimOp.scheme] at found
      split at found
      · cases found
        simp [Scheme.WF, Scheme.mono, Ty.arrows, Ty.bool, Ty.Scoped, Ty.ModesOk, Mode.Scoped,
          Eff.Scoped, Mode.IsBorrow]
      · cases found
  | db op =>
      simp only [PrimOp.scheme, DbOp.scheme] at found
      split at found
      case isFalse => cases found
      rename_i hasDb
      have dbAffine := hasDb.affine (V := Empty) (.bvar 0)
      cases op with
      | field entity column =>
          simp only [Option.map_eq_some_iff] at found
          obtain ⟨columnTy, data, rfl⟩ := found
          have ok := Signature.column?_ok data
          simp [Scheme.WF, Ty.entity, Ty.Scoped, Ty.ModesOk, Mode.Scoped, Eff.Scoped,
            Mode.IsBorrow, ok.1, ok.2]
      | id entity =>
          simp only [Option.map_eq_some_iff] at found
          obtain ⟨_, _, rfl⟩ := found
          simp [Scheme.WF, Ty.entity, Ty.Scoped, Ty.ModesOk, Mode.Scoped, Eff.Scoped,
            Mode.IsBorrow]
      | fold entity =>
          simp only [Option.map_eq_some_iff] at found
          obtain ⟨_, _, rfl⟩ := found
          simp [Scheme.WF, Ty.entity, Ty.db, Ty.Scoped, Ty.ModesOk, Mode.Scoped, Eff.Scoped,
            Mode.IsBorrow]
      | assign entity column =>
          simp only [Option.map_eq_some_iff] at found
          obtain ⟨columnTy, data, rfl⟩ := found
          have ok := Signature.column?_ok data
          refine Ty.arrows_ok (sig := sig) ?_ (by simp [Ty.draft, Ty.Scoped, Ty.ModesOk])
          simp [Ty.entity, Ty.Scoped, Ty.ModesOk, ok.1, ok.2]
      | insert entity =>
          simp only [Option.map_eq_some_iff] at found
          obtain ⟨decl, data, rfl⟩ := found
          exact Ty.arrows_ok (Signature.entity?_columns data)
            (by simp [Ty.draft, Ty.Scoped, Ty.ModesOk])
      | andThen =>
          cases found
          exact Ty.arrows_ok (by simp [Ty.draft, Ty.Scoped, Ty.ModesOk])
            (by simp [Ty.draft, Ty.Scoped, Ty.ModesOk])
      | persist =>
          cases found
          simp [Scheme.WF, Ty.db, Ty.draft, Ty.anyDb, Ty.Scoped, Ty.ModesOk, Mode.Scoped,
            Eff.Scoped, Mode.IsBorrow]
          exact dbAffine

/-- An instance of a constructor's scheme takes its fields, instantiated, and
gives the data type at its arguments; `hidden` are the constructor's own
variables. -/
theorem DataDecl.ctorScheme_instanceIn {sig : Signature} {decl : DataDecl} {type : DeclId}
    {ctor : CtorDecl} (found : sig.data? type = some decl) (mem : ctor ∈ decl.ctors)
    (inst : (decl.ctorScheme sig type ctor).InstanceIn sig k ty) :
    ∃ args hidden : List SemTy, args.length = decl.params ∧ hidden.length = ctor.existentials ∧
      (∀ arg ∈ args ++ hidden, arg.WF k ∧ ¬ arg.Affine sig ∧ arg.ModesOk sig) ∧
      ty = ctor.fields.foldr
        (fun field rest => .arrow (field.instantiate (args ++ hidden) [] [])
          (field.fieldMode sig) .pure rest) (Ty.apps (.con type) args) := by
  obtain ⟨all, effects, modes, length, effectsLength, modesLength, argsOk, _, _, rfl⟩ := inst
  change all.length = decl.params + ctor.existentials at length
  obtain rfl : effects = [] := List.eq_nil_of_length_eq_zero effectsLength
  obtain rfl : modes = [] := List.eq_nil_of_length_eq_zero modesLength
  refine ⟨all.take decl.params, all.drop decl.params, by simp; omega, by simp; omega,
    by simpa only [List.take_append_drop] using argsOk, ?_⟩
  rw [List.take_append_drop]
  have self : (decl.selfTy type).instantiate all [] [] =
      Ty.apps (.con type) (all.take decl.params) := by
    unfold DataDecl.selfTy
    rw [Ty.instantiate_apps, List.map_map]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro i hi _
      have lt : i < all.length := by simp at hi; omega
      simp [Ty.instantiate, Ty.subst, Ty.Subst.instantiate, List.getD_eq_getElem?_getD, lt]
  show (ctor.fields.foldr (fun field rest => .arrow field (field.fieldMode sig) .pure rest)
      (decl.selfTy type)).instantiate all [] [] = _
  rw [← self]
  generalize ctor.fields = fields
  induction fields with
  | nil => rfl
  | cons field fields ih =>
      rw [List.foldr_cons, List.foldr_cons, ← ih]
      have mode : (field.fieldMode sig : SemMode).subst (.instantiate all [] []) =
          field.fieldMode sig := by
        unfold Ty.fieldMode
        split <;> rfl
      simp only [Ty.instantiate, Ty.subst, Eff.subst, mode]

/-- The usage of a field does not depend on what the declaration's variables
stand for. -/
theorem Usage.ofTy_instantiate {field : SemTy} {args : List SemTy}
    (notAffine : ∀ arg ∈ args, ¬ arg.Affine sig) :
    Usage.ofTy sig (field.instantiate args [] []) = Usage.ofTy sig field := by
  simp only [Usage.ofTy, Ty.affine_instantiate notAffine]

/-- A match branch's context is well formed if the types it is instantiated with
are. -/
theorem CtorDecl.fieldCtx_wf {sig : Signature} {decl : DataDecl} {ctor : CtorDecl}
    {args hidden : List SemTy}
    (found : sig.data? type = some decl) (mem : ctor ∈ decl.ctors)
    (lengths : args.length = decl.params ∧ hidden.length = ctor.existentials)
    (wf : ∀ ty ∈ args ++ hidden, ty.WF k) : (ctor.fieldCtx args hidden).WF k := by
  intro scheme hscheme
  simp only [CtorDecl.fieldCtx, List.mem_reverse, List.mem_map] at hscheme
  obtain ⟨field, hfield, rfl⟩ := hscheme
  have scoped_ := (Signature.data?_eq_some found).2.1 ctor mem field hfield
  refine Ty.instantiate_scoped (rigids := k) (binders' := 0) (effects' := 0) (modes' := 0)
    ?_ wf (by simp) (by simp)
  have total : (args ++ hidden).length = decl.params + ctor.existentials := by
    rw [List.length_append, lengths.1, lengths.2]
  rw [total]
  exact Ty.Scoped.mono scoped_ (Nat.zero_le _) (le_refl _) (le_refl _) (le_refl _)

end EPL
