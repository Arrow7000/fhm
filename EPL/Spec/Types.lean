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

theorem Ty.apps_con_inj {type type' : DeclId} {args args' : List (Ty V)}
    (equal : Ty.apps (.con type) args = Ty.apps (.con type') args') :
    type = type' ∧ args = args' := by
  sorry

theorem Ty.apps_con_ne_arrow {type : DeclId} {args : List (Ty V)} :
    Ty.apps (.con type) args ≠ .arrow domain mode effect codomain := by
  sorry

theorem Ty.apps_con_ne_prim {type : DeclId} {args : List (Ty V)} :
    Ty.apps (.con type) args ≠ .prim name := by
  sorry

theorem Ty.head?_apps {head : Ty V} {args : List (Ty V)} :
    (Ty.apps head args).head? = head.head? := by
  sorry

theorem Ty.substRigids_apps (head : Ty V) (args : List (Ty V)) :
    (Ty.apps head args).substRigids f g h =
      Ty.apps (head.substRigids f g h) (args.map (·.substRigids f g h)) := by
  sorry

theorem Ty.instantiate_apps (head : Ty V) (rest : List (Ty V)) :
    (Ty.apps head rest).instantiate args effects modes =
      Ty.apps (head.instantiate args effects modes)
        (rest.map (·.instantiate args effects modes)) := by
  sorry

theorem Ty.apps_wf {head : Ty V} {args : List (Ty V)} :
    (Ty.apps head args).WF k ↔ head.WF k ∧ ∀ arg ∈ args, arg.WF k := by
  sorry

theorem Ty.apps_modesOk {head : Ty V} {args : List (Ty V)} :
    (Ty.apps head args).ModesOk sig ↔ head.ModesOk sig ∧ ∀ arg ∈ args, arg.ModesOk sig := by
  sorry

/-! ## Affine types and the kind rule for modes, under substitution -/

/-- With `Db` declared, `Db version` is affine. -/
theorem Signature.HasDb.affine {sig : Signature} (hasDb : sig.HasDb) (version : Ty V) :
    (Ty.db version).Affine sig := by
  sorry

theorem Ty.affine_substRigids {ty : Ty V} (wf : ty.WF k)
    (notAffine : ∀ l < k, ¬ (f l).Affine sig) :
    (ty.substRigids f g h).Affine sig ↔ ty.Affine sig := by
  sorry

theorem Ty.modesOk_substRigids {ty : Ty V} (wf : ty.WF k)
    (notAffine : ∀ l < k, ¬ (f l).Affine sig) (modesOk : ∀ l < k, (f l).ModesOk sig)
    (ok : ty.ModesOk sig) : (ty.substRigids f g h).ModesOk sig := by
  sorry

theorem Ty.affine_instantiate {ty : Ty V} {args : List (Ty V)}
    (notAffine : ∀ arg ∈ args, ¬ arg.Affine sig) :
    (ty.instantiate args effects modes).Affine sig ↔ ty.Affine sig := by
  sorry

theorem Ty.modesOk_instantiate {ty : Ty V} {args : List (Ty V)}
    (notAffine : ∀ arg ∈ args, ¬ arg.Affine sig) (modesOk : ∀ arg ∈ args, arg.ModesOk sig)
    (ok : ty.ModesOk sig) : (ty.instantiate args effects modes).ModesOk sig := by
  sorry

/-! ## Instances of schemes -/

namespace Scheme

theorem instanceIn_mono {ty ty' : Ty V} :
    (Scheme.mono ty').InstanceIn sig k ty ↔ ty = ty' := by
  sorry

theorem InstanceIn.mono_depth {scheme : Scheme V} (inst : scheme.InstanceIn sig k ty)
    (le : k ≤ k') : scheme.InstanceIn sig k' ty := by
  sorry

theorem InstanceIn.wf {scheme : Scheme V} (inst : scheme.InstanceIn sig k' ty)
    (wf : scheme.WF k) (le : k ≤ k') : ty.WF k' := by
  sorry

theorem InstanceIn.affine_iff {scheme : Scheme V} (inst : scheme.InstanceIn sig k ty) :
    ty.Affine sig ↔ scheme.body.Affine sig := by
  sorry

theorem InstanceIn.modesOk {scheme : Scheme V} (inst : scheme.InstanceIn sig k ty)
    (ok : scheme.body.ModesOk sig) : ty.ModesOk sig := by
  sorry

/-- Every scheme has an instance. -/
theorem InstanceIn.exists (sig : Signature) (k : Nat) (scheme : Scheme V) :
    ∃ ty, scheme.InstanceIn sig k ty := by
  sorry

/-- The generic instance is one. -/
theorem InstanceIn.skolemize (sig : Signature) (scheme : Scheme V) (k : Nat) :
    scheme.InstanceIn sig (k + scheme.depth) (scheme.skolemize k) := by
  sorry

/-- Substituting for the rigid variables of an instance gives an instance of the
substituted scheme. -/
theorem InstanceIn.substRigids {scheme : Scheme V} (inst : scheme.InstanceIn sig k ty)
    (wf : scheme.WF k)
    (images : ∀ l < k, (f l).WF k' ∧ ¬ (f l).Affine sig ∧ (f l).ModesOk sig)
    (effectImages : ∀ l < k, (g l).WF k') (modeImages : ∀ l < k, (h l).WF k') :
    (scheme.substRigids f g h).InstanceIn sig k' (ty.substRigids f g h) := by
  sorry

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
  sorry

end Scheme

/-! ## Declarations -/

theorem Signature.data?_eq_some {sig : Signature} (found : sig.data? type = some decl) :
    sig[type]? = some (.data decl) ∧ decl.WF ∧ decl.AffineClosed sig := by
  sorry

theorem Signature.entity?_eq_some {sig : Signature} (found : sig.entity? entity = some decl) :
    sig[entity]? = some (.entity decl) ∧ decl.WF sig := by
  sorry

theorem Signature.ctorScheme_eq_some {sig : Signature}
    (found : sig.ctorScheme ref = some scheme) :
    ∃ decl ctor, sig.data? ref.type = some decl ∧ decl.ctors[ref.index]? = some ctor ∧
      scheme = decl.ctorScheme sig ref.type ctor := by
  sorry

/-- Constructor schemes are closed, and follow the kind rule for modes. -/
theorem Signature.ctorScheme_ok {sig : Signature} (found : sig.ctorScheme ref = some scheme) :
    scheme.WF 0 ∧ scheme.body.ModesOk sig := by
  sorry

/-- Operator schemes are closed, and follow the kind rule for modes. -/
theorem PrimOp.scheme_ok {op : PrimOp} {scheme : Scheme Empty} (found : op.scheme sig = some scheme) :
    scheme.WF 0 ∧ scheme.body.ModesOk sig := by
  sorry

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
  sorry

/-- The usage of a field does not depend on what the declaration's variables
stand for. -/
theorem Usage.ofTy_instantiate {field : SemTy} {args : List SemTy}
    (notAffine : ∀ arg ∈ args, ¬ arg.Affine sig) :
    Usage.ofTy sig (field.instantiate args [] []) = Usage.ofTy sig field := by
  sorry

/-- A match branch's context is well formed if the types it is instantiated with
are. -/
theorem CtorDecl.fieldCtx_wf {sig : Signature} {decl : DataDecl} {ctor : CtorDecl}
    {args hidden : List SemTy}
    (found : sig.data? type = some decl) (mem : ctor ∈ decl.ctors)
    (lengths : args.length = decl.params ∧ hidden.length = ctor.existentials)
    (wf : ∀ ty ∈ args ++ hidden, ty.WF k) : (ctor.fieldCtx args hidden).WF k := by
  sorry

end EPL
