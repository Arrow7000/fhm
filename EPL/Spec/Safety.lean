import EPL.Programs
import EPL.Spec.Eval
import EPL.Spec.Exhaustive
import EPL.Spec.OwnedSubst

/-!
# Safety: an owned program never gets stuck

`Config sig k ty store expr` is what holds all along a run: the store is well
formed, and the program is `Owned` at the current version. A step keeps it if
the values in the store are exhaustive too, and then they stay so
(`Config.step_of_exhaustive`), and the program can always step, unless it is a
value (`Config.progress`). A read of a stale entity would be stuck, so there is
none.
-/

namespace EPL

/-! ## Application spines -/

/-- `Peel ty domains result`: `ty` is an arrow of these domains onto `result`. -/
private inductive Peel : SemTy → List SemTy → SemTy → Prop
  | nil : Peel ty [] ty
  | cons : Peel rest domains result → Peel (.arrow domain mode effect rest) (domain :: domains) result

private theorem Peel.nil_inv (peel : Peel head [] ty) : head = ty := by
  cases peel; rfl

private theorem Peel.cons_inv (peel : Peel head (d :: ds) ty) :
    ∃ mode effect rest, head = .arrow d mode effect rest ∧ Peel rest ds ty := by
  cases peel with
  | cons rest => exact ⟨_, _, _, rfl, rest⟩

private theorem Peel.snoc (peel : Peel head domains ty)
    (arrow : ty = .arrow domain mode effect result) : Peel head (domains ++ [domain]) result := by
  induction peel with
  | nil => subst arrow; exact .cons .nil
  | cons _ ih => exact .cons (ih arrow)

private theorem forall₂_snoc {R : α → β → Prop} {xs : List α} {x : α} {ys : List β}
    (h : List.Forall₂ R (xs ++ [x]) ys) :
    ∃ ys' y, ys = ys' ++ [y] ∧ List.Forall₂ R xs ys' ∧ R x y := by
  induction xs generalizing ys with
  | nil =>
      cases h with
      | cons hxy rest => cases rest; exact ⟨[], _, rfl, .nil, hxy⟩
  | cons a as ih =>
      cases h with
      | cons hay rest =>
          obtain ⟨ys', y, rfl, h1, h2⟩ := ih rest
          exact ⟨_ :: ys', y, rfl, .cons hay h1, h2⟩

private theorem forall₂_append_one {R : α → β → Prop} {xs : List α} {x : α} {ys : List β} {y : β}
    (h : List.Forall₂ R xs ys) (last : R x y) : List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons last .nil
  | cons head _ ih => exact .cons head ih

private theorem spine_typing (typing : RuntimeTyping sig k ctx eff expr ty) :
    ∃ headTy domains, RuntimeTyping sig k ctx eff expr.spine.1 headTy ∧ Peel headTy domains ty ∧
      List.Forall₂ (fun a d => RuntimeTyping sig k ctx eff a d) expr.spine.2 domains := by
  induction expr using Expr.induction generalizing ty with
  | app function argument passing via ihf _ _ =>
      cases typing with
      | app hf ha _ =>
          obtain ⟨headTy, domains, h1, h2, h3⟩ := ihf hf
          exact ⟨headTy, domains ++ [_], h1, h2.snoc rfl, forall₂_append_one h3 ha⟩
  | _ => exact ⟨ty, [], typing, .nil, .nil⟩

private theorem peel_foldr {fields : List α} {g : α → SemTy} {m : α → SemMode} {R : SemTy}
    (notArrow : ∀ d mode e c, R ≠ .arrow d mode e c)
    (peel : Peel (fields.foldr (fun f rest => .arrow (g f) (m f) .pure rest) R) domains ty) :
    domains = (fields.take domains.length).map g ∧ domains.length ≤ fields.length ∧
      ty = (fields.drop domains.length).foldr (fun f rest => .arrow (g f) (m f) .pure rest) R := by
  induction domains generalizing fields with
  | nil => exact ⟨rfl, Nat.zero_le _, peel.nil_inv.symm⟩
  | cons d ds ih =>
      cases fields with
      | nil =>
          obtain ⟨_, _, _, h, _⟩ := peel.cons_inv
          exact absurd h (notArrow _ _ _ _)
      | cons f fs =>
          obtain ⟨_, _, _, h, rest⟩ := peel.cons_inv
          rw [List.foldr_cons, Ty.arrow.injEq] at h
          obtain ⟨rfl, -, -, rfl⟩ := h
          obtain ⟨h1, h2, h3⟩ := ih rest
          refine ⟨?_, Nat.succ_le_succ h2, h3⟩
          simp only [List.length_cons, List.take_succ_cons, List.map_cons]
          rw [← h1]

private theorem instantiate_arrows (domains : List SemTy) (codomain : SemTy) :
    (Ty.arrows domains codomain).instantiate args effects modes =
      Ty.arrows (domains.map (·.instantiate args effects modes))
        (codomain.instantiate args effects modes) := by
  induction domains with
  | nil => rfl
  | cons d ds ih =>
      show Ty.arrow (d.instantiate args effects modes) .borrow .pure
        ((Ty.arrows ds codomain).instantiate args effects modes) = _
      rw [ih]; rfl

/-- The type has at least this many arrows. -/
private def Arrows : Nat → SemTy → Prop
  | 0, _ => True
  | n + 1, ty => ∃ d m e c, ty = .arrow d m e c ∧ Arrows n c

private theorem Arrows.peel (arrows : Arrows n head) (peel : Peel head domains ty)
    (short : domains.length < n) : ∃ d m e c, ty = .arrow d m e c := by
  induction peel generalizing n with
  | nil =>
      cases n with
      | zero => exact absurd short (Nat.not_lt_zero _)
      | succ n =>
          obtain ⟨d, m, e, c, rfl, _⟩ := arrows
          exact ⟨d, m, e, c, rfl⟩
  | cons _ ih =>
      cases n with
      | zero => exact absurd short (Nat.not_lt_zero _)
      | succ n =>
          obtain ⟨d, m, e, c, h, rest⟩ := arrows
          cases h
          exact ih rest (Nat.lt_of_succ_lt_succ short)

private theorem dbOp_scheme_hasDb {sig : Signature} {op : DbOp} (found : op.scheme sig = some scheme) :
    sig.HasDb := by
  unfold DbOp.scheme at found
  by_cases h : sig.HasDb
  · exact h
  · rw [if_neg h] at found; cases found

private theorem arity_arrows {sig : Signature} {op : PrimOp} (found : op.scheme sig = some scheme)
    (arity : op.arity = some n) (inst : scheme.InstanceIn sig k headTy) : Arrows n headTy := by
  obtain ⟨args, effects, modes, _, _, _, _, _, _, rfl⟩ := inst
  cases op with
  | intAdd | intSub =>
      cases found; cases arity
      exact ⟨_, _, _, _, rfl, _, _, _, _, rfl, trivial⟩
  | intLt | charLt =>
      cases arity
      simp only [PrimOp.scheme] at found
      split at found
      · cases found; exact ⟨_, _, _, _, rfl, _, _, _, _, rfl, trivial⟩
      · cases found
  | db op =>
      simp only [PrimOp.scheme] at found
      have hasDb := dbOp_scheme_hasDb found
      simp only [DbOp.scheme, if_pos hasDb] at found
      cases op with
      | field entity column =>
          cases arity
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
          exact ⟨_, _, _, _, rfl, trivial⟩
      | id entity =>
          cases arity
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
          exact ⟨_, _, _, _, rfl, trivial⟩
      | fold entity =>
          cases arity
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
          exact ⟨_, _, _, _, rfl, _, _, _, _, rfl, _, _, _, _, rfl, trivial⟩
      | persist =>
          cases arity; cases found
          exact ⟨_, _, _, _, rfl, _, _, _, _, rfl, trivial⟩
      | assign _ _ => cases arity
      | insert _ => cases arity
      | andThen => cases arity

/-- The scheme of a draft builder is pure arrows onto `Draft`. -/
private theorem builder_scheme {sig : Signature} {op : PrimOp} (found : op.scheme sig = some scheme)
    (arity : op.arity = none) :
    sig.HasDb ∧ ∃ domains, scheme = ⟨1, 0, 0, Ty.arrows domains (Ty.draft (.bvar 0))⟩ ∧
      ((∃ entity column columnTy, op = .db (.assign entity column) ∧
          sig.column? entity column = some columnTy ∧
          domains = [Ty.entity entity (.bvar 0), columnTy]) ∨
        (∃ entity decl, op = .db (.insert entity) ∧ sig.entity? entity = some decl ∧
          domains = decl.columns) ∨
        (op = .db .andThen ∧ domains = [Ty.draft (.bvar 0), Ty.draft (.bvar 0)])) := by
  cases op with
  | intAdd | intSub | intLt | charLt => cases arity
  | db op =>
      simp only [PrimOp.scheme] at found
      have hasDb := dbOp_scheme_hasDb found
      simp only [DbOp.scheme, if_pos hasDb] at found
      refine ⟨hasDb, ?_⟩
      cases op with
      | field _ _ | id _ | fold _ | persist => cases arity
      | assign entity column =>
          obtain ⟨columnTy, hc, rfl⟩ := Option.map_eq_some_iff.mp found
          exact ⟨_, rfl, .inl ⟨entity, column, columnTy, rfl, hc, rfl⟩⟩
      | insert entity =>
          obtain ⟨decl, hd, rfl⟩ := Option.map_eq_some_iff.mp found
          exact ⟨_, rfl, .inr (.inl ⟨entity, decl, rfl, hd, rfl⟩)⟩
      | andThen =>
          cases found
          exact ⟨_, rfl, .inr (.inr ⟨rfl, rfl⟩)⟩

private theorem peel_arrows {ds : List SemTy} {R : SemTy} (notArrow : ∀ d m e c, R ≠ .arrow d m e c)
    (peel : Peel (Ty.arrows ds R) domains ty) :
    domains = ds.take domains.length ∧ domains.length ≤ ds.length ∧
      ty = Ty.arrows (ds.drop domains.length) R := by
  have := peel_foldr (g := fun d : SemTy => d) (m := fun _ => Mode.borrow) notArrow
    (show Peel (ds.foldr (fun f rest => .arrow f .borrow .pure rest) R) domains ty from peel)
  simpa [Ty.arrows] using this

private theorem primOp_peel {sig : Signature} {op : PrimOp} (found : op.scheme sig = some scheme)
    (inst : scheme.InstanceIn sig k headTy) (peel : Peel headTy domains ty) :
    (∃ d m e c, ty = .arrow d m e c) ∨ (∃ n, op.arity = some n ∧ n ≤ domains.length) ∨
      (op.arity = none ∧ sig.HasDb ∧ ∃ v, ty = Ty.draft v) := by
  cases arity : op.arity with
  | some n =>
      by_cases short : domains.length < n
      · exact .inl ((arity_arrows found arity inst).peel peel short)
      · exact .inr (.inl ⟨n, rfl, Nat.le_of_not_lt short⟩)
  | none =>
      obtain ⟨hasDb, ds, rfl, _⟩ := builder_scheme found arity
      obtain ⟨args, effects, modes, _, _, _, _, _, _, rfl⟩ := inst
      simp only [Scheme.inst, instantiate_arrows] at peel
      obtain ⟨_, _, rfl⟩ := peel_arrows (by intro d m e c h; cases h) peel
      cases h : (ds.map (·.instantiate args effects modes)).drop domains.length with
      | nil => exact .inr (.inr ⟨rfl, hasDb, _, rfl⟩)
      | cons d rest => exact .inl ⟨_, _, _, _, rfl⟩

/-! ## Values, by type -/

private theorem value_args {expr : Elab} (value : Eval.Value expr) :
    ∀ a ∈ expr.spine.2, Eval.Value a := by
  cases value with
  | lit => intro a h; cases h
  | lambda => intro a h; cases h
  | versioned => intro a h; cases h
  | primOp spine _ _ values => rw [spine]; exact values
  | draft spine _ values => rw [spine]; exact values
  | ctor spine values => rw [spine]; exact values

private theorem value_head {expr : Elab} (value : Eval.Value expr) :
    (∃ literal, expr = .lit literal) ∨ (∃ param mode body, expr = .lambda param mode body) ∨
      (∃ op, expr.spine.1 = .primOp op ∧ ∀ n, op.arity = some n → expr.spine.2.length < n) ∨
      (∃ ref, expr.spine.1 = .ctor ref) ∨ (∃ v, expr = .versioned v) := by
  cases value with
  | lit => exact .inl ⟨_, rfl⟩
  | lambda => exact .inr (.inl ⟨_, _, _, rfl⟩)
  | versioned => exact .inr (.inr (.inr (.inr ⟨_, rfl⟩)))
  | primOp spine ha short _ =>
      refine .inr (.inr (.inl ⟨_, by rw [spine], fun n h => ?_⟩))
      rw [ha] at h; cases h; rw [spine]; exact short
  | draft spine ha _ =>
      refine .inr (.inr (.inl ⟨_, by rw [spine], fun n h => ?_⟩))
      rw [ha] at h; cases h
  | ctor spine _ => exact .inr (.inr (.inr (.inl ⟨_, by rw [spine]⟩)))

private theorem ctor_spine_typing {sig : Signature}
    (head : RuntimeTyping sig k ctx eff (.ctor ref : Elab) headTy) (peel : Peel headTy domains ty) :
    ∃ decl ctor, sig.data? ref.type = some decl ∧ decl.ctors[ref.index]? = some ctor ∧
      ∃ args hidden : List SemTy, args.length = decl.params ∧ hidden.length = ctor.existentials ∧
        (∀ arg ∈ args ++ hidden, arg.WF k ∧ ¬ arg.Affine sig ∧ arg.ModesOk sig) ∧
        domains = (ctor.fields.take domains.length).map
          (·.instantiate (args ++ hidden) [] []) ∧
        domains.length ≤ ctor.fields.length ∧
        ty = (ctor.fields.drop domains.length).foldr
          (fun field rest => .arrow (field.instantiate (args ++ hidden) [] [])
            (field.fieldMode sig) .pure rest) (Ty.apps (.con ref.type) args) := by
  cases head with
  | ctor found inst =>
      obtain ⟨decl, ctor, hd, hc, rfl⟩ := Signature.ctorScheme_eq_some found
      obtain ⟨args, hidden, h1, h2, h3, rfl⟩ :=
        DataDecl.ctorScheme_instanceIn hd (List.mem_of_getElem? hc) inst
      obtain ⟨p1, p2, p3⟩ := peel_foldr (fun _ _ _ _ => Ty.apps_con_ne_arrow) peel
      exact ⟨decl, ctor, hd, hc, args, hidden, h1, h2, h3, p1, p2, p3⟩

private theorem value_form {sig : Signature} {expr : Elab} (value : Eval.Value expr)
    (typing : RuntimeTyping sig k ctx eff expr ty) :
    (∃ literal, expr = .lit literal ∧ ty = literal.ty) ∨
    (∃ d m e c, ty = .arrow d m e c) ∨
    (∃ (ref : CtorRef) (args hidden : List SemTy) (decl : DataDecl) (ctor : CtorDecl),
      expr.spine.1 = .ctor ref ∧ sig.data? ref.type = some decl ∧
      decl.ctors[ref.index]? = some ctor ∧ ty = Ty.apps (.con ref.type) args ∧
      args.length = decl.params ∧ hidden.length = ctor.existentials ∧
      (∀ arg ∈ args ++ hidden, arg.WF k ∧ ¬ arg.Affine sig ∧ arg.ModesOk sig) ∧
      List.Forall₂ (fun a field => RuntimeTyping sig k ctx eff a
        (field.instantiate (args ++ hidden) [] [])) expr.spine.2 ctor.fields) ∨
    (∃ entity row tag, expr = .versioned (.entity entity row tag) ∧
      ty = Ty.entity entity (.rigid tag) ∧ (sig.entity? entity).isSome ∧ tag < k) ∨
    (∃ tag, expr = .versioned (.db tag) ∧ ty = Ty.db (.rigid tag) ∧ tag < k) ∨
    (∃ v op, ty = Ty.draft v ∧ sig.HasDb ∧ expr.spine.1 = .primOp op ∧ op.arity = none) := by
  rcases value_head value with ⟨l, rfl⟩ | ⟨p, m, b, rfl⟩ | ⟨op, head, short⟩ | ⟨ref, head⟩ |
    ⟨v, rfl⟩
  · cases typing; exact .inl ⟨l, rfl, rfl⟩
  · cases typing; exact .inr (.inl ⟨_, _, _, _, rfl⟩)
  · obtain ⟨headTy, domains, h1, h2, h3⟩ := spine_typing typing
    rw [head] at h1
    cases h1 with
    | primOp found inst =>
        rcases primOp_peel found inst h2 with h | ⟨n, ha, le⟩ | ⟨ha, hasDb, v, hv⟩
        · exact .inr (.inl h)
        · have := short n ha
          have := h3.length_eq
          omega
        · exact .inr (.inr (.inr (.inr (.inr ⟨v, op, hv, hasDb, head, ha⟩))))
  · obtain ⟨headTy, domains, h1, h2, h3⟩ := spine_typing typing
    rw [head] at h1
    obtain ⟨decl, ctor, hd, hc, args, hidden, l1, l2, wf, p1, p2, p3⟩ := ctor_spine_typing h1 h2
    cases rest : ctor.fields.drop domains.length with
    | cons f fs =>
        rw [rest] at p3
        exact .inr (.inl ⟨_, _, _, _, p3⟩)
    | nil =>
        rw [rest] at p3
        have full : domains.length = ctor.fields.length :=
          Nat.le_antisymm p2 (by simpa using rest)
        rw [full, List.take_length] at p1
        rw [p1, List.forall₂_map_right_iff] at h3
        exact .inr (.inr (.inl ⟨ref, args, hidden, decl, ctor, head, hd, hc, p3, l1, l2, wf, h3⟩))
  · cases typing with
    | entity h1 h2 => exact .inr (.inr (.inr (.inl ⟨_, _, _, rfl, rfl, h1, h2⟩)))
    | db h => exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl, h⟩))))

/-! ### The declarations that types name -/

private theorem sig_of_entity {sig : Signature} {entity : DeclId} (found : (sig.entity? entity).isSome)
    (data : sig[entity]? = some (.data decl)) : False := by
  obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp found
  rw [(Signature.entity?_eq_some h).1] at data
  cases data

private theorem data_ne_entity {sig : Signature} {entity : DeclId} (data : sig.data? entity = some decl)
    (found : (sig.entity? entity).isSome) : False :=
  sig_of_entity found (Signature.data?_eq_some data).1

private theorem db_noCtors {sig : Signature} {decl : DataDecl} (hasDb : sig.HasDb) (found : sig.data? 1 = some decl) :
    decl.ctors = [] := by
  have := (Signature.data?_eq_some found).1
  rw [hasDb.1] at this
  cases this; rfl

private theorem draft_noCtors {sig : Signature} {decl : DataDecl} (hasDb : sig.HasDb) (found : sig.data? 3 = some decl) :
    decl.ctors = [] := by
  have := (Signature.data?_eq_some found).1
  rw [hasDb.2.2] at this
  cases this; rfl

/-- A value of an entity type is a row of it, if a db value can only be typed in
a signature with `Db`. -/
private theorem entity_form {sig : Signature} {expr : Elab} {entity : DeclId} (value : Eval.Value expr)
    (found : (sig.entity? entity).isSome)
    (hasDb : ∀ tag, expr = .versioned (.db tag) → sig.HasDb)
    (typing : RuntimeTyping sig k ctx eff expr (Ty.entity entity version)) :
    ∃ row tag, expr = .versioned (.entity entity row tag) ∧ version = .rigid tag ∧ tag < k := by
  have shape : Ty.entity entity version = Ty.apps (.con entity) [version] := rfl
  rcases value_form value typing with ⟨l, _, h⟩ | ⟨d, m, e, c, h⟩ |
    ⟨ref, args, hidden, decl, ctor, _, hd, _, h, _⟩ | ⟨e', row, tag, rfl, h, _, lt⟩ |
    ⟨tag, rfl, h, _⟩ | ⟨v, op, h, db, _⟩
  · rw [shape] at h; cases l <;> exact absurd h Ty.apps_con_ne_prim
  · rw [shape] at h; exact absurd h Ty.apps_con_ne_arrow
  · rw [shape] at h
    obtain ⟨rfl, _⟩ := Ty.apps_con_inj h
    exact (data_ne_entity hd found).elim
  · simp only [Ty.entity, Ty.app.injEq, Ty.con.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨row, tag, rfl, rfl, lt⟩
  · simp only [Ty.entity, Ty.db, Ty.app.injEq, Ty.con.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact (sig_of_entity found (hasDb tag rfl).1).elim
  · simp only [Ty.entity, Ty.draft, Ty.app.injEq, Ty.con.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact (sig_of_entity found db.2.2).elim

private theorem lit_form {sig : Signature} {expr : Elab} (value : Eval.Value expr)
    (typing : RuntimeTyping sig k ctx eff expr (.prim name)) :
    ∃ literal, expr = .lit literal ∧ (literal.ty : SemTy) = .prim name := by
  rcases value_form value typing with ⟨l, rfl, h⟩ | ⟨d, m, e, c, h⟩ |
    ⟨ref, args, hidden, decl, ctor, _, _, _, h, _⟩ | ⟨e', row, tag, _, h, _⟩ |
    ⟨tag, _, h, _⟩ | ⟨v, op, h, _⟩
  · exact ⟨l, rfl, h.symm⟩
  · cases h
  · exact absurd h.symm Ty.apps_con_ne_prim
  all_goals cases h

private theorem owned_db_hasDb {sig : Signature}
    (owned : Owned sig cur k ctx locals eff before (.versioned (.db tag)) ty after) :
    sig.HasDb := by
  cases owned with
  | db h => exact h

private theorem held_nil (le : Held.Le ⟨[], state⟩ after) :
    after = ⟨[], after.db⟩ ∧ state.Le after.db := by
  obtain ⟨usages, db⟩ := after
  obtain ⟨h1, h2⟩ := le
  cases h1
  exact ⟨rfl, h2⟩

private theorem affine_apps_con {sig : Signature} {decl : DataDecl} (found : sig[type]? = some (.data decl))
    (affine : decl.affine = true) : (Ty.apps (.con type) args : SemTy).Affine sig := by
  unfold Ty.Affine
  rw [Ty.head?_apps]
  simp [Ty.head?, Signature.isAffine, found, affine]

private theorem not_affine_arrow {sig : Signature} : ¬ (Ty.arrow d m e c : SemTy).Affine sig := by
  simp [Ty.Affine, Ty.head?]

private theorem not_affine_prim {sig : Signature} : ¬ (Ty.prim name : SemTy).Affine sig := by
  simp [Ty.Affine, Ty.head?]

private theorem not_affine_entity {sig : Signature} {entity : DeclId} (found : (sig.entity? entity).isSome) :
    ¬ (Ty.entity entity v : SemTy).Affine sig := by
  obtain ⟨d, h⟩ := Option.isSome_iff_exists.mp found
  simp [Ty.entity, Ty.Affine, Ty.head?, Signature.isAffine, (Signature.entity?_eq_some h).1]

/-! ### Values that own nothing -/

private theorem holds_args {expr : Elab} (head : expr.spine.1 = (.ctor ref : Elab))
    (holds : expr.holdsDb = false) : ∀ a ∈ expr.spine.2, a.holdsDb = false := by
  induction expr using Expr.induction with
  | app f a p v ihf _ _ =>
      have headf : f.spine.1 = .ctor ref := head
      simp only [Expr.holdsDb, headf, Bool.or_eq_false_iff] at holds
      intro x hx
      change x ∈ f.spine.2 ++ [a] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ihf headf holds.1 x hx
      · rw [List.mem_singleton] at hx; subst hx; exact holds.2
  | _ => intro x hx; cases hx

/-- A constructor applied to values: each is owned at its field's type, and only
the last may hold a db. -/
private theorem owned_ctor_spine {sig : Signature} {expr : Elab} (value : Eval.Value expr)
    (head : expr.spine.1 = (.ctor ref : Elab))
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty after) :
    ∃ headTy domains, RuntimeTyping sig k [] .pure (.ctor ref) headTy ∧ Peel headTy domains ty ∧
      List.Forall₂ (fun a d => Eval.Value a ∧ ∃ state after,
        Owned sig cur k [] 0 .pure ⟨[], state⟩ a d after) expr.spine.2 domains ∧
      ∀ a ∈ expr.spine.2.dropLast, a.holdsDb = false := by
  induction expr using Expr.induction generalizing ty state after with
  | app f a p v ihf _ _ =>
      have headf : f.spine.1 = .ctor ref := head
      have valuea : Eval.Value a :=
        value_args value a (by change a ∈ f.spine.2 ++ [a]; simp)
      have valuef : Eval.Value f := by
        refine .ctor (ref := ref) (fields := f.spine.2) (by rw [← headf]) (fun x hx => ?_)
        exact value_args value x (by change x ∈ f.spine.2 ++ [a]; simp [hx])
      have last : ∀ x ∈ (Expr.app f a p v).spine.2.dropLast, x ∈ f.spine.2 := by
        intro x hx
        change x ∈ (f.spine.2 ++ [a]).dropLast at hx
        simpa using hx
      have free : ∀ {s aft d m e c},
          Owned sig cur k [] 0 .pure ⟨[], s⟩ f (.arrow d m e c) aft →
          ∀ x ∈ f.spine.2, x.holdsDb = false := by
        intro s aft d m e c hf
        refine holds_args headf ?_
        cases h : f.holdsDb with
        | false => rfl
        | true => exact absurd (Owned.value_holds valuef h hf).2.2 not_affine_arrow
      have mode : ∀ {s aft d m e c},
          Owned sig cur k [] 0 .pure ⟨[], s⟩ f (.arrow d m e c) aft →
          m = .borrow ∧ ¬ d.Affine sig ∨ m = .own ∧ d.Affine sig := by
        intro s aft d m e c hf
        obtain ⟨headTy, domains, h1, h2, _, _⟩ := ihf valuef headf hf
        obtain ⟨decl, ctor, _, _, args, hidden, _, _, wf, _, _, p3⟩ := ctor_spine_typing h1 h2
        cases rest : ctor.fields.drop domains.length with
        | nil =>
            rw [rest] at p3
            exact absurd p3.symm Ty.apps_con_ne_arrow
        | cons field fields =>
            rw [rest, List.foldr_cons, Ty.arrow.injEq] at p3
            obtain ⟨rfl, rfl, -, -⟩ := p3
            have affine := Ty.affine_instantiate (sig := sig) (ty := field)
              (effects := []) (modes := []) (fun arg h => (wf arg h).2.1)
            unfold Ty.fieldMode
            by_cases h : field.Affine sig
            · exact .inr ⟨if_pos h, affine.mpr h⟩
            · exact .inl ⟨if_neg h, mt affine.mp h⟩
      have build : ∀ {s aft d m e s' aft'},
          Owned sig cur k [] 0 .pure ⟨[], s⟩ f (.arrow d m e ty) aft →
          Owned sig cur k [] 0 .pure ⟨[], s'⟩ a d aft' →
          ∃ headTy domains, RuntimeTyping sig k [] .pure (.ctor ref) headTy ∧
            Peel headTy domains ty ∧
            List.Forall₂ (fun a d => Eval.Value a ∧ ∃ state after,
              Owned sig cur k [] 0 .pure ⟨[], state⟩ a d after)
              (Expr.app f a p v).spine.2 domains ∧
            ∀ a' ∈ (Expr.app f a p v).spine.2.dropLast, a'.holdsDb = false := by
        intro s aft d m e s' aft' hf ha
        obtain ⟨headTy, domains, h1, h2, h3, _⟩ := ihf valuef headf hf
        exact ⟨headTy, domains ++ [d], h1, h2.snoc rfl,
          forall₂_append_one h3 ⟨valuea, _, _, ha⟩, fun x hx => free hf x (last x hx)⟩
      cases owned with
      | app hf ha _ _ =>
          have eq := (held_nil hf.le).1
          rw [eq] at hf ha
          exact build hf ha
      | appLend hf hasDb _ _ _ =>
          rcases mode hf with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd (hasDb.affine _) h
          · cases h
      | appWaiting => cases headf
      | appAt hf _ _ _ => rcases mode hf with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | ctor r =>
      cases head
      exact ⟨ty, [], owned.runtimeTyping, .nil, .nil, fun _ h => (nomatch h)⟩
  | _ => cases head

/-- A value of a data type is a constructor applied to its fields, each owned
at its field type, for some choice `hidden` of the constructor's own
variables. (`Db` and `Draft` are declared without constructors, but have
values.) -/
theorem Owned.data_value {sig : Signature} {expr : Elab} (value : Eval.Value expr)
    (found : sig.data? type = some decl)
    (nonempty : decl.ctors ≠ [])
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr (Ty.apps (.con type) args) after) :
    ∃ (index : Nat) (ctor : CtorDecl) (hidden : List SemTy) (fields : List Elab),
      decl.ctors[index]? = some ctor ∧ expr.spine = (.ctor ⟨type, index⟩, fields) ∧
      hidden.length = ctor.existentials ∧
      (∀ ty ∈ hidden, ty.WF k ∧ ¬ ty.Affine sig ∧ ty.ModesOk sig) ∧
      List.Forall₂ (fun field ty => Eval.Value field ∧ ∃ state after,
        Owned sig cur k [] 0 .pure ⟨[], state⟩ field (ty.instantiate (args ++ hidden) [] [])
          after) fields ctor.fields ∧
      (∀ field ∈ fields.dropLast, field.holdsDb = false) := by
  rcases value_form value owned.runtimeTyping with ⟨l, _, h⟩ | ⟨d, m, e, c, h⟩ |
    ⟨ref, args', hidden', decl', ctor', head, _, _, h, _⟩ | ⟨e', row, tag, _, h, ent, _⟩ |
    ⟨tag, rfl, h, _⟩ | ⟨v, op, h, hasDb, _⟩
  · cases l <;> exact absurd h Ty.apps_con_ne_prim
  · exact absurd h Ty.apps_con_ne_arrow
  · obtain ⟨rfl, rfl⟩ := Ty.apps_con_inj h
    obtain ⟨headTy, domains, h1, h2, h3, h4⟩ := owned_ctor_spine value head owned
    obtain ⟨decl₂, ctor, hd, hc, args₂, hidden, _, l2, wf, p1, p2, p3⟩ := ctor_spine_typing h1 h2
    rw [found] at hd; cases hd
    cases rest : ctor.fields.drop domains.length with
    | cons f fs =>
        rw [rest] at p3
        exact absurd p3 Ty.apps_con_ne_arrow
    | nil =>
        rw [rest] at p3
        obtain ⟨-, rfl⟩ := Ty.apps_con_inj p3
        have full : domains.length = ctor.fields.length :=
          Nat.le_antisymm p2 (by simpa using rest)
        rw [full, List.take_length] at p1
        rw [p1, List.forall₂_map_right_iff] at h3
        exact ⟨ref.index, ctor, hidden, expr.spine.2, hc, by rw [← head], l2,
          fun t ht => wf t (List.mem_append_right _ ht), h3, h4⟩
  · rw [show Ty.entity e' (Ty.rigid tag : SemTy) = Ty.apps (.con e') [.rigid tag] from rfl] at h
    obtain ⟨rfl, _⟩ := Ty.apps_con_inj h
    exact (data_ne_entity found ent).elim
  · rw [show Ty.db (Ty.rigid tag : SemTy) = Ty.apps (.con 1) [.rigid tag] from rfl] at h
    obtain ⟨rfl, _⟩ := Ty.apps_con_inj h
    exact absurd (db_noCtors (owned_db_hasDb owned) found) nonempty
  · rw [show Ty.draft v = Ty.apps (.con 3) [v] from rfl] at h
    obtain ⟨rfl, _⟩ := Ty.apps_con_inj h
    exact absurd (draft_noCtors hasDb found) nonempty

/-! ## Values by type -/

namespace Owned

/-- A value of an entity type is a row of it, read at that version. -/
theorem entity_value {entity : DeclId} (value : Eval.Value expr) (found : sig.entity? entity = some decl)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr (Ty.entity entity version) after) :
    ∃ row tag, expr = .versioned (.entity entity row tag) ∧ version = .rigid tag ∧ tag < k := by
  refine entity_form value (Option.isSome_iff_exists.mpr ⟨_, found⟩) ?_ owned.runtimeTyping
  rintro tag rfl
  exact owned_db_hasDb owned

/-- A value of type `Db version` is the current db, at the current version. -/
theorem db_value (hasDb : sig.HasDb) (value : Eval.Value expr)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr (Ty.db version) after) :
    expr = .versioned (.db cur) ∧ version = .rigid cur ∧ state = .live := by
  have shape : Ty.db version = Ty.apps (.con 1) [version] := rfl
  rcases value_form value owned.runtimeTyping with ⟨l, _, h⟩ | ⟨d, m, e, c, h⟩ |
    ⟨ref, args, hidden, decl, ctor, _, hd, hc, h, _⟩ | ⟨e', row, tag, _, h, ent, _⟩ |
    ⟨tag, rfl, _, _⟩ | ⟨v, op, h, _⟩
  · rw [shape] at h; cases l <;> exact absurd h Ty.apps_con_ne_prim
  · rw [shape] at h; exact absurd h Ty.apps_con_ne_arrow
  · rw [shape] at h
    obtain ⟨eq, _⟩ := Ty.apps_con_inj h
    rw [← eq] at hd
    rw [db_noCtors hasDb hd] at hc
    simp at hc
  · simp only [Ty.entity, Ty.db, Ty.app.injEq, Ty.con.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact (sig_of_entity ent hasDb.1).elim
  · cases owned with
    | db _ live _ => exact ⟨rfl, rfl, live⟩
  · simp [Ty.db, Ty.draft] at h

end Owned

/-! ## Data in the store -/

private theorem plain_spec {sig : Signature} {id : DeclId} (fixed : sig.plainRound sig.plain = sig.plain)
    (plain : sig.plain.getD id false = true) :
    (∃ e, sig[id]? = some (.entity e)) ∨ ∃ d, sig[id]? = some (.data d) ∧ d.ctors ≠ [] ∧
      ∀ c ∈ d.ctors, c.existentials = 0 ∧ ∀ f ∈ c.fields, f.isPlain sig.plain = true := by
  rw [← fixed] at plain
  simp only [Signature.plainRound, List.getD_eq_getElem?_getD, List.getElem?_map] at plain
  cases h : sig[id]? with
  | none => simp [h] at plain
  | some decl =>
      cases decl with
      | entity e => exact .inl ⟨e, rfl⟩
      | data d =>
          simp only [h, Option.map_some, Option.getD_some, Bool.and_eq_true, List.all_eq_true,
            beq_iff_eq] at plain
          refine .inr ⟨d, rfl, ?_, plain.2⟩
          intro nil
          simp [nil] at plain

private theorem isPlain_apps {plain : List Bool} (head : SemTy) (args : List SemTy) :
    (Ty.apps head args).isPlain plain = true ↔
      head.isPlain plain = true ∧ ∀ a ∈ args, a.isPlain plain = true := by
  induction args generalizing head with
  | nil => simp [Ty.apps]
  | cons a as ih =>
      show (Ty.apps (.app head a) as).isPlain plain = true ↔ _
      rw [ih]
      simp [Ty.isPlain, and_assoc]

private theorem plain_instantiate {plain : List Bool} {args : List SemTy} {tag : VersionTag}
    (argsOk : ∀ a ∈ args, a.isPlain plain = true) :
    ∀ (t : SemTy), t.isPlain plain = true → t.Scoped 0 args.length 0 0 →
      (t.instantiate args [] []).isPlain plain = true ∧
      ((∀ a ∈ args, a.Scoped 0 1 0 0) → (t.instantiate args [] []).Scoped 0 1 0 0) ∧
      t.instantiate (args.map (·.instantiate [.rigid tag] [] [])) [] [] =
        (t.instantiate args [] []).instantiate [.rigid tag] [] []
  | .prim _, _, _ => ⟨rfl, fun _ => trivial, rfl⟩
  | .con _, h, _ => ⟨h, fun _ => trivial, rfl⟩
  | .bvar i, _, scoped' => by
      have lt : i < args.length := scoped'
      have mem := List.getElem_mem lt
      have eq : (Ty.bvar i : SemTy).instantiate args [] [] = args[i] := by
        simp [Ty.instantiate, Ty.subst, Ty.Subst.instantiate, List.getD_eq_getElem?_getD, lt]
      refine ⟨eq ▸ argsOk _ mem, fun sc => eq ▸ sc _ mem, ?_⟩
      rw [eq]
      simp [Ty.instantiate, Ty.subst, Ty.Subst.instantiate, List.getD_eq_getElem?_getD, lt]
  | .app a b, h, scoped' => by
      simp only [Ty.isPlain, Bool.and_eq_true] at h
      obtain ⟨a1, a2, a3⟩ := plain_instantiate (tag := tag) argsOk a h.1 scoped'.1
      obtain ⟨b1, b2, b3⟩ := plain_instantiate (tag := tag) argsOk b h.2 scoped'.2
      refine ⟨?_, fun sc => ⟨a2 sc, b2 sc⟩, congrArg₂ Ty.app a3 b3⟩
      show (Ty.app _ _).isPlain plain = true
      simp only [Ty.isPlain, Bool.and_eq_true]
      exact ⟨a1, b1⟩
  | .arrow .., h, _ => by cases h
  | .rigid _, h, _ => by cases h
  | .var v, _, _ => v.elim

private theorem plain_substRigids {plain : List Bool} {tag tag' : VersionTag} :
    ∀ (t : SemTy), t.isPlain plain = true → t.Scoped 0 1 0 0 →
      (t.instantiate [.rigid tag] [] []).substRigids (fun _ => .rigid tag') (fun _ => .pure)
          (fun _ => .borrow) = t.instantiate [.rigid tag'] [] []
  | .prim _, _, _ => rfl
  | .con _, _, _ => rfl
  | .bvar 0, _, _ => rfl
  | .bvar (i + 1), _, sc => absurd (show i + 1 < 1 from sc) (by omega)
  | .app a b, h, sc => by
      simp only [Ty.isPlain, Bool.and_eq_true] at h
      exact congrArg₂ Ty.app (plain_substRigids a h.1 sc.1) (plain_substRigids b h.2 sc.2)
  | .arrow .., h, _ => by cases h
  | .rigid _, h, _ => by cases h
  | .var v, _, _ => v.elim

private theorem substRigids_foldr {α : Type} (fields : List α) (g : α → SemTy) (m : α → SemMode)
    (R : SemTy) (hm : ∀ a, (m a = .borrow ∨ m a = .own)) :
    (fields.foldr (fun f rest => Ty.arrow (g f) (m f) .pure rest) R).substRigids s t u =
      fields.foldr (fun f rest => Ty.arrow ((g f).substRigids s t u) (m f) .pure rest)
        (R.substRigids s t u) := by
  induction fields with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr_cons]
      rw [← ih]
      show Ty.arrow _ (Mode.subst _ (m x)) _ _ = _
      rcases hm x with h | h <;> rw [h] <;> rfl

private theorem plain_inst_prim {plain : List Bool} {t : SemTy} (h : t.isPlain plain = true)
    (eq : t.instantiate [.rigid tag] [] [] = .prim name) : t = .prim name := by
  cases t with
  | prim p => simpa [Ty.instantiate, Ty.subst] using eq
  | bvar i =>
      cases i <;> simp [Ty.instantiate, Ty.subst, Ty.Subst.instantiate] at eq
  | rigid => cases h
  | var v => exact v.elim
  | arrow => cases h
  | con => simp [Ty.instantiate, Ty.subst] at eq
  | app => simp [Ty.instantiate, Ty.subst] at eq

private theorem plain_inst_apps {plain : List Bool} {id : DeclId} (args : List SemTy) :
    ∀ (t : SemTy), t.isPlain plain = true →
      t.instantiate [.rigid tag] [] [] = Ty.apps (.con id) args →
      ∃ args₀, t = Ty.apps (.con id) args₀ ∧
        args = args₀.map (·.instantiate [.rigid tag] [] []) := by
  suffices rev : ∀ (rev : List SemTy) (t : SemTy), t.isPlain plain = true →
      t.instantiate [.rigid tag] [] [] = Ty.apps (.con id) rev.reverse →
      ∃ args₀, t = Ty.apps (.con id) args₀ ∧
        rev.reverse = args₀.map (·.instantiate [.rigid tag] [] []) by
    have := rev args.reverse
    rwa [List.reverse_reverse] at this
  intro rev
  induction rev with
  | nil =>
      intro t h eq
      refine ⟨[], ?_, rfl⟩
      cases t with
      | con c => simpa [Ty.instantiate, Ty.subst, Ty.apps] using eq
      | bvar i =>
          cases i <;> simp [Ty.instantiate, Ty.subst, Ty.Subst.instantiate, Ty.apps] at eq
      | rigid => cases h
      | var v => exact v.elim
      | arrow => cases h
      | prim => simp [Ty.instantiate, Ty.subst, Ty.apps] at eq
      | app => simp [Ty.instantiate, Ty.subst, Ty.apps] at eq
  | cons a as ih =>
      intro t h eq
      rw [List.reverse_cons] at eq ⊢
      generalize as.reverse = as' at eq ih ⊢
      have snoc : Ty.apps (.con id : SemTy) (as' ++ [a]) = .app (Ty.apps (.con id) as') a := by
        simp [Ty.apps]
      rw [snoc] at eq
      cases t with
      | app f x =>
          simp only [Ty.isPlain, Bool.and_eq_true] at h
          change Ty.app (f.instantiate [.rigid tag] [] []) (x.instantiate [.rigid tag] [] []) = _
            at eq
          rw [Ty.app.injEq] at eq
          obtain ⟨args₀, rfl, rfl⟩ := ih f h.1 eq.1
          refine ⟨args₀ ++ [x], by simp [Ty.apps], ?_⟩
          simp [eq.2]
      | bvar i =>
          cases i <;> simp [Ty.instantiate, Ty.subst, Ty.Subst.instantiate] at eq
      | rigid => cases h
      | var v => exact v.elim
      | arrow => cases h
      | prim => simp [Ty.instantiate, Ty.subst] at eq
      | con => simp [Ty.instantiate, Ty.subst] at eq

private theorem plain_inst_rigid {plain : List Bool} {t : SemTy} (h : t.isPlain plain = true)
    (eq : t.instantiate [.rigid tag] [] [] = .rigid tag₀) :
    t = .bvar 0 ∧ tag₀ = tag := by
  cases t with
  | bvar i =>
      cases i with
      | zero =>
          simp [Ty.instantiate, Ty.subst, Ty.Subst.instantiate] at eq
          exact ⟨rfl, eq.symm⟩
      | succ i => simp [Ty.instantiate, Ty.subst, Ty.Subst.instantiate] at eq
  | rigid => cases h
  | var v => exact v.elim
  | arrow => cases h
  | prim => simp [Ty.instantiate, Ty.subst] at eq
  | con => simp [Ty.instantiate, Ty.subst] at eq
  | app => simp [Ty.instantiate, Ty.subst] at eq

private theorem plain_inst_arrow {plain : List Bool} {t : SemTy} (h : t.isPlain plain = true)
    (eq : t.instantiate [.rigid tag] [] [] = .arrow d m e c) : False := by
  cases t with
  | bvar i => cases i <;> simp [Ty.instantiate, Ty.subst, Ty.Subst.instantiate] at eq
  | rigid => cases h
  | var v => exact v.elim
  | arrow => cases h
  | prim => simp [Ty.instantiate, Ty.subst] at eq
  | con => simp [Ty.instantiate, Ty.subst] at eq
  | app => simp [Ty.instantiate, Ty.subst] at eq

private theorem isData_args (data : Expr.IsData (expr : Elab)) :
    (∀ a ∈ expr.spine.2, a.IsData) ∧ expr.spine.1.IsData := by
  induction data with
  | app _ ha ihf _ =>
      refine ⟨fun x hx => ?_, ihf.2⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact ihf.1 x hx
      · rw [List.mem_singleton] at hx; subst hx; exact ha
  | lit => exact ⟨fun _ h => (nomatch h), .lit⟩
  | entity => exact ⟨fun _ h => (nomatch h), .entity⟩
  | ctor => exact ⟨fun _ h => (nomatch h), .ctor⟩

/-- Data with a function type is a constructor that waits for fields. -/
private theorem isData_arrow_head (data : Expr.IsData (expr : Elab))
    (typing : RuntimeTyping sig k ctx eff expr (.arrow d m e c)) :
    ∃ ref, expr.spine.1 = .ctor ref := by
  obtain ⟨headTy, domains, h1, h2, -⟩ := spine_typing typing
  have head := (isData_args data).2
  have nonArrow : (∀ d m e c, headTy ≠ .arrow d m e c) → False := by
    intro no
    cases h2 with
    | nil => exact no _ _ _ _ rfl
    | cons => exact no _ _ _ _ rfl
  generalize h : expr.spine.1 = first at h1 head ⊢
  cases head with
  | ctor => exact ⟨_, rfl⟩
  | @lit literal => cases h1; exact (nonArrow (fun _ _ _ _ h => by cases literal <;> cases h)).elim
  | entity => cases h1; exact (nonArrow (fun _ _ _ _ h => nomatch h)).elim
  | app =>
      cases expr using Expr.induction with
      | app f a p v ihf _ _ =>
          have : ∀ e : Elab, ∀ f a p v, e.spine.1 ≠ .app f a p v := by
            intro e
            induction e using Expr.induction with
            | app _ _ _ _ ih _ _ => exact ih
            | _ => intro _ _ _ _ h; cases h
          exact (this _ _ _ _ _ h).elim
      | _ => cases h

private theorem isData_value (data : Expr.IsData (expr : Elab))
    (typing : RuntimeTyping sig k ctx eff expr ty) : Eval.Value expr := by
  induction data generalizing ty with
  | lit => exact .lit
  | entity => exact .versioned
  | ctor => exact .ctor rfl (fun _ h => nomatch h)
  | app df _ ihf iha =>
      cases typing with
      | app hf ha _ =>
          obtain ⟨ref, head⟩ := isData_arrow_head df hf
          refine .ctor (ref := ref) (by rw [show (Expr.app _ _ _ _).spine = (_, _) from rfl, head])
            (fun x hx => ?_)
          rcases List.mem_append.mp hx with hx | hx
          · exact value_args (ihf hf) x hx
          · rw [List.mem_singleton] at hx; subst hx; exact iha ha

private theorem retag_app {tag : VersionTag} (function argument : Elab) (passing via) :
    ∃ via', (Expr.app function argument passing via).retag tag =
      .app (function.retag tag) (argument.retag tag) passing via' := by
  cases via <;> exact ⟨_, by simp only [Expr.retag]; rfl⟩

private theorem retag_ctor_typing {sig : Signature} {expr : Elab} {fields : List α} {g : α → SemTy} {m : α → SemMode}
    (head : expr.spine.1 = (.ctor ref : Elab)) {R : SemTy}
    (ctorTyping : RuntimeTyping sig k [] .pure (.ctor ref)
      (fields.foldr (fun f rest => .arrow (g f) (m f) .pure rest) R))
    (args : List.Forall₂ (fun a f => RuntimeTyping sig k [] .pure (a.retag tag) (g f))
      expr.spine.2 fields) :
    RuntimeTyping sig k [] .pure (expr.retag tag) R := by
  induction expr using Expr.induction generalizing fields R with
  | app f a p v ihf _ _ =>
      obtain ⟨fs, x, rfl, hfs, hx⟩ := forall₂_snoc args
      obtain ⟨via', eq⟩ := retag_app (tag := tag) f a p v
      rw [eq]
      rw [List.foldr_append] at ctorTyping
      exact .app (ihf head ctorTyping hfs) hx .pure
  | ctor r =>
      cases head
      cases args
      simpa only [Expr.retag] using ctorTyping
  | _ => cases head

/-- What `plain_data` asks of a term, besides its type: that it is data, or a
value whose dbs are typed in a signature with `Db`. -/
private def Plainish (sig : Signature) (expr : Elab) : Prop :=
  expr.IsData ∨ (Eval.Value expr ∧ sig.HasDb) ∨
    (Eval.Value expr ∧ ∃ cur k state ty after,
      Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty after)

/-- The conclusion of `plain_data`, for one term. -/
private def Portable (sig : Signature) (k : Nat) (eff : SemEff) (tag : VersionTag)
    (expr : Elab) : Prop :=
  ∀ (t : SemTy), Plainish sig expr → t.isPlain sig.plain = true →
    RuntimeTyping sig k [] eff expr (t.instantiate [.rigid tag] [] []) →
    expr.IsData ∧ (t.Scoped 0 1 0 0 → ∀ k' tag', tag' < k' →
      RuntimeTyping sig k' [] .pure (expr.retag tag') (t.instantiate [.rigid tag'] [] []))

/-- A value of a plain type, at a version, is data, and has the type at any other
version once retagged. -/
private theorem plain_data {sig : Signature} {expr : Elab} (good : Plainish sig expr) {t : SemTy}
    (fixed : sig.plainRound sig.plain = sig.plain) (plain : t.isPlain sig.plain = true)
    (typing : RuntimeTyping sig k [] eff expr (t.instantiate [.rigid tag] [] [])) :
    expr.IsData ∧ (t.Scoped 0 1 0 0 → ∀ k' tag', tag' < k' →
      RuntimeTyping sig k' [] .pure (expr.retag tag') (t.instantiate [.rigid tag'] [] [])) := by
  suffices main : ∀ expr : Elab,
      Portable sig k eff tag expr ∧ ∀ a ∈ expr.spine.2, Portable sig k eff tag a by
    exact (main expr).1 t good plain typing
  clear good plain typing t expr
  intro expr
  induction expr using Expr.induction with
  | app f a p v ihf iha _ =>
      have argsIH : ∀ x ∈ (Expr.app f a p v).spine.2, Portable sig k eff tag x := by
        intro x hx
        change x ∈ f.spine.2 ++ [a] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ihf.2 x hx
        · rw [List.mem_singleton] at hx; subst hx; exact iha.1
      exact ⟨fun t good plain typing => plain_step fixed _ argsIH t good plain typing, argsIH⟩
  | _ =>
      refine ⟨fun t good plain typing => plain_step fixed _ ?_ t good plain typing, ?_⟩ <;>
        exact fun _ h => nomatch h
where
  plain_step {sig : Signature} {k : Nat} {eff : SemEff} {tag : VersionTag}
      (fixed : sig.plainRound sig.plain = sig.plain) (expr : Elab)
      (argsIH : ∀ a ∈ expr.spine.2, Portable sig k eff tag a)
      (t : SemTy) (good : Plainish sig expr) (plain : t.isPlain sig.plain = true)
      (typing : RuntimeTyping sig k [] eff expr (t.instantiate [.rigid tag] [] [])) :
      expr.IsData ∧ (t.Scoped 0 1 0 0 → ∀ k' tag', tag' < k' →
        RuntimeTyping sig k' [] .pure (expr.retag tag') (t.instantiate [.rigid tag'] [] [])) := by
    have value : Eval.Value expr := by
      rcases good with data | ⟨value, _⟩ | ⟨value, _⟩
      · exact isData_value data typing
      · exact value
      · exact value
    have plainCon : ∀ (id : DeclId) (args : List SemTy),
        t.instantiate [.rigid tag] [] [] = Ty.apps (.con id) args →
        sig.plain.getD id false = true ∧ ∃ args₀, t = Ty.apps (.con id) args₀ ∧
          args = args₀.map (·.instantiate [.rigid tag] [] []) := by
      intro id args eq
      obtain ⟨args₀, rfl, h⟩ := plain_inst_apps args t plain eq
      exact ⟨((isPlain_apps _ _).mp plain).1, args₀, rfl, h⟩
    rcases value_form value typing with ⟨l, rfl, h⟩ | ⟨d, m, e, c, h⟩ |
      ⟨ref, args, hidden, decl, ctor, head, hd, hc, h, len, hl, wf, fields⟩ |
      ⟨e', row, tag₀, rfl, h, ent, lt⟩ | ⟨tag₀, rfl, h, _⟩ | ⟨v, op, h, hasDb, _⟩
    · refine ⟨.lit, fun _ k' tag' _ => ?_⟩
      have : t = l.ty := by
        cases l <;> exact plain_inst_prim plain h
      subst this
      have eq : (l.ty : SemTy).instantiate [.rigid tag'] [] [] = l.ty := by cases l <;> rfl
      rw [eq]
      simpa only [Expr.retag] using RuntimeTyping.lit
    · exact (plain_inst_arrow plain h).elim
    · obtain ⟨isPlain, args₀, rfl, rfl⟩ := plainCon _ _ h
      have declEq := (Signature.data?_eq_some hd).1
      rcases plain_spec fixed isPlain with ⟨_, he⟩ | ⟨d, hdd, _, hctors⟩
      · rw [declEq] at he; cases he
      rw [declEq] at hdd; cases hdd
      have mem := List.mem_of_getElem? hc
      have noHidden : hidden = [] :=
        List.eq_nil_of_length_eq_zero (hl.trans (hctors ctor mem).1)
      subst noHidden
      rw [List.append_nil] at fields
      have fieldScoped : ∀ f ∈ ctor.fields, f.Scoped 0 args₀.length 0 0 := by
        intro f hf
        have := (Signature.data?_eq_some hd).2.1 ctor mem f hf
        rw [(hctors ctor mem).1, Nat.add_zero, ← len, List.length_map] at this
        exact this
      have argsPlain : ∀ x ∈ args₀, x.isPlain sig.plain = true := ((isPlain_apps _ _).mp plain).2
      have goodArgs : ∀ a ∈ expr.spine.2, Plainish sig a := by
        intro a ha
        rcases good with data | ⟨_, db⟩ | ⟨_, cur, k', s, ty, after, owned⟩
        · exact .inl ((isData_args data).1 a ha)
        · exact .inr (.inl ⟨value_args value a ha, db⟩)
        · obtain ⟨_, _, _, _, h3, _⟩ := owned_ctor_spine value head owned
          have : ∀ {xs : List Elab} {ys : List SemTy},
              List.Forall₂ (fun a d => Eval.Value a ∧ ∃ state after,
                Owned sig cur k' [] 0 .pure ⟨[], state⟩ a d after) xs ys →
              ∀ a ∈ xs, Plainish sig a := by
            intro xs ys h
            induction h with
            | nil => intro a h; cases h
            | cons h _ ih =>
                intro a ha
                rcases List.mem_cons.mp ha with rfl | ha
                · obtain ⟨v, s', after', o⟩ := h
                  exact .inr (.inr ⟨v, cur, k', s', _, after', o⟩)
                · exact ih a ha
          exact this h3 a ha
      have each : ∀ (xs : List Elab) (fs : List SemTy), (∀ a ∈ xs, a ∈ expr.spine.2) →
          (∀ f ∈ fs, f ∈ ctor.fields) →
          List.Forall₂ (fun a field => RuntimeTyping sig k [] eff a
            (field.instantiate (args₀.map (·.instantiate [.rigid tag] [] [])) [] [])) xs fs →
          (∀ a ∈ xs, a.IsData) ∧ ((∀ x ∈ args₀, x.Scoped 0 1 0 0) → ∀ k' tag', tag' < k' →
            List.Forall₂ (fun a f => RuntimeTyping sig k' [] .pure (a.retag tag')
              (f.instantiate (args₀.map (·.instantiate [.rigid tag'] [] [])) [] [])) xs fs) := by
        intro xs fs sub subf h
        induction h with
        | nil => exact ⟨fun _ h => (nomatch h), fun _ _ _ _ => .nil⟩
        | @cons a f xs fs hx _ ih =>
            obtain ⟨ih1, ih2⟩ := ih (fun a h => sub a (List.mem_cons_of_mem _ h))
              (fun f h => subf f (List.mem_cons_of_mem _ h))
            have hf := subf f List.mem_cons_self
            have fplain := (hctors ctor mem).2 f hf
            have ok := fun tag => plain_instantiate (tag := tag) argsPlain f fplain
              (fieldScoped f hf)
            rw [(ok tag).2.2] at hx
            obtain ⟨data, re⟩ := argsIH a (sub a List.mem_cons_self) _
              (goodArgs a (sub a List.mem_cons_self)) (ok tag).1 hx
            refine ⟨fun y hy => ?_, fun sc k' tag' lt => .cons ?_ (ih2 sc k' tag' lt)⟩
            · rcases List.mem_cons.mp hy with rfl | hy
              · exact data
              · exact ih1 y hy
            · rw [(ok tag').2.2]
              exact re ((ok tag).2.1 sc) k' tag' lt
      obtain ⟨datas, retagged⟩ := each _ _ (fun _ h => h) (fun _ h => h) fields
      have build : ∀ e : Elab, e.spine.1 = .ctor ref → (∀ a ∈ e.spine.2, a.IsData) →
          e.IsData := by
        intro e
        induction e using Expr.induction with
        | app f a p v ihf _ _ =>
            intro h all
            refine .app (ihf h fun x hx => all x ?_) (all a ?_)
            · change x ∈ f.spine.2 ++ [a]; exact List.mem_append_left _ hx
            · change a ∈ f.spine.2 ++ [a]; simp
        | ctor => intro _ _; exact .ctor
        | _ => intro h; cases h
      refine ⟨build _ head datas, fun scoped' k' tag' lt => ?_⟩
      have argsScoped : ∀ x ∈ args₀, x.Scoped 0 1 0 0 := by
        have : ∀ (l : List SemTy) (h : SemTy), (Ty.apps h l).Scoped 0 1 0 0 →
            h.Scoped 0 1 0 0 ∧ ∀ x ∈ l, x.Scoped 0 1 0 0 := by
          intro l
          induction l with
          | nil => exact fun h sc => ⟨sc, by intro x hx; cases hx⟩
          | cons y ys ih =>
              intro h sc
              obtain ⟨happ, rest⟩ := ih (.app h y) sc
              refine ⟨happ.1, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact happ.2
              · exact rest x hx
        exact (this _ _ scoped').2
      obtain ⟨headTy, domains, h1, h2, _⟩ := spine_typing typing
      rw [head] at h1
      have eq : (Ty.apps (.con ref.type) args₀ : SemTy).instantiate [.rigid tag'] [] [] =
          Ty.apps (.con ref.type) (args₀.map (·.instantiate [.rigid tag'] [] [])) := by
        rw [Ty.instantiate_apps]; rfl
      rw [eq]
      refine retag_ctor_typing (fields := ctor.fields)
        (g := fun f => f.instantiate (args₀.map (·.instantiate [.rigid tag'] [] [])) [] [])
        (m := fun f => f.fieldMode sig) head ?_ (retagged argsScoped k' tag' lt)
      cases h1 with
      | ctor found inst =>
          have closed := (Signature.ctorScheme_ok found).1
          have inst' := Scheme.InstanceIn.substRigids (k' := k') (f := fun _ => .rigid tag')
            (g := fun _ => .pure) (h := fun _ => .borrow) inst
            (Ty.Scoped.mono closed (Nat.zero_le _) (le_refl _) (le_refl _) (le_refl _))
            (fun _ _ => ⟨lt, by simp [Ty.Affine, Ty.head?], trivial⟩)
            (fun _ _ => trivial) (fun _ _ => trivial)
          rw [Scheme.substRigids_eq_self closed (fun _ h => absurd h (Nat.not_lt_zero _))
            (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))]
            at inst'
          obtain ⟨decl₂, ctor₂, hd₂, hc₂, rfl⟩ := Signature.ctorScheme_eq_some found
          rw [hd] at hd₂; cases hd₂
          rw [hc] at hc₂; cases hc₂
          obtain ⟨a, hidden', _, hl', _, rfl⟩ := DataDecl.ctorScheme_instanceIn hd mem inst
          have noHidden' : hidden' = [] :=
            List.eq_nil_of_length_eq_zero (hl'.trans (hctors ctor mem).1)
          subst noHidden'
          rw [List.append_nil] at h2 inst'
          obtain ⟨-, le, p3⟩ := peel_foldr (fun _ _ _ _ => Ty.apps_con_ne_arrow) h2
          rw [eq_comm, Ty.instantiate_apps] at p3
          cases rest : ctor.fields.drop domains.length with
          | cons f fs =>
              rw [rest] at p3
              exact absurd p3.symm Ty.apps_con_ne_arrow
          | nil =>
              rw [rest] at p3
              obtain ⟨-, ha⟩ := Ty.apps_con_inj p3
              change a = args₀.map (·.instantiate [.rigid tag] [] []) at ha
              subst ha
              have target := RuntimeTyping.ctor (ctx := []) (eff := .pure) found inst'
              rw [substRigids_foldr _ _ _ _ (fun f => by
                unfold Ty.fieldMode; split <;> simp)] at target
              have e1 : (Ty.apps (.con ref.type)
                    (args₀.map (·.instantiate [.rigid tag] [] [])) : SemTy).substRigids
                  (fun _ => .rigid tag') (fun _ => .pure) (fun _ => .borrow) =
                  Ty.apps (.con ref.type) (args₀.map (·.instantiate [.rigid tag'] [] [])) := by
                rw [Ty.substRigids_apps, List.map_map]
                exact congrArg (Ty.apps _) (List.map_congr_left fun x hx =>
                  plain_substRigids x (argsPlain x hx) (argsScoped x hx))
              have e2 : ∀ (R : SemTy) (fs : List SemTy), (∀ f ∈ fs, f ∈ ctor.fields) →
                  fs.foldr (fun f rest => Ty.arrow ((f.instantiate
                    (args₀.map (·.instantiate [.rigid tag] [] [])) [] []).substRigids
                      (fun _ => .rigid tag') (fun _ => .pure) (fun _ => .borrow))
                    (f.fieldMode sig) .pure rest) R =
                  fs.foldr (fun f rest => Ty.arrow (f.instantiate
                    (args₀.map (·.instantiate [.rigid tag'] [] [])) [] [])
                    (f.fieldMode sig) .pure rest) R := by
                intro R fs
                induction fs with
                | nil => intro _; rfl
                | cons f fs ih =>
                    intro sub
                    have hf := sub f List.mem_cons_self
                    have ok := fun tag => plain_instantiate (tag := tag) argsPlain f
                      ((hctors ctor mem).2 f hf) (fieldScoped f hf)
                    simp only [List.foldr_cons]
                    rw [ih fun f h => sub f (List.mem_cons_of_mem _ h), (ok tag).2.2,
                      plain_substRigids _ (ok tag).1 ((ok tag).2.1 argsScoped), (ok tag').2.2]
              rw [e1, e2 _ _ fun _ h => h] at target
              exact target
    · rw [show Ty.entity e' (Ty.rigid tag₀ : SemTy) = Ty.apps (.con e') [.rigid tag₀] from rfl] at h
      obtain ⟨_, args₀, rfl, eq⟩ := plainCon _ _ h
      obtain ⟨x, rfl⟩ : ∃ x, args₀ = [x] := by
        have := congrArg List.length eq
        exact List.length_eq_one_iff.mp (by simpa using this.symm)
      have xplain := ((isPlain_apps _ _).mp plain).2 x (by simp)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
      obtain ⟨rfl, rfl⟩ := plain_inst_rigid xplain eq.symm
      refine ⟨.entity, fun _ k' tag' lt' => ?_⟩
      simp only [Expr.retag]
      exact .entity ent lt'
    · rw [show Ty.db (Ty.rigid tag₀ : SemTy) = Ty.apps (.con 1) [.rigid tag₀] from rfl] at h
      have isPlain := (plainCon _ _ h).1
      have hasDb : sig.HasDb := by
        rcases good with data | ⟨_, db⟩ | ⟨_, cur, k', s, ty, after, owned⟩
        · cases data
        · exact db
        · exact owned_db_hasDb owned
      rcases plain_spec fixed isPlain with ⟨_, he⟩ | ⟨d, hdd, ne, _⟩
      · rw [hasDb.1] at he; cases he
      · rw [hasDb.1] at hdd; cases hdd; exact absurd rfl ne
    · rw [show Ty.draft v = Ty.apps (.con 3) [v] from rfl] at h
      have isPlain := (plainCon _ _ h).1
      rcases plain_spec fixed isPlain with ⟨_, he⟩ | ⟨d, hdd, ne, _⟩
      · rw [hasDb.2.2] at he; cases he
      · rw [hasDb.2.2] at hdd; cases hdd; exact absurd rfl ne
/-- Plain data of a type that is not affine is owned, in any state. -/
theorem Expr.IsData.owned {expr : Elab} (data : expr.IsData) {ty : SemTy}
    (notAffine : ¬ ty.Affine sig)
    (typing : RuntimeTyping sig k [] .pure expr ty) (cur : VersionTag) (state : DbState) :
    Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty ⟨[], state⟩ := by
  induction data generalizing ty with
  | lit => cases typing; exact .lit
  | entity =>
      cases typing with
      | entity h lt => exact .entity h lt
  | ctor =>
      cases typing with
      | ctor found inst => exact .ctor found inst
  | app df _ ihf iha =>
      cases typing with
      | @app _ _ _ _ domain mode effect _ _ _ _ hf ha _ =>
          obtain ⟨ref, head⟩ := isData_arrow_head df hf
          obtain ⟨headTy, domains, h1, h2, -⟩ := spine_typing hf
          rw [head] at h1
          obtain ⟨decl, ctor, hd, hc, args, hidden, _, _, wf, _, _, p3⟩ := ctor_spine_typing h1 h2
          cases rest : ctor.fields.drop domains.length with
          | nil =>
              rw [rest] at p3
              exact absurd p3.symm Ty.apps_con_ne_arrow
          | cons field fields =>
              rw [rest, List.foldr_cons, Ty.arrow.injEq] at p3
              obtain ⟨rfl, -, rfl, rfl⟩ := p3
              have mem := List.mem_of_getElem? hc
              have notDomain : ¬ (field.instantiate (args ++ hidden) [] []).Affine sig := by
                intro affine
                rw [Ty.affine_instantiate (fun arg h => (wf arg h).2.1)] at affine
                have closed := (Signature.data?_eq_some hd).2.2
                have memField : field ∈ ctor.fields :=
                  List.mem_of_mem_drop (i := domains.length) (by rw [rest]; simp)
                have last : fields = [] := by
                  by_contra ne
                  refine closed.2.1 ctor mem field ?_ affine
                  rw [← List.take_append_drop domains.length ctor.fields, rest,
                    List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil ne]
                  simp
                subst last
                have declAffine : decl.affine = true := by
                  cases h : decl.affine with
                  | true => rfl
                  | false => exact absurd affine (closed.1 h ctor mem field memField)
                exact notAffine (affine_apps_con (Signature.data?_eq_some hd).1 declAffine)
              refine .app (ihf not_affine_arrow hf) (iha notDomain ha) (.inr notDomain) ?_
              exact .inr .pure

/-! ## Changing what does not matter to an owned program -/

private theorem forall₂_le_length {a b : Held} (le : a.Le b) : a.usages.length = b.usages.length :=
  le.1.length_eq

private theorem usage_le_trans {a b c : Usage} (h : Usage.Le a b) (h' : Usage.Le b c) :
    Usage.Le a c := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · exact h'
  · rcases h' with rfl | ⟨h', _⟩ | ⟨_, h', _⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · cases h'
    · cases h'
  · rcases h' with rfl | ⟨h', _⟩ | ⟨_, h', _⟩
    · exact .inr (.inr ⟨l, rfl, rfl⟩)
    · cases h'
    · cases h'

private theorem dbState_le_trans {a b c : DbState} (h : a.Le b) (h' : b.Le c) : a.Le c := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact h'
  · rcases h' with rfl | ⟨h', _⟩
    · exact .inr ⟨rfl, rfl⟩
    · cases h'

private theorem usages_le_trans {a b c : List Usage} (h : List.Forall₂ Usage.Le a b)
    (h' : List.Forall₂ Usage.Le b c) : List.Forall₂ Usage.Le a c := by
  induction h generalizing c with
  | nil => exact h'
  | cons x _ ih =>
      cases h' with
      | cons y rest => exact .cons (usage_le_trans x y) (ih rest)

private theorem usages_le_refl (a : List Usage) : List.Forall₂ Usage.Le a a :=
  List.forall₂_same.mpr fun _ _ => .inl rfl

private theorem held_le_refl (a : Held) : a.Le a := ⟨usages_le_refl _, .inl rfl⟩

private theorem held_le_trans {a b c : Held} (h : a.Le b) (h' : b.Le c) : a.Le c :=
  ⟨usages_le_trans h.1 h'.1, dbState_le_trans h.2 h'.2⟩

private theorem held_le_drop {a b : Held} (le : a.Le b) (n : Nat) : (a.drop n).Le (b.drop n) :=
  ⟨List.forall₂_drop n le.1, le.2⟩

private theorem held_le_bindAll {a b : Held} (le : a.Le b) (us : List Usage) :
    (a.bindAll us).Le (b.bindAll us) :=
  ⟨List.rel_append (usages_le_refl us) le.1, le.2⟩

private theorem held_le_bind {a b : Held} (le : a.Le b) (u : Usage) :
    (a.bind u).Le (b.bind u) :=
  ⟨.cons (.inl rfl) le.1, le.2⟩

private theorem live_of_le {a b : Usage} (le : Usage.Le a b) (live : b.Live) : a.Live := by
  rcases le with rfl | ⟨rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · exact live
  all_goals cases live

private theorem db_live_of_le {a b : DbState} (le : a.Le b) (live : b = .live) : a = .live := by
  rcases le with rfl | ⟨_, h⟩
  · exact live
  · rw [h] at live; cases live

private theorem used_le {a : DbState} (le : DbState.Le .used a) : a = .used := by
  rcases le with h | ⟨h, _⟩
  · exact h.symm
  · cases h

/-- What may be called once something is used up may be called before. -/
private theorem callOk_le {sig : Signature} {function function' : Elab} {a b : Held}
    (ok : CallOk sig cur k ctx locals eff b function effect) (le : a.Le b)
    (waiting : function.Waiting → function'.Waiting) :
    CallOk sig cur k ctx locals eff a function' effect := by
  rcases ok with ⟨w, read⟩ | reads
  · exact .inl ⟨waiting w, read⟩
  · refine .inr ?_
    cases reads with
    | pure => exact .pure
    | caller => exact .caller
    | var hasDb local' look use live =>
        obtain ⟨h1, _⟩ := le
        have lt := (List.getElem?_eq_some_iff.mp use).1
        have lt' := h1.length_eq ▸ lt
        refine .var hasDb local' look (List.getElem?_eq_getElem lt') (live_of_le ?_ live)
        have := h1.get lt' lt
        rwa [List.get_eq_getElem, List.get_eq_getElem,
          (List.getElem?_eq_some_iff.mp use).2] at this
    | live h lt => exact .live (db_live_of_le le.2 h) lt

/-- How many variables a function body has of its own does not matter, if they
are all of the variables in scope. -/
private theorem relocals {sig : Signature} {expr : Elab}
    (owned : Owned sig cur k ctx locals eff before expr ty after)
    (le : ctx.length ≤ locals) (le' : ctx.length ≤ locals') :
    Owned sig cur k ctx locals' eff before expr ty after := by
  have lt_of : ∀ {ctx : Ctx Empty} {i : Nat} {s : Scheme Empty}, ctx[i]? = some s →
      i < ctx.length := fun h => (List.getElem?_eq_some_iff.mp h).1
  have callOk : ∀ {k ctx locals locals' eff held function effect},
      ctx.length ≤ locals' →
      CallOk sig cur k ctx locals eff held function effect →
      CallOk sig cur k ctx locals' eff held function effect := by
    intro k ctx locals locals' eff held function effect le' ok
    rcases ok with w | reads
    · exact .inl w
    · refine .inr ?_
      cases reads with
      | pure => exact .pure
      | caller => exact .caller
      | var hasDb _ look use live =>
          exact .var hasDb (Nat.lt_of_lt_of_le (lt_of look) le') look use live
      | live h lt => exact .live h lt
  induction owned generalizing locals' with
  | lit => exact .lit
  | primOp h i => exact .primOp h i
  | ctor h i => exact .ctor h i
  | entity h lt => exact .entity h lt
  | db h1 h2 h3 => exact .db h1 h2 h3
  | varFree a b c d => exact .varFree a b c d
  | varConsume a b c d => exact .varConsume a b c d
  | lambda a b c d e body _ => exact .lambda a b c d e body
  | app _ _ mode call ihf iha =>
      exact .app (ihf le le') (iha le le') mode (callOk le' call)
  | appLend _ hasDb lends call after ihf =>
      refine .appLend (ihf le le') hasDb ?_ (callOk le' call) after
      cases lends with
      | var look use live _ =>
          exact .var look use live fun h =>
            absurd (Nat.lt_of_lt_of_le (lt_of look) le') (Nat.not_lt.mpr h)
      | live h lt => exact .live h lt
      | inside h lt e => exact .inside h lt e
  | appWaiting a b c d e => exact .appWaiting a b c d e
  | appAt _ hasDb passes call ihf =>
      refine .appAt (ihf le le') hasDb ?_ (callOk le' call)
      cases passes with
      | var look _ use pass => exact .var look (Nat.lt_of_lt_of_le (lt_of look) le') use pass
      | live h lt => exact .live h lt
  | letIn wf _ _ ihr ihb =>
      exact .letIn wf (fun k' h ty inst => ihr k' h ty inst le le')
        (ihb (Nat.succ_le_succ le) (Nat.succ_le_succ le'))
  | fix a b c body _ => exact .fix a b c body
  | «match» _ decl len args ne pats binders _ drops ihs ihb =>
      refine .match (ihs le le') decl len args ne pats binders ?_ drops
      intro i pattern body ctor get getCtor k' h hidden hl ok
      refine ihb i pattern body ctor get getCtor k' h hidden hl ok ?_ ?_ <;>
        simp only [CtorDecl.fieldCtx, List.length_append, List.length_reverse, List.length_map] <;>
        omega

/-! ### Constants and variables that a derivation does not look into

An explicit let's right-hand side is checked at every instance. After it steps,
it is checked at the generic one (types: constants that nothing declares;
effects and modes: rigid levels), and every instance comes from that one by the
substitution here. A type level that the derivation reads as a version stays a
version. -/

private structure Th where
  con : DeclId → SemTy
  rig : Nat → SemTy
  eff : Nat → SemEff
  mode : Nat → SemMode

private def Th.md (θ : Th) : SemMode → SemMode
  | .borrow => .borrow
  | .own => .own
  | .bvar i => .bvar i
  | .rigid l => θ.mode l
  | .var v => v.elim

mutual
private def Th.ty (θ : Th) : SemTy → SemTy
  | .prim p => .prim p
  | .arrow d m e c => .arrow (θ.ty d) (θ.md m) (θ.ef e) (θ.ty c)
  | .con c => θ.con c
  | .app a b => .app (θ.ty a) (θ.ty b)
  | .bvar i => .bvar i
  | .rigid l => θ.rig l
  | .var v => v.elim

private def Th.ef (θ : Th) : SemEff → SemEff
  | .pure => .pure
  | .reads v => .reads (θ.ty v)
  | .bvar i => .bvar i
  | .rigid l => θ.eff l
  | .var v => v.elim
end

private def Th.sch (θ : Th) (s : Scheme Empty) : Scheme Empty :=
  ⟨s.arity, s.effects, s.modes, θ.ty s.body⟩

private def Th.usage (θ : Th) : Usage → Usage
  | .unrestricted => .unrestricted
  | .affine .borrowed => .affine .borrowed
  | .affine (.owned c) => .affine (.owned c)
  | .affine (.atMode l c) =>
      match θ.mode l with
      | .own => .affine (.owned c)
      | .rigid l' => .affine (.atMode l' c)
      | _ => .affine .borrowed

private def Th.held (θ : Th) (h : Held) : Held := ⟨h.usages.map θ.usage, h.db⟩

/-! ### Bounds on constants -/

mutual
private def tyBound : SemTy → Nat
  | .prim _ | .bvar _ | .rigid _ => 0
  | .con c => c + 1
  | .arrow d _ e c => max (tyBound d) (max (effBound e) (tyBound c))
  | .app a b => max (tyBound a) (tyBound b)
  | .var v => v.elim

private def effBound : SemEff → Nat
  | .pure | .bvar _ | .rigid _ => 0
  | .reads v => tyBound v
  | .var v => v.elim
end

private def listBound (f : α → Nat) (l : List α) : Nat := (l.map f).sum

private theorem le_listBound {f : α → Nat} {l : List α} {x : α} (h : x ∈ l) :
    f x ≤ listBound f l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      show f x ≤ f y + listBound f ys
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private def declBound : Decl → Nat
  | .data d => listBound (fun c => listBound tyBound c.fields) d.ctors
  | .entity e => listBound tyBound e.columns

private def sigBound (sig : Signature) : Nat := listBound declBound sig

/-- The substitution replaces only constants from `N` up to `M`, which nothing
declares, and type levels from `k0` up, by the current version. -/
private structure Th.Good (θ : Th) (sig : Signature) (k0 cur k' N M : Nat) : Prop where
  low : ∀ c, c < N ∨ M ≤ c → θ.con c = .con c
  con : ∀ c, N ≤ c → (θ.con c).WF k' ∧ ¬ (θ.con c).Affine sig ∧ (θ.con c).ModesOk sig
  rig : ∀ l, θ.rig l = if l < k0 then .rigid l else .rigid cur
  eff : ∀ l, (θ.eff l).WF k'
  mode : ∀ l, (θ.mode l).WF k'
  curLt : cur < k0
  le : k0 ≤ k'
  sigLe : sig.length ≤ N
  four : 4 ≤ N
  bound : sigBound sig ≤ N
  order : N ≤ M

section Retype

variable {θ : Th} {sig : Signature} {k0 cur k' N M : Nat}

private theorem Th.Good.mono (good : θ.Good sig k0 cur k' N M) {k'' : Nat} (h : k' ≤ k'') :
    θ.Good sig k0 cur k'' N M :=
  { good with
    con := fun c hc => ⟨Ty.Scoped.mono (good.con c hc).1 h (le_refl _) (le_refl _) (le_refl _),
      (good.con c hc).2⟩
    eff := fun l => Ty.Eff.Scoped.mono (good.eff l) h (le_refl _) (le_refl _) (le_refl _)
    mode := fun l => Ty.Mode.Scoped.mono (good.mode l) h (le_refl _)
    le := le_trans good.le h }

private theorem Th.rig_tag (good : θ.Good sig k0 cur k' N M) {tag : Nat} (lt : tag < k0) :
    θ.rig tag = .rigid tag := by
  rw [good.rig, if_pos lt]

/-- Below the constants and rigid levels that it replaces, the substitution
changes nothing. -/
private theorem Th.ty_fixed (θ : Th) {N : Nat} (con : ∀ c < N, θ.con c = .con c) :
    ∀ (t : SemTy), t.Scoped 0 b e m → tyBound t ≤ N → θ.ty t = t := by
  have main : ∀ (t : SemTy), (t.Scoped 0 b e m → tyBound t ≤ N → θ.ty t = t) := by
    intro t
    refine Ty.rec (motive_1 := fun t => t.Scoped 0 b e m → tyBound t ≤ N → θ.ty t = t)
      (motive_2 := fun f => f.Scoped 0 b e m → effBound f ≤ N → θ.ef f = f)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
    · intro p _ _; rfl
    · intro d md f c ihd ihf ihc sc bd
      simp only [tyBound, Nat.max_le] at bd
      obtain ⟨s1, s2, s3, s4⟩ := sc
      have : θ.md md = md := by
        cases md with
        | rigid l => exact absurd s2 (Nat.not_lt_zero _)
        | var v => exact v.elim
        | _ => rfl
      rw [Th.ty, ihd s1 bd.1, ihf s3 bd.2.1, ihc s4 bd.2.2, this]
    · intro c _ bd
      exact con c (by simpa [tyBound] using bd)
    · intro x y ihx ihy sc bd
      simp only [tyBound, Nat.max_le] at bd
      rw [Th.ty, ihx sc.1 bd.1, ihy sc.2 bd.2]
    · intro i _ _; rfl
    · intro l sc _; exact absurd sc (Nat.not_lt_zero _)
    · intro v; exact v.elim
    · intro _ _; rfl
    · intro v ih sc bd
      rw [Th.ef, ih sc bd]
    · intro i _ _; rfl
    · intro l sc _; exact absurd sc (Nat.not_lt_zero _)
    · intro v; exact v.elim
  exact main

private theorem Th.sch_fixed (good : θ.Good sig k0 cur k' N M) {s : Scheme Empty}
    (wf : s.WF 0) (bound : tyBound s.body ≤ N) : θ.sch s = s := by
  unfold Th.sch
  rw [Th.ty_fixed θ (fun c h => good.low c (.inl h)) s.body wf bound]

private theorem Th.head_affine (good : θ.Good sig k0 cur k' N M) :
    ∀ (t : SemTy), (θ.ty t).Affine sig ↔ t.Affine sig
  | .prim _ => Iff.rfl
  | .arrow .. => by simp only [Th.ty, Ty.Affine, Ty.head?]
  | .con c => by
      by_cases h : c < N
      · rw [Th.ty, good.low c (.inl h)]
      · have h' := Nat.le_of_not_lt h
        have : ¬ (Ty.con c : SemTy).Affine sig := by
          simp [Ty.Affine, Ty.head?, Signature.isAffine,
            List.getElem?_eq_none (le_trans good.sigLe h')]
        exact iff_of_false (good.con c h').2.1 this
  | .app a _ => Th.head_affine good a
  | .bvar _ => Iff.rfl
  | .rigid l => by
      rw [Th.ty, good.rig]
      split <;> simp [Ty.Affine, Ty.head?]
  | .var v => v.elim

private theorem Th.isBorrow {mode : SemMode} (h : mode.IsBorrow) : (θ.md mode).IsBorrow := by
  cases mode with
  | borrow => trivial
  | _ => cases h

private theorem Th.modesOk (good : θ.Good sig k0 cur k' N M) :
    ∀ (t : SemTy), t.ModesOk sig → (θ.ty t).ModesOk sig
  | .prim _, _ => trivial
  | .arrow d _ _ c, h => by
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨h1.imp Th.isBorrow (Th.head_affine good d).mpr, Th.modesOk good d h2,
        Th.modesOk good c h3⟩
  | .con c, _ => by
      by_cases h : c < N
      · rw [Th.ty, good.low c (.inl h)]; trivial
      · exact (good.con c (Nat.le_of_not_lt h)).2.2
  | .app a b, h => ⟨Th.modesOk good a h.1, Th.modesOk good b h.2⟩
  | .bvar _, _ => trivial
  | .rigid l, _ => by
      rw [Th.ty, good.rig]
      split <;> trivial
  | .var v, _ => v.elim

private theorem Th.md_wf (good : θ.Good sig k0 cur k' N M) {mode : SemMode} (wf : mode.WF k) :
    (θ.md mode).WF k' := by
  cases mode with
  | borrow | own => trivial
  | bvar i => exact absurd wf (Nat.not_lt_zero _)
  | rigid l => exact good.mode l
  | var v => exact v.elim

private theorem Th.wf (good : θ.Good sig k0 cur k' N M) {b : Nat} :
    ∀ (t : SemTy), t.Scoped k b e m → (θ.ty t).Scoped k' b e m := by
  intro t
  refine Ty.rec (motive_1 := fun t => t.Scoped k b e m → (θ.ty t).Scoped k' b e m)
    (motive_2 := fun f => f.Scoped k b e m → (θ.ef f).Scoped k' b e m)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro p _; trivial
  · intro d md f c ihd ihf ihc sc
    obtain ⟨s1, s2, s3, s4⟩ := sc
    refine ⟨ihd s1, ?_, ihf s3, ihc s4⟩
    cases md with
    | borrow | own => trivial
    | bvar i => exact s2
    | rigid l => exact Ty.Mode.Scoped.mono (good.mode l) (le_refl _) (Nat.zero_le _)
    | var v => exact v.elim
  · intro c _
    by_cases h : c < N
    · rw [Th.ty, good.low c (.inl h)]; trivial
    · exact Ty.Scoped.mono (good.con c (Nat.le_of_not_lt h)).1 (le_refl _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _)
  · intro x y ihx ihy sc
    exact ⟨ihx sc.1, ihy sc.2⟩
  · intro i sc; exact sc
  · intro l _
    rw [Th.ty, good.rig]
    split
    · rename_i h; exact Nat.lt_of_lt_of_le h good.le
    · exact Nat.lt_of_lt_of_le good.curLt good.le
  · intro v; exact v.elim
  · intro _; trivial
  · intro v ih sc; exact ih sc
  · intro i sc; exact sc
  · intro l _
    exact Ty.Eff.Scoped.mono (good.eff l) (le_refl _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _)
  · intro v; exact v.elim

private theorem Th.eff_wf (good : θ.Good sig k0 cur k' N M) {f : SemEff} (wf : f.WF k) :
    (θ.ef f).WF k' := by
  cases f with
  | pure => trivial
  | reads v => exact Th.wf good v wf
  | bvar i => exact absurd wf (Nat.not_lt_zero _)
  | rigid l => exact good.eff l
  | var v => exact v.elim

private theorem Th.apps (θ : Th) (head : SemTy) (args : List SemTy) :
    θ.ty (Ty.apps head args) = Ty.apps (θ.ty head) (args.map θ.ty) := by
  induction args generalizing head with
  | nil => rfl
  | cons a as ih => exact ih (.app head a)

/-- A type without bound variables is unchanged by instantiation. -/
private theorem instantiate_wf {t : SemTy} (wf : t.WF j) (args : List SemTy)
    (effects : List SemEff) (modes : List SemMode) : t.instantiate args effects modes = t := by
  have : t.subst (.instantiate args effects modes) = t.subst .id :=
    Ty.subst_congr wf (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun _ _ => rfl)
      (fun v _ => v.elim) (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun _ _ => rfl)
      (fun v _ => v.elim) (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun _ _ => rfl)
      (fun v _ => v.elim)
  unfold Ty.instantiate
  rw [this, Ty.subst_id]

/-- The substitution commutes with instantiation. -/
private theorem Th.instantiate (good : θ.Good sig k0 cur k' N M) (args : List SemTy)
    (effects : List SemEff) (modes : List SemMode) :
    ∀ (t : SemTy), θ.ty (t.instantiate args effects modes) =
      (θ.ty t).instantiate (args.map θ.ty) (effects.map θ.ef) (modes.map θ.md) := by
  have closed : ∀ (t : SemTy), t.WF k' →
      t.instantiate (args.map θ.ty) (effects.map θ.ef) (modes.map θ.md) = t :=
    fun t wf => instantiate_wf wf _ _ _
  have conClosed : ∀ c, (θ.con c).instantiate (args.map θ.ty) (effects.map θ.ef)
      (modes.map θ.md) = θ.con c := by
    intro c
    by_cases h : c < N
    · rw [good.low c (.inl h)]; rfl
    · exact closed _ (good.con c (Nat.le_of_not_lt h)).1
  intro t
  refine Ty.rec (motive_1 := fun t => θ.ty (t.instantiate args effects modes) =
      (θ.ty t).instantiate (args.map θ.ty) (effects.map θ.ef) (modes.map θ.md))
    (motive_2 := fun f => θ.ef (Eff.instantiate args effects modes f) =
      Eff.instantiate (args.map θ.ty) (effects.map θ.ef) (modes.map θ.md) (θ.ef f))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro p; rfl
  · intro d md f c ihd ihf ihc
    have hm : θ.md (Mode.instantiate args effects modes md) =
        Mode.instantiate (args.map θ.ty) (effects.map θ.ef) (modes.map θ.md) (θ.md md) := by
      cases md with
      | borrow | own => rfl
      | bvar i =>
          show θ.md (modes.getD i (.bvar i)) = (modes.map θ.md).getD i (.bvar i)
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
          cases modes[i]? <;> rfl
      | rigid l =>
          show θ.mode l = Mode.instantiate _ _ _ (θ.mode l)
          have wf := good.mode l
          cases h : θ.mode l with
          | borrow | own => rfl
          | bvar i => rw [h] at wf; exact absurd wf (Nat.not_lt_zero _)
          | rigid _ => rfl
          | var v => exact v.elim
      | var v => exact v.elim
    show Ty.arrow _ _ _ _ = Ty.arrow _ _ _ _
    exact Ty.arrow.injEq .. ▸ ⟨ihd, hm, ihf, ihc⟩
  · intro c
    exact (conClosed c).symm
  · intro x y ihx ihy
    exact congrArg₂ Ty.app ihx ihy
  · intro i
    show θ.ty (args.getD i (.bvar i)) = (args.map θ.ty).getD i (.bvar i)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases args[i]? <;> rfl
  · intro l
    show θ.rig l = (θ.rig l).instantiate _ _ _
    refine (closed _ ?_).symm
    rw [good.rig]
    split
    · rename_i h; exact Nat.lt_of_lt_of_le h good.le
    · exact Nat.lt_of_lt_of_le good.curLt good.le
  · intro v; exact v.elim
  · rfl
  · intro v ih
    exact congrArg Eff.reads ih
  · intro i
    show θ.ef (effects.getD i (.bvar i)) = (effects.map θ.ef).getD i (.bvar i)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases effects[i]? <;> rfl
  · intro l
    show θ.eff l = Eff.instantiate _ _ _ (θ.eff l)
    have wf := good.eff l
    cases h : θ.eff l with
    | pure => rfl
    | reads v =>
        rw [h] at wf
        exact (congrArg Eff.reads (closed v wf)).symm
    | bvar i => rw [h] at wf; exact absurd wf (Nat.not_lt_zero _)
    | rigid _ => rfl
    | var v => exact v.elim
  · intro v; exact v.elim

private theorem Th.instanceIn (good : θ.Good sig k0 cur k' N M) {s : Scheme Empty} {ty : SemTy}
    (inst : s.InstanceIn sig k ty) : (θ.sch s).InstanceIn sig k' (θ.ty ty) := by
  obtain ⟨args, effects, modes, h1, h2, h3, ha, he, hm, rfl⟩ := inst
  refine ⟨args.map θ.ty, effects.map θ.ef, modes.map θ.md, by simpa [Th.sch] using h1,
    by simpa [Th.sch] using h2, by simpa [Th.sch] using h3, ?_, ?_, ?_,
    (Th.instantiate good _ _ _ _).symm⟩
  · intro a h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    obtain ⟨w, na, mo⟩ := ha b hb
    exact ⟨Th.wf good b w, mt (Th.head_affine good b).mp na, Th.modesOk good b mo⟩
  · intro f h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact Th.eff_wf good (he g hg)
  · intro f h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact Th.md_wf good (hm g hg)

private theorem Th.ofTy (good : θ.Good sig k0 cur k' N M) (t : SemTy) :
    θ.usage (Usage.ofTy sig t) = Usage.ofTy sig (θ.ty t) := by
  unfold Usage.ofTy
  by_cases h : t.Affine sig
  · rw [if_pos h, if_pos ((Th.head_affine good t).mpr h)]; rfl
  · rw [if_neg h, if_neg (mt (Th.head_affine good t).mp h)]; rfl

private theorem Th.ofParam (good : θ.Good sig k0 cur k' N M) (t : SemTy) {mode : SemMode}
    (wf : mode.WF k) :
    θ.usage (Usage.ofParam sig t mode) = Usage.ofParam sig (θ.ty t) (θ.md mode) := by
  have aff := Th.head_affine good t
  cases mode with
  | own => exact Th.ofTy good t
  | bvar i => exact absurd wf (Nat.not_lt_zero _)
  | var v => exact v.elim
  | borrow =>
      show θ.usage (if _ then _ else _) = if (θ.ty t).Affine sig then _ else _
      by_cases h : t.Affine sig
      · rw [if_pos h, if_pos (aff.mpr h)]; rfl
      · rw [if_neg h, if_neg (mt aff.mp h)]; rfl
  | rigid l =>
      have w := good.mode l
      show θ.usage (if _ then _ else _) = Usage.ofParam sig (θ.ty t) (θ.mode l)
      by_cases h : t.Affine sig
      · rw [if_pos h]
        cases e : θ.mode l with
        | borrow => simp [Th.usage, e, Usage.ofParam, aff.mpr h]
        | own => simp [Th.usage, e, Usage.ofParam, Usage.ofTy, aff.mpr h]
        | rigid _ => simp [Th.usage, e, Usage.ofParam, aff.mpr h]
        | bvar _ => rw [e] at w; exact absurd w (Nat.not_lt_zero _)
        | var v => exact v.elim
      · rw [if_neg h]
        cases e : θ.mode l with
        | borrow => simp [Th.usage, Usage.ofParam, mt aff.mp h]
        | own => simp [Th.usage, Usage.ofParam, Usage.ofTy, mt aff.mp h]
        | rigid _ => simp [Th.usage, Usage.ofParam, mt aff.mp h]
        | bvar _ => rw [e] at w; exact absurd w (Nat.not_lt_zero _)
        | var v => exact v.elim

private theorem Th.usage_enter (θ : Th) (u : Usage) : θ.usage u.enter = (θ.usage u).enter := by
  cases u with
  | unrestricted => rfl
  | affine a =>
      cases a with
      | borrowed | owned => rfl
      | atMode l c =>
          show Usage.affine .borrowed = (θ.usage (.affine (.atMode l c))).enter
          simp only [Th.usage]
          split <;> rfl

private theorem Th.held_enter (θ : Th) (h : Held) : θ.held h.enter = (θ.held h).enter := by
  show (⟨_, _⟩ : Held) = ⟨_, _⟩
  simp only [Th.held, Held.enter, List.map_map]
  congr 1
  exact List.map_congr_left fun u _ => Th.usage_enter θ u

private theorem Th.usage_le (θ : Th) {a b : Usage} (le : Usage.Le a b) :
    Usage.Le (θ.usage a) (θ.usage b) := by
  rcases le with rfl | ⟨rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · simp only [Th.usage]
    split
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨_, rfl, rfl⟩)
    · exact .inl rfl

private theorem Th.held_le (θ : Th) {a b : Held} (le : a.Le b) : (θ.held a).Le (θ.held b) := by
  refine ⟨?_, le.2⟩
  obtain ⟨h, _⟩ := le
  show List.Forall₂ Usage.Le (a.usages.map θ.usage) (b.usages.map θ.usage)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ => Th.usage_le θ

private theorem Th.usage_live (θ : Th) {u : Usage} (live : u.Live) : (θ.usage u).Live := by
  cases u with
  | unrestricted => cases live
  | affine a =>
      cases a with
      | borrowed => trivial
      | owned c => exact live
      | atMode l c =>
          cases c with
          | true => cases live
          | false =>
              simp only [Th.usage]
              split <;> trivial

private theorem callOk_retype (good : θ.Good sig k0 cur k' N M) {function : Elab} {held : Held}
    {effect : SemEff}
    (ok : CallOk sig cur k ctx locals eff held function effect) :
    CallOk sig cur k' (ctx.map θ.sch) locals (θ.ef eff) (θ.held held) function (θ.ef effect) := by
  have look : ∀ {index : Nat} {v : SemTy}, ctx[index]? = some (.mono (Ty.db v)) →
      (ctx.map θ.sch)[index]? = some (.mono (Ty.db (θ.ty v))) := by
    intro index v h
    rw [List.getElem?_map, h]
    show some (⟨0, 0, 0, Ty.app (θ.con 1) (θ.ty v)⟩ : Scheme Empty) = _
    rw [good.low 1 (.inl (Nat.lt_of_lt_of_le (by decide) good.four))]
    rfl
  rcases ok with ⟨w, read⟩ | reads
  · refine .inl ⟨w, ?_⟩
    cases read with
    | pure => exact .pure
    | caller => exact .caller
    | var h => exact .var (look h)
    | @db tag h =>
        show CanRead k' _ _ (.reads (θ.rig tag))
        rw [good.rig]
        split
        · rename_i h'; exact .db (Nat.lt_of_lt_of_le h' good.le)
        · exact .db (Nat.lt_of_lt_of_le good.curLt good.le)
  · refine .inr ?_
    cases reads with
    | pure => exact .pure
    | caller => exact .caller
    | var hasDb local' h use live =>
        refine .var hasDb local' (look h) ?_ (Th.usage_live θ live)
        simp [Th.held, use]
    | live h lt =>
        show ReadsLive _ _ _ _ _ _ _ (.reads (θ.rig cur))
        rw [Th.rig_tag good good.curLt]
        exact .live h (Nat.lt_of_lt_of_le good.curLt good.le)

end Retype

/-! ### The dbs and entities a term mentions -/

mutual
private def Expr.tags : Elab → List VersionTag
  | .versioned (.entity _ _ tag) => [tag]
  | .versioned (.db tag) => [tag]
  | .lit _ | .primOp _ | .ctor _ | .var _ => []
  | .lambda _ _ body => Expr.tags body
  | .fix _ body => Expr.tags body
  | .app function argument _ _ => Expr.tags function ++ Expr.tags argument
  | .letIn _ rhs body => Expr.tags rhs ++ Expr.tags body
  | .match scrutinee branches => Expr.tags scrutinee ++ Expr.tagsBranches branches

private def Expr.tagsBranches : List (Pattern × Elab) → List VersionTag
  | [] => []
  | (_, body) :: rest => Expr.tags body ++ Expr.tagsBranches rest
end

private theorem mem_tagsBranches {branches : List (Pattern × Elab)} {t : VersionTag} :
    t ∈ Expr.tagsBranches branches ↔ ∃ b ∈ branches, t ∈ Expr.tags b.2 := by
  induction branches with
  | nil => simp [Expr.tagsBranches]
  | cons b rest ih =>
      obtain ⟨p, body⟩ := b
      simp [Expr.tagsBranches, ih]

private theorem tags_lt {sig : Signature} {expr : Elab}
    (typing : RuntimeTyping sig k ctx eff expr ty) : ∀ t ∈ Expr.tags expr, t < k := by
  induction typing with
  | lit | primOp | ctor | var => intro t h; simp [Expr.tags] at h
  | lambda _ _ _ _ _ _ ih => simpa only [Expr.tags] using ih
  | app _ _ _ ihf iha =>
      intro t h
      simp only [Expr.tags, List.mem_append] at h
      exact h.elim (ihf t) (iha t)
  | letIn _ _ _ ihr ihb =>
      intro t h
      simp only [Expr.tags, List.mem_append] at h
      obtain ⟨ty, inst⟩ := Scheme.InstanceIn.exists _ _ _
      exact h.elim (ihr _ (le_refl _) ty inst t) (ihb t)
  | fix _ _ _ _ ih => simpa only [Expr.tags] using ih
  | @«match» k ctx eff scrutinee type args decl branches resultTy _ _ _ _ pats _ _ ihs ihb =>
      intro t h
      simp only [Expr.tags, List.mem_append, mem_tagsBranches] at h
      rcases h with h | ⟨b, hb, h⟩
      · exact ihs t h
      · obtain ⟨_, index⟩ := pats b.1 (List.mem_map_of_mem hb)
        refine ihb b.1 b.2 _ hb (List.getElem?_eq_getElem index) k (le_refl _)
          (List.replicate _ (.prim .unit)) List.length_replicate (fun ty h => ?_) t h
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
        exact ⟨trivial, not_affine_prim, trivial⟩
  | entity _ lt => intro t h; simp only [Expr.tags, List.mem_singleton] at h; subst h; exact lt
  | db lt => intro t h; simp only [Expr.tags, List.mem_singleton] at h; subst h; exact lt
/-! ### Substituting in a derivation -/

private theorem tyBound_arrows {ds : List SemTy} {R : SemTy} (domains : ∀ d ∈ ds, tyBound d ≤ N)
    (codomain : tyBound R ≤ N) : tyBound (Ty.arrows ds R) ≤ N := by
  induction ds with
  | nil => exact codomain
  | cons d ds ih =>
      show max (tyBound d) (max (effBound .pure) (tyBound (Ty.arrows ds R))) ≤ N
      exact Nat.max_le.mpr ⟨domains d List.mem_cons_self,
        Nat.max_le.mpr ⟨Nat.zero_le _, ih fun x h => domains x (List.mem_cons_of_mem _ h)⟩⟩

private theorem tyBound_apps {head : SemTy} {args : List SemTy} (headLe : tyBound head ≤ N)
    (argsLe : ∀ a ∈ args, tyBound a ≤ N) : tyBound (Ty.apps head args) ≤ N := by
  induction args generalizing head with
  | nil => exact headLe
  | cons a as ih =>
      exact ih (head := .app head a) (Nat.max_le.mpr ⟨headLe, argsLe a List.mem_cons_self⟩)
        fun x h => argsLe x (List.mem_cons_of_mem _ h)

private theorem lt_length_of_get {sig : Signature} {i : Nat} {d : Decl} (h : sig[i]? = some d) :
    i < sig.length :=
  (List.getElem?_eq_some_iff.mp h).1

private theorem field_bound {sig : Signature} {type : DeclId} {decl : DataDecl} {ctor : CtorDecl}
    (found : sig[type]? = some (.data decl)) (mem : ctor ∈ decl.ctors) :
    ∀ field ∈ ctor.fields, tyBound field ≤ sigBound sig := fun field h =>
  calc tyBound field ≤ listBound tyBound ctor.fields := le_listBound h
    _ ≤ declBound (.data decl) :=
      le_listBound (f := fun c : CtorDecl => listBound tyBound c.fields) mem
    _ ≤ sigBound sig := le_listBound (List.mem_of_getElem? found)

private theorem column_bound {sig : Signature} {entity : DeclId} {decl : EntityDecl}
    (found : sig.entity? entity = some decl) : ∀ c ∈ decl.columns, tyBound c ≤ sigBound sig :=
  fun _ h => Nat.le_trans (le_listBound (f := tyBound) h)
    (le_listBound (f := declBound) (x := .entity decl)
      (List.mem_of_getElem? (Signature.entity?_eq_some found).1))

private theorem ctorScheme_bound {sig : Signature} {ref : CtorRef} {scheme : Scheme Empty}
    (found : sig.ctorScheme ref = some scheme) (lengths : sig.length ≤ N)
    (bound : sigBound sig ≤ N) : tyBound scheme.body ≤ N := by
  obtain ⟨decl, ctor, hd, hc, rfl⟩ := Signature.ctorScheme_eq_some found
  have declAt := (Signature.data?_eq_some hd).1
  have fields := field_bound declAt (List.mem_of_getElem? hc)
  change tyBound (ctor.fields.foldr _ (decl.selfTy ref.type)) ≤ N
  have self : tyBound (decl.selfTy ref.type) ≤ N := by
    refine tyBound_apps (Nat.le_trans (lt_length_of_get declAt) lengths) fun a h => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact Nat.zero_le _
  generalize decl.selfTy ref.type = R at self ⊢
  have : ∀ fs : List SemTy, (∀ f ∈ fs, tyBound f ≤ N) →
      tyBound (fs.foldr (fun field rest => .arrow field (field.fieldMode sig) .pure rest) R)
        ≤ N := by
    intro fs
    induction fs with
    | nil => exact fun _ => self
    | cons f fs ih =>
        intro h
        exact Nat.max_le.mpr ⟨h f List.mem_cons_self,
          Nat.max_le.mpr ⟨Nat.zero_le _, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩⟩
  exact this _ fun f h => Nat.le_trans (fields f h) bound

private theorem opScheme_bound {sig : Signature} {op : PrimOp} {scheme : Scheme Empty}
    (found : op.scheme sig = some scheme) (lengths : sig.length ≤ N) (four : 4 ≤ N)
    (bound : sigBound sig ≤ N) : tyBound scheme.body ≤ N := by
  have con : ∀ c < 4, tyBound (.con c : SemTy) ≤ N := fun c h => Nat.le_trans h four
  have entityLe : ∀ e, (sig.entity? e).isSome → tyBound (Ty.entity e (.bvar 0) : SemTy) ≤ N := by
    intro e h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (lt_length_of_get (Signature.entity?_eq_some hd).1) lengths, Nat.zero_le _⟩
  have draftLe : tyBound (Ty.draft (.bvar 0) : SemTy) ≤ N :=
    Nat.max_le.mpr ⟨con 3 (by decide), Nat.zero_le _⟩
  have dbLe : tyBound (Ty.db (.bvar 0) : SemTy) ≤ N :=
    Nat.max_le.mpr ⟨con 1 (by decide), Nat.zero_le _⟩
  have arrow : ∀ {d c : SemTy} {m : SemMode} {e : SemEff}, tyBound d ≤ N → effBound e ≤ N →
      tyBound c ≤ N → tyBound (.arrow d m e c) ≤ N :=
    fun h1 h2 h3 => Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨h2, h3⟩⟩
  have columnLe : ∀ e c t, sig.column? e c = some t →
      tyBound t ≤ N ∧ (sig.entity? e).isSome := by
    intro e c t h
    unfold Signature.column? at h
    cases hd : sig.entity? e with
    | none => simp [hd] at h
    | some d =>
        simp only [hd] at h
        exact ⟨Nat.le_trans (column_bound hd t (List.mem_of_getElem? h)) bound, rfl⟩
  have zero : tyBound (.bvar 0 : SemTy) ≤ N := Nat.zero_le _
  have one : tyBound (.bvar 1 : SemTy) ≤ N := Nat.zero_le _
  have int : tyBound (.prim .int : SemTy) ≤ N := Nat.zero_le _
  have char : tyBound (.prim .char : SemTy) ≤ N := Nat.zero_le _
  have reads : effBound (.reads (.bvar 0) : SemEff) ≤ N := Nat.zero_le _
  have pure : effBound (.pure : SemEff) ≤ N := Nat.zero_le _
  have bool : tyBound (Ty.bool : SemTy) ≤ N := con 0 (by decide)
  cases op with
  | intAdd | intSub =>
      cases found
      exact arrow int pure (arrow int pure int)
  | intLt =>
      simp only [PrimOp.scheme] at found
      split at found
      · cases found; exact arrow int pure (arrow int pure bool)
      · cases found
  | charLt =>
      simp only [PrimOp.scheme] at found
      split at found
      · cases found; exact arrow char pure (arrow char pure bool)
      · cases found
  | db op =>
      simp only [PrimOp.scheme] at found
      have hasDb := dbOp_scheme_hasDb found
      simp only [DbOp.scheme, if_pos hasDb] at found
      cases op with
      | field e c =>
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp found
          exact arrow (entityLe _ (columnLe _ _ _ ht).2) reads (columnLe _ _ _ ht).1
      | id e =>
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp found
          exact arrow (entityLe _ (by rw [hd]; rfl)) pure int
      | fold e =>
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp found
          have ent := entityLe e (by rw [hd]; rfl)
          exact arrow dbLe pure (arrow one reads
            (arrow (arrow ent reads (arrow one reads one)) reads one))
      | assign e c =>
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp found
          exact arrow (entityLe _ (columnLe _ _ _ ht).2) pure
            (arrow (columnLe _ _ _ ht).1 pure draftLe)
      | insert e =>
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp found
          exact tyBound_arrows (fun t h => Nat.le_trans (column_bound hd t h) bound) draftLe
      | andThen =>
          cases found
          exact arrow draftLe pure (arrow draftLe pure draftLe)
      | persist =>
          cases found
          exact arrow draftLe pure (arrow dbLe pure (con 2 (by decide)))

private def Usage.Below (k : Nat) : Usage → Prop
  | .affine (.atMode l _) => l < k
  | _ => True

private def Held.Below (k : Nat) (h : Held) : Prop := ∀ u ∈ h.usages, Usage.Below k u

private theorem Usage.Below.mono {u : Usage} (h : Usage.Below k u) (le : k ≤ k') :
    Usage.Below k' u := by
  unfold Usage.Below at h ⊢
  split at h
  · exact Nat.lt_of_lt_of_le h le
  · trivial

private theorem Held.Below.mono {h : Held} (b : Held.Below k h) (le : k ≤ k') :
    Held.Below k' h := fun u hu => (b u hu).mono le

private theorem Held.Below.le {a b : Held} (below : Held.Below k a) (le : a.Le b) :
    Held.Below k b := by
  have main : ∀ {xs ys : List Usage}, List.Forall₂ Usage.Le xs ys →
      (∀ u ∈ xs, Usage.Below k u) → ∀ u ∈ ys, Usage.Below k u := by
    intro xs ys h
    induction h with
    | nil => exact fun h => h
    | cons x _ ih =>
        intro all u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · have := all _ List.mem_cons_self
          rcases x with rfl | ⟨_, rfl⟩ | ⟨l, rfl, rfl⟩
          · exact this
          · trivial
          · exact this
        · exact ih (fun v hv => all v (List.mem_cons_of_mem _ hv)) u hu
  exact main le.1 below

private theorem ofTy_below {sig : Signature} (t : SemTy) : Usage.Below k (Usage.ofTy sig t) := by
  unfold Usage.ofTy; split <;> trivial

private theorem ofParam_below {sig : Signature} (t : SemTy) {mode : SemMode} (wf : mode.WF k) :
    Usage.Below k (Usage.ofParam sig t mode) := by
  cases mode with
  | own => exact ofTy_below t
  | borrow => simp only [Usage.ofParam]; split <;> trivial
  | bvar i => exact absurd wf (Nat.not_lt_zero _)
  | rigid l =>
      simp only [Usage.ofParam]; split
      · exact wf
      · trivial
  | var v => exact v.elim

private theorem Held.Below.bind {h : Held} {u : Usage} (hu : Usage.Below k u)
    (b : Held.Below k h) : Held.Below k (h.bind u) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact hu
  · exact b v hv

private theorem Held.Below.enter (h : Held) : Held.Below k h.enter := by
  intro v hv
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
  cases u <;> trivial

private def ctxBound (ctx : Ctx Empty) : Nat := listBound (fun s => tyBound s.body) ctx

/-- Substitutions that agree below `N` and `k` agree on what is below them. -/
private theorem Th.agree {θ θ' : Th} {N k : Nat} (con : ∀ c < N, θ'.con c = θ.con c)
    (rig : θ'.rig = θ.rig) (eff : ∀ l < k, θ'.eff l = θ.eff l)
    (mode : ∀ l < k, θ'.mode l = θ.mode l) {b e m : Nat} :
    ∀ (t : SemTy), t.Scoped k b e m → tyBound t ≤ N → θ'.ty t = θ.ty t := by
  intro t
  refine Ty.rec (motive_1 := fun t => t.Scoped k b e m → tyBound t ≤ N → θ'.ty t = θ.ty t)
    (motive_2 := fun f => f.Scoped k b e m → effBound f ≤ N → θ'.ef f = θ.ef f)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro p _ _; rfl
  · intro d md f c ihd ihf ihc sc bd
    simp only [tyBound, Nat.max_le] at bd
    obtain ⟨s1, s2, s3, s4⟩ := sc
    have hm : θ'.md md = θ.md md := by
      cases md with
      | borrow | own | bvar _ => rfl
      | rigid l => exact mode l s2
      | var v => exact v.elim
    rw [Th.ty, Th.ty, ihd s1 bd.1, ihf s3 bd.2.1, ihc s4 bd.2.2, hm]
  · intro c _ bd
    exact con c (by simpa [tyBound] using bd)
  · intro x y ihx ihy sc bd
    simp only [tyBound, Nat.max_le] at bd
    rw [Th.ty, Th.ty, ihx sc.1 bd.1, ihy sc.2 bd.2]
  · intro i _ _; rfl
  · intro l _ _; rw [Th.ty, Th.ty, rig]
  · intro v; exact v.elim
  · intro _ _; rfl
  · intro v ih sc bd
    rw [Th.ef, Th.ef, ih sc bd]
  · intro i _ _; rfl
  · intro l sc _; exact eff l sc
  · intro v; exact v.elim

private theorem Th.agree_eff {θ θ' : Th} {N k : Nat} (con : ∀ c < N, θ'.con c = θ.con c)
    (rig : θ'.rig = θ.rig) (eff : ∀ l < k, θ'.eff l = θ.eff l)
    (mode : ∀ l < k, θ'.mode l = θ.mode l) (f : SemEff) (wf : f.WF k) (bound : effBound f ≤ N) :
    θ'.ef f = θ.ef f := by
  cases f with
  | pure => rfl
  | reads v => exact congrArg Eff.reads (Th.agree con rig eff mode v wf bound)
  | bvar _ => rfl
  | rigid l => exact eff l wf
  | var v => exact v.elim

private theorem Th.agree_ctx {θ θ' : Th} {N k : Nat} (con : ∀ c < N, θ'.con c = θ.con c)
    (rig : θ'.rig = θ.rig) (eff : ∀ l < k, θ'.eff l = θ.eff l)
    (mode : ∀ l < k, θ'.mode l = θ.mode l) {ctx : Ctx Empty} (wf : ctx.WF k)
    (bound : ctxBound ctx ≤ N) : ctx.map θ'.sch = ctx.map θ.sch := by
  refine List.map_congr_left fun s h => ?_
  unfold Th.sch
  rw [Th.agree con rig eff mode s.body (wf s h)
    (Nat.le_trans (le_listBound (f := fun s : Scheme Empty => tyBound s.body) h) bound)]

private theorem Th.agree_held {θ θ' : Th} {k : Nat} (mode : ∀ l < k, θ'.mode l = θ.mode l)
    {h : Held} (below : Held.Below k h) : θ'.held h = θ.held h := by
  unfold Th.held
  congr 1
  refine List.map_congr_left fun u hu => ?_
  have := below u hu
  cases u with
  | unrestricted => rfl
  | affine a =>
      cases a with
      | borrowed | owned => rfl
      | atMode l c => simp only [Th.usage, mode l this]

private theorem forall₂_set {us : List Usage} {i : Nat} {u v : Usage} (look : us[i]? = some u)
    (le : Usage.Le u v) : List.Forall₂ Usage.Le us (us.set i v) := by
  induction us generalizing i with
  | nil => cases look
  | cons x xs ih =>
      cases i with
      | zero =>
          cases look
          exact .cons le (usages_le_refl _)
      | succ i => exact .cons (.inl rfl) (ih (by simpa using look))

private theorem retype {sig : Signature} {expr : Elab}
    (owned : Owned sig cur k ctx locals eff before expr ty after) :
    ∀ (θ : Th) (k0 k' N M : Nat), θ.Good sig k0 cur k' N M → (∀ t ∈ Expr.tags expr, t < k0) →
      ctx.WF k → eff.WF k → Held.Below k before →
      Owned sig cur k' (ctx.map θ.sch) locals (θ.ef eff) (θ.held before) expr (θ.ty ty)
        (θ.held after) := by
  have look : ∀ {θ : Th} {ctx : Ctx Empty} {index : Nat} {s : Scheme Empty},
      ctx[index]? = some s → (ctx.map θ.sch)[index]? = some (θ.sch s) := by
    intro θ ctx index s h
    rw [List.getElem?_map, h]; rfl
  have dbTy : ∀ {θ : Th} {k0 k' N M : Nat}, θ.Good sig k0 cur k' N M → ∀ v,
      θ.ty (Ty.db v) = Ty.db (θ.ty v) := by
    intro θ k0 k' N M good v
    show Ty.app (θ.con 1) (θ.ty v) = _
    rw [good.low 1 (.inl (Nat.lt_of_lt_of_le (by decide) good.four))]
    rfl
  induction owned with
  | @lit k ctx locals eff held literal =>
      intro θ k0 k' N M _ _ _ _ _
      have : θ.ty literal.ty = literal.ty := by cases literal <;> rfl
      rw [this]; exact .lit
  | primOp found inst =>
      intro θ k0 k' N M good _ _ _ _
      have := Th.instanceIn good inst
      rw [Th.sch_fixed good (PrimOp.scheme_ok found).1
        (opScheme_bound found good.sigLe good.four good.bound)] at this
      exact .primOp found this
  | ctor found inst =>
      intro θ k0 k' N M good _ _ _ _
      have := Th.instanceIn good inst
      rw [Th.sch_fixed good (Signature.ctorScheme_ok found).1
        (ctorScheme_bound found good.sigLe good.bound)] at this
      exact .ctor found this
  | @entity entity tag k ctx locals eff held row found lt =>
      intro θ k0 k' N M good tags _ _ _
      have h := tags tag (by simp [Expr.tags])
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp found
      have : θ.ty (Ty.entity entity (.rigid tag)) = Ty.entity entity (.rigid tag) := by
        show Ty.app (θ.con entity) (θ.rig tag) = _
        rw [good.low entity (.inl (Nat.lt_of_lt_of_le
          (lt_length_of_get (Signature.entity?_eq_some hd).1) good.sigLe)), Th.rig_tag good h]
        rfl
      rw [this]
      exact .entity found (Nat.lt_of_lt_of_le h good.le)
  | db hasDb live lt =>
      intro θ k0 k' N M good _ _ _ _
      rw [dbTy good, show θ.ty (.rigid _) = .rigid _ from Th.rig_tag good good.curLt]
      exact .db hasDb live (Nat.lt_of_lt_of_le good.curLt good.le)
  | varFree get inst notAffine use =>
      intro θ k0 k' N M good _ _ _ _
      refine .varFree (look get) (Th.instanceIn good inst)
        (mt (Th.head_affine good _).mp notAffine) ?_
      show (List.map θ.usage _)[_]? = _
      rw [List.getElem?_map, use]; rfl
  | @varConsume ctx scheme k locals eff held ty index get inst affine use =>
      intro θ k0 k' N M good _ _ _ _
      have after' : θ.held ⟨held.usages.set index (.affine (.owned true)), held.db⟩ =
          ⟨(θ.held held).usages.set index (.affine (.owned true)), (θ.held held).db⟩ := by
        simp [Th.held, List.map_set, Th.usage]
      rw [after']
      exact .varConsume (look get) (Th.instanceIn good inst)
        ((Th.head_affine good _).mpr affine)
        (by show (List.map θ.usage _)[_]? = _; rw [List.getElem?_map, use]; rfl)
  | lambda wf ok effWf modeWf kind _ ih =>
      intro θ k0 k' N M good tags ctxWF _ below
      have body := ih θ k0 k' N M good (by simpa only [Expr.tags] using tags)
        (List.forall_mem_cons.mpr ⟨wf, ctxWF⟩) effWf
        (Held.Below.bind (ofParam_below _ modeWf) (Held.Below.enter _))
      rw [show θ.held (Held.bind _ (Held.enter _)) =
        Held.bind (θ.usage (Usage.ofParam sig _ _)) (θ.held (Held.enter _)) from rfl,
        Th.ofParam good _ modeWf, Th.held_enter] at body
      refine .lambda (Th.wf good _ wf) (Th.modesOk good _ ok) (Th.eff_wf good effWf)
        (Th.md_wf good modeWf) (kind.imp Th.isBorrow (Th.head_affine good _).mpr) body
  | app hf _ mode call ihf iha =>
      intro θ k0 k' N M good tags ctxWF effWF below
      simp only [Expr.tags, List.mem_append] at tags
      exact .app (ihf θ k0 k' N M good (fun t h => tags t (.inl h)) ctxWF effWF below)
        (iha θ k0 k' N M good (fun t h => tags t (.inr h)) ctxWF effWF (below.le hf.le))
        (mode.imp (fun h => by subst h; rfl) (mt (Th.head_affine good _).mp))
        (callOk_retype good call)
  | @appLend k ctx locals eff before function version effect resultTy middle argument after
      passing via _ hasDb lends call le ihf =>
      intro θ k0 k' N M good tags ctxWF effWF below
      simp only [Expr.tags, List.mem_append] at tags
      have hf := ihf θ k0 k' N M good (fun t h => tags t (.inl h)) ctxWF effWF below
      change Owned _ _ _ _ _ _ _ _ (.arrow (θ.ty (Ty.db version)) .borrow (θ.ef effect)
        (θ.ty resultTy)) _ at hf
      rw [dbTy good] at hf
      refine .appLend hf hasDb ?_ (callOk_retype good call) (Th.held_le θ le)
      cases lends with
      | var get use live outer =>
          refine .var (usage := θ.usage _) ?_ (by show (List.map θ.usage _)[_]? = _; rw [List.getElem?_map, use]; rfl)
            (Th.usage_live θ live) fun h => by rw [outer h]; rfl
          rw [look get]
          show some (⟨0, 0, 0, θ.ty (Ty.db _)⟩ : Scheme Empty) = _
          rw [dbTy good]; rfl
      | live h lt =>
          rw [show θ.ty (.rigid cur) = .rigid cur from Th.rig_tag good good.curLt]
          exact .live h (Nat.lt_of_lt_of_le good.curLt good.le)
      | @inside tag h lt reads =>
          have ht := tags tag (.inr (by simp [Expr.tags]))
          rw [show θ.ty (.rigid tag) = .rigid tag from Th.rig_tag good ht]
          refine .inside h (Nat.lt_of_lt_of_le ht good.le) ?_
          rw [reads]
          exact congrArg Eff.reads (Th.rig_tag good ht)
  | @appWaiting scheme op tag k ctx eff effect locals held passing via resultTy found inst
      waiting lt read =>
      intro θ k0 k' N M good tags ctxWF effWF below
      have ht := tags tag (by simp [Expr.tags])
      have := Th.instanceIn good inst
      rw [Th.sch_fixed good (PrimOp.scheme_ok found).1
        (opScheme_bound found good.sigLe good.four good.bound)] at this
      change scheme.InstanceIn sig k' (.arrow (θ.ty (Ty.db (.rigid tag))) .borrow (θ.ef effect)
        (θ.ty resultTy)) at this
      rw [dbTy good, show θ.ty (.rigid tag) = .rigid tag from Th.rig_tag good ht] at this
      have ok : CallOk sig cur k ctx locals eff held (.primOp op) effect := .inl ⟨waiting, read⟩
      refine .appWaiting found this waiting (Nat.lt_of_lt_of_le ht good.le) ?_
      rcases read with _ | _ | get | h
      · exact .pure
      · exact .caller
      · refine .var (index := by assumption) ?_
        rw [look get]
        show some (⟨0, 0, 0, θ.ty (Ty.db _)⟩ : Scheme Empty) = _
        rw [dbTy good]; rfl
      · rename_i h
        rename VersionTag => tag'
        show CanRead _ _ _ (.reads (θ.rig tag'))
        rw [good.rig]
        split
        · rename_i h'; exact .db (Nat.lt_of_lt_of_le h' good.le)
        · exact .db (Nat.lt_of_lt_of_le good.curLt good.le)
  | @appAt k ctx locals eff before function version level effect resultTy middle argument after
      passing via hf' hasDb passes call ihf =>
      intro θ k0 k' N M good tags ctxWF effWF below
      simp only [Expr.tags, List.mem_append] at tags
      have hf := ihf θ k0 k' N M good (fun t h => tags t (.inl h)) ctxWF effWF below
      change Owned _ _ _ _ _ _ _ _ (.arrow (θ.ty (Ty.db version)) (θ.mode level) (θ.ef effect)
        (θ.ty resultTy)) _ at hf
      rw [dbTy good] at hf
      have call' := callOk_retype good call
      have modeWF := good.mode level
      cases passes with
      | @var version usage passed index get local' use pass =>
          have get' : (ctx.map θ.sch)[index]? = some (.mono (Ty.db (θ.ty version))) := by
            rw [look get]
            show some (⟨0, 0, 0, θ.ty (Ty.db _)⟩ : Scheme Empty) = _
            rw [dbTy good]; rfl
          have use' : (θ.held middle).usages[index]? = some (θ.usage usage) := by
            simp [Th.held, use]
          have after' : θ.held ⟨middle.usages.set index passed, middle.db⟩ =
              ⟨(θ.held middle).usages.set index (θ.usage passed), (θ.held middle).db⟩ := by
            simp [Th.held, List.map_set]
          have usageBelow : Usage.Below k usage :=
            (below.le hf'.le) usage (List.mem_of_getElem? use)
          have cases' : (usage = .affine (.owned false) ∧ passed = .affine (.owned true)) ∨
              (usage = .affine (.atMode level false) ∧ passed = .affine (.atMode level true)) := by
            unfold Usage.PassAt at pass
            split at pass
            · exact .inl ⟨rfl, pass⟩
            · obtain ⟨rfl, h⟩ := pass; exact .inr ⟨rfl, h⟩
            · cases pass
          cases hm : θ.mode level with
          | bvar i => rw [hm] at modeWF; exact absurd modeWF (Nat.not_lt_zero _)
          | var v => exact v.elim
          | rigid l =>
              rw [hm] at hf
              rw [after'] at call' ⊢
              refine .appAt hf hasDb (.var get' local' use' ?_) call'
              rcases cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact rfl
              · simp only [Th.usage, hm]; exact ⟨rfl, rfl⟩
          | own =>
              rw [hm] at hf
              rw [after'] at call' ⊢
              have usage' : θ.usage usage = .affine (.owned false) ∧
                  θ.usage passed = .affine (.owned true) := by
                rcases cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨rfl, rfl⟩
                · simp [Th.usage, hm]
              rw [usage'.2] at call' ⊢
              refine .app hf (.varConsume get' (Scheme.instanceIn_mono.mpr rfl)
                (hasDb.affine _) (usage'.1 ▸ use')) (.inl rfl) call'
          | borrow =>
              rw [hm] at hf
              rw [after'] at call' ⊢
              have le : (θ.held middle).Le
                  ⟨(θ.held middle).usages.set index (θ.usage passed), (θ.held middle).db⟩ := by
                refine ⟨forall₂_set use' ?_, .inl rfl⟩
                rcases cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact .inr (.inl ⟨rfl, rfl⟩)
                · simp only [Th.usage, hm]; exact .inl rfl
              have live : (θ.usage usage).Live := by
                refine Th.usage_live θ ?_
                rcases cases' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial
              refine .appLend hf hasDb (.var get' use' live fun h => absurd local' (Nat.not_lt.mpr h))
                (callOk_le call' le id) le
      | live h lt =>
          have hc : θ.ty (.rigid cur) = .rigid cur := Th.rig_tag good good.curLt
          rw [hc] at hf
          have lt' := Nat.lt_of_lt_of_le good.curLt good.le
          cases hm : θ.mode level with
          | bvar i => rw [hm] at modeWF; exact absurd modeWF (Nat.not_lt_zero _)
          | var v => exact v.elim
          | rigid l =>
              rw [hm] at hf
              exact .appAt hf hasDb (.live h lt') call'
          | own =>
              rw [hm] at hf
              exact .app hf (.db hasDb h lt') (.inl rfl) call'
          | borrow =>
              rw [hm] at hf
              have le : (θ.held middle).Le ⟨(θ.held middle).usages, .used⟩ :=
                ⟨usages_le_refl _, .inr ⟨h, rfl⟩⟩
              exact .appLend hf hasDb (.live h lt') (callOk_le call' le id) le
  | @letIn k ctx locals eff before rhs middle scheme body bodyTy ann after bound wf hrhs hbody
      ihr ihb =>
      intro θ k0 k' N M good tags ctxWF effWF below
      simp only [Expr.tags, List.mem_append] at tags
      have middleBelow : Held.Below k middle := by
        obtain ⟨ty, inst⟩ := Scheme.InstanceIn.exists sig k scheme
        exact below.le (hrhs k (le_refl _) ty inst).le
      have bodyOwned := ihb θ k0 k' N M good (fun t h => tags t (.inr h))
        (List.forall_mem_cons.mpr ⟨wf, ctxWF⟩) effWF
        (Held.Below.bind (ofTy_below _) middleBelow)
      rw [show θ.held (Held.bind (Usage.ofTy sig scheme.body) middle) =
          Held.bind (θ.usage (Usage.ofTy sig scheme.body)) (θ.held middle) from rfl,
        Th.ofTy good] at bodyOwned
      refine .letIn (scheme := θ.sch scheme) (middle := θ.held middle) (bound := θ.usage bound)
        ?_ ?_ bodyOwned
      · exact Th.wf good scheme.body wf
      intro k'' le'' target inst
      obtain ⟨args₂, effects₂, modes₂, l1, l2, l3, ha, he, hm, rfl⟩ := inst
      change args₂.length = scheme.arity at l1
      change effects₂.length = scheme.effects at l2
      change modes₂.length = scheme.modes at l3
      let N' := max M (max (ctxBound ctx) (max (effBound eff) (tyBound scheme.body)))
      have hM : M ≤ N' := Nat.le_max_left _ _
      have hctx : ctxBound ctx ≤ N' := by omega
      have heff : effBound eff ≤ N' := by omega
      have hbody' : tyBound scheme.body ≤ N' := by omega
      let θ' : Th :=
        { con := fun c => if N' ≤ c ∧ c < N' + scheme.arity then args₂.getD (c - N') (.con c)
            else θ.con c
          rig := θ.rig
          eff := fun l => if l < k then θ.eff l else effects₂.getD (l - k) .pure
          mode := fun l => if l < k then θ.mode l else modes₂.getD (l - k - scheme.effects) .borrow }
      have good' := good.mono le''
      have conLow : ∀ c < N', θ'.con c = θ.con c := fun c h => if_neg (by omega)
      have effLow : ∀ l < k, θ'.eff l = θ.eff l := fun l h => if_pos h
      have modeLow : ∀ l < k, θ'.mode l = θ.mode l := fun l h => if_pos h
      have argAt : ∀ i < scheme.arity, args₂.getD i (.con (N' + i)) ∈ args₂ := by
        intro i h
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < args₂.length by
          rw [l1]; exact h)]
        exact List.getElem_mem _
      have goodθ' : θ'.Good sig k0 cur k'' N (N' + scheme.arity) := by
        refine { good' with low := ?_, con := ?_, rig := good.rig, eff := ?_, mode := ?_,
                            order := by have := good.order; omega }
        · intro c h
          have : ¬ (N' ≤ c ∧ c < N' + scheme.arity) := by have := good.order; omega
          show (if _ then _ else _) = _
          rw [if_neg this]
          exact good.low c (by omega)
        · intro c hc
          show (Ty.WF k'' (if _ then _ else _)) ∧ ¬ (Ty.Affine sig (if _ then _ else _)) ∧
            Ty.ModesOk sig (if _ then _ else _)
          by_cases h : N' ≤ c ∧ c < N' + scheme.arity
          · rw [if_pos h]
            have mem := argAt (c - N') (by omega)
            rw [show N' + (c - N') = c by omega] at mem
            exact ha _ mem
          · rw [if_neg h]; exact good'.con c hc
        · intro l
          show Eff.Scoped k'' 0 0 0 (if _ then _ else _)
          split
          · exact good'.eff l
          · rw [List.getD_eq_getElem?_getD]
            cases h : effects₂[l - k]? with
            | none => trivial
            | some f => exact he f (List.mem_of_getElem? h)
        · intro l
          show Mode.Scoped k'' 0 (if _ then _ else _)
          split
          · exact good'.mode l
          · rw [List.getD_eq_getElem?_getD]
            cases h : modes₂[l - k - scheme.effects]? with
            | none => trivial
            | some f => exact hm f (List.mem_of_getElem? h)
      let consts : List SemTy := (List.range scheme.arity).map fun i => .con (N' + i)
      let K := k + scheme.effects + scheme.modes
      have kK : k ≤ K := by omega
      have source : scheme.InstanceIn sig K (scheme.inst consts (effRigidBlock k scheme.effects)
          (modeRigidBlock (k + scheme.effects) scheme.modes)) := by
        refine ⟨_, _, _, by simp [consts], by simp [effRigidBlock], by simp [modeRigidBlock],
          ?_, ?_, ?_, rfl⟩
        · intro a h
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
          refine ⟨trivial, ?_, trivial⟩
          have : sig.length ≤ N' + i := by
            have := good.sigLe; have := good.order; omega
          simp [Ty.Affine, Ty.head?, Signature.isAffine, List.getElem?_eq_none this]
        · intro f h
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
          rw [List.mem_range] at hi
          show k + i < K
          omega
        · intro f h
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
          rw [List.mem_range] at hi
          show k + scheme.effects + i < K
          omega
      have result := ihr K kK _ source θ' k0 k'' N _ goodθ' (fun t h => tags t (.inl h))
        (fun s h => Ty.Scoped.mono (ctxWF s h) kK (le_refl _) (le_refl _) (le_refl _))
        (Ty.Eff.Scoped.mono effWF kK (le_refl _) (le_refl _) (le_refl _)) (below.mono kK)
      rw [Th.agree_ctx conLow rfl effLow modeLow ctxWF hctx,
        Th.agree_eff conLow rfl effLow modeLow eff effWF heff,
        Th.agree_held modeLow below, Th.agree_held modeLow middleBelow] at result
      have e1 : consts.map θ'.ty = args₂ := by
        refine List.ext_getElem (by simp [consts, l1]) fun i h1 h2 => ?_
        have hi : i < scheme.arity := by simpa [consts] using h1
        simp only [consts, List.getElem_map, List.getElem_range]
        show (if _ then _ else _) = _
        rw [if_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩, show N' + i - N' = i by omega, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h2]
        rfl
      have e2 : (effRigidBlock k scheme.effects : List SemEff).map θ'.ef = effects₂ := by
        refine List.ext_getElem (by simp [effRigidBlock, l2]) fun i h1 h2 => ?_
        simp only [effRigidBlock, List.getElem_map, List.getElem_range]
        show (if _ then _ else _) = _
        rw [if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), show k + i - k = i by omega, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h2]
        rfl
      have e3 : (modeRigidBlock (k + scheme.effects) scheme.modes : List SemMode).map θ'.md =
          modes₂ := by
        refine List.ext_getElem (by simp [modeRigidBlock, l3]) fun i h1 h2 => ?_
        simp only [modeRigidBlock, List.getElem_map, List.getElem_range]
        show (if _ then _ else _) = _
        rw [if_neg (Nat.not_lt.mpr (by omega : k ≤ k + scheme.effects + i)),
          show k + scheme.effects + i - k - scheme.effects = i by omega,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
        rfl
      have e4 : θ'.ty (scheme.inst consts (effRigidBlock k scheme.effects)
            (modeRigidBlock (k + scheme.effects) scheme.modes)) =
          (θ.sch scheme).inst args₂ effects₂ modes₂ := by
        unfold Scheme.inst
        rw [Th.instantiate goodθ', e1, e2, e3,
          Th.agree conLow rfl effLow modeLow scheme.body wf hbody']
        rfl
      rwa [e4] at result
  | @fix k selfTy ctx body bodyAfter locals eff held ann wf ok notAffine hbody ih =>
      intro θ k0 k' N M good tags ctxWF _ _
      have body' := ih θ k0 k' N M good (by simpa only [Expr.tags] using tags)
        (List.forall_mem_cons.mpr ⟨wf, ctxWF⟩) trivial
        (Held.Below.bind trivial (Held.Below.enter _))
      rw [show θ.held (Held.bind .unrestricted held.enter) =
        Held.bind .unrestricted (θ.held held.enter) from rfl, Th.held_enter] at body'
      exact .fix (Th.wf good _ wf) (Th.modesOk good _ ok)
        (mt (Th.head_affine good _).mp notAffine) body'
  | @«match» k ctx locals eff before scrutinee type args middle decl branches resultTy after
      branchAfter hs found len notAffine ne pats binders hbranches drops ihs ihb =>
      intro θ k0 k' N M good tags ctxWF effWF below
      simp only [Expr.tags, List.mem_append, mem_tagsBranches] at tags
      have declAt := (Signature.data?_eq_some found).1
      have typeLt : type < N := Nat.lt_of_lt_of_le (lt_length_of_get declAt) good.sigLe
      have scrut := ihs θ k0 k' N M good (fun t h => tags t (.inl h)) ctxWF effWF below
      rw [Th.apps, show θ.ty (.con type) = .con type from good.low type (.inl typeLt)] at scrut
      have argsWF : ∀ a ∈ args, a.WF k := (Ty.apps_wf.mp (hs.regular ctxWF)).2
      have middleBelow : Held.Below k middle := below.le hs.le
      have branchBelow : ∀ (i : Nat) pattern body ctor, branches[i]? = some (pattern, body) →
          decl.ctors[pattern.ctor.index]? = some ctor → ∀ k'' ≥ k, ∀ hidden : List SemTy,
          hidden.length = ctor.existentials →
          (∀ ty ∈ hidden, ty.WF k'' ∧ ¬ ty.Affine sig ∧ ty.ModesOk sig) →
          Held.Below k (branchAfter i) := by
        intro i pattern body ctor get getCtor k'' h hidden hl ok
        have := (hbranches i pattern body ctor get getCtor k'' h hidden hl ok).le
        refine Held.Below.le ?_ this
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · simp only [CtorDecl.fieldUsages, List.mem_reverse, List.mem_map] at hu
          obtain ⟨t, _, rfl⟩ := hu
          exact ofTy_below _
        · exact middleBelow u hu
      have hiddenUnit : ∀ n : Nat, ∀ ty ∈ List.replicate n (.prim .unit : SemTy),
          ty.WF k ∧ ¬ ty.Affine sig ∧ ty.ModesOk sig := by
        intro n ty h
        obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
        exact ⟨trivial, not_affine_prim, trivial⟩
      have ctorOf : ∀ (i : Nat) pattern body, branches[i]? = some (pattern, body) →
          ∃ ctor, decl.ctors[pattern.ctor.index]? = some ctor := by
        intro i pattern body get
        have := (pats pattern (List.mem_map.mpr ⟨_, List.mem_of_getElem? get, rfl⟩)).2
        exact ⟨_, List.getElem?_eq_getElem this⟩
      have afterBelow : ∀ (i : Nat) pattern body ctor, branches[i]? = some (pattern, body) →
          decl.ctors[pattern.ctor.index]? = some ctor → Held.Below k (branchAfter i) :=
        fun i pattern body ctor get getCtor => branchBelow i pattern body ctor get getCtor k
          (le_refl _) _ List.length_replicate (hiddenUnit _)
      refine .match (args := args.map θ.ty) (middle := θ.held middle)
        (branchAfter := fun i => θ.held (branchAfter i)) scrut found (by simpa using len) ?_ ne
        pats binders ?_ ?_
      · intro a h
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        exact mt (Th.head_affine good b).mp (notAffine b hb)
      · intro i pattern body ctor get getCtor k'' le'' hidden hl ok
        have mem := List.mem_of_getElem? getCtor
        let N' := max M (max (ctxBound ctx) (max (effBound eff)
          (max (listBound tyBound args) (tyBound resultTy))))
        have hM : M ≤ N' := Nat.le_max_left _ _
        have hctx : ctxBound ctx ≤ N' := by omega
        have heff : effBound eff ≤ N' := by omega
        have hargs : listBound tyBound args ≤ N' := by omega
        have hres : tyBound resultTy ≤ N' := by omega
        let θ' : Th :=
          { θ with
            con := fun c => if N' ≤ c ∧ c < N' + ctor.existentials then hidden.getD (c - N') (.con c)
              else θ.con c }
        have good' := good.mono le''
        have conLow : ∀ c < N', θ'.con c = θ.con c := fun c h => if_neg (by omega)
        have goodθ' : θ'.Good sig k0 cur k'' N (N' + ctor.existentials) := by
          refine { good' with low := ?_, con := ?_,
                              order := by have := good.order; omega }
          · intro c h
            have : ¬ (N' ≤ c ∧ c < N' + ctor.existentials) := by have := good.order; omega
            show (if _ then _ else _) = _
            rw [if_neg this]
            exact good.low c (by omega)
          · intro c hc
            show (Ty.WF k'' (if _ then _ else _)) ∧ ¬ (Ty.Affine sig (if _ then _ else _)) ∧
              Ty.ModesOk sig (if _ then _ else _)
            by_cases h : N' ≤ c ∧ c < N' + ctor.existentials
            · rw [if_pos h, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show c - N' < hidden.length by omega)]
              exact ok _ (List.getElem_mem _)
            · rw [if_neg h]; exact good'.con c hc
        let consts : List SemTy := (List.range ctor.existentials).map fun i => .con (N' + i)
        have constsOk : ∀ ty ∈ consts, ty.WF k ∧ ¬ ty.Affine sig ∧ ty.ModesOk sig := by
          intro a h
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
          refine ⟨trivial, ?_, trivial⟩
          have : sig.length ≤ N' + j := by
            have := good.sigLe; have := good.order; omega
          simp [Ty.Affine, Ty.head?, Signature.isAffine, List.getElem?_eq_none this]
        have lengthC : consts.length = ctor.existentials := by simp [consts]
        have fieldsWF : (ctor.fieldCtx args consts).WF k :=
          CtorDecl.fieldCtx_wf (type := type) found mem ⟨len, lengthC⟩ fun ty h =>
            (List.mem_append.mp h).elim (argsWF ty) fun h => (constsOk ty h).1
        have branchTags : ∀ t ∈ Expr.tags body, t < k0 := fun t h =>
          tags t (.inr ⟨(pattern, body), List.mem_of_getElem? get, h⟩)
        have belowBranch : Held.Below k (middle.bindAll (ctor.fieldUsages sig)) := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · simp only [CtorDecl.fieldUsages, List.mem_reverse, List.mem_map] at hu
            obtain ⟨t, _, rfl⟩ := hu
            exact ofTy_below _
          · exact middleBelow u hu
        have result := ihb i pattern body ctor get getCtor k (le_refl _) consts lengthC constsOk
          θ' k0 k'' N _ goodθ' branchTags
          (fun s h => (List.mem_append.mp h).elim (fieldsWF s) (ctxWF s)) effWF belowBranch
        have argsθ : args.map θ'.ty = args.map θ.ty :=
          List.map_congr_left fun a h => Th.agree (θ := θ) (θ' := θ') conLow rfl
            (fun _ _ => rfl) (fun _ _ => rfl) a (argsWF a h) (Nat.le_trans (le_listBound h) hargs)
        have constsθ : consts.map θ'.ty = hidden := by
          refine List.ext_getElem (by simp [consts, hl]) fun j h1 h2 => ?_
          simp only [consts, List.getElem_map, List.getElem_range]
          show (if _ then _ else _) = _
          have hj : j < ctor.existentials := by simpa [consts] using h1
          rw [if_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩, show N' + j - N' = j by omega, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem h2]
          rfl
        have fieldsθ : (ctor.fieldCtx args consts).map θ'.sch =
            ctor.fieldCtx (args.map θ.ty) hidden := by
          simp only [CtorDecl.fieldCtx, List.map_reverse, List.map_map]
          refine congrArg List.reverse (List.map_congr_left fun field hf => ?_)
          have fixed : θ'.ty field = field := by
            refine Th.ty_fixed θ' (N := N) (fun c h => ?_) field
              ((Signature.data?_eq_some found).2.1 ctor mem field hf)
              (Nat.le_trans (field_bound declAt mem field hf) good.bound)
            rw [conLow c (by have := good.order; omega)]
            exact good.low c (.inl h)
          show (⟨0, 0, 0, θ'.ty (field.instantiate (args ++ consts) [] [])⟩ : Scheme Empty) = _
          rw [Th.instantiate goodθ', fixed, List.map_append, argsθ, constsθ]
          rfl
        have afterEq : θ'.held (branchAfter i) = θ.held (branchAfter i) := rfl
        have middleEq : θ'.held (middle.bindAll (ctor.fieldUsages sig)) =
            (θ.held middle).bindAll (ctor.fieldUsages sig) := by
          show θ.held (middle.bindAll (ctor.fieldUsages sig)) = _
          simp only [Th.held, Held.bindAll, List.map_append]
          congr 2
          simp only [CtorDecl.fieldUsages, List.map_reverse, List.map_map]
          refine congrArg List.reverse (List.map_congr_left fun field _ => ?_)
          show θ.usage (Usage.ofTy sig field) = Usage.ofTy sig field
          unfold Usage.ofTy; split <;> rfl
        rw [List.map_append, fieldsθ, Th.agree_ctx (θ := θ) (θ' := θ') conLow rfl (fun _ _ => rfl)
            (fun _ _ => rfl) ctxWF hctx,
          Th.agree_eff (θ := θ) (θ' := θ') conLow rfl (fun _ _ => rfl) (fun _ _ => rfl) eff effWF
            heff, afterEq, middleEq,
          Th.agree (θ := θ) (θ' := θ') conLow rfl (fun _ _ => rfl) (fun _ _ => rfl) resultTy
            (by
              obtain ⟨p, b⟩ := List.exists_mem_of_ne_nil _ ne
              obtain ⟨j, hj⟩ := List.getElem?_of_mem b
              obtain ⟨c, hc⟩ := ctorOf j p.1 p.2 hj
              have mc := List.mem_of_getElem? hc
              refine (hbranches j p.1 p.2 c hj hc k (le_refl _)
                (List.replicate c.existentials (.prim .unit)) List.length_replicate
                (hiddenUnit _)).regular (fun s h => ?_)
              refine (List.mem_append.mp h).elim (fun h => ?_) (ctxWF s)
              exact CtorDecl.fieldCtx_wf (type := type) found mc ⟨len, List.length_replicate⟩
                (fun ty h => (List.mem_append.mp h).elim (argsWF ty)
                  fun h => (hiddenUnit _ ty h).1) s h)
            hres] at result
        exact result
      · intro i pattern body ctor get getCtor
        have := Th.held_le θ (drops i pattern body ctor get getCtor)
        simpa only [Th.held, Held.drop, List.map_drop] using this
/-! ### Unfolding a recursive definition -/

private def Held.take (n : Nat) (h : Held) : Held := ⟨h.usages.take n, h.db⟩

private theorem Held.take_bind_enter (n : Nat) (u : Usage) (h : Held) :
    Held.take (n + 1) (Held.bind u h.enter) = Held.bind u (Held.take n h).enter := by
  simp [Held.take, Held.bind, Held.enter, List.map_take]

private theorem substAt_app {d : Nat} {w : Elab} (function argument : Elab) (passing via) :
    ∃ via', (Expr.app function argument passing via).substAt d w =
      .app (function.substAt d w) (argument.substAt d w) passing via' := by
  cases via <;> exact ⟨_, by simp only [Expr.substAt]; rfl⟩

private theorem substAtBranches_eq (branches : List (Pattern × Elab)) (d : Nat) (w : Elab) :
    Expr.substAtBranches branches d w =
      branches.map (fun b => (b.1, b.2.substAt (d + b.1.binders) w)) := by
  induction branches with
  | nil => rfl
  | cons b rest ih =>
      obtain ⟨p, body⟩ := b
      simp [Expr.substAtBranches, ih]

private theorem spine_substAt {expr w : Elab} {d : Nat} {op : PrimOp}
    (head : expr.spine.1 = .primOp op) :
    (expr.substAt d w).spine = (.primOp op, expr.spine.2.map (·.substAt d w)) := by
  induction expr using Expr.induction with
  | app f a p v ihf _ _ =>
      obtain ⟨v', eq⟩ := substAt_app (d := d) (w := w) f a p v
      rw [eq]
      show (_, _ ++ [_]) = _
      rw [ihf head]
      show _ = (Expr.primOp op, (f.spine.2 ++ [a]).map _)
      simp
  | primOp o => cases head; rfl
  | _ => cases head

private theorem waiting_substAt {function w : Elab} {d : Nat} (waiting : function.Waiting) :
    (function.substAt d w).Waiting := by
  obtain ⟨op, operands, arity, spine, ha, lt⟩ := waiting
  refine ⟨op, operands.map (·.substAt d w), arity, ?_, ha, by simpa using lt⟩
  rw [spine_substAt (by rw [spine]), spine]

private theorem waiting_effect {sig : Signature} {function : Elab} (waiting : function.Waiting)
    (typing : RuntimeTyping sig k ctx eff function (.arrow d m effect r)) :
    effect = .pure ∨ sig.HasDb := by
  obtain ⟨op, operands, arity, spine, ha, lt⟩ := waiting
  obtain ⟨headTy, domains, h1, h2, h3⟩ := spine_typing typing
  rw [spine] at h1 h3
  cases h1 with
  | primOp found inst =>
      cases op with
      | db op => exact .inr (dbOp_scheme_hasDb found)
      | intAdd | intSub | intLt | charLt =>
          cases ha
          have : operands = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this
          cases h3
          have head := h2.nil_inv
          obtain ⟨args, effects, modes, _, _, _, _, _, _, eq⟩ := inst
          rw [head] at eq
          simp only [PrimOp.scheme] at found
          first
            | (split at found
               · cases found; cases eq; exact .inl rfl
               · cases found)
            | (cases found; cases eq; exact .inl rfl)

private theorem callOk_substAt {sig : Signature} {function w : Elab} {inner : Ctx Empty} {T : SemTy}
    (notAffine : ¬ T.Affine sig) {held : Held}
    (typing : RuntimeTyping sig k (inner ++ [.mono T]) eff function (.arrow d m effect r))
    (ok : CallOk sig cur k (inner ++ [.mono T]) locals eff held function effect) :
    CallOk sig cur k inner locals eff (held.take inner.length)
      (function.substAt inner.length w) effect := by
  have look : ∀ {index : Nat} {v : SemTy}, sig.HasDb →
      (inner ++ [.mono T])[index]? = some (.mono (Ty.db v)) →
      inner[index]? = some (.mono (Ty.db v)) ∧ index < inner.length := by
    intro index v hasDb h
    have lt : index < inner.length := by
      have := (List.getElem?_eq_some_iff.mp h).1
      rw [List.length_append, List.length_singleton] at this
      rcases Nat.lt_succ_iff_lt_or_eq.mp this with h' | h'
      · exact h'
      · subst h'
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at h
        simp only [List.getElem?_cons_zero, Option.some.injEq, Scheme.mono, Scheme.mk.injEq,
          true_and] at h
        exact absurd (h ▸ hasDb.affine _) notAffine
    rw [List.getElem?_append_left lt] at h
    exact ⟨h, lt⟩
  rcases ok with ⟨waiting, read⟩ | reads
  · refine .inl ⟨waiting_substAt waiting, ?_⟩
    rcases waiting_effect waiting typing with h | hasDb
    · subst h; exact .pure
    cases read with
    | pure => exact .pure
    | caller => exact .caller
    | var h => exact .var (look hasDb h).1
    | db h => exact .db h
  · refine .inr ?_
    cases reads with
    | pure => exact .pure
    | caller => exact .caller
    | var hasDb local' h use live =>
        obtain ⟨h', lt⟩ := look hasDb h
        refine .var hasDb local' h' ?_ live
        show (held.usages.take inner.length)[_]? = _
        rw [List.getElem?_take_of_lt lt]; exact use
    | live h lt => exact .live h lt

/-- `Owned.subst_free`, for a closed term that is not a value: one that is owned
from any state to the same state. -/
private theorem subst_closed {sig : Signature} {expr : Elab}
    (owned : Owned sig cur k ctx locals eff before expr ty after) :
    ∀ (inner : Ctx Empty) (T : SemTy) (w : Elab), ctx = inner ++ [.mono T] →
      before.usages.length = inner.length + 1 → ¬ T.Affine sig →
      (∀ k', k ≤ k' → ∀ state, Owned sig cur k' [] 0 .pure ⟨[], state⟩ w T ⟨[], state⟩) →
      Owned sig cur k inner locals eff (before.take inner.length) (expr.substAt inner.length w) ty
        (after.take inner.length) := by
  induction owned with
  | lit => intros; exact .lit
  | primOp found inst => intros; exact .primOp found inst
  | ctor found inst => intros; exact .ctor found inst
  | entity found lt => intros; exact .entity found lt
  | db hasDb live lt => intros; exact .db hasDb live lt
  | @varFree ctx scheme k locals eff held ty index get inst notAffine' use =>
      intro inner T w hctx len notAffine closed
      subst hctx
      have lt := (List.getElem?_eq_some_iff.mp get).1
      rw [List.length_append, List.length_singleton] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h | h
      · rw [show (Expr.var index : Elab).substAt inner.length w = .var index by
          simp [Expr.substAt, h]]
        rw [List.getElem?_append_left h] at get
        refine .varFree get inst notAffine' ?_
        show (held.usages.take _)[index]? = _
        rw [List.getElem?_take_of_lt h]; exact use
      · subst h
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at get
        cases get
        obtain rfl := Scheme.instanceIn_mono.mp inst
        rw [show (Expr.var inner.length : Elab).substAt inner.length w = w.shift 0 inner.length by
          simp [Expr.substAt]]
        exact (closed k (le_refl _) held.db).extend inner locals eff _ inner.length
  | @varConsume ctx scheme k locals eff held ty index get inst affine use =>
      intro inner T w hctx len notAffine closed
      subst hctx
      have lt := (List.getElem?_eq_some_iff.mp get).1
      rw [List.length_append, List.length_singleton] at lt
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h | h
      · rw [show (Expr.var index : Elab).substAt inner.length w = .var index by
          simp [Expr.substAt, h]]
        rw [List.getElem?_append_left h] at get
        have after' : (Held.take inner.length
            ⟨held.usages.set index (.affine (.owned true)), held.db⟩) =
            ⟨(held.take inner.length).usages.set index (.affine (.owned true)),
              (held.take inner.length).db⟩ := by
          simp [Held.take, List.take_set]
        rw [after']
        refine .varConsume get inst affine ?_
        show (held.usages.take _)[index]? = _
        rw [List.getElem?_take_of_lt h]; exact use
      · subst h
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at get
        cases get
        obtain rfl := Scheme.instanceIn_mono.mp inst
        exact absurd affine notAffine
  | lambda wf ok effWf modeWf kind body ih =>
      intro inner T w hctx len notAffine closed
      subst hctx
      have := ih (.mono _ :: inner) T w rfl (by simp [Held.bind, Held.enter, len]) notAffine
        closed
      simp only [List.length_cons, Held.take_bind_enter] at this
      exact .lambda wf ok effWf modeWf kind this
  | app hf ha mode call ihf iha =>
      intro inner T w hctx len notAffine closed
      subst hctx
      have len' := hf.le.1.length_eq ▸ len
      obtain ⟨v', eq⟩ := substAt_app (d := inner.length) (w := w) _ _ _ _
      rw [eq]
      exact .app (ihf inner T w rfl len notAffine closed) (iha inner T w rfl len' notAffine closed)
        mode (callOk_substAt notAffine hf.runtimeTyping call)
  | @appLend k ctx locals eff before function version effect resultTy middle argument after
      passing via hf hasDb lends call le ihf =>
      intro inner T w hctx len notAffine closed
      subst hctx
      obtain ⟨v', eq⟩ := substAt_app (d := inner.length) (w := w) function argument passing via
      rw [eq]
      refine .appLend (middle := middle.take inner.length) (ihf inner T w rfl len notAffine closed)
        hasDb ?_ (callOk_substAt notAffine hf.runtimeTyping call)
        ⟨List.forall₂_take _ le.1, le.2⟩
      cases lends with
      | var get use live outer =>
          rename_i index
          have h : index < inner.length := by
            have lt := (List.getElem?_eq_some_iff.mp get).1
            rw [List.length_append, List.length_singleton] at lt
            rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h | h
            · exact h
            · subst h
              rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at get
              simp only [List.getElem?_cons_zero, Option.some.injEq, Scheme.mono, Scheme.mk.injEq,
                true_and] at get
              exact absurd (get ▸ hasDb.affine _) notAffine
          rw [show (Expr.var index : Elab).substAt inner.length w = .var index by
            simp [Expr.substAt, h]]
          rw [List.getElem?_append_left h] at get
          refine .var get ?_ live outer
          show (middle.usages.take _)[index]? = _
          rw [List.getElem?_take_of_lt h]; exact use
      | live h lt => exact .live h lt
      | inside h lt reads => exact .inside h lt reads
  | @appWaiting scheme op tag k ctx eff effect locals held passing via resultTy found inst
      waiting lt read =>
      intro inner T w hctx len notAffine closed
      subst hctx
      have hasDb : sig.HasDb := by
        cases op with
        | db op => exact dbOp_scheme_hasDb found
        | intAdd | intSub =>
            obtain ⟨_, _, _, _, _, _, _, _, _, eq⟩ := inst
            cases found; cases eq
        | intLt | charLt =>
            obtain ⟨_, _, _, _, _, _, _, _, _, eq⟩ := inst
            simp only [PrimOp.scheme] at found
            split at found
            · cases found; cases eq
            · cases found
      obtain ⟨v', eq⟩ := substAt_app (d := inner.length) (w := w) (.primOp op)
        (.versioned (.db tag)) passing via
      rw [eq, show (Expr.primOp op : Elab).substAt inner.length w = .primOp op by
        simp only [Expr.substAt], show (Expr.versioned (.db tag) : Elab).substAt inner.length w =
        .versioned (.db tag) by simp only [Expr.substAt]]
      refine .appWaiting found inst waiting lt ?_
      cases read with
      | pure => exact .pure
      | caller => exact .caller
      | db h => exact .db h
      | var h =>
          rename_i index
          refine .var (index := index) ?_
          have := (List.getElem?_eq_some_iff.mp h).1
          rw [List.length_append, List.length_singleton] at this
          rcases Nat.lt_succ_iff_lt_or_eq.mp this with h' | h'
          · rwa [List.getElem?_append_left h'] at h
          · subst h'
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at h
            simp only [List.getElem?_cons_zero, Option.some.injEq, Scheme.mono, Scheme.mk.injEq,
              true_and] at h
            exact absurd (h ▸ hasDb.affine _) notAffine
  | @appAt k ctx locals eff before function version level effect resultTy middle argument after
      passing via hf hasDb passes call ihf =>
      intro inner T w hctx len notAffine closed
      subst hctx
      obtain ⟨v', eq⟩ := substAt_app (d := inner.length) (w := w) function argument passing via
      rw [eq]
      refine .appAt (middle := middle.take inner.length) (ihf inner T w rfl len notAffine closed)
        hasDb ?_ (callOk_substAt notAffine hf.runtimeTyping call)
      cases passes with
      | var get local' use pass =>
          rename_i usage passed index
          have h : index < inner.length := by
            have lt := (List.getElem?_eq_some_iff.mp get).1
            rw [List.length_append, List.length_singleton] at lt
            rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h | h
            · exact h
            · subst h
              rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at get
              simp only [List.getElem?_cons_zero, Option.some.injEq, Scheme.mono, Scheme.mk.injEq,
                true_and] at get
              exact absurd (get ▸ hasDb.affine _) notAffine
          rw [show (Expr.var index : Elab).substAt inner.length w = .var index by
            simp [Expr.substAt, h]]
          rw [List.getElem?_append_left h] at get
          have after' : (Held.take inner.length ⟨middle.usages.set index passed, middle.db⟩) =
              ⟨(middle.take inner.length).usages.set index passed,
                (middle.take inner.length).db⟩ := by
            simp [Held.take, List.take_set]
          rw [after']
          refine .var get local' ?_ pass
          show (middle.usages.take _)[index]? = _
          rw [List.getElem?_take_of_lt h]; exact use
      | live h lt => exact .live h lt
  | @letIn k ctx locals eff before rhs middle scheme body bodyTy ann after bound wf hrhs hbody
      ihr ihb =>
      intro inner T w hctx len notAffine closed
      subst hctx
      have middleLen : middle.usages.length = inner.length + 1 := by
        obtain ⟨t, inst⟩ := Scheme.InstanceIn.exists sig k scheme
        rw [← (hrhs k (le_refl _) t inst).le.1.length_eq]; exact len
      have body' := ihb (scheme :: inner) T w rfl (by simp [Held.bind, middleLen]) notAffine closed
      refine .letIn (middle := middle.take inner.length) (bound := bound) wf
        (fun k' h t inst => ihr k' h t inst inner T w rfl len notAffine
          (fun k'' h' => closed k'' (le_trans h h'))) ?_
      simpa [Held.take, Held.bind] using body'
  | @fix k selfTy ctx body bodyAfter locals eff held ann wf ok notAffine' hbody ih =>
      intro inner T w hctx len notAffine closed
      subst hctx
      have := ih (.mono selfTy :: inner) T w rfl (by simp [Held.bind, Held.enter, len]) notAffine
        closed
      simp only [List.length_cons, Held.take_bind_enter] at this
      exact .fix wf ok notAffine' this
  | @«match» k ctx locals eff before scrutinee type args middle decl branches resultTy after
      branchAfter hs found len' notAffine' ne pats binders hbranches drops ihs ihb =>
      intro inner T w hctx len notAffine closed
      subst hctx
      have middleLen : middle.usages.length = inner.length + 1 := hs.le.1.length_eq ▸ len
      rw [show (Expr.match scrutinee branches).substAt inner.length w =
        .match (scrutinee.substAt inner.length w) (Expr.substAtBranches branches inner.length w)
        by simp only [Expr.substAt], substAtBranches_eq]
      have keys : (branches.map (fun b => (b.1, b.2.substAt (inner.length + b.1.binders) w))).map
          (·.1) = branches.map (·.1) := by
        rw [List.map_map]; rfl
      have look : ∀ (i : Nat) pattern body, (branches.map
            (fun b => (b.1, b.2.substAt (inner.length + b.1.binders) w)))[i]? =
              some (pattern, body) →
          ∃ old, branches[i]? = some (pattern, old) ∧
            body = old.substAt (inner.length + pattern.binders) w := by
        intro i pattern body h
        rw [List.getElem?_map] at h
        obtain ⟨⟨p, old⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
        cases h2
        exact ⟨old, h1, rfl⟩
      refine .match (middle := middle.take inner.length)
        (branchAfter := fun i => (branchAfter i).take
          (((branches[i]?).map (·.1.binders)).getD 0 + inner.length))
        (ihs inner T w rfl len notAffine closed) found len' notAffine'
        (by simpa using ne) (by rwa [keys]) (by rwa [keys]) ?_ ?_
      · intro i pattern body ctor get getCtor k' h hidden hl ok
        obtain ⟨old, get', rfl⟩ := look i pattern body get
        have bind := binders pattern (List.mem_map.mpr ⟨_, List.mem_of_getElem? get', rfl⟩) ctor
          getCtor
        have usagesLen : (ctor.fieldUsages sig).length = ctor.fields.length := by
          simp [CtorDecl.fieldUsages]
        have ctxLen : (ctor.fieldCtx args hidden ++ inner).length =
            ctor.fields.length + inner.length := by
          simp [CtorDecl.fieldCtx]
        have := ihb i pattern old ctor get' getCtor k' h hidden hl ok
          (ctor.fieldCtx args hidden ++ inner) T w (by simp)
          (by simp only [Held.bindAll, List.length_append, usagesLen, ctxLen, middleLen]; omega)
          notAffine (fun k'' h' => closed k'' (le_trans h h'))
        rw [ctxLen] at this
        have e : (middle.bindAll (ctor.fieldUsages sig)).take (ctor.fields.length + inner.length) =
            (middle.take inner.length).bindAll (ctor.fieldUsages sig) := by
          simp [Held.take, Held.bindAll, List.take_append, usagesLen,
            List.take_of_length_le (show (ctor.fieldUsages sig).length ≤
              ctor.fields.length + inner.length by omega)]
        rw [e] at this
        rw [show inner.length + pattern.binders = ctor.fields.length + inner.length by omega]
        simpa [get', bind] using this
      · intro i pattern body ctor get getCtor
        obtain ⟨old, get', rfl⟩ := look i pattern body get
        have bind := binders pattern (List.mem_map.mpr ⟨_, List.mem_of_getElem? get', rfl⟩) ctor
          getCtor
        have le := drops i pattern old ctor get' getCtor
        refine ⟨?_, le.2⟩
        show List.Forall₂ Usage.Le
          (((branchAfter i).usages.take _).drop ctor.fields.length) (after.usages.take _)
        rw [List.drop_take]
        simp only [get', Option.map_some, Option.getD_some, bind, Nat.add_sub_cancel_left]
        exact List.forall₂_take _ le.1

/-! ### The rows a term holds -/

private def RowsIn (store : DbStore SemTy) (expr : Elab) : Prop :=
  ∀ entity row, (entity, row) ∈ expr.entityRows → row < store.count entity

private theorem mem_entityRowsBranches {branches : List (Pattern × Elab)} {p : DeclId × RowId} :
    p ∈ Expr.entityRowsBranches branches ↔ ∃ b ∈ branches, p ∈ b.2.entityRows := by
  induction branches with
  | nil => simp [Expr.entityRowsBranches]
  | cons b rest ih =>
      obtain ⟨q, body⟩ := b
      simp [Expr.entityRowsBranches, ih]

private theorem entityRows_app (f a : Elab) (passing via) :
    (Expr.app f a passing via).entityRows = f.entityRows ++ a.entityRows := by
  simp only [Expr.entityRows]

private theorem retag_rows (tag : VersionTag) (expr : Elab) :
    (expr.retag tag).entityRows = expr.entityRows := by
  induction expr using Expr.induction with
  | app f a p v ihf iha _ =>
      obtain ⟨v', eq⟩ := retag_app (tag := tag) f a p v
      rw [eq, entityRows_app, entityRows_app, ihf, iha]
  | «match» s bs ihs ihb =>
      have : ∀ l : List (Pattern × Elab), (∀ b ∈ l, (b.2.retag tag).entityRows = b.2.entityRows) →
          Expr.entityRowsBranches (Expr.retagBranches tag l) = Expr.entityRowsBranches l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons b rest ih =>
            intro h
            obtain ⟨q, body⟩ := b
            simp only [Expr.retagBranches, Expr.entityRowsBranches]
            rw [h _ List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
      simp only [Expr.retag, Expr.entityRows, ihs, this bs ihb]
  | versioned v => cases v <;> simp [Expr.retag, Expr.entityRows]
  | _ => simp [Expr.retag, Expr.entityRows, *]

private theorem shift_rows (expr : Elab) (cutoff amount : Nat) :
    (expr.shift cutoff amount).entityRows = expr.entityRows := by
  induction expr using Expr.induction generalizing cutoff with
  | app f a p v ihf iha _ =>
      cases v <;> simp only [Expr.shift, Expr.entityRows, ihf, iha]
  | «match» s bs ihs ihb =>
      have : ∀ l : List (Pattern × Elab),
          (∀ b ∈ l, ∀ c, (b.2.shift c amount).entityRows = b.2.entityRows) →
          Expr.entityRowsBranches (Expr.shiftBranches cutoff amount l) =
            Expr.entityRowsBranches l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons b rest ih =>
            intro h
            obtain ⟨q, body⟩ := b
            simp only [Expr.shiftBranches, Expr.entityRowsBranches]
            rw [h _ List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
      simp only [Expr.shift, Expr.entityRows, ihs, this bs ihb]
  | _ => simp [Expr.shift, Expr.entityRows, *]

private theorem substAt_rows {expr w : Elab} {d : Nat} {p : DeclId × RowId}
    (mem : p ∈ (expr.substAt d w).entityRows) : p ∈ expr.entityRows ∨ p ∈ w.entityRows := by
  induction expr using Expr.induction generalizing d with
  | var index =>
      simp only [Expr.substAt] at mem
      split at mem
      · simp [Expr.entityRows] at mem
      · split at mem
        · rw [shift_rows] at mem; exact .inr mem
        · simp [Expr.entityRows] at mem
  | app f a q v ihf iha _ =>
      obtain ⟨v', eq⟩ := substAt_app (d := d) (w := w) f a q v
      rw [eq, entityRows_app, List.mem_append] at mem
      rw [entityRows_app, List.mem_append]
      rcases mem with h | h
      · exact (ihf h).imp_left .inl
      · exact (iha h).imp_left .inr
  | lambda _ _ _ ih =>
      simp only [Expr.substAt, Expr.entityRows] at mem ⊢
      exact ih mem
  | fix _ _ ih =>
      simp only [Expr.substAt, Expr.entityRows] at mem ⊢
      exact ih mem
  | letIn _ _ _ ihr ihb =>
      simp only [Expr.substAt, Expr.entityRows, List.mem_append] at mem ⊢
      rcases mem with h | h
      · exact (ihr h).imp_left .inl
      · exact (ihb h).imp_left .inr
  | «match» s bs ihs ihb =>
      simp only [Expr.substAt, Expr.entityRows, substAtBranches_eq, List.mem_append,
        mem_entityRowsBranches] at mem ⊢
      rcases mem with h | ⟨b, hb, h⟩
      · exact (ihs h).imp_left .inl
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        rcases ihb c hc h with h | h
        · exact .inl (.inr ⟨c, hc, h⟩)
        · exact .inr h
  | _ =>
      simp only [Expr.substAt] at mem
      exact .inl mem

private theorem substMany_rows {fields : List Elab} {body : Elab} {p : DeclId × RowId}
    (mem : p ∈ (body.substMany fields).entityRows) :
    p ∈ body.entityRows ∨ ∃ f ∈ fields, p ∈ f.entityRows := by
  induction fields generalizing body with
  | nil => exact .inl mem
  | cons f rest ih =>
      rcases ih mem with h | ⟨g, hg, h⟩
      · rcases substAt_rows h with h | h
        · exact .inl h
        · exact .inr ⟨f, List.mem_cons_self, h⟩
      · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h⟩

private theorem spine_rows {expr : Elab} {p : DeclId × RowId} :
    ∀ a ∈ expr.spine.2, p ∈ a.entityRows → p ∈ expr.entityRows := by
  induction expr using Expr.induction with
  | app f a q v ihf _ _ =>
      intro x hx h
      rw [entityRows_app, List.mem_append]
      change x ∈ f.spine.2 ++ [a] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact .inl (ihf x hx h)
      · rw [List.mem_singleton] at hx; subst hx; exact .inr h
  | _ => intro x hx; cases hx

private theorem foldRows_succ' (entity : DeclId) (tag : VersionTag) (n : Nat) (f init : Elab) :
    Eval.foldRows entity tag (n + 1) f init =
      .call (.call f (.versioned (.entity entity n tag))) (Eval.foldRows entity tag n f init) := by
  simp [Eval.foldRows, List.range_succ, List.foldl_append]

private theorem foldRows_rows {entity : DeclId} {tag : VersionTag} {n : Nat} {f init : Elab}
    {p : DeclId × RowId} (mem : p ∈ (Eval.foldRows entity tag n f init).entityRows) :
    p ∈ f.entityRows ∨ p ∈ init.entityRows ∨ (p.1 = entity ∧ p.2 < n) := by
  induction n with
  | zero => exact .inr (.inl (by simpa [Eval.foldRows] using mem))
  | succ n ih =>
      rw [foldRows_succ'] at mem
      simp only [Expr.entityRows, List.mem_append, List.mem_singleton] at mem
      rcases mem with (h | h) | h
      · exact .inl h
      · subst h; exact .inr (.inr ⟨rfl, Nat.lt_succ_self _⟩)
      · exact (ih h).imp_right (Or.imp_right fun h => ⟨h.1, Nat.lt_succ_of_lt h.2⟩)

/-! ### Reading the store -/

private theorem column_value {sig : Signature} {store : DbStore SemTy} (wf : store.WF sig)
    {entity : DeclId} {row : RowId} {column : ColumnIndex} {value : Elab}
    (found : store.column? entity row column = some value) {decl : EntityDecl}
    (declared : sig.entity? entity = some decl) :
    ∃ c, decl.columns[column]? = some c ∧ store.ColumnValue sig c value := by
  unfold DbStore.column? at found
  cases hrows : store.rows[entity]? with
  | none => simp [hrows] at found
  | some rows =>
      cases hrow : rows[row]? with
      | none => simp [hrows, hrow] at found
      | some items =>
          simp [hrows, hrow] at found
          have mem := List.mem_of_getElem? hrow
          obtain ⟨d, hd, all⟩ := wf entity rows hrows (fun h => by simp [h] at mem)
          rw [declared] at hd; cases hd
          have h := all items mem
          obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp found
          have lt' : column < decl.columns.length := h.length_eq ▸ lt
          exact ⟨_, List.getElem?_eq_getElem lt',
            by simpa using h.get lt' lt⟩

/-! ## Configurations -/

/-- What holds all along a run, at rigid depth `k`: one level per version so
far, and nothing else. -/
structure Config (sig : Signature) (k : Nat) (ty : SemTy) (store : DbStore SemTy)
    (expr : Elab) : Prop where
  storeWF : store.WF sig
  /-- The next version is the next rigid level. -/
  fresh : store.fresh = k
  current : store.current < k
  /-- The program's links are to rows that exist. -/
  rows : ∀ entity row, (entity, row) ∈ expr.entityRows → row < store.count entity
  exhaustive : Exhaustive sig expr
  owned : ∃ state after, Owned sig store.current k [] 0 .pure ⟨[], state⟩ expr ty after

/-! ### Applying drafts -/

private theorem columnValue_mono {sig : Signature} {store store' : DbStore SemTy} {c : SemTy}
    {value : Elab} (h : store.ColumnValue sig c value)
    (count : ∀ e, store.count e ≤ store'.count e) : store'.ColumnValue sig c value :=
  ⟨h.isData, fun e r m => Nat.lt_of_lt_of_le (h.links e r m) (count e), h.typed⟩

private theorem count_set (store : DbStore SemTy) (entity : DeclId) (row : RowId)
    (column : ColumnIndex) (value : Elab) (e : DeclId) :
    (store.set entity row column value).count e = store.count e := by
  unfold DbStore.count DbStore.set
  simp only [List.getElem?_modify]
  cases store.rows[e]? with
  | none => rfl
  | some rows =>
      simp only [Option.map_some, Option.getD_some]
      split <;> simp [*]

private theorem forall₂_set_right {R : α → β → Prop} {xs : List α} {ys : List β} {i : Nat}
    {x : α} {y : β} (h : List.Forall₂ R xs ys) (at_ : xs[i]? = some x) (new : R x y) :
    List.Forall₂ R xs (ys.set i y) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons head rest ih =>
      cases i with
      | zero => cases at_; exact .cons new rest
      | succ i => exact .cons head (ih (by simpa using at_))

private theorem wf_set {sig : Signature} {store : DbStore SemTy} (wf : store.WF sig)
    {entity : DeclId} {row : RowId} {column : ColumnIndex} {value : Elab} {decl : EntityDecl}
    (declared : sig.entity? entity = some decl) {c : SemTy} (at_ : decl.columns[column]? = some c)
    (typed : store.ColumnValue sig c value) : (store.set entity row column value).WF sig := by
  intro e rows found ne
  have count : ∀ e, store.count e ≤ (store.set entity row column value).count e :=
    fun e => le_of_eq (count_set _ _ _ _ _ _).symm
  simp only [DbStore.set, List.getElem?_modify] at found
  obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp found
  have neOld : old ≠ [] := by
    intro h; subst h; simp at ne
  obtain ⟨d, hd, all⟩ := wf e old hold neOld
  refine ⟨d, hd, fun items mem => ?_⟩
  have mono : ∀ items ∈ old, List.Forall₂
      ((store.set entity row column value).ColumnValue sig) d.columns items := fun items h =>
    (all items h).imp fun _ _ h => columnValue_mono h count
  split at mem
  · rename_i eq
    subst eq
    obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
    rw [List.getElem?_modify] at hi
    obtain ⟨before, hb, rfl⟩ := Option.map_eq_some_iff.mp hi
    have memBefore := List.mem_of_getElem? hb
    split
    · rw [declared] at hd; cases hd
      exact forall₂_set_right (mono _ memBefore) at_ (columnValue_mono typed count)
    · exact mono _ memBefore
  · exact mono _ mem

private theorem insert_rows (store : DbStore SemTy) (entity : DeclId) (values : List Elab) :
    ∃ padded : List (List (List Elab)), entity < padded.length ∧
      (∀ e : Nat, ((padded[e]?).getD []) = ((store.rows[e]?).getD [])) ∧
      (store.insert entity values).rows = padded.modify entity (· ++ [values]) := by
  refine ⟨if entity < store.rows.length then store.rows
    else store.rows ++ List.replicate (entity + 1 - store.rows.length) [], ?_, ?_, rfl⟩
  · split
    · assumption
    · rw [List.length_append, List.length_replicate]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self entity)
        (by rw [Nat.add_comm]; exact Nat.sub_le_iff_le_add.mp (le_refl _))
  · intro e
    split
    · rfl
    · by_cases h : e < store.rows.length
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_append_right (Nat.le_of_not_lt h),
          List.getElem?_eq_none (Nat.le_of_not_lt h), List.getElem?_replicate]
        split <;> rfl

private theorem count_getD (store : DbStore SemTy) (e : DeclId) :
    store.count e = ((store.rows[e]?).getD []).length := by
  unfold DbStore.count
  cases (store.rows[e]?) <;> rfl

private theorem count_insert (store : DbStore SemTy) (entity : DeclId) (values : List Elab)
    (e : DeclId) : store.count e ≤ (store.insert entity values).count e := by
  obtain ⟨padded, lt, same, rows⟩ := insert_rows store entity values
  rw [count_getD, count_getD, rows, ← same e, List.getElem?_modify]
  cases padded[e]? with
  | none => simp
  | some r =>
      simp only [Option.map_some, Option.getD_some]
      split <;> simp

private theorem wf_insert {sig : Signature} {store : DbStore SemTy} (wf : store.WF sig)
    {entity : DeclId} {values : List Elab} {decl : EntityDecl}
    (declared : sig.entity? entity = some decl)
    (typed : List.Forall₂ (store.ColumnValue sig) decl.columns values) :
    (store.insert entity values).WF sig := by
  have count := count_insert store entity values
  have mono : ∀ {cs : List SemTy} {items : List Elab},
      List.Forall₂ (store.ColumnValue sig) cs items →
      List.Forall₂ ((store.insert entity values).ColumnValue sig) cs items :=
    fun h => h.imp fun _ _ h => columnValue_mono h count
  have old : ∀ e, ((store.rows[e]?).getD []) ≠ [] → ∃ d, sig.entity? e = some d ∧
      ∀ items ∈ (store.rows[e]?).getD [], List.Forall₂ (store.ColumnValue sig) d.columns items := by
    intro e ne
    cases h : store.rows[e]? with
    | none => simp [h] at ne
    | some r => exact wf e r h (by simpa [h] using ne)
  intro e rows found ne
  obtain ⟨padded, lt, same, eq⟩ := insert_rows store entity values
  rw [eq, List.getElem?_modify] at found
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp found
  have rOld : r = (store.rows[e]?).getD [] := by rw [← same e, hr]; rfl
  split
  · rename_i h
    subst h
    refine ⟨decl, declared, fun items mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · rw [rOld] at mem
      obtain ⟨d, hd, all⟩ := old entity (List.ne_nil_of_mem mem)
      rw [declared] at hd; cases hd
      exact mono (all items mem)
    · rw [List.mem_singleton] at mem; subst mem
      exact mono typed
  · rename_i h
    rw [if_neg h] at ne
    obtain ⟨d, hd, all⟩ := old e (rOld ▸ ne)
    exact ⟨d, hd, fun items mem => mono (all items (rOld ▸ mem))⟩

private theorem spine_two {expr : Elab} {head a b : Elab} (spine : expr.spine = (head, [a, b]))
    (atom : head.spine = (head, [])) :
    ∃ p v p' v', expr = .app (.app head a p v) b p' v' := by
  cases expr with
  | app f b' p' v' =>
      have h : (f.spine.1, f.spine.2 ++ [b']) = (head, [a] ++ [b]) := spine
      obtain ⟨h1, hargs⟩ := Prod.mk.injEq .. ▸ h
      obtain ⟨hf, hb⟩ := List.append_inj' hargs rfl
      cases hb
      cases f with
      | app g a' p v =>
          have h1' : g.spine.1 = head := h1
          have hf' : g.spine.2 ++ [a'] = [] ++ [a] := hf
          obtain ⟨hg, ha⟩ := List.append_inj' hf' rfl
          cases ha
          cases g with
          | app g' x q w =>
              have : g'.spine.2 ++ [x] = [] := hg
              simp at this
          | _ => cases h1'; exact ⟨_, _, _, _, rfl⟩
      | _ => cases hf
  | _ => cases spine

private theorem sizeOf_app_left (f a : Elab) (p : SemMode) (v : Via (Expr SemTy)) :
    sizeOf f < sizeOf (Expr.app f a p v) := by
  simp only [Expr.app.sizeOf_spec]; omega

private theorem sizeOf_app_right (f a : Elab) (p : SemMode) (v : Via (Expr SemTy)) :
    sizeOf a < sizeOf (Expr.app f a p v) := by
  simp only [Expr.app.sizeOf_spec]; omega

private theorem entity_rows_in {sig : Signature} {store : DbStore SemTy} {expr : Elab}
    {entity : DeclId} (hasDb : sig.HasDb) (value : Eval.Value expr) (rows : RowsIn store expr)
    (found : (sig.entity? entity).isSome)
    (typing : RuntimeTyping sig k [] .pure expr (Ty.entity entity version)) :
    ∃ row tag, expr = .versioned (.entity entity row tag) ∧ version = .rigid tag ∧ tag < k ∧
      row < store.count entity := by
  obtain ⟨row, tag, rfl, h, lt⟩ := entity_form value found (fun _ _ => hasDb) typing
  exact ⟨row, tag, rfl, h, lt, rows _ _ (by simp [Expr.entityRows])⟩

private theorem stored_value {sig : Signature} {store : DbStore SemTy} {value : Elab} {c : SemTy}
    (hasDb : sig.HasDb) (isValue : Eval.Value value) (rows : RowsIn store value)
    (closed : c.Scoped 0 1 0 0) (storable : c.Storable sig)
    (typing : RuntimeTyping sig k [] .pure value (c.instantiate [.rigid tag] [] [])) :
    store.ColumnValue sig c value := by
  have good : Plainish sig value := .inr (.inl ⟨isValue, hasDb⟩)
  obtain ⟨data, re⟩ := plain_data good storable.1 storable.2 typing
  exact ⟨data, rows, fun k' tag' lt => re closed k' tag' lt⟩

private theorem applyDraft_form {sig : Signature} (hasDb : sig.HasDb) (n : Nat) :
    ∀ (draft : Elab), sizeOf draft = n → ∀ (store : DbStore SemTy), store.WF sig →
      Eval.Value draft → RowsIn store draft →
      RuntimeTyping sig k [] .pure draft (Ty.draft (.rigid tag)) →
      ∃ store', store.applyDraft draft = some store' ∧ store'.WF sig ∧
        store'.current = store.current ∧ store'.fresh = store.fresh ∧
        ∀ entity, store.count entity ≤ store'.count entity := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro draft size store wf value rows typing
    have shape : Ty.draft (.rigid tag : SemTy) = Ty.apps (.con 3) [.rigid tag] := rfl
    have head : ∃ op, draft.spine.1 = .primOp op ∧ op.arity = none := by
      rcases value_form value typing with ⟨l, _, h⟩ | ⟨d, m, e, c, h⟩ |
        ⟨ref, args, hidden, decl, ctor, _, hd, hc, h, _⟩ | ⟨e', row, tag', _, h, ent, _⟩ |
        ⟨tag', _, h, _⟩ | ⟨v, op, _, _, head, ha⟩
      · rw [shape] at h; cases l <;> exact absurd h Ty.apps_con_ne_prim
      · rw [shape] at h; exact absurd h Ty.apps_con_ne_arrow
      · rw [shape] at h
        obtain ⟨eq, _⟩ := Ty.apps_con_inj h
        rw [← eq] at hd
        rw [draft_noCtors hasDb hd] at hc
        simp at hc
      · simp only [Ty.entity, Ty.draft, Ty.app.injEq, Ty.con.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact (sig_of_entity ent hasDb.2.2).elim
      · simp [Ty.db, Ty.draft] at h
      · exact ⟨op, head, ha⟩
    obtain ⟨op, head, arity⟩ := head
    obtain ⟨headTy, domains, h1, h2, h3⟩ := spine_typing typing
    have values := value_args value
    have argRows : ∀ a ∈ draft.spine.2, RowsIn store a :=
      fun a ha e r m => rows e r (spine_rows a ha m)
    rw [head] at h1
    cases h1 with
    | primOp found inst =>
        obtain ⟨_, ds, rfl, kind⟩ := builder_scheme found arity
        obtain ⟨args, effects, modes, l1, l2, l3, _, _, _, rfl⟩ := inst
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp l1
        cases List.eq_nil_of_length_eq_zero l2
        cases List.eq_nil_of_length_eq_zero l3
        simp only [Scheme.inst, instantiate_arrows] at h2
        obtain ⟨d1, d2, d3⟩ := peel_arrows (by intro d m e c h; cases h) h2
        have full : domains = ds.map (·.instantiate [x] [] []) ∧ x = .rigid tag := by
          cases rest : (ds.map (·.instantiate [x] [] [])).drop domains.length with
          | cons d more => rw [rest] at d3; cases d3
          | nil =>
              rw [rest] at d3
              have len : domains.length = (ds.map (·.instantiate [x] [] [])).length :=
                Nat.le_antisymm d2 (by simpa using rest)
              rw [len, List.take_length] at d1
              refine ⟨d1, ?_⟩
              change Ty.app (.con 3) (.rigid tag) = Ty.app (.con 3) x at d3
              exact (Ty.app.injEq .. ▸ d3 : _ ∧ _).2.symm
        obtain ⟨rfl, rfl⟩ := full
        rw [List.forall₂_map_right_iff] at h3
        rcases kind with ⟨entity, column, columnTy, rfl, hcol, rfl⟩ |
          ⟨entity, decl, rfl, hent, rfl⟩ | ⟨rfl, rfl⟩
        · -- assign
          obtain ⟨target, newValue, spineArgs, ht, hv⟩ : ∃ a b, draft.spine.2 = [a, b] ∧
              RuntimeTyping sig k [] .pure a
                ((Ty.entity entity (.bvar 0)).instantiate [.rigid tag] [] []) ∧
              RuntimeTyping sig k [] .pure b (columnTy.instantiate [.rigid tag] [] []) := by
            cases e : draft.spine.2 with
            | nil => rw [e] at h3; cases h3
            | cons a rest =>
                rw [e] at h3
                cases h3 with
                | cons ha h3 =>
                    cases h3 with
                    | cons hb h3 => cases h3; exact ⟨_, _, rfl, ha, hb⟩
          rw [spineArgs] at values argRows
          have hdecl : ∃ decl, sig.entity? entity = some decl ∧
              decl.columns[column]? = some columnTy := by
            unfold Signature.column? at hcol
            cases hd : sig.entity? entity with
            | none => simp [hd] at hcol
            | some d => simp [hd] at hcol; exact ⟨d, rfl, hcol⟩
          obtain ⟨decl, hdecl, hcolumn⟩ := hdecl
          obtain ⟨row, tag', rfl, _, _, rowLt⟩ := entity_rows_in (entity := entity)
            (version := .rigid tag) hasDb (values target (by simp))
            (argRows target (by simp)) (by rw [hdecl]; rfl) ht
          obtain ⟨closed, storable, _⟩ :=
            (Signature.entity?_eq_some hdecl).2 columnTy (List.mem_of_getElem? hcolumn)
          have typed := stored_value hasDb (values newValue (by simp))
            (argRows newValue (by simp)) closed storable hv
          have isSome : (store.column? entity row column).isSome := by
            have countEq := count_getD store entity
            cases hrows : store.rows[entity]? with
            | none =>
                rw [countEq, hrows] at rowLt
                simp at rowLt
            | some table =>
                rw [hrows, Option.getD_some] at countEq
                have lt : row < table.length := countEq ▸ rowLt
                obtain ⟨d, hd, all⟩ := wf entity table hrows (fun h => by simp [h] at lt)
                rw [hdecl] at hd; cases hd
                have len := (all _ (List.getElem_mem lt)).length_eq
                have colLt : column < table[row].length :=
                  len ▸ (List.getElem?_eq_some_iff.mp hcolumn).1
                simp [DbStore.column?, hrows, lt, colLt]
          have full : draft.spine = (.primOp (.db (.assign entity column)),
              [.versioned (.entity entity row tag'), newValue]) := by
            rw [← head, ← spineArgs]
          obtain ⟨p, v, p', v', eq⟩ := spine_two full rfl
          refine ⟨store.set entity row column newValue, ?_, wf_set wf hdecl hcolumn typed, rfl,
            rfl, fun e => le_of_eq (count_set _ _ _ _ _ _).symm⟩
          rw [eq]
          simp [DbStore.applyDraft, isSome]
        · -- insert
          have typed : List.Forall₂ (store.ColumnValue sig) decl.columns draft.spine.2 := by
            have columns := (Signature.entity?_eq_some hent).2
            have : ∀ (xs : List Elab) (cs : List SemTy), (∀ a ∈ xs, a ∈ draft.spine.2) →
                (∀ c ∈ cs, c ∈ decl.columns) →
                List.Forall₂ (fun a c => RuntimeTyping sig k [] .pure a
                  (c.instantiate [.rigid tag] [] [])) xs cs →
                List.Forall₂ (store.ColumnValue sig) cs xs := by
              intro xs cs sub subc h
              induction h with
              | nil => exact .nil
              | cons hx _ ih =>
                  obtain ⟨closed, storable, _⟩ := columns _ (subc _ List.mem_cons_self)
                  exact .cons (stored_value hasDb (values _ (sub _ List.mem_cons_self))
                      (argRows _ (sub _ List.mem_cons_self)) closed storable hx)
                    (ih (fun a h => sub a (List.mem_cons_of_mem _ h))
                      (fun c h => subc c (List.mem_cons_of_mem _ h)))
            exact this _ _ (fun _ h => h) (fun _ h => h) h3
          refine ⟨store.insert entity draft.spine.2, ?_, wf_insert wf hent typed, rfl, rfl,
            count_insert _ _ _⟩
          have spine : draft.spine = (.primOp (.db (.insert entity)), draft.spine.2) := by
            rw [← head]
          unfold DbStore.applyDraft
          split
          · simp only [Expr.spine] at spine; cases spine
          · simp only [Expr.spine] at spine; cases spine
          · rw [spine]
        · -- andThen
          obtain ⟨first, second, spineArgs, hf, hs⟩ : ∃ a b, draft.spine.2 = [a, b] ∧
              RuntimeTyping sig k [] .pure a (Ty.draft (.rigid tag)) ∧
              RuntimeTyping sig k [] .pure b (Ty.draft (.rigid tag)) := by
            cases e : draft.spine.2 with
            | nil => rw [e] at h3; cases h3
            | cons a rest =>
                rw [e] at h3
                cases h3 with
                | cons ha h3 =>
                    cases h3 with
                    | cons hb h3 => cases h3; exact ⟨_, _, rfl, ha, hb⟩
          rw [spineArgs] at values argRows
          have full : draft.spine = (.primOp (.db .andThen), [first, second]) := by
            rw [← head, ← spineArgs]
          obtain ⟨p, v, p', v', eq⟩ := spine_two full rfl
          have s1 : sizeOf first < n := by
            rw [← size, eq]
            exact Nat.lt_trans (sizeOf_app_right _ _ _ _) (sizeOf_app_left _ _ _ _)
          have s2 : sizeOf second < n := by
            rw [← size, eq]; exact sizeOf_app_right _ _ _ _
          obtain ⟨store₁, a1, wf1, c1, f1, m1⟩ := ih _ s1 first rfl store wf
            (values first (by simp)) (argRows first (by simp)) hf
          obtain ⟨store₂, a2, wf2, c2, f2, m2⟩ := ih _ s2 second rfl store₁ wf1
            (values second (by simp))
            (fun e r m => Nat.lt_of_lt_of_le (argRows second (by simp) e r m) (m1 e)) hs
          refine ⟨store₂, ?_, wf2, c2.trans c1, f2.trans f1, fun e => (m1 e).trans (m2 e)⟩
          rw [eq]
          simp [DbStore.applyDraft, a1, a2]

/-! ### A step -/

/-- What a step does to an owned program: it keeps it, using no more up, or
it is a write, and the program is owned at the new version. -/
private def Outcome (sig : Signature) (store store' : DbStore SemTy) (k : Nat) (state : DbState)
    (ty : SemTy) (next : Elab) (after : Held) : Prop :=
  (store' = store ∧ ∃ after', Owned sig store.current k [] 0 .pure ⟨[], state⟩ next ty after' ∧
    after'.Le after) ∨
  (store'.current = store.fresh ∧ store'.fresh = store.fresh + 1 ∧ store'.WF sig ∧
    (∀ e, store.count e ≤ store'.count e) ∧ state = .live ∧ after = ⟨[], .used⟩ ∧
    ∀ k₁, k ≤ k₁ → store.fresh < k₁ →
      Owned sig store'.current k₁ [] 0 .pure ⟨[], .live⟩ next ty ⟨[], .used⟩)

private theorem Outcome.same {sig : Signature} {store : DbStore SemTy} {next : Elab}
    {after after' : Held}
    (owned : Owned sig store.current k [] 0 .pure ⟨[], state⟩ next ty after')
    (le : after'.Le after) : Outcome sig store store k state ty next after :=
  .inl ⟨rfl, after', owned, le⟩

private theorem free_of {sig : Signature} {expr : Elab} (value : Eval.Value expr)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty after)
    (notAffine : ¬ ty.Affine sig) : expr.holdsDb = false := by
  cases h : expr.holdsDb with
  | false => rfl
  | true => exact absurd (Owned.value_holds value h owned).2.2 notAffine

private theorem value_anywhere {sig : Signature} {expr : Elab} (value : Eval.Value expr)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty after)
    (notAffine : ¬ ty.Affine sig) (state' : DbState) :
    Owned sig cur k [] 0 .pure ⟨[], state'⟩ expr ty ⟨[], state'⟩ :=
  Owned.value_free value (free_of value owned notAffine) owned cur state'

private theorem waiting_step {store store' : DbStore SemTy} {expr next : Elab}
    (step : Eval.Step store expr store' next) (waiting : expr.Waiting) : next.Waiting := by
  obtain ⟨op, operands, arity, spine, ha, lt⟩ := waiting
  suffices h : ∀ op arity operands, expr.spine = (.primOp op, operands) → op.arity = some arity →
      operands.length < arity → ∃ operands', next.spine = (.primOp op, operands') ∧
        operands'.length = operands.length by
    obtain ⟨ops', h1, h2⟩ := h op arity operands spine ha (by omega)
    exact ⟨op, ops', arity, h1, ha, by omega⟩
  clear spine ha lt
  induction step with
  | appFunction _ ih =>
      intro op arity operands spine ha lt
      simp only [Expr.spine, Prod.mk.injEq] at spine ⊢
      obtain ⟨h1, rfl⟩ := spine
      rw [List.length_append] at lt
      obtain ⟨ops', e1, e2⟩ := ih op arity _ (by rw [← h1]) ha (Nat.lt_of_le_of_lt
        (Nat.le_add_right _ _) lt)
      rw [e1]
      exact ⟨_, ⟨rfl, rfl⟩, by simp [e2]⟩
  | appArgument _ _ _ =>
      intro op arity operands spine ha lt
      simp only [Expr.spine, Prod.mk.injEq] at spine ⊢
      obtain ⟨h1, rfl⟩ := spine
      exact ⟨_, ⟨h1, rfl⟩, by simp⟩
  | beta =>
      intro op arity operands spine ha lt
      cases spine
  | primOp h =>
      intro op arity operands spine ha lt
      have two : ∀ {o : PrimOp} {l r : PrimLit} {res : Elab}, o.eval l r = some res →
          o.arity = some 2 := by
        intro o l r res h
        cases o with
        | db _ => cases l <;> cases r <;> cases h
        | _ => rfl
      cases spine
      rw [two h] at ha
      cases ha
      exact absurd lt (by simp [Expr.spine])
  | field _ _ =>
      intro op arity operands spine ha lt
      cases spine
      exact absurd (ha.symm.trans rfl : some arity = some 1) (by
        intro h; cases h; exact absurd lt (by simp [Expr.spine]))
  | id =>
      intro op arity operands spine ha lt
      cases spine
      exact absurd (ha.symm.trans rfl : some arity = some 1) (by
        intro h; cases h; exact absurd lt (by simp [Expr.spine]))
  | fold _ _ _ =>
      intro op arity operands spine ha lt
      cases spine
      exact absurd (ha.symm.trans rfl : some arity = some 3) (by
        intro h; cases h; exact absurd lt (by simp [Expr.spine]))
  | persist _ _ _ =>
      intro op arity operands spine ha lt
      cases spine
      exact absurd (ha.symm.trans rfl : some arity = some 2) (by
        intro h; cases h; exact absurd lt (by simp [Expr.spine]))
  | matchScrutinee | matchCtor | letRhs | letValue | fixUnfold =>
      intro op arity operands spine ha lt
      cases spine

private theorem boolDecl_data {sig : Signature} (has : sig.HasBool) :
    sig.data? 0 = some boolDecl := by
  unfold Signature.data?
  rw [has]
  refine if_pos ⟨?_, ?_, ?_, ?_⟩
  · intro c hc f hf
    simp [boolDecl, CtorDecl.plain] at hc
    subst hc; cases hf
  all_goals
    intro
    try intro c hc
  all_goals
    simp_all [boolDecl, CtorDecl.plain]

private theorem owned_bool {sig : Signature} (has : sig.HasBool) (b : Bool) (held : Held) :
    Owned sig cur k [] 0 .pure held (Eval.boolValue b) Ty.bool held := by
  have found : sig.ctorScheme ⟨0, if b then 0 else 1⟩ =
      some (boolDecl.ctorScheme sig 0 (.plain [])) := by
    unfold Signature.ctorScheme
    rw [boolDecl_data has]
    cases b <;> rfl
  exact .ctor found (Scheme.instanceIn_mono.mpr rfl)

/-- A binary operator on two literals gives an owned value. -/
private theorem owned_eval {sig : Signature} {op : PrimOp} {left right : PrimLit} {result : Elab}
    (eval : op.eval left right = some result) {p v p' v'}
    (typing : RuntimeTyping sig k [] .pure
      (.app (.app (.primOp op) (.lit left) p v) (.lit right) p' v') ty) (held : Held) :
    Owned sig cur k [] 0 .pure held result ty held := by
  cases typing with
  | app hf hr _ =>
      cases hf with
      | app hop hl _ =>
          cases hop with
          | primOp found inst =>
              cases hl
              cases hr
              cases op with
              | db _ => cases left <;> cases right <;> cases eval
              | intAdd | intSub =>
                  cases found
                  cases left <;> cases right <;> cases eval
                  all_goals
                    cases Scheme.instanceIn_mono.mp inst
                    exact .lit
              | intLt | charLt =>
                  simp only [PrimOp.scheme] at found
                  split at found
                  · rename_i has
                    cases found
                    cases left <;> cases right <;> cases eval
                    all_goals
                      cases Scheme.instanceIn_mono.mp inst
                      exact owned_bool has _ _
                  · cases found

private theorem owned_foldRows {sig : Signature} {entity : DeclId} {f init : Elab} {r : SemTy}
    (found : (sig.entity? entity).isSome) (lt : cur < k) (notAffine : ¬ r.Affine sig)
    (hf : Owned sig cur k [] 0 .pure ⟨[], .live⟩ f
      (.arrow (Ty.entity entity (.rigid cur)) .borrow (.reads (.rigid cur))
        (.arrow r .borrow (.reads (.rigid cur)) r)) ⟨[], .live⟩)
    (hinit : Owned sig cur k [] 0 .pure ⟨[], .live⟩ init r ⟨[], .live⟩) (n : Nat) :
    Owned sig cur k [] 0 .pure ⟨[], .live⟩ (Eval.foldRows entity cur n f init) r
      ⟨[], .live⟩ := by
  induction n with
  | zero => simpa [Eval.foldRows] using hinit
  | succ n ih =>
      rw [foldRows_succ']
      refine .app (.app hf (.entity found lt) (.inr (not_affine_entity found))
        (.inr (.live rfl lt))) ih (.inr notAffine) (.inr (.live rfl lt))

/-- The body of a called function, ready to be substituted into. -/
private theorem beta_body {sig : Signature} {paramTy bodyTy : SemTy} {body : Elab} {u : Usage}
    {bodyEff : SemEff} {bodyAfter : Held}
    (owned : Owned sig cur k [.mono paramTy] 1 bodyEff ⟨[u], .inside⟩ body bodyTy bodyAfter)
    (state : DbState)
    (ready : bodyEff = .pure ∨ (bodyEff = .reads (.rigid cur) ∧ state = .live ∧ cur < k)) :
    ∃ u', Owned sig cur k [.mono paramTy] 1 .pure ⟨[u], state⟩ body bodyTy ⟨[u'], state⟩ := by
  obtain ⟨_, h⟩ := Owned.enter (ctx := [.mono paramTy]) owned state ready
  have len := h.le.1.length_eq
  obtain ⟨u', eq⟩ := List.length_eq_one_iff.mp len.symm
  rw [eq] at h
  exact ⟨u', h⟩

private theorem lambda_ready {sig : Signature} {param : Option SemTy} {mode : SemMode}
    {body : Elab} {held : Held} {bodyEff : SemEff}
    (ok : CallOk sig cur k [] 0 .pure held (.lambda param mode body) bodyEff) :
    bodyEff = .pure ∨ (bodyEff = .reads (.rigid cur) ∧ held.db = .live ∧ cur < k) := by
  rcases ok with ⟨⟨_, _, _, spine, _⟩, _⟩ | reads
  · cases spine
  · cases reads with
    | pure => exact .inl rfl
    | caller => exact .inl rfl
    | var _ lt => exact absurd lt (Nat.not_lt_zero _)
    | live h lt => exact .inr ⟨rfl, h, lt⟩

private theorem asState_le (u : Usage) : (u.asState .used).Le .used := by
  have : u.asState .used = .used ∨ u.asState .used = .live := by
    unfold Usage.asState
    split
    · rename_i h; cases h
    all_goals simp
  rcases this with h | h <;> rw [h]
  · exact .inl rfl
  · exact .inr ⟨rfl, rfl⟩

private theorem nil_le {a b : DbState} (le : a.Le b) : Held.Le ⟨[], a⟩ ⟨[], b⟩ := ⟨.nil, le⟩

private theorem lambda_inv {sig : Signature} {param : Option SemTy} {recorded : SemMode}
    {body : Elab} {held after : Held} {d r : SemTy} {mode : SemMode} {e : SemEff}
    (owned : Owned sig cur k [] 0 .pure held (.lambda param recorded body) (.arrow d mode e r)
      after) :
    after = held ∧ ∃ bodyAfter, Owned sig cur k [.mono d] 1 e
      (held.enter.bind (Usage.ofParam sig d mode)) body r bodyAfter := by
  cases owned with
  | lambda _ _ _ _ _ h => exact ⟨rfl, _, h⟩

private theorem beta_app {sig : Signature} {store : DbStore SemTy} {param : Option SemTy}
    {recorded : SemMode} {body argument : Elab} {middle after : Held} {domain resultTy : SemTy}
    {mode : SemMode} {effect : SemEff} (value : Eval.Value argument) (fresh : store.current < k)
    (hf : Owned sig store.current k [] 0 .pure ⟨[], state⟩ (.lambda param recorded body)
      (.arrow domain mode effect resultTy) middle)
    (ha : Owned sig store.current k [] 0 .pure middle argument domain after)
    (hmode : mode = .own ∨ ¬ domain.Affine sig)
    (hcall : CallOk sig store.current k [] 0 .pure after (.lambda param recorded body) effect) :
    ∃ after', Owned sig store.current k [] 0 .pure ⟨[], state⟩ (body.subst1 argument) resultTy
      after' ∧ after'.Le after := by
  obtain ⟨rfl, bodyAfter, hbody⟩ := lambda_inv hf
  have le := ha.le
  obtain ⟨eq, stateLe⟩ := held_nil le
  rw [eq] at ha hcall ⊢
  have ready := lambda_ready hcall
  cases holds : argument.holdsDb with
  | false =>
      obtain ⟨u', body'⟩ := beta_body hbody state (ready.imp_right fun ⟨e, live, lt⟩ =>
        ⟨e, db_live_of_le stateLe live, lt⟩)
      have result := Owned.subst_free (inner := []) (usages := []) (usages' := [])
        body' ⟨rfl, rfl⟩ value holds (fun k' h t inst => by
          obtain rfl := Scheme.instanceIn_mono.mp inst
          exact ⟨_, _, ha.mono_depth h⟩)
      exact ⟨_, relocals result (Nat.zero_le _) (le_refl 0), nil_le stateLe⟩
  | true =>
      obtain ⟨live, used, affine⟩ := Owned.value_holds value holds ha
      have usedDb := congrArg Held.db used
      simp only at usedDb
      rw [usedDb] at ready ⊢
      have own : mode = .own := hmode.resolve_right fun h => h affine
      subst own
      have usage : Usage.ofParam sig domain .own = .affine (.owned false) := by
        simp [Usage.ofParam, Usage.ofTy, affine]
      rw [show (Held.bind (Usage.ofParam sig domain .own) (Held.enter ⟨[], state⟩)) =
        ⟨[.affine (.owned false)], .inside⟩ by rw [usage]; rfl] at hbody
      obtain ⟨u', body'⟩ := beta_body hbody .used (ready.imp_right fun ⟨_, h, _⟩ => by
        cases h)
      have result := Owned.subst_holds (inner := []) (usages := []) (usages' := [])
        body' ⟨rfl, rfl⟩ (by decide) (fun _ => ⟨_, rfl, by simp⟩) (by simp) value holds
        (fun k' h t inst => by
          obtain rfl := Scheme.instanceIn_mono.mp inst
          have := ha.mono_depth h
          rwa [live, used] at this)
      rw [live]
      exact ⟨_, relocals result (Nat.zero_le _) (le_refl 0), nil_le (asState_le u')⟩

private theorem beta_appLend {sig : Signature} {store : DbStore SemTy} {param : Option SemTy}
    {recorded : SemMode} {body argument : Elab} {middle after : Held} {version resultTy : SemTy}
    {effect : SemEff} (fresh : store.current < k)
    (hf : Owned sig store.current k [] 0 .pure ⟨[], state⟩ (.lambda param recorded body)
      (.arrow (Ty.db version) .borrow effect resultTy) middle)
    (hasDb : sig.HasDb) (lends : Lends store.current k [] 0 .pure middle argument version)
    (hcall : CallOk sig store.current k [] 0 .pure middle (.lambda param recorded body) effect)
    (le : middle.Le after) :
    ∃ after', Owned sig store.current k [] 0 .pure ⟨[], state⟩ (body.subst1 argument) resultTy
      after' ∧ after'.Le after := by
  obtain ⟨rfl, bodyAfter, hbody⟩ := lambda_inv hf
  cases lends with
  | var get => simp at get
  | inside _ _ h => cases h
  | live live lt =>
      have usage : Usage.ofParam sig (Ty.db (.rigid store.current)) .borrow =
          .affine .borrowed := by
        simp [Usage.ofParam, hasDb.affine]
      change state = .live at live
      have ready := lambda_ready hcall
      subst live
      rw [show (Held.bind (Usage.ofParam sig (Ty.db (.rigid store.current)) .borrow)
        (Held.enter ⟨[], .live⟩)) = ⟨[.affine .borrowed], .inside⟩ by rw [usage]; rfl]
        at hbody
      obtain ⟨u', body'⟩ := beta_body hbody .live ready
      have result := Owned.subst_lent (inner := []) (usages := []) (usages' := [])
        body' ⟨rfl, rfl⟩ (by decide) (by simp) lt
      exact ⟨_, relocals result (Nat.zero_le _) (le_refl 0), le⟩

private theorem beta_appAt {sig : Signature} {store : DbStore SemTy} {param : Option SemTy}
    {recorded : SemMode} {body argument : Elab} {middle after : Held} {version resultTy : SemTy}
    {level : Nat} {effect : SemEff} (fresh : store.current < k)
    (hf : Owned sig store.current k [] 0 .pure ⟨[], state⟩ (.lambda param recorded body)
      (.arrow (Ty.db version) (.rigid level) effect resultTy) middle)
    (hasDb : sig.HasDb)
    (passes : PassesOn store.current k [] 0 level middle argument version after)
    (hcall : CallOk sig store.current k [] 0 .pure after (.lambda param recorded body) effect) :
    ∃ after', Owned sig store.current k [] 0 .pure ⟨[], state⟩ (body.subst1 argument) resultTy
      after' ∧ after'.Le after := by
  obtain ⟨rfl, bodyAfter, hbody⟩ := lambda_inv hf
  cases passes with
  | var get lt => exact absurd lt (Nat.not_lt_zero _)
  | live live lt =>
      have usage : Usage.ofParam sig (Ty.db (.rigid store.current)) (.rigid level) =
          .affine (.atMode level false) := by
        simp [Usage.ofParam, hasDb.affine]
      change state = .live at live
      have ready := lambda_ready hcall
      subst live
      rw [show (Held.bind (Usage.ofParam sig (Ty.db (.rigid store.current))
          (.rigid level)) (Held.enter ⟨[], .live⟩)) =
        ⟨[.affine (.atMode level false)], .inside⟩ by rw [usage]; rfl] at hbody
      obtain ⟨u', body'⟩ := beta_body hbody .used (ready.imp_right fun ⟨_, h, _⟩ => by
        cases h)
      have result := Owned.subst_holds (inner := []) (usages := []) (usages' := [])
        (value := .versioned (.db store.current))
        body' ⟨rfl, rfl⟩ (by decide) (fun _ => ⟨_, rfl, by simp⟩) (by simp)
        .versioned rfl (fun k' h t inst => by
          obtain rfl := Scheme.instanceIn_mono.mp inst
          exact .db hasDb rfl (Nat.lt_of_lt_of_le fresh h))
      exact ⟨_, relocals result (Nat.zero_le _) (le_refl 0), nil_le (asState_le u')⟩

private theorem step_beta {sig : Signature} {store : DbStore SemTy} {param mode body argument}
    {lent via} (value : Eval.Value argument) (fresh : store.current < k)
    (owned : Owned sig store.current k [] 0 .pure ⟨[], state⟩
      (.app (.lambda param mode body) argument lent via) ty after) :
    ∃ after', Owned sig store.current k [] 0 .pure ⟨[], state⟩ (body.subst1 argument) ty after' ∧
      after'.Le after := by
  cases owned with
  | app hf ha hmode hcall => exact beta_app value fresh hf ha hmode hcall
  | appLend hf hasDb lends hcall le => exact beta_appLend fresh hf hasDb lends hcall le
  | appAt hf hasDb passes hcall => exact beta_appAt fresh hf hasDb passes hcall

private theorem lends_live {held : Held} {argument : Elab} {version : SemTy}
    (lends : Lends cur k [] 0 .pure held argument version) :
    held.db = .live ∧ argument = .versioned (.db cur) ∧ version = .rigid cur := by
  cases lends with
  | var get => simp at get
  | inside _ _ h => cases h
  | live live _ => exact ⟨live, rfl, rfl⟩

/-- The type of `fold db`, at the db's version. -/
private theorem fold_one {sig : Signature} {entity : DeclId} {tag : VersionTag} {p v}
    (typing : RuntimeTyping sig k [] .pure
      (.app (.primOp (.db (.fold entity))) (.versioned (.db tag)) p v) σ) :
    (sig.entity? entity).isSome ∧ ∃ r : SemTy, ¬ r.Affine sig ∧
      σ = .arrow r .borrow (.reads (.rigid tag))
        (.arrow (.arrow (Ty.entity entity (.rigid tag)) .borrow (.reads (.rigid tag))
          (.arrow r .borrow (.reads (.rigid tag)) r)) .borrow (.reads (.rigid tag)) r) := by
  cases typing with
  | app h hdb _ =>
      cases h with
      | primOp scheme inst =>
          simp only [PrimOp.scheme] at scheme
          have hasDb := dbOp_scheme_hasDb scheme
          simp only [DbOp.scheme, if_pos hasDb] at scheme
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp scheme
          obtain ⟨args, effects, modes, l1, l2, l3, hargs, _, _, eq⟩ := inst
          obtain ⟨x, r, rfl⟩ := List.length_eq_two.mp l1
          cases List.eq_nil_of_length_eq_zero l2
          cases List.eq_nil_of_length_eq_zero l3
          change Ty.arrow (Ty.app (.con 1) x) .borrow .pure (.arrow r .borrow (.reads x)
            (.arrow (.arrow (Ty.app (.con entity) x) .borrow (.reads x)
              (.arrow r .borrow (.reads x) r)) .borrow (.reads x) r)) =
            Ty.arrow _ _ _ _ at eq
          rw [Ty.arrow.injEq] at eq
          obtain ⟨rfl, -, -, rfl⟩ := eq
          have tagged : x = .rigid tag := by
            generalize h : (Ty.app (.con 1) x : SemTy) = t at hdb
            cases hdb with
            | db _ => simp only [Ty.db, Ty.app.injEq] at h; exact h.2
          subst tagged
          exact ⟨by rw [hd]; rfl, r, (hargs r (by simp)).2.1, rfl⟩

private theorem owned_fold {sig : Signature} {entity : DeclId} {init function : Elab}
    {count : Nat} {p₁ v₁ p₂ v₂ p₃ v₃} (lt : cur < k) (vinit : Eval.Value init)
    (vfun : Eval.Value function)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩
      (.app (.app (.app (.primOp (.db (.fold entity))) (.versioned (.db cur)) p₁ v₁) init p₂ v₂)
        function p₃ v₃) ty after) :
    Owned sig cur k [] 0 .pure ⟨[], state⟩ (Eval.foldRows entity cur count function init) ty
      ⟨[], state⟩ ∧ Held.Le ⟨[], state⟩ after := by
  refine ⟨?_, owned.le⟩
  have notWaiting : ¬ (Expr.app (.app (.primOp (.db (.fold entity)))
      (.versioned (.db cur)) p₁ v₁) init p₂ v₂).Waiting := by
    rintro ⟨op, operands, arity, spine, ha, short⟩
    cases spine
    exact absurd (ha.symm.trans rfl : some arity = some 3)
      (by intro h; cases h; exact absurd short (by simp [Expr.spine]))
  -- what the type of `fold db init` says about the rest
  have shape : ∀ {d m e σ before after}, Owned sig cur k [] 0 .pure before
      (.app (.app (.primOp (.db (.fold entity))) (.versioned (.db cur)) p₁ v₁) init p₂ v₂)
      (.arrow d m e σ) after →
      (sig.entity? entity).isSome ∧ ¬ σ.Affine sig ∧ m = .borrow ∧ e = .reads (.rigid cur) ∧
        d = .arrow (Ty.entity entity (.rigid cur)) .borrow (.reads (.rigid cur))
          (.arrow σ .borrow (.reads (.rigid cur)) σ) ∧
        RuntimeTyping sig k [] .pure init σ := by
    intro d m e σ before after h
    cases h.runtimeTyping with
    | app h1 hi _ =>
        obtain ⟨found, r, notAffine, eq⟩ := fold_one h1
        simp only [Ty.arrow.injEq] at eq
        obtain ⟨rfl, -, -, rfl, rfl, rfl, rfl⟩ := eq
        exact ⟨found, notAffine, rfl, rfl, rfl, hi⟩
  cases owned with
  | appLend hf =>
      obtain ⟨_, _, _, _, h, _⟩ := shape hf
      cases h
  | appAt hf =>
      obtain ⟨_, _, h, _⟩ := shape hf
      cases h
  | app hinner hfun hmode hcall =>
      obtain ⟨found, notAffine, -, rfl, rfl, _⟩ := shape hinner
      have reads := hcall.resolve_left fun h => notWaiting h.1
      have live : after.db = DbState.live := by
        cases reads with
        | live h _ => exact h
        | var _ lt => exact absurd lt (Nat.not_lt_zero _)
      have eqm := (held_nil hinner.le).1
      rw [eqm] at hinner hfun
      have stateLive : state = .live :=
        db_live_of_le (held_nil hinner.le).2 (db_live_of_le (held_nil hfun.le).2 live)
      subst stateLive
      have hfun' := value_anywhere vfun hfun not_affine_arrow .live
      have hinit : Owned sig cur k [] 0 .pure ⟨[], .live⟩ init ty ⟨[], .live⟩ := by
        have typingInit : ∃ s a, Owned sig cur k [] 0 .pure ⟨[], s⟩ init ty a := by
          cases hinner with
          | appLend hf2 hasDb2 =>
              cases hf2.runtimeTyping with
              | app h2 _ _ =>
                  obtain ⟨_, r, na, eq⟩ := fold_one hf2.runtimeTyping |>.imp_right id
                  simp only [Ty.arrow.injEq] at eq
                  exact absurd (eq.1 ▸ hasDb2.affine _ : r.Affine sig) na
          | appAt hf2 =>
              obtain ⟨_, r, _, eq⟩ := fold_one hf2.runtimeTyping
              simp only [Ty.arrow.injEq] at eq
              cases eq.2.1
          | app hf2 hi =>
              obtain ⟨_, r, _, eq⟩ := fold_one hf2.runtimeTyping
              simp only [Ty.arrow.injEq] at eq
              obtain ⟨rfl, -, -, -, -, -, -, rfl⟩ := eq
              have eq2 := (held_nil hf2.le).1
              rw [eq2] at hi
              exact ⟨_, _, hi⟩
        obtain ⟨s, a, h⟩ := typingInit
        exact value_anywhere vinit h notAffine .live
      exact owned_foldRows found lt notAffine hfun' hinit count

/-- A substitution that fixes the constants and levels that a type mentions fixes
the type. -/
private theorem Th.ty_id {θ : Th} {N k : Nat} (con : ∀ c < N, θ.con c = .con c)
    (rig : ∀ l < k, θ.rig l = .rigid l) (eff : ∀ l < k, θ.eff l = .rigid l)
    (mode : ∀ l < k, θ.mode l = .rigid l) {b e m : Nat} :
    ∀ (t : SemTy), t.Scoped k b e m → tyBound t ≤ N → θ.ty t = t := by
  intro t
  refine Ty.rec (motive_1 := fun t => t.Scoped k b e m → tyBound t ≤ N → θ.ty t = t)
    (motive_2 := fun f => f.Scoped k b e m → effBound f ≤ N → θ.ef f = f)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro p _ _; rfl
  · intro d md f c ihd ihf ihc sc bd
    simp only [tyBound, Nat.max_le] at bd
    obtain ⟨s1, s2, s3, s4⟩ := sc
    have hm : θ.md md = md := by
      cases md with
      | borrow | own | bvar _ => rfl
      | rigid l => exact mode l s2
      | var v => exact v.elim
    rw [Th.ty, ihd s1 bd.1, ihf s3 bd.2.1, ihc s4 bd.2.2, hm]
  · intro c _ bd
    exact con c (by simpa [tyBound] using bd)
  · intro x y ihx ihy sc bd
    simp only [tyBound, Nat.max_le] at bd
    rw [Th.ty, ihx sc.1 bd.1, ihy sc.2 bd.2]
  · intro i _ _; rfl
  · intro l sc _; exact rig l sc
  · intro v; exact v.elim
  · intro _ _; rfl
  · intro v ih sc bd
    rw [Th.ef, ih sc bd]
  · intro i _ _; rfl
  · intro l sc _; exact eff l sc
  · intro v; exact v.elim

/-- Every instance of a scheme comes from one instance, with constants that
nothing declares for the type variables: a closed term that is owned at that one
is owned at all of them. -/
private theorem all_instances {sig : Signature} {scheme : Scheme Empty} {rhs : Elab}
    (wf : scheme.WF k) (lt : cur < k) (tags : ∀ t ∈ Expr.tags rhs, t < k) :
    ∃ K src, k ≤ K ∧ scheme.InstanceIn sig K src ∧
      ∀ (state : DbState) (middle : Held), middle.usages = [] →
      (Owned sig cur K [] 0 .pure ⟨[], state⟩ rhs src middle →
        ∀ k', k ≤ k' → ∀ ty, scheme.InstanceIn sig k' ty →
          Owned sig cur k' [] 0 .pure ⟨[], state⟩ rhs ty middle) := by
  let N := sig.length + 4 + sigBound sig + tyBound scheme.body
  let consts : List SemTy := (List.range scheme.arity).map fun i => .con (N + i)
  have undeclared : ∀ c, N ≤ c → ¬ (Ty.con c : SemTy).Affine sig := by
    intro c h
    have : sig.length ≤ c := by omega
    simp [Ty.Affine, Ty.head?, Signature.isAffine, List.getElem?_eq_none this]
  refine ⟨k + scheme.effects + scheme.modes,
    scheme.inst consts (effRigidBlock k scheme.effects)
      (modeRigidBlock (k + scheme.effects) scheme.modes), by omega, ?_, ?_⟩
  · refine ⟨_, _, _, by simp [consts], by simp [effRigidBlock], by simp [modeRigidBlock],
      ?_, ?_, ?_, rfl⟩
    · intro a h
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact ⟨trivial, undeclared _ (Nat.le_add_right _ _), trivial⟩
    · intro f h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      rw [List.mem_range] at hi
      show k + i < k + scheme.effects + scheme.modes
      omega
    · intro f h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      rw [List.mem_range] at hi
      show k + scheme.effects + i < k + scheme.effects + scheme.modes
      omega
  · intro state middle usages source k' le target inst
    obtain ⟨args, effects, modes, l1, l2, l3, ha, he, hm, rfl⟩ := inst
    let θ : Th :=
      { con := fun c => if N ≤ c ∧ c < N + scheme.arity then args.getD (c - N) (.con c) else .con c
        rig := fun l => if l < k then .rigid l else .rigid cur
        eff := fun l => if l < k then .rigid l else effects.getD (l - k) .pure
        mode := fun l => if l < k then .rigid l else modes.getD (l - k - scheme.effects) .borrow }
    have conLow : ∀ c < N, θ.con c = .con c := fun c h => if_neg (by omega)
    have good : θ.Good sig k cur k' N (N + scheme.arity) := by
      refine
        { low := fun c h => if_neg (show ¬ (N ≤ c ∧ c < N + scheme.arity) by omega), con := ?_, rig := fun _ => rfl, eff := ?_,
          mode := ?_, curLt := lt, le := le, sigLe := by omega, four := by omega,
          bound := by omega, order := by omega }
      · intro c hc
        show (Ty.WF k' (if _ then _ else _)) ∧ ¬ (Ty.Affine sig (if _ then _ else _)) ∧
          Ty.ModesOk sig (if _ then _ else _)
        by_cases h : N ≤ c ∧ c < N + scheme.arity
        · rw [if_pos h, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show c - N < args.length by rw [l1]; omega)]
          exact ha _ (List.getElem_mem _)
        · rw [if_neg h]; exact ⟨trivial, undeclared c hc, trivial⟩
      · intro l
        show Eff.Scoped k' 0 0 0 (if _ then _ else _)
        split
        · exact Nat.lt_of_lt_of_le (by assumption) le
        · rw [List.getD_eq_getElem?_getD]
          cases h : effects[l - k]? with
          | none => trivial
          | some f => exact he f (List.mem_of_getElem? h)
      · intro l
        show Mode.Scoped k' 0 (if _ then _ else _)
        split
        · exact Nat.lt_of_lt_of_le (by assumption) le
        · rw [List.getD_eq_getElem?_getD]
          cases h : modes[l - k - scheme.effects]? with
          | none => trivial
          | some f => exact hm f (List.mem_of_getElem? h)
    have result := retype source θ k k' N _ good tags (fun _ h => nomatch h) trivial
      (fun _ h => nomatch h)
    have held : θ.held middle = middle := by
      cases middle
      cases usages
      rfl
    rw [held] at result
    have e1 : consts.map θ.ty = args := by
      refine List.ext_getElem (by simp [consts]; exact l1.symm) fun i h1 h2 => ?_
      have hi : i < scheme.arity := by simpa [consts] using h1
      simp only [consts, List.getElem_map, List.getElem_range]
      show (if _ then _ else _) = _
      rw [if_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩,
        show N + i - N = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
    have e2 : (effRigidBlock k scheme.effects : List SemEff).map θ.ef = effects := by
      refine List.ext_getElem (by simp [effRigidBlock]; exact l2.symm) fun i h1 h2 => ?_
      simp only [effRigidBlock, List.getElem_map, List.getElem_range]
      show (if _ then _ else _) = _
      rw [if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), show k + i - k = i by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
    have e3 : (modeRigidBlock (k + scheme.effects) scheme.modes : List SemMode).map θ.md =
        modes := by
      refine List.ext_getElem (by simp [modeRigidBlock]; exact l3.symm) fun i h1 h2 => ?_
      simp only [modeRigidBlock, List.getElem_map, List.getElem_range]
      show (if _ then _ else _) = _
      rw [if_neg (Nat.not_lt.mpr (by omega : k ≤ k + scheme.effects + i)),
        show k + scheme.effects + i - k - scheme.effects = i by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
    have e4 : θ.ty (scheme.inst consts (effRigidBlock k scheme.effects)
          (modeRigidBlock (k + scheme.effects) scheme.modes)) = scheme.inst args effects modes := by
      unfold Scheme.inst
      rw [Th.instantiate good, e1, e2, e3,
        Th.ty_id conLow (fun l h => if_pos h) (fun l h => if_pos h) (fun l h => if_pos h)
          scheme.body wf (by omega)]
    rwa [e4] at result

private theorem persist_one {sig : Signature} {draft : Elab} {p v}
    (typing : RuntimeTyping sig k [] .pure (.app (.primOp (.db .persist)) draft p v)
      (.arrow d m e σ)) :
    sig.HasDb ∧ ∃ x : SemTy, d = Ty.db x ∧ m = .own ∧ σ = .anyDb ∧
      RuntimeTyping sig k [] .pure draft (Ty.draft x) := by
  cases typing with
  | app h hd _ =>
      cases h with
      | primOp scheme inst =>
          simp only [PrimOp.scheme] at scheme
          have hasDb := dbOp_scheme_hasDb scheme
          simp only [DbOp.scheme, if_pos hasDb] at scheme
          cases scheme
          obtain ⟨args, effects, modes, l1, l2, l3, _, _, _, eq⟩ := inst
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp l1
          cases List.eq_nil_of_length_eq_zero l2
          cases List.eq_nil_of_length_eq_zero l3
          change Ty.arrow (Ty.app (.con 3) x) .borrow .pure
            (.arrow (Ty.app (.con 1) x) .own .pure (.con 2)) = Ty.arrow _ _ _ _ at eq
          rw [Ty.arrow.injEq] at eq
          obtain ⟨rfl, -, -, eq⟩ := eq
          rw [Ty.arrow.injEq] at eq
          obtain ⟨rfl, rfl, -, rfl⟩ := eq
          exact ⟨hasDb, x, rfl, rfl, rfl, hd⟩

private theorem anyDb_ctor {sig : Signature} (hasDb : sig.HasDb) {tag : Nat} (lt : tag < k) :
    Owned sig cur k [] 0 .pure held (.ctor ⟨2, 0⟩) (.arrow (Ty.db (.rigid tag)) .own .pure .anyDb)
      held := by
  have data : sig.data? 2 = some anyDbDecl := by
    unfold Signature.data?
    rw [hasDb.2.1]
    refine if_pos ⟨?_, ?_, ?_, ?_⟩
    · intro c hc f hf
      simp only [anyDbDecl, List.mem_singleton] at hc
      subst hc
      simp only [List.mem_singleton] at hf
      subst hf
      exact ⟨trivial, show 0 < 1 by omega⟩
    · intro h; cases h
    · intro c hc f hf
      simp only [anyDbDecl, List.mem_singleton] at hc
      subst hc
      cases hf
    · intro c hc f hf
      simp only [anyDbDecl, List.mem_singleton] at hc
      subst hc
      simp only [List.mem_singleton] at hf
      subst hf
      exact ⟨trivial, trivial⟩
  have found : sig.ctorScheme ⟨2, 0⟩ =
      some (anyDbDecl.ctorScheme sig 2 ⟨1, [Ty.db (.bvar 0)]⟩) := by
    unfold Signature.ctorScheme
    rw [data]
    rfl
  refine .ctor found ⟨[.rigid tag], [], [], rfl, rfl, rfl, ?_, fun _ h => (nomatch h),
    fun _ h => (nomatch h), ?_⟩
  · intro a h
    rw [List.mem_singleton] at h; subst h
    exact ⟨lt, by simp [Ty.Affine, Ty.head?], trivial⟩
  · have own : Ty.fieldMode sig (Ty.db (.bvar 0) : SemTy) = .own := if_pos (hasDb.affine _)
    simp only [DataDecl.ctorScheme, anyDbDecl, List.foldr, own]
    rfl

private theorem step_persist {sig : Signature} {store store' : DbStore SemTy} {draft : Elab}
    {p v p' v'} (wf : store.WF sig) (value : Eval.Value draft) (rows : RowsIn store draft)
    (persisted : store.persist draft = some store')
    (owned : Owned sig store.current k [] 0 .pure ⟨[], state⟩
      (.app (.app (.primOp (.db .persist)) draft p v) (.versioned (.db store.current)) p' v')
      ty after) :
    Outcome sig store store' k state ty
      (.app (.ctor ⟨2, 0⟩) (.versioned (.db store.fresh)) .own .pure) after := by
  cases owned with
  | appLend hf =>
      obtain ⟨_, x, _, h, _⟩ := persist_one hf.runtimeTyping
      cases h
  | appAt hf =>
      obtain ⟨_, x, _, h, _⟩ := persist_one hf.runtimeTyping
      cases h
  | app hf ha _ _ =>
      obtain ⟨hasDb, x, rfl, _, rfl, typed⟩ := persist_one hf.runtimeTyping
      have eq := (held_nil hf.le).1
      have stateLe := (held_nil hf.le).2
      rw [eq] at hf ha
      have facts : x = .rigid store.current ∧ state = .live ∧ after = ⟨[], .used⟩ := by
        generalize h : Ty.db x = t at ha
        cases ha with
        | db _ live _ =>
            simp only [Ty.db, Ty.app.injEq] at h
            exact ⟨h.2, db_live_of_le stateLe live, rfl⟩
      obtain ⟨rfl, stateLive, final⟩ := facts
      obtain ⟨store₁, applied, wf₁, _, _, count⟩ := applyDraft_form hasDb _ draft rfl store wf
        value rows typed
      simp only [DbStore.persist, applied] at persisted
      cases persisted
      refine .inr ⟨rfl, rfl, ?_, count, stateLive, final, fun k₁ _ lt => ?_⟩
      · intro e table h ne
        obtain ⟨d, hd, all⟩ := wf₁ e table h ne
        exact ⟨d, hd, fun items mem =>
          (all items mem).imp fun _ _ h => ⟨h.isData, h.links, h.typed⟩⟩
      · exact .app (anyDb_ctor hasDb lt) (.db hasDb rfl lt) (.inl rfl) (.inr .pure)

private theorem step_letValue {sig : Signature} {store : DbStore SemTy} {rhs body : Elab} {ann}
    (value : Eval.Value rhs)
    (owned : Owned sig store.current k [] 0 .pure ⟨[], state⟩ (.letIn ann rhs body) ty after) :
    ∃ after', Owned sig store.current k [] 0 .pure ⟨[], state⟩ (body.subst1 rhs) ty after' ∧
      after'.Le after := by
  have outer := (held_nil owned.le).1
  cases owned with
  | letIn wf hrhs hbody =>
      rename_i middle scheme bound
      obtain ⟨t₀, inst₀⟩ := Scheme.InstanceIn.exists sig k scheme
      have h₀ := hrhs k (le_refl _) t₀ inst₀
      have eq := (held_nil h₀.le).1
      have stateLe := (held_nil h₀.le).2
      rw [eq] at hrhs hbody h₀
      cases holds : rhs.holdsDb with
      | false =>
          have low : Held.Le ⟨[Usage.ofTy sig scheme.body], state⟩
              (Held.bind (Usage.ofTy sig scheme.body) ⟨[], middle.db⟩) :=
            ⟨usages_le_refl _, stateLe⟩
          obtain ⟨body', le⟩ := hbody.lower low
          have len := body'.le.1.length_eq
          obtain ⟨u', hu⟩ := List.length_eq_one_iff.mp len.symm
          have shape : Held.carry (Held.bind (Usage.ofTy sig scheme.body) ⟨[], middle.db⟩)
              (Held.bind bound after) ⟨[Usage.ofTy sig scheme.body], state⟩ =
              ⟨[u'], (Held.carry (Held.bind (Usage.ofTy sig scheme.body) ⟨[], middle.db⟩)
                (Held.bind bound after) ⟨[Usage.ofTy sig scheme.body], state⟩).db⟩ := by
            rw [← hu]
          rw [shape] at body' le
          have result := Owned.subst_free (inner := []) (usages := []) (usages' := [])
            body' ⟨rfl, rfl⟩ value holds (fun k' h t inst =>
              ⟨_, _, hrhs k' h t inst⟩)
          refine ⟨_, relocals result (Nat.zero_le _) (le_refl 0), ?_⟩
          have usages : after.usages = [] := congrArg Held.usages outer
          exact ⟨by simp only [usages]; exact .nil, le.2⟩
      | true =>
          obtain ⟨live, used, affine⟩ := Owned.value_holds value holds h₀
          have usedDb := congrArg Held.db used
          simp only at usedDb
          have affine' : scheme.body.Affine sig := inst₀.affine_iff.mp affine
          have usage : Usage.ofTy sig scheme.body = .affine (.owned false) := if_pos affine'
          rw [usage, usedDb] at hbody
          have final : after.db = .used := used_le hbody.le.2
          have shape : Held.bind bound after = ⟨[bound], after.db⟩ := by
            simp only [Held.bind, show after.usages = [] from congrArg Held.usages outer]
          rw [shape] at hbody
          have result := Owned.subst_holds (inner := []) (usages := []) (usages' := [])
            hbody ⟨rfl, rfl⟩ (show DbState.used ≠ .live by decide)
            (fun _ => ⟨_, rfl, by simp⟩) (fun h => nomatch h) value holds
            (fun k' h t inst => by
              have o := hrhs k' h t inst
              obtain ⟨_, used', _⟩ := Owned.value_holds value holds o
              rw [live, used'] at o
              exact o)
          rw [live]
          refine ⟨_, relocals result (Nat.zero_le _) (le_refl 0), ?_⟩
          have usages : after.usages = [] := congrArg Held.usages outer
          refine ⟨by simp only [usages]; exact .nil, ?_⟩
          rw [final]
          exact asState_le _

private theorem owned_fix {sig : Signature} {self : Option SemTy} {body : Elab}
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ (.fix self body) ty after) :
    ∃ after', Owned sig cur k [] 0 .pure ⟨[], state⟩ (body.subst1 (.fix self body)) ty after' ∧
      after'.Le after := by
  have outer := owned.le
  cases owned with
  | fix wf ok notAffine hbody =>
      obtain ⟨_, running⟩ := Owned.enter (ctx := [.mono ty]) hbody state (.inl rfl)
      have closed : ∀ k', k ≤ k' → ∀ s, Owned sig cur k' [] 0 .pure ⟨[], s⟩ (.fix self body) ty
          ⟨[], s⟩ := fun k' h s => (Owned.fix (cur := cur) (k := k) (locals := 0) (eff := .pure)
            (held := ⟨[], s⟩) wf ok notAffine hbody).mono_depth h
      have len := running.le.1.length_eq
      have result := subst_closed running [] ty (.fix self body) rfl rfl notAffine closed
      refine ⟨_, relocals result (Nat.zero_le _) (le_refl 0), ?_⟩
      exact held_le_refl _

private theorem findBranch_some {ref : CtorRef} {branches : List (Pattern × Elab)} {body : Elab}
    (found : Expr.findBranch ref branches = some body) :
    ∃ (i : Nat) (pattern : Pattern), branches[i]? = some (pattern, body) ∧ pattern.ctor = ref := by
  unfold Expr.findBranch at found
  obtain ⟨⟨p, b⟩, h, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some h)
  exact ⟨i, p, hi, by simpa using List.find?_some h⟩

/-- The fields of a matched value that hold no db are substituted first. -/
private theorem substMany_free {sig : Signature} {locals : Nat} {T : SemTy} {state state' : DbState}
    (fields : List Elab) (tys : List SemTy) (base : Ctx Empty) (bu : List Usage)
    (tail : List Elab) (blen : bu.length = base.length) (tlen : tail.length = base.length)
    (values : List.Forall₂ (fun f t => Eval.Value f ∧ f.holdsDb = false ∧
      ∀ k', k ≤ k' → ∃ s a, Owned sig cur k' [] 0 .pure ⟨[], s⟩ f t a) fields tys)
    (body : Elab) {us' : List Usage}
    (owned : Owned sig cur k (base ++ (tys.map Scheme.mono).reverse) locals .pure
      ⟨bu ++ (tys.map (Usage.ofTy sig)).reverse, state⟩ body T ⟨us', state'⟩) :
    ∃ body' bu', body.substMany (fields ++ tail) = body'.substMany tail ∧
      Owned sig cur k base locals .pure ⟨bu, state⟩ body' T ⟨bu', state'⟩ := by
  induction values generalizing body us' with
  | nil => exact ⟨body, us', rfl, by simpa using owned⟩
  | @cons f t fs ts h rest ih =>
      obtain ⟨value, holds, typed⟩ := h
      have lengths := rest.length_eq
      have len := owned.le.1.length_eq
      have eq1 : base ++ ((t :: ts).map Scheme.mono).reverse =
          (base ++ (ts.map Scheme.mono).reverse) ++ [.mono t] := by simp
      have eq2 : bu ++ ((t :: ts).map (Usage.ofTy sig)).reverse =
          (bu ++ (ts.map (Usage.ofTy sig)).reverse) ++ [Usage.ofTy sig t] := by simp
      rw [eq1, eq2] at owned
      rw [eq2] at len
      have ne : us' ≠ [] := by
        intro h; subst h; simp at len
      obtain ⟨front, last, rfl⟩ : ∃ front last, us' = front ++ [last] :=
        ⟨_, _, (List.dropLast_append_getLast ne).symm⟩
      have result := Owned.subst_free (inner := base ++ (ts.map Scheme.mono).reverse)
        (usages := bu ++ (ts.map (Usage.ofTy sig)).reverse) (usages' := front) owned
        ⟨by simp [blen], by
          simp only [List.length_append, List.length_singleton, List.length_reverse,
            List.length_map] at len ⊢
          omega⟩ value holds (fun k' h ty inst => by
            obtain rfl := Scheme.instanceIn_mono.mp inst
            exact typed k' h)
      obtain ⟨body', bu', e, o⟩ := ih _ result
      refine ⟨body', bu', ?_, o⟩
      have index : (base ++ (ts.map Scheme.mono).reverse).length = (fs ++ tail).length := by
        simp [lengths, tlen, Nat.add_comm]
      rw [index] at e
      exact e

private theorem step_matchCtor {sig : Signature} {store : DbStore SemTy} {scrutinee body : Elab}
    {branches : List (Pattern × Elab)} {ref : CtorRef} {fields : List Elab}
    (value : Eval.Value scrutinee) (spine : scrutinee.spine = (.ctor ref, fields))
    (branch : Expr.findBranch ref branches = some body)
    (owned : Owned sig store.current k [] 0 .pure ⟨[], state⟩ (.match scrutinee branches) ty
      after) :
    ∃ after', Owned sig store.current k [] 0 .pure ⟨[], state⟩ (body.substMany fields) ty after' ∧
      after'.Le after := by
  have outer := owned.le
  cases owned with
  | «match» hs found len notAffine ne pats binders hbranches drops =>
      rename_i type args middle decl branchAfter
      obtain ⟨i, pattern, get, patternRef⟩ := findBranch_some branch
      have mem := (pats pattern (List.mem_map.mpr ⟨_, List.mem_of_getElem? get, rfl⟩))
      have nonempty : decl.ctors ≠ [] := by
        intro h; rw [h] at mem; exact Nat.not_lt_zero _ mem.2
      have eq := (held_nil hs.le).1
      have stateLe := (held_nil hs.le).2
      rw [eq] at hs
      obtain ⟨index, ctor, hidden, fields', getCtor, spine', hl, ok, values, dropLast⟩ :=
        Owned.data_value value found nonempty hs
      rw [spine] at spine'
      simp only [Prod.mk.injEq, Expr.ctor.injEq] at spine'
      obtain ⟨refEq, rfl⟩ := spine'
      have getCtor' : decl.ctors[pattern.ctor.index]? = some ctor := by
        rw [patternRef, refEq]; exact getCtor
      have branchOwned := hbranches i pattern body ctor get getCtor' k (le_refl _) hidden hl ok
      have drop := drops i pattern body ctor get getCtor'
      rw [List.append_nil, Nat.zero_add] at branchOwned
      have argsFree : ∀ a ∈ args ++ hidden, ¬ a.Affine sig := fun a h =>
        (List.mem_append.mp h).elim (notAffine a) fun h => (ok a h).2.1
      let tys := ctor.fields.map (·.instantiate (args ++ hidden) [] [])
      have ctxEq : ctor.fieldCtx args hidden = (tys.map Scheme.mono).reverse := by
        simp [CtorDecl.fieldCtx, tys, Function.comp_def]
      have usagesEq : ctor.fieldUsages sig = (tys.map (Usage.ofTy sig)).reverse := by
        simp only [CtorDecl.fieldUsages, tys, List.map_map]
        exact congrArg List.reverse (List.map_congr_left fun f _ =>
          (Usage.ofTy_instantiate argsFree).symm)
      have ctxLen : (ctor.fieldCtx args hidden).length = ctor.fields.length := by
        simp [CtorDecl.fieldCtx]
      have values' : List.Forall₂ (fun f t => Eval.Value f ∧ ∃ s a,
          Owned sig store.current k [] 0 .pure ⟨[], s⟩ f t a) fields tys := by
        simp only [tys]
        rw [List.forall₂_map_right_iff]
        exact values
      have middleUsages : middle.usages = [] := congrArg Held.usages eq
      have startEq : middle.bindAll (ctor.fieldUsages sig) =
          ⟨ctor.fieldUsages sig, middle.db⟩ := by
        simp [Held.bindAll, middleUsages]
      rw [startEq, ctxEq, usagesEq] at branchOwned
      have afterUsages : after.usages = [] := congrArg Held.usages (held_nil outer).1
      cases holds : scrutinee.holdsDb with
      | false =>
          have allFree : ∀ f ∈ fields, f.holdsDb = false := by
            have := holds_args (ref := ref) (by rw [spine]) holds
            rwa [spine] at this
          have low : Held.Le ⟨(tys.map (Usage.ofTy sig)).reverse, state⟩
              ⟨(tys.map (Usage.ofTy sig)).reverse, middle.db⟩ := ⟨usages_le_refl _, stateLe⟩
          obtain ⟨lowered, loweredLe⟩ := branchOwned.lower low
          have free : List.Forall₂ (fun f t => Eval.Value f ∧ f.holdsDb = false ∧
              ∀ k', k ≤ k' → ∃ s a, Owned sig store.current k' [] 0 .pure ⟨[], s⟩ f t a)
              fields tys := by
            have : ∀ {xs : List Elab} {ys : List SemTy},
                List.Forall₂ (fun f t => Eval.Value f ∧ ∃ s a,
                  Owned sig store.current k [] 0 .pure ⟨[], s⟩ f t a) xs ys →
                (∀ f ∈ xs, f.holdsDb = false) →
                List.Forall₂ (fun f t => Eval.Value f ∧ f.holdsDb = false ∧
                  ∀ k', k ≤ k' → ∃ s a, Owned sig store.current k' [] 0 .pure ⟨[], s⟩ f t a)
                  xs ys := by
              intro xs ys h
              induction h with
              | nil => intro _; exact .nil
              | cons h _ ih =>
                  intro all
                  obtain ⟨v, s, a, o⟩ := h
                  exact .cons ⟨v, all _ List.mem_cons_self,
                      fun k' le => ⟨s, a, o.mono_depth le⟩⟩
                    (ih fun f h => all f (List.mem_cons_of_mem _ h))
            exact this values' allFree
          have shape : Held.carry ⟨(tys.map (Usage.ofTy sig)).reverse, middle.db⟩ (branchAfter i)
              ⟨(tys.map (Usage.ofTy sig)).reverse, state⟩ =
              ⟨(Held.carry ⟨(tys.map (Usage.ofTy sig)).reverse, middle.db⟩ (branchAfter i)
                ⟨(tys.map (Usage.ofTy sig)).reverse, state⟩).usages,
               (Held.carry ⟨(tys.map (Usage.ofTy sig)).reverse, middle.db⟩ (branchAfter i)
                ⟨(tys.map (Usage.ofTy sig)).reverse, state⟩).db⟩ := rfl
          rw [shape] at lowered
          obtain ⟨body', bu', e, o⟩ := substMany_free fields tys [] [] [] rfl rfl free body
            (by simpa using lowered)
          rw [List.append_nil] at e
          have bu'nil : bu' = [] := by
            have := o.le.1.length_eq
            exact List.eq_nil_of_length_eq_zero this.symm
          subst bu'nil
          rw [e]
          refine ⟨_, relocals o (Nat.zero_le _) (le_refl 0), ?_⟩
          exact ⟨by rw [afterUsages]; exact .nil,
            dbState_le_trans loweredLe.2 drop.2⟩
      | true =>
          obtain ⟨live, used, _⟩ := Owned.value_holds value holds hs
          have middleUsed : middle.db = .used := congrArg Held.db used
          have someHolds : ∃ f ∈ fields, f.holdsDb = true := by
            have : ∀ e : Elab, e.spine.1 = .ctor ref → e.holdsDb = true →
                ∃ f ∈ e.spine.2, f.holdsDb = true := by
              intro e
              induction e using Expr.induction with
              | app f a p v ihf _ _ =>
                  intro h hh
                  have headf : f.spine.1 = .ctor ref := h
                  simp only [Expr.holdsDb, headf, Bool.or_eq_true] at hh
                  change ∃ x ∈ f.spine.2 ++ [a], x.holdsDb = true
                  rcases hh with hh | hh
                  · obtain ⟨x, hx, h⟩ := ihf headf hh
                    exact ⟨x, List.mem_append_left _ hx, h⟩
                  · exact ⟨a, by simp, hh⟩
              | versioned => intro h; cases h
              | _ => intro _ hh; simp [Expr.holdsDb] at hh
            have := this scrutinee (by rw [spine]) holds
            rwa [spine] at this
          obtain ⟨f, hf, hfHolds⟩ := someHolds
          have ne' : fields ≠ [] := List.ne_nil_of_mem hf
          obtain ⟨init, lastField, rfl⟩ : ∃ init l, fields = init ++ [l] :=
            ⟨_, _, (List.dropLast_append_getLast ne').symm⟩
          have initFree : ∀ x ∈ init, x.holdsDb = false := by simpa using dropLast
          have lastHolds : lastField.holdsDb = true := by
            rcases List.mem_append.mp hf with h | h
            · rw [initFree f h] at hfHolds; cases hfHolds
            · rw [List.mem_singleton] at h; subst h; exact hfHolds
          obtain ⟨tysInit, lastTy, tysEq, initValues, lastValue, sl, al, lastOwned⟩ :=
            forall₂_snoc values'
          obtain ⟨lastLive, lastUsed, lastAffine⟩ :=
            Owned.value_holds lastValue lastHolds lastOwned
          have usageLast : Usage.ofTy sig lastTy = .affine (.owned false) := if_pos lastAffine
          rw [tysEq, middleUsed] at branchOwned
          have final : (branchAfter i).db = .used := used_le branchOwned.le.2
          have afterDb : after.db = .used := by
            have : DbState.Le (branchAfter i).db after.db := drop.2
            rw [final] at this
            exact used_le this
          have e1 : ((tysInit ++ [lastTy]).map Scheme.mono).reverse =
              [.mono lastTy] ++ (tysInit.map Scheme.mono).reverse := by simp
          have e2 : ((tysInit ++ [lastTy]).map (Usage.ofTy sig)).reverse =
              [.affine (.owned false)] ++ (tysInit.map (Usage.ofTy sig)).reverse := by
            simp [usageLast]
          rw [e1, e2] at branchOwned
          have free : List.Forall₂ (fun f t => Eval.Value f ∧ f.holdsDb = false ∧
              ∀ k', k ≤ k' → ∃ s a, Owned sig store.current k' [] 0 .pure ⟨[], s⟩ f t a)
              init tysInit := by
            have : ∀ {xs : List Elab} {ys : List SemTy},
                List.Forall₂ (fun f t => Eval.Value f ∧ ∃ s a,
                  Owned sig store.current k [] 0 .pure ⟨[], s⟩ f t a) xs ys →
                (∀ f ∈ xs, f.holdsDb = false) →
                List.Forall₂ (fun f t => Eval.Value f ∧ f.holdsDb = false ∧
                  ∀ k', k ≤ k' → ∃ s a, Owned sig store.current k' [] 0 .pure ⟨[], s⟩ f t a)
                  xs ys := by
              intro xs ys h
              induction h with
              | nil => intro _; exact .nil
              | cons h _ ih =>
                  intro all
                  obtain ⟨v, s, a, o⟩ := h
                  exact .cons ⟨v, all _ List.mem_cons_self,
                      fun k' le => ⟨s, a, o.mono_depth le⟩⟩
                    (ih fun f h => all f (List.mem_cons_of_mem _ h))
            exact this initValues initFree
          obtain ⟨body', bu', e, o⟩ := substMany_free init tysInit [.mono lastTy]
            [.affine (.owned false)] [lastField] rfl rfl free body branchOwned
          have len := o.le.1.length_eq
          obtain ⟨u', rfl⟩ := List.length_eq_one_iff.mp len.symm
          have result := Owned.subst_holds (inner := []) (usages := []) (usages' := [])
            o ⟨rfl, rfl⟩ (show DbState.used ≠ .live by decide)
            (fun _ => ⟨_, rfl, by simp⟩) (fun h => nomatch h) lastValue
            lastHolds (fun k' h t inst => by
              obtain rfl := Scheme.instanceIn_mono.mp inst
              have := lastOwned.mono_depth h
              rwa [lastLive, lastUsed] at this)
          rw [final] at result
          rw [e, live]
          refine ⟨_, relocals result (Nat.zero_le _) (le_refl 0), ?_⟩
          refine ⟨by rw [afterUsages]; exact .nil, ?_⟩
          rw [afterDb]
          exact asState_le _

private theorem step_letRhs {sig : Signature} {store store' : DbStore SemTy} {rhs rhs' body : Elab}
    {ann} (ih : ∀ (k : Nat) (state : DbState) (ty : SemTy) (after : Held),
      store.current < store.fresh → store.fresh ≤ k →
      Owned sig store.current k [] 0 .pure ⟨[], state⟩ rhs ty after →
      Outcome sig store store' k state ty rhs' after)
    (cur : store.current < store.fresh) (fresh : store.fresh ≤ k)
    (owned : Owned sig store.current k [] 0 .pure ⟨[], state⟩ (.letIn ann rhs body) ty after) :
    Outcome sig store store' k state ty (.letIn ann rhs' body) after := by
  have outer := owned.le
  have lt : store.current < k := Nat.lt_of_lt_of_le cur fresh
  cases owned with
  | letIn wf hrhs hbody =>
      rename_i middle scheme bound
      obtain ⟨t₀, inst₀⟩ := Scheme.InstanceIn.exists sig k scheme
      have h₀ := hrhs k (le_refl _) t₀ inst₀
      have eq := (held_nil h₀.le).1
      have middleUsages : middle.usages = [] := congrArg Held.usages eq
      have afterUsages : after.usages = [] := congrArg Held.usages (held_nil outer).1
      rw [eq] at hrhs hbody h₀
      rcases ih k state _ _ cur fresh h₀ with ⟨same, after₀, o₀, le₀⟩ |
        ⟨c, f, wf', count, live, used, _⟩
      · subst same
        have tags := tags_lt o₀.runtimeTyping
        obtain ⟨K, src, kK, source, all⟩ := all_instances (sig := sig) (rhs := rhs') wf lt tags
        have uniform : ∃ d : DbState, d.Le middle.db ∧ ∀ k', k ≤ k' → ∀ t,
            scheme.InstanceIn sig k' t →
              Owned sig store'.current k' [] 0 .pure ⟨[], state⟩ rhs' t ⟨[], d⟩ := by
          rcases ih K state _ _ cur (le_trans fresh kK) (hrhs K kK src source) with
            ⟨_, a, o, le⟩ | ⟨_, f, _⟩
          · have eqa := (held_nil o.le).1
            rw [eqa] at o
            exact ⟨a.db, le.2, all state ⟨[], a.db⟩ rfl o⟩
          · exact (Nat.succ_ne_self _ f.symm).elim
        obtain ⟨d, dle, instances⟩ := uniform
        have low : Held.Le (Held.bind (Usage.ofTy sig scheme.body) ⟨[], d⟩)
            (Held.bind (Usage.ofTy sig scheme.body) ⟨[], middle.db⟩) :=
          ⟨usages_le_refl _, dle⟩
        obtain ⟨body', le⟩ := hbody.lower low
        have len := body'.le.1.length_eq
        have shape : Held.carry (Held.bind (Usage.ofTy sig scheme.body) ⟨[], middle.db⟩)
            (Held.bind bound after) (Held.bind (Usage.ofTy sig scheme.body) ⟨[], d⟩) =
            Held.bind bound ⟨[], (Held.carry (Held.bind (Usage.ofTy sig scheme.body)
              ⟨[], middle.db⟩) (Held.bind bound after)
              (Held.bind (Usage.ofTy sig scheme.body) ⟨[], d⟩)).db⟩ := by
          have shape' : Held.bind bound after = ⟨[bound], after.db⟩ := by
            show (⟨bound :: after.usages, after.db⟩ : Held) = _
            rw [afterUsages]
          rw [shape']
          have one : ∀ u : Usage, [if u = bound then u else bound] = [bound] := fun u => by
            by_cases h : u = bound <;> simp [h]
          exact congrArg (fun us => (⟨us, _⟩ : Held)) (one _)
        rw [shape] at body' le
        refine .same (.letIn (middle := ⟨[], d⟩) wf instances body') ?_
        exact ⟨by rw [afterUsages]; exact .nil, le.2⟩
      · have middleUsed : middle.db = .used := congrArg Held.db used
        have final : after = ⟨[], .used⟩ := by
          have h1 := hbody.le.2
          change middle.db.Le after.db at h1
          rw [middleUsed] at h1
          rw [← used_le h1, ← afterUsages]
        refine .inr ⟨c, f, wf', count, live, final, fun k₁ le lt₁ => ?_⟩
        rw [middleUsed] at hbody hrhs
        obtain ⟨sameDb, moved⟩ := hbody.retarget (show DbState.used ≠ .live by decide)
          store'.current
        rw [final] at moved
        refine .letIn (middle := ⟨[], .used⟩) (Ty.Scoped.mono wf le (le_refl _) (le_refl _) (le_refl _)) (fun k' h t inst => ?_)
          (moved.mono_depth le)
        have hk : k ≤ k' := le_trans le h
        rcases ih k' state _ _ cur (le_trans fresh hk) (hrhs k' hk t inst) with
          ⟨same, _⟩ | ⟨_, _, _, _, _, _, o⟩
        · rw [same] at f; exact (Nat.succ_ne_self _ f.symm).elim
        · exact o k' (le_refl _) (Nat.lt_of_lt_of_le lt₁ h)

private theorem step_matchScrutinee {sig : Signature} {store store' : DbStore SemTy}
    {scrutinee scrutinee' : Elab} {branches : List (Pattern × Elab)}
    (ih : ∀ (k : Nat) (state : DbState) (ty : SemTy) (after : Held),
      store.current < store.fresh → store.fresh ≤ k →
      Owned sig store.current k [] 0 .pure ⟨[], state⟩ scrutinee ty after →
      Outcome sig store store' k state ty scrutinee' after)
    (cur : store.current < store.fresh) (fresh : store.fresh ≤ k)
    (owned : Owned sig store.current k [] 0 .pure ⟨[], state⟩ (.match scrutinee branches) ty
      after) :
    Outcome sig store store' k state ty (.match scrutinee' branches) after := by
  have outer := owned.le
  cases owned with
  | «match» hs found len notAffine ne pats binders hbranches drops =>
      rename_i type args middle decl branchAfter
      have eq := (held_nil hs.le).1
      have middleUsages : middle.usages = [] := congrArg Held.usages eq
      have afterUsages : after.usages = [] := congrArg Held.usages (held_nil outer).1
      rw [eq] at hs
      have start : ∀ (d : DbState) (us : List Usage),
          (⟨[], d⟩ : Held).bindAll us = ⟨us, d⟩ := fun d us => by simp [Held.bindAll]
      have middleStart : ∀ us, middle.bindAll us = ⟨us, middle.db⟩ := fun us => by
        simp [Held.bindAll, middleUsages]
      rcases ih k state _ _ cur fresh hs with ⟨same, after₁, o, le⟩ |
        ⟨c, f, wf', count, live, used, moved⟩
      · subst same
        have eq₁ := (held_nil o.le).1
        rw [eq₁] at o
        let us : Nat → List Usage := fun i =>
          ((branches[i]?.bind fun b => decl.ctors[b.1.ctor.index]?).map
            (·.fieldUsages sig)).getD []
        have usEq : ∀ i pattern body ctor, branches[i]? = some (pattern, body) →
            decl.ctors[pattern.ctor.index]? = some ctor → us i = ctor.fieldUsages sig := by
          intro i pattern body ctor get getCtor
          simp [us, get, getCtor]
        have low : ∀ i, Held.Le ⟨us i, after₁.db⟩ ⟨us i, middle.db⟩ :=
          fun i => ⟨usages_le_refl _, le.2⟩
        refine .same (.match (middle := ⟨[], after₁.db⟩) (after := after)
          (branchAfter := fun i => Held.carry ⟨us i, middle.db⟩ (branchAfter i)
            ⟨us i, after₁.db⟩) o found len notAffine ne pats binders ?_ ?_) (held_le_refl _)
        · intro i pattern body ctor get getCtor k' h hidden hl ok
          have branch := hbranches i pattern body ctor get getCtor k' h hidden hl ok
          rw [middleStart, ← usEq i pattern body ctor get getCtor] at branch
          rw [start, ← usEq i pattern body ctor get getCtor]
          exact (branch.lower (low i)).1
        · intro i pattern body ctor get getCtor
          have branch := hbranches i pattern body ctor get getCtor k (le_refl _)
            (List.replicate ctor.existentials (.prim .unit)) List.length_replicate
            (fun t h => by
              obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
              exact ⟨trivial, not_affine_prim, trivial⟩)
          rw [middleStart, ← usEq i pattern body ctor get getCtor] at branch
          exact held_le_trans (held_le_drop (branch.lower (low i)).2 _)
            (drops i pattern body ctor get getCtor)
      · have middleUsed : middle.db = .used := congrArg Held.db used
        have afterUsed : after.db = .used := by
          obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ ne
          obtain ⟨i, get⟩ := List.getElem?_of_mem hb
          have idx := (pats b.1 (List.mem_map_of_mem hb)).2
          have getCtor := List.getElem?_eq_getElem idx
          have branch := hbranches i b.1 b.2 _ get getCtor k (le_refl _)
            (List.replicate _ (.prim .unit)) List.length_replicate
            (fun t h => by
              obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
              exact ⟨trivial, not_affine_prim, trivial⟩)
          have h1 := branch.le.2
          change middle.db.Le (branchAfter i).db at h1
          rw [middleUsed] at h1
          have h2 : (branchAfter i).db.Le after.db := (drops i b.1 b.2 _ get getCtor).2
          rw [used_le h1] at h2
          exact used_le h2
        have final : after = ⟨[], .used⟩ := by rw [← afterUsed, ← afterUsages]
        refine .inr ⟨c, f, wf', count, live, final, fun k₁ le lt => ?_⟩
        rw [final] at drops
        refine .match (middle := ⟨[], .used⟩) (branchAfter := branchAfter) (moved k₁ le lt)
          found len notAffine ne pats binders ?_ drops
        intro i pattern body ctor get getCtor k' h hidden hl ok
        have branch := hbranches i pattern body ctor get getCtor k' (le_trans le h) hidden hl ok
        rw [middleStart, middleUsed] at branch
        rw [start]
        exact (branch.retarget (show DbState.used ≠ .live by decide) store'.current).2

private theorem owned_step {sig : Signature} {store store' : DbStore SemTy} {expr next : Elab}
    (step : Eval.Step store expr store' next) :
    store.WF sig → RowsIn store expr → ∀ (k : Nat) (state : DbState) (ty : SemTy) (after : Held),
      store.current < store.fresh → store.fresh ≤ k →
      Owned sig store.current k [] 0 .pure ⟨[], state⟩ expr ty after →
      Outcome sig store store' k state ty next after := by
  induction step with
  | beta value =>
      intro _ _ k state ty after cur fresh owned
      obtain ⟨after', h, le⟩ := step_beta value (Nat.lt_of_lt_of_le cur fresh) owned
      exact .same h le
  | @appFunction store function store' function' argument lent via hstep ih =>
      intro wf rows k state ty after cur fresh owned
      have rowsF : RowsIn store function :=
        fun e r h => rows e r (by rw [entityRows_app]; exact List.mem_append_left _ h)
      cases owned with
      | app hf ha hmode hcall =>
          have eq := (held_nil hf.le).1
          rw [eq] at hf ha
          rcases ih wf rowsF k state _ _ cur fresh hf with ⟨rfl, after₁, h, le⟩ |
            ⟨c, f, wf', count, live, used, h⟩
          · obtain ⟨moved, le'⟩ := ha.lower le
            exact .same (.app h moved hmode
              (callOk_le hcall le' (waiting_step hstep))) le'
          · have middleUsed := congrArg Held.db used
            simp only at middleUsed
            rw [middleUsed] at hf ha
            obtain ⟨afterUsed, moved⟩ := ha.retarget (by simp) store'.current
            have final : after = ⟨[], .used⟩ := by
              have := (held_nil ha.le).1
              rw [this, afterUsed]
            refine .inr ⟨c, f, wf', count, live, final, fun k₁ le lt => ?_⟩
            rw [final] at moved hcall
            refine .app (h k₁ le lt) (moved.mono_depth le) hmode ?_
            rcases hcall with ⟨w, read⟩ | reads
            · refine .inl ⟨waiting_step hstep w, ?_⟩
              cases read with
              | pure => exact .pure
              | caller => exact .caller
              | var => exact absurd ‹([] : Ctx Empty)[_]? = some _› (by simp)
              | db => exact .db (Nat.lt_of_lt_of_le (by assumption) (by assumption))
            · refine .inr ?_
              cases reads with
              | pure => exact .pure
              | caller => exact .caller
              | var _ lt => exact absurd lt (Nat.not_lt_zero _)
              | live => exact absurd ‹DbState.used = DbState.live› (by decide)
      | appLend hf hasDb lends hcall le =>
          have eq := (held_nil hf.le).1
          have middleLive := (lends_live lends).1
          rw [eq, middleLive] at hf lends hcall le
          rcases ih wf rowsF k state _ _ cur fresh hf with ⟨rfl, after₁, h, le₁⟩ |
            ⟨_, _, _, _, _, used, _⟩
          · have e1 := (held_nil h.le).1
            have live1 : after₁.db = .live := db_live_of_le le₁.2 rfl
            rw [e1, live1] at h
            exact .same (.appLend h hasDb lends
              (callOk_le hcall (held_le_refl _) (waiting_step hstep)) le) (held_le_refl _)
          · cases used
      | appWaiting => cases hstep
      | appAt hf hasDb passes hcall =>
          have eq := (held_nil hf.le).1
          cases passes with
          | var _ lt => exact absurd lt (Nat.not_lt_zero _)
          | live live lt =>
              rw [eq, live] at hf hcall ⊢
              rcases ih wf rowsF k state _ _ cur fresh hf with ⟨rfl, after₁, h, le₁⟩ |
                ⟨_, _, _, _, _, used, _⟩
              · have e1 := (held_nil h.le).1
                have live1 : after₁.db = .live := db_live_of_le le₁.2 rfl
                rw [e1, live1] at h
                exact .same (.appAt h hasDb (.live rfl lt)
                  (callOk_le hcall (held_le_refl _) (waiting_step hstep))) (held_le_refl _)
              · cases used
  | @appArgument function store argument store' argument' lent via value hstep ih =>
      intro wf rows k state ty after cur fresh owned
      have rowsA : RowsIn store argument :=
        fun e r h => rows e r (by rw [entityRows_app]; exact List.mem_append_right _ h)
      cases owned with
      | app hf ha hmode hcall =>
          have eq := (held_nil hf.le).1
          have stateLe := (held_nil hf.le).2
          rw [eq] at hf ha
          rcases ih wf rowsA k _ _ _ cur fresh ha with ⟨rfl, after₁, h, le⟩ |
            ⟨c, f, wf', count, live, used, h⟩
          · exact .same (.app hf h hmode (callOk_le hcall le id)) le
          · rw [live] at hf stateLe
            have stateLive : state = .live := by
              rcases stateLe with h | ⟨_, h⟩
              · exact h
              · cases h
            have holds : function.holdsDb = false := by
              cases hh : function.holdsDb with
              | false => rfl
              | true =>
                  have := (Owned.value_holds value hh hf).2.1
                  cases this
            refine .inr ⟨c, f, wf', count, stateLive, used, fun k₁ le lt => ?_⟩
            have moved := (Owned.value_free value holds hf store'.current .live).mono_depth le
            refine .app moved (h k₁ le lt) hmode ?_
            rw [used] at hcall
            rcases hcall with ⟨w, read⟩ | reads
            · refine .inl ⟨w, ?_⟩
              cases read with
              | pure => exact .pure
              | caller => exact .caller
              | var => exact absurd ‹([] : Ctx Empty)[_]? = some _› (by simp)
              | db => exact .db (Nat.lt_of_lt_of_le (by assumption) (by assumption))
            · refine .inr ?_
              cases reads with
              | pure => exact .pure
              | caller => exact .caller
              | var _ lt => exact absurd lt (Nat.not_lt_zero _)
              | live => exact absurd ‹DbState.used = DbState.live› (by decide)
      | appLend _ _ lends _ _ =>
          cases lends with
          | var get => simp at get
          | live => cases hstep
          | inside => cases hstep
      | appWaiting => cases hstep
      | appAt _ _ passes _ =>
          cases passes with
          | var _ lt => exact absurd lt (Nat.not_lt_zero _)
          | live => cases hstep
  | primOp eval =>
      intro _ _ k state ty after _ _ owned
      exact .same (owned_eval eval owned.runtimeTyping _) owned.le
  | @field tag value store entity column row lent via current found =>
      intro wf _ k state ty after _ _ owned
      have typing := owned.runtimeTyping
      cases typing with
      | app hop ha _ =>
          cases hop with
          | primOp scheme inst =>
              simp only [PrimOp.scheme] at scheme
              have hasDb := dbOp_scheme_hasDb scheme
              simp only [DbOp.scheme, if_pos hasDb] at scheme
              obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp scheme
              have hdecl : ∃ decl, sig.entity? entity = some decl ∧
                  decl.columns[column]? = some c := by
                unfold Signature.column? at hc
                cases hd : sig.entity? entity with
                | none => simp [hd] at hc
                | some d => simp [hd] at hc; exact ⟨d, rfl, hc⟩
              obtain ⟨decl, hdecl, hcolumn⟩ := hdecl
              obtain ⟨args, effects, modes, l1, l2, l3, _, _, _, eq⟩ := inst
              obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp l1
              cases List.eq_nil_of_length_eq_zero l2
              cases List.eq_nil_of_length_eq_zero l3
              change Ty.arrow (Ty.app (.con entity) x) _ _ (c.instantiate [x] [] []) =
                Ty.arrow _ _ _ _ at eq
              rw [Ty.arrow.injEq] at eq
              obtain ⟨rfl, -, -, rfl⟩ := eq
              have tagged : x = .rigid tag ∧ tag < k := by
                generalize h : Ty.app (.con entity) x = t at ha
                cases ha with
                | entity _ lt =>
                    simp only [Ty.entity, Ty.app.injEq] at h
                    exact ⟨h.2, lt⟩
              obtain ⟨rfl, lt⟩ := tagged
              obtain ⟨c', hc', stored⟩ := column_value wf found hdecl
              rw [hcolumn] at hc'; cases hc'
              obtain ⟨_, _, notAffine⟩ :=
                (Signature.entity?_eq_some hdecl).2 c (List.mem_of_getElem? hcolumn)
              have data : (value.retag tag).IsData := by
                have : ∀ {e : Elab}, e.IsData → (e.retag tag).IsData := by
                  intro e h
                  induction h with
                  | lit => simpa only [Expr.retag] using Expr.IsData.lit
                  | entity => simpa only [Expr.retag] using Expr.IsData.entity
                  | ctor => simpa only [Expr.retag] using Expr.IsData.ctor
                  | app _ _ ihf iha =>
                      obtain ⟨v', eq⟩ := retag_app (tag := tag) _ _ _ _
                      rw [eq]; exact .app ihf iha
                exact this stored.isData
              refine .same (Expr.IsData.owned data ?_ (stored.typed k tag lt) _ _) owned.le
              rw [Ty.affine_instantiate]
              · exact notAffine
              · intro a h
                rw [List.mem_singleton] at h; subst h
                simp [Ty.Affine, Ty.head?]
  | id =>
      intro _ _ k state ty after _ _ owned
      have typing := owned.runtimeTyping
      cases typing with
      | app hop _ _ =>
          cases hop with
          | primOp scheme inst =>
              simp only [PrimOp.scheme] at scheme
              have hasDb := dbOp_scheme_hasDb scheme
              simp only [DbOp.scheme, if_pos hasDb] at scheme
              obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp scheme
              obtain ⟨args, effects, modes, _, _, _, _, _, _, eq⟩ := inst
              have : ty = .prim .int := by
                simp only [Scheme.inst, Ty.instantiate, Ty.subst, Ty.arrow.injEq] at eq
                exact eq.2.2.2.symm
              subst this
              exact .same .lit owned.le
  | @fold tag init function store entity lent₁ via₁ lent₂ via₂ lent₃ via₃ current vinit vfun =>
      intro _ _ k state ty after cur fresh owned
      have lt : store.current < k := Nat.lt_of_lt_of_le cur fresh
      subst current
      exact .same (owned_fold (count := store.count entity) lt vinit vfun owned).1
        (owned_fold (count := store.count entity) lt vinit vfun owned).2
  | @persist tag draft store' store lent via lent' via' current vdraft persisted =>
      intro wf rows k state ty after _ _ owned
      subst current
      exact step_persist wf vdraft (fun e r h => rows e r (by
        simp only [entityRows_app, List.mem_append]; exact .inl (.inr h))) persisted owned
  | matchScrutinee hstep ih =>
      intro wf rows k state ty after cur fresh owned
      exact step_matchScrutinee (ih wf fun e r h => rows e r (by
        simp only [Expr.entityRows, List.mem_append]; exact .inl h)) cur fresh owned
  | matchCtor value spine found =>
      intro _ _ k state ty after _ _ owned
      obtain ⟨after', h, le⟩ := step_matchCtor value spine found owned
      exact .same h le
  | letRhs hstep ih =>
      intro wf rows k state ty after cur fresh owned
      exact step_letRhs (ih wf fun e r h => rows e r (by
        simp only [Expr.entityRows, List.mem_append]; exact .inl h)) cur fresh owned
  | letValue value =>
      intro _ _ k state ty after _ _ owned
      obtain ⟨after', h, le⟩ := step_letValue value owned
      exact .same h le
  | fixUnfold =>
      intro _ _ k state ty after _ _ owned
      obtain ⟨after', h, le⟩ := owned_fix owned
      exact .same h le
/-! ### The rows of the next program -/

private theorem next_rows {sig : Signature} {store store' : DbStore SemTy} {expr next : Elab}
    (step : Eval.Step store expr store' next) (wf : store.WF sig) :
    ∀ p ∈ next.entityRows, p ∈ expr.entityRows ∨ p.2 < store.count p.1 := by
  induction step with
  | beta _ =>
      intro p h
      rcases substAt_rows (show p ∈ (Expr.substAt _ 0 _).entityRows from h) with h | h
      · exact .inl (by
          rw [entityRows_app, List.mem_append]
          exact .inl (by simpa only [Expr.entityRows] using h))
      · exact .inl (by rw [entityRows_app, List.mem_append]; exact .inr h)
  | appFunction _ ih =>
      intro p h
      rw [entityRows_app, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (ih wf p h).imp_left .inl
      · exact .inl (.inr h)
  | appArgument _ _ ih =>
      intro p h
      rw [entityRows_app, List.mem_append] at h ⊢
      rcases h with h | h
      · exact .inl (.inl h)
      · exact (ih wf p h).imp_left .inr
  | primOp eval =>
      intro p h
      unfold PrimOp.eval at eval
      split at eval <;> cases eval <;> simp [Eval.boolValue, Expr.entityRows] at h
  | field _ found =>
      intro p h
      rw [retag_rows] at h
      right
      unfold DbStore.column? at found
      rename_i tag value store entity column row _ _ _
      cases hrows : store.rows[entity]? with
      | none => simp [hrows] at found
      | some table =>
          cases hrow : table[row]? with
          | none => simp [hrows, hrow] at found
          | some items =>
              simp [hrows, hrow] at found
              have mem := List.mem_of_getElem? hrow
              obtain ⟨d, _, all⟩ := wf entity table hrows (fun h => by simp [h] at mem)
              have columns := all items mem
              obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp found
              have lt' : column < d.columns.length := columns.length_eq ▸ lt
              have typed := columns.get lt' lt
              simp only [List.get_eq_getElem, eq] at typed
              exact typed.links _ _ h
  | id => intro p h; simp [Expr.entityRows] at h
  | fold _ _ _ =>
      intro p h
      rcases foldRows_rows h with h | h | ⟨e, lt⟩
      · exact .inl (by simp only [entityRows_app, List.mem_append]; exact .inr h)
      · exact .inl (by simp only [entityRows_app, List.mem_append]; exact .inl (.inr h))
      · exact .inr (e ▸ lt)
  | persist _ _ _ => intro p h; simp [Expr.entityRows] at h
  | matchScrutinee _ ih =>
      intro p h
      simp only [Expr.entityRows, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (ih wf p h).imp_left .inl
      · exact .inl (.inr h)
  | matchCtor _ spine found =>
      intro p h
      left
      simp only [Expr.entityRows, List.mem_append, mem_entityRowsBranches]
      rcases substMany_rows h with h | ⟨f, hf, h⟩
      · obtain ⟨i, pattern, get, _⟩ := findBranch_some found
        exact .inr ⟨_, List.mem_of_getElem? get, h⟩
      · exact .inl (spine_rows f (by rw [spine]; exact hf) h)
  | letRhs _ ih =>
      intro p h
      simp only [Expr.entityRows, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (ih wf p h).imp_left .inl
      · exact .inl (.inr h)
  | letValue _ =>
      intro p h
      left
      simp only [Expr.entityRows, List.mem_append]
      rcases substAt_rows (show p ∈ (Expr.substAt _ 0 _).entityRows from h) with h | h
      · exact .inr h
      · exact .inl h
  | fixUnfold =>
      intro p h
      left
      rcases substAt_rows (show p ∈ (Expr.substAt _ 0 _).entityRows from h) with h | h
      · simpa only [Expr.entityRows] using h
      · exact h

/-! ### Progress -/

private theorem db_form {sig : Signature} {expr : Elab} (hasDb : sig.HasDb)
    (value : Eval.Value expr) (typing : RuntimeTyping sig k [] eff expr (Ty.db version)) :
    ∃ tag, expr = .versioned (.db tag) ∧ version = .rigid tag := by
  have shape : Ty.db version = Ty.apps (.con 1) [version] := rfl
  rcases value_form value typing with ⟨l, _, h⟩ | ⟨d, m, e, c, h⟩ |
    ⟨ref, args, hidden, decl, ctor, _, hd, hc, h, _⟩ | ⟨e', row, tag, _, h, ent, _⟩ |
    ⟨tag, rfl, h, _⟩ | ⟨v, op, h, _⟩
  · rw [shape] at h; cases l <;> exact absurd h Ty.apps_con_ne_prim
  · rw [shape] at h; exact absurd h Ty.apps_con_ne_arrow
  · rw [shape] at h
    obtain ⟨eq, _⟩ := Ty.apps_con_inj h
    rw [← eq] at hd
    rw [db_noCtors hasDb hd] at hc
    simp at hc
  · simp only [Ty.entity, Ty.db, Ty.app.injEq, Ty.con.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact (sig_of_entity ent hasDb.1).elim
  · simp only [Ty.db, Ty.app.injEq, true_and] at h
    exact ⟨tag, rfl, h⟩
  · simp [Ty.db, Ty.draft] at h

private theorem spine_one {expr : Elab} {head a : Elab} (spine : expr.spine = (head, [a]))
    (atom : head.spine = (head, [])) : ∃ p v, expr = .app head a p v := by
  cases expr with
  | app f a' p v =>
      have h : (f.spine.1, f.spine.2 ++ [a']) = (head, [] ++ [a]) := spine
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
      obtain ⟨hf, hb⟩ := List.append_inj' h2 rfl
      cases hb
      cases f with
      | app g x q w =>
          have : g.spine.2 ++ [x] = [] := hf
          simp at this
      | _ => cases h1; exact ⟨_, _, rfl⟩
  | _ => cases spine

private theorem lit_int {sig : Signature} {expr : Elab} (value : Eval.Value expr)
    (typing : RuntimeTyping sig k [] eff expr (.prim .int)) : ∃ n, expr = .lit (.int n) := by
  obtain ⟨l, rfl, h⟩ := lit_form value typing
  cases l with
  | int n => exact ⟨n, rfl⟩
  | unit => cases h
  | char => cases h

private theorem lit_char {sig : Signature} {expr : Elab} (value : Eval.Value expr)
    (typing : RuntimeTyping sig k [] eff expr (.prim .char)) : ∃ c, expr = .lit (.char c) := by
  obtain ⟨l, rfl, h⟩ := lit_form value typing
  cases l with
  | char c => exact ⟨c, rfl⟩
  | unit => cases h
  | int => cases h

/-- A value applied to a value is a value, or a redex that can be contracted. -/
private theorem redex {sig : Signature} {store : DbStore SemTy} {function argument : Elab}
    {passing : SemMode} {via : Via (Expr SemTy)} {d r : SemTy} {m : SemMode} {effect : SemEff}
    (wf : store.WF sig) (vf : Eval.Value function) (va : Eval.Value argument)
    (rowsF : RowsIn store function) (rowsA : RowsIn store argument)
    (tf : RuntimeTyping sig k [] .pure function (.arrow d m effect r))
    (ta : RuntimeTyping sig k [] .pure argument d)
    (reads : ¬ function.Waiting → effect = .pure ∨ effect = .reads (.rigid store.current))
    (current : ∀ t, argument = .versioned (.db t) → t = store.current) :
    Eval.Value (.app function argument passing via) ∨
      ∃ store' next, Eval.Step store (.app function argument passing via) store' next := by
  have args := value_args vf
  have values : ∀ a ∈ function.spine.2 ++ [argument], Eval.Value a := fun a h => by
    rcases List.mem_append.mp h with h | h
    · exact args a h
    · rw [List.mem_singleton] at h; subst h; exact va
  have spineApp : ∀ head, function.spine.1 = head →
      (Expr.app function argument passing via).spine =
        (head, function.spine.2 ++ [argument]) := fun head h => by rw [← h]; rfl
  rcases value_head vf with ⟨l, rfl⟩ | ⟨p, mode, body, rfl⟩ | ⟨op, head, short⟩ | ⟨ref, head⟩ |
    ⟨v, rfl⟩
  · generalize h : (Ty.arrow d m effect r : SemTy) = t at tf
    cases tf
    cases l <;> cases h
  · exact .inr ⟨_, _, .beta va⟩
  · cases arity : op.arity with
    | none => exact .inl (.draft (spineApp _ head) arity values)
    | some n =>
        have lt := short n arity
        by_cases more : function.spine.2.length + 1 < n
        · exact .inl (.primOp (spineApp _ head) arity (by simpa using more) values)
        have full : function.spine.2.length + 1 = n := by omega
        have notWaiting : ¬ function.Waiting := by
          rintro ⟨op', ops, ar, spine, ha, h⟩
          rw [spine] at head full
          cases head
          rw [arity] at ha
          cases ha
          exact more (by rw [spine]; exact h)
        obtain ⟨headTy, domains, h1, h2, h3⟩ := spine_typing tf
        rw [head] at h1
        have spine : function.spine = (.primOp op, function.spine.2) := by rw [← head]
        cases h1 with
        | primOp found inst =>
          cases op with
          | intAdd | intSub =>
              cases arity
              obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp
                (show function.spine.2.length = 1 by omega)
              rw [hx] at h3 spine args
              cases found
              cases Scheme.instanceIn_mono.mp inst
              cases h3 with
              | cons tx h3 =>
                cases h3
                cases h2 with
                | cons h2 =>
                  cases h2
                  obtain ⟨pp, vv, rfl⟩ := spine_one spine rfl
                  obtain ⟨n₁, rfl⟩ := lit_int (args x (by simp)) tx
                  obtain ⟨n₂, rfl⟩ := lit_int va ta
                  exact .inr ⟨_, _, .primOp rfl⟩
          | intLt =>
              cases arity
              obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp
                (show function.spine.2.length = 1 by omega)
              rw [hx] at h3 spine args
              simp only [PrimOp.scheme] at found
              split at found
              · cases found
                cases Scheme.instanceIn_mono.mp inst
                cases h3 with
                | cons tx h3 =>
                  cases h3
                  cases h2 with
                  | cons h2 =>
                    cases h2
                    obtain ⟨pp, vv, rfl⟩ := spine_one spine rfl
                    obtain ⟨n₁, rfl⟩ := lit_int (args x (by simp)) tx
                    obtain ⟨n₂, rfl⟩ := lit_int va ta
                    exact .inr ⟨_, _, .primOp rfl⟩
              · cases found
          | charLt =>
              cases arity
              obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp
                (show function.spine.2.length = 1 by omega)
              rw [hx] at h3 spine args
              simp only [PrimOp.scheme] at found
              split at found
              · cases found
                cases Scheme.instanceIn_mono.mp inst
                cases h3 with
                | cons tx h3 =>
                  cases h3
                  cases h2 with
                  | cons h2 =>
                    cases h2
                    obtain ⟨pp, vv, rfl⟩ := spine_one spine rfl
                    obtain ⟨n₁, rfl⟩ := lit_char (args x (by simp)) tx
                    obtain ⟨n₂, rfl⟩ := lit_char va ta
                    exact .inr ⟨_, _, .primOp rfl⟩
              · cases found
          | db op =>
              simp only [PrimOp.scheme] at found
              have hasDb := dbOp_scheme_hasDb found
              simp only [DbOp.scheme, if_pos hasDb] at found
              obtain ⟨sargs, effects, modes, l1, l2, l3, _, _, _, eq⟩ := inst
              cases op with
              | assign => cases arity
              | insert => cases arity
              | andThen => cases arity
              | field entity column =>
                  cases arity
                  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp found
                  have nil : function.spine.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
                  rw [nil] at h3
                  cases h3
                  have headEq := h2.nil_inv
                  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp l1
                  cases List.eq_nil_of_length_eq_zero l2
                  cases List.eq_nil_of_length_eq_zero l3
                  rw [headEq] at eq
                  change Ty.arrow (Ty.entity entity x) .borrow (.reads x)
                    (c.instantiate [x] [] []) = Ty.arrow d m effect r at eq
                  rw [Ty.arrow.injEq] at eq
                  obtain ⟨rfl, -, rfl, -⟩ := eq
                  have version : x = .rigid store.current := by
                    rcases reads notWaiting with h | h
                    · cases h
                    · exact Eff.reads.inj h
                  subst version
                  have hdecl : ∃ decl, sig.entity? entity = some decl ∧
                      decl.columns[column]? = some c := by
                    unfold Signature.column? at hc
                    cases hd : sig.entity? entity with
                    | none => simp [hd] at hc
                    | some d => simp [hd] at hc; exact ⟨d, rfl, hc⟩
                  obtain ⟨decl, hdecl, hcolumn⟩ := hdecl
                  obtain ⟨row, tag, rfl, h, _, rowLt⟩ := entity_rows_in (entity := entity)
                    (version := .rigid store.current) hasDb va rowsA (by rw [hdecl]; rfl) ta
                  cases h
                  have isSome : ∃ value, store.column? entity row column = some value := by
                    have countEq := count_getD store entity
                    cases hrows : store.rows[entity]? with
                    | none =>
                        rw [countEq, hrows] at rowLt
                        simp at rowLt
                    | some table =>
                        rw [hrows, Option.getD_some] at countEq
                        have lt : row < table.length := countEq ▸ rowLt
                        obtain ⟨d', hd, all⟩ := wf entity table hrows (fun h => by simp [h] at lt)
                        rw [hdecl] at hd; cases hd
                        have len := (all _ (List.getElem_mem lt)).length_eq
                        have colLt : column < table[row].length :=
                          len ▸ (List.getElem?_eq_some_iff.mp hcolumn).1
                        exact ⟨table[row][column], by simp [DbStore.column?, hrows, lt, colLt]⟩
                  obtain ⟨value, found'⟩ := isSome
                  have bare : function = .primOp (.db (.field entity column)) := by
                    cases function with
                    | app g x q w => change g.spine.2 ++ [x] = [] at nil; simp at nil
                    | primOp o => cases head; rfl
                    | _ => cases head
                  subst bare
                  exact .inr ⟨_, _, .field rfl found'⟩
              | id entity =>
                  cases arity
                  obtain ⟨decl, hd, rfl⟩ := Option.map_eq_some_iff.mp found
                  have nil : function.spine.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
                  rw [nil] at h3
                  cases h3
                  have headEq := h2.nil_inv
                  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp l1
                  cases List.eq_nil_of_length_eq_zero l2
                  cases List.eq_nil_of_length_eq_zero l3
                  rw [headEq] at eq
                  change Ty.arrow (Ty.entity entity x) .borrow .pure (.prim .int) =
                    Ty.arrow d m effect r at eq
                  rw [Ty.arrow.injEq] at eq
                  obtain ⟨rfl, -, -, -⟩ := eq
                  obtain ⟨row, tag, rfl, _⟩ := entity_rows_in (entity := entity)
                    (version := x) hasDb va rowsA (by rw [hd]; rfl) ta
                  have bare : function = .primOp (.db (.id entity)) := by
                    cases function with
                    | app g x q w => change g.spine.2 ++ [x] = [] at nil; simp at nil
                    | primOp o => cases head; rfl
                    | _ => cases head
                  subst bare
                  exact .inr ⟨_, _, .id⟩
              | fold entity =>
                  cases arity
                  obtain ⟨decl, hd, rfl⟩ := Option.map_eq_some_iff.mp found
                  obtain ⟨x, init, two⟩ := List.length_eq_two.mp
                    (show function.spine.2.length = 2 by omega)
                  rw [two] at h3 spine args
                  obtain ⟨y, z, rfl⟩ := List.length_eq_two.mp l1
                  cases List.eq_nil_of_length_eq_zero l2
                  cases List.eq_nil_of_length_eq_zero l3
                  change Ty.arrow (Ty.db y) .borrow .pure (.arrow z .borrow (.reads y)
                    (.arrow (.arrow (Ty.entity entity y) .borrow (.reads y)
                      (.arrow z .borrow (.reads y) z)) .borrow (.reads y) z)) = _ at eq
                  subst eq
                  cases h3 with
                  | cons tx h3 =>
                    cases h3 with
                    | cons ti h3 =>
                      cases h3
                      cases h2 with
                      | cons h2 =>
                        cases h2 with
                        | cons h2 =>
                          have last := h2.nil_inv
                          rw [Ty.arrow.injEq] at last
                          obtain ⟨-, -, rfl, -⟩ := last
                          have version : y = .rigid store.current := by
                            rcases reads notWaiting with h | h
                            · cases h
                            · exact Eff.reads.inj h
                          subst version
                          obtain ⟨tag, rfl, h⟩ := db_form hasDb (args x (by simp)) tx
                          cases h
                          have atom : (Expr.primOp (.db (.fold entity)) : Elab).spine =
                              (.primOp (.db (.fold entity)), []) := rfl
                          obtain ⟨p₁, v₁, p₂, v₂, rfl⟩ := spine_two spine atom
                          exact .inr ⟨_, _, .fold rfl (args init (by simp)) va⟩
              | persist =>
                  cases arity
                  cases found
                  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp
                    (show function.spine.2.length = 1 by omega)
                  rw [hx] at h3 spine args
                  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp l1
                  cases List.eq_nil_of_length_eq_zero l2
                  cases List.eq_nil_of_length_eq_zero l3
                  change Ty.arrow (Ty.draft y) .borrow .pure
                    (.arrow (Ty.db y) .own .pure .anyDb) = _ at eq
                  subst eq
                  cases h3 with
                  | cons tx h3 =>
                    cases h3
                    cases h2 with
                    | cons h2 =>
                      have last := h2.nil_inv
                      rw [Ty.arrow.injEq] at last
                      obtain ⟨rfl, -, -, -⟩ := last
                      obtain ⟨tag, rfl, h⟩ := db_form hasDb va ta
                      have tagEq := current tag rfl
                      subst tagEq h
                      obtain ⟨pp, vv, rfl⟩ := spine_one spine rfl
                      have rowsX : RowsIn store x := fun e r h => rowsF e r (by
                        rw [entityRows_app, List.mem_append]; exact .inr h)
                      obtain ⟨store₁, applied, _⟩ := applyDraft_form hasDb _ x rfl store wf
                        (args x (by simp)) rowsX tx
                      have persisted : ∃ store', store.persist x = some store' := by
                        simp [DbStore.persist, applied]
                      obtain ⟨store', persisted⟩ := persisted
                      exact .inr ⟨_, _, .persist rfl (args x (by simp)) persisted⟩
  · exact .inl (.ctor (spineApp _ head) values)
  · generalize h : (Ty.arrow d m effect r : SemTy) = t at tf
    cases tf <;> cases h

private theorem letIn_rhs {sig : Signature} {ann : Option (PolyAnn SemTy)} {rhs body : Elab}
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ (.letIn ann rhs body) ty after) :
    ∃ t a, Owned sig cur k [] 0 .pure ⟨[], state⟩ rhs t a := by
  cases owned with
  | letIn _ hrhs _ =>
      obtain ⟨t, inst⟩ := Scheme.InstanceIn.exists sig k _
      exact ⟨t, _, hrhs k (le_refl _) t inst⟩

private theorem match_parts {sig : Signature} {scrutinee : Elab}
    {branches : List (Pattern × Elab)}
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ (.match scrutinee branches) ty after) :
    ∃ (type : DeclId) (args : List SemTy) (decl : DataDecl) (a : Held),
      Owned sig cur k [] 0 .pure ⟨[], state⟩ scrutinee (Ty.apps (.con type) args) a ∧
      sig.data? type = some decl ∧ branches ≠ [] ∧
      (∀ pattern ∈ branches.map (·.1),
        pattern.ctor.type = type ∧ pattern.ctor.index < decl.ctors.length) := by
  cases owned with
  | «match» hs found _ _ ne pats => exact ⟨_, _, _, _, hs, found, ne, pats⟩

private theorem progress_aux {sig : Signature} {store : DbStore SemTy} (wf : store.WF sig)
    (lt : store.current < k) (expr : Elab) :
    RowsIn store expr → Exhaustive sig expr → ∀ (state : DbState) (ty : SemTy) (after : Held),
      Owned sig store.current k [] 0 .pure ⟨[], state⟩ expr ty after →
      Eval.Value expr ∨ ∃ store' next, Eval.Step store expr store' next := by
  induction expr using Expr.induction with
  | lit => intros; exact .inl .lit
  | ctor => intros; exact .inl (.ctor rfl (fun _ h => nomatch h))
  | versioned => intros; exact .inl .versioned
  | lambda => intros; exact .inl .lambda
  | primOp op =>
      intros
      cases arity : op.arity with
      | none => exact .inl (.draft rfl arity (fun _ h => nomatch h))
      | some n =>
          refine .inl (.primOp rfl arity ?_ (fun _ h => nomatch h))
          cases op with
          | intAdd | intSub | intLt | charLt => cases arity; decide
          | db op => cases op <;> cases arity <;> decide
  | var index =>
      intro _ _ state ty after owned
      cases owned with
      | varFree get => simp at get
      | varConsume get => simp at get
  | fix self body => intros; exact .inr ⟨_, _, .fixUnfold⟩
  | letIn ann rhs body ihr _ =>
      intro rows exhaustive state ty after owned
      cases exhaustive with
      | letIn exRhs _ =>
          obtain ⟨t, a, h⟩ := letIn_rhs owned
          rcases ihr (fun e r m => rows e r (by
              simp only [Expr.entityRows, List.mem_append]; exact .inl m)) exRhs _ _ _ h with
            value | ⟨_, _, step⟩
          · exact .inr ⟨_, _, .letValue value⟩
          · exact .inr ⟨_, _, .letRhs step⟩
  | «match» scrutinee branches ihs _ =>
      intro rows exhaustive state ty after owned
      cases exhaustive with
      | «match» exScrutinee _ covers =>
          obtain ⟨type, args, decl, a, hs, found, ne, pats⟩ := match_parts owned
          rcases ihs (fun e r m => rows e r (by
              simp only [Expr.entityRows, List.mem_append]; exact .inl m)) exScrutinee
              _ _ _ hs with value | ⟨_, _, step⟩
          · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ ne
            have memPattern : b.1 ∈ branches.map (·.1) := List.mem_map_of_mem hb
            have nonempty : decl.ctors ≠ [] := by
              intro h
              have := (pats _ memPattern).2
              rw [h] at this
              exact Nat.not_lt_zero _ this
            obtain ⟨index, ctor, hidden, fields, getCtor, spine, _⟩ :=
              Owned.data_value value found nonempty hs
            have covered : (⟨type, index⟩ : CtorRef) ∈ branches.map (·.1.ctor) := by
              have h := covers b.1.ctor (List.mem_map.mpr ⟨b, hb, rfl⟩) decl (by
                  rw [(pats _ memPattern).1]; exact (Signature.data?_eq_some found).1) index
                (List.getElem?_eq_some_iff.mp getCtor).1
              rwa [(pats _ memPattern).1] at h
            obtain ⟨c, hc, hcref⟩ := List.mem_map.mp covered
            have : ∃ body, Expr.findBranch ⟨type, index⟩ branches = some body := by
              unfold Expr.findBranch
              cases h : branches.find? (·.1.ctor == ⟨type, index⟩) with
              | none =>
                  have := List.find?_eq_none.mp h c hc
                  simp [hcref] at this
              | some x => exact ⟨x.2, rfl⟩
            obtain ⟨body, branch⟩ := this
            exact .inr ⟨_, _, .matchCtor value spine branch⟩
          · exact .inr ⟨_, _, .matchScrutinee step⟩
  | app function argument passing via ihf iha _ =>
      intro rows exhaustive state ty after owned
      have rowsF : RowsIn store function :=
        fun e r h => rows e r (by rw [entityRows_app]; exact List.mem_append_left _ h)
      have rowsA : RowsIn store argument :=
        fun e r h => rows e r (by rw [entityRows_app]; exact List.mem_append_right _ h)
      cases exhaustive with
      | app exF exA =>
          have ihF := ihf rowsF exF
          have ihA := iha rowsA exA
          have reading : ∀ {held effect}, CallOk sig store.current k [] 0 .pure held function
              effect → ¬ function.Waiting →
              effect = .pure ∨ effect = .reads (.rigid store.current) := by
            intro held effect ok notWaiting
            rcases ok with ⟨w, _⟩ | reads
            · exact absurd w notWaiting
            · cases reads with
              | pure => exact .inl rfl
              | caller => exact .inl rfl
              | var _ lt => exact absurd lt (Nat.not_lt_zero _)
              | live => exact .inr rfl
          cases owned with
          | app hf ha _ call =>
              rcases ihF _ _ _ hf with vf | ⟨_, _, step⟩
              · have typing := hf.runtimeTyping
                rw [(held_nil hf.le).1] at ha
                rcases ihA _ _ _ ha with va | ⟨_, _, step⟩
                · refine redex wf vf va rowsF rowsA typing ha.runtimeTyping (reading call) ?_
                  intro t h
                  subst h
                  cases ha with
                  | db => rfl
                · exact .inr ⟨_, _, .appArgument vf step⟩
              · exact .inr ⟨_, _, .appFunction step⟩
          | appLend hf hasDb lends call =>
              rcases ihF _ _ _ hf with vf | ⟨_, _, step⟩
              · have typing := hf.runtimeTyping
                rw [(held_nil hf.le).1] at lends
                obtain ⟨_, rfl, rfl⟩ := lends_live lends
                exact redex wf vf .versioned rowsF rowsA typing (.db lt) (reading call)
                  (fun t h => by cases h; rfl)
              · exact .inr ⟨_, _, .appFunction step⟩
          | appWaiting found inst waiting =>
              obtain ⟨op, operands, arity, spine, ha, short⟩ := waiting
              cases spine
              refine .inl (.primOp rfl ha (by simpa using short) fun a h => ?_)
              rw [List.mem_singleton.mp h]
              exact .versioned
          | appAt hf hasDb passes call =>
              rcases ihF _ _ _ hf with vf | ⟨_, _, step⟩
              · have typing := hf.runtimeTyping
                rw [(held_nil hf.le).1] at passes
                cases passes with
                | var _ lt => exact absurd lt (Nat.not_lt_zero _)
                | live =>
                    exact redex wf vf .versioned rowsF rowsA typing (.db lt) (reading call)
                      (fun t h => by cases h; rfl)
              · exact .inr ⟨_, _, .appFunction step⟩
/-! ## The run -/

private theorem Expr.IsData.exhaustive {expr : Elab} (data : expr.IsData) : Exhaustive sig expr := by
  induction data with
  | lit => exact .lit
  | entity => exact .versioned
  | ctor => exact .ctor
  | app _ _ functionIh argumentIh => exact .app functionIh argumentIh

/-- A well-formed store's values are plain data, so they are exhaustive. -/
private theorem DbStore.WF.exhaustive {store : DbStore SemTy} (wf : store.WF sig) :
    store.Exhaustive sig := by
  intro entity row column value found
  simp only [DbStore.column?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨rows, foundRows, values, foundRow, foundValue⟩ := found
  have rowMem := List.mem_of_getElem? foundRow
  obtain ⟨decl, _, ok⟩ := wf entity rows foundRows (List.ne_nil_of_mem rowMem)
  have all := ok values rowMem
  have valueMem := List.mem_of_getElem? foundValue
  clear foundValue foundRow rowMem
  generalize decl.columns = columns at all
  induction all with
  | nil => cases valueMem
  | cons head _ ih =>
      rcases List.mem_cons.mp valueMem with rfl | mem
      · exact head.isData.exhaustive
      · exact ih mem

/-- Every step keeps the configuration, one version deeper if it is a write. -/
theorem Config.step (config : Config sig k ty store expr)
    (step : Eval.Step store expr store' next) :
    ∃ k', k ≤ k' ∧ Config sig k' ty store' next := by
  obtain ⟨state, after, owned⟩ := config.owned
  have exhaustive := Exhaustive.step config.storeWF.exhaustive config.exhaustive step
  have rows : ∀ count : DeclId → Nat, (∀ e, store.count e ≤ count e) →
      ∀ entity row, (entity, row) ∈ next.entityRows → row < count entity := by
    intro count le entity row h
    refine Nat.lt_of_lt_of_le ?_ (le entity)
    rcases next_rows step config.storeWF _ h with h | h
    · exact config.rows _ _ h
    · exact h
  have fresh := config.fresh
  have cur : store.current < store.fresh := fresh ▸ config.current
  rcases owned_step step config.storeWF config.rows k state ty after cur (le_of_eq fresh) owned
    with ⟨rfl, after', h, _⟩ | ⟨c, f, wf', count, _, _, h⟩
  · exact ⟨k, le_refl _, ⟨config.storeWF, fresh, config.current,
      rows _ (fun _ => le_rfl), exhaustive, _, _, h⟩⟩
  · have lt : store.fresh < k + 1 := fresh ▸ Nat.lt_succ_self k
    refine ⟨k + 1, Nat.le_succ _, ⟨wf', ?_, ?_, rows _ count, exhaustive, _, _,
      h (k + 1) (Nat.le_succ _) lt⟩⟩
    · rw [f, fresh]
    · rw [c]; exact lt

/-- A program that is not a value can step. -/
theorem Config.progress (config : Config sig k ty store expr) :
    Eval.Value expr ∨ ∃ store' next, Eval.Step store expr store' next := by
  obtain ⟨state, after, owned⟩ := config.owned
  exact progress_aux config.storeWF config.current expr config.rows config.exhaustive
    state ty after owned

/-- So the whole run is safe. -/
theorem Config.steps (config : Config sig k ty store expr)
    (steps : Eval.Steps (store, expr) (store', next)) :
    ∃ k', k ≤ k' ∧ Config sig k' ty store' next := by
  generalize start : (store, expr) = first at steps
  generalize finish : (store', next) = last at steps
  induction steps generalizing store' next with
  | refl =>
      subst start
      cases finish
      exact ⟨k, le_refl k, config⟩
  | tail _ step ih =>
      subst finish
      obtain ⟨k', le, config'⟩ := ih rfl
      obtain ⟨k'', le', config''⟩ := config'.step step
      exact ⟨k'', le.trans le', config''⟩

end EPL
