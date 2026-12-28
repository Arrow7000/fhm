import EPL.Spec.Owned

/-!
# Substitution and calls in owned programs

What the steps of evaluation do to `Owned`: put a value in place of a variable
(`subst_free`, `subst_holds`, `subst_lent`, by what the value holds), and run
the body of a function (`enter`).
-/

namespace EPL

/-! ## Dbs as values -/

/-- What is left of a function type after `n` arguments. -/
private def peel : Nat → SemTy → Option SemTy
  | 0, ty => some ty
  | n + 1, ty =>
      match peel n ty with
      | some (.arrow _ _ _ codomain) => some codomain
      | _ => none

private theorem spine_typing {sig : Signature} {expr : Elab}
    (typing : RuntimeTyping sig k ctx eff expr ty) :
    ∀ head operands, expr.spine = (head, operands) →
      ∃ headTy, RuntimeTyping sig k ctx eff head headTy ∧
        peel operands.length headTy = some ty := by
  induction typing with
  | app function argument read ihFunction ihArgument =>
      intro head operands spine
      simp only [Expr.spine, Prod.mk.injEq] at spine
      obtain ⟨rfl, rfl⟩ := spine
      obtain ⟨headTy, headTyping, peeled⟩ := ihFunction _ _ rfl
      refine ⟨headTy, headTyping, ?_⟩
      simp [peel, peeled]
  | _ =>
      intro head operands spine
      simp only [Expr.spine, Prod.mk.injEq] at spine
      obtain ⟨rfl, rfl⟩ := spine
      refine ⟨_, ?_, rfl⟩
      constructor <;> assumption

/-- `ty` is `result` behind some number of arrows. -/
private inductive ArrowsTo (result : SemTy) : SemTy → Prop
  | base : ArrowsTo result result
  | arrow : ArrowsTo result codomain → ArrowsTo result (.arrow domain mode effect codomain)

private theorem ArrowsTo.peel {result ty ty' : SemTy} (chain : ArrowsTo result ty)
    (notArrow : ∀ domain mode effect codomain, result ≠ .arrow domain mode effect codomain)
    (peeled : EPL.peel n ty = some ty') : ArrowsTo result ty' := by
  induction n generalizing ty' with
  | zero => cases peeled; exact chain
  | succ n ih =>
      simp only [EPL.peel] at peeled
      split at peeled
      · next domain mode effect codomain found =>
          cases peeled
          cases h : ih found with
          | base => exact absurd rfl (notArrow _ _ _ _)
          | arrow rest => exact rest
      · cases peeled

private theorem ArrowsTo.eq_app {result : SemTy} (chain : ArrowsTo result (.app f a)) :
    result = .app f a := by
  cases chain; rfl

private theorem arrowsTo_fields (fields : List SemTy) (mode : SemTy → SemMode) (result : SemTy)
    (args : List SemTy) (effects : List SemEff) (modes : List SemMode) :
    ArrowsTo (result.instantiate args effects modes)
      ((fields.foldr (fun field rest => .arrow field (mode field) .pure rest) result).instantiate
        args effects modes) := by
  induction fields with
  | nil => exact .base
  | cons field fields ih =>
      simp only [List.foldr_cons, Ty.instantiate, Ty.subst]
      exact .arrow ih

/-- With `Db` declared, a value of type `Db version` is a db. -/
private theorem db_form {sig : Signature} {expr : Elab} (hasDb : sig.HasDb)
    (value : Eval.Value expr) (typing : RuntimeTyping sig k ctx eff expr (Ty.db version)) :
    ∃ tag, expr = .versioned (.db tag) := by
  have noCtor : ∀ ref operands, expr.spine = (.ctor ref, operands) → False := by
    intro ref operands spine
    obtain ⟨headTy, headTyping, peeled⟩ := spine_typing typing _ _ spine
    cases headTyping with
    | ctor found inst =>
        obtain ⟨decl, ctor, data, at', rfl⟩ := Signature.ctorScheme_eq_some found
        obtain ⟨args, effects, modes, _, _, _, _, _, _, rfl⟩ := inst
        have chain := arrowsTo_fields ctor.fields (fun field => field.fieldMode sig)
          (decl.selfTy ref.type) args effects modes
        have last := (chain.peel (by
          intro domain mode effect codomain
          rw [DataDecl.selfTy, Ty.instantiate_apps]
          exact Ty.apps_con_ne_arrow) peeled).eq_app
        have head := congrArg Ty.head? last
        rw [DataDecl.selfTy, Ty.instantiate_apps, Ty.head?_apps] at head
        simp only [Ty.instantiate, Ty.subst, Ty.head?, Option.some.injEq] at head
        have isDb : sig.data? 1 = some decl := head ▸ data
        have entry := (Signature.data?_eq_some isDb).1
        rw [hasDb.1] at entry
        cases entry
        simp [dbDecl] at at'
  have noOp : ∀ op operands, expr.spine = (.primOp op, operands) →
      (∀ arity, op.arity = some arity → operands.length < arity) → False := by
    intro op operands spine few
    obtain ⟨headTy, headTyping, peeled⟩ := spine_typing typing _ _ spine
    cases headTyping with
    | primOp found inst =>
        obtain ⟨args, effects, modes, _, _, _, _, _, _, rfl⟩ := inst
        generalize operands.length = n at peeled few
        cases op with
        | db op =>
            simp only [PrimOp.scheme, DbOp.scheme, if_pos hasDb] at found
            cases op with
            | field entity column =>
                obtain ⟨columnTy, _, rfl⟩ := Option.map_eq_some_iff.1 found
                have : n = 0 := by have := few 1 rfl; omega
                subst this
                simp [peel, Scheme.inst, Ty.instantiate, Ty.subst, Ty.db] at peeled
            | id entity =>
                obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
                have : n = 0 := by have := few 1 rfl; omega
                subst this
                simp [peel, Scheme.inst, Ty.instantiate, Ty.subst, Ty.db] at peeled
            | fold entity =>
                obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
                have := few 3 rfl
                rcases n with _ | _ | _ | n <;> first
                  | omega
                  | simp [peel, Scheme.inst, Ty.instantiate, Ty.subst, Ty.db] at peeled
            | assign entity column =>
                obtain ⟨columnTy, _, rfl⟩ := Option.map_eq_some_iff.1 found
                have chain := arrowsTo_fields [Ty.entity entity (.bvar 0), columnTy]
                  (fun _ => .borrow) (Ty.draft (.bvar 0)) args effects modes
                have last := (chain.peel (by
                  simp [Ty.draft, Ty.instantiate, Ty.subst]) peeled).eq_app
                simp [Ty.draft, Ty.instantiate, Ty.subst] at last
            | insert entity =>
                obtain ⟨decl, _, rfl⟩ := Option.map_eq_some_iff.1 found
                have chain := arrowsTo_fields decl.columns
                  (fun _ => .borrow) (Ty.draft (.bvar 0)) args effects modes
                have last := (chain.peel (by
                  simp [Ty.draft, Ty.instantiate, Ty.subst]) peeled).eq_app
                simp [Ty.draft, Ty.instantiate, Ty.subst] at last
            | andThen =>
                cases found
                have chain := arrowsTo_fields [Ty.draft (.bvar 0), Ty.draft (.bvar 0)]
                  (fun _ => .borrow) (Ty.draft (.bvar 0)) args effects modes
                have last := (chain.peel (by
                  simp [Ty.draft, Ty.instantiate, Ty.subst]) peeled).eq_app
                simp [Ty.draft, Ty.instantiate, Ty.subst] at last
            | persist =>
                cases found
                have := few 2 rfl
                rcases n with _ | _ | n <;> first
                  | omega
                  | simp [peel, Scheme.inst, Ty.instantiate, Ty.subst, Ty.db] at peeled
        | _ =>
            have := few 2 rfl
            simp only [PrimOp.scheme] at found
            (try split at found) <;> cases found
            all_goals
              rcases n with _ | _ | n <;> first
                | omega
                | simp [peel, Scheme.inst, Scheme.mono, Ty.arrows, Ty.instantiate, Ty.subst,
                    Ty.db] at peeled
  cases value with
  | lit =>
      rename_i literal
      cases literal <;> cases typing
  | lambda => cases typing
  | primOp spine arity few =>
      exact (noOp _ _ spine (fun a ha => by rw [arity] at ha; cases ha; exact few)).elim
  | draft spine arity =>
      exact (noOp _ _ spine (fun a ha => by rw [arity] at ha; cases ha)).elim
  | ctor spine => exact (noCtor _ _ spine).elim
  | versioned =>
      rename_i versioned
      cases versioned with
      | db tag => exact ⟨tag, rfl⟩
      | entity entity row tag =>
          generalize h : (Ty.db version : SemTy) = dbTy at typing
          cases typing with
          | entity found _ =>
              simp only [Ty.db, Ty.entity, Ty.app.injEq, Ty.con.injEq] at h
              obtain ⟨rfl, _⟩ := h
              simp [Signature.entity?, hasDb.1] at found

/-- An operator that waits for more arguments reads nothing, unless it is a db
operation. -/
private theorem waiting_effect {sig : Signature} {function : Elab}
    (waiting : function.Waiting)
    (typing : RuntimeTyping sig k ctx eff function (.arrow domain mode effect result)) :
    effect = .pure ∨ sig.HasDb := by
  by_cases hasDb : sig.HasDb
  · exact .inr hasDb
  left
  obtain ⟨op, operands, arity, spine, opArity, few⟩ := waiting
  obtain ⟨headTy, headTyping, peeled⟩ := spine_typing typing _ _ spine
  cases headTyping with
  | primOp found inst =>
      obtain ⟨args, effects, modes, _, _, _, _, _, _, rfl⟩ := inst
      generalize operands.length = n at peeled few
      cases op with
      | db op => simp [PrimOp.scheme, DbOp.scheme, hasDb] at found
      | _ =>
          cases opArity
          have : n = 0 := by omega
          subst this
          simp only [PrimOp.scheme] at found
          (try split at found) <;> cases found
          all_goals
            simp only [peel, Scheme.inst, Scheme.mono, Ty.arrows, List.foldr_cons, Ty.instantiate,
              Ty.subst, Eff.subst, Option.some.injEq, Ty.arrow.injEq] at peeled
            exact peeled.2.2.1.symm

/-! ## Putting a value in place of the outermost variable -/

private theorem usage_le_trans {a b c : Usage} (ab : a.Le b) (bc : b.Le c) : a.Le c := by
  rcases ab with rfl | ⟨rfl, rfl⟩ | ⟨level, rfl, rfl⟩
  · exact bc
  · rcases bc with rfl | ⟨h, _⟩ | ⟨_, h, _⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · cases h
    · cases h
  · rcases bc with rfl | ⟨h, _⟩ | ⟨_, h, _⟩
    · exact .inr (.inr ⟨level, rfl, rfl⟩)
    · cases h
    · cases h

private theorem db_le_trans {a b c : DbState} (ab : a.Le b) (bc : b.Le c) : a.Le c := by
  rcases ab with rfl | ⟨rfl, rfl⟩
  · exact bc
  · rcases bc with rfl | ⟨h, _⟩
    · exact .inr ⟨rfl, rfl⟩
    · cases h

private theorem passAt_le {a b : Usage} (pass : Usage.PassAt level a b) : a.Le b := by
  unfold Usage.PassAt at pass
  split at pass
  · exact .inr (.inl ⟨rfl, pass⟩)
  · obtain ⟨rfl, rfl⟩ := pass
    exact .inr (.inr ⟨_, rfl, rfl⟩)
  · exact pass.elim

/-- How the variable being replaced is held, and the state of the db. -/
private abbrev VarHeld := Usage × DbState

private def VarHeld.Le (a b : VarHeld) : Prop := a.1.Le b.1 ∧ a.2.Le b.2

private theorem VarHeld.Le.refl (a : VarHeld) : a.Le a := ⟨.inl rfl, .inl rfl⟩

private theorem VarHeld.Le.trans {a b c : VarHeld} (ab : a.Le b) (bc : b.Le c) : a.Le c :=
  ⟨usage_le_trans ab.1 bc.1, db_le_trans ab.2 bc.2⟩

/-- The usage of variable `n`, the one being replaced. -/
private def Held.at' (held : Held) (n : Nat) : Usage := held.usages.getD n .unrestricted

private def Held.var (held : Held) (n : Nat) : VarHeld := (held.at' n, held.db)

/-- What is held once variable `n`, the outermost, has been replaced, leaving
the db in state `φ`. -/
private def Held.gone (φ : Usage → DbState → DbState) (n : Nat) (held : Held) : Held :=
  ⟨held.usages.take n, φ (held.at' n) held.db⟩

private theorem at'_set_ne {usages : List Usage} {index n : Nat} {usage : Usage} (ne : index ≠ n) :
    Held.at' ⟨usages.set index usage, db⟩ n = Held.at' ⟨usages, db'⟩ n := by
  simp [Held.at', List.getD_eq_getElem?_getD, List.getElem?_set_ne ne]

private theorem at'_set_self {usages : List Usage} {n : Nat} {usage : Usage}
    (lt : n < usages.length) : Held.at' ⟨usages.set n usage, db⟩ n = usage := by
  simp [Held.at', List.getD_eq_getElem?_getD, lt]

private theorem at'_append {front usages : List Usage} {n : Nat} :
    Held.at' ⟨front ++ usages, db⟩ (n + front.length) = Held.at' ⟨usages, db'⟩ n := by
  simp only [Held.at', List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

private theorem at'_enter {held : Held} {n : Nat} (lt : n < held.usages.length) :
    Held.at' ⟨held.usages.map Usage.enter, db⟩ n = (held.at' n).enter := by
  simp [Held.at', List.getD_eq_getElem?_getD, lt]

private theorem at'_some {held : Held} (found : held.usages[n]? = some usage) :
    held.at' n = usage := by
  simp [Held.at', List.getD_eq_getElem?_getD, found]

private theorem length_le {a b : Held} (le : a.Le b) : a.usages.length = b.usages.length :=
  le.1.length_eq

private theorem var_le {a b : Held} (le : a.Le b) (lt : n < a.usages.length) :
    (a.var n).Le (b.var n) := by
  refine ⟨?_, le.2⟩
  have lt' : n < b.usages.length := length_le le ▸ lt
  have := le.1.get lt lt'
  simpa [Held.var, Held.at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, lt, lt'] using this

private theorem spine_substAt {value : Elab} {op : PrimOp} :
    ∀ (expr : Elab) (operands : List Elab), expr.spine = (.primOp op, operands) →
      (expr.substAt n value).spine = (.primOp op, operands.map (·.substAt n value)) := by
  intro expr
  induction expr using Expr.induction with
  | app function argument passing via ihFunction _ _ =>
      intro operands spine
      simp only [Expr.spine, Prod.mk.injEq] at spine
      obtain ⟨head, rfl⟩ := spine
      have := ihFunction function.spine.2 (by rw [← head])
      cases via <;> simp [Expr.substAt, Expr.spine, this]
  | primOp op' =>
      intro operands spine
      simp only [Expr.spine, Prod.mk.injEq] at spine
      obtain ⟨head, rfl⟩ := spine
      simp [Expr.substAt, Expr.spine, head]
  | _ =>
      intro operands spine
      simp [Expr.spine] at spine

private theorem waiting_substAt {function value : Elab} (waiting : function.Waiting) :
    (function.substAt n value).Waiting := by
  obtain ⟨op, operands, arity, spine, opArity, few⟩ := waiting
  exact ⟨op, _, arity, spine_substAt _ _ spine, opArity, by simpa using few⟩

private theorem substAt_app (function argument : Elab) (passing : SemMode) (via : Via Elab)
    (n : Nat) (value : Elab) :
    ∃ via', (Expr.app function argument passing via).substAt n value =
      .app (function.substAt n value) (argument.substAt n value) passing via' := by
  cases via <;> exact ⟨_, by rw [Expr.substAt]⟩

private theorem substAtBranches_eq (branches : List (Pattern × Elab)) (n : Nat) (value : Elab) :
    Expr.substAtBranches branches n value =
      branches.map fun branch => (branch.1, branch.2.substAt (n + branch.1.binders) value) := by
  induction branches with
  | nil => simp [Expr.substAtBranches]
  | cons branch rest ih =>
      obtain ⟨pattern, body⟩ := branch
      simp [Expr.substAtBranches]

/-- What it takes to put `value` in place of the outermost variable, of scheme
`scheme`: the db is left in state `φ`, and `Inv` holds of the variable before
and after every part of the term. -/
private structure Replaces (sig : Signature) (cur : VersionTag) (k₀ : Nat) (scheme : Scheme Empty)
    (value : Elab) (φ : Usage → DbState → DbState)
    (Inv : Nat → Nat → VarHeld → VarHeld → Prop) : Prop where
  split : Inv locals n a c → a.Le x → x.Le y → y.Le c → Inv locals n x y
  enter : Inv locals n a a → VarHeld.Le (a.1.enter, .inside) y →
    Inv 1 (n + 1) (a.1.enter, .inside) y
  bind : Inv locals n a b → ∀ m, Inv (locals + m) (n + m) a b
  inside : ∀ usage, φ usage .inside = .inside
  live : Inv locals n (usage, .live) b → φ usage .live = .live
  used : Inv locals n (usage, .live) (usage, .used) → φ usage .used = .used
  mono : Inv locals n a b → a.Le b → (φ a.1 a.2).Le (φ b.1 b.2)
  free : k₀ ≤ k → inner.length = n → usages.length = n →
    Inv locals n (.unrestricted, state) (.unrestricted, state) →
    scheme.InstanceIn sig k ty → ¬ ty.Affine sig →
    Owned sig cur k inner locals eff ⟨usages, φ .unrestricted state⟩ (value.shift 0 n) ty
      ⟨usages, φ .unrestricted state⟩
  consume : k₀ ≤ k → inner.length = n → usages.length = n →
    Inv locals n (.affine (.owned false), state) (.affine (.owned true), state) →
    scheme.InstanceIn sig k ty → ty.Affine sig →
    Owned sig cur k inner locals eff ⟨usages, φ (.affine (.owned false)) state⟩ (value.shift 0 n)
      ty ⟨usages, φ (.affine (.owned true)) state⟩
  lend : k₀ ≤ k → inner.length = n → usages.length = n →
    Inv locals n (usage, state) (usage, state) → sig.HasDb → scheme = .mono (Ty.db version) →
    usage.Live → (locals ≤ n → eff = .reads version) →
    Lends cur k inner locals eff ⟨usages, φ usage state⟩ (value.shift 0 n) version
  pass : k₀ ≤ k → inner.length = n → usages.length = n →
    Inv locals n (usage, state) (passed, state) → sig.HasDb → scheme = .mono (Ty.db version) →
    n < locals → Usage.PassAt level usage passed →
    PassesOn cur k inner locals level ⟨usages, φ usage state⟩ (value.shift 0 n) version
      ⟨usages, φ passed state⟩
  read : k₀ ≤ k → usages.length = n →
    Inv locals n (usage, state) (usage, state) → sig.HasDb → scheme = .mono (Ty.db version) →
    n < locals → usage.Live →
    ReadsLive sig cur k inner locals eff ⟨usages, φ usage state⟩ (.reads version)
  canRead : k₀ ≤ k → sig.HasDb → scheme = .mono (Ty.db version) →
    CanRead k inner eff (.reads version)

private theorem scheme_at {inner : Ctx Empty} {index : Nat} {scheme found : Scheme Empty}
    (at' : (inner ++ [scheme])[index]? = some found) :
    (index < inner.length ∧ inner[index]? = some found) ∨
      (index = inner.length ∧ found = scheme) := by
  rcases lt_trichotomy index inner.length with lt | rfl | gt
  · rw [List.getElem?_append_left lt] at at'
    exact .inl ⟨lt, at'⟩
  · simp at at'
    exact .inr ⟨rfl, at'.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at at'
    cases at'

private theorem var_bindAll {held : Held} {front : List Usage} {n : Nat} :
    (held.bindAll front).var (n + front.length) = held.var n :=
  Prod.ext (at'_append (db := held.db) (db' := held.db)) rfl

private theorem gone_bindAll {φ : Usage → DbState → DbState} {held : Held} {front : List Usage}
    {n : Nat} :
    (held.bindAll front).gone φ (n + front.length) = (held.gone φ n).bindAll front := by
  have same : (held.bindAll front).at' (n + front.length) = held.at' n :=
    congrArg Prod.fst var_bindAll
  unfold Held.gone
  rw [same]
  simp [Held.bindAll, List.take_append, List.take_of_length_le]

private theorem var_drop (held : Held) (n m : Nat) : (held.drop m).var n = held.var (n + m) := by
  simp [Held.var, Held.at', Held.drop, List.getD_eq_getElem?_getD, Nat.add_comm n m]

private theorem gone_drop (φ : Usage → DbState → DbState) (held : Held) (n m : Nat) :
    (held.gone φ (n + m)).drop m = (held.drop m).gone φ n := by
  have same : (held.drop m).at' n = held.at' (n + m) := congrArg Prod.fst (var_drop held n m)
  unfold Held.gone
  rw [same]
  simp [Held.drop, List.drop_take]

section

variable {sig : Signature} {cur : VersionTag} {k₀ k : Nat} {scheme : Scheme Empty} {value : Elab}
  {φ : Usage → DbState → DbState} {Inv : Nat → Nat → VarHeld → VarHeld → Prop}
  {inner : Ctx Empty} {n locals : Nat} {eff effect : SemEff} {held after : Held}

private theorem gone_le (rep : Replaces sig cur k₀ scheme value φ Inv) {a b : Held}
    (le : a.Le b) (length : a.usages.length = n + 1) (inv : Inv locals n (a.var n) (b.var n)) :
    (a.gone φ n).Le (b.gone φ n) :=
  ⟨List.forall₂_take n le.1, rep.mono inv (var_le le (by omega))⟩

private theorem replace_canRead (rep : Replaces sig cur k₀ scheme value φ Inv)
    (le : k₀ ≤ k) (read : CanRead k (inner ++ [scheme]) eff effect) (db : effect = .pure ∨ sig.HasDb) :
    CanRead k inner eff effect := by
  rcases db with rfl | hasDb
  · exact .pure
  cases read with
  | pure => exact .pure
  | caller => exact .caller
  | var found =>
      rcases scheme_at found with ⟨_, found'⟩ | ⟨_, same⟩
      · exact .var found'
      · exact rep.canRead le hasDb same.symm
  | db lt => exact .db lt

private theorem replace_readsLive (rep : Replaces sig cur k₀ scheme value φ Inv)
    (le : k₀ ≤ k) (len : inner.length = n) (length : held.usages.length = n + 1)
    (inv : Inv locals n (held.var n) (held.var n))
    (read : ReadsLive sig cur k (inner ++ [scheme]) locals eff held effect) :
    ReadsLive sig cur k inner locals eff (held.gone φ n) effect := by
  cases read with
  | pure => exact .pure
  | caller => exact .caller
  | var hasDb local' found usageAt live =>
      rcases scheme_at found with ⟨lt, found'⟩ | ⟨rfl, same⟩
      · refine .var hasDb local' found' (held := held.gone φ n) ?_ live
        rw [len] at lt
        simpa [Held.gone, List.getElem?_take, lt] using usageAt
      · subst len
        have at' := at'_some usageAt
        simp only [Held.var, at'] at inv
        simp only [Held.gone, at']
        exact rep.read le (by simp [length]) inv hasDb same.symm local' live
  | live state lt =>
      simp only [Held.var, state] at inv
      exact .live (by simp only [Held.gone, state]; exact rep.live inv) lt

private theorem replace_call (rep : Replaces sig cur k₀ scheme value φ Inv)
    (le : k₀ ≤ k) (len : inner.length = n) (length : held.usages.length = n + 1)
    (inv : Inv locals n (held.var n) (held.var n)) {function : Elab}
    (db : function.Waiting → effect = .pure ∨ sig.HasDb)
    (call : CallOk sig cur k (inner ++ [scheme]) locals eff held function effect) :
    CallOk sig cur k inner locals eff (held.gone φ n) (function.substAt n value) effect := by
  rcases call with ⟨waiting, read⟩ | read
  · exact .inl ⟨waiting_substAt waiting, replace_canRead rep le read (db waiting)⟩
  · exact .inr (replace_readsLive rep le len length inv read)

private theorem replace_lends (rep : Replaces sig cur k₀ scheme value φ Inv)
    (le : k₀ ≤ k) (len : inner.length = n) (length : held.usages.length = n + 1)
    (inv : Inv locals n (held.var n) (held.var n)) (hasDb : sig.HasDb) {argument : Elab}
    {version : SemTy}
    (lends : Lends cur k (inner ++ [scheme]) locals eff held argument version) :
    Lends cur k inner locals eff (held.gone φ n) (argument.substAt n value) version := by
  cases lends with
  | var found usageAt live outside =>
      rcases scheme_at found with ⟨lt, found'⟩ | ⟨rfl, same⟩
      · rw [len] at lt
        simp only [Expr.substAt, if_pos lt]
        refine .var found' (held := held.gone φ n) ?_ live outside
        simpa [Held.gone, List.getElem?_take, lt] using usageAt
      · subst len
        have at' := at'_some usageAt
        simp only [Held.var, at'] at inv
        simp only [Expr.substAt, lt_irrefl, if_false, if_true, Held.gone, at']
        exact rep.lend le rfl (by simp [length]) inv hasDb same.symm live outside
  | live state lt =>
      simp only [Held.var, state] at inv
      simp only [Expr.substAt]
      exact .live (by simp only [Held.gone, state]; exact rep.live inv) lt
  | inside state lt reads =>
      simp only [Expr.substAt]
      exact .inside (by simp only [Held.gone, state]; exact rep.inside _) lt reads

private theorem replace_passesOn (rep : Replaces sig cur k₀ scheme value φ Inv)
    (le : k₀ ≤ k) (len : inner.length = n) (length : held.usages.length = n + 1)
    (inv : Inv locals n (held.var n) (after.var n)) (hasDb : sig.HasDb) {argument : Elab}
    {version : SemTy}
    (passes : PassesOn cur k (inner ++ [scheme]) locals level held argument version after) :
    PassesOn cur k inner locals level (held.gone φ n) (argument.substAt n value) version
      (after.gone φ n) := by
  cases passes with
  | @var version usage passed index found local' usageAt pass =>
      rcases scheme_at found with ⟨lt, found'⟩ | ⟨rfl, same⟩
      · rw [len] at lt
        have sameAt : Held.at' ⟨held.usages.set index passed, held.db⟩ n = held.at' n :=
          at'_set_ne (by omega)
        simp only [Expr.substAt, if_pos lt, Held.gone, sameAt, List.take_set]
        refine .var found' local' (held := ⟨_, _⟩) ?_ pass
        simpa [List.getElem?_take, lt] using usageAt
      · subst len
        have at' := at'_some usageAt
        have sameAt : Held.at' ⟨held.usages.set inner.length passed, held.db⟩ inner.length =
            passed := at'_set_self (by omega)
        simp only [Held.var, at', sameAt] at inv
        simp only [Expr.substAt, lt_irrefl, if_false, if_true, Held.gone, at', sameAt,
          List.take_set_of_le (le_refl _)]
        exact rep.pass le rfl (by simp [length]) inv hasDb same.symm local' pass
  | live state lt =>
      have toUsed : Held.at' ⟨held.usages, .used⟩ n = held.at' n := rfl
      simp only [Held.var, state, toUsed] at inv
      have before : φ (held.at' n) held.db = .live := by rw [state]; exact rep.live inv
      have after : φ (held.at' n) .used = .used := rep.used inv
      simp only [Expr.substAt, Held.gone, toUsed, after]
      exact .live (held := ⟨_, _⟩) before lt

private theorem passesOn_le
    (passes : PassesOn cur k ctx locals level held argument version after) : held.Le after := by
  cases passes with
  | @var version usage passed index found local' usageAt pass =>
      refine ⟨?_, .inl rfl⟩
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 usageAt
      refine List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_set]
      split
      · subst index; exact passAt_le pass
      · exact .inl rfl
  | live state lt =>
      refine ⟨?_, .inr ⟨state, rfl⟩⟩
      exact List.forall₂_same.2 fun _ _ => .inl rfl

end

/-- Putting the value in place of the outermost variable keeps the term owned:
the induction that the three substitution lemmas share. -/
private theorem replace {sig : Signature} {cur : VersionTag} {k₀ : Nat} {scheme : Scheme Empty}
    {value : Elab} {φ Inv} (rep : Replaces sig cur k₀ scheme value φ Inv)
    (owned : Owned sig cur k ctx locals eff before expr ty after) :
    ∀ inner n, ctx = inner ++ [scheme] → inner.length = n → before.usages.length = n + 1 →
      k₀ ≤ k → Inv locals n (before.var n) (after.var n) →
      Owned sig cur k inner locals eff (before.gone φ n) (expr.substAt n value) ty
        (after.gone φ n) := by
  induction owned with
  | lit =>
      intro inner n _ _ _ _ _
      simp only [Expr.substAt]
      exact .lit
  | primOp found inst =>
      intro inner n _ _ _ _ _
      simp only [Expr.substAt]
      exact .primOp found inst
  | ctor found inst =>
      intro inner n _ _ _ _ _
      simp only [Expr.substAt]
      exact .ctor found inst
  | entity found lt =>
      intro inner n _ _ _ _ _
      simp only [Expr.substAt]
      exact .entity found lt
  | @db k ctx locals eff held hasDb live lt =>
      intro inner n _ _ _ _ inv
      simp only [Expr.substAt]
      simp only [Held.var, live] at inv
      have toUsed : Held.at' ⟨held.usages, .used⟩ n = held.at' n := rfl
      rw [toUsed] at inv
      have before : φ (held.at' n) held.db = .live := by rw [live]; exact rep.live inv
      have after : φ (held.at' n) .used = .used := rep.used inv
      simp only [Held.gone, toUsed, after]
      exact .db (held := ⟨_, _⟩) hasDb before lt
  | @varFree ctx scheme' k locals eff held ty index found inst notAffine usageAt =>
      intro inner n hctx len lengths le inv
      subst hctx
      rcases scheme_at found with ⟨lt, found'⟩ | ⟨rfl, rfl⟩
      · rw [len] at lt
        simp only [Expr.substAt, if_pos lt]
        refine .varFree (held := ⟨_, _⟩) found' inst notAffine ?_
        simpa [Held.gone, List.getElem?_take, lt] using usageAt
      · subst len
        have at' := at'_some usageAt
        simp only [Held.var, at'] at inv
        simp only [Expr.substAt, lt_irrefl, if_false, if_true, Held.gone, at']
        exact rep.free le rfl (by simp [lengths]) inv inst notAffine
  | @varConsume ctx scheme' k locals eff held ty index found inst affine usageAt =>
      intro inner n hctx len lengths le inv
      subst hctx
      rcases scheme_at found with ⟨lt, found'⟩ | ⟨rfl, rfl⟩
      · rw [len] at lt
        simp only [Expr.substAt, if_pos lt]
        have same : Held.at' ⟨held.usages.set index (.affine (.owned true)), held.db⟩ n =
            held.at' n := at'_set_ne (by omega)
        simp only [Held.gone, same, List.take_set]
        refine .varConsume (held := ⟨_, _⟩) found' inst affine ?_
        simpa [List.getElem?_take, lt] using usageAt
      · subst len
        have at' := at'_some usageAt
        have same : Held.at' ⟨held.usages.set inner.length (.affine (.owned true)), held.db⟩
            inner.length = .affine (.owned true) := at'_set_self (by omega)
        simp only [Held.var, at', same] at inv
        simp only [Expr.substAt, lt_irrefl, if_false, if_true, Held.gone, at', same,
          List.take_set_of_le (le_refl _)]
        exact rep.consume le rfl (by simp [lengths]) inv inst affine
  | @lambda k paramTy ctx bodyEff body bodyTy bodyAfter locals eff held ann recorded mode
      paramWF modesOk effWF modeWF kind bodyOwned ih =>
      intro inner n hctx len lengths le inv
      subst hctx
      simp only [Expr.substAt]
      have lt : n < held.usages.length := by omega
      refine .lambda (bodyAfter := bodyAfter.gone φ (n + 1)) paramWF modesOk effWF modeWF kind ?_
      have start : Held.gone φ (n + 1) (held.enter.bind (Usage.ofParam sig paramTy mode)) =
          (held.gone φ n).enter.bind (Usage.ofParam sig paramTy mode) := by
        simp [Held.gone, Held.enter, Held.bind, rep.inside, List.map_take]
      have var : (held.enter.bind (Usage.ofParam sig paramTy mode)).var (n + 1) =
          ((held.at' n).enter, .inside) := by
        have := at'_append (front := [Usage.ofParam sig paramTy mode])
          (usages := held.usages.map Usage.enter) (n := n) (db := .inside) (db' := .inside)
        rw [at'_enter lt] at this
        exact Prod.ext this rfl
      rw [← start]
      refine ih (.mono paramTy :: inner) (n + 1) rfl (by simp [len])
        (by simp [Held.enter, Held.bind, lengths]) le ?_
      rw [var]
      have leBody := var_le (n := n + 1) bodyOwned.le (by simp [Held.enter, Held.bind]; omega)
      rw [var] at leBody
      exact rep.enter (rep.split inv (.refl _) (.refl _) (.refl _)) leBody
  | @app k ctx locals eff before function domain mode effect resultTy middle argument after
      passing via functionOwned argumentOwned passes call ihFunction ihArgument =>
      intro inner n hctx len lengths le inv
      subst hctx
      have le₁ := functionOwned.le
      have le₂ := argumentOwned.le
      have lengths₁ : middle.usages.length = n + 1 := (length_le le₁).symm.trans lengths
      have lengths₂ : after.usages.length = n + 1 := (length_le le₂).symm.trans lengths₁
      have v₁ := var_le (n := n) le₁ (by omega)
      have v₂ := var_le (n := n) le₂ (by omega)
      obtain ⟨via', eq⟩ := substAt_app function argument passing via n value
      rw [eq]
      refine .app (ihFunction inner n rfl len lengths le
          (rep.split inv (.refl _) v₁ v₂))
        (ihArgument inner n rfl len lengths₁ le
          (rep.split inv v₁ v₂ (.refl _))) passes ?_
      exact replace_call rep le len lengths₂
        (rep.split inv (v₁.trans v₂) (.refl _) (.refl _))
        (fun waiting => waiting_effect waiting functionOwned.runtimeTyping) call
  | @appLend k ctx locals eff before function version effect resultTy middle argument after
      passing via functionOwned hasDb lends call middleLe ihFunction =>
      intro inner n hctx len lengths le inv
      subst hctx
      have le₁ := functionOwned.le
      have lengths₁ : middle.usages.length = n + 1 := (length_le le₁).symm.trans lengths
      have v₁ := var_le (n := n) le₁ (by omega)
      have v₂ := var_le (n := n) middleLe (by omega)
      have atMiddle := rep.split inv v₁ (.refl _) v₂
      obtain ⟨via', eq⟩ := substAt_app function argument passing via n value
      rw [eq]
      exact .appLend (ihFunction inner n rfl len lengths le (rep.split inv (.refl _) v₁ v₂))
        hasDb (replace_lends rep le len lengths₁ atMiddle hasDb lends)
        (replace_call rep le len lengths₁ atMiddle (fun _ => .inr hasDb) call)
        (gone_le rep middleLe lengths₁ (rep.split inv v₁ v₂ (.refl _)))
  | @appWaiting scheme' op tag k ctx eff effect locals held passing via resultTy found inst
      waiting lt read =>
      intro inner n hctx len lengths le inv
      subst hctx
      obtain ⟨via', eq⟩ :=
        substAt_app (.primOp op) (.versioned (.db tag)) passing via n value
      rw [eq]
      simp only [Expr.substAt]
      have db := waiting_effect waiting
        (RuntimeTyping.primOp (ctx := inner) (eff := eff) found inst)
      exact .appWaiting found inst waiting lt (replace_canRead rep le read db)
  | @appAt k ctx locals eff before function version level effect resultTy middle argument after
      passing via functionOwned hasDb passes call ihFunction =>
      intro inner n hctx len lengths le inv
      subst hctx
      have le₁ := functionOwned.le
      have le₂ := passesOn_le passes
      have lengths₁ : middle.usages.length = n + 1 := (length_le le₁).symm.trans lengths
      have lengths₂ : after.usages.length = n + 1 := (length_le le₂).symm.trans lengths₁
      have v₁ := var_le (n := n) le₁ (by omega)
      have v₂ := var_le (n := n) le₂ (by omega)
      obtain ⟨via', eq⟩ := substAt_app function argument passing via n value
      rw [eq]
      exact .appAt (ihFunction inner n rfl len lengths le (rep.split inv (.refl _) v₁ v₂))
        hasDb (replace_passesOn rep le len lengths₁ (rep.split inv v₁ v₂ (.refl _)) hasDb passes)
        (replace_call rep le len lengths₂ (rep.split inv (v₁.trans v₂) (.refl _) (.refl _))
          (fun _ => .inr hasDb) call)
  | @letIn k ctx locals eff before rhs middle scheme' body bodyTy ann after bound wf rhsOwned
      bodyOwned ihRhs ihBody =>
      intro inner n hctx len lengths le inv
      subst hctx
      simp only [Expr.substAt]
      obtain ⟨ty', inst'⟩ := Scheme.InstanceIn.exists sig k scheme'
      have le₁ := (rhsOwned k (Nat.le_refl k) ty' inst').le
      have le₂ : middle.Le after :=
        ⟨(List.forall₂_cons.1 bodyOwned.le.1).2, bodyOwned.le.2⟩
      have lengths₁ : middle.usages.length = n + 1 := (length_le le₁).symm.trans lengths
      have lengths₂ : after.usages.length = n + 1 := (length_le le₂).symm.trans lengths₁
      have v₁ := var_le (n := n) le₁ (by omega)
      have v₂ := var_le (n := n) le₂ (by omega)
      refine .letIn (middle := middle.gone φ n) (bound := bound) wf
        (fun k' le' ty inst => ihRhs k' le' ty inst inner n rfl len lengths
          (Nat.le_trans le le') (rep.split inv (.refl _) v₁ v₂)) ?_
      have start : (middle.bind (Usage.ofTy sig scheme'.body)).gone φ (n + 1) =
          (middle.gone φ n).bind (Usage.ofTy sig scheme'.body) :=
        gone_bindAll (front := [_])
      have finish : (after.bind bound).gone φ (n + 1) = (after.gone φ n).bind bound :=
        gone_bindAll (front := [_])
      rw [← start, ← finish]
      refine ihBody (scheme' :: inner) (n + 1) rfl (by simp [len])
        (by simp [Held.bind, lengths₁]) le ?_
      have start' : (middle.bind (Usage.ofTy sig scheme'.body)).var (n + 1) = middle.var n :=
        var_bindAll (front := [_])
      have finish' : (after.bind bound).var (n + 1) = after.var n :=
        var_bindAll (front := [_])
      rw [start', finish']
      exact rep.bind (rep.split inv v₁ v₂ (.refl _)) 1
  | @fix k selfTy ctx body bodyAfter locals eff held ann wf modesOk notAffine bodyOwned ih =>
      intro inner n hctx len lengths le inv
      subst hctx
      simp only [Expr.substAt]
      have lt : n < held.usages.length := by omega
      refine .fix (bodyAfter := bodyAfter.gone φ (n + 1)) wf modesOk notAffine ?_
      have start : Held.gone φ (n + 1) (held.enter.bind .unrestricted) =
          (held.gone φ n).enter.bind .unrestricted := by
        simp [Held.gone, Held.enter, Held.bind, rep.inside, List.map_take]
      have var : (held.enter.bind .unrestricted).var (n + 1) = ((held.at' n).enter, .inside) :=
        (var_bindAll (held := held.enter) (front := [.unrestricted])).trans
          (Prod.ext (at'_enter lt) rfl)
      rw [← start]
      refine ih (.mono selfTy :: inner) (n + 1) rfl (by simp [len])
        (by simp [Held.enter, Held.bind, lengths]) le ?_
      rw [var]
      have leBody := var_le (n := n + 1) bodyOwned.le (by simp [Held.enter, Held.bind]; omega)
      rw [var] at leBody
      exact rep.enter (rep.split inv (.refl _) (.refl _) (.refl _)) leBody
  | @«match» k ctx locals eff before scrutinee type args middle decl branches resultTy after
      branchAfter scrutineeOwned data params notAffine nonempty ctors binders branchOwned
      drops ihScrutinee ihBranch =>
      intro inner n hctx len lengths le inv
      subst hctx
      have le₁ := scrutineeOwned.le
      have lengths₁ : middle.usages.length = n + 1 := (length_le le₁).symm.trans lengths
      have v₁ := var_le (n := n) le₁ (by omega)
      have fieldLength : ∀ ctor : CtorDecl, (ctor.fieldUsages sig).length = ctor.fields.length :=
        fun ctor => by simp [CtorDecl.fieldUsages]
      -- what a branch holds at its end is between `middle` and `after`, under its fields
      have branch : ∀ (i : Nat) pattern body ctor, branches[i]? = some (pattern, body) →
          decl.ctors[pattern.ctor.index]? = some ctor →
          middle.Le ((branchAfter i).drop ctor.fields.length) ∧
            (branchAfter i).usages.length = n + ctor.fields.length + 1 := by
        intro i pattern body ctor branchAt ctorAt
        have branchLe := (branchOwned i pattern body ctor branchAt ctorAt k (Nat.le_refl k)
          (List.replicate ctor.existentials (.prim .int)) (by simp) (by
            intro ty mem
            obtain rfl := List.eq_of_mem_replicate mem
            refine ⟨by simp [Ty.WF, Ty.Scoped], ?_, by simp [Ty.ModesOk]⟩
            simp [Ty.Affine, Ty.head?])).le
        constructor
        · have := List.forall₂_drop ctor.fields.length branchLe.1
          rw [show (middle.bindAll (ctor.fieldUsages sig)).usages =
              ctor.fieldUsages sig ++ middle.usages from rfl,
            List.drop_left' (fieldLength ctor)] at this
          exact ⟨this, branchLe.2⟩
        · rw [← length_le branchLe]
          simp [Held.bindAll, fieldLength, lengths₁]
          omega
      have le₂ : middle.Le after := by
        obtain ⟨⟨pattern, body⟩, rest, eq⟩ := List.exists_cons_of_ne_nil nonempty
        have branchAt : branches[0]? = some (pattern, body) := by rw [eq]; rfl
        have index := (ctors pattern (by rw [eq]; simp)).2
        have ctorAt : decl.ctors[pattern.ctor.index]? = some decl.ctors[pattern.ctor.index] :=
          List.getElem?_eq_getElem index
        have first := (branch 0 pattern body _ branchAt ctorAt).1
        have last := drops 0 pattern body _ branchAt ctorAt
        exact ⟨List.forall₂_iff_get.2 ⟨first.1.length_eq.trans last.1.length_eq, fun j h₁ h₂ =>
            usage_le_trans (first.1.get h₁ (first.1.length_eq ▸ h₁))
              (last.1.get (first.1.length_eq ▸ h₁) h₂)⟩, db_le_trans first.2 last.2⟩
      have v₂ := var_le (n := n) le₂ (by omega)
      have mapped : ∀ (i : Nat) pattern body',
          (Expr.substAtBranches branches n value)[i]? = some (pattern, body') →
          ∃ body, branches[i]? = some (pattern, body) ∧
            body' = body.substAt (n + pattern.binders) value := by
        intro i pattern body' found
        rw [substAtBranches_eq, List.getElem?_map, Option.map_eq_some_iff] at found
        obtain ⟨⟨pattern', body⟩, branchAt, eq⟩ := found
        cases eq
        exact ⟨body, branchAt, rfl⟩
      have patterns : (Expr.substAtBranches branches n value).map (·.1) = branches.map (·.1) := by
        simp [Function.comp_def]
      simp only [Expr.substAt]
      refine .match
        (branchAfter := fun i => (branchAfter i).gone φ ((branchAfter i).usages.length - 1))
        (ihScrutinee inner n rfl len lengths le (rep.split inv (.refl _) v₁ v₂))
        data params notAffine (by simpa [substAtBranches_eq] using nonempty)
        (by rw [patterns]; exact ctors) (by rw [patterns]; exact binders) ?_ ?_
      · intro i pattern body' ctor found ctorAt k' le' hidden hiddenLength hiddenOk
        obtain ⟨body, branchAt, rfl⟩ := mapped i pattern body' found
        have binds := binders pattern
          (List.mem_map.2 ⟨_, List.mem_of_getElem? branchAt, rfl⟩) ctor ctorAt
        have facts := branch i pattern body ctor branchAt ctorAt
        have start : (middle.bindAll (ctor.fieldUsages sig)).gone φ (n + ctor.fields.length) =
            (middle.gone φ n).bindAll (ctor.fieldUsages sig) := by
          rw [← fieldLength ctor]
          exact gone_bindAll
        have start' : (middle.bindAll (ctor.fieldUsages sig)).var (n + ctor.fields.length) =
            middle.var n := by
          rw [← fieldLength ctor]
          exact var_bindAll
        dsimp only
        rw [facts.2, Nat.add_sub_cancel, binds, ← start]
        refine ihBranch i pattern body ctor branchAt ctorAt k' le' hidden hiddenLength hiddenOk
          (ctor.fieldCtx args hidden ++ inner) (n + ctor.fields.length)
          (by simp) (by simp [CtorDecl.fieldCtx, len, Nat.add_comm])
          (by simp [Held.bindAll, fieldLength, lengths₁]; omega) (Nat.le_trans le le') ?_
        rw [start', ← var_drop]
        exact rep.bind (rep.split inv v₁ (var_le facts.1 (by omega))
          (var_le (drops i pattern body ctor branchAt ctorAt)
            (by simp [Held.drop, facts.2]; omega))) _
      · intro i pattern body' ctor found ctorAt
        obtain ⟨body, branchAt, rfl⟩ := mapped i pattern body' found
        have facts := branch i pattern body ctor branchAt ctorAt
        have dropped := drops i pattern body ctor branchAt ctorAt
        have droppedLength : ((branchAfter i).drop ctor.fields.length).usages.length = n + 1 := by
          simp [Held.drop, facts.2]; omega
        dsimp only
        rw [facts.2, Nat.add_sub_cancel, gone_drop]
        exact gone_le rep dropped droppedLength
          (rep.split inv (v₁.trans (var_le facts.1 (by omega)))
            (var_le dropped (by omega)) (.refl _))

private theorem gone_snoc {φ : Usage → DbState → DbState} {usages : List Usage} {usage : Usage}
    {db : DbState} {n : Nat} (length : usages.length = n) :
    Held.gone φ n ⟨usages ++ [usage], db⟩ = ⟨usages, φ usage db⟩ := by
  subst length
  simp [Held.gone, Held.at', List.getD_eq_getElem?_getD]

private theorem var_snoc {usages : List Usage} {usage : Usage} {db : DbState} {n : Nat}
    (length : usages.length = n) : Held.var ⟨usages ++ [usage], db⟩ n = (usage, db) := by
  subst length
  simp [Held.var, Held.at', List.getD_eq_getElem?_getD]

/-- A value of type `Db version` that runs here is the current db. -/
private theorem value_db {sig : Signature} {expr : Elab} {before after : Held} (hasDb : sig.HasDb)
    (value : Eval.Value expr)
    (owned : Owned sig cur k ctx locals eff before expr (Ty.db version) after) :
    expr = .versioned (.db cur) ∧ version = .rigid cur ∧ cur < k := by
  obtain ⟨tag, rfl⟩ := db_form hasDb value owned.runtimeTyping
  generalize h : (Ty.db version : SemTy) = dbTy at owned
  cases owned with
  | db _ _ lt =>
      simp only [Ty.db, Ty.app.injEq, true_and] at h
      exact ⟨rfl, h, lt⟩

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
  have noDb : ∀ k', k ≤ k' → ∀ version, sig.HasDb → scheme ≠ .mono (Ty.db version) := by
    rintro k' le version hasDb rfl
    obtain ⟨_, _, typed⟩ := instances k' le _ (Scheme.instanceIn_mono.2 rfl)
    obtain ⟨tag, rfl⟩ := db_form hasDb isValue typed.runtimeTyping
    simp [Expr.holdsDb] at holds
  have moved : ∀ k', k ≤ k' → ∀ ty, scheme.InstanceIn sig k' ty →
      ∀ (ctx : Ctx Empty) locals eff held amount state,
        Owned sig cur k' ctx locals eff ⟨held, state⟩ (value.shift 0 amount) ty ⟨held, state⟩ := by
    intro k' le ty inst ctx locals eff held amount state
    obtain ⟨_, _, typed⟩ := instances k' le ty inst
    exact extend (value_free isValue holds typed cur state) ctx locals eff held amount
  have rep : Replaces sig cur k scheme value (fun _ state => state) (fun _ _ _ _ => True) :=
    { split := fun _ _ _ _ => trivial
      enter := fun _ _ => trivial
      bind := fun _ _ => trivial
      inside := fun _ => rfl
      live := fun _ => rfl
      used := fun _ => rfl
      mono := fun _ le => le.2
      free := fun le _ _ _ inst _ => moved _ le _ inst _ _ _ _ _ _
      consume := fun le _ _ _ inst _ => moved _ le _ inst _ _ _ _ _ _
      lend := fun le _ _ _ hasDb same _ _ => (noDb _ le _ hasDb same).elim
      pass := fun le _ _ _ hasDb same _ _ => (noDb _ le _ hasDb same).elim
      read := fun le _ _ hasDb same _ _ => (noDb _ le _ hasDb same).elim
      canRead := fun le hasDb same => (noDb _ le _ hasDb same).elim }
  have result := replace rep owned inner inner.length rfl rfl (by simp [lengths.1])
    (Nat.le_refl k) trivial
  rwa [gone_snoc lengths.1, gone_snoc lengths.2] at result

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
  let Inv : Nat → Nat → VarHeld → VarHeld → Prop := fun locals n a _ =>
    a.2 ≠ .live ∧ (a.2 = .used → ∃ access, a.1 = .affine access ∧ access ≠ .borrowed) ∧
      (a.2 = .inside → a.1 = .affine .borrowed ∧ locals ≤ n)
  have later : ∀ {locals n a b x y}, Inv locals n a b → a.Le x → Inv locals n x y := by
    rintro locals n ⟨u, d⟩ b ⟨u', d'⟩ y ⟨notLive, owns, outside⟩ ⟨leU, leD⟩
    obtain rfl : d = d' := leD.resolve_right fun h => notLive h.1
    refine ⟨notLive, fun used => ?_, fun inside => ?_⟩
    · obtain ⟨access, rfl, ne⟩ := owns used
      rcases leU with h | ⟨_, h⟩ | ⟨_, _, h⟩
      · exact ⟨access, h.symm, ne⟩
      · exact ⟨_, h, by simp⟩
      · exact ⟨_, h, by simp⟩
    · obtain ⟨rfl, le⟩ := outside inside
      rcases leU with h | ⟨h, _⟩ | ⟨_, h, _⟩
      · exact ⟨h.symm, le⟩
      · cases h
      · cases h
  have moved : ∀ k', k ≤ k' → ∀ ty, scheme.InstanceIn sig k' ty →
      ∀ (ctx : Ctx Empty) locals eff held amount,
        Owned sig cur k' ctx locals eff ⟨held, .live⟩ (value.shift 0 amount) ty ⟨held, .used⟩ :=
    fun k' le ty inst ctx locals eff held amount =>
      extend (instances k' le ty inst) ctx locals eff held amount
  have isDb : ∀ k', k ≤ k' → ∀ version, sig.HasDb → scheme = .mono (Ty.db version) →
      value = .versioned (.db cur) ∧ version = .rigid cur ∧ cur < k' := by
    rintro k' le version hasDb rfl
    exact value_db hasDb isValue (instances k' le _ (Scheme.instanceIn_mono.2 rfl))
  have rep : Replaces sig cur k scheme value Usage.asState Inv :=
    { split := fun {_ _ _ c _ y} inv ax _ _ => later (b := c) (y := y) inv ax
      enter := by
        rintro locals n a y ⟨notLive, owns, outside⟩ _
        have borrowed : a.1.enter = .affine .borrowed := by
          cases h : a.2 with
          | live => exact absurd h notLive
          | used =>
              obtain ⟨access, eq, _⟩ := owns h
              rw [eq]; rfl
          | inside => rw [(outside h).1]; rfl
        exact ⟨by simp, by simp, fun _ => ⟨borrowed, by omega⟩⟩
      bind := fun inv m =>
        ⟨inv.1, inv.2.1, fun inside => ⟨(inv.2.2 inside).1, by have := (inv.2.2 inside).2; omega⟩⟩
      inside := fun usage => by cases usage <;> rfl
      live := fun inv => absurd rfl inv.1
      used := fun inv => absurd rfl inv.1
      mono := by
        rintro locals n ⟨u, d⟩ ⟨u', d'⟩ inv ⟨leU, leD⟩
        obtain rfl : d = d' := leD.resolve_right fun h => inv.1 h.1
        rcases leU with h | ⟨h, h'⟩ | ⟨level, h, h'⟩
        · obtain rfl : u = u' := h
          exact .inl rfl
        all_goals
          obtain rfl : u = _ := h
          obtain rfl : u' = _ := h'
          cases d <;> simp [Usage.asState, DbState.Le]
      free := by
        rintro k' n locals state ty inner eff usages _ _ _ ⟨notLive, owns, outside⟩ _ _
        cases state with
        | live => exact absurd rfl notLive
        | used => obtain ⟨_, h, _⟩ := owns rfl; cases h
        | inside => cases (outside rfl).1
      consume := by
        rintro k' n locals state ty inner eff usages le _ _ ⟨notLive, _, outside⟩ inst _
        cases state with
        | live => exact absurd rfl notLive
        | used => exact moved _ le _ inst _ _ _ _ _
        | inside => cases (outside rfl).1
      lend := by
        rintro k' n locals usage state version eff inner usages le _ _ ⟨notLive, owns, outside⟩
          hasDb same live reads
        obtain ⟨rfl, rfl, lt⟩ := isDb _ le _ hasDb same
        simp only [Expr.shift]
        cases state with
        | live => exact absurd rfl notLive
        | used =>
            refine .live ?_ lt
            obtain ⟨access, rfl, ne⟩ := owns rfl
            rcases access with _ | ⟨_ | _⟩ | ⟨_, _ | _⟩ <;> simp_all [Usage.Live, Usage.asState]
        | inside =>
            obtain ⟨rfl, le'⟩ := outside rfl
            exact .inside rfl lt (reads le')
      pass := by
        rintro k' n locals usage state passed version level inner usages le _ _
          ⟨notLive, _, outside⟩ hasDb same local' pass
        obtain ⟨rfl, rfl, lt⟩ := isDb _ le _ hasDb same
        simp only [Expr.shift]
        cases state with
        | live => exact absurd rfl notLive
        | used =>
            have states : usage.asState .used = .live ∧ passed.asState .used = .used := by
              unfold Usage.PassAt at pass
              split at pass
              · subst pass; exact ⟨rfl, rfl⟩
              · obtain ⟨rfl, rfl⟩ := pass; exact ⟨rfl, rfl⟩
              · exact pass.elim
            rw [states.1, states.2]
            exact .live rfl lt
        | inside => have := (outside rfl).2; omega
      read := by
        rintro k' n locals usage state version inner eff usages le _ ⟨notLive, owns, outside⟩
          hasDb same local' live
        obtain ⟨_, rfl, lt⟩ := isDb _ le _ hasDb same
        cases state with
        | live => exact absurd rfl notLive
        | used =>
            refine .live ?_ lt
            obtain ⟨access, rfl, ne⟩ := owns rfl
            rcases access with _ | ⟨_ | _⟩ | ⟨_, _ | _⟩ <;> simp_all [Usage.Live, Usage.asState]
        | inside => have := (outside rfl).2; omega
      canRead := by
        intro k' version inner eff le hasDb same
        obtain ⟨_, rfl, lt⟩ := isDb _ le _ hasDb same
        exact .db lt }
  have result := replace rep owned inner inner.length rfl rfl (by simp [lengths.1])
    (Nat.le_refl k) (by rw [var_snoc lengths.1]; exact ⟨notLive, owns, outside⟩)
  rwa [gone_snoc lengths.1, gone_snoc lengths.2] at result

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
  let Inv : Nat → Nat → VarHeld → VarHeld → Prop := fun locals n a b =>
    a.1 = .affine .borrowed ∧ b.2 = a.2 ∧ a.2 ≠ .used ∧ (a.2 = .inside → locals ≤ n)
  have rep : Replaces sig cur k (.mono (Ty.db (.rigid cur))) (.versioned (.db cur))
      (fun _ state => state) Inv :=
    { split := by
        rintro locals n ⟨u, d⟩ ⟨_, dc⟩ ⟨ux, dx⟩ ⟨_, dy⟩ ⟨borrowed, same, notUsed', outside'⟩
          ⟨leU, leD⟩ ⟨_, leD'⟩ ⟨_, leD''⟩
        obtain rfl : u = .affine .borrowed := borrowed
        obtain rfl : dc = d := same
        have states : dx = dc ∧ dy = dc := by
          cases dc <;> cases dx <;> cases dy <;> simp [DbState.Le] at leD leD' leD'' notUsed' ⊢
        obtain ⟨rfl, rfl⟩ := states
        refine ⟨?_, rfl, notUsed', outside'⟩
        rcases leU with h | ⟨h, _⟩ | ⟨_, h, _⟩
        · exact h.symm
        · cases h
        · cases h
      enter := by
        rintro locals n ⟨u, d⟩ y ⟨borrowed, _⟩ ⟨_, leD⟩
        obtain rfl : u = .affine .borrowed := borrowed
        refine ⟨rfl, ?_, by simp, fun _ => by omega⟩
        rcases leD with h | ⟨h, _⟩
        · exact h.symm
        · cases h
      bind := fun inv m =>
        ⟨inv.1, inv.2.1, inv.2.2.1, fun inside => by have := inv.2.2.2 inside; omega⟩
      inside := fun _ => rfl
      live := fun _ => rfl
      used := fun _ => rfl
      mono := fun _ le => le.2
      free := by
        rintro k' n locals state ty inner eff usages _ _ _ ⟨h, _⟩ _ _
        cases h
      consume := by
        rintro k' n locals state ty inner eff usages _ _ _ ⟨h, _⟩ _ _
        cases h
      lend := by
        rintro k' n locals usage state version eff inner usages le _ _ ⟨_, _, notUsed', outside'⟩
          _ same _ reads
        obtain rfl : Ty.rigid cur = version := by
          simpa [Scheme.mono, Ty.db] using same
        have lt : cur < k' := Nat.lt_of_lt_of_le inScope le
        simp only [Expr.shift]
        cases state with
        | live => exact .live rfl lt
        | used => exact absurd rfl notUsed'
        | inside => exact .inside rfl lt (reads (outside' rfl))
      pass := by
        rintro k' n locals usage state passed version level inner usages _ _ _
          ⟨borrowed, _⟩ _ _ _ pass
        obtain rfl : usage = .affine .borrowed := borrowed
        exact pass.elim
      read := by
        rintro k' n locals usage state version inner eff usages le _ ⟨_, _, notUsed', outside'⟩
          _ same local' _
        obtain rfl : Ty.rigid cur = version := by
          simpa [Scheme.mono, Ty.db] using same
        cases state with
        | live => exact .live rfl (Nat.lt_of_lt_of_le inScope le)
        | used => exact absurd rfl notUsed'
        | inside => have := outside' rfl; omega
      canRead := by
        intro k' version inner eff le _ same
        obtain rfl : Ty.rigid cur = version := by
          simpa [Scheme.mono, Ty.db] using same
        exact .db (Nat.lt_of_lt_of_le inScope le) }
  have result := replace rep owned inner inner.length rfl rfl (by simp [lengths.1])
    (Nat.le_refl k) (by
      rw [var_snoc lengths.1, var_snoc lengths.2]
      exact ⟨rfl, rfl, notUsed, outside⟩)
  rwa [gone_snoc lengths.1, gone_snoc lengths.2] at result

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
  have inside : ∀ {a b : Held}, a.Le b → a.db = .inside → b.db = .inside := by
    intro a b le h
    rcases le.2 with eq | ⟨live, _⟩
    · exact eq ▸ h
    · rw [h] at live; cases live
  refine ⟨inside owned.le rfl, ?_⟩
  have canRead : ∀ {k : Nat} {ctx : Ctx Empty} {bodyEff effect : SemEff} {state : DbState},
      (bodyEff = .pure ∨ (bodyEff = .reads (.rigid cur) ∧ state = .live ∧ cur < k)) →
      CanRead k ctx bodyEff effect → CanRead k ctx .pure effect := by
    intro k ctx bodyEff effect state ready read
    cases read with
    | pure => exact .pure
    | caller =>
        rcases ready with rfl | ⟨rfl, _, lt⟩
        · exact .pure
        · exact .db lt
    | var found => exact .var found
    | db lt => exact .db lt
  have readsLive : ∀ {k : Nat} {ctx : Ctx Empty} {bodyEff effect : SemEff} {state : DbState}
      {held : Held},
      (bodyEff = .pure ∨ (bodyEff = .reads (.rigid cur) ∧ state = .live ∧ cur < k)) →
      held.db = .inside → ReadsLive sig cur k ctx ctx.length bodyEff held effect →
      ReadsLive sig cur k ctx ctx.length .pure ⟨held.usages, state⟩ effect := by
    intro k ctx bodyEff effect state held ready isInside read
    cases read with
    | pure => exact .pure
    | caller =>
        rcases ready with rfl | ⟨rfl, live, lt⟩
        · exact .pure
        · exact .live live lt
    | var hasDb local' found usageAt live =>
        exact .var hasDb local' found (held := ⟨_, _⟩) usageAt live
    | live h _ => rw [isInside] at h; cases h
  have call : ∀ {k : Nat} {ctx : Ctx Empty} {bodyEff effect : SemEff} {state : DbState}
      {held : Held} {function : Elab},
      (bodyEff = .pure ∨ (bodyEff = .reads (.rigid cur) ∧ state = .live ∧ cur < k)) →
      held.db = .inside → CallOk sig cur k ctx ctx.length bodyEff held function effect →
      CallOk sig cur k ctx ctx.length .pure ⟨held.usages, state⟩ function effect := by
    intro k ctx bodyEff effect state held function ready isInside ok
    rcases ok with ⟨waiting, read⟩ | read
    · exact .inl ⟨waiting, canRead ready read⟩
    · exact .inr (readsLive ready isInside read)
  have general : ∀ {k ctx locals bodyEff before body ty after},
      Owned sig cur k ctx locals bodyEff before body ty after →
      locals = ctx.length → before.db = .inside →
      (bodyEff = .pure ∨ (bodyEff = .reads (.rigid cur) ∧ state = .live ∧ cur < k)) →
      Owned sig cur k ctx locals .pure ⟨before.usages, state⟩ body ty ⟨after.usages, state⟩ := by
    intro k ctx locals bodyEff before body ty after owned
    induction owned with
    | lit => intros; exact .lit
    | primOp found inst => intros; exact .primOp found inst
    | ctor found inst => intros; exact .ctor found inst
    | entity found lt => intros; exact .entity found lt
    | db hasDb live lt =>
        intro _ isInside _
        rw [isInside] at live
        cases live
    | varFree found inst notAffine usageAt =>
        intros; exact .varFree (held := ⟨_, _⟩) found inst notAffine usageAt
    | varConsume found inst affine usageAt =>
        intros; exact .varConsume (held := ⟨_, _⟩) found inst affine usageAt
    | lambda paramWF modesOk effWF modeWF kind bodyOwned _ =>
        intros
        exact .lambda (held := ⟨_, _⟩) paramWF modesOk effWF modeWF kind bodyOwned
    | app functionOwned argumentOwned passes ok ihFunction ihArgument =>
        intro all isInside ready
        have middle := inside functionOwned.le isInside
        exact .app (ihFunction all isInside ready) (ihArgument all middle ready) passes
          (by subst all; exact call ready (inside argumentOwned.le middle) ok)
    | appLend functionOwned hasDb lends ok middleLe ihFunction =>
        intro all isInside ready
        have middle := inside functionOwned.le isInside
        subst all
        refine .appLend (middle := ⟨_, state⟩) (ihFunction rfl isInside ready) hasDb ?_
          (call ready middle ok) ⟨middleLe.1, .inl rfl⟩
        cases lends with
        | var found usageAt live outside =>
            have := (List.getElem?_eq_some_iff.1 found).1
            exact .var found (held := ⟨_, _⟩) usageAt live fun le => by omega
        | live h _ => rw [middle] at h; cases h
        | inside _ lt reads =>
            rcases ready with rfl | ⟨rfl, live, _⟩
            · cases reads
            · cases reads
              exact .live live lt
    | appWaiting found inst waiting lt read =>
        intro _ _ ready
        exact .appWaiting found inst waiting lt (canRead ready read)
    | appAt functionOwned hasDb passes ok ihFunction =>
        intro all isInside ready
        have middle := inside functionOwned.le isInside
        have end' := inside (passesOn_le passes) middle
        subst all
        refine .appAt (middle := ⟨_, state⟩) (ihFunction rfl isInside ready) hasDb ?_
          (call ready end' ok)
        cases passes with
        | var found local' usageAt pass => exact .var found local' (held := ⟨_, _⟩) usageAt pass
        | live h _ => rw [middle] at h; cases h
    | letIn wf rhsOwned bodyOwned ihRhs ihBody =>
        intro all isInside ready
        subst all
        obtain ⟨ty', inst'⟩ := Scheme.InstanceIn.exists sig _ _
        have middle := inside (rhsOwned _ (Nat.le_refl _) ty' inst').le isInside
        refine .letIn (middle := ⟨_, state⟩) wf
          (fun k' le ty inst => ihRhs k' le ty inst rfl isInside ?_)
          (ihBody rfl middle ready)
        rcases ready with h | ⟨h, live, lt⟩
        · exact .inl h
        · exact .inr ⟨h, live, Nat.lt_of_lt_of_le lt le⟩
    | fix wf modesOk notAffine bodyOwned _ =>
        intros
        exact .fix (held := ⟨_, _⟩) wf modesOk notAffine bodyOwned
    | @«match» k ctx locals eff before scrutinee type args middle decl branches resultTy after
        branchAfter scrutineeOwned data params notAffine nonempty ctors binders branchOwned
        drops ihScrutinee ihBranch =>
        intro all isInside ready
        have isMiddle := inside scrutineeOwned.le isInside
        refine .match (middle := ⟨_, state⟩)
          (branchAfter := fun i => ⟨(branchAfter i).usages, state⟩)
          (ihScrutinee all isInside ready) data params notAffine nonempty ctors binders ?_
          (fun i pattern body ctor branchAt ctorAt =>
            ⟨(drops i pattern body ctor branchAt ctorAt).1, .inl rfl⟩)
        intro i pattern body ctor branchAt ctorAt k' le hidden hiddenLength hiddenOk
        refine ihBranch i pattern body ctor branchAt ctorAt k' le hidden hiddenLength hiddenOk
          (by simp [CtorDecl.fieldCtx, all, Nat.add_comm]) isMiddle ?_
        rcases ready with h | ⟨h, live, lt⟩
        · exact .inl h
        · exact .inr ⟨h, live, Nat.lt_of_lt_of_le lt le⟩
  exact general owned rfl rfl ready

end Owned

end EPL
