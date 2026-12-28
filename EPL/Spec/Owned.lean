import EPL.Affine
import EPL.Runtime
import EPL.Spec.Eval
import EPL.Spec.Types

/-!
# Owned programs: the invariant behind "no stale reads"

`RuntimeTyping` says what type a running program has. `Owned` also says what it
holds: how each variable may still be used, and whether the current db has been
used up. It is to `RuntimeTyping` what `TypingWith` and `Affine` together are to
`TypingWith` alone, and it is what evaluation preserves.

It differs from `Affine` in three ways:

* it covers db *values*, which evaluation puts in place of variables;
* it reads how an argument is passed off the function's type, not off the note
  on the application. In `apply f db = f db` the note says "at mode `m`";
  here `m` has been replaced by what this use of `apply` makes it;
* it ignores annotations and notes altogether, so evaluation need not
  maintain them.

The declarations are in evaluation order: `Owned sig cur k ctx locals eff
before expr ty after` starts with `before` and ends with `after`.
-/

namespace EPL

/-! ## What running code holds -/

/-- Whether the current db is still there, as the code sees it. -/
inductive DbState where
  /-- The code is in the body of a function (or in a recursive definition), which
  is not running yet: a db in it is one that a caller will have live, and the
  function's effect says which. -/
  | inside
  /-- The code is running, and the current db has not been used up. -/
  | live
  /-- The code is running, and the current db has been used up, or is held by
  a variable or by a value elsewhere. -/
  | used
  deriving DecidableEq, Repr

/-- The state after some code is the state before, unless it used the db up. -/
def DbState.Le (before after : DbState) : Prop :=
  before = after ∨ (before = .live ∧ after = .used)

/-- What running code holds: how each variable in scope may still be used, and
the state of the current db. -/
structure Held where
  usages : List Usage
  db : DbState
  deriving DecidableEq, Repr

/-- `left` is `right`, except that `right` may have used more up. -/
def Held.Le (left right : Held) : Prop :=
  List.Forall₂ Usage.Le left.usages right.usages ∧ left.db.Le right.db

/-- What a function body holds before its parameters: every affine variable from
outside is borrowed. -/
def Held.enter (held : Held) : Held := ⟨held.usages.map Usage.enter, .inside⟩

/-- Bind a variable with this usage. -/
def Held.bind (usage : Usage) (held : Held) : Held := ⟨usage :: held.usages, held.db⟩

/-- Bind several variables, the first innermost. -/
def Held.bindAll (usages : List Usage) (held : Held) : Held := ⟨usages ++ held.usages, held.db⟩

/-- Forget the innermost `count` variables. -/
def Held.drop (count : Nat) (held : Held) : Held := ⟨held.usages.drop count, held.db⟩

/-! ## Lending, passing on, reading -/

/-- `argument` is a db of `version` that may be lent here: a live variable (one
from outside the function body only if the function reads `version`), the
current db while it is live, or, in a function that is not running yet, a db of
the version it reads. -/
inductive Lends (cur : VersionTag) (k : Nat) (ctx : Ctx Empty) (locals : Nat) (eff : SemEff)
    (held : Held) : Elab → SemTy → Prop
  | var {index : Nat} :
      ctx[index]? = some (.mono (Ty.db version)) →
      held.usages[index]? = some usage →
      usage.Live →
      (locals ≤ index → eff = .reads version) →
      Lends cur k ctx locals eff held (.var index) version
  | live :
      held.db = .live →
      cur < k →
      Lends cur k ctx locals eff held (.versioned (.db cur)) (.rigid cur)
  | inside :
      held.db = .inside →
      tag < k →
      eff = .reads (.rigid tag) →
      Lends cur k ctx locals eff held (.versioned (.db tag)) (.rigid tag)

/-- `argument` is a db of `version` that may be passed on at mode variable
`level`, which leaves `after`. -/
inductive PassesOn (cur : VersionTag) (k : Nat) (ctx : Ctx Empty) (locals level : Nat)
    (held : Held) : Elab → SemTy → Held → Prop
  | var {index : Nat} :
      ctx[index]? = some (.mono (Ty.db version)) →
      index < locals →
      held.usages[index]? = some usage →
      Usage.PassAt level usage passed →
      PassesOn cur k ctx locals level held (.var index) version
        ⟨held.usages.set index passed, held.db⟩
  | live :
      held.db = .live →
      cur < k →
      PassesOn cur k ctx locals level held (.versioned (.db cur)) (.rigid cur)
        ⟨held.usages, .used⟩

/-- A call with effect `effect` may happen here: it is pure, or reads what the
function body reads, or reads the version of a live local db variable, or that
of the current db while it is live. -/
inductive ReadsLive (sig : Signature) (cur : VersionTag) (k : Nat) (ctx : Ctx Empty)
    (locals : Nat) (eff : SemEff) (held : Held) : SemEff → Prop
  | pure : ReadsLive sig cur k ctx locals eff held .pure
  | caller : ReadsLive sig cur k ctx locals eff held eff
  | var {index : Nat} :
      sig.HasDb →
      index < locals →
      ctx[index]? = some (.mono (Ty.db version)) →
      held.usages[index]? = some usage →
      usage.Live →
      ReadsLive sig cur k ctx locals eff held (.reads version)
  | live :
      held.db = .live →
      cur < k →
      ReadsLive sig cur k ctx locals eff held (.reads (.rigid cur))

/-- `function` is an operator that still waits for more arguments after the
next one, so giving it that one does nothing yet, whatever its type says that
it reads: `fold db` and `fold db init` are values. -/
def Expr.Waiting (function : Expr A) : Prop :=
  ∃ op operands arity, function.spine = (.primOp op, operands) ∧
    op.arity = some arity ∧ operands.length + 1 < arity

/-- A call of `function` with effect `effect` may happen here. -/
def CallOk (sig : Signature) (cur : VersionTag) (k : Nat) (ctx : Ctx Empty) (locals : Nat)
    (eff : SemEff) (held : Held) (function : Elab) (effect : SemEff) : Prop :=
  (function.Waiting ∧ CanRead k ctx eff effect) ∨ ReadsLive sig cur k ctx locals eff held effect

/-! ## The invariant -/

/-- `Owned sig cur k ctx locals eff before expr ty after`: at rigid depth `k`,
with the db at version `cur`, the running program `expr` has type `ty` and
reads `eff` (`RuntimeTyping`); it uses affine variables and the current db at
most once, and lends and reads through them only while they are live. It starts
holding `before` and ends holding `after`. The first `locals` variables are
those of the current function body. -/
inductive Owned (sig : Signature) (cur : VersionTag) :
    Nat → Ctx Empty → Nat → SemEff → Held → Elab → SemTy → Held → Prop

  | lit : Owned sig cur k ctx locals eff held (.lit literal) literal.ty held

  | primOp :
      op.scheme sig = some scheme →
      scheme.InstanceIn sig k ty →
      Owned sig cur k ctx locals eff held (.primOp op) ty held

  | ctor :
      sig.ctorScheme ref = some scheme →
      scheme.InstanceIn sig k ty →
      Owned sig cur k ctx locals eff held (.ctor ref) ty held

  | entity :
      (sig.entity? entity).isSome →
      tag < k →
      Owned sig cur k ctx locals eff held (.versioned (.entity entity row tag))
        (Ty.entity entity (.rigid tag)) held

  /-- The current db, used up here. -/
  | db :
      sig.HasDb →
      held.db = .live →
      cur < k →
      Owned sig cur k ctx locals eff held (.versioned (.db cur)) (Ty.db (.rigid cur))
        ⟨held.usages, .used⟩

  | varFree {index : Nat} :
      ctx[index]? = some scheme →
      scheme.InstanceIn sig k ty →
      ¬ ty.Affine sig →
      held.usages[index]? = some .unrestricted →
      Owned sig cur k ctx locals eff held (.var index) ty held

  /-- An affine variable, used up here. -/
  | varConsume {index : Nat} :
      ctx[index]? = some scheme →
      scheme.InstanceIn sig k ty →
      ty.Affine sig →
      held.usages[index]? = some (.affine (.owned false)) →
      Owned sig cur k ctx locals eff held (.var index) ty
        ⟨held.usages.set index (.affine (.owned true)), held.db⟩

  /-- Making a function uses nothing up; its body starts afresh. -/
  | lambda :
      paramTy.WF k →
      paramTy.ModesOk sig →
      bodyEff.WF k →
      mode.WF k →
      (mode.IsBorrow ∨ paramTy.Affine sig) →
      Owned sig cur k (.mono paramTy :: ctx) 1 bodyEff
        (held.enter.bind (Usage.ofParam sig paramTy mode)) body bodyTy bodyAfter →
      Owned sig cur k ctx locals eff held (.lambda ann recorded body)
        (.arrow paramTy mode bodyEff bodyTy) held

  /-- The argument is given: evaluated, and used up if it is affine. -/
  | app :
      Owned sig cur k ctx locals eff before function (.arrow domain mode effect resultTy) middle →
      Owned sig cur k ctx locals eff middle argument domain after →
      (mode = .own ∨ ¬ domain.Affine sig) →
      CallOk sig cur k ctx locals eff after function effect →
      Owned sig cur k ctx locals eff before (.app function argument passing via) resultTy after

  /-- The argument is a db, lent. (`after` may count as used up what is not:
  a definition checked once, for every mode, says that `f db` uses `db` up,
  also where `f` borrows it.) -/
  | appLend :
      Owned sig cur k ctx locals eff before function
        (.arrow (Ty.db version) .borrow effect resultTy) middle →
      sig.HasDb →
      Lends cur k ctx locals eff middle argument version →
      CallOk sig cur k ctx locals eff middle function effect →
      middle.Le after →
      Owned sig cur k ctx locals eff before (.app function argument passing via) resultTy after

  /-- A db lent to an operator that waits for more arguments (`fold db`). It
  need not be live: nothing happens to it yet. -/
  | appWaiting :
      op.scheme sig = some scheme →
      scheme.InstanceIn sig k (.arrow (Ty.db (.rigid tag)) .borrow effect resultTy) →
      Expr.Waiting (.primOp op : Elab) →
      tag < k →
      CanRead k ctx eff effect →
      Owned sig cur k ctx locals eff held
        (.app (.primOp op) (.versioned (.db tag)) passing via) resultTy held

  /-- The argument is a db, passed on at a mode variable. -/
  | appAt :
      Owned sig cur k ctx locals eff before function
        (.arrow (Ty.db version) (.rigid level) effect resultTy) middle →
      sig.HasDb →
      PassesOn cur k ctx locals level middle argument version after →
      CallOk sig cur k ctx locals eff after function effect →
      Owned sig cur k ctx locals eff before (.app function argument passing via) resultTy after

  | letIn :
      scheme.WF k →
      (∀ k', k ≤ k' → ∀ ty, scheme.InstanceIn sig k' ty →
        Owned sig cur k' ctx locals eff before rhs ty middle) →
      Owned sig cur k (scheme :: ctx) (locals + 1) eff
        (middle.bind (Usage.ofTy sig scheme.body)) body bodyTy (after.bind bound) →
      Owned sig cur k ctx locals eff before (.letIn ann rhs body) bodyTy after

  /-- Working out a recursive definition uses nothing up and reads nothing. -/
  | fix :
      selfTy.WF k →
      selfTy.ModesOk sig →
      ¬ selfTy.Affine sig →
      Owned sig cur k (.mono selfTy :: ctx) 1 .pure (held.enter.bind .unrestricted) body selfTy
        bodyAfter →
      Owned sig cur k ctx locals eff held (.fix ann body) selfTy held

  /-- Each branch starts where the scrutinee left off, and ends at `after` or
  with less used up. -/
  | «match» {branchAfter : Nat → Held} :
      Owned sig cur k ctx locals eff before scrutinee (Ty.apps (.con type) args) middle →
      sig.data? type = some decl →
      args.length = decl.params →
      (∀ arg ∈ args, ¬ arg.Affine sig) →
      branches ≠ [] →
      (∀ pattern ∈ branches.map (·.1),
        pattern.ctor.type = type ∧ pattern.ctor.index < decl.ctors.length) →
      (∀ pattern ∈ branches.map (·.1), ∀ ctor, decl.ctors[pattern.ctor.index]? = some ctor →
        pattern.binders = ctor.fields.length) →
      (∀ (i : Nat) pattern body ctor, branches[i]? = some (pattern, body) →
        decl.ctors[pattern.ctor.index]? = some ctor →
        ∀ k', k ≤ k' → ∀ hidden : List SemTy, hidden.length = ctor.existentials →
          (∀ ty ∈ hidden, ty.WF k' ∧ ¬ ty.Affine sig ∧ ty.ModesOk sig) →
          Owned sig cur k' (ctor.fieldCtx args hidden ++ ctx) (locals + ctor.fields.length) eff
            (middle.bindAll (ctor.fieldUsages sig)) body resultTy (branchAfter i)) →
      (∀ (i : Nat) pattern body ctor, branches[i]? = some (pattern, body) →
        decl.ctors[pattern.ctor.index]? = some ctor →
        ((branchAfter i).drop ctor.fields.length).Le after) →
      Owned sig cur k ctx locals eff before (.match scrutinee branches) resultTy after

/-! ## Orders -/

private theorem Usage.le_refl (u : Usage) : u.Le u := .inl rfl

private theorem Usage.le_trans {a b c : Usage} (ab : a.Le b) (bc : b.Le c) : a.Le c := by
  rcases ab with rfl | ⟨rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · exact bc
  · rcases bc with rfl | ⟨h, _⟩ | ⟨_, h, _⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · simp at h
    · simp at h
  · rcases bc with rfl | ⟨h, _⟩ | ⟨_, h, _⟩
    · exact .inr (.inr ⟨l, rfl, rfl⟩)
    · simp at h
    · simp at h

private theorem Usage.le_antisymm {a b : Usage} (ab : a.Le b) (ba : b.Le a) : a = b := by
  rcases ab with rfl | ⟨rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · rfl
  · rcases ba with h | ⟨h, _⟩ | ⟨_, h, _⟩
    · exact h.symm
    · simp at h
    · simp at h
  · rcases ba with h | ⟨h, _⟩ | ⟨_, h, _⟩
    · exact h.symm
    · simp at h
    · simp at h

private theorem Usage.live_of_le {a b : Usage} (le : a.Le b) (live : b.Live) : a.Live := by
  rcases le with rfl | ⟨rfl, rfl⟩ | ⟨l, rfl, rfl⟩
  · exact live
  · trivial
  · trivial

private theorem Usage.eq_of_le_passAt {a u passed : Usage} {level : Nat} (le : a.Le u)
    (passes : Usage.PassAt level u passed) : a = u ∧ passed ≠ u ∧ u.Le passed := by
  unfold Usage.PassAt at passes
  split at passes
  · subst passes
    rcases le with rfl | ⟨_, h⟩ | ⟨_, _, h⟩
    · exact ⟨rfl, by simp, .inr (.inl ⟨rfl, rfl⟩)⟩
    · simp at h
    · simp at h
  · obtain ⟨rfl, rfl⟩ := passes
    rcases le with rfl | ⟨_, h⟩ | ⟨_, _, h⟩
    · exact ⟨rfl, by simp, .inr (.inr ⟨_, rfl, rfl⟩)⟩
    · simp at h
    · simp at h
  · exact passes.elim

private theorem Usage.enter_le {a b : Usage} (le : a.Le b) : a.enter = b.enter := by
  rcases le with rfl | ⟨rfl, rfl⟩ | ⟨l, rfl, rfl⟩ <;> rfl

private theorem DbState.le_refl (s : DbState) : s.Le s := .inl rfl

private theorem DbState.le_trans {a b c : DbState} (ab : a.Le b) (bc : b.Le c) : a.Le c := by
  rcases ab with rfl | ⟨rfl, rfl⟩
  · exact bc
  · rcases bc with rfl | ⟨h, _⟩
    · exact .inr ⟨rfl, rfl⟩
    · simp at h

private theorem DbState.eq_of_le {a b : DbState} (le : a.Le b) (notLive : a ≠ .live) : b = a := by
  rcases le with rfl | ⟨h, _⟩
  · rfl
  · exact absurd h notLive

private theorem DbState.live_of_le {a b : DbState} (le : a.Le b) (live : b = .live) :
    a = .live := by
  rcases le with rfl | ⟨h, _⟩
  · exact live
  · exact h

private theorem usages_le_refl (us : List Usage) : List.Forall₂ Usage.Le us us :=
  List.forall₂_same.mpr fun u _ => Usage.le_refl u

private theorem usages_le_trans {a b c : List Usage} (ab : List.Forall₂ Usage.Le a b)
    (bc : List.Forall₂ Usage.Le b c) : List.Forall₂ Usage.Le a c := by
  induction ab generalizing c with
  | nil => exact bc
  | cons h _ ih =>
      cases bc with
      | cons h' t' => exact .cons (Usage.le_trans h h') (ih t')

private theorem usages_le_get {a b : List Usage} (le : List.Forall₂ Usage.Le a b) {i : Nat}
    {u : Usage} (found : b[i]? = some u) : ∃ v, a[i]? = some v ∧ v.Le u := by
  induction le generalizing i with
  | nil => simp at found
  | cons h _ ih =>
      cases i with
      | zero => simp at found; subst found; exact ⟨_, rfl, h⟩
      | succ i => simpa using ih (by simpa using found)

private theorem usages_le_set {us : List Usage} {i : Nat} {u v : Usage} (found : us[i]? = some u)
    (le : u.Le v) : List.Forall₂ Usage.Le us (us.set i v) := by
  induction us generalizing i with
  | nil => simp at found
  | cons x us ih =>
      cases i with
      | zero => simp at found; subst found; exact .cons le (usages_le_refl _)
      | succ i => exact .cons (Usage.le_refl _) (ih (by simpa using found))

private theorem Held.le_refl (h : Held) : h.Le h := ⟨usages_le_refl _, DbState.le_refl _⟩

private theorem Held.le_trans {a b c : Held} (ab : a.Le b) (bc : b.Le c) : a.Le c :=
  ⟨usages_le_trans ab.1 bc.1, DbState.le_trans ab.2 bc.2⟩

private theorem Held.le_use {held : Held} (live : held.db = .live) :
    held.Le ⟨held.usages, .used⟩ :=
  ⟨usages_le_refl _, .inr ⟨live, rfl⟩⟩

private theorem Held.enter_le {a b : Held} (le : a.Le b) : a.enter = b.enter := by
  have : a.usages.map Usage.enter = b.usages.map Usage.enter := by
    obtain ⟨h, _⟩ := le
    generalize a.usages = x, b.usages = y at h ⊢
    induction h with
    | nil => rfl
    | cons h _ ih => simp [Usage.enter_le h, ih]
  simp [Held.enter, this]

private theorem Held.bindAll_le {a b : Held} (us : List Usage) (le : a.Le b) :
    (a.bindAll us).Le (b.bindAll us) :=
  ⟨List.rel_append (usages_le_refl us) le.1, le.2⟩

private theorem Held.bind_le {a b : Held} (u : Usage) (le : a.Le b) : (a.bind u).Le (b.bind u) :=
  ⟨.cons (Usage.le_refl u) le.1, le.2⟩

private theorem Held.drop_le {a b : Held} (n : Nat) (le : a.Le b) : (a.drop n).Le (b.drop n) :=
  ⟨List.forall₂_drop n le.1, le.2⟩

private theorem Held.drop_bindAll (held : Held) (ctor : CtorDecl) :
    (held.bindAll (ctor.fieldUsages sig)).drop ctor.fields.length = held := by
  have : (ctor.fieldUsages sig).length = ctor.fields.length := by simp [CtorDecl.fieldUsages]
  simp [Held.bindAll, Held.drop, ← this]

/-! ## Lending, passing on and reading, with less used up -/

private theorem Lends.lower {fresher held : Held}
    (lends : Lends cur k ctx locals eff held argument version) (le : fresher.Le held) :
    Lends cur k ctx locals eff fresher argument version := by
  cases lends with
  | var found usage live outer =>
      obtain ⟨u, hu, hle⟩ := usages_le_get le.1 usage
      exact .var found hu (Usage.live_of_le hle live) outer
  | live isLive inScope => exact .live (DbState.live_of_le le.2 isLive) inScope
  | inside isInside inScope reads =>
      refine .inside ?_ inScope reads
      rcases le.2 with e | ⟨_, e⟩
      · rw [e]; exact isInside
      · rw [isInside] at e; cases e

private theorem ReadsLive.lower {fresher held : Held}
    (reads : ReadsLive sig cur k ctx locals eff held effect) (le : fresher.Le held) :
    ReadsLive sig cur k ctx locals eff fresher effect := by
  cases reads with
  | pure => exact .pure
  | caller => exact .caller
  | var hasDb isLocal found usage live =>
      obtain ⟨u, hu, hle⟩ := usages_le_get le.1 usage
      exact .var hasDb isLocal found hu (Usage.live_of_le hle live)
  | live isLive inScope => exact .live (DbState.live_of_le le.2 isLive) inScope

private theorem CallOk.lower {fresher held : Held}
    (ok : CallOk sig cur k ctx locals eff held function effect) (le : fresher.Le held) :
    CallOk sig cur k ctx locals eff fresher function effect :=
  ok.imp id fun reads => ReadsLive.lower reads le

private theorem PassesOn.le {held after : Held}
    (passes : PassesOn cur k ctx locals level held argument version after) : held.Le after := by
  cases passes with
  | var _ _ usage passAt =>
      exact ⟨usages_le_set usage (Usage.eq_of_le_passAt (Usage.le_refl _) passAt).2.2,
        DbState.le_refl _⟩
  | live isLive _ => exact Held.le_use isLive

private theorem Lends.runtimeTyping {held : Held}
    (lends : Lends cur k ctx locals eff held argument version) :
    RuntimeTyping sig k ctx eff argument (Ty.db version) := by
  cases lends with
  | var found _ _ _ => exact .var found (Scheme.instanceIn_mono.mpr rfl)
  | live _ inScope => exact .db inScope
  | inside _ inScope _ => exact .db inScope

private theorem PassesOn.runtimeTyping {held after : Held}
    (passes : PassesOn cur k ctx locals level held argument version after) :
    RuntimeTyping sig k ctx eff argument (Ty.db version) := by
  cases passes with
  | var found _ _ _ => exact .var found (Scheme.instanceIn_mono.mpr rfl)
  | live _ inScope => exact .db inScope

private theorem CallOk.canRead {held : Held}
    (ok : CallOk sig cur k ctx locals eff held function effect) : CanRead k ctx eff effect := by
  rcases ok with ⟨_, can⟩ | reads
  · exact can
  · cases reads with
    | pure => exact .pure
    | caller => exact .caller
    | var _ _ found _ _ => exact .var found
    | live _ inScope => exact .db inScope

/-- A type of this form is not affine. -/
private theorem hidden_ok (k : Nat) (count : Nat) :
    ∀ ty ∈ List.replicate count (.prim .int : SemTy),
      ty.WF k ∧ ¬ ty.Affine sig ∧ ty.ModesOk sig := by
  intro ty mem
  obtain rfl := List.eq_of_mem_replicate mem
  exact ⟨by simp [Ty.WF, Ty.Scoped], by simp [Ty.Affine, Ty.head?], by simp [Ty.ModesOk]⟩

namespace Owned

/-! ## Structure -/

/-- What an owned program says about types. -/
theorem runtimeTyping (owned : Owned sig cur k ctx locals eff before expr ty after) :
    RuntimeTyping sig k ctx eff expr ty := by
  induction owned with
  | lit => exact .lit
  | primOp found inst => exact .primOp found inst
  | ctor found inst => exact .ctor found inst
  | entity isEntity inScope => exact .entity isEntity inScope
  | db _ _ inScope => exact .db inScope
  | varFree found inst _ _ => exact .var found inst
  | varConsume found inst _ _ => exact .var found inst
  | lambda wf ok effWF modeWF affine _ ih => exact .lambda wf ok effWF modeWF affine ih
  | app _ _ _ callOk ihf iha => exact .app ihf iha callOk.canRead
  | appLend _ _ lends callOk _ ih => exact .app ih lends.runtimeTyping callOk.canRead
  | appWaiting found inst _ inScope can =>
      exact .app (.primOp found inst) (.db inScope) can
  | appAt _ _ passes callOk ih => exact .app ih passes.runtimeTyping callOk.canRead
  | letIn wf _ _ ihr ihb => exact .letIn wf ihr ihb
  | fix wf ok notAffine _ ih => exact .fix wf ok notAffine ih
  | «match» _ found arity _ nonempty patterns binders _ _ ihs ihb =>
      refine .match ihs found arity nonempty patterns binders ?_
      intro pattern body ctor mem atCtor k' le hidden length ok
      obtain ⟨i, atIndex⟩ := List.getElem?_of_mem mem
      exact ihb i pattern body ctor atIndex atCtor k' le hidden length ok

/-- Running code only uses things up. -/
theorem le (owned : Owned sig cur k ctx locals eff before expr ty after) :
    before.Le after := by
  induction owned with
  | lit => exact Held.le_refl _
  | primOp _ _ => exact Held.le_refl _
  | ctor _ _ => exact Held.le_refl _
  | entity _ _ => exact Held.le_refl _
  | db _ isLive _ => exact Held.le_use isLive
  | varFree _ _ _ _ => exact Held.le_refl _
  | varConsume _ _ _ usage =>
      exact ⟨usages_le_set usage (.inr (.inl ⟨rfl, rfl⟩)), DbState.le_refl _⟩
  | lambda _ _ _ _ _ _ _ => exact Held.le_refl _
  | app _ _ _ _ ihf iha => exact Held.le_trans ihf iha
  | appLend _ _ _ _ le ih => exact Held.le_trans ih le
  | appWaiting _ _ _ _ _ => exact Held.le_refl _
  | appAt _ _ passes _ ih => exact Held.le_trans ih passes.le
  | @letIn k _ _ _ _ _ _ scheme _ _ _ _ _ _ _ _ ihr ihb =>
      obtain ⟨ty, inst⟩ := Scheme.InstanceIn.exists sig k scheme
      have first := ihr k (Nat.le_refl _) ty inst
      obtain ⟨usages, db⟩ := ihb
      cases usages with
      | cons _ rest => exact Held.le_trans first ⟨rest, db⟩
  | fix _ _ _ _ _ => exact Held.le_refl _
  | @«match» k ctx locals eff _ _ type args _ decl branches _ after branchAfter _ _ _ _ nonempty
      patterns _ _ ends ihs ihb =>
      refine Held.le_trans ihs ?_
      cases branches with
      | nil => exact absurd rfl nonempty
      | cons branch rest =>
          obtain ⟨pattern, body⟩ := branch
          have bound := (patterns pattern (by simp)).2
          have atCtor := List.getElem?_eq_getElem bound
          have inBranch := ihb 0 pattern body _ rfl atCtor k (Nat.le_refl _) _
            List.length_replicate (hidden_ok k _)
          have := Held.drop_le (decl.ctors[pattern.ctor.index]).fields.length inBranch
          rw [Held.drop_bindAll] at this
          exact Held.le_trans this (ends 0 pattern body _ rfl atCtor)

/-- Types are well formed. -/
theorem regular (ctxWF : ctx.WF k)
    (owned : Owned sig cur k ctx locals eff before expr ty after) : ty.WF k := by
  induction owned with
  | @lit _ _ _ _ _ literal => cases literal <;> simp [PrimLit.ty, Ty.WF, Ty.Scoped]
  | primOp found inst => exact inst.wf (PrimOp.scheme_ok found).1 (Nat.zero_le _)
  | ctor found inst => exact inst.wf (Signature.ctorScheme_ok found).1 (Nat.zero_le _)
  | entity _ inScope => exact ⟨by simp [Ty.Scoped], inScope⟩
  | db _ _ inScope => exact ⟨by simp [Ty.Scoped], inScope⟩
  | varFree found inst _ _ =>
      exact inst.wf (ctxWF _ (List.mem_of_getElem? found)) (Nat.le_refl _)
  | varConsume found inst _ _ =>
      exact inst.wf (ctxWF _ (List.mem_of_getElem? found)) (Nat.le_refl _)
  | lambda wf _ effWF modeWF _ _ ih =>
      refine ⟨wf, modeWF, effWF, ih ?_⟩
      intro scheme mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact wf
      · exact ctxWF _ mem
  | app _ _ _ _ ihf _ => exact (ihf ctxWF).2.2.2
  | appLend _ _ _ _ _ ih => exact (ih ctxWF).2.2.2
  | appWaiting found inst _ _ _ => exact (inst.wf (PrimOp.scheme_ok found).1 (Nat.zero_le _)).2.2.2
  | appAt _ _ _ _ ih => exact (ih ctxWF).2.2.2
  | letIn wf _ _ _ ih =>
      refine ih ?_
      intro scheme mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact wf
      · exact ctxWF _ mem
  | fix wf _ _ _ _ => exact wf
  | @«match» k ctx locals eff _ _ type args _ decl branches _ after branchAfter _ found arity _
      nonempty patterns _ _ _ ihs ihb =>
      cases branches with
      | nil => exact absurd rfl nonempty
      | cons branch rest =>
          obtain ⟨pattern, body⟩ := branch
          have bound := (patterns pattern (by simp)).2
          have atCtor := List.getElem?_eq_getElem bound
          refine ihb 0 pattern body _ rfl atCtor k (Nat.le_refl _) _
            List.length_replicate (hidden_ok k _) ?_
          have argsWF := (Ty.apps_wf.mp (ihs ctxWF)).2
          intro scheme mem
          rcases List.mem_append.mp mem with mem | mem
          · refine CtorDecl.fieldCtx_wf found (List.getElem_mem bound)
              ⟨arity, List.length_replicate⟩ ?_ scheme mem
            intro ty mem
            rcases List.mem_append.mp mem with mem | mem
            · exact argsWF ty mem
            · exact (hidden_ok (sig := sig) k _ ty mem).1
          · exact ctxWF _ mem

/-- More versions in scope. -/
theorem mono_depth (owned : Owned sig cur k ctx locals eff before expr ty after)
    (le : k ≤ k') : Owned sig cur k' ctx locals eff before expr ty after := by
  have wfMono : ∀ {k k' : Nat} {ty : SemTy}, k ≤ k' → ty.WF k → ty.WF k' := fun le wf =>
    Ty.Scoped.mono wf le (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  have canMono : ∀ {k k' : Nat} {ctx : Ctx Empty} {eff effect : SemEff}, k ≤ k' →
      CanRead k ctx eff effect → CanRead k' ctx eff effect := by
    intro _ _ _ _ _ le can
    cases can with
    | pure => exact .pure
    | caller => exact .caller
    | var found => exact .var found
    | db inScope => exact .db (Nat.lt_of_lt_of_le inScope le)
  have readsMono : ∀ {k k' : Nat} {ctx locals eff held effect}, k ≤ k' →
      ReadsLive sig cur k ctx locals eff held effect →
      ReadsLive sig cur k' ctx locals eff held effect := by
    intro _ _ _ _ _ _ _ le reads
    cases reads with
    | pure => exact .pure
    | caller => exact .caller
    | var hasDb isLocal found usage live => exact .var hasDb isLocal found usage live
    | live isLive inScope => exact .live isLive (Nat.lt_of_lt_of_le inScope le)
  have callMono : ∀ {k k' : Nat} {ctx locals eff held function effect}, k ≤ k' →
      CallOk sig cur k ctx locals eff held function effect →
      CallOk sig cur k' ctx locals eff held function effect :=
    fun le ok => ok.imp (fun h => ⟨h.1, canMono le h.2⟩) (readsMono le)
  induction owned generalizing k' with
  | lit => exact .lit
  | primOp found inst => exact .primOp found (inst.mono_depth le)
  | ctor found inst => exact .ctor found (inst.mono_depth le)
  | entity isEntity inScope => exact .entity isEntity (Nat.lt_of_lt_of_le inScope le)
  | db hasDb isLive inScope => exact .db hasDb isLive (Nat.lt_of_lt_of_le inScope le)
  | varFree found inst notAffine usage => exact .varFree found (inst.mono_depth le) notAffine usage
  | varConsume found inst affine usage => exact .varConsume found (inst.mono_depth le) affine usage
  | lambda wf ok effWF modeWF affine _ ih =>
      exact .lambda (wfMono le wf) ok
        (Ty.Eff.Scoped.mono effWF le (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
        (Ty.Mode.Scoped.mono modeWF le (Nat.le_refl _)) affine (ih le)
  | app _ _ given callOk ihf iha => exact .app (ihf le) (iha le) given (callMono le callOk)
  | appLend _ hasDb lends callOk last ih =>
      refine .appLend (ih le) hasDb ?_ (callMono le callOk) last
      cases lends with
      | var found usage live outer => exact .var found usage live outer
      | live isLive inScope => exact .live isLive (Nat.lt_of_lt_of_le inScope le)
      | inside isInside inScope reads =>
          exact .inside isInside (Nat.lt_of_lt_of_le inScope le) reads
  | appWaiting found inst isWaiting inScope can =>
      exact .appWaiting found (inst.mono_depth le) isWaiting (Nat.lt_of_lt_of_le inScope le)
        (canMono le can)
  | appAt _ hasDb passes callOk ih =>
      refine .appAt (ih le) hasDb ?_ (callMono le callOk)
      cases passes with
      | var found isLocal usage passAt => exact .var found isLocal usage passAt
      | live isLive inScope => exact .live isLive (Nat.lt_of_lt_of_le inScope le)
  | letIn wf rhs _ _ ihb =>
      exact .letIn (Ty.Scoped.mono wf le (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
        (fun k'' le' ty inst => rhs k'' (Nat.le_trans le le') ty inst) (ihb le)
  | fix wf ok notAffine _ ih => exact .fix (wfMono le wf) ok notAffine (ih le)
  | «match» _ found arity plain nonempty patterns binders inBranches ends ihs _ =>
      refine .match (ihs le) found arity plain nonempty patterns binders ?_ ends
      intro i pattern body ctor atIndex atCtor k'' le' hidden length ok
      exact inBranches i pattern body ctor atIndex atCtor k'' (Nat.le_trans le le') hidden
        length ok

/-- `carry before after lower`: where code that starts at `before` and ends at
`after` ends if it starts at `lower`, which has less used up: what the code
uses up is used up, and the rest is as in `lower`. -/
def _root_.EPL.Held.carry (before after lower : Held) : Held :=
  ⟨List.zipWith (fun (pair : Usage × Usage) lower => if pair.1 = pair.2 then lower else pair.2)
      (before.usages.zip after.usages) lower.usages,
    if before.db = after.db then lower.db else after.db⟩

/-! ## Carrying -/

private def carryUsages (before after lower : List Usage) : List Usage :=
  List.zipWith (fun (pair : Usage × Usage) lower => if pair.1 = pair.2 then lower else pair.2)
    (before.zip after) lower

private def carryDb (before after lower : DbState) : DbState :=
  if before = after then lower else after

private theorem _root_.EPL.Held.carry_eq (before after lower : Held) :
    Held.carry before after lower =
      ⟨carryUsages before.usages after.usages lower.usages,
        carryDb before.db after.db lower.db⟩ := rfl

private theorem carryUsages_cons (x y z : Usage) (b a l : List Usage) :
    carryUsages (x :: b) (y :: a) (z :: l) = (if x = y then z else y) :: carryUsages b a l := rfl

private theorem carryUsages_self {f b : List Usage} (le : List.Forall₂ Usage.Le f b) :
    carryUsages b b f = f := by
  induction le with
  | nil => rfl
  | cons _ _ ih => simp [carryUsages_cons, ih]

private theorem _root_.EPL.Held.carry_self {f b : Held} (le : f.Le b) : Held.carry b b f = f := by
  simp [Held.carry_eq, carryUsages_self le.1, carryDb]

private theorem carryUsages_comp {l b m a : List Usage} (lb : List.Forall₂ Usage.Le l b)
    (bm : List.Forall₂ Usage.Le b m) (ma : List.Forall₂ Usage.Le m a) :
    carryUsages m a (carryUsages b m l) = carryUsages b a l := by
  induction lb generalizing m a with
  | nil => cases bm; cases ma; rfl
  | @cons z x l b _ _ ih =>
      cases bm with
      | @cons _ y _ m hxy tm =>
          cases ma with
          | @cons _ w _ a hyw ta =>
              simp only [carryUsages_cons, ih tm ta]
              congr 1
              by_cases h1 : x = y
              · subst h1; simp
              · by_cases h2 : y = w
                · subst h2; simp [h1]
                · have h3 : x ≠ w := fun h => h1 (Usage.le_antisymm hxy (h ▸ hyw))
                  simp [h2, h3]

private theorem carryDb_comp {l b m a : DbState} (bm : b.Le m) (ma : m.Le a) :
    carryDb m a (carryDb b m l) = carryDb b a l := by
  unfold carryDb
  cases b <;> cases m <;> cases a <;> simp [DbState.Le] at bm ma ⊢

private theorem _root_.EPL.Held.carry_comp {l b m a : Held}
    (lb : l.Le b) (bm : b.Le m) (ma : m.Le a) :
    Held.carry m a (Held.carry b m l) = Held.carry b a l := by
  simp [Held.carry_eq, carryUsages_comp lb.1 bm.1 ma.1, carryDb_comp bm.2 ma.2]

private theorem le_carryUsages {x m a : List Usage} (xm : List.Forall₂ Usage.Le x m)
    (ma : List.Forall₂ Usage.Le m a) : List.Forall₂ Usage.Le x (carryUsages m a x) := by
  induction xm generalizing a with
  | nil => cases ma; exact .nil
  | cons h _ ih =>
      cases ma with
      | cons h' t' =>
          rw [carryUsages_cons]
          refine .cons ?_ (ih t')
          split
          · exact Usage.le_refl _
          · exact Usage.le_trans h h'

private theorem _root_.EPL.Held.le_carry {x m a : Held} (xm : x.Le m) (ma : m.Le a) :
    x.Le (Held.carry m a x) := by
  refine ⟨le_carryUsages xm.1 ma.1, ?_⟩
  show x.db.Le (carryDb m.db a.db x.db)
  unfold carryDb
  split
  · exact DbState.le_refl _
  · exact DbState.le_trans xm.2 ma.2

private theorem carryUsages_le {f b a : List Usage} (fb : List.Forall₂ Usage.Le f b)
    (ba : List.Forall₂ Usage.Le b a) : List.Forall₂ Usage.Le (carryUsages b a f) a := by
  induction fb generalizing a with
  | nil => cases ba; exact .nil
  | cons h _ ih =>
      cases ba with
      | cons h' t' =>
          rw [carryUsages_cons]
          refine .cons ?_ (ih t')
          split
          · rename_i e; exact e ▸ h
          · exact Usage.le_refl _

private theorem _root_.EPL.Held.carry_le {f b a : Held} (fb : f.Le b) (ba : b.Le a) :
    (Held.carry b a f).Le a := by
  refine ⟨carryUsages_le fb.1 ba.1, ?_⟩
  show (carryDb b.db a.db f.db).Le a.db
  unfold carryDb
  split
  · rename_i e; exact e ▸ fb.2
  · exact DbState.le_refl _

private theorem carryUsages_mono {x m d a : List Usage} (xm : List.Forall₂ Usage.Le x m)
    (md : List.Forall₂ Usage.Le m d) (da : List.Forall₂ Usage.Le d a) :
    List.Forall₂ Usage.Le (carryUsages m d x) (carryUsages m a x) := by
  induction xm generalizing d a with
  | nil => cases md; cases da; exact .nil
  | @cons z y x m h _ ih =>
      cases md with
      | @cons _ w _ d h' t' =>
          cases da with
          | @cons _ v _ a h'' t'' =>
              simp only [carryUsages_cons]
              refine .cons ?_ (ih t' t'')
              by_cases h1 : y = w
              · subst h1
                simp only [if_true]
                split
                · exact Usage.le_refl _
                · exact Usage.le_trans h h''
              · have h3 : y ≠ v := fun e => h1 (Usage.le_antisymm h' (e ▸ h''))
                simp [h1, h3, h'']

private theorem _root_.EPL.Held.carry_mono {x m d a : Held}
    (xm : x.Le m) (md : m.Le d) (da : d.Le a) :
    (Held.carry m d x).Le (Held.carry m a x) := by
  refine ⟨carryUsages_mono xm.1 md.1 da.1, ?_⟩
  show (carryDb m.db d.db x.db).Le (carryDb m.db a.db x.db)
  have h1 := xm.2
  have h2 := md.2
  have h3 := da.2
  revert h1 h2 h3
  unfold carryDb
  cases x.db <;> cases m.db <;> cases d.db <;> cases a.db <;> simp [DbState.Le]

private theorem _root_.EPL.Held.drop_carry (n : Nat) (b a l : Held) :
    (Held.carry b a l).drop n = Held.carry (b.drop n) (a.drop n) (l.drop n) := by
  simp [Held.carry_eq, Held.drop, carryUsages, List.zip, List.drop_zipWith]

private theorem carryUsages_set {f b : List Usage} (le : List.Forall₂ Usage.Le f b) {i : Nat}
    {u v : Usage} (found : b[i]? = some u) (ne : u ≠ v) :
    carryUsages b (b.set i v) f = f.set i v := by
  induction le generalizing i with
  | nil => simp at found
  | cons _ t ih =>
      cases i with
      | zero =>
          simp at found; subst found
          simp [carryUsages_cons, ne, carryUsages_self t]
      | succ i => simp [carryUsages_cons, ih (by simpa using found)]

private theorem _root_.EPL.Held.carry_set {f b : Held} (le : f.Le b) {i : Nat} {u v : Usage}
    (found : b.usages[i]? = some u) (ne : u ≠ v) :
    Held.carry b ⟨b.usages.set i v, b.db⟩ f = ⟨f.usages.set i v, f.db⟩ := by
  simp [Held.carry_eq, carryUsages_set le.1 found ne, carryDb]

private theorem _root_.EPL.Held.carry_use {f b : Held} (le : f.Le b) (live : b.db = .live) :
    Held.carry b ⟨b.usages, .used⟩ f = ⟨f.usages, .used⟩ := by
  simp [Held.carry_eq, carryUsages_self le.1, carryDb, live]

private theorem _root_.EPL.PassesOn.lower {fresher held after : Held}
    (passes : PassesOn cur k ctx locals level held argument version after)
    (le : fresher.Le held) :
    PassesOn cur k ctx locals level fresher argument version
      (Held.carry held after fresher) := by
  cases passes with
  | var found isLocal usage passAt =>
      obtain ⟨u, hu, hle⟩ := usages_le_get le.1 usage
      obtain ⟨rfl, ne, _⟩ := Usage.eq_of_le_passAt hle passAt
      rw [Held.carry_set le usage ne.symm]
      exact .var found isLocal hu passAt
  | live isLive inScope =>
      rw [Held.carry_use le isLive]
      exact .live (DbState.live_of_le le.2 isLive) inScope

/-- Code that is fine with something used up is fine if it is not. -/
theorem lower (owned : Owned sig cur k ctx locals eff before expr ty after)
    (le : fresher.Le before) :
    Owned sig cur k ctx locals eff fresher expr ty (Held.carry before after fresher) ∧
      (Held.carry before after fresher).Le after := by
  refine ⟨?_, Held.carry_le le owned.le⟩
  induction owned generalizing fresher with
  | lit => rw [Held.carry_self le]; exact .lit
  | primOp found inst => rw [Held.carry_self le]; exact .primOp found inst
  | ctor found inst => rw [Held.carry_self le]; exact .ctor found inst
  | entity isEntity inScope => rw [Held.carry_self le]; exact .entity isEntity inScope
  | db hasDb isLive inScope =>
      rw [Held.carry_use le isLive]
      exact .db hasDb (DbState.live_of_le le.2 isLive) inScope
  | varFree found inst notAffine usage =>
      rw [Held.carry_self le]
      obtain ⟨u, hu, hle⟩ := usages_le_get le.1 usage
      rcases hle with rfl | ⟨_, h⟩ | ⟨_, _, h⟩
      · exact .varFree found inst notAffine hu
      · cases h
      · cases h
  | varConsume found inst affine usage =>
      rw [Held.carry_set le usage (by simp)]
      obtain ⟨u, hu, hle⟩ := usages_le_get le.1 usage
      rcases hle with rfl | ⟨_, h⟩ | ⟨_, _, h⟩
      · exact .varConsume found inst affine hu
      · simp at h
      · simp at h
  | lambda wf ok effWF modeWF affine body _ =>
      rw [Held.carry_self le]
      exact .lambda wf ok effWF modeWF affine (Held.enter_le le ▸ body)
  | app ownedF ownedA given callOk ihf iha =>
      have first := Held.carry_le le ownedF.le
      have second := iha first
      rw [Held.carry_comp le ownedF.le ownedA.le] at second
      exact .app (ihf le) second given
        (callOk.lower (Held.carry_le le (Held.le_trans ownedF.le ownedA.le)))
  | appLend ownedF hasDb lends callOk last ih =>
      have first := Held.carry_le le ownedF.le
      refine .appLend (ih le) hasDb (lends.lower first) (callOk.lower first) ?_
      rw [← Held.carry_comp le ownedF.le last]
      exact Held.le_carry first last
  | appWaiting found inst isWaiting inScope can =>
      rw [Held.carry_self le]; exact .appWaiting found inst isWaiting inScope can
  | appAt ownedF hasDb passes callOk ih =>
      have first := Held.carry_le le ownedF.le
      have passed := passes.lower first
      rw [Held.carry_comp le ownedF.le passes.le] at passed
      exact .appAt (ih le) hasDb passed
        (callOk.lower (Held.carry_le le (Held.le_trans ownedF.le passes.le)))
  | @letIn k _ _ _ before _ middle scheme _ _ _ after bound wf rhs body ihr ihb =>
      obtain ⟨ty, inst⟩ := Scheme.InstanceIn.exists sig k scheme
      have rhsLe := (rhs k (Nat.le_refl _) ty inst).le
      have first := Held.carry_le le rhsLe
      have bodyLe := body.le
      have restLe : middle.Le after := by
        obtain ⟨usages, db⟩ := bodyLe
        cases usages with
        | cons _ rest => exact ⟨rest, db⟩
      have inBody := ihb (Held.bind_le _ first)
      have eq : Held.carry (middle.bind (Usage.ofTy sig scheme.body)) (after.bind bound)
          ((Held.carry before middle fresher).bind (Usage.ofTy sig scheme.body)) =
          (Held.carry before after fresher).bind
            (if Usage.ofTy sig scheme.body = bound then Usage.ofTy sig scheme.body
              else bound) := by
        rw [← Held.carry_comp le rhsLe restLe]
        rfl
      rw [eq] at inBody
      exact .letIn wf (fun k' le' ty inst => ihr k' le' ty inst le) inBody
  | fix wf ok notAffine body _ =>
      rw [Held.carry_self le]
      exact .fix wf ok notAffine (Held.enter_le le ▸ body)
  | @«match» k ctx locals eff before _ type args middle decl branches _ after branchAfter
      scrutinee found arity plain nonempty patterns binders inBranches ends ihs ihb =>
      have scrutineeLe := scrutinee.le
      have first := Held.carry_le le scrutineeLe
      have branchLe : ∀ (i : Nat) pattern body ctor, branches[i]? = some (pattern, body) →
          decl.ctors[pattern.ctor.index]? = some ctor →
          (middle.bindAll (ctor.fieldUsages sig)).Le (branchAfter i) ∧
            middle.Le ((branchAfter i).drop ctor.fields.length) := by
        intro i pattern body ctor atIndex atCtor
        have inner := (inBranches i pattern body ctor atIndex atCtor k (Nat.le_refl _) _
          List.length_replicate (hidden_ok k _)).le
        refine ⟨inner, ?_⟩
        have := Held.drop_le ctor.fields.length inner
        rwa [Held.drop_bindAll] at this
      have middleLe : middle.Le after := by
        cases branches with
        | nil => exact absurd rfl nonempty
        | cons branch rest =>
            obtain ⟨pattern, body⟩ := branch
            have bound := (patterns pattern (by simp)).2
            have atCtor := List.getElem?_eq_getElem bound
            exact Held.le_trans (branchLe 0 pattern body _ rfl atCtor).2
              (ends 0 pattern body _ rfl atCtor)
      let next : Nat → Held := fun i =>
        match branches[i]?.bind (fun branch => decl.ctors[branch.1.ctor.index]?) with
        | some c =>
            Held.carry (middle.bindAll (c.fieldUsages sig)) (branchAfter i)
              ((Held.carry before middle fresher).bindAll (c.fieldUsages sig))
        | none => fresher
      have nextEq : ∀ (i : Nat) pattern body ctor, branches[i]? = some (pattern, body) →
          decl.ctors[pattern.ctor.index]? = some ctor →
          next i = Held.carry (middle.bindAll (ctor.fieldUsages sig)) (branchAfter i)
            ((Held.carry before middle fresher).bindAll (ctor.fieldUsages sig)) := by
        intro i pattern body ctor atIndex atCtor
        simp [next, atIndex, atCtor]
      refine .match (branchAfter := next) (ihs le) found arity plain nonempty patterns binders
        ?_ ?_
      · intro i pattern body ctor atIndex atCtor k' le' hidden length ok
        rw [nextEq i pattern body ctor atIndex atCtor]
        exact ihb i pattern body ctor atIndex atCtor k' le' hidden length ok
          (Held.bindAll_le _ first)
      · intro i pattern body ctor atIndex atCtor
        rw [nextEq i pattern body ctor atIndex atCtor, Held.drop_carry, Held.drop_bindAll,
          Held.drop_bindAll, ← Held.carry_comp le scrutineeLe middleLe]
        exact Held.carry_mono first (branchLe i pattern body ctor atIndex atCtor).2
          (ends i pattern body ctor atIndex atCtor)

/-- Code that runs without the current db, or does not run yet, does not depend
on which db is current. -/
theorem retarget (owned : Owned sig cur k ctx locals eff before expr ty after)
    (notLive : before.db ≠ .live) (cur' : VersionTag) :
    after.db = before.db ∧ Owned sig cur' k ctx locals eff before expr ty after := by
  refine ⟨DbState.eq_of_le owned.le.2 notLive, ?_⟩
  induction owned with
  | lit => exact .lit
  | primOp found inst => exact .primOp found inst
  | ctor found inst => exact .ctor found inst
  | entity isEntity inScope => exact .entity isEntity inScope
  | db _ isLive _ => exact absurd isLive notLive
  | varFree found inst notAffine usage => exact .varFree found inst notAffine usage
  | varConsume found inst affine usage => exact .varConsume found inst affine usage
  | lambda wf ok effWF modeWF affine _ ih =>
      exact .lambda wf ok effWF modeWF affine (ih (by simp [Held.enter, Held.bind]))
  | app ownedF ownedA given callOk ihf iha =>
      have middle := DbState.eq_of_le ownedF.le.2 notLive
      have last := DbState.eq_of_le ownedA.le.2 (middle ▸ notLive)
      refine .app (ihf notLive) (iha (middle ▸ notLive)) given ?_
      refine callOk.imp id fun reads => ?_
      cases reads with
      | pure => exact .pure
      | caller => exact .caller
      | var hasDb isLocal found usage live => exact .var hasDb isLocal found usage live
      | live isLive _ => exact absurd (last.trans middle ▸ isLive) notLive
  | appLend ownedF hasDb lends callOk le ih =>
      have middle := DbState.eq_of_le ownedF.le.2 notLive
      refine .appLend (ih notLive) hasDb ?_ (callOk.imp id fun reads => ?_) le
      · cases lends with
        | var found usage live outer => exact .var found usage live outer
        | live isLive _ => exact absurd (middle ▸ isLive) notLive
        | inside isInside inScope reads => exact .inside isInside inScope reads
      · cases reads with
        | pure => exact .pure
        | caller => exact .caller
        | var hasDb isLocal found usage live => exact .var hasDb isLocal found usage live
        | live isLive _ => exact absurd (middle ▸ isLive) notLive
  | appWaiting found inst isWaiting inScope can =>
      exact .appWaiting found inst isWaiting inScope can
  | appAt ownedF hasDb passes callOk ih =>
      have middle := DbState.eq_of_le ownedF.le.2 notLive
      have last := DbState.eq_of_le passes.le.2 (middle ▸ notLive)
      refine .appAt (ih notLive) hasDb ?_ (callOk.imp id fun reads => ?_)
      · cases passes with
        | var found isLocal usage passAt => exact .var found isLocal usage passAt
        | live isLive _ => exact absurd (middle ▸ isLive) notLive
      · cases reads with
        | pure => exact .pure
        | caller => exact .caller
        | var hasDb isLocal found usage live => exact .var hasDb isLocal found usage live
        | live isLive _ => exact absurd (last.trans middle ▸ isLive) notLive
  | @letIn k _ _ _ _ _ _ scheme _ _ _ _ _ wf rhs _ ihr ihb =>
      obtain ⟨ty, inst⟩ := Scheme.InstanceIn.exists sig k scheme
      have middle := DbState.eq_of_le (rhs k (Nat.le_refl _) ty inst).le.2 notLive
      exact .letIn wf (fun k' le ty inst => ihr k' le ty inst notLive)
        (ihb (by simpa [Held.bind, middle] using notLive))
  | fix wf ok notAffine _ ih =>
      exact .fix wf ok notAffine (ih (by simp [Held.enter, Held.bind]))
  | «match» scrutinee found arity plain nonempty patterns binders _ ends ihs ihb =>
      have middle := DbState.eq_of_le scrutinee.le.2 notLive
      refine .match (ihs notLive) found arity plain nonempty patterns binders ?_ ends
      intro i pattern body ctor atIndex atCtor k' le hidden length ok
      exact ihb i pattern body ctor atIndex atCtor k' le hidden length ok
        (by simpa [Held.bindAll, middle] using notLive)

/-! ## Values -/

/-- The value holds a db that whoever has the value owns: it is one, or a
constructor applied to such a value. (A db inside a function or lent to
`fold` is not owned.) -/
def _root_.EPL.Expr.holdsDb : Expr A → Bool
  | .versioned (.db _) => true
  | .app function argument _ _ =>
      match function.spine.1 with
      | .ctor _ => function.holdsDb || argument.holdsDb
      | _ => false
  | _ => false

/-! ## Spines of operators and constructors -/

/-- `Peels head n ty`: `ty` is what is left of `head` after `n` arguments. -/
private inductive Peels (head : SemTy) : Nat → SemTy → Prop
  | zero : Peels head 0 head
  | succ : Peels head n (.arrow domain mode effect codomain) → Peels head (n + 1) codomain

/-- `ty` is an instance of the scheme of an operator or a constructor. -/
private def HeadTy (sig : Signature) (k : Nat) : Elab → SemTy → Prop
  | .primOp op, ty => ∃ scheme, op.scheme sig = some scheme ∧ scheme.InstanceIn sig k ty
  | .ctor ref, ty => ∃ scheme, sig.ctorScheme ref = some scheme ∧ scheme.InstanceIn sig k ty
  | _, _ => False

private def IsHead : Elab → Prop
  | .primOp _ | .ctor _ => True
  | _ => False

private theorem spine_types (expr : Elab) :
    ∀ {k ctx locals eff before ty after},
      Owned sig cur k ctx locals eff before expr ty after → IsHead expr.spine.1 →
      ∃ headTy, HeadTy sig k expr.spine.1 headTy ∧ Peels headTy expr.spine.2.length ty := by
  induction expr using Expr.induction with
  | lit _ => intro _ _ _ _ _ _ _ _ h; exact h.elim
  | var _ => intro _ _ _ _ _ _ _ _ h; exact h.elim
  | lambda _ _ _ _ => intro _ _ _ _ _ _ _ _ h; exact h.elim
  | letIn _ _ _ _ _ => intro _ _ _ _ _ _ _ _ h; exact h.elim
  | fix _ _ _ => intro _ _ _ _ _ _ _ _ h; exact h.elim
  | «match» _ _ _ _ => intro _ _ _ _ _ _ _ _ h; exact h.elim
  | versioned _ => intro _ _ _ _ _ _ _ _ h; exact h.elim
  | primOp op =>
      intro _ _ _ _ _ ty _ owned _
      cases owned with
      | primOp found inst => exact ⟨ty, ⟨_, found, inst⟩, .zero⟩
  | ctor ref =>
      intro _ _ _ _ _ ty _ owned _
      cases owned with
      | ctor found inst => exact ⟨ty, ⟨_, found, inst⟩, .zero⟩
  | app function argument passing via ih _ _ =>
      intro k _ _ _ _ _ _ owned isHead
      have spine : (Expr.app function argument passing via).spine =
          (function.spine.1, function.spine.2 ++ [argument]) := rfl
      rw [spine] at isHead ⊢
      simp only [List.length_append, List.length_cons, List.length_nil]
      cases owned with
      | app owned _ _ _ =>
          obtain ⟨headTy, h, peels⟩ := ih owned isHead
          exact ⟨headTy, h, .succ peels⟩
      | appLend owned _ _ _ _ =>
          obtain ⟨headTy, h, peels⟩ := ih owned isHead
          exact ⟨headTy, h, .succ peels⟩
      | appAt owned _ _ _ =>
          obtain ⟨headTy, h, peels⟩ := ih owned isHead
          exact ⟨headTy, h, .succ peels⟩
      | appWaiting found inst _ _ _ => exact ⟨_, ⟨_, found, inst⟩, .succ .zero⟩

private theorem Peels.foldr {α : Type} {g : α → SemTy} {mode : α → SemMode} {result : SemTy}
    (notArrow : ∀ d m e r, result ≠ .arrow d m e r) {l : List α} {n : Nat}
    {domain codomain : SemTy} {m : SemMode} {effect : SemEff}
    (peels : Peels (l.foldr (fun x rest => .arrow (g x) (mode x) .pure rest) result) n
      (.arrow domain m effect codomain)) :
    ∃ x, ∃ h : n < l.length, l[n] = x ∧ domain = g x ∧ m = mode x ∧ effect = .pure ∧
      codomain = (l.drop (n + 1)).foldr
        (fun x rest => .arrow (g x) (mode x) .pure rest) result := by
  have step : ∀ n d m e r, n ≤ l.length →
      (.arrow d m e r : SemTy) =
        (l.drop n).foldr (fun x rest => .arrow (g x) (mode x) .pure rest) result →
      ∃ h : n < l.length, d = g l[n] ∧ m = mode l[n] ∧ e = .pure ∧
        r = (l.drop (n + 1)).foldr (fun x rest => .arrow (g x) (mode x) .pure rest) result := by
    intro n d m e r le eq
    have lt : n < l.length := by
      apply Nat.lt_of_le_of_ne le
      rintro rfl
      rw [List.drop_length] at eq
      exact notArrow _ _ _ _ eq.symm
    rw [List.drop_eq_getElem_cons lt, List.foldr_cons] at eq
    injection eq with h1 h2 h3 h4
    exact ⟨lt, h1, h2, h3, h4⟩
  have all : ∀ n ty,
      Peels (l.foldr (fun x rest => .arrow (g x) (mode x) .pure rest) result) n ty →
      n ≤ l.length ∧
        ty = (l.drop n).foldr (fun x rest => .arrow (g x) (mode x) .pure rest) result := by
    intro n ty peels
    induction peels with
    | zero => exact ⟨Nat.zero_le _, rfl⟩
    | succ _ ih =>
        obtain ⟨lt, _, _, _, eq⟩ := step _ _ _ _ _ ih.1 ih.2
        exact ⟨lt, eq⟩
  obtain ⟨le, eq⟩ := all _ _ peels
  obtain ⟨lt, h⟩ := step _ _ _ _ _ le eq
  exact ⟨_, lt, rfl, h⟩

private theorem instantiate_arrows (args : List SemTy) (effects : List SemEff)
    (modes : List SemMode) (domains : List SemTy) (codomain : SemTy) :
    (Ty.arrows domains codomain).instantiate args effects modes =
      domains.foldr
        (fun d rest => .arrow (d.instantiate args effects modes) .borrow .pure rest)
        (codomain.instantiate args effects modes) := by
  induction domains with
  | nil => rfl
  | cons d ds ih =>
      show Ty.arrow (d.instantiate args effects modes) .borrow .pure
        ((Ty.arrows ds codomain).instantiate args effects modes) = _
      rw [ih]
      rfl

/-- The next argument of a constructor that still waits for one. -/
private theorem ctor_arrow {ref : CtorRef} {headTy : SemTy} (head : HeadTy sig k (.ctor ref) headTy)
    (peels : Peels headTy n (.arrow domain mode effect codomain)) :
    effect = .pure ∧ (∀ level, mode ≠ .rigid level) ∧ (mode = .borrow → ¬ domain.Affine sig) ∧
      (domain.Affine sig → codomain.Affine sig) := by
  obtain ⟨scheme, found, inst⟩ := head
  obtain ⟨decl, ctor, data, atIndex, rfl⟩ := Signature.ctorScheme_eq_some found
  obtain ⟨args, hidden, _, _, ok, rfl⟩ :=
    DataDecl.ctorScheme_instanceIn data (List.mem_of_getElem? atIndex) inst
  obtain ⟨field, lt, atField, rfl, rfl, rfl, rfl⟩ :=
    Peels.foldr (fun _ _ _ _ => Ty.apps_con_ne_arrow) peels
  have affine : (field.instantiate (args ++ hidden) [] []).Affine sig ↔ field.Affine sig :=
    Ty.affine_instantiate fun arg mem => (ok arg mem).2.1
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro level
    unfold Ty.fieldMode
    split <;> simp
  · intro borrow isAffine
    rw [Ty.fieldMode, if_pos (affine.mp isAffine)] at borrow
    cases borrow
  · intro isAffine
    have fieldAffine := affine.mp isAffine
    obtain ⟨stored, _, closed⟩ := Signature.data?_eq_some data
    have mem : ctor ∈ decl.ctors := List.mem_of_getElem? atIndex
    have last : n + 1 = ctor.fields.length := by
      by_contra ne
      have lt' : n < ctor.fields.dropLast.length := by simp; omega
      have : field ∈ ctor.fields.dropLast := by
        rw [← atField]
        exact List.mem_of_getElem (i := n) (h := lt') (by simp)
      exact closed.2.1 ctor mem field this fieldAffine
    have declAffine : decl.affine = true := by
      cases h : decl.affine with
      | true => rfl
      | false =>
          exact absurd fieldAffine (closed.1 h ctor mem field (atField ▸ List.getElem_mem lt))
    rw [last, List.drop_length, List.foldr_nil]
    simp [Ty.Affine, Ty.head?_apps, Ty.head?, Signature.isAffine, stored, declAffine]

/-- The next argument of an operator that, given it, is still a value. -/
private theorem op_arrow {op : PrimOp} {headTy : SemTy} (head : HeadTy sig k (.primOp op) headTy)
    (peels : Peels headTy n (.arrow domain mode effect codomain))
    (waits : ∀ arity, op.arity = some arity → n + 1 < arity) :
    (op.arity = none → effect = .pure) ∧ (∀ level, mode ≠ .rigid level) ∧
      (domain.Affine sig → (∃ entity, op = .db (.fold entity)) ∧ n = 0 ∧ mode = .borrow) := by
  obtain ⟨scheme, found, inst⟩ := head
  have prim : ∀ p : PrimTy, ¬ (Ty.prim p : SemTy).Affine sig := by
    intro p; simp [Ty.Affine, Ty.head?]
  have binary : ∀ (p : PrimTy) (result : SemTy), op.arity = some 2 →
      headTy = Ty.arrows [.prim p, .prim p] result →
      (op.arity = none → effect = .pure) ∧ (∀ level, mode ≠ .rigid level) ∧
        (domain.Affine sig → (∃ entity, op = .db (.fold entity)) ∧ n = 0 ∧ mode = .borrow) := by
    intro p result arity eq
    obtain rfl : n = 0 := by have := waits 2 arity; omega
    cases peels
    injection eq with h1 h2 h3 h4
    subst h1 h2
    exact ⟨by simp [arity], by simp, fun h => absurd h (prim p)⟩
  cases op with
  | intAdd =>
      cases found
      exact binary .int _ rfl (Scheme.instanceIn_mono.mp inst)
  | intSub =>
      cases found
      exact binary .int _ rfl (Scheme.instanceIn_mono.mp inst)
  | intLt =>
      simp only [PrimOp.scheme, Option.ite_none_right_eq_some, Option.some.injEq] at found
      obtain ⟨_, rfl⟩ := found
      exact binary .int _ rfl (Scheme.instanceIn_mono.mp inst)
  | charLt =>
      simp only [PrimOp.scheme, Option.ite_none_right_eq_some, Option.some.injEq] at found
      obtain ⟨_, rfl⟩ := found
      exact binary .char _ rfl (Scheme.instanceIn_mono.mp inst)
  | db op =>
      simp only [PrimOp.scheme, DbOp.scheme] at found
      split at found
      case isFalse => cases found
      rename_i hasDb
      obtain ⟨args, effects, modes, _, _, _, ok, _, _, rfl⟩ := inst
      have notAffine : ∀ arg ∈ args, ¬ arg.Affine sig := fun arg mem => (ok arg mem).2.1
      have entityNotAffine : ∀ (entity : DeclId) (version : SemTy),
          (sig.entity? entity).isSome → ¬ (Ty.entity entity version).Affine sig := by
        intro entity version some
        obtain ⟨decl, found⟩ := Option.isSome_iff_exists.mp some
        have := (Signature.entity?_eq_some found).1
        simp [Ty.Affine, Ty.entity, Ty.head?, Signature.isAffine, this]
      have draftNotAffine : ∀ version : SemTy, ¬ (Ty.draft version).Affine sig := by
        intro version
        simp [Ty.Affine, Ty.draft, Ty.head?, Signature.isAffine, hasDb.2.2, draftDecl]
      have draft : ∀ (domains : List SemTy),
          (PrimOp.db op).arity = none →
          (∀ d ∈ domains, ¬ (d.instantiate args effects modes).Affine sig) →
          Peels ((Ty.arrows domains (Ty.draft (.bvar 0))).instantiate args effects modes) n
            (.arrow domain mode effect codomain) →
          ((PrimOp.db op).arity = none → effect = .pure) ∧ (∀ level, mode ≠ .rigid level) ∧
            (domain.Affine sig → (∃ entity, PrimOp.db op = .db (.fold entity)) ∧ n = 0 ∧
              mode = .borrow) := by
        intro domains _ plain peels
        rw [instantiate_arrows] at peels
        obtain ⟨d, lt, atD, rfl, rfl, rfl, _⟩ :=
          Peels.foldr (g := fun d : SemTy => d.instantiate args effects modes)
            (mode := fun _ => .borrow)
            (by intro _ _ _ _ h; simp [Ty.draft, Ty.instantiate, Ty.subst] at h) peels
        exact ⟨fun _ => rfl, by simp,
          fun h => absurd h (plain d (atD ▸ List.getElem_mem lt))⟩
      cases op with
      | field entity column =>
          have := waits 1 rfl; omega
      | id entity =>
          have := waits 1 rfl; omega
      | fold entity =>
          simp only [Option.map_eq_some_iff] at found
          obtain ⟨_, _, rfl⟩ := found
          have bound := waits 3 rfl
          simp only [Scheme.inst] at peels
          have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl
          · cases peels' : peels
            exact ⟨by simp [PrimOp.arity], by simp [Mode.subst],
              fun _ => ⟨⟨_, rfl⟩, rfl, rfl⟩⟩
          · have inv : ∀ head ty, Peels head 1 ty →
                ∃ d m e, head = .arrow d m e ty := by
              intro head ty h
              cases h with
              | succ h => cases h; exact ⟨_, _, _, rfl⟩
            obtain ⟨d, m, e, eq⟩ := inv _ _ peels
            simp only [Ty.instantiate, Ty.subst] at eq
            injection eq with _ _ _ h4
            injection h4 with h1 h2 h3 _
            subst h1 h2
            refine ⟨by simp [PrimOp.arity], by simp [Mode.subst], fun h => ?_⟩
            have : ¬ ((Ty.bvar 1 : SemTy).instantiate args effects modes).Affine sig := by
              rw [Ty.affine_instantiate notAffine]
              simp [Ty.Affine, Ty.head?]
            exact absurd h this
      | assign entity column =>
          simp only [Option.map_eq_some_iff] at found
          obtain ⟨columnTy, columnFound, rfl⟩ := found
          simp only [Signature.column?, bind, Option.bind_eq_some_iff] at columnFound
          obtain ⟨decl, entityFound, atColumn⟩ := columnFound
          refine draft [Ty.entity entity (.bvar 0), columnTy] rfl ?_ peels
          intro d mem
          rw [Ty.affine_instantiate notAffine]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl
          · exact entityNotAffine _ _ (by simp [entityFound])
          · exact ((Signature.entity?_eq_some entityFound).2 _
              (List.mem_of_getElem? atColumn)).2.2
      | insert entity =>
          simp only [Option.map_eq_some_iff] at found
          obtain ⟨decl, entityFound, rfl⟩ := found
          refine draft decl.columns rfl ?_ peels
          intro d mem
          rw [Ty.affine_instantiate notAffine]
          exact ((Signature.entity?_eq_some entityFound).2 _ mem).2.2
      | andThen =>
          cases found
          refine draft [Ty.draft (.bvar 0), Ty.draft (.bvar 0)] rfl ?_ peels
          intro d mem
          rw [Ty.affine_instantiate notAffine]
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem
          subst mem
          exact draftNotAffine _
      | persist =>
          cases found
          obtain rfl : n = 0 := by have := waits 2 rfl; omega
          simp only [Scheme.inst, Ty.instantiate, Ty.subst] at peels
          cases peels' : peels
          refine ⟨by simp [PrimOp.arity], by simp [Mode.subst], fun h => ?_⟩
          have : ¬ ((Ty.draft (.bvar 0) : SemTy).instantiate args effects modes).Affine sig := by
            rw [Ty.affine_instantiate notAffine]
            exact draftNotAffine _
          exact absurd h this

/-! ## Inverting values -/

private theorem _root_.EPL.Held.eq_of_nil_le {state : DbState} {held : Held}
    (le : Held.Le ⟨[], state⟩ held) : held = ⟨[], held.db⟩ := by
  obtain ⟨usages, db⟩ := held
  obtain rfl : usages = [] := List.forall₂_nil_left_iff.mp le.1
  rfl

private theorem holdsDb_primOp {expr : Elab} {op : PrimOp} (head : expr.spine.1 = .primOp op) :
    expr.holdsDb = false := by
  cases expr with
  | versioned _ => cases head
  | app function argument passing via =>
      have : function.spine.1 = .primOp op := head
      simp [Expr.holdsDb, this]
  | _ => rfl

private theorem eq_primOp_of_spine {expr : Elab} {op : PrimOp} (head : expr.spine.1 = .primOp op)
    (none : expr.spine.2.length = 0) : expr = .primOp op := by
  cases expr with
  | app function argument passing via => simp [Expr.spine] at none
  | primOp op' => cases head; rfl
  | _ => cases head

/-- What an owned value says, both for those that hold a db and for those that
hold none. -/
private theorem value_inv (expr : Elab) :
    ∀ {state ty after}, Eval.isValue expr = true →
      Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty after →
      (expr.holdsDb = false → ∀ cur' state',
          Owned sig cur' k [] 0 .pure ⟨[], state'⟩ expr ty ⟨[], state'⟩) ∧
        (expr.holdsDb = true → state = .live ∧ after = ⟨[], .used⟩ ∧ ty.Affine sig) := by
  induction expr using Expr.induction with
  | var _ => intro _ _ _ value; simp [Eval.isValue] at value
  | letIn _ _ _ _ _ => intro _ _ _ value; simp [Eval.isValue] at value
  | fix _ _ _ => intro _ _ _ value; simp [Eval.isValue] at value
  | «match» _ _ _ _ => intro _ _ _ value; simp [Eval.isValue] at value
  | lit _ =>
      intro _ _ _ _ owned
      refine ⟨fun _ _ _ => ?_, fun h => by simp [Expr.holdsDb] at h⟩
      cases owned with
      | lit => exact .lit
  | primOp _ =>
      intro _ _ _ _ owned
      refine ⟨fun _ _ _ => ?_, fun h => by simp [Expr.holdsDb] at h⟩
      cases owned with
      | primOp found inst => exact .primOp found inst
  | ctor _ =>
      intro _ _ _ _ owned
      refine ⟨fun _ _ _ => ?_, fun h => by simp [Expr.holdsDb] at h⟩
      cases owned with
      | ctor found inst => exact .ctor found inst
  | lambda param mode body _ =>
      intro state _ _ _ owned
      refine ⟨fun _ cur' state' => ?_, fun h => by simp [Expr.holdsDb] at h⟩
      cases owned with
      | lambda wf ok effWF modeWF affine body =>
          exact .lambda wf ok effWF modeWF affine
            (body.retarget (by simp [Held.enter, Held.bind]) cur').2
  | versioned value =>
      intro state _ _ _ owned
      cases owned with
      | entity isEntity inScope =>
          exact ⟨fun _ _ _ => .entity isEntity inScope, fun h => by simp [Expr.holdsDb] at h⟩
      | db hasDb isLive inScope =>
          refine ⟨fun h => by simp [Expr.holdsDb] at h, fun _ => ⟨isLive, rfl, ?_⟩⟩
          exact Signature.HasDb.affine hasDb _
  | app function argument passing via ihf iha _ =>
      intro state ty after value owned
      have parts : Eval.isValue function = true ∧ Eval.isValue argument = true ∧
          ((∃ ref, function.spine.1 = .ctor ref) ∨
            ∃ op, function.spine.1 = .primOp op ∧
              ∀ arity, op.arity = some arity → function.spine.2.length + 1 < arity) := by
        simp only [Eval.isValue, Bool.and_eq_true] at value
        refine ⟨value.1.1, value.1.2, ?_⟩
        have condition := value.2
        cases spine : function.spine with
        | mk head operands =>
            rw [spine] at condition
            cases head with
            | ctor ref => exact .inl ⟨ref, rfl⟩
            | primOp op =>
                refine .inr ⟨op, rfl, fun arity h => ?_⟩
                simpa [h] using condition
            | _ => simp at condition
      obtain ⟨functionValue, argumentValue, head⟩ := parts
      rcases head with ⟨ref, head⟩ | ⟨op, head, waits⟩
      · have holdsEq : (Expr.app function argument passing via).holdsDb =
            (function.holdsDb || argument.holdsDb) := by simp [Expr.holdsDb, head]
        have isHead : IsHead function.spine.1 := by rw [head]; trivial
        cases owned with
        | appWaiting _ _ _ _ _ => cases head
        | appLend ownedF hasDb _ _ _ =>
            obtain ⟨headTy, h, peels⟩ := spine_types function ownedF isHead
            rw [head] at h
            exact absurd (Signature.HasDb.affine hasDb _) ((ctor_arrow h peels).2.2.1 rfl)
        | appAt ownedF _ _ _ =>
            obtain ⟨headTy, h, peels⟩ := spine_types function ownedF isHead
            rw [head] at h
            exact absurd rfl ((ctor_arrow h peels).2.1 _)
        | app ownedF ownedA given callOk =>
            obtain ⟨headTy, h, peels⟩ := spine_types function ownedF isHead
            rw [head] at h
            obtain ⟨rfl, _, _, codomainAffine⟩ := ctor_arrow h peels
            have freeF := ihf functionValue ownedF
            have notF : function.holdsDb = false := by
              cases holds : function.holdsDb with
              | false => rfl
              | true =>
                  have := (freeF.2 holds).2.2
                  simp [Ty.Affine, Ty.head?] at this
            have middleLe := ownedF.le
            have mid := Held.eq_of_nil_le middleLe
            rw [mid] at ownedF ownedA
            have argumentInv := iha argumentValue ownedA
            rw [holdsEq, notF, Bool.false_or]
            constructor
            · intro notA cur' state'
              exact .app (freeF.1 notF cur' state') (argumentInv.1 notA cur' state') given
                (.inr .pure)
            · intro holds
              obtain ⟨isLive, afterEq, domainAffine⟩ := argumentInv.2 holds
              exact ⟨DbState.live_of_le middleLe.2 isLive, afterEq, codomainAffine domainAffine⟩
      · have notHolds : (Expr.app function argument passing via).holdsDb = false := by
          simp [Expr.holdsDb, head]
        refine ⟨fun _ cur' state' => ?_, fun h => by simp [notHolds] at h⟩
        have notF := holdsDb_primOp head
        have isHead : IsHead function.spine.1 := by rw [head]; trivial
        have analyse : ∀ {before domain mode effect resultTy middle},
            Owned sig cur k [] 0 .pure before function (.arrow domain mode effect resultTy)
              middle →
            (op.arity = none → effect = .pure) ∧ (∀ level, mode ≠ .rigid level) ∧
              (domain.Affine sig → (∃ entity, op = .db (.fold entity)) ∧
                function.spine.2.length = 0 ∧ mode = .borrow) := by
          intro _ _ _ _ _ _ ownedF
          obtain ⟨headTy, h, peels⟩ := spine_types function ownedF isHead
          rw [head] at h
          exact op_arrow h peels waits
        have waiting : ∀ arity, op.arity = some arity → function.Waiting := fun arity h =>
          ⟨op, function.spine.2, arity, by rw [← head], h, waits arity h⟩
        cases owned with
        | appWaiting found inst isWaiting inScope can =>
            exact .appWaiting found inst isWaiting inScope (by
              cases can with
              | pure => exact .pure
              | caller => exact .caller
              | var found => simp at found
              | db inScope => exact .db inScope)
        | appAt ownedF _ _ _ => exact absurd rfl ((analyse ownedF).2.1 _)
        | appLend ownedF hasDb lends callOk _ =>
            have facts := (analyse ownedF).2.2 (Signature.HasDb.affine hasDb _)
            obtain ⟨⟨entity, rfl⟩, none, _⟩ := facts
            obtain rfl := eq_primOp_of_spine head none
            cases lends with
            | var found _ _ _ => simp at found
            | inside _ _ isReads => cases isReads
            | live _ inScope =>
                cases ownedF with
                | primOp found inst =>
                    exact .appWaiting found inst (waiting 3 rfl) inScope callOk.canRead
        | app ownedF ownedA given callOk =>
            have mid := Held.eq_of_nil_le ownedF.le
            rw [mid] at ownedF ownedA
            have facts := analyse ownedF
            have argumentInv := iha argumentValue ownedA
            cases holds : argument.holdsDb with
            | true =>
                have domainAffine := (argumentInv.2 holds).2.2
                obtain ⟨_, _, borrow⟩ := facts.2.2 domainAffine
                rcases given with own | notAffine
                · rw [borrow] at own; cases own
                · exact absurd domainAffine notAffine
            | false =>
                refine .app ((ihf functionValue ownedF).1 notF cur' state')
                  (argumentInv.1 holds cur' state') given ?_
                cases arity : op.arity with
                | none =>
                    rw [facts.1 arity]
                    exact .inr .pure
                | some arity' =>
                    refine .inl ⟨waiting arity' arity, ?_⟩
                    have := callOk.canRead
                    cases this with
                    | pure => exact .pure
                    | caller => exact .caller
                    | var found => simp at found
                    | db inScope => exact .db inScope

/-- A value that holds no db can be moved anywhere: into a function body,
past a write, or into several places. -/
theorem value_free (value : Eval.Value expr) (holds : expr.holdsDb = false)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty after) (cur' : VersionTag)
    (state' : DbState) :
    Owned sig cur' k [] 0 .pure ⟨[], state'⟩ expr ty ⟨[], state'⟩ := by
  exact (value_inv expr (Eval.isValue_iff.mpr value) owned).1 holds cur' state'

/-- A value that holds a db holds the current one, has an affine type, and can
be used once. -/
theorem value_holds (value : Eval.Value expr) (holds : expr.holdsDb = true)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty after) :
    state = .live ∧ after = ⟨[], .used⟩ ∧ ty.Affine sig := by
  exact (value_inv expr (Eval.isValue_iff.mpr value) owned).2 holds

private theorem shift_app (function argument : Elab) (passing : SemMode) (via : Via Elab)
    (cutoff amount : Nat) : ∃ via', (Expr.app function argument passing via).shift cutoff amount =
      .app (function.shift cutoff amount) (argument.shift cutoff amount) passing via' := by
  cases via <;> exact ⟨_, by rw [Expr.shift]⟩

private theorem shift_spine (cutoff amount : Nat) (expr : Elab) :
    (expr.shift cutoff amount).spine.2.length = expr.spine.2.length ∧
      ∀ op, expr.spine.1 = .primOp op → (expr.shift cutoff amount).spine.1 = .primOp op := by
  induction expr using Expr.induction with
  | app function argument passing via ih _ _ =>
      obtain ⟨via', eq⟩ := shift_app function argument passing via cutoff amount
      rw [eq]
      exact ⟨by simp [Expr.spine, ih.1], fun op h => ih.2 op h⟩
  | var _ => simp [Expr.shift, Expr.spine]
  | _ => simp [Expr.shift, Expr.spine]

private theorem shift_waiting {function : Elab} (waiting : function.Waiting)
    (cutoff amount : Nat) : (function.shift cutoff amount).Waiting := by
  obtain ⟨op, operands, arity, spine, found, lt⟩ := waiting
  have shifted := shift_spine cutoff amount function
  refine ⟨op, (function.shift cutoff amount).spine.2, arity, ?_, found, ?_⟩
  · rw [← shifted.2 op (by rw [spine])]
  · rw [shifted.1, spine]; exact lt

private theorem shiftBranches_eq (cutoff amount : Nat) (branches : List (Pattern × Elab)) :
    Expr.shiftBranches cutoff amount branches =
      branches.map fun branch => (branch.1, branch.2.shift (cutoff + branch.1.binders) amount) := by
  induction branches with
  | nil => simp [Expr.shiftBranches]
  | cons branch rest ih => simp [Expr.shiftBranches]

/-- The same code, under more variables, in a function body that may read more. -/
private theorem extend_aux {inner : Ctx Empty} {usagesIn usagesIn' : List Usage}
    {state state' : DbState}
    (owned : Owned sig cur k inner locals eff ⟨usagesIn, state⟩ expr ty ⟨usagesIn', state'⟩)
    (ctx : Ctx Empty) (amount : Nat) {locals' : Nat} {eff' : SemEff} (le : locals ≤ locals')
    (same : eff = .pure ∨ eff' = eff) (usages : List Usage) :
    Owned sig cur k (inner ++ ctx) locals' eff' ⟨usagesIn ++ usages, state⟩
      (expr.shift inner.length amount) ty ⟨usagesIn' ++ usages, state'⟩ := by
  generalize beforeEq : (⟨usagesIn, state⟩ : Held) = before at owned
  generalize afterEq : (⟨usagesIn', state'⟩ : Held) = after at owned
  have shape : (⟨usagesIn ++ usages, state⟩ : Held) = ⟨before.usages ++ usages, before.db⟩ ∧
      (⟨usagesIn' ++ usages, state'⟩ : Held) = ⟨after.usages ++ usages, after.db⟩ := by
    subst beforeEq afterEq; exact ⟨rfl, rfl⟩
  rw [shape.1, shape.2]
  clear shape beforeEq afterEq usagesIn usagesIn' state state'
  have get : ∀ {α : Type} {xs ys : List α} {i : Nat} {x : α}, xs[i]? = some x →
      (xs ++ ys)[i]? = some x := by
    intro _ xs ys i x h
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  have below : ∀ {α : Type} {xs : List α} {i : Nat} {x : α}, xs[i]? = some x → i < xs.length :=
    fun h => (List.getElem?_eq_some_iff.mp h).1
  have set : ∀ {xs ys : List Usage} {i : Nat} {x v : Usage}, xs[i]? = some x →
      (xs ++ ys).set i v = xs.set i v ++ ys :=
    fun h => List.set_append_left _ _ (below h)
  have canRead : ∀ {k ctx' eff eff' effect}, (eff = Eff.pure ∨ eff' = eff) →
      CanRead k ctx' eff effect → CanRead k (ctx' ++ ctx) eff' effect := by
    intro _ _ _ _ _ same can
    cases can with
    | pure => exact .pure
    | caller =>
        rcases same with rfl | rfl
        · exact .pure
        · exact .caller
    | var found => exact .var (get found)
    | db inScope => exact .db inScope
  have reads : ∀ {usages : List Usage} {k ctx' locals locals' eff eff' held effect},
      locals ≤ locals' →
      (eff = Eff.pure ∨ eff' = eff) →
      ReadsLive sig cur k ctx' locals eff held effect →
      ReadsLive sig cur k (ctx' ++ ctx) locals' eff'
        ⟨held.usages ++ usages, held.db⟩ effect := by
    intro _ _ _ _ _ _ _ _ _ le same r
    cases r with
    | pure => exact .pure
    | caller =>
        rcases same with rfl | rfl
        · exact .pure
        · exact .caller
    | var hasDb isLocal found usage live =>
        exact .var hasDb (Nat.lt_of_lt_of_le isLocal le) (get found) (get usage) live
    | live isLive inScope => exact .live isLive inScope
  have callOk : ∀ {usages : List Usage}
      {k ctx' locals locals' eff eff' held function effect cutoff},
      locals ≤ locals' → (eff = Eff.pure ∨ eff' = eff) →
      CallOk sig cur k ctx' locals eff held function effect →
      CallOk sig cur k (ctx' ++ ctx) locals' eff' ⟨held.usages ++ usages, held.db⟩
        (function.shift cutoff amount) effect :=
    fun le same ok => ok.imp (fun h => ⟨shift_waiting h.1 _ _, canRead same h.2⟩)
      (reads le same)
  induction owned generalizing locals' eff' usages with
  | lit => simp only [Expr.shift]; exact .lit
  | primOp found inst => simp only [Expr.shift]; exact .primOp found inst
  | ctor found inst => simp only [Expr.shift]; exact .ctor found inst
  | entity isEntity inScope => simp only [Expr.shift]; exact .entity isEntity inScope
  | db hasDb isLive inScope => simp only [Expr.shift]; exact .db hasDb isLive inScope
  | varFree found inst notAffine usage =>
      simp only [Expr.shift, if_neg (Nat.not_le.mpr (below found))]
      exact .varFree (get found) inst notAffine (get usage)
  | varConsume found inst affine usage =>
      simp only [Expr.shift, if_neg (Nat.not_le.mpr (below found))]
      try dsimp only
      rw [← set usage]
      exact .varConsume (get found) inst affine (get usage)
  | lambda wf ok effWF modeWF affine _ ih =>
      simp only [Expr.shift]
      have inBody := ih (Nat.le_refl 1) (.inr rfl) (usages.map Usage.enter)
      simp only [Held.bind, Held.enter, List.cons_append, List.length_cons,
        ← List.map_append] at inBody
      exact .lambda wf ok effWF modeWF affine inBody
  | app _ _ given ok ihf iha =>
      obtain ⟨via', eq⟩ := shift_app _ _ _ _ _ amount
      rw [eq]
      exact .app (ihf le same usages) (iha le same usages) given (callOk le same ok)
  | appLend _ hasDb lends ok last ih =>
      obtain ⟨via', eq⟩ := shift_app _ _ _ _ _ amount
      rw [eq]
      refine .appLend (ih le same usages) hasDb ?_ (callOk le same ok)
        ⟨List.rel_append last.1 (usages_le_refl usages), last.2⟩
      cases lends with
      | var found usage live outer =>
          simp only [Expr.shift, if_neg (Nat.not_le.mpr (below found))]
          refine .var (get found) (get usage) live fun outside => ?_
          have old := outer (Nat.le_trans le outside)
          rcases same with rfl | rfl
          · cases old
          · exact old
      | live isLive inScope => simp only [Expr.shift]; exact .live isLive inScope
      | inside isInside inScope isReads =>
          simp only [Expr.shift]
          refine .inside isInside inScope ?_
          rcases same with rfl | rfl
          · cases isReads
          · exact isReads
  | appWaiting found inst isWaiting inScope can =>
      obtain ⟨via', eq⟩ := shift_app _ _ _ _ _ amount
      rw [eq]
      simp only [Expr.shift]
      exact .appWaiting found inst isWaiting inScope (canRead same can)
  | appAt _ hasDb passes ok ih =>
      obtain ⟨via', eq⟩ := shift_app _ _ _ _ _ amount
      rw [eq]
      refine .appAt (ih le same usages) hasDb ?_ (callOk le same ok)
      cases passes with
      | var found isLocal usage passAt =>
          simp only [Expr.shift, if_neg (Nat.not_le.mpr (below found))]
          try dsimp only
          rw [← set usage]
          exact .var (get found) (Nat.lt_of_lt_of_le isLocal le) (get usage) passAt
      | live isLive inScope => simp only [Expr.shift]; exact .live isLive inScope
  | letIn wf _ _ ihr ihb =>
      simp only [Expr.shift]
      exact .letIn wf (fun k' le' ty inst => ihr k' le' ty inst le same usages)
        (ihb (Nat.succ_le_succ le) same usages)
  | fix wf ok notAffine _ ih =>
      simp only [Expr.shift]
      have inBody := ih (Nat.le_refl 1) (.inr rfl) (usages.map Usage.enter)
      simp only [Held.bind, Held.enter, List.cons_append, List.length_cons,
        ← List.map_append] at inBody
      exact .fix wf ok notAffine inBody
  | @«match» k ctx' locals eff before _ type args middle decl branches _ after branchAfter
      scrutinee found arity plain nonempty patterns binders inBranches ends ihs ihb =>
      simp only [Expr.shift, shiftBranches_eq]
      have patternsEq : (branches.map fun branch =>
          (branch.1, branch.2.shift (ctx'.length + branch.1.binders) amount)).map (·.1) =
          branches.map (·.1) := by simp [Function.comp_def]
      have branchAt : ∀ (i : Nat) pattern body, (branches.map fun branch =>
          (branch.1, branch.2.shift (ctx'.length + branch.1.binders) amount))[i]? =
            some (pattern, body) →
          ∃ old, branches[i]? = some (pattern, old) ∧
            body = old.shift (ctx'.length + pattern.binders) amount := by
        intro i pattern body h
        rw [List.getElem?_map, Option.map_eq_some_iff] at h
        obtain ⟨⟨p, b⟩, atIndex, eq⟩ := h
        cases eq
        exact ⟨b, atIndex, rfl⟩
      refine .match (branchAfter := fun i => ⟨(branchAfter i).usages ++ usages, (branchAfter i).db⟩)
        (ihs le same usages) found arity plain (by simpa using nonempty)
        (by rw [patternsEq]; exact patterns) (by rw [patternsEq]; exact binders) ?_ ?_
      · intro i pattern body ctor atIndex atCtor k' le' hidden length ok
        obtain ⟨old, atOld, rfl⟩ := branchAt i pattern body atIndex
        have inner := ihb i pattern old ctor atOld atCtor k' le' hidden length ok
          (locals' := locals' + ctor.fields.length) (eff' := eff') (by omega) same usages
        have count := binders pattern
          (List.mem_map.mpr ⟨_, List.mem_of_getElem? atOld, rfl⟩) ctor atCtor
        have length' : (ctor.fieldCtx args hidden ++ ctx').length =
            ctx'.length + pattern.binders := by
          simp [CtorDecl.fieldCtx, count, Nat.add_comm]
        rw [length', List.append_assoc] at inner
        simpa [Held.bindAll, List.append_assoc] using inner
      · intro i pattern body ctor atIndex atCtor
        obtain ⟨old, atOld, rfl⟩ := branchAt i pattern body atIndex
        have bodyLe := (inBranches i pattern old ctor atOld atCtor k (Nat.le_refl _) _
          List.length_replicate (hidden_ok k _)).le.1.length_eq
        have long : ctor.fields.length ≤ (branchAfter i).usages.length := by
          simp [Held.bindAll, CtorDecl.fieldUsages] at bodyLe; omega
        have ended := ends i pattern old ctor atOld atCtor
        refine ⟨?_, ended.2⟩
        show List.Forall₂ Usage.Le (((branchAfter i).usages ++ usages).drop ctor.fields.length)
          (after.usages ++ usages)
        rw [List.drop_append_of_le_length long]
        exact List.rel_append ended.1 (usages_le_refl usages)

/-- A closed term that runs in a program which itself reads nothing can also be
put in a function body, under any variables. -/
theorem extend (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty ⟨[], state'⟩)
    (ctx : Ctx Empty) (locals : Nat) (eff : SemEff) (usages : List Usage) (amount : Nat) :
    Owned sig cur k ctx locals eff ⟨usages, state⟩ (expr.shift 0 amount) ty
      ⟨usages, state'⟩ := by
  have := extend_aux owned ctx amount (Nat.zero_le locals) (eff' := eff) (.inl rfl) usages
  simpa using this

end Owned

end EPL
