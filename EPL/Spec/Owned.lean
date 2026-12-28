import EPL.Affine
import EPL.Runtime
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

namespace Owned

/-! ## Structure -/

/-- What an owned program says about types. -/
theorem runtimeTyping (owned : Owned sig cur k ctx locals eff before expr ty after) :
    RuntimeTyping sig k ctx eff expr ty := by
  sorry

/-- Running code only uses things up. -/
theorem le (owned : Owned sig cur k ctx locals eff before expr ty after) :
    before.Le after := by
  sorry

/-- Types are well formed. -/
theorem regular (ctxWF : ctx.WF k)
    (owned : Owned sig cur k ctx locals eff before expr ty after) : ty.WF k := by
  sorry

/-- More versions in scope. -/
theorem mono_depth (owned : Owned sig cur k ctx locals eff before expr ty after)
    (le : k ≤ k') : Owned sig cur k' ctx locals eff before expr ty after := by
  sorry

/-- `carry before after lower`: where code that starts at `before` and ends at
`after` ends if it starts at `lower`, which has less used up: what the code
uses up is used up, and the rest is as in `lower`. -/
def _root_.EPL.Held.carry (before after lower : Held) : Held :=
  ⟨List.zipWith (fun (pair : Usage × Usage) lower => if pair.1 = pair.2 then lower else pair.2)
      (before.usages.zip after.usages) lower.usages,
    if before.db = after.db then lower.db else after.db⟩

/-- Code that is fine with something used up is fine if it is not. -/
theorem lower (owned : Owned sig cur k ctx locals eff before expr ty after)
    (le : fresher.Le before) :
    Owned sig cur k ctx locals eff fresher expr ty (Held.carry before after fresher) ∧
      (Held.carry before after fresher).Le after := by
  sorry

/-- Code that runs without the current db, or does not run yet, does not depend
on which db is current. -/
theorem retarget (owned : Owned sig cur k ctx locals eff before expr ty after)
    (notLive : before.db ≠ .live) (cur' : VersionTag) :
    after.db = before.db ∧ Owned sig cur' k ctx locals eff before expr ty after := by
  sorry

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

/-- A value that holds no db can be moved anywhere: into a function body,
past a write, or into several places. -/
theorem value_free (value : Eval.Value expr) (holds : expr.holdsDb = false)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty after) (cur' : VersionTag)
    (state' : DbState) :
    Owned sig cur' k [] 0 .pure ⟨[], state'⟩ expr ty ⟨[], state'⟩ := by
  sorry

/-- A value that holds a db holds the current one, has an affine type, and can
be used once. -/
theorem value_holds (value : Eval.Value expr) (holds : expr.holdsDb = true)
    (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty after) :
    state = .live ∧ after = ⟨[], .used⟩ ∧ ty.Affine sig := by
  sorry

/-- A closed term that runs in a program which itself reads nothing can also be
put in a function body, under any variables. -/
theorem extend (owned : Owned sig cur k [] 0 .pure ⟨[], state⟩ expr ty ⟨[], state'⟩)
    (ctx : Ctx Empty) (locals : Nat) (eff : SemEff) (usages : List Usage) (amount : Nat) :
    Owned sig cur k ctx locals eff ⟨usages, state⟩ (expr.shift 0 amount) ty
      ⟨usages, state'⟩ := by
  sorry

end Owned

end EPL
