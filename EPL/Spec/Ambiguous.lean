import EPL.Least
import EPL.Spec.Pending

/-!
# What it means for a program to be ambiguous

Inference finds the types first and then works out how each db is used, so it
gives up on a program whose types alone leave that open. This file says what
that means without mentioning inference.

* `LooseTyping` types a program without looking at how dbs are used. It writes
  down what would still have to be checked (`Checks`).
* `Contested`: a set of loose typings is contested if everything that is wrong
  in one of them is something they disagree about.
* `Ambiguous`: the program has a contested set of loose typings in which some
  read has more than one possible answer, or something owned may or may not be
  a db.
* `Settled`: the same for the holes of a signature.
-/

namespace EPL

/-! ## Loose typings -/

/-- What a loose typing leaves to be checked, in the order of the program. -/
structure Checks where
  /-- Each application, and the notes that the elaboration has on it. -/
  calls : List (SemCall × Note)
  /-- The types that type variables are instantiated with, and those of `fix`es
  and signatures. -/
  types : List (PendingKind × List SemTy)
  /-- Each lambda: the mode written, the mode chosen, and the parameter's
  type. -/
  lambdas : List (SemMode × SemMode × SemTy)

def Checks.empty : Checks := ⟨[], [], []⟩

instance : Append Checks := ⟨fun left right =>
  ⟨left.calls ++ right.calls, left.types ++ right.types, left.lambdas ++ right.lambdas⟩⟩

/-- `ty` is the instance of `scheme` at `args`: `Scheme.InstanceIn`, but
whether the arguments are affine is not looked at. -/
def Scheme.LooseInstance (k : Nat) (scheme : Scheme Empty) (args : List SemTy) (ty : SemTy) :
    Prop :=
  ∃ (effects : List SemEff) (modes : List SemMode),
    args.length = scheme.arity ∧ effects.length = scheme.effects ∧ modes.length = scheme.modes ∧
    (∀ arg ∈ args, arg.WF k) ∧ (∀ effect ∈ effects, effect.WF k) ∧ (∀ mode ∈ modes, mode.WF k) ∧
    scheme.inst args effects modes = ty

/-- `ty` completes the annotation `ann` at depth `k`, its binders at their
rigid levels. -/
def PolyAnn.Fits (k : Nat) (ann : PolyAnn Template) (ty : SemTy) : Prop :=
  ann.body.Matches ty ∧ ty.WF (k + ann.arity + ann.effects + ann.modes)

mutual
/-- `LooseTyping sig k ctx locals eff src elab checks ty`: `src` has type `ty`
if nobody looks at how dbs are used. The rules are those of `TypingWith`,
except that everything about dbs and modes is written down in `checks` and not
required: how each argument is passed, which db each call reads through, and
which types may be affine. So in

`fun p => fun !db => p.age`

`p` may be a `Person v` and `db` a `Db w` for any `v` and `w`, whether or not
they are the same version, and whatever the function's type says it reads. -/
inductive LooseTyping (sig : Signature) :
    Nat → Ctx Empty → Nat → SemEff → Source → Elab → Checks → SemTy → Prop

  | lit :
      LooseTyping sig k ctx locals eff (.lit literal) (.lit literal) .empty literal.ty

  | primOp :
      op.scheme sig = some scheme →
      scheme.LooseInstance k args ty →
      LooseTyping sig k ctx locals eff (.primOp op) (.primOp op) ⟨[], [(.instantiation, args)], []⟩
        ty

  | ctor :
      sig.ctorScheme ref = some scheme →
      scheme.LooseInstance k args ty →
      LooseTyping sig k ctx locals eff (.ctor ref) (.ctor ref) ⟨[], [(.instantiation, args)], []⟩
        ty

  | var :
      ctx[index]? = some scheme →
      scheme.LooseInstance k args ty →
      LooseTyping sig k ctx locals eff (.var index) (.var index)
        ⟨[], [(.instantiation, args)], []⟩ ty

  | lambda :
      domain.WF k →
      bodyEff.WF k →
      mode.WF k →
      Template.MatchesOpt param domain →
      LooseTyping sig k (.mono domain :: ctx) 1 bodyEff body bodyElab checks bodyTy →
      LooseTyping sig k ctx locals eff (.lambda param written body)
        (.lambda (some domain) mode bodyElab) (⟨[], [], [(written, mode, domain)]⟩ ++ checks)
        (.arrow domain mode bodyEff bodyTy)

  /-- Any notes will do. The call is written down with all that says whether
  they are right. -/
  | app :
      LooseTyping sig k ctx locals eff function functionElab functionChecks
        (.arrow domain mode effect resultTy) →
      LooseTyping sig k ctx locals eff argument argumentElab argumentChecks domain →
      LooseTyping sig k ctx locals eff (.app function argument .own .pure)
        (.app functionElab argumentElab note.1 (note.2.map .var))
        (⟨[(⟨mode, effect, domain, (argumentInfo sig ctx locals argument).1,
            (argumentInfo sig ctx locals argument).2, semLocalTys sig ctx locals, eff⟩, note)],
            [], []⟩ ++
          functionChecks ++ argumentChecks)
        resultTy

  | letMono :
      LooseTyping sig k ctx locals eff rhs rhsElab rhsChecks rhsTy →
      LooseTyping sig k (.mono rhsTy :: ctx) (locals + 1) eff body bodyElab bodyChecks bodyTy →
      LooseTyping sig k ctx locals eff (.letIn none rhs body)
        (.letIn (some ⟨0, 0, 0, rhsTy⟩) rhsElab bodyElab) (rhsChecks ++ bodyChecks) bodyTy

  | letPoly :
      ann.Fits k annTy →
      LooseTyping sig (k + ann.arity + ann.effects + ann.modes) ctx locals eff rhs rhsElab
        rhsChecks annTy →
      LooseTyping sig k
        (⟨ann.arity, ann.effects, ann.modes, annTy.closeRigids k ann.arity ann.effects ann.modes⟩ ::
          ctx)
        (locals + 1) eff body bodyElab bodyChecks bodyTy →
      LooseTyping sig k ctx locals eff (.letIn (some ann) rhs body)
        (.letIn (some ⟨ann.arity, ann.effects, ann.modes, annTy⟩) rhsElab bodyElab)
        (⟨[], [(.annotation, [annTy])], []⟩ ++ rhsChecks ++ bodyChecks) bodyTy

  | fix :
      selfTy.WF k →
      Template.MatchesOpt self selfTy →
      LooseTyping sig k (.mono selfTy :: ctx) 1 .pure body bodyElab checks selfTy →
      LooseTyping sig k ctx locals eff (.fix self body) (.fix (some selfTy) bodyElab)
        (⟨[], [(.fix, [selfTy])], []⟩ ++ checks) selfTy

  | «match» :
      LooseTyping sig k ctx locals eff scrutinee scrutineeElab scrutineeChecks
        (Ty.apps (.con type) args) →
      sig.data? type = some decl →
      args.length = decl.params →
      branches ≠ [] →
      (∀ pattern ∈ branches.map (·.1),
        pattern.ctor.type = type ∧ pattern.ctor.index < decl.ctors.length) →
      (∀ pattern ∈ branches.map (·.1), ∀ ctor, decl.ctors[pattern.ctor.index]? = some ctor →
        pattern.binders = ctor.fields.length) →
      LooseBranches sig k ctx locals eff decl args resultTy branches branchesElab
        branchesChecks →
      resultTy.WF k →
      LooseTyping sig k ctx locals eff (.match scrutinee branches)
        (.match scrutineeElab branchesElab)
        (⟨[], [(.instantiation, args)], []⟩ ++ scrutineeChecks ++ branchesChecks) resultTy

/-- The branches of a match on a type declared as `decl`, applied to `args`,
each of type `resultTy`. -/
inductive LooseBranches (sig : Signature) :
    Nat → Ctx Empty → Nat → SemEff → DataDecl → List SemTy → SemTy →
      List (Pattern × Source) → List (Pattern × Elab) → Checks → Prop

  | nil :
      LooseBranches sig k ctx locals eff decl args resultTy [] [] .empty

  | cons :
      decl.ctors[pattern.ctor.index]? = some ctor →
      LooseTyping sig (k + ctor.existentials)
        (ctor.fieldCtx args (rigidBlock k ctor.existentials) ++ ctx)
        (locals + ctor.fields.length) eff body bodyElab checks resultTy →
      LooseBranches sig k ctx locals eff decl args resultTy rest restElab restChecks →
      LooseBranches sig k ctx locals eff decl args resultTy ((pattern, body) :: rest)
        ((pattern, bodyElab) :: restElab) (checks ++ restChecks)
end

/-! ## Who answers a read -/

/-- Which db the call reads through: none (`pure`), the innermost local of
the right version, or the caller's (`caller`). Unlike `SemCall.ReadsThrough`,
this does not ask that the function around the call says that it reads. -/
inductive SemCall.AnsweredBy (call : SemCall) : Via Nat → Prop
  | pure :
      call.effect = .pure →
      call.AnsweredBy .pure
  | caught :
      call.effect = .reads version →
      LocalCatches call.locals version index →
      call.AnsweredBy (.db index)
  | caller :
      call.effect ≠ .pure →
      (∀ version index, call.effect = .reads version →
        ¬ LocalCatches call.locals version index) →
      call.AnsweredBy .caller

/-- The call's argument has another type constructor in `other`, so it may be a
db in one and not in the other. -/
def SemCall.ArgumentDiffers (call other : SemCall) : Prop :=
  other.argumentTy.head? ≠ call.argumentTy.head?

/-- The call reads through another db in `other` (or only one of them reads). -/
def SemCall.AnswerDiffers (call other : SemCall) : Prop :=
  ∃ via via', call.AnsweredBy via ∧ other.AnsweredBy via' ∧ via ≠ via'

/-! ## Contested checks -/

/-- Call number `index`, without its notes. -/
def Checks.call? (checks : Checks) (index : Nat) : Option SemCall :=
  checks.calls[index]?.map Prod.fst

/-- Lambda number `index`: how it takes its parameter, and the parameter's
type. -/
def Checks.lambda? (checks : Checks) (index : Nat) : Option (SemMode × SemTy) :=
  checks.lambdas[index]?.map Prod.snd

/-- Type number `position` of number `index` of the types to check. -/
def Checks.type? (checks : Checks) (index position : Nat) : Option SemTy :=
  checks.types[index]?.bind fun types => types.2[position]?

/-- Every check holds. -/
structure Checks.Hold (sig : Signature) (checks : Checks) : Prop where
  calls : ∀ call ∈ checks.calls, call.1.Ok sig call.2
  types : ∀ types ∈ checks.types, ∀ ty ∈ types.2, ty.ModesOk sig ∧
    (types.1 ≠ .annotation → ¬ ty.Affine sig)
  lambdas : ∀ lambda ∈ checks.lambdas,
    (lambda.2.1 = lambda.1 ∨ (lambda.1 = .borrow ∧ ∃ level, lambda.2.1 = .rigid level)) ∧
      (lambda.2.1.IsBorrow ∨ lambda.2.2.Affine sig) ∧ lambda.2.2.ModesOk sig

/-- `right` is one of `family`, and whatever one of the family gets wrong about
a call is something that they do not all agree about. For each call:

* either its argument can be passed in every one of them, or they disagree
  about what type of thing the argument is;
* either every one of them reads through the right db, or they disagree about
  which db that is.

So a read that only the caller's db can answer must be right in all of them:
nothing about it is open. This is what stops a family from ignoring a
constraint that has only one solution. -/
structure Contested (sig : Signature) (right : Checks) (family : Checks → Prop) : Prop where
  mem : family right
  sameCalls : ∀ other, family other → other.calls.length = right.calls.length
  passing : ∀ (index : Nat) call, right.call? index = some call →
    (∀ other, family other → ∀ call', other.call? index = some call' →
        ∃ passing, call'.Passes sig passing) ∨
      ∃ other, family other ∧ ∃ call', other.call? index = some call' ∧ call.ArgumentDiffers call'
  reading : ∀ (index : Nat) call, right.call? index = some call →
    (∀ other, family other → ∀ call', other.call? index = some call' →
        ∃ via, call'.ReadsThrough via) ∨
      ∃ other, family other ∧ ∃ call', other.call? index = some call' ∧ call.AnswerDiffers call'

/-! ## Ambiguous signatures -/

/-- The holes of the signature `ann` are settled by its definition `rhs`: no
contested set of loose typings of `rhs` has another completion of `ann` in this
context. (The others may be in other contexts: inference looks at a definition
before it knows all about the variables around it.)

The kind rule for modes (`Ty.ModesOk`) is not taken into account. So a `_` that
stands for a function type is not settled if only that rule says how the
function takes its argument. Inference may still accept it, as in
`let f : forall v. Person v -> _ = fun p => fun (y : Int) => p.age`.

In `let f : forall a. _ -> a -> a = fun z y => y`, the `_` is not settled: it
could be `a` or `Bool`. -/
def Settled (sig : Signature) : LetCondition := fun k ctx locals eff ann rhs scheme =>
  scheme.depth = 0 ∨
    ¬ ∃ (family : Checks → Prop) (right : Checks) (rightElab : Elab),
        (∀ checks, family checks → ∃ ctx' eff' annTy rhsElab, ann.Fits k annTy ∧
          LooseTyping sig (k + ann.arity + ann.effects + ann.modes) ctx' locals eff' rhs rhsElab
            checks annTy) ∧
        LooseTyping sig (k + ann.arity + ann.effects + ann.modes) ctx locals eff rhs rightElab
          right (scheme.skolemize k) ∧
        right.Hold sig ∧
        Contested sig right family ∧
        ∃ other otherElab annTy, family other ∧ ann.Fits k annTy ∧
          LooseTyping sig (k + ann.arity + ann.effects + ann.modes) ctx locals eff rhs otherElab
            other annTy ∧
          annTy ≠ scheme.skolemize k

/-! ## Ambiguous programs -/

/-- Somewhere in the type `ty`, a function owns its argument (or takes it at a
mode variable), and in the same place of `other` that argument has another
type constructor. -/
inductive OwnsDifferently : SemTy → SemTy → Prop
  | here :
      ¬ mode.IsBorrow →
      other.head? ≠ domain.head? →
      OwnsDifferently (.arrow domain mode effect codomain) (.arrow other mode' effect' codomain')
  | domain :
      OwnsDifferently domain domain' →
      OwnsDifferently (.arrow domain mode effect codomain) (.arrow domain' mode' effect' codomain')
  | codomain :
      OwnsDifferently codomain codomain' →
      OwnsDifferently (.arrow domain mode effect codomain) (.arrow domain' mode' effect' codomain')
  | function :
      OwnsDifferently function function' →
      OwnsDifferently (.app function argument) (.app function' argument')
  | argument :
      OwnsDifferently argument argument' →
      OwnsDifferently (.app function argument) (.app function' argument')

/-- `other` gives another answer than `right` to something that decides how a
db is used. -/
inductive Checks.Clash (sig : Signature) (right other : Checks) : Prop
  /-- A call that reads, through another db. -/
  | read :
      right.call? index = some call → other.call? index = some call' →
      call.effect ≠ .pure → call.AnswerDiffers call' →
      Checks.Clash sig right other
  /-- A function that owns its argument, which may not be a db. -/
  | owned :
      right.call? index = some call → other.call? index = some call' →
      ¬ call.mode.IsBorrow → call.ArgumentDiffers call' →
      Checks.Clash sig right other
  /-- A variable passed to a function: a db could be lent, and anything else is
  given. In `other`, everything about the types is right. -/
  | lent :
      right.call? index = some call → other.call? index = some call' →
      call.lendable = true → call.ArgumentDiffers call' →
      (∀ types ∈ other.types, ∀ ty ∈ types.2, ty.ModesOk sig ∧
        (types.1 ≠ .annotation → ¬ ty.Affine sig)) →
      Checks.Clash sig right other
  /-- A lambda that owns its parameter, which may not be a db. -/
  | lambda :
      right.lambda? index = some (mode, domain) → other.lambda? index = some (mode', domain') →
      ¬ mode.IsBorrow → domain'.head? ≠ domain.head? →
      Checks.Clash sig right other
  /-- The same for a function in a lambda's parameter type. -/
  | param :
      right.lambda? index = some (mode, domain) → other.lambda? index = some (mode', domain') →
      OwnsDifferently domain domain' →
      Checks.Clash sig right other
  /-- The same for a function in one of the types to check. -/
  | type :
      right.type? index position = some ty → other.type? index position = some ty' →
      OwnsDifferently ty ty' →
      Checks.Clash sig right other

/-- The types alone do not say how the program uses its dbs: a contested set of
loose typings, one of which is `result`, disagrees about a read, or about
whether something owned is a db. For example

`match [] with | [] -> db.P.count | p :: _ -> p.n`

is ambiguous: `p` could be of the version of `db`, or of another one. -/
def Ambiguous (sig : Signature) (k : Nat) (ctx : Ctx Empty) (src : Source)
    (result : InferenceResult) : Prop :=
  ∃ (family : Checks → Prop) (right : Checks),
    (∀ checks, family checks → ∃ elaboration ty,
      LooseTyping sig k ctx ctx.length .pure src elaboration checks ty) ∧
    LooseTyping sig k ctx ctx.length .pure src result.elaboration right result.ty ∧
    right.Hold sig ∧
    Contested sig right family ∧
    ∃ other, family other ∧ right.Clash sig other

end EPL
