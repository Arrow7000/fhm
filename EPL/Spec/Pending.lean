import EPL.Infer
import EPL.Spec.Declarative
import EPL.Spec.Models

/-!
# Calls that inference decides later

Inference records every application as a `PendingCall` and decides its notes
once the types make them certain. Its specification therefore says what
inference has found out *so far*: the types, provided that the pending calls
turn out all right.

`SemCall` is a call at known types, and `SemCall.Ok` says which notes are right
for it: exactly what the application rules of `TypingWith` ask besides the
types of the two parts (`typing_app_iff`). `Pending.Ok` collects this for all
that is pending. Deciding calls changes neither which valuations model the
store and satisfy the calls, nor what the calls ask
(`decideCalls_spec`).
-/

namespace EPL

/-! ## A call at known types -/

/-- What the notes of a call depend on, at known types. The fields are those of
`PendingCall`. -/
structure SemCall where
  mode : SemMode
  effect : SemEff
  argumentTy : SemTy
  argumentVar : Option Bool
  lendable : Bool
  locals : List (Option SemTy)
  eff : SemEff

/-- `call.Passes sig passing`: the argument can be passed as `passing` says. -/
inductive SemCall.Passes (sig : Signature) (call : SemCall) : SemMode → Prop
  /-- Not affine: it is given, and by the kind rule for modes the function
  borrows it. -/
  | free :
      ¬ call.argumentTy.Affine sig →
      call.mode = .borrow →
      call.Passes sig .own
  /-- Affine and given: the function owns it, and it is not a variable from
  outside the function body. -/
  | given :
      call.argumentTy.Affine sig →
      call.mode = .own →
      call.argumentVar ≠ some false →
      call.Passes sig .own
  /-- A db variable, lent. One from outside is a read of the function body. -/
  | lent :
      call.lendable = true →
      call.argumentTy = Ty.db version →
      call.mode = .borrow →
      (call.argumentVar = some false → call.eff = .reads version) →
      call.Passes sig .borrow
  /-- A db variable of the function body, passed on at a mode variable. -/
  | at :
      call.lendable = true →
      call.argumentTy = Ty.db version →
      call.mode = .rigid level →
      call.argumentVar = some true →
      call.Passes sig (.rigid level)

/-- `Ctx.Catches`, in terms of the types of the local variables. -/
def LocalCatches (locals : List (Option SemTy)) (version : SemTy) (index : Nat) : Prop :=
  locals[index]? = some (some (Ty.db version)) ∧
    ∀ other < index, locals[other]? ≠ some (some (Ty.db version))

/-- `call.ReadsThrough via`: `CallEffect`, in terms of the types of the local
variables. -/
inductive SemCall.ReadsThrough (call : SemCall) : Via Nat → Prop
  | pure :
      call.effect = .pure →
      call.ReadsThrough .pure
  | caught :
      call.effect = .reads version →
      LocalCatches call.locals version index →
      call.ReadsThrough (.db index)
  | ambient :
      call.effect = call.eff →
      call.eff ≠ .pure →
      (∀ version index, call.eff = .reads version → ¬ LocalCatches call.locals version index) →
      call.ReadsThrough .caller

/-- The notes are right for the call. -/
def SemCall.Ok (sig : Signature) (call : SemCall) (note : Note) : Prop :=
  call.Passes sig note.1 ∧ call.ReadsThrough note.2

/-- A call has at most one right note. -/
theorem SemCall.Ok.unique {call : SemCall} (first : call.Ok sig note) (second : call.Ok sig note') :
    note = note' := by
  sorry

/-- What `inferAt` records of an application besides its types: whether the
argument is a local variable, and whether it could be lent. -/
def argumentInfo (sig : Signature) (ctx : Ctx V) (locals : Nat) (argument : Source) :
    Option Bool × Bool :=
  match argument with
  | .var index => (some (decide (index < locals)),
      decide sig.HasDb && ctx[index]?.any fun (scheme : Scheme V) => scheme.depth == 0)
  | _ => (none, false)

/-- The types of the local variables, as `localTys` (`EPL.Infer`) records them. -/
def semLocalTys (sig : Signature) (ctx : Ctx Empty) (locals : Nat) : List (Option SemTy) :=
  (ctx.take locals).map fun scheme =>
    if sig.HasDb ∧ scheme.depth = 0 then some scheme.body else none

/-- **The application rules as one.** An application is typed by typing the
function and the argument, and finding the right notes. -/
theorem typing_app_iff {sig : Signature} {Det : LetCondition} (ctxWF : ctx.WF k)
    (ctxOk : ctx.ModesOk sig) (locals_le : locals ≤ ctx.length) :
    TypingWith sig Det k ctx locals eff (.app function argument .own .pure) elaboration ty ↔
      ∃ functionElab argumentElab domain mode effect note,
        TypingWith sig Det k ctx locals eff function functionElab
          (.arrow domain mode effect ty) ∧
        TypingWith sig Det k ctx locals eff argument argumentElab domain ∧
        SemCall.Ok sig ⟨mode, effect, domain, (argumentInfo sig ctx locals argument).1,
          (argumentInfo sig ctx locals argument).2, semLocalTys sig ctx locals, eff⟩ note ∧
        elaboration = .app functionElab argumentElab note.1 (note.2.map .var) := by
  sorry

/-! ## What is pending, under a valuation -/

/-- The call at the types that `valuation` gives. -/
def PendingCall.realize (call : PendingCall) (valuation : Valuation) : SemCall :=
  { mode := call.mode.realize valuation
    effect := call.effect.realize valuation
    argumentTy := call.argumentTy.realize valuation
    argumentVar := call.argumentVar
    lendable := call.lendable
    locals := call.locals.map (·.map (·.realize valuation))
    eff := call.eff.realize valuation }

/-- Each call with its right notes. -/
def CallsOk (sig : Signature) (valuation : Valuation) (calls : List PendingCall)
    (notes : List Note) : Prop :=
  List.Forall₂ (fun call note => (call.realize valuation).Ok sig note) calls notes

/-- The types satisfy what is asked of them. -/
def PendingTypes.Ok (sig : Signature) (valuation : Valuation) (pending : PendingTypes) : Prop :=
  ∀ ty ∈ pending.types, (ty.realize valuation).ModesOk sig ∧
    (pending.kind ≠ .annotation → ¬ (ty.realize valuation).Affine sig)

/-- The lambda's mode satisfies what `TypingWith.lambda` asks. -/
def PendingLambda.Ok (sig : Signature) (valuation : Valuation) (lambda : PendingLambda) : Prop :=
  (lambda.mode.realize valuation = lambda.written ∨
    (lambda.written = .borrow ∧ ∃ level, lambda.mode.realize valuation = .rigid level)) ∧
  ((lambda.mode.realize valuation).IsBorrow ∨ (lambda.paramTy.realize valuation).Affine sig) ∧
  (lambda.paramTy.realize valuation).ModesOk sig

/-- All that is pending turns out right under `valuation`, with these notes. -/
structure Pending.Ok (sig : Signature) (valuation : Valuation) (pending : Pending)
    (notes : List Note) : Prop where
  calls : CallsOk sig valuation pending.calls notes
  types : ∀ types ∈ pending.types, types.Ok sig valuation
  lambdas : ∀ lambda ∈ pending.lambdas, lambda.Ok sig valuation

/-! ## Structure -/

/-- The mode, effect and types of a call are ones that inference makes: every
metavariable is allocated and of the right sort, and the mode is not a bound
variable. -/
structure PendingCall.InStore (store : MStore) (call : PendingCall) : Prop where
  mode : call.mode.Allocated store ∧ call.mode.WellSorted store ∧ ∃ k, call.mode.WF k
  effect : call.effect.Allocated store ∧ call.effect.WellSorted store ∧ ∃ k, call.effect.WF k
  argumentTy : call.argumentTy.Allocated store ∧ call.argumentTy.WellSorted store
  locals : ∀ ty, some ty ∈ call.locals → ty.Allocated store ∧ ty.WellSorted store
  eff : call.eff.Allocated store ∧ call.eff.WellSorted store
  /-- Only a variable can be lent, and only in a signature that declares `Db`. -/
  lendable : call.lendable = true → call.argumentVar.isSome

/-- What has been decided about the call is right under every model of the
store. -/
structure PendingCall.Settled (sig : Signature) (store : MStore) (call : PendingCall) : Prop where
  argument : call.argumentDecided = true → ∀ valuation, store.Models valuation →
    ∃ passing, (call.realize valuation).Passes sig passing
  via : ∀ via, call.via = some via → ∀ valuation, store.Models valuation →
    (call.realize valuation).ReadsThrough via

/-- `after` is `before`, except for what has been decided. -/
def PendingCall.SameCall (before after : PendingCall) : Prop :=
  { before with argumentDecided := after.argumentDecided, via := after.via } = after

/-- The types that a lambda records are ones that inference makes. -/
structure PendingLambda.InStore (store : MStore) (lambda : PendingLambda) : Prop where
  mode : lambda.mode.Allocated store ∧ lambda.mode.WellSorted store
  paramTy : lambda.paramTy.Allocated store ∧ lambda.paramTy.WellSorted store
  written : lambda.written = .borrow ∨ lambda.mode = lambda.written.lift

/-- `later` is a later state of `store`: solving has gone on, and nothing has
been allocated. -/
structure MStore.Solves (store later : MStore) : Prop where
  safe : later.Safe
  length : later.length = store.length
  levels : ∀ id, later.levelOf id ≤ store.levelOf id
  sorts : ∀ id, later.sortOf id = store.sortOf id
  anchored : ∀ start level, store.Anchored start level → later.Anchored start level
  models : ∀ valuation, later.Models valuation → store.Models valuation

/-! ## Deciding -/

/-- **Deciding calls loses nothing.** The models of the store under which the
calls are all right are still models; what has been decided is right under
every model; and if deciding fails, the calls are right under no model. -/
theorem decideCalls_spec {sig : Signature} {calls : List PendingCall} {store : MStore}
    (safe : store.Safe) (inStore : ∀ call ∈ calls, call.InStore store)
    (settled : ∀ call ∈ calls, call.Settled sig store) :
    match decideCalls sig calls store with
    | .ok (calls', store') =>
        store.Solves store' ∧
        List.Forall₂ PendingCall.SameCall calls calls' ∧
        (∀ call ∈ calls', call.Settled sig store') ∧
        ∀ valuation notes, store.Models valuation → CallsOk sig valuation calls notes →
          store'.Models valuation
    | .error _ => ∀ valuation notes, store.Models valuation →
        ¬ CallsOk sig valuation calls notes := by
  sorry

/-- Applying the kind rule for modes to lambdas loses nothing. -/
theorem applyKindRule_spec {sig : Signature} {lambdas : List PendingLambda} {store : MStore}
    (safe : store.Safe) (inStore : ∀ lambda ∈ lambdas, lambda.InStore store) :
    store.Solves (PendingLambda.applyKindRule sig store lambdas) ∧
      ∀ valuation, store.Models valuation → (∀ lambda ∈ lambdas, lambda.Ok sig valuation) →
        (PendingLambda.applyKindRule sig store lambdas).Models valuation := by
  sorry

end EPL
