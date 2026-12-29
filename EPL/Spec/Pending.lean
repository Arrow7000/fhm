import EPL.Infer
import EPL.Spec.Declarative
import EPL.Spec.Models
import EPL.Spec.Unify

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

/-- A call that can be lent only in a signature that declares `Db` has at most
one right note. -/
theorem SemCall.Ok.unique {call : SemCall} (hasDb : call.lendable = true → sig.HasDb)
    (first : call.Ok sig note) (second : call.Ok sig note') : note = note' := by
  obtain ⟨passing, via⟩ := note
  obtain ⟨passing', via'⟩ := note'
  obtain ⟨passes, reads⟩ := first
  obtain ⟨passes', reads'⟩ := second
  have affine : ∀ {version}, call.lendable = true → call.argumentTy = Ty.db version →
      call.argumentTy.Affine sig := by
    intro version lendable db
    rw [db]
    exact (hasDb lendable).affine version
  have passing_eq : passing = passing' := by
    cases passes with
    | free notAffine borrow =>
        cases passes' with
        | free => rfl
        | given => rfl
        | lent lendable db => exact absurd (affine lendable db) notAffine
        | «at» _ _ mode => rw [borrow] at mode; cases mode
    | given isAffine own =>
        cases passes' with
        | free => rfl
        | given => rfl
        | lent _ _ borrow => rw [own] at borrow; cases borrow
        | «at» _ _ mode => rw [own] at mode; cases mode
    | lent lendable db borrow =>
        cases passes' with
        | free notAffine => exact absurd (affine lendable db) notAffine
        | given _ own => rw [borrow] at own; cases own
        | lent => rfl
        | «at» _ _ mode => rw [borrow] at mode; cases mode
    | «at» _ _ mode =>
        cases passes' with
        | free _ borrow => rw [borrow] at mode; cases mode
        | given _ own => rw [own] at mode; cases mode
        | lent _ _ borrow => rw [borrow] at mode; cases mode
        | «at» _ _ mode' => rw [mode] at mode'; cases mode'; rfl
  have via_eq : via = via' := by
    dsimp only at reads reads'
    cases reads with
    | pure isPure =>
        cases reads' with
        | pure => rfl
        | caught reads => rw [isPure] at reads; cases reads
        | ambient same notPure => exact absurd (same.symm.trans isPure) notPure
    | caught isReads catches =>
        cases reads' with
        | pure isPure => rw [isPure] at isReads; cases isReads
        | caught isReads' catches' =>
            rw [isReads] at isReads'
            cases isReads'
            congr 1
            rcases Nat.lt_trichotomy _ _ with lt | eq | lt
            · exact absurd catches.1 (catches'.2 _ lt)
            · exact eq
            · exact absurd catches'.1 (catches.2 _ lt)
        | ambient same _ none => exact absurd catches (none _ _ (same.symm.trans isReads))
    | ambient same notPure none =>
        cases reads' with
        | pure isPure => exact absurd (same.symm.trans isPure) notPure
        | caught isReads catches => exact absurd catches (none _ _ (same.symm.trans isReads))
        | ambient => rfl
  rw [passing_eq, via_eq]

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

private theorem localCatches_iff {sig : Signature} {ctx : Ctx Empty} {locals index : Nat}
    {version : SemTy} (locals_le : locals ≤ ctx.length) :
    LocalCatches (semLocalTys sig ctx locals) version index ↔
      sig.HasDb ∧ ctx.Catches locals version index := by
  have entry : ∀ i, (semLocalTys sig ctx locals)[i]? = some (some (Ty.db version)) ↔
      i < locals ∧ sig.HasDb ∧ ctx[i]? = some (.mono (Ty.db version)) := by
    intro i
    by_cases lt : i < locals
    · have ltCtx : i < ctx.length := Nat.lt_of_lt_of_le lt locals_le
      simp only [semLocalTys, List.getElem?_map, List.getElem?_take, if_pos lt,
        List.getElem?_eq_getElem ltCtx, Option.map_some, Option.some.injEq]
      generalize ctx[i] = scheme
      obtain ⟨arity, effects, modes, body⟩ := scheme
      simp only [Scheme.depth, Scheme.mono, Scheme.mk.injEq]
      split
      · rename_i h
        obtain ⟨hasDb, zero⟩ := h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (arity = 0 ∧ effects = 0) ∧ modes = 0 := by omega
        simp [lt, hasDb]
      · rename_i h
        constructor
        · intro contra; cases contra
        · rintro ⟨_, hasDb, rfl, rfl, rfl, _⟩
          exact absurd ⟨hasDb, rfl⟩ h
    · simp [semLocalTys, List.getElem?_take, lt]
  unfold LocalCatches Ctx.Catches
  rw [entry]
  constructor
  · rintro ⟨⟨lt, hasDb, found⟩, first⟩
    exact ⟨hasDb, lt, found, fun other otherLt contra =>
      first other otherLt ((entry other).mpr ⟨Nat.lt_trans otherLt lt, hasDb, contra⟩)⟩
  · rintro ⟨hasDb, lt, found, first⟩
    exact ⟨⟨lt, hasDb, found⟩, fun other otherLt contra =>
      first other otherLt ((entry other).mp contra).2.2⟩

private theorem callEffect_iff {sig : Signature} {ctx : Ctx Empty} {locals : Nat}
    {call : SemCall} (locals_le : locals ≤ ctx.length)
    (callLocals : call.locals = semLocalTys sig ctx locals) {via : Via Elab} :
    CallEffect sig ctx locals call.eff call.effect via ↔
      ∃ note : Via Nat, call.ReadsThrough note ∧ via = note.map .var := by
  constructor
  · intro effect
    generalize h : call.effect = e at effect
    cases effect with
    | pure => exact ⟨.pure, .pure h, rfl⟩
    | caught hasDb catches =>
        refine ⟨.db _, .caught h ?_, rfl⟩
        rw [callLocals, localCatches_iff locals_le]
        exact ⟨hasDb, catches⟩
    | ambient notPure none =>
        refine ⟨.caller, .ambient h notPure ?_, rfl⟩
        intro version index reads catches
        rw [callLocals, localCatches_iff locals_le] at catches
        exact none version index reads catches.1 catches.2
  · rintro ⟨note, reads, rfl⟩
    cases reads with
    | pure isPure => rw [isPure]; exact .pure
    | caught isReads catches =>
        rw [callLocals, localCatches_iff locals_le] at catches
        rw [isReads]
        exact .caught catches.1 catches.2
    | ambient same notPure none =>
        rw [same]
        refine .ambient notPure fun version index reads hasDb catches => ?_
        apply none version index reads
        rw [callLocals, localCatches_iff locals_le]
        exact ⟨hasDb, catches⟩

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
  constructor
  · intro typing
    cases typing with
    | app function argument given local_ effect =>
        rename_i functionElab domain mode latent argumentElab via
        obtain ⟨note, reads, rfl⟩ := (callEffect_iff (call := ⟨mode, latent, domain,
          (argumentInfo sig ctx locals _).1, (argumentInfo sig ctx locals _).2,
          semLocalTys sig ctx locals, eff⟩) locals_le rfl).mp effect
        refine ⟨_, _, _, _, _, (.own, note), function, argument, ⟨?_, reads⟩, rfl⟩
        by_cases affine : domain.Affine sig
        · refine .given affine (given.resolve_right (not_not_intro affine)) ?_
          have outer : ∀ source : Source,
              (∀ index, source = .var index → domain.Affine sig → index < locals) →
                (argumentInfo sig ctx locals source).1 ≠ some false := by
            intro source isLocal
            cases source with
            | var index => simpa [argumentInfo] using isLocal index rfl affine
            | _ => simp [argumentInfo]
          exact outer _ local_
        · refine .free affine ?_
          have modesOk := (TypingWith.modesOk ctxOk function).1
          have borrow := modesOk.resolve_right affine
          dsimp only
          cases mode <;> first | rfl | exact borrow.elim
    | appLent function hasDb found outer effect =>
        rename_i functionElab version latent index via
        obtain ⟨note, reads, rfl⟩ := (callEffect_iff (call := ⟨.borrow, latent, Ty.db version,
          (argumentInfo sig ctx locals (.var index)).1,
          (argumentInfo sig ctx locals (.var index)).2,
          semLocalTys sig ctx locals, eff⟩) locals_le rfl).mp effect
        refine ⟨_, _, _, _, _, (.borrow, note), function,
          .var found (Scheme.instanceIn_mono.mpr rfl), ⟨?_, reads⟩, rfl⟩
        refine .lent (version := version) ?_ rfl rfl ?_
        · simp [argumentInfo, hasDb, found, Scheme.mono, Scheme.depth]
        · intro outside
          apply outer
          simpa [argumentInfo] using outside
    | appAt function hasDb found isLocal effect =>
        rename_i functionElab version level latent index via
        obtain ⟨note, reads, rfl⟩ := (callEffect_iff (call := ⟨.rigid level, latent, Ty.db version,
          (argumentInfo sig ctx locals (.var index)).1,
          (argumentInfo sig ctx locals (.var index)).2,
          semLocalTys sig ctx locals, eff⟩) locals_le rfl).mp effect
        refine ⟨_, _, _, _, _, (.rigid level, note), function,
          .var found (Scheme.instanceIn_mono.mpr rfl), ⟨?_, reads⟩, rfl⟩
        refine .at (level := level) (version := version) ?_ rfl rfl ?_
        · simp [argumentInfo, hasDb, found, Scheme.mono, Scheme.depth]
        · simpa [argumentInfo] using isLocal
  · rintro ⟨functionElab, argumentElab, domain, mode, latent, ⟨passing, via⟩, function,
      argumentTyping, ⟨passes, reads⟩, rfl⟩
    have effect := (callEffect_iff (call := ⟨mode, latent, domain,
      (argumentInfo sig ctx locals argument).1, (argumentInfo sig ctx locals argument).2,
      semLocalTys sig ctx locals, eff⟩) locals_le rfl).mpr ⟨via, reads, rfl⟩
    dsimp only at effect passes ⊢
    have lendable : (argumentInfo sig ctx locals argument).2 = true →
        ∀ version, domain = Ty.db version → ∃ index, argument = .var index ∧ sig.HasDb ∧
          ctx[index]? = some (.mono (Ty.db version)) ∧ argumentElab = .var index := by
      intro lendable version db
      cases argument with
      | var index =>
          simp only [argumentInfo, Bool.and_eq_true, decide_eq_true_eq] at lendable
          obtain ⟨hasDb, one⟩ := lendable
          cases argumentTyping with
          | var found inst =>
              rename_i scheme
              rw [found] at one
              obtain ⟨arity, effects, modes, body⟩ := scheme
              simp only [Option.any_some, Scheme.depth, beq_iff_eq] at one
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (arity = 0 ∧ effects = 0) ∧ modes = 0 := by omega
              obtain rfl := Scheme.instanceIn_mono.mp inst
              subst db
              exact ⟨index, rfl, hasDb, found, rfl⟩
      | _ => simp [argumentInfo] at lendable
    cases passes with
    | free notAffine borrow =>
        dsimp only at notAffine borrow
        subst borrow
        exact .app function argumentTyping (.inr notAffine)
          (fun _ _ affine => absurd affine notAffine) effect
    | given affine own notOuter =>
        dsimp only at affine own notOuter
        subst own
        refine .app function argumentTyping (.inl rfl) ?_ effect
        rintro index rfl _
        simpa [argumentInfo] using notOuter
    | @lent version canLend db borrow outside =>
        dsimp only at canLend db borrow outside
        obtain ⟨index, rfl, hasDb, found, rfl⟩ := lendable canLend version db
        subst db borrow
        refine .appLent function hasDb found (fun outer => outside ?_) effect
        simpa [argumentInfo] using outer
    | @«at» version level canLend db atMode isLocal =>
        dsimp only at canLend db atMode isLocal
        obtain ⟨index, rfl, hasDb, found, rfl⟩ := lendable canLend version db
        subst db atMode
        exact .appAt function hasDb found (by simpa [argumentInfo] using isLocal) effect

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
structure PendingCall.InStore (sig : Signature) (store : MStore) (call : PendingCall) : Prop where
  mode : call.mode.Allocated store ∧ call.mode.WellSorted store ∧ ∃ k, call.mode.WF k
  effect : call.effect.Allocated store ∧ call.effect.WellSorted store ∧ ∃ k, call.effect.WF k
  argumentTy : call.argumentTy.Allocated store ∧ call.argumentTy.WellSorted store
  locals : ∀ ty, some ty ∈ call.locals → ty.Allocated store ∧ ty.WellSorted store
  eff : call.eff.Allocated store ∧ call.eff.WellSorted store
  /-- Only a variable can be lent, and only in a signature that declares `Db`. -/
  lendable : call.lendable = true → sig.HasDb ∧ call.argumentVar.isSome
  /-- Only a signature that declares `Db` has locals to read through. -/
  localsDb : ∀ ty, some ty ∈ call.locals → sig.HasDb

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

/-! ### Later states of the store -/

private theorem MStore.Solves.refl {store : MStore} (safe : store.Safe) : store.Solves store :=
  ⟨safe, rfl, fun _ => Nat.le_refl _, fun _ => rfl, fun _ _ h => h, fun _ h => h⟩

private theorem MStore.Solves.trans {first second third : MStore} (one : first.Solves second)
    (two : second.Solves third) : first.Solves third :=
  ⟨two.safe, two.length.trans one.length,
    fun id => Nat.le_trans (two.levels id) (one.levels id),
    fun id => (two.sorts id).trans (one.sorts id),
    fun start level h => two.anchored start level (one.anchored start level h),
    fun v h => one.models v (two.models v h)⟩

/-! ### What inference makes: allocated and well sorted -/

private def GoodTy (store : MStore) (ty : InfTy) : Prop := ty.Allocated store ∧ ty.WellSorted store

private def GoodEff (store : MStore) (effect : InfEff) : Prop :=
  effect.Allocated store ∧ effect.WellSorted store

private def GoodMode (store : MStore) (mode : InfMode) : Prop :=
  mode.Allocated store ∧ mode.WellSorted store

private theorem goodTy_arrow {store : MStore} {domain codomain : InfTy} {mode : InfMode}
    {effect : InfEff} :
    GoodTy store (.arrow domain mode effect codomain) ↔
      GoodTy store domain ∧ GoodMode store mode ∧ GoodEff store effect ∧
        GoodTy store codomain := by
  simp only [GoodTy, GoodEff, GoodMode, Ty.Allocated, Eff.Allocated, Mode.Allocated,
    Ty.WellSorted, Eff.WellSorted, Mode.WellSorted, Ty.vars, Ty.typeVars, Ty.effectVars,
    Ty.modeVars, List.mem_append, or_imp, forall_and]
  tauto

private theorem goodTy_app {store : MStore} {function argument : InfTy} :
    GoodTy store (.app function argument) ↔ GoodTy store function ∧ GoodTy store argument := by
  simp only [GoodTy, Ty.Allocated, Ty.WellSorted, Ty.vars, Ty.typeVars, Ty.effectVars,
    Ty.modeVars, List.mem_append, or_imp, forall_and]
  tauto

private theorem goodEff_reads {store : MStore} {version : InfTy} :
    GoodEff store (.reads version) ↔ GoodTy store version := Iff.rfl

private theorem goodTy_db {store : MStore} {version : InfTy} :
    GoodTy store (Ty.db version) ↔ GoodTy store version := by
  simp only [Ty.db, goodTy_app, and_iff_right_iff_imp]
  intro
  simp [GoodTy, Ty.Allocated, Ty.WellSorted, Ty.vars, Ty.typeVars, Ty.effectVars, Ty.modeVars]

private theorem goodMode_borrow {store : MStore} : GoodMode store .borrow := by
  simp [GoodMode, Mode.Allocated, Mode.WellSorted, Mode.vars]

private theorem goodMode_own {store : MStore} : GoodMode store .own := by
  simp [GoodMode, Mode.Allocated, Mode.WellSorted, Mode.vars]

private theorem goodEff_pure {store : MStore} : GoodEff store .pure := by
  simp [GoodEff, Eff.Allocated, Eff.WellSorted, Eff.vars, Eff.typeVars, Eff.effectVars,
    Eff.modeVars]

private theorem solution_of_lookup {store : MStore} {id : Nat} {ty : InfTy}
    (found : store.lookup id = some ty) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.type ty) := by
  unfold MStore.lookup at found
  cases h : store[id]? with
  | none => simp [h] at found
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      rw [h] at found
      simp only [Option.bind_some] at found
      split at found
      · rename_i eq; rw [eq]; simp_all
      · cases found

private theorem solution_of_lookupEff {store : MStore} {id : Nat} {effect : InfEff}
    (found : store.lookupEff id = some effect) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.effect effect) := by
  unfold MStore.lookupEff at found
  cases h : store[id]? with
  | none => simp [h] at found
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      rw [h] at found
      simp only [Option.bind_some] at found
      split at found
      · rename_i eq; rw [eq]; simp_all
      · cases found

private theorem solution_of_lookupMode {store : MStore} {id : Nat} {mode : InfMode}
    (found : store.lookupMode id = some mode) :
    ∃ entry, store[id]? = some entry ∧ entry.solution = some (.mode mode) := by
  unfold MStore.lookupMode at found
  cases h : store[id]? with
  | none => simp [h] at found
  | some entry =>
      refine ⟨entry, rfl, ?_⟩
      rw [h] at found
      simp only [Option.bind_some] at found
      split at found
      · rename_i eq; rw [eq]; simp_all
      · cases found

private theorem goodMode_apply {store : MStore} (safe : store.Safe) {mode : InfMode}
    (good : GoodMode store mode) : GoodMode store (store.applyMode mode) := by
  cases mode with
  | borrow | own | bvar | rigid => exact good
  | var id =>
      change GoodMode store ((store.lookupMode id).getD (.var id))
      cases found : store.lookupMode id with
      | none => exact good
      | some solution =>
          obtain ⟨entry, get, sol⟩ := solution_of_lookupMode found
          exact ⟨safe.allocatedMode _ _ found, safe.solutionsSorted _ _ _ get sol⟩

mutual
private theorem goodTy_apply {store : MStore} (safe : store.Safe) {ty : InfTy}
    (good : GoodTy store ty) : GoodTy store (store.apply ty) := by
  cases ty with
  | prim | bvar | rigid | con => exact good
  | var id =>
      change GoodTy store ((store.lookup id).getD (.var id))
      cases found : store.lookup id with
      | none => exact good
      | some solution =>
          obtain ⟨entry, get, sol⟩ := solution_of_lookup found
          exact ⟨safe.allocated _ _ found, safe.solutionsSorted _ _ _ get sol⟩
  | arrow domain mode effect codomain =>
      obtain ⟨hd, hm, he, hc⟩ := goodTy_arrow.mp good
      exact goodTy_arrow.mpr ⟨goodTy_apply safe hd, goodMode_apply safe hm,
        goodEff_apply safe he, goodTy_apply safe hc⟩
  | app function argument =>
      obtain ⟨hf, ha⟩ := goodTy_app.mp good
      exact goodTy_app.mpr ⟨goodTy_apply safe hf, goodTy_apply safe ha⟩

private theorem goodEff_apply {store : MStore} (safe : store.Safe) {effect : InfEff}
    (good : GoodEff store effect) : GoodEff store (store.applyEff effect) := by
  cases effect with
  | pure | bvar | rigid => exact good
  | var id =>
      change GoodEff store ((store.lookupEff id).getD (.var id))
      cases found : store.lookupEff id with
      | none => exact good
      | some solution =>
          obtain ⟨entry, get, sol⟩ := solution_of_lookupEff found
          exact ⟨safe.allocatedEff _ _ found, safe.solutionsSorted _ _ _ get sol⟩
  | reads version =>
      exact goodEff_reads.mpr (goodTy_apply safe (goodEff_reads.mp good))
end

private theorem GoodTy.later {store later : MStore} {ty : InfTy} (good : GoodTy store ty)
    (solves : store.Solves later) : GoodTy later ty := by
  unfold GoodTy Ty.Allocated Ty.WellSorted at good ⊢
  simpa only [solves.length, solves.sorts] using good

private theorem GoodEff.later {store later : MStore} {effect : InfEff}
    (good : GoodEff store effect) (solves : store.Solves later) : GoodEff later effect := by
  unfold GoodEff Eff.Allocated Eff.WellSorted at good ⊢
  simpa only [solves.length, solves.sorts] using good

private theorem GoodMode.later {store later : MStore} {mode : InfMode}
    (good : GoodMode store mode) (solves : store.Solves later) : GoodMode later mode := by
  unfold GoodMode Mode.Allocated Mode.WellSorted at good ⊢
  simpa only [solves.length, solves.sorts] using good

/-! ### Unifying is solving -/

private theorem MStore.unifyMode_solves {store result : MStore} {left right : InfMode}
    (safe : store.Safe) (goodLeft : GoodMode store left) (goodRight : GoodMode store right)
    (run : store.unifyMode left right = .ok result) : store.Solves result :=
  ⟨MStore.unifyMode_safe safe goodLeft.1 goodRight.1 goodLeft.2 goodRight.2 run,
    MStore.unifyMode_length run, MStore.unifyMode_levelOf_le run,
    MStore.unifyMode_sortOf run,
    fun _ _ anchored => MStore.unifyMode_anchored anchored safe goodLeft.1 goodRight.1
      goodLeft.2 goodRight.2 run,
    fun _ models => (MStore.unifyMode_sound run models).1⟩

private theorem MStore.unifyEff_solves {store result : MStore} {left right : InfEff}
    (safe : store.Safe) (goodLeft : GoodEff store left) (goodRight : GoodEff store right)
    (run : store.unifyEff left right = .ok result) : store.Solves result :=
  ⟨MStore.unifyEff_safe safe goodLeft.1 goodRight.1 goodLeft.2 goodRight.2 run,
    MStore.unifyEff_length run, MStore.unifyEff_levelOf_le run,
    MStore.unifyEff_sortOf run,
    fun _ _ anchored => MStore.unifyEff_anchored anchored safe goodLeft.1 goodRight.1
      goodLeft.2 goodRight.2 run,
    fun _ models => (MStore.unifyEff_sound run models).1⟩

/-! ### Affinity and dbs under a valuation -/

private theorem affinity_realize {sig : Signature} {valuation : Valuation} {ty : InfTy}
    {affine : Bool} (known : InfTy.affinity sig ty = some affine) :
    (ty.realize valuation).Affine sig ↔ affine = true := by
  induction ty using Ty.rec (motive_2 := fun _ => True) generalizing affine with
  | var => simp [InfTy.affinity] at known
  | con id =>
      simp only [InfTy.affinity, Option.some.injEq] at known
      change (some (sig.isAffine id) = some true) ↔ _
      rw [Option.some.injEq, known]
  | app function argument ih _ => exact ih known
  | prim | bvar | rigid | arrow =>
      simp only [InfTy.affinity, Option.some.injEq] at known
      subst known
      exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ => trivial

private theorem dbVersion?_eq_some {ty version : InfTy} (found : ty.dbVersion? = some version) :
    ty = Ty.db version := by
  unfold InfTy.dbVersion? at found
  split at found
  · cases found; rfl
  · cases found

private theorem couldBeDb_of_realize {valuation : Valuation} {ty : InfTy} {version : SemTy}
    (db : ty.realize valuation = Ty.db version) : ty.couldBeDb = true := by
  cases ty with
  | var => rfl
  | app function argument =>
      injection (show Ty.app (function.realize valuation) (argument.realize valuation) =
        Ty.app (.con 1) version from db) with head _
      cases function with
      | var => rfl
      | con id =>
          injection (show (Ty.con id : SemTy) = .con 1 from head) with eq
          subst eq
          rfl
      | prim | bvar | rigid | arrow | app => cases head
  | prim | bvar | rigid | con | arrow => cases db

/-- An affine type that is a db under a valuation is one already. -/
private theorem dbVersion?_of_realize {sig : Signature} {valuation : Valuation} {ty : InfTy}
    {version : SemTy} (known : InfTy.affinity sig ty = some true)
    (db : ty.realize valuation = Ty.db version) : ∃ inner, ty.dbVersion? = some inner := by
  cases ty with
  | var => simp [InfTy.affinity] at known
  | app function argument =>
      injection (show Ty.app (function.realize valuation) (argument.realize valuation) =
        Ty.app (.con 1) version from db) with head _
      cases function with
      | var => simp [InfTy.affinity] at known
      | con id =>
          injection (show (Ty.con id : SemTy) = .con 1 from head) with eq
          subst eq
          exact ⟨argument, rfl⟩
      | prim | bvar | rigid | arrow | app => cases head
  | prim | bvar | rigid | con | arrow => cases db

/-! ### The catcher -/

private theorem findCatcher_spec {store : MStore} (safe : store.Safe) {version : InfTy}
    (goodVersion : GoodTy store version) {locals : List (Option InfTy)}
    (good : ∀ ty, some ty ∈ locals → GoodTy store ty) (start : Nat) :
    match findCatcher store version locals start with
    | .found index => ∃ offset, index = start + offset ∧
        ∀ valuation, store.Models valuation →
          LocalCatches (locals.map (·.map (·.realize valuation))) (version.realize valuation)
            offset
    | .none => ∀ valuation, store.Models valuation → ∀ index : Nat,
        (locals.map (Option.map (Ty.realize · valuation)))[index]? ≠
          some (some (Ty.db (version.realize valuation)))
    | .undecided => True := by
  induction locals generalizing start with
  | nil => simp [findCatcher]
  | cons head rest ih =>
      have goodRest : ∀ ty, some ty ∈ rest → GoodTy store ty :=
        fun ty mem => good ty (List.mem_cons_of_mem _ mem)
      have recurse := ih goodRest (start + 1)
      -- Skipping an entry that is no db of this version under any model.
      have skip : (∀ valuation, store.Models valuation →
            head.map (·.realize valuation) ≠ some (Ty.db (version.realize valuation))) →
          match findCatcher store version rest (start + 1) with
          | .found index => ∃ offset, index = start + offset ∧
              ∀ valuation, store.Models valuation →
                LocalCatches ((head :: rest).map (·.map (·.realize valuation)))
                  (version.realize valuation) offset
          | .none => ∀ valuation, store.Models valuation → ∀ index : Nat,
              ((head :: rest).map (·.map (·.realize valuation)))[index]? ≠
                some (some (Ty.db (version.realize valuation)))
          | .undecided => True := by
        intro other
        split at recurse
        · rename_i index _
          obtain ⟨offset, eq, catches⟩ := recurse
          refine ⟨offset + 1, by omega, fun valuation models => ?_⟩
          obtain ⟨here, before⟩ := catches valuation models
          refine ⟨by simpa using here, fun i lt => ?_⟩
          cases i with
          | zero => simpa using other valuation models
          | succ i => simpa using before i (by omega)
        · intro valuation models i
          cases i with
          | zero => simpa using other valuation models
          | succ i => simpa using recurse valuation models i
        · trivial
      cases head with
      | none =>
          simp only [findCatcher]
          exact skip (fun _ _ => by simp)
      | some ty =>
          have goodTy := goodTy_apply safe (good ty List.mem_cons_self)
          have goodDb : GoodTy store (Ty.db version) := goodTy_db.mpr goodVersion
          simp only [findCatcher]
          split
          · rename_i same
            split at same
            · rename_i eq
              cases same
              refine ⟨0, rfl, fun valuation models =>
                ⟨?_, fun i lt => absurd lt (Nat.not_lt_zero _)⟩⟩
              have := models.realize_apply ty
              rw [eq] at this
              simpa using this.symm
            · split at same
              · cases same
              · rename_i eq unify
                refine skip (fun valuation models contra => ?_) |> fun h => by
                  rw [same] at h; exact h
                simp only [Option.map_some, Option.some.injEq] at contra
                obtain ⟨result, run, _⟩ := MStore.unify_complete safe goodTy.1 goodDb.1
                  goodTy.2 goodDb.2 models
                  ((models.realize_apply ty).trans contra)
                rw [run] at unify
                exact unify rfl
          · rename_i same
            split at same
            · cases same
            · split at same
              · cases same
              · rename_i eq unify
                refine skip (fun valuation models contra => ?_) |> fun h => by
                  rw [same] at h; exact h
                simp only [Option.map_some, Option.some.injEq] at contra
                obtain ⟨result, run, _⟩ := MStore.unify_complete safe goodTy.1 goodDb.1
                  goodTy.2 goodDb.2 models
                  ((models.realize_apply ty).trans contra)
                rw [run] at unify
                exact unify rfl
          · trivial

/-! ### One call -/

private theorem PendingCall.InStore.goodMode {store : MStore} {call : PendingCall}
    (inStore : call.InStore sig store) : GoodMode store call.mode :=
  ⟨inStore.mode.1, inStore.mode.2.1⟩

private theorem PendingCall.InStore.goodEffect {store : MStore} {call : PendingCall}
    (inStore : call.InStore sig store) : GoodEff store call.effect :=
  ⟨inStore.effect.1, inStore.effect.2.1⟩

private theorem PendingCall.InStore.later {store later : MStore} {call : PendingCall}
    (inStore : call.InStore sig store) (solves : store.Solves later) : call.InStore sig later := by
  obtain ⟨⟨ma, ms, mk⟩, ⟨ea, es, ek⟩, argumentTy, locals, eff, lendable, localsDb⟩ := inStore
  have mode := GoodMode.later ⟨ma, ms⟩ solves
  have effect := GoodEff.later ⟨ea, es⟩ solves
  exact ⟨⟨mode.1, mode.2, mk⟩, ⟨effect.1, effect.2, ek⟩, GoodTy.later argumentTy solves,
    fun ty mem => GoodTy.later (locals ty mem) solves, GoodEff.later eff solves, lendable,
    localsDb⟩

private theorem PendingCall.Settled.later {sig : Signature} {store later : MStore}
    {call : PendingCall} (settled : call.Settled sig store) (solves : store.Solves later) :
    call.Settled sig later :=
  ⟨fun decided v models => settled.argument decided v (solves.models v models),
    fun via eq v models => settled.via via eq v (solves.models v models)⟩

private theorem PendingCall.SameCall.refl (call : PendingCall) : call.SameCall call := rfl

private theorem PendingCall.SameCall.trans {first second third : PendingCall}
    (one : first.SameCall second) (two : second.SameCall third) : first.SameCall third := by
  unfold PendingCall.SameCall at *
  rw [← two, ← one]

private theorem PendingCall.SameCall.realize {before after : PendingCall}
    (same : before.SameCall after) (valuation : Valuation) :
    after.realize valuation = before.realize valuation := by
  unfold PendingCall.SameCall at same
  rw [← same]
  rfl

private theorem PendingCall.SameCall.inStore {store : MStore} {before after : PendingCall}
    (same : before.SameCall after) (inStore : before.InStore sig store) : after.InStore sig store := by
  unfold PendingCall.SameCall at same
  rw [← same]
  exact ⟨inStore.mode, inStore.effect, inStore.argumentTy, inStore.locals, inStore.eff,
    inStore.lendable, inStore.localsDb⟩

/-- The mode of a call has no bound variable under a model. -/
private theorem PendingCall.InStore.mode_realize {store later : MStore} {call : PendingCall}
    (inStore : call.InStore sig store) (solves : store.Solves later) {valuation : Valuation}
    (models : later.Models valuation) : ∃ k, (call.mode.realize valuation).WF k := by
  obtain ⟨allocated, _, k, wf⟩ := inStore.mode
  cases h : call.mode with
  | borrow => exact ⟨0, trivial⟩
  | own => exact ⟨0, trivial⟩
  | bvar index => rw [h] at wf; exact ⟨k, Mode.realize_wf wf (by simp [Mode.vars])⟩
  | rigid level => rw [h] at wf; exact ⟨k, Mode.realize_wf wf (by simp [Mode.vars])⟩
  | var id =>
      have lt : id < later.length := by
        rw [solves.length]
        exact allocated id (by simp [h, Mode.vars])
      exact ⟨_, (models.image_wf lt).modeOf⟩

/-- What a successful `decideArgument` establishes. -/
private def ArgumentSpec (sig : Signature) (call : PendingCall) (store : MStore) :
    Except InferError (Option MStore) → Prop
  | .ok none => True
  | .ok (some later) => store.Solves later ∧
      (∀ valuation, later.Models valuation →
        ∃ passing, (call.realize valuation).Passes sig passing) ∧
      ∀ valuation passing, store.Models valuation → (call.realize valuation).Passes sig passing →
        later.Models valuation
  | .error _ => ∀ valuation passing, store.Models valuation →
      ¬ (call.realize valuation).Passes sig passing

private theorem decideArgument_spec {sig : Signature} {call : PendingCall} {store : MStore}
    (safe : store.Safe) (inStore : call.InStore sig store)
    (hasDb : call.lendable = true → sig.HasDb) :
    ArgumentSpec sig call store (call.decideArgument sig store) := by
  have argumentGood := goodTy_apply safe (ty := call.argumentTy) inStore.argumentTy
  have argumentEq : ∀ valuation, store.Models valuation →
      (call.realize valuation).argumentTy = (store.apply call.argumentTy).realize valuation :=
    fun valuation models => (models.realize_apply _).symm
  unfold PendingCall.decideArgument
  dsimp only
  split
  · trivial
  · rename_i notAffine
    have never : ∀ valuation, store.Models valuation →
        ¬ (call.realize valuation).argumentTy.Affine sig := by
      intro valuation models affine
      rw [argumentEq valuation models, affinity_realize notAffine] at affine
      cases affine
    have borrows : ∀ valuation passing, store.Models valuation →
        (call.realize valuation).Passes sig passing →
          call.mode.realize valuation = Mode.realize .borrow valuation := by
      intro valuation passing models passes
      cases passes with
      | free _ borrow => exact borrow
      | given affine => exact absurd affine (never valuation models)
      | lent lendable db =>
          exact absurd (db ▸ (hasDb lendable).affine _) (never valuation models)
      | «at» lendable db =>
          exact absurd (db ▸ (hasDb lendable).affine _) (never valuation models)
    cases run : store.unifyMode call.mode .borrow with
    | error cause =>
        intro valuation passing models passes
        obtain ⟨result, ok, _⟩ := MStore.unifyMode_complete safe inStore.goodMode.1
          goodMode_borrow.1 inStore.goodMode.2 goodMode_borrow.2 models
          (borrows valuation passing models passes)
        rw [run] at ok
        cases ok
    | ok later =>
        have solves := MStore.unifyMode_solves safe inStore.goodMode goodMode_borrow run
        refine ⟨solves, fun valuation models => ?_, fun valuation passing models passes => ?_⟩
        · have sound := MStore.unifyMode_sound run models
          exact ⟨.own, .free (never valuation sound.1) sound.2⟩
        · obtain ⟨result, ok, resultModels⟩ := MStore.unifyMode_complete safe
            inStore.goodMode.1 goodMode_borrow.1 inStore.goodMode.2 goodMode_borrow.2 models
            (borrows valuation passing models passes)
          rw [run] at ok
          cases ok
          exact resultModels
  · rename_i isAffine
    have always : ∀ valuation, store.Models valuation →
        (call.realize valuation).argumentTy.Affine sig := by
      intro valuation models
      rw [argumentEq valuation models, affinity_realize isAffine]
    split
    · -- A local db: whichever mode the function takes it at is right.
      rename_i version found var
      obtain ⟨dbFound, lendable⟩ := Option.filter_eq_some_iff.mp found
      have isDb := dbVersion?_eq_some dbFound
      refine ⟨.refl safe, fun valuation models => ?_, fun _ _ models _ => models⟩
      have db : (call.realize valuation).argumentTy = Ty.db (version.realize valuation) := by
        rw [argumentEq valuation models, isDb]
        rfl
      obtain ⟨k, wf⟩ := inStore.mode_realize (.refl safe) models
      cases mode : call.mode.realize valuation with
      | borrow =>
          exact ⟨.borrow, .lent lendable db mode (fun outer => by
            rw [show (call.realize valuation).argumentVar = some true from var] at outer
            cases outer)⟩
      | own =>
          exact ⟨.own, .given (always valuation models) mode (by
            rw [show (call.realize valuation).argumentVar = some true from var]
            simp)⟩
      | rigid level => exact ⟨.rigid level, .at lendable db mode var⟩
      | bvar index =>
          rw [mode] at wf
          exact absurd wf (Nat.not_lt_zero _)
      | var v => exact v.elim
    · -- A db from outside: lent, which reads it.
      rename_i version found var
      obtain ⟨dbFound, lendable⟩ := Option.filter_eq_some_iff.mp found
      have isDb := dbVersion?_eq_some dbFound
      have versionGood : GoodTy store version := goodTy_db.mp (isDb ▸ argumentGood)
      have db : ∀ valuation, store.Models valuation →
          (call.realize valuation).argumentTy = Ty.db (version.realize valuation) := by
        intro valuation models
        rw [argumentEq valuation models, isDb]
        rfl
      have asks : ∀ valuation passing, store.Models valuation →
          (call.realize valuation).Passes sig passing →
            call.mode.realize valuation = Mode.realize .borrow valuation ∧
              Eff.realize (.reads version) valuation = call.eff.realize valuation := by
        intro valuation passing models passes
        have outer : (call.realize valuation).argumentVar = some false := var
        cases passes with
        | free notAffine => exact absurd (always valuation models) notAffine
        | given _ _ notOuter => exact absurd outer notOuter
        | @lent version' _ db' borrow reads =>
            rw [db valuation models] at db'
            injection db' with _ eq
            refine ⟨borrow, ?_⟩
            change _ = (call.realize valuation).eff
            rw [reads outer, ← eq]
            rfl
        | «at» _ _ _ isLocal => rw [outer] at isLocal; cases isLocal
      cases run : store.unifyMode call.mode .borrow with
      | error cause =>
          intro valuation passing models passes
          obtain ⟨result, ok, _⟩ := MStore.unifyMode_complete safe inStore.goodMode.1
            goodMode_borrow.1 inStore.goodMode.2 goodMode_borrow.2 models
            (asks valuation passing models passes).1
          rw [run] at ok
          cases ok
      | ok middle =>
          have solves := MStore.unifyMode_solves safe inStore.goodMode goodMode_borrow run
          have middleModels : ∀ valuation passing, store.Models valuation →
              (call.realize valuation).Passes sig passing → middle.Models valuation := by
            intro valuation passing models passes
            obtain ⟨result, ok, resultModels⟩ := MStore.unifyMode_complete safe
              inStore.goodMode.1 goodMode_borrow.1 inStore.goodMode.2 goodMode_borrow.2 models
              (asks valuation passing models passes).1
            rw [run] at ok
            cases ok
            exact resultModels
          have readsGood : GoodEff middle (.reads version) :=
            (goodEff_reads.mpr versionGood : GoodEff store (.reads version)).later solves
          have effGood : GoodEff middle call.eff :=
            (show GoodEff store call.eff from inStore.eff).later solves
          dsimp only [Except.mapError, bind, Except.bind, PendingCall.ambient]
          cases run' : middle.unifyEff (.reads version) call.eff with
          | error cause =>
              intro valuation passing models passes
              obtain ⟨result, ok, _⟩ := MStore.unifyEff_complete solves.safe readsGood.1
                effGood.1 readsGood.2 effGood.2 (middleModels valuation passing models passes)
                (asks valuation passing models passes).2
              rw [run'] at ok
              cases ok
          | ok later =>
              have solves' := MStore.unifyEff_solves solves.safe readsGood effGood run'
              refine ⟨solves.trans solves', fun valuation models => ?_,
                fun valuation passing models passes => ?_⟩
              · have sound := MStore.unifyEff_sound run' models
                have sound' := MStore.unifyMode_sound run sound.1
                exact ⟨.borrow, .lent lendable (db valuation sound'.1) sound'.2
                  (fun _ => sound.2.symm)⟩
              · obtain ⟨result, ok, resultModels⟩ := MStore.unifyEff_complete solves.safe
                  readsGood.1 effGood.1 readsGood.2 effGood.2
                  (middleModels valuation passing models passes)
                  (asks valuation passing models passes).2
                rw [run'] at ok
                cases ok
                exact resultModels
    · -- Anything else is given away.
      rename_i argumentVar notLocal notOuter
      have asks : ∀ valuation passing, store.Models valuation →
          (call.realize valuation).Passes sig passing →
            call.mode.realize valuation = Mode.realize .own valuation ∧
              call.argumentVar ≠ some false := by
        intro valuation passing models passes
        have notDb : ∀ {version}, call.lendable = true →
            (call.realize valuation).argumentTy = Ty.db version → False := by
          intro version lendable db
          rw [argumentEq valuation models] at db
          obtain ⟨inner, found⟩ := dbVersion?_of_realize isAffine db
          have filtered : (store.apply call.argumentTy).dbVersion?.filter
              (fun _ => call.lendable) = some inner :=
            Option.filter_eq_some_iff.mpr ⟨found, lendable⟩
          have isVar := (inStore.lendable lendable).2
          cases var : call.argumentVar with
          | none => rw [var] at isVar; cases isVar
          | some isLocal =>
              cases isLocal with
              | true => exact notLocal inner filtered var
              | false => exact notOuter inner filtered var
        cases passes with
        | free notAffine => exact absurd (always valuation models) notAffine
        | given _ own notOuter' => exact ⟨own, notOuter'⟩
        | lent lendable db => exact (notDb lendable db).elim
        | «at» lendable db => exact (notDb lendable db).elim
      cases run : store.unifyMode call.mode .own with
      | error cause =>
          intro valuation passing models passes
          obtain ⟨result, ok, _⟩ := MStore.unifyMode_complete safe inStore.goodMode.1
            goodMode_own.1 inStore.goodMode.2 goodMode_own.2 models
            (asks valuation passing models passes).1
          rw [run] at ok
          cases ok
      | ok later =>
          have solves := MStore.unifyMode_solves safe inStore.goodMode goodMode_own run
          dsimp only [Except.mapError, bind, Except.bind]
          by_cases outer : call.argumentVar = some false
          · rw [if_pos outer]
            intro valuation passing models passes
            exact (asks valuation passing models passes).2 outer
          · rw [if_neg outer]
            refine ⟨solves, fun valuation models => ?_, fun valuation passing models passes => ?_⟩
            · have sound := MStore.unifyMode_sound run models
              exact ⟨.own, .given (always valuation sound.1) sound.2 outer⟩
            · obtain ⟨result, ok, resultModels⟩ := MStore.unifyMode_complete safe
                inStore.goodMode.1 goodMode_own.1 inStore.goodMode.2 goodMode_own.2 models
                (asks valuation passing models passes).1
              rw [run] at ok
              cases ok
              exact resultModels

/-- What a successful `decideVia` establishes. -/
private def ViaSpec (call : PendingCall) (store : MStore) :
    Except InferError (Option (Via Nat × MStore)) → Prop
  | .ok none => True
  | .ok (some (via, later)) => store.Solves later ∧
      (∀ valuation, later.Models valuation → (call.realize valuation).ReadsThrough via) ∧
      ∀ valuation other, store.Models valuation → (call.realize valuation).ReadsThrough other →
        later.Models valuation
  | .error _ => ∀ valuation other, store.Models valuation →
      ¬ (call.realize valuation).ReadsThrough other

/-- A read that is the function body's: unifying its effect with the body's. -/
private theorem ambient_spec {call : PendingCall} {store : MStore} (safe : store.Safe)
    (inStore : call.InStore sig store) {effect : InfEff} (good : GoodEff store effect)
    (asks : ∀ valuation other, store.Models valuation →
      (call.realize valuation).ReadsThrough other →
        effect.realize valuation = call.eff.realize valuation)
    (gives : ∀ later, store.Solves later → ∀ valuation, later.Models valuation →
      effect.realize valuation = call.eff.realize valuation →
        (call.realize valuation).ReadsThrough .caller) :
    ViaSpec call store (do pure (some (.caller, ← call.ambient store effect))) := by
  have effGood : GoodEff store call.eff := inStore.eff
  unfold PendingCall.ambient
  cases run : store.unifyEff effect call.eff with
  | error cause =>
      intro valuation other models reads
      obtain ⟨result, ok, _⟩ := MStore.unifyEff_complete safe good.1 effGood.1 good.2
        effGood.2 models (asks valuation other models reads)
      rw [run] at ok
      cases ok
  | ok later =>
      have solves := MStore.unifyEff_solves safe good effGood run
      refine ⟨solves, fun valuation models => ?_, fun valuation other models reads => ?_⟩
      · exact gives later solves valuation models (MStore.unifyEff_sound run models).2
      · obtain ⟨result, ok, resultModels⟩ := MStore.unifyEff_complete safe good.1 effGood.1
          good.2 effGood.2 models (asks valuation other models reads)
        rw [run] at ok
        cases ok
        exact resultModels

private theorem decideVia_spec {call : PendingCall} {store : MStore} (safe : store.Safe)
    (inStore : call.InStore sig store) : ViaSpec call store (call.decideVia store) := by
  have effectGood := goodEff_apply safe inStore.goodEffect
  have effectEq : ∀ valuation, store.Models valuation →
      (call.realize valuation).effect = (store.applyEff call.effect).realize valuation :=
    fun valuation models => (models.realize_applyEff _).symm
  unfold PendingCall.decideVia
  split
  · rename_i isPure
    have pure : ∀ valuation, store.Models valuation → (call.realize valuation).effect = .pure := by
      intro valuation models
      rw [effectEq valuation models, isPure]
      rfl
    exact ⟨.refl safe, fun valuation models => .pure (pure valuation models),
      fun _ _ models _ => models⟩
  · rename_i version isReads
    have reads : ∀ valuation, store.Models valuation →
        (call.realize valuation).effect = .reads (version.realize valuation) := by
      intro valuation models
      rw [effectEq valuation models, isReads]
      rfl
    have versionGood : GoodTy store version := goodEff_reads.mp (isReads ▸ effectGood)
    have catcher := findCatcher_spec safe versionGood (locals := call.locals) inStore.locals 0
    split
    · rename_i index found
      rw [found] at catcher
      obtain ⟨offset, eq, catches⟩ := catcher
      obtain rfl : index = offset := by omega
      exact ⟨.refl safe, fun valuation models =>
        .caught (reads valuation models) (catches valuation models), fun _ _ models _ => models⟩
    · rename_i none
      rw [none] at catcher
      refine ambient_spec safe inStore (goodEff_reads.mpr versionGood)
        (fun valuation other models through => ?_) (fun later solves valuation models same => ?_)
      · have isReads := reads valuation models
        cases through with
        | pure isPure => rw [isReads] at isPure; cases isPure
        | caught isReads' catches =>
            rw [isReads] at isReads'
            cases isReads'
            exact absurd catches.1 (catcher valuation models _)
        | ambient same => exact isReads.symm.trans same
      · have models' := solves.models valuation models
        refine .ambient ((reads valuation models').trans same) ?_ ?_
        · change call.eff.realize valuation ≠ .pure
          rw [← same]
          exact fun contra => nomatch contra
        · intro version' index isReads' catches
          change call.eff.realize valuation = _ at isReads'
          rw [← same] at isReads'
          cases isReads'
          exact catcher valuation models' _ catches.1
    · trivial
  · rename_i id isVar
    split
    · trivial
    · rename_i noDb
      split
      · rename_i bodyPure
        have idGood : GoodEff store (.var id) := isVar ▸ effectGood
        have bodyEq : ∀ valuation, store.Models valuation → call.eff.realize valuation = .pure := by
          intro valuation models
          rw [← models.realize_applyEff, bodyPure]
          rfl
        have asks : ∀ valuation other, store.Models valuation →
            (call.realize valuation).ReadsThrough other →
              Eff.realize (.var id) valuation = Eff.realize .pure valuation := by
          intro valuation other models through
          have eq := effectEq valuation models
          rw [isVar] at eq
          rw [← eq]
          change _ = Eff.pure
          cases through with
          | pure isPure => exact isPure
          | caught _ catches =>
              have found := catches.1
              change (call.locals.map (·.map (·.realize valuation)))[_]? = _ at found
              rw [List.getElem?_map, Option.map_eq_some_iff] at found
              obtain ⟨entry, get, mapped⟩ := found
              obtain ⟨ty, rfl, db⟩ := Option.map_eq_some_iff.mp mapped
              refine absurd (List.any_eq_true.mpr ⟨some ty, List.mem_of_getElem? get, ?_⟩) noDb
              exact couldBeDb_of_realize ((models.realize_apply ty).trans db)
          | ambient _ notPure => exact absurd (bodyEq valuation models) notPure
        cases run : store.unifyEff (.var id) .pure with
        | error cause =>
            intro valuation other models through
            obtain ⟨result, ok, _⟩ := MStore.unifyEff_complete safe idGood.1
              goodEff_pure.1 idGood.2 goodEff_pure.2 models (asks valuation other models through)
            rw [run] at ok
            cases ok
        | ok later =>
            have solves := MStore.unifyEff_solves safe idGood goodEff_pure run
            refine ⟨solves, fun valuation models => ?_, fun valuation other models through => ?_⟩
            · have sound := MStore.unifyEff_sound run models
              have eq := effectEq valuation sound.1
              rw [isVar] at eq
              exact .pure (eq.trans sound.2)
            · obtain ⟨result, ok, resultModels⟩ := MStore.unifyEff_complete safe idGood.1
                goodEff_pure.1 idGood.2 goodEff_pure.2 models (asks valuation other models through)
              rw [run] at ok
              cases ok
              exact resultModels
      · trivial
  · rename_i notPure notReads notVar
    have rigid : ∀ valuation,
        (store.applyEff call.effect).realize valuation ≠ .pure ∧
          ∀ version, (store.applyEff call.effect).realize valuation ≠ .reads version := by
      intro valuation
      cases h : store.applyEff call.effect with
      | pure => exact (notPure h).elim
      | reads version => exact (notReads version h).elim
      | var id => exact (notVar id h).elim
      | bvar | rigid => exact ⟨(nomatch ·), fun _ => (nomatch ·)⟩
    refine ambient_spec safe inStore effectGood
      (fun valuation other models through => ?_) (fun later solves valuation models same => ?_)
    · have eq := effectEq valuation models
      rw [← eq]
      cases through with
      | pure isPure => exact absurd (eq ▸ isPure) (rigid valuation).1
      | caught isReads => exact absurd (eq ▸ isReads) ((rigid valuation).2 _)
      | ambient same => exact same
    · have eq := effectEq valuation (solves.models valuation models)
      refine .ambient (eq.trans same) ?_ ?_
      · change call.eff.realize valuation ≠ .pure
        rw [← same]
        exact (rigid valuation).1
      · intro version index isReads
        change call.eff.realize valuation = _ at isReads
        rw [← same] at isReads
        exact absurd isReads ((rigid valuation).2 _)

/-- What a step of deciding a call establishes. -/
private def CallSpec (sig : Signature) (call : PendingCall) (store : MStore) :
    Except InferError (PendingCall × MStore) → Prop
  | .ok (call', later) => store.Solves later ∧ call.SameCall call' ∧ call'.Settled sig later ∧
      ∀ valuation note, store.Models valuation → (call.realize valuation).Ok sig note →
        later.Models valuation
  | .error _ => ∀ valuation note, store.Models valuation → ¬ (call.realize valuation).Ok sig note

private theorem CallSpec.bind {sig : Signature} {call : PendingCall} {store : MStore}
    {first : Except InferError (PendingCall × MStore)}
    {next : PendingCall × MStore → Except InferError (PendingCall × MStore)}
    (one : CallSpec sig call store first)
    (two : ∀ call' later, store.Solves later → call.SameCall call' → call'.Settled sig later →
      CallSpec sig call' later (next (call', later))) :
    CallSpec sig call store (first >>= next) := by
  cases first with
  | error e => exact one
  | ok result =>
      obtain ⟨call', middle⟩ := result
      obtain ⟨solves, same, settled, keeps⟩ := one
      have rest := two call' middle solves same settled
      change CallSpec sig call store (next (call', middle))
      cases h : next (call', middle) with
      | error e =>
          rw [h] at rest
          intro valuation note models ok
          exact rest valuation note (keeps valuation note models ok)
            (by rw [same.realize]; exact ok)
      | ok result =>
          obtain ⟨call'', later⟩ := result
          rw [h] at rest
          obtain ⟨solves', same', settled', keeps'⟩ := rest
          exact ⟨solves.trans solves', same.trans same', settled',
            fun valuation note models ok => keeps' valuation note (keeps valuation note models ok)
              (by rw [same.realize]; exact ok)⟩

private theorem decide_spec {sig : Signature} {call : PendingCall} {store : MStore}
    (safe : store.Safe) (inStore : call.InStore sig store) (settled : call.Settled sig store)
    (hasDb : call.lendable = true → sig.HasDb) :
    CallSpec sig call store (call.decide sig store) := by
  -- The two halves of `PendingCall.decide`.
  let argument : Except InferError (PendingCall × MStore) :=
    if call.argumentDecided then pure (call, store)
    else do
      match ← call.decideArgument sig store with
      | some store => pure ({ call with argumentDecided := true }, store)
      | none => pure (call, store)
  let through : PendingCall × MStore → Except InferError (PendingCall × MStore) :=
    fun (call, store) =>
      if call.via.isSome then pure (call, store)
      else do
        match ← call.decideVia store with
        | some (via, store) => pure ({ call with via := some via }, store)
        | none => pure (call, store)
  have split : call.decide sig store = argument >>= through := by
    unfold PendingCall.decide
    simp only [argument, through]
    by_cases decided : call.argumentDecided = true
    · simp only [decided, if_true]
      rfl
    · simp only [decided]
      cases call.decideArgument sig store with
      | error e => rfl
      | ok result => cases result <;> rfl
  rw [split]
  refine CallSpec.bind (next := through) ?_ (fun call' later solves same settled' => ?_)
  · simp only [argument]
    split
    · exact ⟨.refl safe, .refl _, settled, fun _ _ models _ => models⟩
    · have spec := decideArgument_spec safe inStore hasDb
      cases h : call.decideArgument sig store with
      | error e =>
          rw [h] at spec
          intro valuation note models ok
          exact spec valuation _ models ok.1
      | ok result =>
          rw [h] at spec
          cases result with
          | none => exact ⟨.refl safe, .refl _, settled, fun _ _ models _ => models⟩
          | some later =>
              obtain ⟨solves, decided, keeps⟩ := spec
              refine ⟨solves, rfl, ⟨fun _ => decided, fun via eq valuation models =>
                settled.via via eq valuation (solves.models valuation models)⟩,
                fun valuation note models ok => keeps valuation _ models ok.1⟩
  · have inStore' : call'.InStore sig later := same.inStore (inStore.later solves)
    simp only [through]
    split
    · exact ⟨.refl solves.safe, .refl _, settled', fun _ _ models _ => models⟩
    · have spec := decideVia_spec solves.safe inStore'
      cases h : call'.decideVia later with
      | error e =>
          rw [h] at spec
          intro valuation note models ok
          exact spec valuation _ models ok.2
      | ok result =>
          rw [h] at spec
          cases result with
          | none => exact ⟨.refl solves.safe, .refl _, settled', fun _ _ models _ => models⟩
          | some result =>
              obtain ⟨via, last⟩ := result
              obtain ⟨solves', reads, keeps⟩ := spec
              refine ⟨solves', rfl, ⟨fun decided valuation models =>
                settled'.argument decided valuation (solves'.models valuation models),
                fun via' eq valuation models => ?_⟩,
                fun valuation note models ok => keeps valuation _ models ok.2⟩
              cases eq
              exact reads valuation models

/-! ### Rounds -/

/-- What deciding a list of calls establishes. -/
private def CallsSpec (sig : Signature) (calls : List PendingCall) (store : MStore) :
    Except InferError (List PendingCall × MStore) → Prop
  | .ok (calls', store') =>
      store.Solves store' ∧
      List.Forall₂ PendingCall.SameCall calls calls' ∧
      (∀ call ∈ calls', call.Settled sig store') ∧
      ∀ valuation notes, store.Models valuation → CallsOk sig valuation calls notes →
        store'.Models valuation
  | .error _ => ∀ valuation notes, store.Models valuation →
      ¬ CallsOk sig valuation calls notes

private theorem sameCalls_refl (calls : List PendingCall) :
    List.Forall₂ PendingCall.SameCall calls calls :=
  List.forall₂_same.mpr fun call _ => .refl call

private theorem sameCalls_trans {first second third : List PendingCall}
    (one : List.Forall₂ PendingCall.SameCall first second)
    (two : List.Forall₂ PendingCall.SameCall second third) :
    List.Forall₂ PendingCall.SameCall first third := by
  induction one generalizing third with
  | nil => exact two
  | cons same _ ih =>
      cases two with
      | cons same' rest => exact .cons (same.trans same') (ih rest)

/-- `CallsOk` depends only on what `SameCall` keeps. -/
private theorem CallsOk.same {sig : Signature} {valuation : Valuation}
    {calls calls' : List PendingCall} {notes : List Note}
    (same : List.Forall₂ PendingCall.SameCall calls calls')
    (ok : CallsOk sig valuation calls notes) : CallsOk sig valuation calls' notes := by
  unfold CallsOk at *
  induction same generalizing notes with
  | nil => exact ok
  | cons same _ ih =>
      cases ok with
      | cons head tail => exact .cons (by rw [same.realize]; exact head) (ih tail)

private theorem inStore_of_same {store : MStore} {calls calls' : List PendingCall}
    (same : List.Forall₂ PendingCall.SameCall calls calls')
    (inStore : ∀ call ∈ calls, call.InStore sig store) : ∀ call ∈ calls', call.InStore sig store := by
  induction same with
  | nil => exact inStore
  | cons same _ ih =>
      exact List.forall_mem_cons.mpr
        ⟨same.inStore (inStore _ List.mem_cons_self),
          ih fun call mem => inStore call (List.mem_cons_of_mem _ mem)⟩

private theorem lendable_of_same {sig : Signature} {calls calls' : List PendingCall}
    (same : List.Forall₂ PendingCall.SameCall calls calls')
    (hasDb : ∀ call ∈ calls, call.lendable = true → sig.HasDb) :
    ∀ call ∈ calls', call.lendable = true → sig.HasDb := by
  induction same with
  | nil => exact hasDb
  | @cons before after _ _ same _ ih =>
      refine List.forall_mem_cons.mpr
        ⟨fun lendable => hasDb before List.mem_cons_self ?_,
          ih fun call mem => hasDb call (List.mem_cons_of_mem _ mem)⟩
      unfold PendingCall.SameCall at same
      rw [← same] at lendable
      exact lendable

private theorem decideRound_spec {sig : Signature} {calls : List PendingCall} {store : MStore}
    (safe : store.Safe) (inStore : ∀ call ∈ calls, call.InStore sig store)
    (settled : ∀ call ∈ calls, call.Settled sig store)
    (hasDb : ∀ call ∈ calls, call.lendable = true → sig.HasDb) :
    CallsSpec sig calls store (decideRound sig calls store) := by
  induction calls generalizing store with
  | nil => exact ⟨.refl safe, .nil, by simp, fun _ _ models _ => models⟩
  | cons call rest ih =>
      have one := decide_spec safe (inStore call List.mem_cons_self)
        (settled call List.mem_cons_self) (hasDb call List.mem_cons_self)
      simp only [decideRound]
      cases h : call.decide sig store with
      | error e =>
          rw [h] at one
          intro valuation notes models ok
          cases ok with
          | cons head _ => exact one valuation _ models head
      | ok result =>
          obtain ⟨call', middle⟩ := result
          rw [h] at one
          obtain ⟨solves, same, settled', keeps⟩ := one
          have two := ih (store := middle) solves.safe
            (fun c mem => (inStore c (List.mem_cons_of_mem _ mem)).later solves)
            (fun c mem => (settled c (List.mem_cons_of_mem _ mem)).later solves)
            (fun c mem => hasDb c (List.mem_cons_of_mem _ mem))
          change CallsSpec sig (call :: rest) store
            (decideRound sig rest middle >>= fun x => pure (call' :: x.1, x.2))
          cases h' : decideRound sig rest middle with
          | error e =>
              rw [h'] at two
              intro valuation notes models ok
              cases ok with
              | cons head tail => exact two valuation _ (keeps valuation _ models head) tail
          | ok result =>
              obtain ⟨rest', later⟩ := result
              rw [h'] at two
              obtain ⟨solves', sames, settleds, keeps'⟩ := two
              refine ⟨solves.trans solves', .cons same sames,
                List.forall_mem_cons.mpr ⟨settled'.later solves', settleds⟩,
                fun valuation notes models ok => ?_⟩
              cases ok with
              | cons head tail => exact keeps' valuation _ (keeps valuation _ models head) tail

private theorem decideRounds_spec {sig : Signature} (fuel : Nat) {calls : List PendingCall}
    {store : MStore} (safe : store.Safe) (inStore : ∀ call ∈ calls, call.InStore sig store)
    (settled : ∀ call ∈ calls, call.Settled sig store)
    (hasDb : ∀ call ∈ calls, call.lendable = true → sig.HasDb) :
    CallsSpec sig calls store (decideRounds sig fuel calls store) := by
  induction fuel generalizing calls store with
  | zero => exact ⟨.refl safe, sameCalls_refl _, settled, fun _ _ models _ => models⟩
  | succ fuel ih =>
      have round := decideRound_spec safe inStore settled hasDb
      simp only [decideRounds]
      cases h : decideRound sig calls store with
      | error e =>
          rw [h] at round
          exact round
      | ok result =>
          obtain ⟨decided, middle⟩ := result
          rw [h] at round
          obtain ⟨solves, sames, settleds, keeps⟩ := round
          change CallsSpec sig calls store
            (if undecidedCount decided = undecidedCount calls then pure (decided, middle)
              else decideRounds sig fuel decided middle)
          split
          · exact ⟨solves, sames, settleds, keeps⟩
          · have next := ih (calls := decided) (store := middle) solves.safe
              (inStore_of_same sames fun c mem => (inStore c mem).later solves) settleds
              (lendable_of_same sames hasDb)
            cases h' : decideRounds sig fuel decided middle with
            | error e =>
                rw [h'] at next
                intro valuation notes models ok
                exact next valuation notes (keeps valuation notes models ok) (ok.same sames)
            | ok result =>
                obtain ⟨last, later⟩ := result
                rw [h'] at next
                obtain ⟨solves', sames', settleds', keeps'⟩ := next
                exact ⟨solves.trans solves', sameCalls_trans sames sames', settleds',
                  fun valuation notes models ok => keeps' valuation notes
                    (keeps valuation notes models ok) (ok.same sames)⟩

/-- **Deciding calls loses nothing.** The models of the store under which the
calls are all right are still models; what has been decided is right under
every model; and if deciding fails, the calls are right under no model. -/
theorem decideCalls_spec {sig : Signature} {calls : List PendingCall} {store : MStore}
    (safe : store.Safe) (inStore : ∀ call ∈ calls, call.InStore sig store)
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
  have spec := decideRounds_spec (undecidedCount calls + 1) safe inStore settled
    fun call mem lendable => ((inStore call mem).lendable lendable).1
  unfold decideCalls
  revert spec
  cases decideRounds sig (undecidedCount calls + 1) calls store <;> exact id

/-- Nothing more can be decided about the call in this store. -/
structure PendingCall.Stuck (sig : Signature) (store : MStore) (call : PendingCall) : Prop where
  argument : call.argumentDecided = false → call.decideArgument sig store = .ok none
  via : call.via = none → call.decideVia store = .ok none

private theorem undecidedCount_cons (call : PendingCall) (rest : List PendingCall) :
    undecidedCount (call :: rest) = undecidedCount [call] + undecidedCount rest := by
  simp [undecidedCount]

/-- Deciding a call never undoes a decision, and if it decides nothing, the
call is stuck. -/
private theorem decide_stuck {sig : Signature} {call call' : PendingCall} {store later : MStore}
    (run : call.decide sig store = .ok (call', later)) :
    undecidedCount [call'] ≤ undecidedCount [call] ∧
      (undecidedCount [call'] = undecidedCount [call] →
        call' = call ∧ later = store ∧ call.Stuck sig store) := by
  unfold PendingCall.decide at run
  cases hd : call.argumentDecided with
  | true =>
      simp only [hd, if_true, pure_bind] at run
      cases hv : call.via with
      | some via =>
          simp only [hv, Option.isSome_some, if_true] at run
          cases run
          exact ⟨le_refl _, fun _ => ⟨rfl, rfl, by simp [hd], by simp [hv]⟩⟩
      | none =>
          simp only [hv, Option.isSome_none, Bool.false_eq_true, if_false] at run
          cases h : call.decideVia store with
          | error e => rw [h] at run; cases run
          | ok result =>
              rw [h] at run
              cases result with
              | none =>
                  cases run
                  exact ⟨le_refl _, fun _ => ⟨rfl, rfl, by simp [hd], fun _ => h⟩⟩
              | some result =>
                  cases run
                  simp [undecidedCount, hd, hv]
  | false =>
      simp only [hd, Bool.false_eq_true, if_false] at run
      cases ha : call.decideArgument sig store with
      | error e => rw [ha] at run; cases run
      | ok argument =>
          rw [ha] at run
          cases argument with
          | none =>
              simp only [pure_bind, Bind.bind, Except.bind, pure, Except.pure] at run
              cases hv : call.via with
              | some via =>
                  simp only [hv, Option.isSome_some, if_true] at run
                  cases run
                  exact ⟨le_refl _, fun _ => ⟨rfl, rfl, fun _ => ha, by simp [hv]⟩⟩
              | none =>
                  simp only [hv, Option.isSome_none, Bool.false_eq_true, if_false] at run
                  cases h : call.decideVia store with
                  | error e => rw [h] at run; cases run
                  | ok result =>
                      rw [h] at run
                      cases result with
                      | none =>
                          cases run
                          exact ⟨le_refl _, fun _ => ⟨rfl, rfl, fun _ => ha, fun _ => h⟩⟩
                      | some result =>
                          cases run
                          simp [undecidedCount, hd, hv]
          | some middle =>
              simp only [pure_bind, Bind.bind, Except.bind, pure, Except.pure] at run
              cases hv : call.via with
              | some via =>
                  simp only [hv, Option.isSome_some, if_true] at run
                  cases run
                  simp [undecidedCount, hd, hv]
              | none =>
                  simp only [hv, Option.isSome_none, Bool.false_eq_true, if_false] at run
                  split at run
                  · cases run
                  · split at run <;> cases run <;> simp [undecidedCount, hd, hv]

private theorem decideRound_stuck {sig : Signature} {calls calls' : List PendingCall}
    {store later : MStore} (run : decideRound sig calls store = .ok (calls', later)) :
    undecidedCount calls' ≤ undecidedCount calls ∧
      (undecidedCount calls' = undecidedCount calls →
        calls' = calls ∧ later = store ∧ ∀ call ∈ calls, call.Stuck sig store) := by
  induction calls generalizing calls' store with
  | nil => cases run; exact ⟨le_refl _, fun _ => ⟨rfl, rfl, by simp⟩⟩
  | cons call rest ih =>
      simp only [decideRound] at run
      cases one : call.decide sig store with
      | error e => rw [one] at run; cases run
      | ok result =>
          obtain ⟨call', middle⟩ := result
          rw [one] at run
          change (decideRound sig rest middle >>= fun x => pure (call' :: x.1, x.2)) = _ at run
          cases two : decideRound sig rest middle with
          | error e => rw [two] at run; cases run
          | ok result =>
              obtain ⟨rest', last⟩ := result
              rw [two] at run
              cases run
              obtain ⟨le, same⟩ := decide_stuck one
              obtain ⟨le', same'⟩ := ih two
              rw [undecidedCount_cons call', undecidedCount_cons call]
              refine ⟨Nat.add_le_add le le', fun equal => ?_⟩
              dsimp only at equal
              obtain ⟨rfl, rfl, stuck⟩ := same (by omega)
              obtain ⟨rfl, rfl, stucks⟩ := same' (by omega)
              exact ⟨rfl, rfl, List.forall_mem_cons.mpr ⟨stuck, stucks⟩⟩

/-- Deciding goes on until every call is decided or stuck. -/
theorem decideCalls_stuck {sig : Signature} {calls calls' : List PendingCall}
    {store later : MStore} (run : decideCalls sig calls store = .ok (calls', later)) :
    ∀ call ∈ calls', call.Stuck sig later := by
  have rounds : ∀ fuel calls store, undecidedCount calls < fuel →
      decideRounds sig fuel calls store = .ok (calls', later) →
      ∀ call ∈ calls', call.Stuck sig later := by
    intro fuel
    induction fuel with
    | zero => intro _ _ lt; exact absurd lt (Nat.not_lt_zero _)
    | succ fuel ih =>
        intro calls store lt run
        simp only [decideRounds] at run
        cases round : decideRound sig calls store with
        | error e => rw [round] at run; cases run
        | ok result =>
            obtain ⟨decided, middle⟩ := result
            rw [round] at run
            change (if undecidedCount decided = undecidedCount calls then pure (decided, middle)
              else decideRounds sig fuel decided middle) = _ at run
            obtain ⟨le, same⟩ := decideRound_stuck round
            split at run
            · rename_i equal
              obtain ⟨rfl, rfl, stuck⟩ := same equal
              cases run
              exact stuck
            · exact ih decided middle (by omega) run
  exact rounds _ _ _ (Nat.lt_succ_self _) run

/-- Applying the kind rule for modes to lambdas loses nothing. -/
theorem applyKindRule_spec {sig : Signature} {lambdas : List PendingLambda} {store : MStore}
    (safe : store.Safe) (inStore : ∀ lambda ∈ lambdas, lambda.InStore store) :
    store.Solves (PendingLambda.applyKindRule sig store lambdas) ∧
      ∀ valuation, store.Models valuation → (∀ lambda ∈ lambdas, lambda.Ok sig valuation) →
        (PendingLambda.applyKindRule sig store lambdas).Models valuation := by
  induction lambdas generalizing store with
  | nil => exact ⟨.refl safe, fun _ models _ => models⟩
  | cons lambda rest ih =>
      have lambdaIn := inStore lambda List.mem_cons_self
      have modeGood : GoodMode store lambda.mode := lambdaIn.mode
      -- The step for this lambda.
      have step : ∀ next : MStore,
          next = (if InfTy.affinity sig (store.apply lambda.paramTy) = some false then
              (store.unifyMode lambda.mode .borrow).toOption.getD store
            else store) →
          store.Solves next ∧
            ∀ valuation, store.Models valuation → lambda.Ok sig valuation →
              next.Models valuation := by
        rintro next rfl
        split
        · rename_i notAffine
          have borrows : ∀ valuation, store.Models valuation → lambda.Ok sig valuation →
              lambda.mode.realize valuation = Mode.realize .borrow valuation := by
            intro valuation models ok
            rcases ok.2.1 with borrow | affine
            · cases mode : lambda.mode.realize valuation with
              | borrow => rfl
              | _ => rw [mode] at borrow; exact borrow.elim
            · rw [← models.realize_apply, affinity_realize notAffine] at affine
              cases affine
          cases run : store.unifyMode lambda.mode .borrow with
          | error cause =>
              refine ⟨.refl safe, fun valuation models _ => models⟩
          | ok later =>
              refine ⟨MStore.unifyMode_solves safe modeGood goodMode_borrow run,
                fun valuation models ok => ?_⟩
              obtain ⟨result, ran, resultModels⟩ := MStore.unifyMode_complete safe
                modeGood.1 goodMode_borrow.1 modeGood.2 goodMode_borrow.2 models
                (borrows valuation models ok)
              rw [run] at ran
              cases ran
              exact resultModels
        · exact ⟨.refl safe, fun _ models _ => models⟩
      simp only [PendingLambda.applyKindRule]
      obtain ⟨solves, keeps⟩ := step _ rfl
      obtain ⟨solves', keeps'⟩ := ih solves.safe (fun other mem => by
        have otherIn := inStore other (List.mem_cons_of_mem _ mem)
        have mode := GoodMode.later otherIn.mode solves
        have paramTy := GoodTy.later otherIn.paramTy solves
        exact ⟨mode, paramTy, otherIn.written⟩)
      refine ⟨solves.trans solves', fun valuation models ok => ?_⟩
      exact keeps' valuation (keeps valuation models (ok lambda List.mem_cons_self))
        (fun other mem => ok other (List.mem_cons_of_mem _ mem))


end EPL
