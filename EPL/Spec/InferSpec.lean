import EPL.Least
import EPL.Spec.Ambiguous
import EPL.Spec.Store

/-!
# The specification of inference

`InferSpec` says what one run of `inferAt` guarantees. A run that succeeds is

* *sound*: under every model of the resulting store that makes the pending
  calls right, the program elaborates as inferred;
* *principal*: every typing of the program, under any model of the initial
  store, is such a model;
* *loose*: every model of the resulting store, whatever it makes of the pending
  calls, is a loose typing of the program (`LooseTyping`).

If a run fails, the program has no typing, or a signature in it is not
`Settled` (`InferFails`). The proof is `inferAt_spec` (`EPL.Spec.Infer`).
-/

namespace EPL

/-- What a run at depth `k` assumes of its context, store and effect. -/
structure InferPre (k : Nat) (ctx : Ctx Nat) (locals : Nat) (eff : InfEff) (store : MStore) :
    Prop where
  safe : store.Safe
  ctxWF : ∀ scheme ∈ ctx, scheme.WF k
  ctxAllocated : ∀ scheme ∈ ctx, scheme.body.Allocated store
  ctxLevels : ∀ scheme ∈ ctx, scheme.body.LevelBounded store k
  ctxSorted : ∀ scheme ∈ ctx, scheme.body.WellSorted store
  locals_le : locals ≤ ctx.length
  effWF : eff.WF k
  effAllocated : eff.Allocated store
  effLevels : eff.LevelBounded store k
  effSorted : eff.WellSorted store

/-- A metavariable with a sort is allocated. -/
theorem MStore.lt_length_of_sortOf {store : MStore} {id : Nat} {sort : MSort}
    (found : store.sortOf id = some sort) : id < store.length := by
  unfold MStore.sortOf at found
  rw [Option.map_eq_some_iff] at found
  obtain ⟨_, found, -⟩ := found
  exact (List.getElem?_eq_some_iff.mp found).1

namespace InferPre

/-- `InferPre` survives any later state of the store. -/
theorem extend {store store' : MStore} (pre : InferPre k ctx locals eff store) (safe : store'.Safe)
    (grows : store.length ≤ store'.length)
    (levels : ∀ id < store.length, store'.levelOf id ≤ store.levelOf id)
    (sorts : ∀ id < store.length, store'.sortOf id = store.sortOf id) :
    InferPre k ctx locals eff store' where
  safe := safe
  ctxWF := pre.ctxWF
  ctxAllocated scheme mem id inside := (pre.ctxAllocated scheme mem id inside).trans_le grows
  ctxLevels scheme mem id inside :=
    (levels id (pre.ctxAllocated scheme mem id inside)).trans (pre.ctxLevels scheme mem id inside)
  ctxSorted scheme mem := by
    have bound := pre.ctxAllocated scheme mem
    obtain ⟨types, effects, modes⟩ := pre.ctxSorted scheme mem
    have old : ∀ {id sort}, store.sortOf id = some sort → store'.sortOf id = some sort := by
      intro id sort found
      rw [sorts id (MStore.lt_length_of_sortOf found), found]
    exact ⟨fun id h => old (types id h), fun id h => old (effects id h),
      fun id h => old (modes id h)⟩
  locals_le := pre.locals_le
  effWF := pre.effWF
  effAllocated id inside := (pre.effAllocated id inside).trans_le grows
  effLevels id inside := (levels id (pre.effAllocated id inside)).trans (pre.effLevels id inside)
  effSorted := by
    obtain ⟨types, effects, modes⟩ := pre.effSorted
    have old : ∀ {id sort}, store.sortOf id = some sort → store'.sortOf id = some sort := by
      intro id sort found
      rw [sorts id (MStore.lt_length_of_sortOf found), found]
    exact ⟨fun id h => old (types id h), fun id h => old (effects id h),
      fun id h => old (modes id h)⟩

/-- A run at a greater depth sees the same context. -/
theorem deeper (pre : InferPre k ctx locals eff store) (le : k ≤ k') :
    InferPre k' ctx locals eff store where
  safe := pre.safe
  ctxWF scheme mem := Ty.Scoped.mono (pre.ctxWF scheme mem) le (le_refl _) (le_refl _) (le_refl _)
  ctxAllocated := pre.ctxAllocated
  ctxLevels scheme mem id inside := (pre.ctxLevels scheme mem id inside).trans le
  ctxSorted := pre.ctxSorted
  locals_le := pre.locals_le
  effWF := Ty.Eff.Scoped.mono pre.effWF le (le_refl _) (le_refl _) (le_refl _)
  effAllocated := pre.effAllocated
  effLevels id inside := (pre.effLevels id inside).trans le
  effSorted := pre.effSorted

/-- Bind a variable, in the same function body or in a new one: `locals'` and
`eff'` are those of the body it is bound in. -/
theorem cons (pre : InferPre k ctx locals eff store) {scheme : Scheme Nat} (wf : scheme.WF k)
    (allocated : scheme.body.Allocated store) (levels : scheme.body.LevelBounded store k)
    (sorted : scheme.body.WellSorted store) (locals_le' : locals' ≤ ctx.length + 1)
    {eff' : InfEff} (effWF' : eff'.WF k) (effAllocated' : eff'.Allocated store)
    (effLevels' : eff'.LevelBounded store k) (effSorted' : eff'.WellSorted store) :
    InferPre k (scheme :: ctx) locals' eff' store where
  safe := pre.safe
  ctxWF := List.forall_mem_cons.mpr ⟨wf, pre.ctxWF⟩
  ctxAllocated := List.forall_mem_cons.mpr ⟨allocated, pre.ctxAllocated⟩
  ctxLevels := List.forall_mem_cons.mpr ⟨levels, pre.ctxLevels⟩
  ctxSorted := List.forall_mem_cons.mpr ⟨sorted, pre.ctxSorted⟩
  locals_le := locals_le'
  effWF := effWF'
  effAllocated := effAllocated'
  effLevels := effLevels'
  effSorted := effSorted'

end InferPre

/-- The elaboration that a run found, at the types of `valuation` and with
`notes` on its applications. -/
def Inferred.realize (result : Inferred) (valuation : Valuation) (notes : List Note) : Elab :=
  (result.elaboration.realize valuation).fill notes
    (result.pending.lambdas.map (·.mode.realize valuation))

/-- What is pending under a valuation, as the checks of a loose typing, with
`notes` on the calls. -/
def Pending.checks (pending : Pending) (valuation : Valuation) (notes : List Note) : Checks :=
  ⟨(pending.calls.map (·.realize valuation)).zip notes,
    pending.types.map fun types => (types.kind, types.types.map (·.realize valuation)),
    pending.lambdas.map fun lambda =>
      (lambda.written, lambda.mode.realize valuation, lambda.paramTy.realize valuation)⟩

/-- What a successful run at depth `k` guarantees. -/
structure InferPost (sig : Signature) (k : Nat) (ctx : Ctx Nat) (locals : Nat) (eff : InfEff)
    (src : Source) (store : MStore) (result : Inferred) : Prop where
  safe : result.store.Safe
  grows : store.length ≤ result.store.length
  levels : ∀ id < store.length, result.store.levelOf id ≤ store.levelOf id
  sorts : ∀ id < store.length, result.store.sortOf id = store.sortOf id
  tyWF : result.ty.WF k
  tyAllocated : result.ty.Allocated result.store
  tyLevels : result.ty.LevelBounded result.store k
  tySorted : result.ty.WellSorted result.store
  annsAllocated : ∀ ann ∈ result.elaboration.anns, ann.Allocated result.store
  annsSorted : ∀ ann ∈ result.elaboration.anns, ann.WellSorted result.store
  callsInStore : ∀ call ∈ result.pending.calls, call.InStore sig result.store
  callsSettled : ∀ call ∈ result.pending.calls, call.Settled sig result.store
  typesInStore : ∀ pending ∈ result.pending.types, ∀ ty ∈ pending.types,
    ty.Allocated result.store ∧ ty.WellSorted result.store
  lambdasInStore : ∀ lambda ∈ result.pending.lambdas, lambda.InStore result.store
  /-- One pending call per application, and one pending mode per lambda. -/
  callCount : result.pending.calls.length = result.elaboration.callCount
  lambdaCount : result.pending.lambdas.length = result.elaboration.lambdaCount
  /-- Runs deeper than `level` keep the store anchored at `level`. -/
  anchored : ∀ start level, level < k → start ≤ store.length →
    store.Anchored start level → result.store.Anchored start level
  /-- Every model of the result is a model of the input under which the
  program elaborates as inferred, if the pending calls turn out right. The
  context must follow the kind rule for modes, as for `principal`: an explicit
  let's completion is `Determined` among all typings of its definition, and
  those are found only in such a context. -/
  sound : ∀ valuation, result.store.Models valuation →
    store.Models valuation ∧
      ∀ notes, (ctx.realize valuation).ModesOk sig → result.pending.Ok sig valuation notes →
        Elaborates sig k (ctx.realize valuation) locals (eff.realize valuation) src
          (result.realize valuation notes) (result.ty.realize valuation)
  /-- Under every model of the result, whatever becomes of the pending calls, the
  program is loosely typed as inferred. -/
  loose : ∀ valuation, result.store.Models valuation → ∀ notes,
    notes.length = result.pending.calls.length →
      LooseTyping sig k (ctx.realize valuation) locals (eff.realize valuation) src
        (result.realize valuation notes) (result.pending.checks valuation notes)
        (result.ty.realize valuation)
  /-- Every typing, under any model of the input, is a realization of the
  result, with the pending calls right. -/
  principal : ∀ valuation, store.Models valuation → (ctx.realize valuation).ModesOk sig →
    ∀ elaboration ty,
      Typing sig k (ctx.realize valuation) locals (eff.realize valuation) src elaboration ty →
      ∃ extended notes, result.store.Models extended ∧ Agree store.length valuation extended ∧
        result.pending.Ok sig extended notes ∧
        result.realize extended notes = elaboration ∧ result.ty.realize extended = ty

/-- What a run that fails with `error` guarantees: the program has no typing at
all. If the error is an ambiguity, that is only so if every signature with
binders is written out, or if only typings count in which the holes of every
signature are `Settled`. (`Det` says which typings count: `TypingWith sig Det`.) -/
def InferFails (sig : Signature) (k : Nat) (ctx : Ctx Nat) (locals : Nat) (eff : InfEff)
    (src : Source) (store : MStore) (error : InferError) : Prop :=
  ∀ Det : LetCondition,
    (error.reason.IsAmbiguity → src.signaturesComplete = true ∨
      ∀ k ctx locals eff ann rhs scheme,
        Det k ctx locals eff ann rhs scheme → Settled sig k ctx locals eff ann rhs scheme) →
    ∀ valuation, store.Models valuation → (ctx.realize valuation).ModesOk sig →
      ∀ elaboration ty,
        ¬ TypingWith sig Det k (ctx.realize valuation) locals (eff.realize valuation) src
          elaboration ty

/-- A run that fails because there is no typing at all. -/
theorem InferFails.of_none {sig : Signature} {k : Nat} {ctx : Ctx Nat} {locals : Nat}
    {eff : InfEff} {src : Source} {store : MStore} {error : InferError}
    (none' : ∀ valuation, store.Models valuation → (ctx.realize valuation).ModesOk sig →
      ∀ elaboration ty,
        ¬ Typing sig k (ctx.realize valuation) locals (eff.realize valuation) src elaboration ty) :
    InferFails sig k ctx locals eff src store error :=
  fun _ _ v models ok e t typing =>
    none' v models ok e t (TypingWith.mono (fun _ _ _ _ _ _ _ _ => trivial) typing)

/-- Every typing is an ordinary one. -/
theorem TypingWith.plain {sig : Signature} {Det : LetCondition} {src : Source}
    {elaboration : Elab} {ty : SemTy} {ctx : Ctx Empty} {eff : SemEff}
    (typing : TypingWith sig Det k ctx locals eff src elaboration ty) :
    Typing sig k ctx locals eff src elaboration ty :=
  TypingWith.mono (fun _ _ _ _ _ _ _ _ => trivial) typing

/-- The specification of one run: it either succeeds with `InferPost`, or it
fails with `InferFails`. -/
def InferSpec (sig : Signature) (k : Nat) (ctx : Ctx Nat) (locals : Nat) (eff : InfEff)
    (src : Source) (store : MStore) : Prop :=
  match inferAt sig k ctx locals eff src store with
  | .ok result => InferPost sig k ctx locals eff src store result
  | .error error => InferFails sig k ctx locals eff src store error

end EPL
