import EPL.Least
import EPL.Spec.Pending

/-!
# The specification of inference

`InferSpec` says what one run of `inferAt` guarantees. A run that succeeds is

* *sound*: under every model of the resulting store that makes the pending
  calls right, the program elaborates as inferred;
* *principal*: every typing of the program, under any model of the initial
  store, is such a model.

A run that fails either found something ambiguous, or the program has no
typing at all. The proof is `inferAt_spec` (`EPL.Spec.Infer`).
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

/-- The elaboration that a run found, at the types of `valuation` and with
`notes` on its applications. -/
def Inferred.realize (result : Inferred) (valuation : Valuation) (notes : List Note) : Elab :=
  (result.elaboration.realize valuation).fill notes
    (result.pending.lambdas.map (·.mode.realize valuation))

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
  callsInStore : ∀ call ∈ result.pending.calls, call.InStore result.store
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
  program elaborates as inferred, if the pending calls turn out right. -/
  sound : ∀ valuation, result.store.Models valuation →
    store.Models valuation ∧
      ∀ notes, result.pending.Ok sig valuation notes →
        Elaborates sig k (ctx.realize valuation) locals (eff.realize valuation) src
          (result.realize valuation notes) (result.ty.realize valuation)
  /-- Every typing, under any model of the input, is a realization of the
  result, with the pending calls right. -/
  principal : ∀ valuation, store.Models valuation → (ctx.realize valuation).ModesOk sig →
    ∀ elaboration ty,
      Typing sig k (ctx.realize valuation) locals (eff.realize valuation) src elaboration ty →
      ∃ extended notes, result.store.Models extended ∧ Agree store.length valuation extended ∧
        result.pending.Ok sig extended notes ∧
        result.realize extended notes = elaboration ∧ result.ty.realize extended = ty

/-- The specification of one run: it either succeeds with `InferPost`, or it
fails, and then something is ambiguous or the program has no typing under any
model of the input store. -/
def InferSpec (sig : Signature) (k : Nat) (ctx : Ctx Nat) (locals : Nat) (eff : InfEff)
    (src : Source) (store : MStore) : Prop :=
  match inferAt sig k ctx locals eff src store with
  | .ok result => InferPost sig k ctx locals eff src store result
  | .error error => error.reason.IsAmbiguity ∨
      ∀ valuation, store.Models valuation → (ctx.realize valuation).ModesOk sig →
        ∀ elaboration ty,
          ¬ Typing sig k (ctx.realize valuation) locals (eff.realize valuation) src elaboration ty

end EPL
