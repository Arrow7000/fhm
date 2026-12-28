import EPL.Unify
import EPL.Typing

/-!
# Inference

`inferAt sig k ctx locals eff src store` infers a type and an elaboration for
`src` at rigid depth `k`, in a function body that reads `eff`, extending
`store`. It recurses structurally on `src`.

It does not write the notes on applications (`Expr.app`) as it goes: whether
an argument is lent, and which db a call reads through, depend on types that
are often only known later (`map (fun p => p.name) people` learns the
version `p.name` reads only from `people`). So every application is recorded
as a `PendingCall`, and decided as soon as the types make the answer certain.
Deciding a call may unify (a read that no local db catches is a read of the
enclosing function, so its effect becomes `eff`), which may make another call
certain, so it goes in rounds until nothing changes (`decideRounds`):

* at every explicit let, for the calls of its right-hand side, before its
  annotation's holes are generalised: a hole may be fixed only by what a call
  in the definition reads;
* at the end of the program (`resolveCalls`), where every effect that nothing
  constrains then becomes `pure`, and every mode `borrow`.

The store's length is the allocation frontier: `?store.length` is the next
fresh metavariable.
-/

namespace EPL

/-- A fresh unsolved metavariable of `sort` at `level`; its number. -/
def MStore.freshId (store : MStore) (sort : MSort) (level : Nat) : Nat × MStore :=
  (store.length, store ++ [⟨sort, level, none⟩])

/-- A fresh unsolved type metavariable at `level`. -/
def MStore.fresh (store : MStore) (level : Nat) : InfTy × MStore :=
  (.var store.length, store ++ [⟨.type, level, none⟩])

/-- A fresh unsolved effect metavariable at `level`. -/
def MStore.freshEff (store : MStore) (level : Nat) : InfEff × MStore :=
  (.var store.length, store ++ [⟨.effect, level, none⟩])

/-- A fresh unsolved mode metavariable at `level`. -/
def MStore.freshMode (store : MStore) (level : Nat) : InfMode × MStore :=
  (.var store.length, store ++ [⟨.mode, level, none⟩])

/-- `count` fresh unsolved type metavariables at `level`. -/
def MStore.freshMany (store : MStore) (level count : Nat) : List InfTy × MStore :=
  ((List.range count).map fun i => .var (store.length + i),
    store ++ List.replicate count ⟨.type, level, none⟩)

/-- `count` fresh unsolved effect metavariables at `level`. -/
def MStore.freshEffs (store : MStore) (level count : Nat) : List InfEff × MStore :=
  ((List.range count).map fun i => .var (store.length + i),
    store ++ List.replicate count ⟨.effect, level, none⟩)

/-- `count` fresh unsolved mode metavariables at `level`. -/
def MStore.freshModes (store : MStore) (level count : Nat) : List InfMode × MStore :=
  ((List.range count).map fun i => .var (store.length + i),
    store ++ List.replicate count ⟨.mode, level, none⟩)

/-- The numbers that `MStore.allocate` gives the holes of `template` in a
store of length `base`: one per distinct name, type holes first, then effect
holes, then mode holes. -/
def Template.holeIds (template : Template) (base : Nat) :
    (String → Nat) × (String → Nat) × (String → Nat) :=
  let effectBase := base + template.typeVars.dedup.length
  let modeBase := effectBase + template.effectVars.dedup.length
  (fun name => base + template.typeVars.dedup.idxOf name,
    fun name => effectBase + template.effectVars.dedup.idxOf name,
    fun name => modeBase + template.modeVars.dedup.idxOf name)

/-- Resolve a template's holes to fresh metavariables at `level`, one per
distinct name (see `Template.holeIds`). -/
def MStore.allocate (store : MStore) (level : Nat) (template : Template) : InfTy × MStore :=
  let (typeId, effectId, modeId) := template.holeIds store.length
  (template.bind (fun name => .var (typeId name)) (fun name => .var (effectId name))
      (fun name => .var (modeId name)),
    store ++ List.replicate template.typeVars.dedup.length ⟨.type, level, none⟩ ++
      List.replicate template.effectVars.dedup.length ⟨.effect, level, none⟩ ++
      List.replicate template.modeVars.dedup.length ⟨.mode, level, none⟩)

/-- Resolve every annotation of an internal elaboration. -/
def MStore.applyElab (store : MStore) (elaboration : Expr InfTy) : Expr InfTy :=
  elaboration.mapAnn store.apply

/-- Every unsolved effect metavariable becomes `pure`: no constraint decides
it, and any choice would run the same (effects erase). -/
def MStore.defaultEffects (store : MStore) : MStore :=
  (List.range store.length).foldl
    (fun (store : MStore) id =>
      match (store[id]? : Option MEntry) with
      | some { sort := .effect, solution := none, .. } => store.solveEff id .pure
      | _ => store)
    store

/-- Every unsolved mode metavariable becomes `borrow`: no constraint decides
it, and a function that borrows asks the least of its caller. -/
def MStore.defaultModes (store : MStore) : MStore :=
  (List.range store.length).foldl
    (fun (store : MStore) id =>
      match (store[id]? : Option MEntry) with
      | some { sort := .mode, solution := none, .. } => store.solveMode id .borrow
      | _ => store)
    store

/-- The type inference found for each node of a term, in the term's shape: a
node's children are its children's trees, in `ExprStep` order (`lambdaBody`;
`appFunction`, `appArgument`; `letRhs`, `letBody`; `fixBody`;
`matchScrutinee`, then each `matchBranch`). A branch's tree is a node of its
own, typed as the match, whose children are a leaf per field (the type of the
variable the pattern binds for it) and then the body's tree. It is for tools
such as editors: no theorem is stated about it. -/
inductive TypeTree where
  | node (ty : InfTy) (children : List TypeTree)
  deriving Repr

instance : Inhabited TypeTree := ⟨.node (.prim .unit) []⟩

mutual
def TypeTree.map (f : InfTy → InfTy) : TypeTree → TypeTree
  | .node ty children => .node (f ty) (TypeTree.mapList f children)

def TypeTree.mapList (f : InfTy → InfTy) : List TypeTree → List TypeTree
  | [] => []
  | tree :: rest => tree.map f :: TypeTree.mapList f rest
end

/-! ## Errors -/

/-- A step from an expression to one of its children. -/
inductive ExprStep where
  | lambdaBody
  | appFunction
  | appArgument
  | letRhs
  | letBody
  | fixBody
  | matchScrutinee
  /-- The body of branch `index`, counting from 0. -/
  | matchBranch (index : Nat)
  deriving DecidableEq, Repr

/-- Why inference rejected the expression an `InferError` points at. A reason
carries only what the source does not already show. -/
inductive InferErrorReason where
  /-- A variable with no binder. -/
  | unboundVar
  /-- A constructor the signature does not declare, or whose declaration is
  ill formed. -/
  | unknownCtor
  /-- A comparison operator, but the signature declares no `Bool`. -/
  | noBool
  /-- A database operation, but the signature does not declare `Db`, `AnyDb`
  and `Draft` by convention, or does not declare its entity (or column). -/
  | unknownDbOp
  /-- Something only elaboration or evaluation writes: a note on an
  application, or a versioned value. -/
  | elaborationOnly
  /-- An annotation mentions a type variable that is not in scope. -/
  | illScopedAnnotation
  /-- A match without branches. -/
  | emptyMatch
  /-- The type of the match's first pattern has no well-formed declaration. -/
  | unknownType
  /-- This branch's pattern is not a constructor of the first pattern's type. -/
  | foreignPattern
  /-- This branch's pattern binds a different number of variables than its
  constructor has fields. -/
  | patternArity
  /-- Two types that must be equal are not; `cause` is the clash within them.
  At an application, `actual` is the function's type and `expected` is
  `argument -> ?result`; at an explicit let, the right-hand side's type against
  the annotation; at a `fix`, the body's type against the binder's; at a
  scrutinee, its type against its pattern's; at a branch, the body's type
  against the match's. -/
  | mismatch (expected actual : InfTy) (cause : UnifyError)
  /-- This call reads `effect`, with no db for it: no db of that version is
  bound in the current function body, and the function body itself reads
  nothing (it is the whole program, or a lambda that must be pure). -/
  | readWithoutDb (effect : InfEff)
  /-- This call reads `effect` while a recursive definition is being evaluated,
  rather than in a function it defines (see `TypingWith.fix`): it would read
  again at every recursive use. -/
  | readInRecursion (effect : InfEff)
  /-- This call reads `actual`, with no db for it in the current function
  body, so the function body reads it; but the function body already reads
  `expected`, and a function reads at most one version. -/
  | effectMismatch (expected actual : InfEff) (cause : UnifyError)
  /-- This call's function borrows its argument (no `!`), but the argument is
  affine and not a db variable, so it cannot be lent: a borrowed argument
  must stay usable after the call. (A variable whose definition has type
  binders is not one: `let d : forall a. Db v = ...`.) -/
  | cannotLend (ty : InfTy)
  /-- This call's function owns its argument (`!`), or takes it at a mode
  variable, but the argument is an affine variable from outside the current
  function body, which can only lend it: the function may be called more
  than once. -/
  | givesOuter (ty : InfTy)
  /-- This call's function takes its argument at a mode variable, so it may
  only borrow it, but the argument is affine and not a db variable of the
  current function body, so it cannot be lent. -/
  | cannotPassAtMode (ty : InfTy)
  /-- This lambda has no `!`, but it is used where a function that owns its
  argument is expected. -/
  | unwrittenOwn (ty : InfTy)
  /-- A function type here takes an argument of type `domain`, which is not
  affine, in `mode`, which is not `borrow`. Only an affine argument (a db) can
  be owned or taken at a mode variable: anything else can be copied. -/
  | ownNotAffine (domain : InfTy) (mode : InfMode)
  /-- Which db this call reads through is not determined: its version is
  unknown, and it could be one of the dbs in scope. -/
  | ambiguousRead
  /-- A type variable (of a polymorphic binding, constructor or operator) is
  instantiated here with an affine type: that would let it be copied. -/
  | affineInstantiation (ty : InfTy)
  /-- This `fix` has an affine type: each use of its binder would be another
  copy of it. -/
  | affineFix (ty : InfTy)
  /-- An explicit let's annotation uses one of its type binders as an effect,
  or one of its effect binders as a type. (Both are numbered by level, so a
  core program can do that; the surface cannot.) -/
  | confusedBinder
  /-- An explicit let's definition and context leave these holes of its
  annotation undetermined: each could equally be one of its binders. `ty` is
  the annotation as far as inference got, its binders at their rigid levels,
  and `free` are the metavariables in it that nothing determines. -/
  | ambiguousSignature (holes : List String) (ty : InfTy) (free : List Nat)
  /-- The program's type is not determined. -/
  | undeterminedType (ty : InfTy)
  /-- The type of the binder at this node (a lambda's parameter, a `fix`'s
  binder, or an explicit let's annotation) is not determined. -/
  | undeterminedAnnotation (ty : InfTy)
  deriving DecidableEq, Repr

/-- A rejection: the reason, and the path from the program's root to the
expression it concerns. -/
structure InferError where
  path : List ExprStep
  reason : InferErrorReason
  deriving DecidableEq, Repr

/-- An error at the current expression. -/
def InferError.here (reason : InferErrorReason) : InferError := ⟨[], reason⟩

/-- An error found in the child `step`, seen from its parent. -/
def InferError.under (step : ExprStep) (error : InferError) : InferError :=
  ⟨step :: error.path, error.reason⟩

/-- A path into branch `i` of a branch list's tail is into branch `i + 1` of
the whole list. -/
def nextBranchPath : List ExprStep → List ExprStep
  | .matchBranch index :: path => .matchBranch (index + 1) :: path
  | path => path

/-- An error in branch `i` of a branch list's tail is in branch `i + 1` of the
whole list. -/
def InferError.nextBranch (error : InferError) : InferError :=
  ⟨nextBranchPath error.path, error.reason⟩

/-- Unify `actual` with `expected`, reporting a failure as a mismatch at `path`. -/
def MStore.unifyAt (store : MStore) (path : List ExprStep) (actual expected : InfTy) :
    Except InferError MStore :=
  (store.unify actual expected).mapError fun cause =>
    ⟨path, .mismatch (store.apply expected) (store.apply actual) cause⟩

/-- The holes of an explicit let's annotation `template`, allocated from
`?base`, whose resolution still mentions a metavariable above level `k`. -/
def MStore.ambiguousHoles (store : MStore) (template : Template) (base k : Nat) :
    List String :=
  let (typeId, effectId, modeId) := template.holeIds base
  let inner (vars : List Nat) : Bool := vars.any (store.levelOf · > k)
  template.typeVars.dedup.filter (fun name => inner (store.apply (.var (typeId name))).vars) ++
    template.effectVars.dedup.filter
      (fun name => inner (store.applyEff (.var (effectId name))).vars) ++
    template.modeVars.dedup.filter
      (fun name => inner (store.applyMode (.var (modeId name))).vars)

/-- The type of a lambda parameter or a `fix` binder: a fresh metavariable,
or the annotation with its holes allocated. -/
def paramTy (k : Nat) (store : MStore) : Option Template → Option (InfTy × MStore)
  | none => some (store.fresh k)
  | some template => if template.WF k then some (store.allocate k template) else none

/-! ## Pending decisions -/

/-- An application whose notes (see `Expr.app`) are decided once the types
make them certain: whether the argument is lent, and which db the call reads
through, separately. -/
structure PendingCall where
  /-- From the node that recorded it to the application. -/
  path : List ExprStep
  /-- How the function takes its argument. -/
  mode : InfMode
  /-- The function's effect. -/
  effect : InfEff
  /-- The argument's type. -/
  argumentTy : InfTy
  /-- If the argument is a variable, whether it is local (bound in the current
  function body). -/
  argumentVar : Option Bool
  /-- The argument is a variable with one type, rather than a scheme, and the
  signature declares `Db`. Only such a db can be lent. -/
  lendable : Bool
  /-- The types of the variables bound in the current function body,
  innermost first (`none` for a polymorphic one, which no call reads through,
  and for all of them if the signature does not declare `Db`). -/
  locals : List (Option InfTy)
  /-- What the current function body reads. -/
  eff : InfEff
  /-- What passing the argument asks of the mode and of `eff` has been
  unified. Whether the argument is lent is then read off the mode. -/
  argumentDecided : Bool := false
  /-- Which db the call reads through (a local variable), once decided. -/
  via : Option (Via Nat) := none
  deriving Repr

/-- The same call, seen from the parent of the node that recorded it. -/
def PendingCall.under (step : ExprStep) (call : PendingCall) : PendingCall :=
  { call with path := step :: call.path }

/-- A lambda's mode, set in the elaboration once it is solved: `written` is
the source's (`borrow` when nothing was written), `mode` the arrow's. -/
structure PendingLambda where
  path : List ExprStep
  written : SemMode
  mode : InfMode
  paramTy : InfTy
  deriving Repr

def PendingLambda.under (step : ExprStep) (pending : PendingLambda) : PendingLambda :=
  { pending with path := step :: pending.path }

/-- Types that must not be affine and must follow the kind rule for modes
(`Ty.ModesOk`), checked after solving. -/
structure PendingNonAffine where
  path : List ExprStep
  /-- The type of a `fix`, rather than the types that a scheme's type
  variables are instantiated with (`Scheme.InstanceIn`). -/
  isFix : Bool
  types : List InfTy
  deriving Repr

def PendingNonAffine.under (step : ExprStep) (pending : PendingNonAffine) : PendingNonAffine :=
  { pending with path := step :: pending.path }

/-- What is left to check once the whole program has been inferred. -/
structure Pending where
  calls : List PendingCall
  nonAffine : List PendingNonAffine
  lambdas : List PendingLambda
  deriving Repr

instance : Append Pending := ⟨fun left right => ⟨left.calls ++ right.calls,
  left.nonAffine ++ right.nonAffine, left.lambdas ++ right.lambdas⟩⟩

def Pending.empty : Pending := ⟨[], [], []⟩

/-- Instantiating a scheme's type variables with `args`, here. -/
def Pending.instance (args : List InfTy) : Pending := ⟨[], [⟨[], false, args⟩], []⟩

def Pending.under (step : ExprStep) (pending : Pending) : Pending :=
  ⟨pending.calls.map (.under step), pending.nonAffine.map (.under step),
    pending.lambdas.map (.under step)⟩

/-- Renumber the branch of every path, as `InferError.nextBranch`. -/
def Pending.nextBranch (pending : Pending) : Pending :=
  ⟨pending.calls.map fun call => { call with path := nextBranchPath call.path },
    pending.nonAffine.map fun types => { types with path := nextBranchPath types.path },
    pending.lambdas.map fun lambda => { lambda with path := nextBranchPath lambda.path }⟩

structure Inferred where
  ty : InfTy
  /-- The elaboration, with every note still `.own`/`.pure`, and every
lambda's mode the written one. -/
  elaboration : Expr InfTy
  store : MStore
  /-- The type of every node, as inferred so far (see `TypeTree`). -/
  types : TypeTree
  pending : Pending

/-! ## Affinity of inference types -/

/-- Whether a type is affine (`Ty.Affine`), if its head is known yet. -/
def InfTy.affinity (sig : Signature) : InfTy → Option Bool
  | .var _ => none
  | .app function _ => InfTy.affinity sig function
  | .con id => some (sig.isAffine id)
  | _ => some false

/-- The version of a db type `Db version`. -/
def InfTy.dbVersion? : InfTy → Option InfTy
  | .app (.con 1) version => some version
  | _ => none

/-- The kind rule for modes (`Ty.ModesOk`) on lambdas whose parameter type is
known by now not to be affine: they borrow it. A lambda that was written to
own it is left for the final check (`Expr.firstModeError`) to report. -/
def PendingLambda.applyKindRule (sig : Signature) (store : MStore) :
    List PendingLambda → MStore
  | [] => store
  | lambda :: rest =>
      let store :=
        if InfTy.affinity sig (store.apply lambda.paramTy) = some false then
          (store.unifyMode lambda.mode .borrow).toOption.getD store
        else store
      PendingLambda.applyKindRule sig store rest

/-! ## Deciding the notes -/

/-- Which db a read of `version` goes through, among the locals (innermost
first, the first numbered `index`). -/
inductive Catcher where
  /-- Local variable `index`, a `Db version`. -/
  | found (index : Nat)
  /-- No local is a `Db version`. -/
  | none
  /-- Not known yet: a local could still turn out to be a `Db version`. -/
  | undecided

/-- The innermost local of type `Db version` (see `Ctx.Catches`); a local
that could still become one makes the answer undecided. -/
def findCatcher (store : MStore) (version : InfTy) : List (Option InfTy) → Nat → Catcher
  | [], _ => .none
  | none :: rest, index => findCatcher store version rest (index + 1)
  | some ty :: rest, index =>
      let ty := store.apply ty
      if ty = Ty.db version then .found index
      else if (store.unify ty (Ty.db version)).toBool then .undecided
      else findCatcher store version rest (index + 1)

/-- The type could still become a `Db`. -/
def InfTy.couldBeDb : InfTy → Bool
  | .var _ | .app (.var _) _ | .app (.con 1) _ => true
  | _ => false

/-- A read that no local db answers is a read of the current function body:
unify its effect with the body's. -/
def PendingCall.ambient (call : PendingCall) (store : MStore) (effect : InfEff) :
    Except InferError MStore :=
  (store.unifyEff effect call.eff).mapError fun cause =>
    match store.applyEff call.eff with
    | .pure => ⟨call.path, .readWithoutDb effect⟩
    | eff => ⟨call.path, .effectMismatch eff effect cause⟩

/-- What passing the argument asks, if its type is known well enough (`none`
if not). Only an affine argument asks for anything:

* a local db variable can be lent, given away, or passed at a mode
  variable, whichever the mode says;
* a db variable from outside the current function body can only be lent, which
  reads it: the mode is `borrow`, and the body reads its version;
* anything else can only be given away: the mode is `own`.

`final`: no more solving will happen, so an argument whose type is still
unknown is not affine (any choice for it would do, and a non-affine one is
allowed). -/
def PendingCall.decideArgument (sig : Signature) (final : Bool) (call : PendingCall)
    (store : MStore) : Except InferError (Option MStore) :=
  let argumentTy := store.apply call.argumentTy
  match InfTy.affinity sig argumentTy with
  | none => pure (if final then some store else none)
  | some false =>
      -- The kind rule (`Ty.ModesOk`): a function borrows what is not affine.
      (some <$> store.unifyMode call.mode .borrow).mapError fun _ =>
        ⟨call.path, .ownNotAffine argumentTy (store.applyMode call.mode)⟩
  | some true =>
      match argumentTy.dbVersion?.filter fun _ => call.lendable, call.argumentVar with
      | some _, some true => pure (some store)
      | some version, some false => do
          let store ← (store.unifyMode call.mode .borrow).mapError fun _ =>
            ⟨call.path, .givesOuter argumentTy⟩
          some <$> call.ambient store (.reads version)
      | _, argumentVar => do
          let store ← (store.unifyMode call.mode .own).mapError fun _ =>
            match store.applyMode call.mode with
            | .rigid _ => ⟨call.path, .cannotPassAtMode argumentTy⟩
            | _ => ⟨call.path, .cannotLend argumentTy⟩
          if argumentVar = some false then throw ⟨call.path, .givesOuter argumentTy⟩
          pure (some store)

/-- Which db the call reads through (`CallEffect`), if that is decided: none
for a pure call; the innermost local db of its version; or the caller's, as a
read of the current function body (which unifies). `final`: report a call that
is still undecided. -/
def PendingCall.decideVia (final : Bool) (call : PendingCall) (store : MStore) :
    Except InferError (Option (Via Nat × MStore)) :=
  let undecided := if final then throw ⟨call.path, .ambiguousRead⟩ else pure none
  match store.applyEff call.effect with
  | .pure => pure (some (.pure, store))
  | .reads version =>
      match findCatcher store version call.locals 0 with
      | .found index => pure (some (.db index, store))
      | .none => do pure (some (.caller, ← call.ambient store (.reads version)))
      | .undecided => undecided
  | .var id =>
      -- With no db among the locals, the call is pure or a read of the
      -- function body; if the body reads nothing, it must be pure.
      if call.locals.any (fun ty => ty.any fun ty => (store.apply ty).couldBeDb) then undecided
      else
        match store.applyEff call.eff with
        | .pure => do
            let store ← (store.unifyEff (.var id) .pure).mapError fun _ =>
              ⟨call.path, .ambiguousRead⟩
            pure (some (.pure, store))
        | _ => undecided
  | effect => do pure (some (.caller, ← call.ambient store effect))

/-- Decide what can be decided about a call. -/
def PendingCall.decide (sig : Signature) (final : Bool) (call : PendingCall)
    (store : MStore) : Except InferError (PendingCall × MStore) := do
  let (call, store) ←
    if call.argumentDecided then pure (call, store)
    else
      match ← call.decideArgument sig final store with
      | some store => pure ({ call with argumentDecided := true }, store)
      | none => pure (call, store)
  if call.via.isSome then pure (call, store)
  else
    match ← call.decideVia final store with
    | some (via, store) => pure ({ call with via := some via }, store)
    | none => pure (call, store)

/-- One round: every call in order. -/
def decideRound (sig : Signature) (final : Bool) :
    List PendingCall → MStore → Except InferError (List PendingCall × MStore)
  | [], store => pure ([], store)
  | call :: rest, store => do
      let (call, store) ← call.decide sig final store
      let (rest, store) ← decideRound sig final rest store
      pure (call :: rest, store)

/-- How many decisions are still to be made (two per call). -/
def undecidedCount (calls : List PendingCall) : Nat :=
  (calls.map fun call => (!call.argumentDecided).toNat + call.via.isNone.toNat).sum

/-- Rounds until a round decides nothing. Each round but the last decides
something, so `undecidedCount calls + 1` is enough `fuel`. -/
def decideRounds (sig : Signature) :
    Nat → List PendingCall → MStore → Except InferError (List PendingCall × MStore)
  | 0, calls, store => pure (calls, store)
  | fuel + 1, calls, store => do
      let (decided, store) ← decideRound sig false calls store
      if undecidedCount decided = undecidedCount calls then pure (decided, store)
      else decideRounds sig fuel decided store

/-- Decide every call as far as the types allow (see `decideRounds`). -/
def decideCalls (sig : Signature) (calls : List PendingCall) (store : MStore) :
    Except InferError (List PendingCall × MStore) :=
  decideRounds sig (undecidedCount calls + 1) calls store

/-- The notes decided for the call at `path`. -/
abbrev Notes := List (List ExprStep × SemMode × Via Nat)

/-- The notes of a decided call: an affine argument is passed as the
function takes it (lent if it borrows it, at a mode variable if it takes it
at one), any other argument is given. -/
def PendingCall.notes (sig : Signature) (store : MStore) (call : PendingCall) :
    List ExprStep × SemMode × Via Nat :=
  let passing : SemMode :=
    if InfTy.affinity sig (store.apply call.argumentTy) = some true then
      match store.applyMode call.mode with
      | .borrow => .borrow
      | .rigid level => .rigid level
      | _ => .own
    else .own
  (call.path, passing, call.via.getD .pure)

/-- Decide every call, at the end of the program: as far as the types allow,
then with the remaining effects `pure`, then finally. The modes that are left
come last: no decision depends on them. -/
def resolveCalls (sig : Signature) (calls : List PendingCall) (store : MStore) :
    Except InferError (MStore × Notes) := do
  let (calls, store) ← decideCalls sig calls store
  let (calls, store) ← decideCalls sig calls store.defaultEffects
  let (calls, store) ← decideRound sig true calls store
  let store := store.defaultModes
  pure (store, calls.map (·.notes sig store))

/-- Change the subexpression at `path` by `f`. -/
def Expr.modifyAt (f : Expr InfTy → Expr InfTy) : List ExprStep → Expr InfTy → Expr InfTy
  | [], expr => f expr
  | .lambdaBody :: path, .lambda param mode body =>
      .lambda param mode (Expr.modifyAt f path body)
  | .appFunction :: path, .app function argument passing via =>
      .app (Expr.modifyAt f path function) argument passing via
  | .appArgument :: path, .app function argument passing via =>
      .app function (Expr.modifyAt f path argument) passing via
  | .letRhs :: path, .letIn ann rhs body => .letIn ann (Expr.modifyAt f path rhs) body
  | .letBody :: path, .letIn ann rhs body => .letIn ann rhs (Expr.modifyAt f path body)
  | .fixBody :: path, .fix self body => .fix self (Expr.modifyAt f path body)
  | .matchScrutinee :: path, .match scrutinee branches =>
      .match (Expr.modifyAt f path scrutinee) branches
  | .matchBranch index :: path, .match scrutinee branches =>
      .match scrutinee (branches.modify index fun (pattern, body) =>
        (pattern, Expr.modifyAt f path body))
  | _, expr => expr

/-- Write the notes of the application at `path`. -/
def Expr.setNotes (passing : SemMode) (via : Via Nat) (path : List ExprStep)
    (expr : Expr InfTy) : Expr InfTy :=
  Expr.modifyAt (fun
    | .app function argument _ _ => .app function argument passing (via.map .var)
    | expr => expr) path expr

/-- Write the mode of the lambda at `path`. -/
def Expr.setLambdaMode (mode : SemMode) (path : List ExprStep) (expr : Expr InfTy) :
    Expr InfTy :=
  Expr.modifyAt (fun
    | .lambda param _ body => .lambda param mode body
    | expr => expr) path expr

/-! ## The algorithm -/

/-- The types of the first `locals` entries of `ctx` (see
`PendingCall.locals`). -/
def localTys (sig : Signature) (ctx : Ctx Nat) (locals : Nat) : List (Option InfTy) :=
  (ctx.take locals).map fun scheme =>
    if sig.HasDb ∧ scheme.depth = 0 then some scheme.body else none

/-- Instantiate a semantic scheme with fresh metavariables at `level`. -/
def MStore.instantiate (store : MStore) (level : Nat) (scheme : Scheme Nat) :
    InfTy × List InfTy × MStore :=
  let (args, store) := store.freshMany level scheme.arity
  let (effects, store) := store.freshEffs level scheme.effects
  let (modes, store) := store.freshModes level scheme.modes
  (scheme.inst args effects modes, args, store)

mutual
/-- Infer a type and an elaboration for `src` at rigid depth `k` in `ctx`, the
first `locals` entries bound in the current function body, which reads
`eff`; extend `store`, or report the first error. -/
def inferAt (sig : Signature) (k : Nat) (ctx : Ctx Nat) (locals : Nat) (eff : InfEff) :
    Source → MStore → Except InferError Inferred
  | .lit literal, store => pure ⟨literal.ty, .lit literal, store, .node literal.ty [], .empty⟩
  | .primOp op, store => do
      let scheme ← (op.scheme sig).getDM
        (throw (.here (match op with | .db _ => .unknownDbOp | _ => .noBool)))
      let (ty, args, store) := store.instantiate k scheme.lift
      pure ⟨ty, .primOp op, store, .node ty [], .instance args⟩
  | .ctor ref, store => do
      let scheme ← (sig.ctorScheme ref).getDM (throw (.here .unknownCtor))
      let (ty, args, store) := store.instantiate k scheme.lift
      pure ⟨ty, .ctor ref, store, .node ty [], .instance args⟩
  | .var index, store => do
      let scheme ← ctx[index]?.getDM (throw (.here .unboundVar))
      let (ty, args, store) := store.instantiate k scheme
      pure ⟨ty, .var index, store, .node ty [], .instance args⟩
  | .versioned _, _ => throw (.here .elaborationOnly)
  | .lambda param written body, store => do
      let (paramTy, store) ← (paramTy k store param).getDM (throw (.here .illScopedAnnotation))
      if ¬ written.WF k then throw (.here .illScopedAnnotation)
      let (bodyEff, store) := store.freshEff k
      let bodyResult ← (inferAt sig k (.mono paramTy :: ctx) 1 bodyEff body store).mapError
        (.under .lambdaBody)
      -- Nothing written (`borrow`): borrow, or a mode variable in scope,
      -- whichever the lambda's use needs. Only an affine parameter can be
      -- taken at a mode variable (`Ty.ModesOk`).
      let (mode, store) : InfMode × MStore :=
        match written with
        | .borrow =>
            if InfTy.affinity sig (bodyResult.store.apply paramTy) = some false then
              (.borrow, bodyResult.store)
            else bodyResult.store.freshMode k
        | written => (written.lift, bodyResult.store)
      let ty := .arrow paramTy mode bodyEff bodyResult.ty
      pure ⟨ty, .lambda (some paramTy) written bodyResult.elaboration, store,
        .node ty [bodyResult.types],
        ⟨[], [], [⟨[], written, mode, paramTy⟩]⟩ ++ bodyResult.pending.under .lambdaBody⟩
  | .app function argument passing via, store => do
      if !(passing matches .own) || !(via matches .pure) then throw (.here .elaborationOnly)
      let functionResult ← (inferAt sig k ctx locals eff function store).mapError
        (.under .appFunction)
      let argumentResult ← (inferAt sig k ctx locals eff argument functionResult.store).mapError
        (.under .appArgument)
      let store := argumentResult.store
      let (argumentVar, lendable) : Option Bool × Bool := match argument with
        | .var index => (some (decide (index < locals)),
            decide sig.HasDb && ctx[index]?.any fun (scheme : Scheme Nat) => scheme.depth == 0)
        | _ => (none, false)
      -- The function's arrow: its own, if its type is known to be one;
      -- otherwise a fresh one.
      let (mode, effect, resultTy, store) :=
        match store.apply functionResult.ty with
        | .arrow _ mode effect resultTy => (mode, effect, resultTy, store)
        | _ =>
            let (effect, store) := store.freshEff k
            let (resultTy, store) := store.fresh k
            let (mode, store) := store.freshMode k
            (mode, effect, resultTy, store)
      let store ← store.unifyAt [] functionResult.ty
        (.arrow argumentResult.ty mode effect resultTy)
      let call : PendingCall :=
        { path := [], mode, effect, argumentTy := argumentResult.ty, argumentVar, lendable,
          locals := localTys sig ctx locals, eff }
      pure ⟨resultTy, .app functionResult.elaboration argumentResult.elaboration .own .pure,
        store, .node resultTy [functionResult.types, argumentResult.types],
        ⟨[call], [], []⟩ ++ functionResult.pending.under .appFunction ++
          argumentResult.pending.under .appArgument⟩
  | .letIn none rhs body, store => do
      let rhsResult ← (inferAt sig k ctx locals eff rhs store).mapError (.under .letRhs)
      let bodyResult ← (inferAt sig k (.mono rhsResult.ty :: ctx) (locals + 1) eff body
        rhsResult.store).mapError (.under .letBody)
      pure ⟨bodyResult.ty,
        .letIn (some ⟨0, 0, 0, rhsResult.ty⟩) rhsResult.elaboration bodyResult.elaboration,
        bodyResult.store, .node bodyResult.ty [rhsResult.types, bodyResult.types],
        rhsResult.pending.under .letRhs ++ bodyResult.pending.under .letBody⟩
  | .letIn (some ann) rhs body, store => do
      -- Check the right-hand side generically, at the fresh rigid levels
      -- `k, ..., inner - 1` (type binders, then effect binders, then mode
      -- binders). The annotation's holes may mention them, so they start at
      -- the inner level.
      let inner := k + ann.arity + ann.effects + ann.modes
      if ¬ ann.body.WF inner then throw (.here .illScopedAnnotation)
      let (annTy, allocated) := store.allocate inner ann.body
      let rhsResult ← (inferAt sig inner ctx locals eff rhs allocated).mapError (.under .letRhs)
      let unified ← rhsResult.store.unifyAt [] rhsResult.ty annTy
      -- What the definition's calls read may fix the annotation's holes.
      let (calls, unified) ← (decideCalls sig rhsResult.pending.calls unified).mapError
        (.under .letRhs)
      let rhsPending : Pending := { rhsResult.pending with calls }
      let unified := PendingLambda.applyKindRule sig unified rhsPending.lambdas
      let completed := unified.apply annTy
      -- A metavariable still at an inner level is not determined by the
      -- definition and its context: it could equally be a binder.
      if ¬ completed.vars.all (unified.levelOf · ≤ k) then
        throw (.here (.ambiguousSignature (unified.ambiguousHoles ann.body store.length k)
          completed (completed.vars.dedup.filter (unified.levelOf · > k))))
      let scheme : Scheme Nat :=
        ⟨ann.arity, ann.effects, ann.modes,
          completed.closeRigids k ann.arity ann.effects ann.modes⟩
      if ¬ scheme.WF k then throw (.here .confusedBinder)
      let bodyResult ← (inferAt sig k (scheme :: ctx) (locals + 1) eff body unified).mapError
        (.under .letBody)
      pure ⟨bodyResult.ty,
        .letIn (some ⟨ann.arity, ann.effects, ann.modes, completed⟩) rhsResult.elaboration
          bodyResult.elaboration,
        bodyResult.store, .node bodyResult.ty [rhsResult.types, bodyResult.types],
        rhsPending.under .letRhs ++ bodyResult.pending.under .letBody⟩
  | .fix self body, store => do
      let (selfTy, store) ← (paramTy k store self).getDM (throw (.here .illScopedAnnotation))
      let bodyResult ← (inferAt sig k (.mono selfTy :: ctx) 1 .pure body store).mapError
        (.under .fixBody)
      let store ← bodyResult.store.unifyAt [] bodyResult.ty selfTy
      pure ⟨selfTy, .fix (some selfTy) bodyResult.elaboration, store,
        .node selfTy [bodyResult.types],
        ⟨[], [⟨[], true, [selfTy]⟩], []⟩ ++ bodyResult.pending.under .fixBody⟩
  | .match scrutinee branches, store => do
      -- The first pattern names the type; every pattern must be one of its
      -- constructors.
      let (first, _) ← branches.head?.getDM (throw (.here .emptyMatch))
      let decl ← (sig.data? first.ctor.type).getDM (throw ⟨[.matchBranch 0], .unknownType⟩)
      if ¬ branches.all (fun branch =>
          branch.1.ctor.type == first.ctor.type &&
            decide (branch.1.ctor.index < decl.ctors.length)) then
        throw ⟨[.matchBranch (branches.findIdx fun branch =>
          !(branch.1.ctor.type == first.ctor.type &&
            decide (branch.1.ctor.index < decl.ctors.length)))],
          .foreignPattern⟩
      -- Every pattern binds one variable per field.
      if ¬ branches.all (fun branch => decl.ctors[branch.1.ctor.index]?.all fun ctor =>
          branch.1.binders == ctor.fields.length) then
        throw ⟨[.matchBranch (branches.findIdx fun branch =>
          !(decl.ctors[branch.1.ctor.index]?.all fun ctor =>
            branch.1.binders == ctor.fields.length))],
          .patternArity⟩
      let scrutineeResult ← (inferAt sig k ctx locals eff scrutinee store).mapError
        (.under .matchScrutinee)
      let (args, store) := scrutineeResult.store.freshMany k decl.params
      let store ← store.unifyAt [.matchScrutinee] scrutineeResult.ty
        (Ty.apps (.con first.ctor.type) args)
      let (resultTy, store) := store.fresh k
      let (((branchesElab, store), branchTypes), branchPending) ←
        inferBranches sig k ctx locals eff decl args resultTy branches store
      pure ⟨resultTy, .match scrutineeResult.elaboration branchesElab, store,
        .node resultTy (scrutineeResult.types :: branchTypes),
        .instance args ++
          scrutineeResult.pending.under .matchScrutinee ++ branchPending⟩

/-- Infer each branch body in turn, with its constructor's fields in the
context (as locals), and unify its type with `resultTy`. The fields are
instantiated at `args` and, for the constructor's own variables, at fresh
rigid levels. Error and pending paths start at the branch. Also returns each
branch's `TypeTree`. -/
def inferBranches (sig : Signature) (k : Nat) (ctx : Ctx Nat) (locals : Nat) (eff : InfEff)
    (decl : DataDecl) (args : List InfTy) (resultTy : InfTy) :
    List (Pattern × Source) → MStore →
      Except InferError (((List (Pattern × Expr InfTy) × MStore) × List TypeTree) × Pending)
  | [], store => pure ((([], store), []), .empty)
  | (pattern, body) :: rest, store => do
      let ctor ← decl.ctors[pattern.ctor.index]?.getDM
        (throw ⟨[.matchBranch 0], .foreignPattern⟩)
      -- The constructor's own variables are the fresh rigid levels
      -- `k, ..., inner - 1`, and the body is inferred at the inner depth.
      -- `resultTy`, `args`, `eff` and the context's metavariables are at
      -- level `k` or below, so unification cannot solve them to a type that
      -- mentions the fresh levels: that is the escape check.
      let inner := k + ctor.existentials
      let fieldTys := ctor.fields.map fun field =>
        field.lift.instantiate (args ++ rigidBlock k ctor.existentials) [] []
      let bodyResult ← (inferAt sig inner ((fieldTys.map .mono).reverse ++ ctx)
        (locals + ctor.fields.length) eff body store).mapError (.under (.matchBranch 0))
      let store ← bodyResult.store.unifyAt [.matchBranch 0] bodyResult.ty resultTy
      let (((restElab, store), restTypes), restPending) ←
        (inferBranches sig k ctx locals eff decl args resultTy rest store).mapError
          InferError.nextBranch
      pure ((((pattern, bodyResult.elaboration) :: restElab, store),
        .node resultTy (fieldTys.map (.node · []) ++ [bodyResult.types]) :: restTypes),
        bodyResult.pending.under (.matchBranch 0) ++ restPending.nextBranch)
end

/-- The first type that must not be affine and is, as an error. -/
def firstAffine (sig : Signature) (store : MStore) : List PendingNonAffine → Option InferError
  | [] => none
  | pending :: rest =>
      match pending.types.find? fun ty => InfTy.affinity sig (store.apply ty) = some true with
      | some ty =>
          let ty := store.apply ty
          some ⟨pending.path, if pending.isFix then .affineFix ty else .affineInstantiation ty⟩
      | none => firstAffine sig store rest

/-- Set every lambda's mode in the elaboration, as solved. A lambda without
`!` that must own its parameter is an error. -/
def setLambdaModes (store : MStore) (elaboration : Expr InfTy) :
    List PendingLambda → Except InferError (Expr InfTy)
  | [] => pure elaboration
  | lambda :: rest => do
      let mode := (store.applyMode lambda.mode).ground.getD .borrow
      if lambda.written = .borrow ∧ mode = .own then
        throw ⟨lambda.path, .unwrittenOwn (store.apply lambda.paramTy)⟩
      setLambdaModes store (elaboration.setLambdaMode mode lambda.path) rest

/-- The first arrow of `ty` that breaks the kind rule for modes
(`Ty.ModesOk`): its argument type and mode. -/
def Ty.firstModeError (sig : Signature) : Ty V → Option (Ty V × Mode V)
  | .arrow domain mode _ codomain =>
      if mode.IsBorrow ∨ domain.Affine sig then
        domain.firstModeError sig <|> codomain.firstModeError sig
      else some (domain, mode)
  | .app function argument => function.firstModeError sig <|> argument.firstModeError sig
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => none

/-- The kind rule for modes as an error at `path`, for the type `ty`. -/
def modeErrorAt (sig : Signature) (path : List ExprStep) (ty : SemTy) : Option InferError :=
  (ty.firstModeError sig).map fun (domain, mode) =>
    ⟨path, .ownNotAffine domain.lift mode.lift⟩

mutual
/-- The first place where the elaboration breaks the kind rule for modes: a
lambda that owns (or takes at a mode variable) a parameter that is not
affine, or a recorded type with such an arrow (`Ty.ModesOk`). -/
def Expr.firstModeError (sig : Signature) : Elab → Option InferError
  | .lit _ | .primOp _ | .ctor _ | .var _ | .versioned _ => none
  | .lambda param mode body =>
      (param.bind fun paramTy =>
        if mode.IsBorrow ∨ paramTy.Affine sig then modeErrorAt sig [] paramTy
        else some (.here (.ownNotAffine paramTy.lift mode.lift))) <|>
        ((body.firstModeError sig).map (.under .lambdaBody))
  | .app function argument _ _ =>
      ((function.firstModeError sig).map (.under .appFunction)) <|>
        ((argument.firstModeError sig).map (.under .appArgument))
  | .letIn ann rhs body =>
      (ann.bind fun ann => modeErrorAt sig [] ann.body) <|>
        ((rhs.firstModeError sig).map (.under .letRhs)) <|>
          ((body.firstModeError sig).map (.under .letBody))
  | .fix self body =>
      (self.bind (modeErrorAt sig [])) <|> ((body.firstModeError sig).map (.under .fixBody))
  | .match scrutinee branches =>
      ((scrutinee.firstModeError sig).map (.under .matchScrutinee)) <|>
        Expr.firstModeErrorBranches sig 0 branches

/-- `Expr.firstModeError` on the branch bodies, the first numbered `index`. -/
def Expr.firstModeErrorBranches (sig : Signature) (index : Nat) :
    List (Pattern × Elab) → Option InferError
  | [] => none
  | (_, body) :: rest =>
      ((body.firstModeError sig).map (.under (.matchBranch index))) <|>
        Expr.firstModeErrorBranches sig (index + 1) rest
end

/-! ## Closed programs -/

/-- An annotation that is not ground, as an error at `path`. -/
def undeterminedAt (path : List ExprStep) : Option InfTy → Option InferError
  | some ty => if ty.ground.isNone then some ⟨path, .undeterminedAnnotation ty⟩ else none
  | none => none

mutual
/-- The first annotation of a resolved elaboration that is not ground, as an
error at its binder. -/
def Expr.firstUndetermined : Expr InfTy → Option InferError
  | .lit _ | .primOp _ | .ctor _ | .var _ | .versioned _ => none
  | .lambda param _ body =>
      undeterminedAt [] param <|> (body.firstUndetermined.map (.under .lambdaBody))
  | .app function argument _ _ =>
      (function.firstUndetermined.map (.under .appFunction)) <|>
        (argument.firstUndetermined.map (.under .appArgument))
  | .letIn ann rhs body =>
      undeterminedAt [] (ann.map (·.body)) <|>
        (rhs.firstUndetermined.map (.under .letRhs)) <|>
          (body.firstUndetermined.map (.under .letBody))
  | .fix self body =>
      undeterminedAt [] self <|> (body.firstUndetermined.map (.under .fixBody))
  | .match scrutinee branches =>
      (scrutinee.firstUndetermined.map (.under .matchScrutinee)) <|>
        Expr.firstUndeterminedBranches 0 branches

/-- `Expr.firstUndetermined` on the branch bodies, the first numbered `index`. -/
def Expr.firstUndeterminedBranches (index : Nat) :
    List (Pattern × Expr InfTy) → Option InferError
  | [] => none
  | (_, body) :: rest =>
      (body.firstUndetermined.map (.under (.matchBranch index))) <|>
        Expr.firstUndeterminedBranches (index + 1) rest
end

/-- The first instantiation, or `fix`, whose type breaks the kind rule for
modes, as an error. -/
def firstInstanceModeError (sig : Signature) (store : MStore) :
    List PendingNonAffine → Option InferError
  | [] => none
  | pending :: rest =>
      match pending.types.findSome? fun ty => (store.apply ty).firstModeError sig with
      | some (domain, mode) => some ⟨pending.path, .ownNotAffine domain mode⟩
      | none => firstInstanceModeError sig store rest

/-- A read with no db for it, where the innermost function body or recursive
definition around it is a recursive definition, says so. -/
def InferError.inRecursion (error : InferError) : InferError :=
  let bodies := error.path.filter fun step => step = .lambdaBody ∨ step = .fixBody
  match error.reason with
  | .readWithoutDb effect =>
      if bodies.getLast? = some .fixBody then ⟨error.path, .readInRecursion effect⟩ else error
  | _ => error

structure InferenceResult where
  elaboration : Elab
  ty : SemTy
  deriving DecidableEq, Repr

/-- Infer `src` at depth `k` with the variables of `ctx`, all of them local,
in a body that reads nothing; also return the type of every node of `src`,
resolved (see `TypeTree`; parts the program leaves undetermined stay
metavariables). It is accepted exactly when its type and every implicit type
of its elaboration are determined, every call's notes are decided, no
type variable is instantiated with an affine type, and only affine arguments
are owned or taken at a mode variable. -/
def inferIn (sig : Signature) (k : Nat) (ctx : Ctx Empty) (src : Source) :
    Except InferError (InferenceResult × TypeTree) := Except.mapError .inRecursion do
  let result ← inferAt sig k (ctx.map Scheme.lift) ctx.length .pure src []
  let (store, notes) ← resolveCalls sig result.pending.calls result.store
  if let some error := firstAffine sig store result.pending.nonAffine then throw error
  if let some error := firstInstanceModeError sig store result.pending.nonAffine then throw error
  let resolved := store.apply result.ty
  let ty ← resolved.ground.getDM (throw (.here (.undeterminedType resolved)))
  let noted := notes.foldl (fun expr (path, passing, via) => expr.setNotes passing via path)
    result.elaboration
  let moded ← setLambdaModes store noted result.pending.lambdas
  let elaboration := store.applyElab moded
  let ground ← (elaboration.traverseAnn Ty.ground).getDM
    -- `firstUndetermined` finds the annotation that `traverseAnn` failed on.
    (throw (elaboration.firstUndetermined.getD (.here (.undeterminedType resolved))))
  if let some error := ground.firstModeError sig then throw error
  pure (⟨ground, ty⟩, result.types.map store.apply)

/-- Infer a closed program, also returning the type of every node (see
`inferIn`). -/
def inferWithTypes (sig : Signature) (src : Source) :
    Except InferError (InferenceResult × TypeTree) :=
  inferIn sig 0 [] src

/-- Infer a closed program (see `inferWithTypes`). -/
def infer (sig : Signature) (src : Source) : Except InferError InferenceResult :=
  (inferWithTypes sig src).map Prod.fst

/-- The context of a whole program: one variable, its db, `db : !Db v0`,
owned, with its version `v0` the rigid level 0. -/
def programCtx : Ctx Empty := [.mono (Ty.db (.rigid 0))]

/-- Infer a program that gets a db: `src` with `var 0` the program's db
(`programCtx`), at depth 1. Its type may mention `v0` (`rigid 0`). -/
def inferProgram (sig : Signature) (src : Source) : Except InferError InferenceResult :=
  (inferIn sig 1 programCtx src).map Prod.fst

end EPL
