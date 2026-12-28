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
* at the end of the program. Then every effect that nothing constrains
  becomes `pure`, and every mode `borrow`; a call that is still undecided
  because of its effect is pure, and any other one is ambiguous
  (`PendingCall.open?`).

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
  /-- Something of type `ty` is owned (or taken at a mode variable) here, or may
  have to be lent, but nothing determines `ty`, so it is not known whether it
  is a db. -/
  | undeterminedOwned (ty : InfTy)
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

/-- Why the types of a `PendingTypes` are checked. -/
inductive PendingKind where
  /-- A scheme's type variables are instantiated with them
  (`Scheme.InstanceIn`): they are not affine and follow the kind rule for
  modes (`Ty.ModesOk`). -/
  | instantiation
  /-- The type of a `fix`: the same. -/
  | fix
  /-- The type of an explicit let: it follows the kind rule for modes. -/
  | annotation
  deriving DecidableEq, Repr

/-- Types to check once they are solved. -/
structure PendingTypes where
  path : List ExprStep
  kind : PendingKind
  types : List InfTy
  deriving Repr

def PendingTypes.under (step : ExprStep) (pending : PendingTypes) : PendingTypes :=
  { pending with path := step :: pending.path }

/-- What is left to decide and to check. The calls and the lambdas are in the
order of their nodes: an application before those inside it, a function before
its argument, and so on (see `Expr.fill`). -/
structure Pending where
  calls : List PendingCall
  types : List PendingTypes
  lambdas : List PendingLambda
  deriving Repr

instance : Append Pending := ⟨fun left right => ⟨left.calls ++ right.calls,
  left.types ++ right.types, left.lambdas ++ right.lambdas⟩⟩

def Pending.empty : Pending := ⟨[], [], []⟩

/-- Instantiating a scheme's type variables with `args`, here. -/
def Pending.instance (args : List InfTy) : Pending := ⟨[], [⟨[], .instantiation, args⟩], []⟩

def Pending.under (step : ExprStep) (pending : Pending) : Pending :=
  ⟨pending.calls.map (.under step), pending.types.map (.under step),
    pending.lambdas.map (.under step)⟩

/-- Renumber the branch of every path, as `InferError.nextBranch`. -/
def Pending.nextBranch (pending : Pending) : Pending :=
  ⟨pending.calls.map fun call => { call with path := nextBranchPath call.path },
    pending.types.map fun types => { types with path := nextBranchPath types.path },
    pending.lambdas.map fun lambda => { lambda with path := nextBranchPath lambda.path }⟩

structure Inferred where
  ty : InfTy
  /-- The elaboration, with every note still `.own`/`.pure`, and every lambda's
  mode the written one (see `Expr.fill`). -/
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
own it is left for the final check (`PendingLambda.problem`) to report. -/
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
* anything else can only be given away: the mode is `own`. -/
def PendingCall.decideArgument (sig : Signature) (call : PendingCall) (store : MStore) :
    Except InferError (Option MStore) :=
  let argumentTy := store.apply call.argumentTy
  match InfTy.affinity sig argumentTy with
  | none => pure none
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
read of the current function body (which unifies). -/
def PendingCall.decideVia (call : PendingCall) (store : MStore) :
    Except InferError (Option (Via Nat × MStore)) :=
  match store.applyEff call.effect with
  | .pure => pure (some (.pure, store))
  | .reads version =>
      match findCatcher store version call.locals 0 with
      | .found index => pure (some (.db index, store))
      | .none => do pure (some (.caller, ← call.ambient store (.reads version)))
      | .undecided => pure none
  | .var id =>
      -- With no db among the locals, the call is pure or a read of the
      -- function body; if the body reads nothing, it must be pure.
      if call.locals.any (fun ty => ty.any fun ty => (store.apply ty).couldBeDb) then pure none
      else
        match store.applyEff call.eff with
        | .pure => do
            let store ← (store.unifyEff (.var id) .pure).mapError fun _ =>
              ⟨call.path, .ambiguousRead⟩
            pure (some (.pure, store))
        | _ => pure none
  | effect => do pure (some (.caller, ← call.ambient store effect))

/-- Decide what can be decided about a call. -/
def PendingCall.decide (sig : Signature) (call : PendingCall) (store : MStore) :
    Except InferError (PendingCall × MStore) := do
  let (call, store) ←
    if call.argumentDecided then pure (call, store)
    else
      match ← call.decideArgument sig store with
      | some store => pure ({ call with argumentDecided := true }, store)
      | none => pure (call, store)
  if call.via.isSome then pure (call, store)
  else
    match ← call.decideVia store with
    | some (via, store) => pure ({ call with via := some via }, store)
    | none => pure (call, store)

/-- One round: every call in order. -/
def decideRound (sig : Signature) :
    List PendingCall → MStore → Except InferError (List PendingCall × MStore)
  | [], store => pure ([], store)
  | call :: rest, store => do
      let (call, store) ← call.decide sig store
      let (rest, store) ← decideRound sig rest store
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
      let (decided, store) ← decideRound sig calls store
      if undecidedCount decided = undecidedCount calls then pure (decided, store)
      else decideRounds sig fuel decided store

/-- Decide every call as far as the types allow (see `decideRounds`). -/
def decideCalls (sig : Signature) (calls : List PendingCall) (store : MStore) :
    Except InferError (List PendingCall × MStore) :=
  decideRounds sig (undecidedCount calls + 1) calls store

/-! ## The notes in the elaboration -/

/-- The notes of an application (see `Expr.app`), the db as its variable. -/
abbrev Note := SemMode × Via Nat

/-- The notes of a call, when no more solving will happen: an affine argument
is passed as the function takes it (lent if it borrows it, at a mode variable
if it takes it at one), any other argument is given. An unsolved mode counts
as `borrow`, and a call that is undecided because of its effect as pure. -/
def PendingCall.note (sig : Signature) (store : MStore) (call : PendingCall) : Note :=
  let passing : SemMode :=
    if InfTy.affinity sig (store.apply call.argumentTy) = some true then
      match store.applyMode call.mode with
      | .borrow | .var _ => .borrow
      | .rigid level => .rigid level
      | _ => .own
    else .own
  (passing, call.via.getD .pure)

/-- Whether something is still open about a call when no more solving will
happen.

* An argument of unknown type is taken not to be affine (any choice for its
  type would do, so one that is not affine does), so the function must be
  able to borrow it.
* If the call's effect is unknown, the call is pure. If it reads, but which db
  it reads through is undecided, that is ambiguous. -/
def PendingCall.open? (sig : Signature) (store : MStore) (call : PendingCall) :
    Option InferErrorReason :=
  let argumentTy := store.apply call.argumentTy
  let argument : Option InferErrorReason :=
    if call.argumentDecided then none
    else
      match InfTy.affinity sig argumentTy, store.applyMode call.mode with
      | none, .borrow | none, .var _ => none
      | _, _ => some (.undeterminedOwned argumentTy)
  let via : Option InferErrorReason :=
    if call.via.isSome then none
    else
      match store.applyEff call.effect with
      | .pure | .var _ => none
      | _ => some .ambiguousRead
  argument <|> via

mutual
/-- The number of applications in the expression. -/
def Expr.callCount : Expr A → Nat
  | .lit _ | .primOp _ | .ctor _ | .var _ | .versioned _ => 0
  | .lambda _ _ body | .fix _ body => body.callCount
  | .app function argument _ _ => function.callCount + argument.callCount + 1
  | .letIn _ rhs body => rhs.callCount + body.callCount
  | .match scrutinee branches => scrutinee.callCount + Expr.callCountBranches branches

/-- `Expr.callCount` of all branch bodies. -/
def Expr.callCountBranches : List (Pattern × Expr A) → Nat
  | [] => 0
  | (_, body) :: rest => body.callCount + Expr.callCountBranches rest
end

mutual
/-- The number of lambdas in the expression. -/
def Expr.lambdaCount : Expr A → Nat
  | .lit _ | .primOp _ | .ctor _ | .var _ | .versioned _ => 0
  | .lambda _ _ body => body.lambdaCount + 1
  | .fix _ body => body.lambdaCount
  | .app function argument _ _ => function.lambdaCount + argument.lambdaCount
  | .letIn _ rhs body => rhs.lambdaCount + body.lambdaCount
  | .match scrutinee branches => scrutinee.lambdaCount + Expr.lambdaCountBranches branches

/-- `Expr.lambdaCount` of all branch bodies. -/
def Expr.lambdaCountBranches : List (Pattern × Expr A) → Nat
  | [] => 0
  | (_, body) :: rest => body.lambdaCount + Expr.lambdaCountBranches rest
end

mutual
/-- Write the notes of the applications and the modes of the lambdas, given in
the order of `Pending`. -/
def Expr.fill : Expr A → List Note → List SemMode → Expr A
  | .lambda param _ body, notes, mode :: modes => .lambda param mode (body.fill notes modes)
  | .app function argument _ _, (passing, via) :: notes, modes =>
      .app (function.fill (notes.take function.callCount) (modes.take function.lambdaCount))
        (argument.fill (notes.drop function.callCount) (modes.drop function.lambdaCount))
        passing (via.map .var)
  | .letIn ann rhs body, notes, modes =>
      .letIn ann (rhs.fill (notes.take rhs.callCount) (modes.take rhs.lambdaCount))
        (body.fill (notes.drop rhs.callCount) (modes.drop rhs.lambdaCount))
  | .fix self body, notes, modes => .fix self (body.fill notes modes)
  | .match scrutinee branches, notes, modes =>
      .match (scrutinee.fill (notes.take scrutinee.callCount) (modes.take scrutinee.lambdaCount))
        (Expr.fillBranches branches (notes.drop scrutinee.callCount)
          (modes.drop scrutinee.lambdaCount))
  | expr, _, _ => expr

/-- `Expr.fill` on the branch bodies, in order. -/
def Expr.fillBranches :
    List (Pattern × Expr A) → List Note → List SemMode → List (Pattern × Expr A)
  | [], _, _ => []
  | (pattern, body) :: rest, notes, modes =>
      (pattern, body.fill (notes.take body.callCount) (modes.take body.lambdaCount)) ::
        Expr.fillBranches rest (notes.drop body.callCount) (modes.drop body.lambdaCount)
end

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
        ⟨[], [⟨[], .annotation, [completed]⟩], []⟩ ++
          rhsPending.under .letRhs ++ bodyResult.pending.under .letBody⟩
  | .fix self body, store => do
      let (selfTy, store) ← (paramTy k store self).getDM (throw (.here .illScopedAnnotation))
      let bodyResult ← (inferAt sig k (.mono selfTy :: ctx) 1 .pure body store).mapError
        (.under .fixBody)
      let store ← bodyResult.store.unifyAt [] bodyResult.ty selfTy
      pure ⟨selfTy, .fix (some selfTy) bodyResult.elaboration, store,
        .node selfTy [bodyResult.types],
        ⟨[], [⟨[], .fix, [selfTy]⟩], []⟩ ++ bodyResult.pending.under .fixBody⟩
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

/-! ## Checks on the solved types -/

/-- What is wrong with a function that takes a `domain` in `mode`, by the kind
rule for modes (`Ty.ModesOk`). An unsolved mode will be `borrow`. -/
def modeProblem (sig : Signature) (domain : InfTy) : InfMode → Option InferErrorReason
  | .borrow | .var _ => none
  | mode =>
      match InfTy.affinity sig domain with
      | some true => none
      | some false => some (.ownNotAffine domain mode)
      | none => some (.undeterminedOwned domain)

/-- The first arrow of a type that breaks the kind rule for modes. -/
def InfTy.modesProblem (sig : Signature) : InfTy → Option InferErrorReason
  | .arrow domain mode _ codomain =>
      modeProblem sig domain mode <|> InfTy.modesProblem sig domain <|>
        InfTy.modesProblem sig codomain
  | .app function argument =>
      InfTy.modesProblem sig function <|> InfTy.modesProblem sig argument
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => none

/-- What is wrong with types that had to be checked once solved. -/
def PendingTypes.problem (sig : Signature) (store : MStore) (pending : PendingTypes) :
    Option InferErrorReason :=
  let types := pending.types.map store.apply
  let affine : Option InferErrorReason :=
    (types.find? fun ty => InfTy.affinity sig ty = some true).bind fun ty =>
      match pending.kind with
      | .instantiation => some (.affineInstantiation ty)
      | .fix => some (.affineFix ty)
      | .annotation => none
  affine <|> types.findSome? (InfTy.modesProblem sig)

/-- What is wrong with a lambda's mode, once solved: a lambda without `!` that
must own its parameter, or one that breaks the kind rule for modes. -/
def PendingLambda.problem (sig : Signature) (store : MStore) (lambda : PendingLambda) :
    Option InferErrorReason :=
  let paramTy := store.apply lambda.paramTy
  let mode := store.applyMode lambda.mode
  if lambda.written = .borrow ∧ mode = .own then some (.unwrittenOwn paramTy)
  else modeProblem sig paramTy mode <|> InfTy.modesProblem sig paramTy

/-- The head of a type, if it is a metavariable: `?f` in `?f Int`. -/
def InfTy.headVar? : InfTy → Option Nat
  | .var id => some id
  | .app function _ => InfTy.headVar? function
  | _ => none

/-- A call whose argument could have been lent if its type were a db's, but
nothing determines the type, nor says that it is not affine. (Not expected
to happen in a program whose recorded types are all determined: a variable's
type is recorded where it is bound, unless a match binds it.) -/
def PendingCall.openArgument? (sig : Signature) (store : MStore) (types : List PendingTypes)
    (call : PendingCall) : Option InferErrorReason :=
  let argumentTy := store.apply call.argumentTy
  let notAffine : List InfTy :=
    (types.filter (·.kind ≠ .annotation)).flatMap fun pending => pending.types.map store.apply
  if call.lendable ∧ InfTy.affinity sig argumentTy = none ∧
      ¬ notAffine.any (fun ty => InfTy.headVar? ty = InfTy.headVar? argumentTy) then
    some (.undeterminedOwned argumentTy)
  else none

/-- The first problem in a list, as an error at its path. -/
def firstProblem (path : α → List ExprStep) (problem : α → Option InferErrorReason)
    (items : List α) : Except InferError Unit :=
  match items.findSome? fun item => (problem item).map (InferError.mk (path item)) with
  | some error => throw error
  | none => pure ()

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
metavariables).

First every call is decided as far as the types allow. Then nothing is solved
any more, and the rest are checks: that nothing is open about any call
(`PendingCall.open?`), that no type variable is instantiated with an affine
type, that only affine arguments are owned or taken at a mode variable, and
that the program's type and every implicit type of its elaboration are
determined. -/
def inferIn (sig : Signature) (k : Nat) (ctx : Ctx Empty) (src : Source) :
    Except InferError (InferenceResult × TypeTree) := Except.mapError .inRecursion do
  let result ← inferAt sig k (ctx.map Scheme.lift) ctx.length .pure src []
  let ⟨_, types, lambdas⟩ := result.pending
  let (calls, store) ← decideCalls sig result.pending.calls result.store
  firstProblem (·.path) (·.open? sig store) calls
  firstProblem (·.path) (·.problem sig store) types
  firstProblem (·.path) (·.problem sig store) lambdas
  let store := store.defaultEffects.defaultModes
  let resolved := store.apply result.ty
  let ty ← resolved.ground.getDM (throw (.here (.undeterminedType resolved)))
  let elaboration := store.applyElab result.elaboration
  let ground ← (elaboration.traverseAnn Ty.ground).getDM
    -- `firstUndetermined` finds the annotation that `traverseAnn` failed on.
    (throw (elaboration.firstUndetermined.getD (.here (.undeterminedType resolved))))
  firstProblem (·.path) (·.openArgument? sig store types) calls
  let modes := lambdas.map fun lambda => (store.applyMode lambda.mode).ground.getD .borrow
  pure (⟨ground.fill (calls.map (·.note sig store)) modes, ty⟩, result.types.map store.apply)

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
