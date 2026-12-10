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
as a `PendingCall`, and `infer` decides them all at the end
(`resolveCalls`): each one as soon as the types make the answer certain,
until nothing more is decided; then every effect that nothing constrains
becomes `pure`, and the rest are decided once more. Deciding a call may
unify (a read that no local db catches is a read of the enclosing function,
so its effect becomes `eff`), so the rounds repeat until nothing changes.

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

/-- `count` fresh unsolved type metavariables at `level`. -/
def MStore.freshMany (store : MStore) (level count : Nat) : List InfTy × MStore :=
  ((List.range count).map fun i => .var (store.length + i),
    store ++ List.replicate count ⟨.type, level, none⟩)

/-- `count` fresh unsolved effect metavariables at `level`. -/
def MStore.freshEffs (store : MStore) (level count : Nat) : List InfEff × MStore :=
  ((List.range count).map fun i => .var (store.length + i),
    store ++ List.replicate count ⟨.effect, level, none⟩)

/-- Resolve a template's holes to fresh metavariables at `level`, one per
distinct name: type holes first, then effect holes. -/
def MStore.allocate (store : MStore) (level : Nat) (template : Template) : InfTy × MStore :=
  let typeNames := template.typeVars.dedup
  let effectNames := template.effectVars.dedup
  let effectBase := store.length + typeNames.length
  (template.bind (fun name => .var (store.length + typeNames.idxOf name))
      (fun name => .var (effectBase + effectNames.idxOf name)),
    store ++ List.replicate typeNames.length ⟨.type, level, none⟩ ++
      List.replicate effectNames.length ⟨.effect, level, none⟩)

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
  /-- This call reads `actual`, with no db for it in the current function
  body, so the function body reads it; but the function body already reads
  `expected`, and a function reads at most one version. -/
  | effectMismatch (expected actual : InfEff) (cause : UnifyError)
  /-- This call's function borrows its argument (no `!`), but the argument is
  affine and not a db variable, so it cannot be lent: a borrowed argument
  must stay usable after the call. -/
  | cannotLend (ty : InfTy)
  /-- Which db this call reads through is not determined: its version is
  unknown, and it could be one of the dbs in scope. -/
  | ambiguousRead
  /-- A type variable (of a polymorphic binding, constructor or operator) is
  instantiated here with an affine type: that would let it be copied. -/
  | affineInstantiation (ty : InfTy)
  /-- An explicit let's definition and context leave these holes of its
  annotation undetermined: each could equally be one of its binders. -/
  | ambiguousSignature (holes : List String)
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
  let typeNames := template.typeVars.dedup
  let effectNames := template.effectVars.dedup
  let effectBase := base + typeNames.length
  let typeHoles := typeNames.filter fun name =>
    (store.apply (.var (base + typeNames.idxOf name))).vars.any (store.levelOf · > k)
  let effectHoles := effectNames.filter fun name =>
    (store.applyEff (.var (effectBase + effectNames.idxOf name))).vars.any (store.levelOf · > k)
  typeHoles ++ effectHoles

/-- The type of a lambda parameter or a `fix` binder: a fresh metavariable,
or the annotation with its holes allocated. -/
def paramTy (k : Nat) (store : MStore) : Option Template → Option (InfTy × MStore)
  | none => some (store.fresh k)
  | some template => if template.WF k then some (store.allocate k template) else none

/-! ## Pending decisions -/

/-- An application whose notes (see `Expr.app`) are decided after the whole
program has been inferred. -/
structure PendingCall where
  /-- From the node that recorded it to the application. -/
  path : List ExprStep
  /-- How the function takes its argument. -/
  mode : Mode
  /-- The function's effect. -/
  effect : InfEff
  /-- The argument's type. -/
  argumentTy : InfTy
  /-- The argument, if it is a variable: its index, and whether it is local
  (bound in the current function body). -/
  argumentVar : Option (Nat × Bool)
  /-- The types of the variables bound in the current function body,
  innermost first (`none` for a polymorphic one, which is never a db). -/
  locals : List (Option InfTy)
  /-- What the current function body reads. -/
  eff : InfEff
  deriving Repr

/-- The same call, seen from the parent of the node that recorded it. -/
def PendingCall.under (step : ExprStep) (call : PendingCall) : PendingCall :=
  { call with path := step :: call.path }

/-- An instantiation of a scheme's type variables, checked after solving: none
may be affine (`Scheme.InstanceIn`). -/
structure PendingInstance where
  path : List ExprStep
  args : List InfTy
  deriving Repr

def PendingInstance.under (step : ExprStep) (inst : PendingInstance) : PendingInstance :=
  { inst with path := step :: inst.path }

/-- What is left to check once the whole program has been inferred. -/
structure Pending where
  calls : List PendingCall
  instances : List PendingInstance
  deriving Repr

instance : Append Pending := ⟨fun left right => ⟨left.calls ++ right.calls,
  left.instances ++ right.instances⟩⟩

def Pending.empty : Pending := ⟨[], []⟩

def Pending.under (step : ExprStep) (pending : Pending) : Pending :=
  ⟨pending.calls.map (.under step), pending.instances.map (.under step)⟩

/-- Renumber the branch of every path, as `InferError.nextBranch`. -/
def Pending.nextBranch (pending : Pending) : Pending :=
  ⟨pending.calls.map fun call => { call with path := nextBranchPath call.path },
    pending.instances.map fun inst => { inst with path := nextBranchPath inst.path }⟩

structure Inferred where
  ty : InfTy
  /-- The elaboration, with every note still `false`/`none`. -/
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

/-- The mode of an arrow that inference makes up for a function whose type
is not known yet, from its argument as far as it is known: a db variable is
lent; any other affine argument is given, so it must be owned; anything else
is borrowed, the default. -/
def inventMode (sig : Signature) (argumentTy : InfTy) (isVar : Bool) : Mode :=
  match InfTy.affinity sig argumentTy with
  | some true => if isVar ∧ argumentTy.dbVersion?.isSome then .borrow else .own
  | _ => .borrow

/-! ## The algorithm -/

/-- The types of the first `locals` entries of `ctx` (see
`PendingCall.locals`). -/
def localTys (ctx : Ctx Nat) (locals : Nat) : List (Option InfTy) :=
  (ctx.take locals).map fun scheme =>
    if scheme.arity = 0 ∧ scheme.effects = 0 then some scheme.body else none

/-- Instantiate a semantic scheme with fresh metavariables at `level`. -/
def MStore.instantiate (store : MStore) (level : Nat) (scheme : Scheme Nat) :
    InfTy × List InfTy × MStore :=
  let (args, store) := store.freshMany level scheme.arity
  let (effects, store) := store.freshEffs level scheme.effects
  (scheme.inst args effects, args, store)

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
      pure ⟨ty, .primOp op, store, .node ty [], ⟨[], [⟨[], args⟩]⟩⟩
  | .ctor ref, store => do
      let scheme ← (sig.ctorScheme ref).getDM (throw (.here .unknownCtor))
      let (ty, args, store) := store.instantiate k scheme.lift
      pure ⟨ty, .ctor ref, store, .node ty [], ⟨[], [⟨[], args⟩]⟩⟩
  | .var index, store => do
      let scheme ← ctx[index]?.getDM (throw (.here .unboundVar))
      let (ty, args, store) := store.instantiate k scheme
      pure ⟨ty, .var index, store, .node ty [], ⟨[], [⟨[], args⟩]⟩⟩
  | .versioned _, _ => throw (.here .elaborationOnly)
  | .lambda param mode body, store => do
      let (paramTy, store) ← (paramTy k store param).getDM (throw (.here .illScopedAnnotation))
      let (bodyEff, store) := store.freshEff k
      let bodyResult ← (inferAt sig k (.mono paramTy :: ctx) 1 bodyEff body store).mapError
        (.under .lambdaBody)
      let ty := .arrow paramTy mode bodyEff bodyResult.ty
      pure ⟨ty, .lambda (some paramTy) mode bodyResult.elaboration, bodyResult.store,
        .node ty [bodyResult.types], bodyResult.pending.under .lambdaBody⟩
  | .app function argument lent via, store => do
      if lent || via.isSome then throw (.here .elaborationOnly)
      let functionResult ← (inferAt sig k ctx locals eff function store).mapError
        (.under .appFunction)
      let argumentResult ← (inferAt sig k ctx locals eff argument functionResult.store).mapError
        (.under .appArgument)
      let store := argumentResult.store
      let argumentVar := match argument with
        | .var index => some (index, decide (index < locals))
        | _ => none
      -- The function's arrow: its own, if its type is known to be one;
      -- otherwise one made up, with a mode from the argument.
      let (mode, effect, resultTy, store) :=
        match store.apply functionResult.ty with
        | .arrow _ mode effect resultTy => (mode, effect, resultTy, store)
        | _ =>
            let (effect, store) := store.freshEff k
            let (resultTy, store) := store.fresh k
            (inventMode sig (store.apply argumentResult.ty) argumentVar.isSome, effect,
              resultTy, store)
      let store ← store.unifyAt [] functionResult.ty
        (.arrow argumentResult.ty mode effect resultTy)
      let call : PendingCall :=
        ⟨[], mode, effect, argumentResult.ty, argumentVar, localTys ctx locals, eff⟩
      pure ⟨resultTy, .app functionResult.elaboration argumentResult.elaboration false none,
        store, .node resultTy [functionResult.types, argumentResult.types],
        ⟨[call], []⟩ ++ functionResult.pending.under .appFunction ++
          argumentResult.pending.under .appArgument⟩
  | .letIn none rhs body, store => do
      let rhsResult ← (inferAt sig k ctx locals eff rhs store).mapError (.under .letRhs)
      let bodyResult ← (inferAt sig k (.mono rhsResult.ty :: ctx) (locals + 1) eff body
        rhsResult.store).mapError (.under .letBody)
      pure ⟨bodyResult.ty,
        .letIn (some ⟨0, 0, rhsResult.ty⟩) rhsResult.elaboration bodyResult.elaboration,
        bodyResult.store, .node bodyResult.ty [rhsResult.types, bodyResult.types],
        rhsResult.pending.under .letRhs ++ bodyResult.pending.under .letBody⟩
  | .letIn (some ann) rhs body, store => do
      -- Check the right-hand side generically, at the fresh rigid levels
      -- `k, ..., inner - 1` (type binders, then effect binders). The
      -- annotation's holes may mention them, so they start at the inner level.
      let inner := k + ann.arity + ann.effects
      if ¬ ann.body.WF inner then throw (.here .illScopedAnnotation)
      let (annTy, allocated) := store.allocate inner ann.body
      let rhsResult ← (inferAt sig inner ctx locals eff rhs allocated).mapError (.under .letRhs)
      let unified ← rhsResult.store.unifyAt [] rhsResult.ty annTy
      let completed := unified.apply annTy
      -- A metavariable still at an inner level is not determined by the
      -- definition and its context: it could equally be a binder.
      if ¬ completed.vars.all (unified.levelOf · ≤ k) then
        throw (.here (.ambiguousSignature (unified.ambiguousHoles ann.body store.length k)))
      let scheme : Scheme Nat :=
        ⟨ann.arity, ann.effects, completed.closeRigids k ann.arity ann.effects⟩
      let bodyResult ← (inferAt sig k (scheme :: ctx) (locals + 1) eff body unified).mapError
        (.under .letBody)
      pure ⟨bodyResult.ty,
        .letIn (some ⟨ann.arity, ann.effects, completed⟩) rhsResult.elaboration
          bodyResult.elaboration,
        bodyResult.store, .node bodyResult.ty [rhsResult.types, bodyResult.types],
        rhsResult.pending.under .letRhs ++ bodyResult.pending.under .letBody⟩
  | .fix self body, store => do
      let (selfTy, store) ← (paramTy k store self).getDM (throw (.here .illScopedAnnotation))
      let bodyResult ← (inferAt sig k (.mono selfTy :: ctx) (locals + 1) eff body store).mapError
        (.under .fixBody)
      let store ← bodyResult.store.unifyAt [] bodyResult.ty selfTy
      pure ⟨selfTy, .fix (some selfTy) bodyResult.elaboration, store,
        .node selfTy [bodyResult.types], bodyResult.pending.under .fixBody⟩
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
        ⟨[], args.map fun arg => ⟨[], [arg]⟩⟩ ++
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
        field.lift.instantiate (args ++ rigidBlock k ctor.existentials) []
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

/-- Whether the argument is lent, if that is decided; lending a db from
outside the current function body reads it, so it unifies. `final`: no more
solving will happen, so an argument whose type is still unknown is not
affine (any choice for it would do, and a non-affine one is allowed). -/
def PendingCall.decideLent (sig : Signature) (final : Bool) (call : PendingCall)
    (store : MStore) : Except InferError (Option (Bool × MStore)) :=
  if call.mode = .own then pure (some (false, store))
  else
    let argumentTy := store.apply call.argumentTy
    match InfTy.affinity sig argumentTy, final with
    | none, false => pure none
    | none, true | some false, _ => pure (some (false, store))
    | some true, _ =>
        match argumentTy.dbVersion?, call.argumentVar with
        | some _, some (_, true) => pure (some (true, store))
        | some version, some (_, false) => do
            let store ← call.ambient store (.reads version)
            pure (some (true, store))
        | _, _ => throw ⟨call.path, .cannotLend argumentTy⟩

/-- Which db the call reads through (`CallEffect`), if that is decided: none
for a pure call; the innermost local db of its version; or none, as a read
of the current function body (which unifies). `final`: report a call that is
still undecided. -/
def PendingCall.decideVia (final : Bool) (call : PendingCall) (store : MStore) :
    Except InferError (Option (Option Nat × MStore)) :=
  match store.applyEff call.effect with
  | .pure => pure (some (none, store))
  | .reads version =>
      match findCatcher store version call.locals 0 with
      | .found index => pure (some (some index, store))
      | .none => do pure (some (none, ← call.ambient store (.reads version)))
      | .undecided => if final then throw ⟨call.path, .ambiguousRead⟩ else pure none
  | .var id =>
      -- With no db among the locals, the call is pure or a read of the
      -- function body; if the body reads nothing, it must be pure.
      if call.locals.any (fun ty => ty.any fun ty => (store.apply ty).couldBeDb) then
        if final then throw ⟨call.path, .ambiguousRead⟩ else pure none
      else
        match store.applyEff call.eff with
        | .pure => do
            let store ← (store.unifyEff (.var id) .pure).mapError fun _ =>
              ⟨call.path, .ambiguousRead⟩
            pure (some (none, store))
        | _ => if final then throw ⟨call.path, .ambiguousRead⟩ else pure none
  | effect => do pure (some (none, ← call.ambient store effect))

/-- Decide both notes of a call, or neither. -/
def PendingCall.decide (sig : Signature) (final : Bool) (call : PendingCall)
    (store : MStore) : Except InferError (Option ((Bool × Option Nat) × MStore)) := do
  match ← call.decideLent sig final store with
  | none => pure none
  | some (lent, lentStore) =>
      match ← call.decideVia final lentStore with
      | none => pure none
      | some (via, store) => pure (some ((lent, via), store))

/-- The notes decided for the call at `path`. -/
abbrev Notes := List (List ExprStep × Bool × Option Nat)

/-- One round: decide every call that can be, in order. Returns the store,
the new notes and the calls still undecided. -/
def decideRound (sig : Signature) (final : Bool) :
    List PendingCall → MStore → Except InferError (MStore × Notes × List PendingCall)
  | [], store => pure (store, [], [])
  | call :: rest, store => do
      match ← call.decide sig final store with
      | some ((lent, via), store) =>
          let (store, notes, undecided) ← decideRound sig final rest store
          pure (store, (call.path, lent, via) :: notes, undecided)
      | none =>
          let (store, notes, undecided) ← decideRound sig final rest store
          pure (store, notes, call :: undecided)

/-- Rounds until every call is decided or a round decides nothing (at most
one round per call, since each round but the last decides one). -/
def decideRounds (sig : Signature) (final : Bool) :
    Nat → List PendingCall → MStore → Except InferError (MStore × Notes × List PendingCall)
  | 0, calls, store => pure (store, [], calls)
  | fuel + 1, calls, store => do
      let (store, notes, undecided) ← decideRound sig final calls store
      if notes.isEmpty || undecided.isEmpty then pure (store, notes, undecided)
      else
        let (store, more, undecided) ← decideRounds sig final fuel undecided store
        pure (store, notes ++ more, undecided)

/-- Decide every call: as far as the types allow, then with the remaining
effects defaulted to `pure`, then finally. -/
def resolveCalls (sig : Signature) (calls : List PendingCall) (store : MStore) :
    Except InferError (MStore × Notes) := do
  let (store, notes, undecided) ← decideRounds sig false (calls.length + 1) calls store
  let store := store.defaultEffects
  let (store, more, undecided) ← decideRounds sig false (undecided.length + 1) undecided store
  let (store, last, _) ← decideRound sig true undecided store
  pure (store, notes ++ more ++ last)

/-- Write the notes of the application at `path`. -/
def Expr.setNotes (lent : Bool) (via : Option Nat) : List ExprStep → Expr InfTy → Expr InfTy
  | [], .app function argument _ _ => .app function argument lent (via.map .var)
  | .lambdaBody :: path, .lambda param mode body =>
      .lambda param mode (Expr.setNotes lent via path body)
  | .appFunction :: path, .app function argument lent' via' =>
      .app (Expr.setNotes lent via path function) argument lent' via'
  | .appArgument :: path, .app function argument lent' via' =>
      .app function (Expr.setNotes lent via path argument) lent' via'
  | .letRhs :: path, .letIn ann rhs body => .letIn ann (Expr.setNotes lent via path rhs) body
  | .letBody :: path, .letIn ann rhs body => .letIn ann rhs (Expr.setNotes lent via path body)
  | .fixBody :: path, .fix self body => .fix self (Expr.setNotes lent via path body)
  | .matchScrutinee :: path, .match scrutinee branches =>
      .match (Expr.setNotes lent via path scrutinee) branches
  | .matchBranch index :: path, .match scrutinee branches =>
      .match scrutinee (branches.modify index fun (pattern, body) =>
        (pattern, Expr.setNotes lent via path body))
  | _, expr => expr

/-- The first instantiation with an affine type, as an error. -/
def firstAffineInstance (sig : Signature) (store : MStore) :
    List PendingInstance → Option InferError
  | [] => none
  | inst :: rest =>
      match inst.args.find? fun arg => InfTy.affinity sig (store.apply arg) = some true with
      | some arg => some ⟨inst.path, .affineInstantiation (store.apply arg)⟩
      | none => firstAffineInstance sig store rest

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

structure InferenceResult where
  elaboration : Elab
  ty : SemTy
  deriving DecidableEq, Repr

/-- Infer `src` at depth `k` with the variables of `ctx`, all of them local,
in a body that reads nothing; also return the type of every node of `src`,
resolved (see `TypeTree`; parts the program leaves undetermined stay
metavariables). It is accepted exactly when its type and every implicit type
of its elaboration are determined, every call's notes are decided, and no
type variable is instantiated with an affine type. -/
def inferIn (sig : Signature) (k : Nat) (ctx : Ctx Empty) (src : Source) :
    Except InferError (InferenceResult × TypeTree) := do
  let result ← inferAt sig k (ctx.map Scheme.lift) ctx.length .pure src []
  let (store, notes) ← resolveCalls sig result.pending.calls result.store
  if let some error := firstAffineInstance sig store result.pending.instances then throw error
  let resolved := store.apply result.ty
  let ty ← resolved.ground.getDM (throw (.here (.undeterminedType resolved)))
  let noted := notes.foldl (fun expr (path, lent, via) => expr.setNotes lent via path)
    result.elaboration
  let elaboration := store.applyElab noted
  let ground ← (elaboration.traverseAnn Ty.ground).getDM
    -- `firstUndetermined` finds the annotation that `traverseAnn` failed on.
    (throw (elaboration.firstUndetermined.getD (.here (.undeterminedType resolved))))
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
