import EPL.Syntax

/-!
# The metavariable store and unification

Inference keeps one dense table of metavariables, `MStore`: entry `i` holds
`?i`'s *sort* (a type, an effect or a mode), its *level* and, once solved, its
solution. A metavariable at level `L` may only be solved to a type (or
effect) whose rigid variables are below `L`; binding it lowers the
metavariables of the solution to `L` (Rémy-style levels, as in OCaml). This
is the whole rigid-escape check.

Type metavariables occur as `Ty.var`, effect metavariables as `Eff.var` and
mode metavariables as `Mode.var`; inference only ever puts a metavariable's
number in the place its sort says. A mode metavariable's level bounds the
mode variables (rigid levels) it may be solved to, as for types.

Solutions are kept normalized (they mention only unsolved metavariables), so
resolving a type is one lookup per metavariable.

Unification is Robinson's algorithm with the store as its solved form. It
recurses structurally, so `decide` can evaluate it, with fuel that is proved
sufficient (`unifyPhase_ne_outOfFuel`, `unifyPhase_bound_unsolved_lt`): a
phase runs until its first binding, shrinking `Constraints.size` at every
other step; each binding solves one more metavariable. The fuel is internal:
`MStore.unify` takes none.
-/

namespace EPL

/-! ## Variables by sort -/

mutual
/-- The type metavariables (or holes) of a type, in order, with repetition. -/
def Ty.typeVars : Ty V → List V
  | .prim _ | .con _ | .bvar _ | .rigid _ => []
  | .arrow domain _ effect codomain => domain.typeVars ++ effect.typeVars ++ codomain.typeVars
  | .app function argument => function.typeVars ++ argument.typeVars
  | .var v => [v]

/-- The type metavariables of an effect (in the version it reads). -/
def Eff.typeVars : Eff V → List V
  | .pure | .bvar _ | .rigid _ | .var _ => []
  | .reads version => version.typeVars
end

mutual
/-- The effect metavariables (or holes) of a type, in order, with
repetition. -/
def Ty.effectVars : Ty V → List V
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => []
  | .arrow domain _ effect codomain =>
      domain.effectVars ++ effect.effectVars ++ codomain.effectVars
  | .app function argument => function.effectVars ++ argument.effectVars

/-- The effect metavariables of an effect. -/
def Eff.effectVars : Eff V → List V
  | .pure | .bvar _ | .rigid _ => []
  | .reads version => version.effectVars
  | .var v => [v]
end

mutual
/-- The mode metavariables (or holes) of a type, in order, with
repetition. -/
def Ty.modeVars : Ty V → List V
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => []
  | .arrow domain mode effect codomain =>
      domain.modeVars ++ mode.vars ++ effect.modeVars ++ codomain.modeVars
  | .app function argument => function.modeVars ++ argument.modeVars

/-- The mode metavariables of an effect (in the version it reads). -/
def Eff.modeVars : Eff V → List V
  | .pure | .bvar _ | .rigid _ | .var _ => []
  | .reads version => version.modeVars
end

/-! ## The store -/

/-- What a metavariable stands for. -/
inductive MSort where
  | type
  | effect
  | mode
  deriving DecidableEq, Repr

/-- A solution: a type for a type metavariable, an effect for an effect
metavariable, a mode for a mode metavariable. -/
inductive MSolution where
  | type (ty : InfTy)
  | effect (effect : InfEff)
  | mode (mode : InfMode)
  deriving DecidableEq, Repr

structure MEntry where
  sort : MSort
  level : Nat
  solution : Option MSolution
  deriving DecidableEq, Repr

/-- Entry `i` is metavariable `?i`. -/
abbrev MStore := List MEntry

/-- `?id`'s solution, if it is a solved type metavariable. -/
def MStore.lookup (store : MStore) (id : Nat) : Option InfTy :=
  match (store[id]?).bind (·.solution) with
  | some (.type ty) => some ty
  | _ => none

/-- `?id`'s solution, if it is a solved effect metavariable. -/
def MStore.lookupEff (store : MStore) (id : Nat) : Option InfEff :=
  match (store[id]?).bind (·.solution) with
  | some (.effect e) => some e
  | _ => none

/-- `?id`'s solution, if it is a solved mode metavariable. -/
def MStore.lookupMode (store : MStore) (id : Nat) : Option InfMode :=
  match (store[id]?).bind (·.solution) with
  | some (.mode m) => some m
  | _ => none

/-- `?id`'s level (0 if unallocated). -/
def MStore.levelOf (store : MStore) (id : Nat) : Nat :=
  ((store[id]?).map (·.level)).getD 0

/-- The substitution that resolves every solved metavariable. -/
def MStore.subst (store : MStore) : Ty.Subst Nat Nat :=
  .ofVars (fun id => (store.lookup id).getD (.var id))
    (fun id => (store.lookupEff id).getD (.var id))
    (fun id => (store.lookupMode id).getD (.var id))

/-- Resolve every solved metavariable. -/
def MStore.apply (store : MStore) (ty : InfTy) : InfTy :=
  ty.subst store.subst

/-- Resolve every solved metavariable of an effect. -/
def MStore.applyEff (store : MStore) (effect : InfEff) : InfEff :=
  effect.subst store.subst

/-- Resolve a solved mode metavariable. -/
def MStore.applyMode (store : MStore) (mode : InfMode) : InfMode :=
  mode.subst store.subst

def MStore.unsolved (store : MStore) : Nat :=
  store.countP (·.solution.isNone)

/-- The substitution that replaces type metavariable `?target` by
`replacement`. -/
def substVarSubst (target : Nat) (replacement : InfTy) : Ty.Subst Nat Nat :=
  .ofVars (fun id => if id = target then replacement else .var id) .var .var

/-- The substitution that replaces effect metavariable `?target` by
`replacement`. -/
def substEffVarSubst (target : Nat) (replacement : InfEff) : Ty.Subst Nat Nat :=
  .ofVars .var (fun id => if id = target then replacement else .var id) .var

/-- The substitution that replaces mode metavariable `?target` by
`replacement`. -/
def substModeVarSubst (target : Nat) (replacement : InfMode) : Ty.Subst Nat Nat :=
  .ofVars .var .var (fun id => if id = target then replacement else .var id)

/-- Replace type metavariable `?target` by `replacement`. -/
def Ty.substVar (ty : InfTy) (target : Nat) (replacement : InfTy) : InfTy :=
  ty.subst (substVarSubst target replacement)

/-- Replace effect metavariable `?target` by `replacement`. -/
def Ty.substEffVar (ty : InfTy) (target : Nat) (replacement : InfEff) : InfTy :=
  ty.subst (substEffVarSubst target replacement)

/-- `MSolution.subst`: substitute in a solution. -/
def MSolution.subst (σ : Ty.Subst Nat Nat) : MSolution → MSolution
  | .type ty => .type (ty.subst σ)
  | .effect e => .effect (e.subst σ)
  | .mode m => .mode (m.subst σ)

/-- `?id` may be bound to `ty`: an allocated, unsolved type metavariable, not
occurring in `ty`, and `ty`'s rigid variables are visible at `?id`'s level. -/
def MStore.canBind (store : MStore) (id : Nat) (ty : InfTy) : Bool :=
  match store[id]? with
  | some entry =>
      entry.sort == .type && entry.solution.isNone && !(ty.vars.contains id) &&
        decide (ty.WF entry.level)
  | none => false

/-- `?id` may be bound to `effect`: an allocated, unsolved effect
metavariable, not occurring in `effect`, whose rigid variables are visible at
`?id`'s level. -/
def MStore.canBindEff (store : MStore) (id : Nat) (effect : InfEff) : Bool :=
  match store[id]? with
  | some entry =>
      entry.sort == .effect && entry.solution.isNone && !(effect.vars.contains id) &&
        decide (effect.WF entry.level)
  | none => false

/-- `?id` may be bound to `mode`: an allocated, unsolved mode metavariable,
other than `mode` itself, and `mode`'s rigid level (if it is a mode
variable) is visible at `?id`'s level. -/
def MStore.canBindMode (store : MStore) (id : Nat) (mode : InfMode) : Bool :=
  match store[id]? with
  | some entry =>
      entry.sort == .mode && entry.solution.isNone && !(mode.vars.contains id) &&
        decide (mode.WF entry.level)
  | none => false

/-- Record `?id := solution` (with `σ` the substitution that replaces `?id` by
it, and `vars` its metavariables), eliminate `?id` from every other solution,
and lower each metavariable of the solution to `?id`'s level. -/
def MStore.solveWith (store : MStore) (id : Nat) (solution : MSolution)
    (σ : Ty.Subst Nat Nat) (vars : List Nat) : MStore :=
  let level := store.levelOf id
  store.mapIdx fun index entry =>
    if index = id then { entry with solution := some solution }
    else
      { entry with
        level := if index ∈ vars then min entry.level level else entry.level
        solution := entry.solution.map (·.subst σ) }

/-- Record `?id := ty` (see `MStore.solveWith`). -/
def MStore.solve (store : MStore) (id : Nat) (ty : InfTy) : MStore :=
  store.solveWith id (.type ty) (substVarSubst id ty) ty.vars

/-- Record `?id := effect` (see `MStore.solveWith`). -/
def MStore.solveEff (store : MStore) (id : Nat) (effect : InfEff) : MStore :=
  store.solveWith id (.effect effect) (substEffVarSubst id effect) effect.vars

/-- Record `?id := mode` (see `MStore.solveWith`). -/
def MStore.solveMode (store : MStore) (id : Nat) (mode : InfMode) : MStore :=
  store.solveWith id (.mode mode) (substModeVarSubst id mode) mode.vars

/-! ## Unification -/

/-- Why two types do not unify. -/
inductive UnifyError where
  /-- Two types with different outermost forms, e.g. `Int` and `?a -> ?b`:
  the innermost such pair found. -/
  | clash (left right : InfTy)
  /-- Two effects with different outermost forms, e.g. `pure` and `reads v`. -/
  | effectClash (left right : InfEff)
  /-- Two functions take their arguments in different modes: one borrows and
  the other owns, or one of them takes it at a mode variable. -/
  | modeClash (left right : InfMode)
  /-- `mode` is a mode variable not in scope at `?id`'s level. -/
  | modeEscape (id : Nat) (mode : InfMode)
  /-- `?id` occurs in `ty`: solving it would make an infinite type. -/
  | occurs (id : Nat) (ty : InfTy)
  /-- `?id` occurs in `effect`. -/
  | effectOccurs (id : Nat) (effect : InfEff)
  /-- `ty` mentions a type variable not in scope at `?id`'s level. -/
  | escape (id : Nat) (ty : InfTy)
  /-- `effect` mentions a variable not in scope at `?id`'s level. -/
  | effectEscape (id : Nat) (effect : InfEff)
  /-- Unreachable: unification always has enough fuel
  (`MStore.unify_complete`). -/
  | outOfFuel
  deriving DecidableEq, Repr

/-- Why `?id` cannot be bound to `ty`, given that `MStore.canBind` refused. -/
def MStore.bindError (id : Nat) (ty : InfTy) : UnifyError :=
  if ty.vars.contains id then .occurs id ty else .escape id ty

/-- Why `?id` cannot be bound to `effect`, given that `MStore.canBindEff`
refused. -/
def MStore.bindEffError (id : Nat) (effect : InfEff) : UnifyError :=
  if effect.vars.contains id then .effectOccurs id effect else .effectEscape id effect

/-- An equation to solve: two types, two effects or two modes. -/
inductive Constraint where
  | type (left right : InfTy)
  | effect (left right : InfEff)
  | mode (left right : InfMode)
  deriving DecidableEq, Repr

/-- Substitute in both sides. -/
def Constraint.subst (σ : Ty.Subst Nat Nat) : Constraint → Constraint
  | .type left right => .type (left.subst σ) (right.subst σ)
  | .effect left right => .effect (left.subst σ) (right.subst σ)
  | .mode left right => .mode (left.subst σ) (right.subst σ)

def Constraint.size : Constraint → Nat
  | .type left right => left.size + right.size
  | .effect left right => left.size + right.size
  | .mode _ _ => 2

def Constraints.size (constraints : List Constraint) : Nat :=
  (constraints.map Constraint.size).sum

inductive UnifyPhase where
  /-- Every constraint was discharged without a new binding. -/
  | finished (store : MStore)
  /-- One metavariable was bound; these constraints remain. -/
  | bound (store : MStore) (rest : List Constraint)
  | failed (error : UnifyError)
  | outOfFuel

/-- Simplify resolved constraints until one binds an unsolved metavariable. -/
def unifyPhase (store : MStore) : Nat → List Constraint → UnifyPhase
  | _, [] => .finished store
  | 0, _ :: _ => .outOfFuel
  | fuel + 1, .type left right :: rest =>
      if left = right then unifyPhase store fuel rest
      else
        match left, right with
        | .var id, ty | ty, .var id =>
            if store.canBind id ty then
              .bound (store.solve id ty) (rest.map (·.subst (substVarSubst id ty)))
            else .failed (MStore.bindError id ty)
        | .arrow leftDomain leftMode leftEffect leftCodomain,
          .arrow rightDomain rightMode rightEffect rightCodomain =>
            unifyPhase store fuel
              (.type leftDomain rightDomain :: .mode leftMode rightMode ::
                .effect leftEffect rightEffect :: .type leftCodomain rightCodomain :: rest)
        | .app leftFunction leftArgument, .app rightFunction rightArgument =>
            unifyPhase store fuel
              (.type leftFunction rightFunction :: .type leftArgument rightArgument :: rest)
        | _, _ => .failed (.clash left right)
  | fuel + 1, .effect left right :: rest =>
      if left = right then unifyPhase store fuel rest
      else
        match left, right with
        | .var id, effect | effect, .var id =>
            if store.canBindEff id effect then
              .bound (store.solveEff id effect) (rest.map (·.subst (substEffVarSubst id effect)))
            else .failed (MStore.bindEffError id effect)
        | .reads leftVersion, .reads rightVersion =>
            unifyPhase store fuel (.type leftVersion rightVersion :: rest)
        | _, _ => .failed (.effectClash left right)
  | fuel + 1, .mode left right :: rest =>
      if left = right then unifyPhase store fuel rest
      else
        match left, right with
        | .var id, mode | mode, .var id =>
            if store.canBindMode id mode then
              .bound (store.solveMode id mode)
                (rest.map (·.subst (substModeVarSubst id mode)))
            else if mode.WF (store.levelOf id) then .failed (.modeClash left right)
            else .failed (.modeEscape id mode)
        | _, _ => .failed (.modeClash left right)

def unifyLoop : Nat → MStore → List Constraint → Except UnifyError MStore
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, store, constraints =>
      match unifyPhase store (Constraints.size constraints) constraints with
      | .finished store => .ok store
      | .bound store rest => unifyLoop fuel store rest
      | .failed error => .error error
      | .outOfFuel => .error .outOfFuel

/-- Extend the store so that `left` and `right` resolve to the same type, or
say why they cannot. -/
def MStore.unify (store : MStore) (left right : InfTy) : Except UnifyError MStore :=
  unifyLoop (store.unsolved + 1) store [.type (store.apply left) (store.apply right)]

/-- Extend the store so that `left` and `right` resolve to the same effect, or
say why they cannot. -/
def MStore.unifyEff (store : MStore) (left right : InfEff) : Except UnifyError MStore :=
  unifyLoop (store.unsolved + 1) store [.effect (store.applyEff left) (store.applyEff right)]

/-- Extend the store so that `left` and `right` resolve to the same mode, or
say why they cannot. -/
def MStore.unifyMode (store : MStore) (left right : InfMode) : Except UnifyError MStore :=
  unifyLoop (store.unsolved + 1) store [.mode (store.applyMode left) (store.applyMode right)]

end EPL
