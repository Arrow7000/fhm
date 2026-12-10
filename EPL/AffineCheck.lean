import EPL.Affine
import EPL.Infer

/-!
# Checking affinity

`checkAffine`: the relation `Affine` as a check on an elaborated program,
reporting the first use of an affine variable that it rules out.
-/

namespace EPL

/-- Why a use of an affine variable is ruled out. -/
inductive AffineErrorReason where
  /-- The variable is consumed here (given to a function that owns it,
  bound by a `let`, matched on, or returned) a second time. -/
  | consumedTwice
  /-- The variable is consumed here, but the current function body only
  borrows it: it is a parameter without `!`, or it comes from outside the
  function body (a function may run more than once, so it cannot consume
  anything from outside). -/
  | consumeBorrowed
  /-- The variable is lent here (to a function that borrows it), but it has
  already been consumed. -/
  | lendConsumed
  /-- This call reads through a db that has already been consumed by the time
  the call happens. -/
  | readConsumed
  /-- Not an elaboration typing produces (a variable without a binder, a
  missing annotation, or a lent argument that is not a variable). -/
  | malformed
  deriving DecidableEq, Repr

/-- A rejection: the reason, and the path from the program's root to the
expression it concerns. -/
structure AffineError where
  path : List ExprStep
  reason : AffineErrorReason
  deriving DecidableEq, Repr

def AffineError.here (reason : AffineErrorReason) : AffineError := ⟨[], reason⟩

def AffineError.under (step : ExprStep) (error : AffineError) : AffineError :=
  ⟨step :: error.path, error.reason⟩

/-- How the whole match leaves a variable that its branches leave as `left`
and `right`: consumed if either branch consumed it (`Usage.Le`). -/
def Usage.join : Usage → Usage → Usage
  | .affine (.owned true), _ | _, .affine (.owned true) => .affine (.owned true)
  | usage, _ => usage

/-- The variable is live (`Usage.Live`). -/
def Usage.isLive : Usage → Bool
  | .affine .borrowed | .affine (.owned false) => true
  | _ => false

/-- `Usage.ViaLive`, as a check. -/
def viaLive (usages : List Usage) : Option Elab → Bool
  | none => true
  | some (.var index) => (usages[index]?.map Usage.isLive).getD false
  | some _ => false

mutual
/-- `Affine`, as a check: the usages after `elab`, or the first violation. -/
def checkAffine (sig : Signature) : List Usage → Elab → Except AffineError (List Usage)
  | usages, .lit _ | usages, .primOp _ | usages, .ctor _ | usages, .versioned _ => pure usages
  | usages, .var index =>
      match usages[index]? with
      | some .unrestricted => pure usages
      | some (.affine (.owned false)) => pure (usages.set index (.affine (.owned true)))
      | some (.affine (.owned true)) => throw (.here .consumedTwice)
      | some (.affine .borrowed) => throw (.here .consumeBorrowed)
      | none => throw (.here .malformed)
  | usages, .lambda (some paramTy) mode body => do
      let _ ← (checkAffine sig (Usage.ofParam sig paramTy mode :: usages.map Usage.enter)
        body).mapError (.under .lambdaBody)
      pure usages
  | usages, .fix (some selfTy) body => do
      let _ ← (checkAffine sig (Usage.ofTy sig selfTy :: usages.map Usage.enter) body).mapError
        (.under .fixBody)
      pure usages
  | _, .lambda none _ _ | _, .fix none _ | _, .letIn none _ _ => throw (.here .malformed)
  | usages, .app function argument lent via => do
      let middle ← (checkAffine sig usages function).mapError (.under .appFunction)
      let after ←
        if lent then
          match argument with
          | .var index =>
              if (middle[index]?.map Usage.isLive).getD false then pure middle
              else throw (AffineError.under .appArgument (.here .lendConsumed))
          | _ => throw (.here .malformed)
        else (checkAffine sig middle argument).mapError (.under .appArgument)
      if viaLive after via then pure after else throw (.here .readConsumed)
  | usages, .letIn (some ann) rhs body => do
      let middle ← (checkAffine sig usages rhs).mapError (.under .letRhs)
      let after ← (checkAffine sig (Usage.ofTy sig ann.body :: middle) body).mapError
        (.under .letBody)
      pure after.tail
  | usages, .match scrutinee branches => do
      let middle ← (checkAffine sig usages scrutinee).mapError (.under .matchScrutinee)
      let afters ← checkBranches sig middle 0 branches
      pure (afters.foldl (List.zipWith Usage.join) middle)

/-- Each branch from `middle`, its fields bound; the usages it leaves the
outer variables in. Branches whose pattern names no constructor are skipped
(typing rejects them). -/
def checkBranches (sig : Signature) (middle : List Usage) (index : Nat) :
    List (Pattern × Elab) → Except AffineError (List (List Usage))
  | [] => pure []
  | (pattern, body) :: rest => do
      match (sig.data? pattern.ctor.type).bind (·.ctors[pattern.ctor.index]?) with
      | none => checkBranches sig middle (index + 1) rest
      | some ctor =>
          let after ← (checkAffine sig (ctor.fieldUsages sig ++ middle) body).mapError
            (.under (.matchBranch index))
          pure (after.drop ctor.fields.length :: (← checkBranches sig middle (index + 1) rest))
end

end EPL
