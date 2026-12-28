import EPL.Theorems

/-!
# Tests

Executable checks of unification, annotation allocation, inference and
evaluation, on programs small enough to read. `by decide +kernel` tests run in the
kernel; `#guard` tests run in the evaluator.
-/

namespace EPL.Tests

open Expr

/-! ## Shared types and helpers -/

/-- `Int`, at any variable type. -/
def int : Ty V := .prim .int

/-- `Char`, at any variable type. -/
def charTy : Ty V := .prim .char

/-- `Bool`, declaration 0 by the signature convention. -/
def boolTy : Ty V := .con 0

def boolSig : Signature := [.data boolDecl]

/-- `List a = Nil | Cons a (List a)` as declaration 1 after `Bool`. -/
def listSig : Signature :=
  [.data boolDecl, .data ⟨1, [.plain [], .plain [.bvar 0, .app (.con 1) (.bvar 0)]], false⟩]

def trueExpr : Expr A := .ctor ⟨0, 0⟩

def falseExpr : Expr A := .ctor ⟨0, 1⟩

def one : Source := .lit (.int 1)

/-- Type of an accepted program. -/
def tyOf (sig : Signature) (src : Source) : Option SemTy := (infer sig src).toOption.map (·.ty)

/-- Evaluate an accepted program for at most 1000 steps. -/
def evalOf (sig : Signature) (src : Source) : Option Elab :=
  (infer sig src).toOption.map fun result => (Eval.run 1000 .empty result.elaboration).2

/-- `infer` succeeds with `result` exactly when its `Option` form is `some result`. -/
private theorem infer_eq_ok_of_toOption {sig : Signature} {src : Source}
    {result : InferenceResult} (accepted : (infer sig src).toOption = some result) :
    infer sig src = .ok result := by
  cases run : infer sig src with
  | error error => simp [run, Except.toOption] at accepted
  | ok actual => simpa [run, Except.toOption] using accepted

/-! ## A first tour -/

-- `fun x => x` alone has an undetermined parameter type: rejected.
#guard (infer [] (.lambda none .borrow (.var 0))).toOption = none
-- `(fun x => x) 1 : Int`, elaborated with the parameter type.
#guard (infer [] (.app (.lambda none .borrow (.var 0)) one .own .pure)).toOption =
  some ⟨.app (.lambda (some int) .borrow (.var 0)) (.lit (.int 1)) .own .pure, int⟩

/-- `let id : forall a. a -> a = fun x => x in id 1`; at depth 0 the binder is
`rigid 0`. -/
def polyId : Source :=
  .letIn (some ⟨1, 0, 0, .arrow (.rigid 0) .borrow .pure (.rigid 0)⟩)
    (.lambda none .borrow (.var 0)) (.app (.var 0) one .own .pure)

#guard tyOf [] polyId = some int
#guard (infer [] polyId).toOption.map (·.elaboration) =
  some (.letIn (some ⟨1, 0, 0, .arrow (.rigid 0) .borrow .pure (.rigid 0)⟩)
    (.lambda (some (.rigid 0)) .borrow (.var 0)) (.app (.var 0) (.lit (.int 1)) .own .pure))
#guard evalOf [] polyId = some (.lit (.int 1))

/-- A partial polymorphic signature `forall a. a -> _`, completed from the
definition. -/
def partialId : Source :=
  .letIn (some ⟨1, 0, 0, .arrow (.rigid 0) .borrow .pure (.var "r")⟩)
    (.lambda none .borrow (.var 0)) (.app (.var 0) one .own .pure)

#guard tyOf [] partialId = some int

/-- `let f : forall a. _ -> a -> a = fun z y => y in f True True`: the hole
could be `a` or `Bool`, so it is rejected. -/
def ambiguous : Source :=
  .letIn (some ⟨1, 0, 0,
      .arrow (.var "h") .borrow .pure (.arrow (.rigid 0) .borrow .pure (.rigid 0))⟩)
    (.lambda none .borrow (.lambda none .borrow (.var 0)))
    (.app (.app (.var 0) (.ctor ⟨0, 0⟩) .own .pure) (.ctor ⟨0, 0⟩) .own .pure)

#guard tyOf boolSig ambiguous = none

/-- A written scheme cannot be more general than its definition. -/
def tooGeneral : Source :=
  .letIn (some ⟨1, 0, 0, .arrow (.rigid 0) .borrow .pure (.rigid 0)⟩)
    (.lambda none .borrow one) one

#guard tyOf [] tooGeneral = none

-- `let c : forall a. Int = 1 in c`: the use instantiates `a` with an
-- unknown that nothing determines, which is fine.
#guard tyOf [] (.letIn (some ⟨1, 0, 0, int.lift⟩) one (.var 0)) = some int

/-- `if 1 < 2 then 'y' else 'n'`. -/
def ifLt : Source :=
  .match (.app (.app (.primOp .intLt) one .own .pure) (.lit (.int 2)) .own .pure)
    [(⟨⟨0, 0⟩, 0⟩, .lit (.char 'y')), (⟨⟨0, 1⟩, 0⟩, .lit (.char 'n'))]

#guard tyOf boolSig ifLt = some (.prim .char)
#guard evalOf boolSig ifLt = some (.lit (.char 'y'))
#guard tyOf [] ifLt = none

/-- `length (Cons 1 (Cons 2 Nil))` by `fix`. -/
def lengthProgram : Source :=
  let length : Source :=
    .fix (some (.arrow (.app (.con 1) (.var "a")) .borrow .pure int.lift))
      (.lambda none .borrow
        (.match (.var 0)
          [(⟨⟨1, 0⟩, 0⟩, .lit (.int 0)),
           (⟨⟨1, 1⟩, 2⟩,
             .app (.app (.primOp .intAdd) one .own .pure) (.app (.var 3) (.var 0) .own .pure)
               .own .pure)]))
  let list : Source :=
    .app (.app (.ctor ⟨1, 1⟩) one .own .pure)
      (.app (.app (.ctor ⟨1, 1⟩) (.lit (.int 2)) .own .pure) (.ctor ⟨1, 0⟩) .own .pure) .own .pure
  .app length list .own .pure

#guard tyOf listSig lengthProgram = some int
#guard evalOf listSig lengthProgram = some (.lit (.int 2))

-- Inference is structural and unification has internal fuel, so the kernel
-- can evaluate inference.
example : tyOf [] polyId = some int := by decide +kernel

/-! ## Unification -/

/-- `?0` and `?1` both live at level 1, so `?1` may be solved to rigid 0. -/
def arrowExample : Option MStore :=
  (MStore.unify [⟨.type, 1, none⟩, ⟨.type, 1, none⟩]
    (.arrow (.var 0) .borrow .pure (.rigid 0))
    (.arrow (.prim .int) .borrow .pure (.var 1))).toOption

example : arrowExample =
    some [⟨.type, 1, some (.type (.prim .int))⟩, ⟨.type, 1, some (.type (.rigid 0))⟩] := by
  decide +kernel

/-- Solving `?0 := ?1` and then `?1 := Int` rewrites the earlier entry, so the
store stays normalized. -/
example :
    (MStore.unify [⟨.type, 0, none⟩, ⟨.type, 0, none⟩]
        (.arrow (.var 0) .borrow .pure (.var 1))
        (.arrow (.var 1) .borrow .pure (.prim .int))).toOption =
      some [⟨.type, 0, some (.type (.prim .int))⟩, ⟨.type, 0, some (.type (.prim .int))⟩] := by
  decide +kernel

/-- A level-0 metavariable cannot be solved to rigid 0: it would escape. -/
example : (MStore.unify [⟨.type, 0, none⟩] (.var 0) (.rigid 0)).toOption = none := by
  decide +kernel

/-- Binding a level-0 metavariable lowers the metavariables of its solution. -/
example :
    (MStore.unify [⟨.type, 0, none⟩, ⟨.type, 1, none⟩]
        (.var 0) (.arrow (.var 1) .borrow .pure (.prim .int))).toOption =
      some [⟨.type, 0, some (.type (.arrow (.var 1) .borrow .pure (.prim .int)))⟩,
        ⟨.type, 0, none⟩] := by
  decide +kernel

example : (MStore.unify [] (.rigid 0) (.prim .int)).toOption = none := by
  decide +kernel

/-- Type applications decompose: `List ?0 ~ List Int` solves `?0 := Int`. -/
example :
    (MStore.unify [⟨.type, 0, none⟩] (.app (.con 0) (.var 0)) (.app (.con 0) (.prim .int))).toOption =
      some [⟨.type, 0, some (.type (.prim .int))⟩] := by
  decide +kernel

/-- Distinct type constructors do not unify, even at the same arguments. -/
example :
    (MStore.unify [] (.app (.con 0) (.prim .int)) (.app (.con 1) (.prim .int))).toOption = none := by
  decide +kernel

/-- A higher-kinded unknown may be solved to a type constructor. -/
example :
    (MStore.unify [⟨.type, 0, none⟩] (.app (.var 0) (.prim .int)) (.app (.con 3) (.prim .int))).toOption =
      some [⟨.type, 0, some (.type (.con 3))⟩] := by
  decide +kernel

example :
    (MStore.unify [⟨.type, 0, none⟩] (.var 0)
      (.arrow (.var 0) .borrow .pure (.prim .int))).toOption = none := by
  decide +kernel

/-! ## Annotation allocation -/

def repeated : Template :=
  .arrow (.var "a") .borrow .pure (.var "a")

def independent : Template :=
  .arrow (.var "a") .borrow .pure (.arrow (.var "_") .borrow .pure (.var "b"))

example : (MStore.allocate (List.replicate 10 ⟨.type, 0, none⟩) 10 repeated).1 =
    .arrow (.var 10) .borrow .pure (.var 10) := by
  decide +kernel

example : (MStore.allocate (List.replicate 10 ⟨.type, 0, none⟩) 10 repeated).2.length = 11 := by
  decide +kernel

/-- Holes are numbered in order of first occurrence. -/
example : (MStore.allocate (List.replicate 20 ⟨.type, 0, none⟩) 20 independent).1 =
    .arrow (.var 20) .borrow .pure (.arrow (.var 21) .borrow .pure (.var 22)) := by
  decide +kernel

example : (MStore.allocate (List.replicate 20 ⟨.type, 0, none⟩) 20 independent).2.length = 23 := by
  decide +kernel

/-! ## Inference -/

def polyIdentityAnnotation : PolyAnn Template :=
  ⟨1, 0, 0, .arrow (.rigid 0) .borrow .pure (.rigid 0)⟩

def identityRhs : Source :=
  .lambda none .borrow (.var 0)

/-- The outer identity is explicitly polymorphic. The nested monomorphic let
uses it at `Int`, then the continuation uses it independently at `Bool`. -/
def explicitPolyProgram : Source :=
  .letIn (some polyIdentityAnnotation) identityRhs
    (.letIn none
      (.app (.var 0) (.lit (.int 5)) .own .pure)
      (.app (.var 1) trueExpr .own .pure))

/-- Without the written `forall`, the same identity has one monotype and
cannot be used at both `Int` and `Bool`. -/
def implicitPolyProgram : Source :=
  .letIn none identityRhs
    (.letIn none
      (.app (.var 0) (.lit (.int 5)) .own .pure)
      (.app (.var 1) trueExpr .own .pure))

/-- An omitted lambda annotation is constrained by how its parameter is used
inside the body. -/
def inferredIntLambda : Source :=
  .lambda none .borrow
    (.app (.app (.primOp .intAdd) (.var 0) .own .pure) (.lit (.int 1)) .own .pure)

/-- General recursion is monomorphic and has no recursive binding group. This
loop is intentionally divergent but has the ordinary function type. -/
def integerLoop : Source :=
  .fix (some (.arrow int .borrow .pure int))
    (.lambda (some int) .borrow
      (.app (.var 1) (.var 0) .own .pure))

example : (infer boolSig inferredIntLambda).toOption.map (·.ty) =
    some (.arrow int .borrow .pure int) := by
  decide +kernel

example : (infer boolSig explicitPolyProgram).toOption.map (·.ty) = some boolTy := by
  decide +kernel

example : (infer boolSig implicitPolyProgram).toOption.map (·.ty) = none := by
  decide +kernel

example : (infer boolSig identityRhs).toOption.map (·.ty) = none := by
  decide +kernel

def deadAmbiguousLambda : Source :=
  .letIn none identityRhs (.lit .unit)

example : (infer boolSig deadAmbiguousLambda).toOption.map (·.ty) = none := by
  decide +kernel

def deadAmbiguousLambdaInScheme : Source :=
  .letIn (some ⟨0, 0, 0, .prim .unit⟩)
    deadAmbiguousLambda
    (.lit .unit)

example : (infer boolSig deadAmbiguousLambdaInScheme).toOption.map (·.ty) = none := by
  decide +kernel

example : (infer boolSig integerLoop).toOption.map (·.ty) =
    some (.arrow int .borrow .pure int) := by
  decide +kernel

def skolemEscape : Source :=
  .lambda none .borrow
    (.letIn (some ⟨1, 0, 0, .rigid 0⟩)
      (.var 0)
      (.lit .unit))

example : (infer boolSig skolemEscape).toOption.map (·.ty) = none := by
  decide +kernel

def outerConstraint : Source :=
  .lambda none .borrow
    (.letIn (some ⟨0, 0, 0, int⟩)
      (.var 0)
      (.var 1))

example : (infer boolSig outerConstraint).toOption.map (·.ty) =
    some (.arrow int .borrow .pure int) := by
  decide +kernel

def solvedSignatureHole : Source :=
  .letIn (some ⟨1, 0, 0, .var "_"⟩)
    (.lit (.int 5))
    (.var 0)

example : (infer boolSig solvedSignatureHole).toOption.map (·.ty) = some int := by
  decide +kernel

def namedIdentityAnnotation : PolyAnn Template :=
  ⟨1, 0, 0, .arrow (.var "domain") .borrow .pure (.rigid 0)⟩

def namedIdentity : Source :=
  .letIn (some namedIdentityAnnotation)
    identityRhs
    (.app (.var 0) (.lit (.int 5)) .own .pure)

example : (infer boolSig namedIdentity).toOption.map (·.ty) = some int := by
  decide +kernel

def hiddenBadBoundAnnotation : Source :=
  .letIn none
    (.lambda (some (.bvar 0)) .borrow (.lit .unit))
    (.lit .unit)

def hiddenBadRigidAnnotation : Source :=
  .letIn none
    (.lambda (some (.rigid 0)) .borrow (.lit .unit))
    (.lit .unit)

example : (infer boolSig hiddenBadBoundAnnotation).toOption.map (·.ty) = none := by decide +kernel
example : (infer boolSig hiddenBadRigidAnnotation).toOption.map (·.ty) = none := by decide +kernel

/-- An unknown created while checking an explicit scheme may survive it: here
`x : Int -> ?r` is constrained inside `f`'s region, and `?r` is only
determined (as `Int`) after leaving it.

`fun x => let f : forall a. a -> a = (let _ = x 1 in fun y => y) in x 1 + 1` -/
def regionUnknownEscapes : Source :=
  .lambda none .borrow
    (.letIn (some polyIdentityAnnotation)
      (.letIn none (.app (.var 0) (.lit (.int 1)) .own .pure) (.lambda none .borrow (.var 0)))
      (.app (.app (.primOp .intAdd) (.app (.var 1) (.lit (.int 1)) .own .pure) .own .pure)
        (.lit (.int 1)) .own .pure))

example : (infer boolSig regionUnknownEscapes).toOption.map (·.ty) =
    some (.arrow (.arrow int .borrow .pure int) .borrow .pure int) := by
  decide +kernel

/-- `x 1 + 1`, with `x` at de Bruijn index 1. -/
def applyXPlusOne : Source :=
  .app (.app (.primOp .intAdd) (.app (.var 1) (.lit (.int 1)) .own .pure) .own .pure)
    (.lit (.int 1)) .own .pure

/-- An implicit type inside an explicit scheme's region may be determined only
after the region: `z`'s type becomes `Int` through the later `x 1`.

`fun x => let f : forall a. a -> a = (let _ = (fun z => x z) in fun y => y) in x 1 + 1` -/
def deferredParameter : Source :=
  .lambda none .borrow (.letIn (some polyIdentityAnnotation)
    (.letIn none (.lambda none .borrow (.app (.var 1) (.var 0) .own .pure))
      (.lambda none .borrow (.var 0)))
    applyXPlusOne)

example : (infer boolSig deferredParameter).toOption.map (·.ty) =
    some (.arrow (.arrow int .borrow .pure int) .borrow .pure int) := by
  decide +kernel

/-- `forall a. _ -> a -> a` -/
def holeFirstScheme : PolyAnn Template :=
  ⟨1, 0, 0, .arrow (.var "_") .borrow .pure (.arrow (.rigid 0) .borrow .pure (.rigid 0))⟩

/-- A hole in a written scheme may likewise be determined after its region.

`fun x => let f : forall a. _ -> a -> a = fun z y => (let _ = x z in y) in x 1 + 1` -/
def deferredSchemeHole : Source :=
  .lambda none .borrow (.letIn (some holeFirstScheme)
    (.lambda none .borrow
      (.lambda none .borrow (.letIn none (.app (.var 2) (.var 1) .own .pure) (.var 1))))
    applyXPlusOne)

example : (infer boolSig deferredSchemeHole).toOption.map (·.ty) =
    some (.arrow (.arrow int .borrow .pure int) .borrow .pure int) := by
  decide +kernel

/-- The completed scheme is recorded in the elaboration. -/
example : (infer boolSig deferredSchemeHole).toOption.map (·.elaboration) =
    some (.lambda (some (.arrow int .borrow .pure int)) .borrow
      (.letIn (some ⟨1, 0, 0, .arrow int .borrow .pure
          (.arrow (.rigid 0) .borrow .pure (.rigid 0))⟩)
        (.lambda (some int) .borrow
          (.lambda (some (.rigid 0)) .borrow
            (.letIn (some ⟨0, 0, 0, int⟩) (.app (.var 2) (.var 1) .own .pure) (.var 1))))
        (.app (.app (.primOp .intAdd) (.app (.var 1) (.lit (.int 1)) .own .pure) .own .pure)
          (.lit (.int 1)) .own .pure))) := by
  decide +kernel

/-- A scheme hole that nothing determines is still rejected.

`fun (x : Int) => let f : forall a. _ -> a -> a = fun z y => y in 0` -/
example : (infer boolSig (.lambda (some int) .borrow
    (.letIn (some holeFirstScheme) (.lambda none .borrow (.lambda none .borrow (.var 0)))
      (.lit (.int 0))))).toOption = none := by
  decide +kernel

/-- A hole that only uses could determine is rejected: `_ := a` and
`_ := Bool` both elaborate.

`let f : forall a. _ -> a -> a = fun z y => y in f true true` -/
example : (infer boolSig (.letIn (some holeFirstScheme)
    (.lambda none .borrow (.lambda none .borrow (.var 0)))
    (.app (.app (.var 0) trueExpr .own .pure) trueExpr .own .pure))).toOption = none := by
  decide +kernel

/-- Holes are completed from the definition and its context, not from uses:
this is rejected even though only `_ := Int` would typecheck.

`let f : forall a. _ -> a -> a = fun z y => y in f 1 true` -/
example : (infer boolSig (.letIn (some holeFirstScheme)
    (.lambda none .borrow (.lambda none .borrow (.var 0)))
    (.app (.app (.var 0) (.lit (.int 1)) .own .pure) trueExpr .own .pure))).toOption = none := by
  decide +kernel

/-- A hole fixed to the scheme's own binder by its definition.

`let f : forall a. _ -> a -> a = fun (z : a) y => y in 0` -/
example : (infer boolSig (.letIn (some holeFirstScheme)
    (.lambda (some (.rigid 0)) .borrow (.lambda none .borrow (.var 0)))
    (.lit (.int 0)))).toOption.map (·.elaboration) =
    some (.letIn (some ⟨1, 0, 0, .arrow (.rigid 0) .borrow .pure
        (.arrow (.rigid 0) .borrow .pure (.rigid 0))⟩)
      (.lambda (some (.rigid 0)) .borrow (.lambda (some (.rigid 0)) .borrow (.var 0)))
      (.lit (.int 0))) := by
  decide +kernel

/-- A rigid variable may not escape through an outer unknown.

`fun x => let f : forall a. a -> a = fun y => (let _ = x y in y) in 0` -/
example : (infer boolSig (.lambda none .borrow (.letIn (some polyIdentityAnnotation)
    (.lambda none .borrow (.letIn none (.app (.var 1) (.var 0) .own .pure) (.var 1)))
    (.lit (.int 0))))).toOption = none := by
  decide +kernel

/-- `_ -> Int`: a signature without binders is an ordinary partial annotation. -/
def monoHoleScheme : PolyAnn Template :=
  ⟨0, 0, 0, .arrow (.var "_") .borrow .pure int⟩

/-- Its hole may be determined by a later use.

`let f : _ -> Int = fun x => 1 in f 3` -/
example : (infer boolSig (.letIn (some monoHoleScheme) (.lambda none .borrow (.lit (.int 1)))
    (.app (.var 0) (.lit (.int 3)) .own .pure))).toOption.map (·.ty) = some int := by
  decide +kernel

/-- If nothing determines it, the program is ambiguous.

`let f : _ -> Int = fun x => 1 in 0` -/
example : (infer boolSig (.letIn (some monoHoleScheme) (.lambda none .borrow (.lit (.int 1)))
    (.lit (.int 0)))).toOption = none := by
  decide +kernel

def inferredHoleLambda : Source :=
  .lambda (some (.var "_")) .borrow
    (.app
      (.app (.primOp .intAdd) (.var 0) .own .pure)
      (.lit (.int 1)) .own .pure)

example : (infer boolSig inferredHoleLambda).toOption.map (·.ty) =
    some (.arrow int .borrow .pure int) := by
  decide +kernel

def ambiguousHoleLambda : Source :=
  .lambda (some (.var "_")) .borrow (.var 0)

example : (infer boolSig ambiguousHoleLambda).toOption.map (·.ty) = none := by
  decide +kernel

def partlyInferredPolyAnnotation : PolyAnn Template :=
  ⟨1, 0, 0, .arrow (.var "_") .borrow .pure (.rigid 0)⟩

def partlyInferredPolyProgram : Source :=
  .letIn (some partlyInferredPolyAnnotation) identityRhs
    (.app (.var 0) trueExpr .own .pure)

example : (infer boolSig partlyInferredPolyProgram).toOption.map (·.ty) = some boolTy := by
  decide +kernel

def falsePolyAnnotation : PolyAnn Template :=
  ⟨1, 0, 0, .arrow (.rigid 0) .borrow .pure int⟩

def falsePolyProgram : Source :=
  .letIn (some falsePolyAnnotation) identityRhs
    (.lit .unit)

example : (infer boolSig falsePolyProgram).toOption.map (·.ty) = none := by
  decide +kernel

def inferredIntegerFix : Source :=
  .fix none
    (.app
      (.app (.primOp .intAdd) (.var 0) .own .pure)
      (.lit (.int 1)) .own .pure)

example : (infer boolSig inferredIntegerFix).toOption.map (·.ty) = some int := by
  decide +kernel

def incoherentNamedHole : Source :=
  .app
    (.lambda
      (some (.arrow (.var "shared") .borrow .pure (.var "shared")))
      .borrow (.var 0))
    (.lambda (some int) .borrow trueExpr) .own .pure

example : (infer boolSig incoherentNamedHole).toOption.map (·.ty) = none := by decide +kernel

def namedIntegerLambda : Source :=
  .lambda (some (.var "local")) .borrow
    (.app
      (.app (.primOp .intAdd) (.var 0) .own .pure)
      (.lit (.int 1)) .own .pure)

def namedBooleanLambda : Source :=
  .lambda (some (.var "local")) .borrow
    (.app
      (.lambda (some boolTy) .borrow (.lit (.int 1)))
      (.var 0) .own .pure)

def independentNamedHoles : Source :=
  .letIn none namedIntegerLambda namedBooleanLambda

example : (infer boolSig independentNamedHoles).toOption.map (·.ty) =
    some (.arrow boolTy .borrow .pure int) := by
  decide +kernel

def reuseAfterPolyCheck : Source :=
  .letIn (some polyIdentityAnnotation) identityRhs inferredIntLambda

example : (infer boolSig reuseAfterPolyCheck).toOption.map (·.ty) =
    some (.arrow int .borrow .pure int) := by
  decide +kernel

/-! ## Inference soundness canaries

These declarative derivations are obtained solely from a successful run of the
public inference function. -/

-- CHANGED: these canaries were stated with `Typing` and proved by the removed
-- `infer_typing`; inference's soundness theorem is now `infer_sound`, which
-- yields `Elaborates` (and `Elaborates.typing` lives in the unbuilt
-- `EPL.Spec`). The canaries are kept, stated with the relation `infer_sound`
-- returns.
example : ∃ elaboration, Elaborates boolSig 0 [] 0 .pure inferredIntLambda elaboration
    (.arrow int .borrow .pure int) :=
  ⟨_, infer_sound (infer_eq_ok_of_toOption (by
    decide +kernel : (infer boolSig inferredIntLambda).toOption = some
      ⟨.lambda (some int) .borrow
          (.app (.app (.primOp .intAdd) (.var 0) .own .pure) (.lit (.int 1)) .own .pure),
        .arrow int .borrow .pure int⟩))⟩

example : ∃ elaboration, Elaborates boolSig 0 [] 0 .pure explicitPolyProgram elaboration
    boolTy :=
  ⟨_, infer_sound (infer_eq_ok_of_toOption (by
    decide +kernel : (infer boolSig explicitPolyProgram).toOption = some
      ⟨.letIn (some ⟨1, 0, 0, .arrow (.rigid 0) .borrow .pure (.rigid 0)⟩)
          (.lambda (some (.rigid 0)) .borrow (.var 0))
          (.letIn (some ⟨0, 0, 0, int⟩)
            (.app (.var 0) (.lit (.int 5)) .own .pure)
            (.app (.var 1) trueExpr .own .pure)),
        boolTy⟩))⟩

example : ∃ elaboration, Elaborates boolSig 0 [] 0 .pure partlyInferredPolyProgram elaboration
    boolTy :=
  ⟨_, infer_sound (infer_eq_ok_of_toOption (by
    decide +kernel : (infer boolSig partlyInferredPolyProgram).toOption = some
      ⟨.letIn (some ⟨1, 0, 0, .arrow (.rigid 0) .borrow .pure (.rigid 0)⟩)
          (.lambda (some (.rigid 0)) .borrow (.var 0))
          (.app (.var 0) trueExpr .own .pure),
        boolTy⟩))⟩

example : ∃ elaboration, Elaborates boolSig 0 [] 0 .pure inferredIntegerFix elaboration int :=
  ⟨_, infer_sound (infer_eq_ok_of_toOption (by
    decide +kernel : (infer boolSig inferredIntegerFix).toOption = some
      ⟨.fix (some int)
          (.app (.app (.primOp .intAdd) (.var 0) .own .pure) (.lit (.int 1)) .own .pure),
        int⟩))⟩

example : ∃ elaboration, Elaborates boolSig 0 [] 0 .pure integerLoop elaboration
    (.arrow int .borrow .pure int) :=
  ⟨_, infer_sound (infer_eq_ok_of_toOption (by
    decide +kernel : (infer boolSig integerLoop).toOption = some
      ⟨.fix (some (.arrow int .borrow .pure int))
          (.lambda (some int) .borrow (.app (.var 1) (.var 0) .own .pure)),
        .arrow int .borrow .pure int⟩))⟩

/-! ## Evaluator -/

/-- `(fun x => x + 1) 41` -/
def incrementApplied : Source :=
  .app inferredIntLambda (.lit (.int 41)) .own .pure

/-- `let x = 40 in x + 2` -/
def letAdd : Source :=
  .letIn none (.lit (.int 40))
    (.app (.app (.primOp .intAdd) (.var 0) .own .pure) (.lit (.int 2)) .own .pure)

/-- Final value of `evaluate`, or `none` if inference rejected the program or
fuel ran out. -/
def finalValue (input : Source) (fuel : Nat) : Option Elab :=
  (evaluate boolSig input fuel).toOption.bind (·.2.value?)

#guard finalValue incrementApplied 10 = some (.lit (.int 42))
#guard finalValue letAdd 10 = some (.lit (.int 42))
#guard finalValue explicitPolyProgram 50 = some trueExpr

-- Divergent programs are well-typed but never finish.
#guard finalValue (.app integerLoop (.lit (.int 0)) .own .pure) 100 = none
#guard finalValue inferredIntegerFix 100 = none

-- Rejected programs never run.
#guard (evaluate boolSig deadAmbiguousLambda 10).toOption.isNone

/-! ## Data types -/

/-- A field mentioning an undeclared parameter makes its declaration ill
formed: `data?` hides it, so none of its constructors has a scheme and no
match can name it. Other declarations are unaffected. -/
def illScopedSig : Signature := [.data boolDecl, .data ⟨0, [.plain [.bvar 0]], false⟩]

example : illScopedSig.data? 1 = none := by decide +kernel
example : illScopedSig.data? 0 = some boolDecl := by decide +kernel
example : illScopedSig.ctorScheme ⟨1, 0⟩ = none := by decide +kernel
example : (infer illScopedSig trueExpr).toOption.map (·.ty) = some boolTy := by decide +kernel
example : (listSig.data? 1).isSome := by decide +kernel
example : (listSig.ctorScheme ⟨1, 1⟩).isSome := by decide +kernel

/-- `if c then a else b` as a match on `Bool`. -/
def ifThen (c a b : Source) : Source :=
  .match c [(⟨⟨0, 0⟩, 0⟩, a), (⟨⟨0, 1⟩, 0⟩, b)]

def nil : Source := .ctor ⟨1, 0⟩

def cons (h t : Source) : Source := .app (.app (.ctor ⟨1, 1⟩) h .own .pure) t .own .pure

def listTy : Ty V := .app (.con 1) int

/-- `if False then 1 else 2 : Int`, evaluating to `2`. -/
def ifFalse : Source :=
  ifThen falseExpr (.lit (.int 1)) (.lit (.int 2))

example : (infer listSig ifFalse).toOption.map (·.ty) = some int := by
  decide +kernel

#guard ((evaluate listSig ifFalse 50).toOption.bind (·.2.value?)) =
  some (.lit (.int 2))

/-- `match Cons 5 Nil with Nil => 0 | Cons x xs => x : Int`, evaluating to
`5`. -/
def matchCons : Source :=
  .match (cons (.lit (.int 5)) nil)
    [(⟨⟨1, 0⟩, 0⟩, .lit (.int 0)),
     (⟨⟨1, 1⟩, 2⟩, .var 1)]

example : (infer listSig matchCons).toOption.map (·.ty) = some int := by
  decide +kernel

example : (infer listSig matchCons).toOption.map (·.elaboration) =
    some (.match (.app (.app (.ctor ⟨1, 1⟩) (.lit (.int 5)) .own .pure)
          (.ctor ⟨1, 0⟩) .own .pure)
      [(⟨⟨1, 0⟩, 0⟩, .lit (.int 0)),
       (⟨⟨1, 1⟩, 2⟩, .var 1)]) := by
  decide +kernel

#guard ((evaluate listSig matchCons 50).toOption.bind (·.2.value?)) =
  some (.lit (.int 5))

/-- `if 1 then True else False` is rejected: the scrutinee must be `Bool`. -/
def ifInt : Source :=
  ifThen (.lit (.int 1)) trueExpr falseExpr

example : (infer listSig ifInt).toOption = none := by
  decide +kernel

/-- A partial constructor application is a value of function type. -/
def partialCons : Source :=
  .app (.ctor ⟨1, 1⟩) (.lit (.int 1)) .own .pure

example : (infer listSig partialCons).toOption.map (·.ty) =
    some (.arrow listTy .borrow .pure listTy) := by
  decide +kernel

example : Eval.Value partialCons.erase :=
  Eval.Value.ctor (ref := ⟨1, 1⟩) (fields := [.lit (.int 1)]) rfl (by
    intro field h
    rcases List.mem_singleton.mp h with rfl
    exact .lit)

#guard ((evaluate listSig partialCons 10).toOption.bind (·.2.value?)) =
  some (.app (.ctor ⟨1, 1⟩) (.lit (.int 1)) .own .pure)

/-- Recursive list length via `fix`, over `listSig`. -/
def listInt : Source :=
  cons (.lit (.int 1))
    (cons (.lit (.int 2)) (cons (.lit (.int 3)) nil))

def listNilBranch : Source :=
  .lit (.int 0)

def listConsBranch : Source :=
  .app (.app (.primOp .intAdd) (.lit (.int 1)) .own .pure)
    (.app (.var 3) (.var 0) .own .pure) .own .pure

def listMatch (scrutinee : Source) : Source :=
  .match scrutinee [(⟨⟨1, 0⟩, 0⟩, listNilBranch), (⟨⟨1, 1⟩, 2⟩, listConsBranch)]

def listLength : Source :=
  .fix (some (.arrow listTy .borrow .pure int))
    (.lambda (some listTy) .borrow (listMatch (.var 0)))

example : (infer listSig (.app listLength listInt .own .pure)).toOption.map (·.ty) = some int := by
  decide +kernel

#guard ((evaluate listSig (.app listLength listInt .own .pure) 200).toOption.bind (·.2.value?)) =
  some (.lit (.int 3))

/-! ## Partial, empty and mixed matches

A match may be partial; exhaustiveness is a separate check that `evaluate`
requires. -/

/-- `match False with True => 1`, missing the `False` branch. -/
def partialMatch : Source :=
  .match falseExpr [(⟨⟨0, 0⟩, 0⟩, .lit (.int 1))]

example : (infer boolSig partialMatch).toOption.map (·.ty) = some int := by
  decide +kernel

example : partialMatch.exhaustive boolSig = false := by decide +kernel

-- Inference accepts it, but `evaluate` refuses non-exhaustive programs.
#guard (evaluate boolSig partialMatch 50).toOption.isNone

-- Evaluation of the erasure stops at the match, which is not a value.
#guard (Eval.step? .empty (Eval.run 50 .empty partialMatch.erase).2).isNone
#guard Eval.isValue (Eval.run 50 .empty partialMatch.erase).2 = false

/-- A match with no branches has no type to give its result. -/
def emptyMatch : Source :=
  .match trueExpr []

example : (infer boolSig emptyMatch).toOption = none := by decide +kernel

/-- Patterns naming two different types are rejected. -/
def crossTypedMatch : Source :=
  .match trueExpr [(⟨⟨0, 0⟩, 0⟩, trueExpr), (⟨⟨1, 0⟩, 0⟩, nil)]

example : (infer listSig crossTypedMatch).toOption = none := by decide +kernel

/-- A pattern must bind one variable per field: `True` has none. -/
def overboundMatch : Source :=
  .match trueExpr [(⟨⟨0, 0⟩, 1⟩, one), (⟨⟨0, 1⟩, 0⟩, one)]

example : (infer boolSig overboundMatch).toOption = none := by decide +kernel

/-! ## Primitive operations -/

def intSubExpr : Source :=
  .app (.app (.primOp .intSub) (.lit (.int 1)) .own .pure) (.lit (.int 5)) .own .pure

example : (infer boolSig intSubExpr).toOption.map (·.ty) = some int := by
  decide +kernel

#guard ((evaluate boolSig intSubExpr 50).toOption.bind (·.2.value?)) =
  some (.lit (.int (-4)))

def intLtExpr (left right : Int) : Source :=
  .app (.app (.primOp .intLt) (.lit (.int left)) .own .pure) (.lit (.int right)) .own .pure

def charIf : Source :=
  ifThen (intLtExpr 1 2) (.lit (.char 'y')) (.lit (.char 'n'))

def charIfFalse : Source :=
  ifThen (intLtExpr 2 1) (.lit (.char 'y')) (.lit (.char 'n'))

example : (infer boolSig charIf).toOption.map (·.ty) = some charTy := by
  decide +kernel

#guard ((evaluate boolSig charIf 50).toOption.bind (·.2.value?)) =
  some (.lit (.char 'y'))

#guard ((evaluate boolSig charIfFalse 50).toOption.bind (·.2.value?)) =
  some (.lit (.char 'n'))

def charLtExpr : Source :=
  .app (.app (.primOp .charLt) (.lit (.char 'a')) .own .pure) (.lit (.char 'b')) .own .pure

example : (infer boolSig charLtExpr).toOption.map (·.ty) = some boolTy := by
  decide +kernel

#guard ((evaluate boolSig charLtExpr 50).toOption.bind (·.2.value?)) =
  some (Eval.boolValue true)

/-- Declaration 0 is `List`-shaped rather than `True | False`. -/
def listShapedSig : Signature :=
  [.data ⟨1, [.plain [], .plain [.bvar 0, .app (.con 0) (.bvar 0)]], false⟩]

example : (infer [] (intLtExpr 1 2)).toOption = none := by
  decide +kernel

example : (infer listShapedSig (intLtExpr 1 2)).toOption = none := by
  decide +kernel

example : (infer boolSig (.app (.app (.primOp .intAdd) (.lit (.int 1)) .own .pure)
    (.lit (.char 'c')) .own .pure)).toOption = none := by
  decide +kernel

def partialIntLt : Source :=
  .app (.primOp .intLt) (.lit (.int 1)) .own .pure

example : (infer boolSig partialIntLt).toOption.map (·.ty) =
    some (.arrow int .borrow .pure boolTy) := by
  decide +kernel

example : Eval.Value partialIntLt.erase :=
  Eval.Value.primOp (op := .intLt) (arity := 2) rfl rfl (by decide)
    (by intro operand h; rcases List.mem_singleton.mp h with rfl; exact .lit)

/-- `fix f : Int -> Int. fun n => if n < 1 then 0 else n + f (n - 1)`. -/
def primRecursive : Source :=
  .app
    (.fix (some (.arrow int .borrow .pure int))
      (.lambda (some int) .borrow
        (ifThen
          (.app (.app (.primOp .intLt) (.var 0) .own .pure) (.lit (.int 1)) .own .pure)
          (.lit (.int 0))
          (.app (.app (.primOp .intAdd) (.var 0) .own .pure)
            (.app (.var 1)
              (.app (.app (.primOp .intSub) (.var 0) .own .pure) (.lit (.int 1)) .own .pure)
              .own .pure) .own .pure))))
    (.lit (.int 4)) .own .pure

example : (infer boolSig primRecursive).toOption.map (·.ty) = some int := by
  decide +kernel

#guard ((evaluate boolSig primRecursive 500).toOption.bind (·.2.value?)) =
  some (.lit (.int 10))

/-! ## `implicitPolyProgram` is untypable

Rejection by `infer` only says there is no unique elaboration. This program
has no typing at all, in any signature, by inversion of `Typing`. -/

mutual
/-- `Ty.subst Ty.Subst.id` is the identity. -/
private theorem ty_subst_id : (ty : Ty V) → ty.subst Ty.Subst.id = ty
  | .prim _ => rfl
  | .con _ => rfl
  | .bvar _ => rfl
  | .rigid _ => rfl
  | .var _ => rfl
  | .app function argument => by
      show Ty.app (function.subst Ty.Subst.id) (argument.subst Ty.Subst.id) =
        Ty.app function argument
      rw [ty_subst_id function, ty_subst_id argument]
  | .arrow domain mode effect codomain => by
      show Ty.arrow (domain.subst Ty.Subst.id) (mode.subst Ty.Subst.id)
          (effect.subst Ty.Subst.id) (codomain.subst Ty.Subst.id) =
        Ty.arrow domain mode effect codomain
      have modeEq : mode.subst Ty.Subst.id = mode := by cases mode <;> rfl
      rw [modeEq, ty_subst_id domain, eff_subst_id effect, ty_subst_id codomain]

/-- `Eff.subst Ty.Subst.id` is the identity. -/
private theorem eff_subst_id : (effect : Eff V) → effect.subst Ty.Subst.id = effect
  | .pure => rfl
  | .bvar _ => rfl
  | .rigid _ => rfl
  | .var _ => rfl
  | .reads version => by
      show Eff.reads (version.subst Ty.Subst.id) = Eff.reads version
      rw [ty_subst_id version]
end

/-- Instantiating at no arguments is the identity. -/
private theorem instantiate_nil (ty : Ty V) : ty.instantiate [] [] [] = ty := ty_subst_id ty

/-- A monomorphic scheme has only one instance. -/
private theorem instanceIn_mono {sig : Signature} {k : Nat} {ty expected : SemTy}
    (inst : (Scheme.mono expected).InstanceIn sig k ty) : ty = expected := by
  obtain ⟨args, effects, modes, hargs, heffs, hmodes, _, _, _, hinst⟩ := inst
  have hargs' : args = [] := List.eq_nil_of_length_eq_zero hargs
  have heffs' : effects = [] := List.eq_nil_of_length_eq_zero heffs
  have hmodes' : modes = [] := List.eq_nil_of_length_eq_zero hmodes
  subst hargs'
  subst heffs'
  subst hmodes'
  rw [← hinst]
  exact instantiate_nil expected

/-- The identity function's type is `param -> param` for some `param`. -/
private theorem identity_type {sig : Signature} {k : Nat} {ctx : Ctx Empty} {locals : Nat}
    {eff : SemEff} {elaboration : Elab} {ty : SemTy}
    (typing : Typing sig k ctx locals eff (.lambda none .borrow (.var 0)) elaboration ty) :
    ∃ (param : SemTy) (mode : SemMode) (effect : SemEff),
      ty = .arrow param mode effect param := by
  cases typing with
  | lambda _ _ _ _ _ _ _ bodyTyping =>
      cases bodyTyping with
      | var found inst =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          rw [← found] at inst
          have h := instanceIn_mono inst
          exact ⟨_, _, _, by rw [h]⟩

/-- A variable whose context entry is monomorphic has that entry's type. -/
private theorem mono_var_inv {sig : Signature} {k : Nat} {ctx : Ctx Empty} {locals : Nat}
    {eff : SemEff} {index : Nat} {expected : SemTy} {elaboration : Elab} {ty : SemTy}
    (typing : Typing sig k ctx locals eff (.var index) elaboration ty)
    (lookup : ctx[index]? = some (Scheme.mono expected)) : ty = expected := by
  cases typing with
  | var found inst =>
      rw [lookup] at found
      injection found with hscheme
      rw [← hscheme] at inst
      exact instanceIn_mono inst

/-- A fold of type applications over `.con` is never a primitive type. -/
private theorem foldl_app_ne_prim (head : SemTy) (xs : List SemTy) (p : PrimTy)
    (hhead : ∀ q, head ≠ .prim q) :
    xs.foldl (fun h a => .app h a) head ≠ .prim p := by
  induction xs generalizing head with
  | nil => exact hhead p
  | cons x xs ih =>
      exact ih (.app head x) (by intro q h; cases h)

private theorem apps_ne_prim (head : SemTy) (xs : List SemTy) (p : PrimTy)
    (hhead : ∀ q, head ≠ .prim q) : Ty.apps head xs ≠ .prim p :=
  foldl_app_ne_prim head xs p hhead

private theorem arrows_ne_prim (domains : List SemTy) (codomain : SemTy) (p : PrimTy)
    (hcod : ∀ q, codomain ≠ .prim q) : Ty.arrows domains codomain ≠ .prim p := by
  cases domains with
  | nil => exact hcod p
  | cons domain domains => intro h; cases h

private theorem instantiate_apps (args : List SemTy) (effects : List SemEff) (modes : List SemMode) (xs : List SemTy) :
    ∀ head : SemTy, (Ty.apps head xs).instantiate args effects modes =
      Ty.apps (head.instantiate args effects modes) (xs.map (·.instantiate args effects modes)) := by
  induction xs with
  | nil => intro head; rfl
  | cons x xs ih =>
      intro head
      rw [show Ty.apps head (x :: xs) = Ty.apps (.app head x) xs from rfl]
      rw [ih (.app head x)]
      rfl

private theorem instantiate_arrows (args : List SemTy) (effects : List SemEff) (modes : List SemMode) (codomain : SemTy) :
    ∀ domains : List SemTy, (Ty.arrows domains codomain).instantiate args effects modes =
      Ty.arrows (domains.map (·.instantiate args effects modes)) (codomain.instantiate args effects modes) := by
  intro domains
  induction domains with
  | nil => rfl
  | cons domain domains ih =>
      change Ty.arrow (domain.instantiate args effects modes) .borrow .pure
          ((Ty.arrows domains codomain).instantiate args effects modes) =
        Ty.arrow (domain.instantiate args effects modes) .borrow .pure
          (Ty.arrows (domains.map (·.instantiate args effects modes)) (codomain.instantiate args effects modes))
      rw [ih]

/-- The instance of a constructor's scheme is headed by its data type, so it is
never a primitive type. -/
private theorem ctorScheme_inst_ne_prim (sig : Signature) (decl : DataDecl) (type : Nat)
    (ctor : CtorDecl) (args : List SemTy) (effects : List SemEff) (modes : List SemMode) (p : PrimTy) :
    (decl.ctorScheme sig type ctor).inst args effects modes ≠ .prim p := by
  obtain ⟨existentials, fields⟩ := ctor
  change (List.foldr (fun field rest => Ty.arrow field (Ty.fieldMode sig field) Eff.pure rest)
      (Ty.apps (Ty.con type) (List.map Ty.bvar (List.range decl.params))) fields).instantiate
        args effects modes ≠ .prim p
  cases fields with
  | nil =>
      change (Ty.apps (Ty.con type) (List.map Ty.bvar (List.range decl.params))).instantiate
        args effects modes ≠ .prim p
      rw [instantiate_apps]
      exact apps_ne_prim (.con type) _ p (by intro r h; cases h)
  | cons field rest =>
      intro h
      cases h

/-- A constructor's scheme is its declaration's `ctorScheme`. -/
private theorem ctorScheme_eq {sig : Signature} {type index : Nat}
    {scheme : Scheme Empty} (found : sig.ctorScheme ⟨type, index⟩ = some scheme) :
    ∃ (decl : DataDecl) (ctor : CtorDecl),
      sig.data? type = some decl ∧ decl.ctors[index]? = some ctor ∧
        scheme = decl.ctorScheme sig type ctor := by
  cases hdecl : sig.data? type with
  | none => simp [Signature.ctorScheme, hdecl] at found
  | some decl =>
      cases hfields : decl.ctors[index]? with
      | none => simp [Signature.ctorScheme, hdecl, hfields] at found
      | some ctor =>
          have hsome : sig.ctorScheme ⟨type, index⟩ = some (decl.ctorScheme sig type ctor) := by
            simp [Signature.ctorScheme, hdecl, hfields]
          rw [hsome] at found
          exact ⟨decl, ctor, rfl, hfields, (Option.some.inj found).symm⟩

/-- A constructor constant never has a primitive type. -/
private theorem ctor_ne_prim {sig : Signature} {k : Nat} {ctx : Ctx Empty} {locals : Nat}
    {eff : SemEff} {ref : CtorRef} {elaboration : Elab} {p : PrimTy}
    (typing : Typing sig k ctx locals eff (.ctor ref) elaboration (.prim p)) :
    False := by
  cases typing with
  | ctor found inst =>
      obtain ⟨decl, fields, _, _, rfl⟩ := ctorScheme_eq found
      obtain ⟨args, effects, modes, _, _, _, _, _, _, hinst⟩ := inst
      exact ctorScheme_inst_ne_prim sig decl ref.type fields args effects modes p hinst

theorem implicitPolyProgram_untypable {sig : Signature} :
    ¬ ∃ elaboration ty, Typing sig 0 [] 0 .pure implicitPolyProgram elaboration ty := by
  rintro ⟨elaboration, ty, typing⟩
  cases typing with
  | letMono rhsTyping bodyTyping =>
      obtain ⟨param, mode, effect, rhsEq⟩ := identity_type rhsTyping
      cases rhsEq
      cases bodyTyping with
      | letMono nestedRhsTyping nestedBodyTyping =>
          cases nestedRhsTyping with
          | app functionTyping argumentTyping =>
              cases argumentTyping with
              | lit =>
                  have funEq :=
                    mono_var_inv functionTyping
                      (expected := .arrow param mode effect param) (by simp)
                  have paramEq : param = (.prim .int : SemTy) :=
                    ((Ty.arrow.inj funEq).1).symm
                  cases nestedBodyTyping with
                  | app finalFunctionTyping finalArgumentTyping =>
                      have finalFunEq :=
                        mono_var_inv finalFunctionTyping
                          (expected := .arrow param mode effect param) (by simp)
                      rw [paramEq] at finalFunEq
                      cases (Ty.arrow.inj finalFunEq).1
                      exact ctor_ne_prim finalArgumentTyping

/-! ## Errors

Which error inference reports is not part of the specification; these tests
pin down the current choices, one per kind of error. -/

/-- The error `infer` reports, if any. -/
def errorOf (sig : Signature) (src : Source) : Option InferError :=
  match infer sig src with
  | .error error => some error
  | .ok _ => none

/-- `1 x`, with `x` unbound: the error is at the argument. -/
example : errorOf boolSig (.app one (.var 5) .own .pure) =
    some ⟨[.appArgument], .unboundVar⟩ := by
  decide +kernel

example : errorOf boolSig (.ctor ⟨7, 0⟩) = some ⟨[], .unknownCtor⟩ := by decide +kernel

/-- `1 < 2` without `Bool`: the error is at the operator. -/
example : errorOf listShapedSig (intLtExpr 1 2) =
    some ⟨[.appFunction, .appFunction], .noBool⟩ := by
  decide +kernel

example : errorOf boolSig hiddenBadRigidAnnotation =
    some ⟨[.letRhs], .illScopedAnnotation⟩ := by
  decide +kernel

example : errorOf boolSig emptyMatch = some ⟨[], .emptyMatch⟩ := by decide +kernel

/-- Without `Bool`, an `if` names an undeclared type. -/
example : errorOf [] ifLt = some ⟨[.matchBranch 0], .unknownType⟩ := by decide +kernel

example : errorOf listSig crossTypedMatch = some ⟨[.matchBranch 1], .foreignPattern⟩ := by
  decide +kernel

example : errorOf boolSig overboundMatch = some ⟨[.matchBranch 0], .patternArity⟩ := by
  decide +kernel

-- CHANGED: the expected type of the argument was `Char -> ?1`; inference now
-- reuses the known result type `Int` of `(+) 1` instead of inventing a fresh
-- one, so it is `Char ->{pure} Int` (and the arrows gain mode/effect fields).
/-- `1 + 'c'`: the function `(+) 1 : Int -> Int` against `Char -> ?1`. -/
example : errorOf boolSig (.app (.app (.primOp .intAdd) one .own .pure) (.lit (.char 'c')) .own .pure) =
    some ⟨[], .mismatch (.arrow (.prim .char) .borrow .pure (.prim .int))
      (.arrow (.prim .int) .borrow .pure (.prim .int)) (.clash (.prim .int) (.prim .char))⟩ := by
  decide +kernel

/-- `if 1 then True else False`: the scrutinee is at fault. -/
example : errorOf listSig ifInt =
    some ⟨[.matchScrutinee], .mismatch (.con 0) (.prim .int)
      (.clash (.prim .int) (.con 0))⟩ := by
  decide +kernel

/-- `fix f => fun x => f f`: the occurs check, at the inner application. -/
example : errorOf boolSig (.fix none (.lambda none .borrow
    (.app (.var 1) (.var 1) .own .pure))) =
    some ⟨[.fixBody, .lambdaBody], .mismatch
      (.arrow (.var 0) (.var 5) (.var 3) (.var 4)) (.var 0)
      (.occurs 0 (.arrow (.var 0) (.var 5) (.var 3) (.var 4)))⟩ := by
  decide +kernel

/-- The rigid `a` cannot escape into the outer `x`'s unknown type. -/
example : errorOf boolSig skolemEscape =
    some ⟨[.lambdaBody], .mismatch (.rigid 0) (.var 0) (.escape 0 (.rigid 0))⟩ := by
  decide +kernel

/-- The hole `h` of `forall a. h -> a -> a` could be `a` or `Bool`. -/
example : errorOf boolSig ambiguous = some ⟨[],
    .ambiguousSignature ["h"] (.arrow (.var 0) .borrow .pure
      (.arrow (.rigid 0) .borrow .pure (.rigid 0))) [0]⟩ := by decide +kernel

/-- `fun x => x`: the program's type is not determined. -/
example : errorOf [] (.lambda none .borrow (.var 0)) =
    some ⟨[], .undeterminedType (.arrow (.var 0) .borrow .pure (.var 0))⟩ := by
  decide +kernel

/-- `let f : _ -> Int = fun x => 1 in 0`: the annotation's hole is not
determined. -/
example : errorOf boolSig (.letIn (some monoHoleScheme) (.lambda none .borrow one)
    (.lit (.int 0))) =
    some ⟨[], .undeterminedAnnotation (.arrow (.var 0) .borrow .pure (.prim .int))⟩ := by
  decide +kernel

/-- A rejected program is not run. -/
example : (match evaluate boolSig emptyMatch 10 with
    | .error error => some error
    | .ok _ => none) = some (.rejected ⟨[], .emptyMatch⟩) := by
  decide +kernel

/-! ## Existential constructors

`Pack a = MkPack {s} s (s -> a)`: a value of some hidden type `s`, with a way
to turn it into an `a`. A match on `MkPack` sees `s` as a fresh rigid type
variable, and the match's result type may not mention it. -/

/-- `Pack` as declaration 1 after `Bool`. -/
def packSig : Signature :=
  [.data boolDecl,
    .data ⟨1, [⟨1, [.bvar 1, .arrow (.bvar 1) .borrow .pure (.bvar 0)]⟩], false⟩]

/-- `MkPack : forall a s. s -> (s -> a) -> Pack a`. -/
example : packSig.ctorScheme ⟨1, 0⟩ =
    some ⟨2, 0, 0, .arrow (.bvar 1) .borrow .pure
      (.arrow (.arrow (.bvar 1) .borrow .pure (.bvar 0)) .borrow .pure
        (.app (.con 1) (.bvar 0)))⟩ := by
  decide +kernel

def mkPack : Expr A := .ctor ⟨1, 0⟩

/-- A `Pack Int` hiding a `Bool`:
`MkPack True (fun b => match b with True => 1 | False => 0)`. -/
def packedBool : Source :=
  .app (.app mkPack trueExpr .own .pure)
    (.lambda none .borrow
      (.match (.var 0) [(⟨⟨0, 0⟩, 0⟩, one), (⟨⟨0, 1⟩, 0⟩, .lit (.int 0))])) .own .pure

/-- `match packedBool with MkPack s f => f s`: applying the function to the
hidden value is fine. -/
def unpackApply : Source :=
  .match packedBool [(⟨⟨1, 0⟩, 2⟩, .app (.var 0) (.var 1) .own .pure)]

#guard tyOf packSig unpackApply = some int
#guard evalOf packSig unpackApply = some (.lit (.int 1))

/-- The path and unification failure of a rejected program's mismatch. -/
def mismatchCause (sig : Signature) (src : Source) : Option (List ExprStep × UnifyError) :=
  match errorOf sig src with
  | some ⟨path, .mismatch _ _ cause⟩ => some (path, cause)
  | _ => none

/-- `match packedBool with MkPack s f => s`: returning the hidden value would
let its type escape. The match's result type is `?6`, at level 0. -/
def unpackEscape : Source :=
  .match packedBool [(⟨⟨1, 0⟩, 2⟩, .var 1)]

#guard mismatchCause packSig unpackEscape = some ([.matchBranch 0], .escape 6 (.rigid 0))

/-- `(fun y => match packedBool with MkPack s f => f y) True`: the branch
would need the outer `y : ?0` to have the hidden type. -/
def unpackLeak : Source :=
  .app (.lambda none .borrow
    (.match packedBool [(⟨⟨1, 0⟩, 2⟩, .app (.var 0) (.var 2) .own .pure)])) trueExpr .own .pure

#guard mismatchCause packSig unpackLeak =
  some ([.appFunction, .lambdaBody, .matchBranch 0], .escape 0 (.rigid 0))

end EPL.Tests
