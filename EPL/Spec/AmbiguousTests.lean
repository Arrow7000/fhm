import EPL.DbTests
import EPL.Theorems

/-!
# The definition of ambiguity, tested

`infer_complete` says that inference accepts every program with a least typing
whose signatures are `Settled` and that is not `Ambiguous`. That would say
nothing if no program that uses a db were like that. Here is one, and its
signature is only settled because of what the program reads.
-/

namespace EPL.DbTests

/-- `forall v. Person v ->{_} Int`: the hole is the function's effect. -/
def getAgeSignature : PolyAnn Template :=
  ⟨1, 0, 0, .arrow (personT (.rigid 0)) .borrow (.var "e") intT⟩

/-- `fun p => p.age`. -/
def getAge : Source := lam (age (.var 0))

/-- `let getAge : forall v. Person v ->{_} Int = fun p => p.age in 0`. -/
def getAgeProgram : Source := .letIn (some getAgeSignature) getAge (int 0)

/-- What `getAge`'s one call looks like, whatever its hole is. -/
private def ageCall (effect : SemEff) : SemCall :=
  { mode := .borrow
    effect := .reads (.rigid 0)
    argumentTy := Ty.entity 4 (.rigid 0)
    argumentVar := some true
    lendable := true
    locals := [some (Ty.entity 4 (.rigid 0))]
    eff := effect }

/-- The checks of `getAge`, up to what is not determined without looking at
them: the effect, the notes and the lambda's mode. -/
private def getAgeChecks (effect : SemEff) (note : Note) (mode : SemMode) : Checks :=
  ⟨[(ageCall effect, note)], [(.instantiation, [.rigid 0]), (.instantiation, [])],
    [(.borrow, mode, Ty.entity 4 (.rigid 0))]⟩

/-- Every loose typing of `getAge` at its signature has the same type, up to the
effect, and the same checks. -/
private theorem getAge_loose {ctx : Ctx Empty} {locals : Nat} {eff : SemEff} {ty : SemTy}
    {elaboration : Elab} {checks : Checks} (fits : getAgeSignature.Fits 0 ty)
    (typed : LooseTyping sig 1 ctx locals eff getAge elaboration checks ty) :
    ∃ effect, ty = .arrow (Ty.entity 4 (.rigid 0)) .borrow effect (.prim .int) ∧
      ∃ note mode, checks = getAgeChecks effect note mode := by
  obtain ⟨⟨holes, effectHoles, modeHoles, rfl⟩, -⟩ := fits
  refine ⟨effectHoles "e", rfl, ?_⟩
  generalize shape : getAgeSignature.body.bind holes effectHoles modeHoles = ty at typed
  have shape : Ty.arrow (Ty.entity 4 (.rigid 0)) .borrow (effectHoles "e") (.prim .int) = ty :=
    shape
  cases typed with
  | lambda _ _ _ _ body =>
      cases shape
      cases body with
      | app function argument =>
          cases argument with
          | var found instance' =>
              cases found
              obtain ⟨effects, modes, length, -, -, -, -, -, rfl⟩ := instance'
              obtain rfl := List.eq_nil_of_length_eq_zero length
              cases function with
              | primOp found instance' =>
                  have scheme : (PrimOp.db (.field 4 0)).scheme sig = some
                      ⟨1, 0, 0, .arrow (Ty.entity 4 (.bvar 0)) .borrow (.reads (.bvar 0))
                        (.prim .int)⟩ := by decide
                  rw [scheme] at found
                  cases found
                  obtain ⟨_, _, count, _, _, _, _, _, same⟩ := instance'
                  obtain ⟨version, rfl⟩ := List.length_eq_one_iff.mp count
                  obtain ⟨domain, rfl, rfl, -⟩ := Ty.arrow.inj same
                  obtain ⟨-, rfl⟩ := Ty.app.inj domain
                  exact ⟨_, _, rfl⟩

/-- Whatever `getAge` is said to read, its call is answered by the caller: its
only local is a person. -/
private theorem ageCall_answer {effect : SemEff} {via : Via Nat}
    (answered : (ageCall effect).AnsweredBy via) : via = .caller := by
  cases answered with
  | pure isPure => cases isPure
  | @caught version index _ catches =>
      have found := catches.1
      cases index with
      | zero => cases found
      | succ => simp [ageCall] at found
  | caller => rfl

/-- **The hole is settled by the read.** The types alone would let `getAge` claim
to read anything (or nothing). But only its caller can have the db for
`p.age`, so in a contested set of loose typings that read has to be right, and
then the hole is `v`. -/
theorem getAge_settled {ctx : Ctx Empty} {locals : Nat} {eff : SemEff} :
    Settled sig 0 ctx locals eff getAgeSignature getAge
      ⟨1, 0, 0, .arrow (Ty.entity 4 (.bvar 0)) .borrow (.reads (.bvar 0)) (.prim .int)⟩ := by
  refine .inr ?_
  rintro ⟨family, right, _, members, rightTyped, -, contested, other, _, annTy, mem, fits, typed,
    differs⟩
  apply differs
  obtain ⟨effect, rfl, _, _, rfl⟩ := getAge_loose fits typed
  have rightFits : getAgeSignature.Fits 0
      (.arrow (Ty.entity 4 (.rigid 0)) .borrow (.reads (.rigid 0)) (.prim .int)) := by
    refine ⟨⟨fun _ => .prim .unit, fun _ => .reads (.rigid 0), fun _ => .borrow, rfl⟩, ?_⟩
    simp [Ty.WF, Ty.Scoped, Ty.entity, Eff.Scoped, Mode.Scoped, getAgeSignature]
  obtain ⟨_, -, _, _, rfl⟩ := getAge_loose rightFits rightTyped
  rcases contested.reading 0 _ rfl with all | ⟨_, mem', _, found, _, _, first, second, ne⟩
  · obtain ⟨_, reads⟩ := all _ mem _ rfl
    cases reads with
    | pure isPure => cases isPure
    | caught reads catches =>
        cases ageCall_answer (.caught (call := ageCall effect) reads catches)
    | ambient same =>
        obtain rfl : Eff.reads (.rigid 0) = effect := same
        rfl
  · obtain ⟨_, _, _, _, fits', typed'⟩ := members _ mem'
    obtain ⟨_, -, _, _, rfl⟩ := getAge_loose fits' typed'
    cases found
    exact absurd ((ageCall_answer first).trans (ageCall_answer second).symm) ne

private theorem person_same :
    ¬ OwnsDifferently (Ty.entity 4 (.rigid 0)) (Ty.entity 4 (.rigid 0)) := by
  intro owns
  cases owns with
  | function inner => cases inner
  | argument inner => cases inner

/-- The program is not ambiguous, whatever its typing. -/
theorem getAge_unambiguous {result : InferenceResult} :
    ¬ Ambiguous sig 0 [] getAgeProgram result := by
  -- Every loose typing has these checks.
  have shape : ∀ {elaboration checks ty},
      LooseTyping sig 0 [] 0 .pure getAgeProgram elaboration checks ty →
      ∃ effect note mode, checks = ⟨[], [(.annotation,
        [.arrow (Ty.entity 4 (.rigid 0)) .borrow effect (.prim .int)])], []⟩ ++
          getAgeChecks effect note mode ++ .empty := by
    intro elaboration checks ty typed
    cases typed with
    | letPoly fits rhs body =>
        obtain ⟨effect, rfl, note, mode, rfl⟩ := getAge_loose fits rhs
        cases body with
        | lit => exact ⟨effect, note, mode, rfl⟩
  rintro ⟨family, right, members, rightTyped, -, -, other, mem, clash⟩
  obtain ⟨effect, note, mode, rfl⟩ := shape rightTyped
  obtain ⟨_, _, otherTyped⟩ := members other mem
  obtain ⟨effect', note', mode', rfl⟩ := shape otherTyped
  have only : ∀ {index call effect note mode},
      Checks.call? (⟨[], [(.annotation, [.arrow (Ty.entity 4 (.rigid 0)) .borrow effect
        (.prim .int)])], []⟩ ++ getAgeChecks effect note mode ++ .empty) index = some call →
        call = ageCall effect := by
    intro index call effect note mode found
    cases index with
    | zero => cases found; rfl
    | succ => cases found
  cases clash with
  | read first second _ differs =>
      obtain ⟨_, _, one, two, ne⟩ := differs
      obtain rfl := only first
      obtain rfl := only second
      exact ne ((ageCall_answer one).trans (ageCall_answer two).symm)
  | owned first second owns =>
      obtain rfl := only first
      exact owns trivial
  | lent first second _ differs =>
      obtain rfl := only first
      obtain rfl := only second
      exact differs rfl
  | @lambda index _ _ _ _ first second _ differs =>
      cases index with
      | zero => cases first; cases second; exact differs rfl
      | succ => cases first
  | @param index _ _ _ _ first second differs =>
      cases index with
      | zero => cases first; cases second; exact person_same differs
      | succ => cases first
  | @type index position _ _ first second differs =>
      match index, position with
      | 0, 0 =>
          cases first
          cases second
          cases differs with
          | here owns => exact owns trivial
          | domain inner => exact person_same inner
          | codomain inner => cases inner
      | 0, _ + 1 => cases first
      | 1, 0 => cases first; cases second; cases differs
      | 1, _ + 1 => cases first
      | 2, _ => cases first
      | _ + 3, _ => cases first

end EPL.DbTests
