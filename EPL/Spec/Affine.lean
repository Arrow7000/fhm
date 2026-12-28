import EPL.AffineCheck

/-!
# Checking affinity

The check decides the relation (`checkAffine_iff`): `checkAffine` accepts
exactly what `Affine` allows. At a match the relation leaves some choice in the
usages after it; the check returns the least one, which counts the fewest
variables as consumed.
-/

namespace EPL

private theorem Usage.Le.refl (usage : Usage) : Usage.Le usage usage := .inl rfl

private theorem Usage.Le.trans {a b c : Usage} (hab : Usage.Le a b) (hbc : Usage.Le b c) :
    Usage.Le a c := by
  rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨level, rfl, rfl⟩
  · exact hbc
  all_goals
    rcases hbc with rfl | ⟨h, _⟩ | ⟨_, h, _⟩
    · simp [Usage.Le]
    all_goals cases h

/-- Two ways one variable can end up have an upper bound, the join. -/
private theorem Usage.le_join {start a b : Usage} (ha : Usage.Le start a)
    (hb : Usage.Le start b) :
    Usage.Le a (Usage.join a b) ∧ Usage.Le b (Usage.join a b) ∧
      Usage.Le start (Usage.join a b) := by
  rcases ha with rfl | ⟨rfl, rfl⟩ | ⟨level, rfl, rfl⟩
  · rcases hb with rfl | ⟨rfl, rfl⟩ | ⟨level, rfl, rfl⟩
    · have : Usage.join start start = start := by
        rcases start with _ | (_ | (_ | _) | ⟨_, (_ | _)⟩) <;> rfl
      simp [this, Usage.Le]
    all_goals simp [Usage.join, Usage.Le]
  · rcases hb with rfl | ⟨_, rfl⟩ | ⟨_, h, _⟩
    · simp [Usage.join, Usage.Le]
    · simp [Usage.join, Usage.Le]
    · cases h
  · rcases hb with rfl | ⟨h, _⟩ | ⟨_, h, rfl⟩
    · simp [Usage.join, Usage.Le]
    · cases h
    · cases h
      simp [Usage.join, Usage.Le]

private theorem Usage.forall₂_le_refl : ∀ usages : List Usage, List.Forall₂ Usage.Le usages usages
  | [] => .nil
  | usage :: rest => .cons (.refl usage) (Usage.forall₂_le_refl rest)

private theorem Usage.forall₂_le_trans {a b c : List Usage}
    (hab : List.Forall₂ Usage.Le a b) (hbc : List.Forall₂ Usage.Le b c) :
    List.Forall₂ Usage.Le a c := by
  induction hab generalizing c with
  | nil => exact hbc
  | cons head _ ih =>
      cases hbc with
      | cons head' tail' => exact .cons (head.trans head') (ih tail')

private theorem Usage.forall₂_le_set {usages : List Usage} {index : Nat} {old new : Usage}
    (found : usages[index]? = some old) (le : Usage.Le old new) :
    List.Forall₂ Usage.Le usages (usages.set index new) := by
  induction usages generalizing index with
  | nil => simp at found
  | cons usage rest ih =>
      cases index with
      | zero =>
          simp at found
          subst found
          exact .cons le (Usage.forall₂_le_refl rest)
      | succ index => exact .cons (.refl usage) (ih (by simpa using found))

private theorem Usage.forall₂_le_join {start a b : List Usage}
    (ha : List.Forall₂ Usage.Le start a) (hb : List.Forall₂ Usage.Le start b) :
    List.Forall₂ Usage.Le a (List.zipWith Usage.join a b) ∧
      List.Forall₂ Usage.Le b (List.zipWith Usage.join a b) ∧
      List.Forall₂ Usage.Le start (List.zipWith Usage.join a b) := by
  induction ha generalizing b with
  | nil =>
      cases hb
      exact ⟨.nil, .nil, .nil⟩
  | cons head _ ih =>
      cases hb with
      | cons head' tail' =>
          have joined := Usage.le_join head head'
          have rest := ih tail'
          exact ⟨.cons joined.1 rest.1, .cons joined.2.1 rest.2.1, .cons joined.2.2 rest.2.2⟩

/-- Joining all the branches' results is above the usages joined into, and
above every one of the results. -/
private theorem Usage.forall₂_le_foldl_join {start acc : List Usage} {afters : List (List Usage)}
    (hacc : List.Forall₂ Usage.Le start acc)
    (hafters : ∀ after ∈ afters, List.Forall₂ Usage.Le start after) :
    let joined := afters.foldl (List.zipWith Usage.join) acc
    List.Forall₂ Usage.Le start joined ∧ List.Forall₂ Usage.Le acc joined ∧
      ∀ after ∈ afters, List.Forall₂ Usage.Le after joined := by
  induction afters generalizing acc with
  | nil => exact ⟨hacc, Usage.forall₂_le_refl acc, fun _ mem => nomatch mem⟩
  | cons head rest ih =>
      have step := Usage.forall₂_le_join hacc (hafters head List.mem_cons_self)
      have tail := ih step.2.2 (fun after mem => hafters after (List.mem_cons_of_mem _ mem))
      refine ⟨tail.1, Usage.forall₂_le_trans step.1 tail.2.1, fun after mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Usage.forall₂_le_trans step.2.1 tail.2.1
      · exact tail.2.2 after mem

private theorem Usage.isLive_live {usages : List Usage} {index : Nat}
    (live : (usages[index]?.map Usage.isLive).getD false = true) :
    ∃ usage, usages[index]? = some usage ∧ usage.Live := by
  cases found : usages[index]? with
  | none => simp [found] at live
  | some usage =>
      refine ⟨usage, rfl, ?_⟩
      rw [found] at live
      rcases usage with _ | (_ | (_ | _) | ⟨_, (_ | _)⟩) <;> trivial

private theorem viaLive_sound {usages : List Usage} {via : Via Elab}
    (live : viaLive usages via = true) : Usage.ViaLive usages via := by
  cases via with
  | pure => trivial
  | caller => trivial
  | db expr =>
      cases expr <;> first | exact Usage.isLive_live live | cases live

private theorem Usage.passAt_sound {level : Nat} {usage passed : Usage}
    (ok : usage.passAt level = .ok passed) :
    Usage.PassAt level usage passed ∧ Usage.Le usage passed := by
  rcases usage with _ | (_ | (_ | _) | ⟨level', (_ | _)⟩) <;>
    simp [Usage.passAt, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  · subst ok
    exact ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  · split at ok
    · rename_i same
      subst same
      cases ok
      exact ⟨⟨rfl, rfl⟩, .inr (.inr ⟨_, rfl, rfl⟩)⟩
    · cases ok

private theorem Except.bind_mapError_ok {ε ε' α β : Type} {first : Except ε α} {f : ε → ε'}
    {next : α → Except ε' β} {result : β}
    (ok : (first.mapError f >>= next) = .ok result) :
    ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first with
  | error => cases ok
  | ok value => exact ⟨value, rfl, ok⟩

/-- Every branch whose pattern names a constructor was checked, and what it
leaves the outer variables in is among the results. -/
private theorem checkBranches_mem {sig : Signature} {middle : List Usage}
    {branches : List (Pattern × Elab)} {start : Nat} {afters : List (List Usage)}
    (checked : checkBranches sig middle start branches = .ok afters)
    {i : Nat} {pattern : Pattern} {body : Elab} {decl : DataDecl} {ctor : CtorDecl}
    (branch : branches[i]? = some (pattern, body))
    (data : sig.data? pattern.ctor.type = some decl)
    (found : decl.ctors[pattern.ctor.index]? = some ctor) :
    ∃ bodyAfter, checkAffine sig (ctor.fieldUsages sig ++ middle) body = .ok bodyAfter ∧
      bodyAfter.drop ctor.fields.length ∈ afters := by
  induction branches generalizing start afters i with
  | nil => simp at branch
  | cons head rest ih =>
      obtain ⟨headPattern, headBody⟩ := head
      simp only [checkBranches] at checked
      cases i with
      | zero =>
          simp at branch
          obtain ⟨rfl, rfl⟩ := branch
          simp only [data, Option.bind_some, found] at checked
          obtain ⟨bodyAfter, bodyOk, restOk⟩ := Except.bind_mapError_ok checked
          refine ⟨bodyAfter, bodyOk, ?_⟩
          cases tail : checkBranches sig middle (start + 1) rest with
          | error => rw [tail] at restOk; cases restOk
          | ok restAfters =>
              rw [tail] at restOk
              cases restOk
              exact List.mem_cons_self
      | succ i =>
          have branch' : rest[i]? = some (pattern, body) := by simpa using branch
          split at checked
          · exact ih checked branch'
          · obtain ⟨bodyAfter, _, restOk⟩ := Except.bind_mapError_ok checked
            cases tail : checkBranches sig middle (start + 1) rest with
            | error => rw [tail] at restOk; cases restOk
            | ok restAfters =>
                rw [tail] at restOk
                cases restOk
                obtain ⟨found', ok', mem⟩ := ih tail branch'
                exact ⟨found', ok', List.mem_cons_of_mem _ mem⟩

/-- Every result of `checkBranches` comes from checking one of the bodies, so
it is above `middle` if checking a body only consumes. -/
private theorem checkBranches_le {sig : Signature} {middle : List Usage}
    {branches : List (Pattern × Elab)} {start : Nat} {afters : List (List Usage)}
    (bodies : ∀ branch ∈ branches, ∀ usages after,
      checkAffine sig usages branch.2 = .ok after → List.Forall₂ Usage.Le usages after)
    (checked : checkBranches sig middle start branches = .ok afters) :
    ∀ after ∈ afters, List.Forall₂ Usage.Le middle after := by
  induction branches generalizing start afters with
  | nil =>
      simp only [checkBranches] at checked
      cases checked
      exact fun _ mem => nomatch mem
  | cons head rest ih =>
      obtain ⟨headPattern, headBody⟩ := head
      have restBodies := fun branch mem => bodies branch (List.mem_cons_of_mem _ mem)
      simp only [checkBranches] at checked
      split at checked
      · exact ih restBodies checked
      · rename_i ctor _
        obtain ⟨bodyAfter, bodyOk, restOk⟩ := Except.bind_mapError_ok checked
        cases tail : checkBranches sig middle (start + 1) rest with
        | error => rw [tail] at restOk; cases restOk
        | ok restAfters =>
            rw [tail] at restOk
            cases restOk
            intro after mem
            rcases List.mem_cons.mp mem with rfl | mem
            · have dropped := List.forall₂_drop ctor.fields.length
                (bodies _ List.mem_cons_self _ _ bodyOk)
              rwa [List.drop_left' (by simp [CtorDecl.fieldUsages])] at dropped
            · exact ih restBodies tail after mem

/-- What the check accepts, the relation allows; and checking only ever
consumes: each variable's usage afterwards is above the one before. -/
private theorem checkAffine_sound_le {sig : Signature} (expr : Elab) :
    ∀ usages after, checkAffine sig usages expr = .ok after →
      Affine sig usages expr after ∧ List.Forall₂ Usage.Le usages after := by
  induction expr using Expr.induction with
  | lit literal =>
      intro usages after checked
      simp only [checkAffine] at checked
      cases checked
      exact ⟨.lit, Usage.forall₂_le_refl _⟩
  | primOp op =>
      intro usages after checked
      simp only [checkAffine] at checked
      cases checked
      exact ⟨.primOp, Usage.forall₂_le_refl _⟩
  | ctor ref =>
      intro usages after checked
      simp only [checkAffine] at checked
      cases checked
      exact ⟨.ctor, Usage.forall₂_le_refl _⟩
  | versioned value =>
      intro usages after checked
      cases value <;> simp only [checkAffine] at checked <;> cases checked
      exact ⟨.entity, Usage.forall₂_le_refl _⟩
  | var index =>
      intro usages after checked
      simp only [checkAffine] at checked
      split at checked <;> cases checked
      · exact ⟨.varFree ‹_›, Usage.forall₂_le_refl _⟩
      · exact ⟨.varConsume ‹_›, Usage.forall₂_le_set ‹_› (.inr (.inl ⟨rfl, rfl⟩))⟩
  | lambda param mode body ih =>
      intro usages after checked
      cases param with
      | none => simp only [checkAffine] at checked; cases checked
      | some paramTy =>
          simp only [checkAffine] at checked
          obtain ⟨bodyAfter, bodyOk, done⟩ := Except.bind_mapError_ok checked
          cases done
          exact ⟨.lambda (ih _ _ bodyOk).1, Usage.forall₂_le_refl _⟩
  | fix self body ih =>
      intro usages after checked
      cases self with
      | none => simp only [checkAffine] at checked; cases checked
      | some selfTy =>
          simp only [checkAffine] at checked
          obtain ⟨bodyAfter, bodyOk, done⟩ := Except.bind_mapError_ok checked
          cases done
          exact ⟨.fix (ih _ _ bodyOk).1, Usage.forall₂_le_refl _⟩
  | letIn ann rhs body ihRhs ihBody =>
      intro usages after checked
      cases ann with
      | none => simp only [checkAffine] at checked; cases checked
      | some ann =>
          simp only [checkAffine] at checked
          obtain ⟨middle, rhsOk, checked⟩ := Except.bind_mapError_ok checked
          obtain ⟨bodyAfter, bodyOk, done⟩ := Except.bind_mapError_ok checked
          cases done
          have rhsSound := ihRhs _ _ rhsOk
          have bodySound := ihBody _ _ bodyOk
          obtain ⟨affine, le⟩ := bodySound
          cases le with
          | cons _ tail =>
              exact ⟨.letIn rhsSound.1 affine, Usage.forall₂_le_trans rhsSound.2 tail⟩
  | app function argument passing via ihFunction ihArgument _ =>
      intro usages after checked
      simp only [checkAffine] at checked
      obtain ⟨middle, functionOk, checked⟩ := Except.bind_mapError_ok checked
      have functionSound := ihFunction _ _ functionOk
      split at checked
      · -- given
        obtain ⟨argumentAfter, argumentOk, checked⟩ := Except.bind_mapError_ok checked
        have argumentSound := ihArgument _ _ argumentOk
        split at checked <;> cases checked
        exact ⟨.app functionSound.1 argumentSound.1 (viaLive_sound ‹_›),
          Usage.forall₂_le_trans functionSound.2 argumentSound.2⟩
      · -- lent
        split at checked
        · rename_i live
          simp only [pure, Except.pure, bind, Except.bind] at checked
          split at checked <;> cases checked
          exact ⟨.appLent functionSound.1 (Usage.isLive_live live) (viaLive_sound ‹_›),
            functionSound.2⟩
        · cases checked
      · -- passed at a mode variable
        split at checked
        · rename_i usage found
          split at checked
          · rename_i passed ok
            simp only [pure, Except.pure, bind, Except.bind] at checked
            split at checked <;> cases checked
            have pass := Usage.passAt_sound ok
            exact ⟨.appAt functionSound.1 found pass.1 (viaLive_sound ‹_›),
              Usage.forall₂_le_trans functionSound.2 (Usage.forall₂_le_set found pass.2)⟩
          · cases checked
        · cases checked
      · cases checked
  | «match» scrutinee branches ihScrutinee ihBranches =>
      intro usages after checked
      simp only [checkAffine] at checked
      obtain ⟨middle, scrutineeOk, checked⟩ := Except.bind_mapError_ok checked
      have scrutineeSound := ihScrutinee _ _ scrutineeOk
      cases branchesOk : checkBranches sig middle 0 branches with
      | error => rw [branchesOk] at checked; cases checked
      | ok afters =>
          rw [branchesOk] at checked
          cases checked
          have results := checkBranches_le
            (fun branch mem usages after ok => (ihBranches branch mem usages after ok).2)
            branchesOk
          have joined := Usage.forall₂_le_foldl_join (Usage.forall₂_le_refl middle) results
          refine ⟨.match (branchAfter := fun i =>
              match branches[i]? with
              | some (pattern, body) =>
                  match (sig.data? pattern.ctor.type).bind (·.ctors[pattern.ctor.index]?) with
                  | some ctor =>
                      (checkAffine sig (ctor.fieldUsages sig ++ middle) body).toOption.getD []
                  | none => []
              | none => []) scrutineeSound.1 joined.1 ?_ ?_,
            Usage.forall₂_le_trans scrutineeSound.2 joined.1⟩
          · intro i pattern body decl ctor branch data found
            obtain ⟨bodyAfter, bodyOk, _⟩ := checkBranches_mem branchesOk branch data found
            simp only [branch, data, Option.bind_some, found, bodyOk, Except.toOption,
              Option.getD_some]
            exact (ihBranches _ (List.mem_of_getElem? branch) _ _ bodyOk).1
          · intro i pattern body decl ctor branch data found
            obtain ⟨bodyAfter, bodyOk, mem⟩ := checkBranches_mem branchesOk branch data found
            simp only [branch, data, Option.bind_some, found, bodyOk, Except.toOption,
              Option.getD_some]
            exact joined.2.2 _ mem

/-- The check `checkAffine` is sound for the relation `Affine`. -/
theorem checkAffine_sound {sig : Signature} {usages after : List Usage} {expr : Elab}
    (checked : checkAffine sig usages expr = .ok after) : Affine sig usages expr after :=
  (checkAffine_sound_le expr usages after checked).1

/-! ## Completeness -/

private theorem Except.mapError_bind {ε ε' α β : Type} {first : Except ε α} {f : ε → ε'}
    {next : α → Except ε' β} {value : α} (ok : first = .ok value) :
    (first.mapError f >>= next) = next value := by
  rw [ok]
  rfl

private theorem Usage.join_le {a b whole : Usage} (ha : Usage.Le a whole)
    (hb : Usage.Le b whole) : Usage.Le (Usage.join a b) whole := by
  rcases ha with rfl | ⟨rfl, rfl⟩ | ⟨level, rfl, rfl⟩
  · rcases hb with rfl | ⟨rfl, rfl⟩ | ⟨level, rfl, rfl⟩
    · have : Usage.join b b = b := by
        rcases b with _ | (_ | (_ | _) | ⟨_, (_ | _)⟩) <;> rfl
      simp [this, Usage.Le]
    all_goals simp [Usage.join, Usage.Le]
  · rcases hb with rfl | ⟨rfl, _⟩ | ⟨_, _, h⟩
    · simp [Usage.join, Usage.Le]
    · simp [Usage.join, Usage.Le]
    · cases h
  · rcases hb with rfl | ⟨_, h⟩ | ⟨_, rfl, h⟩
    · simp [Usage.join, Usage.Le]
    · cases h
    · cases h
      simp [Usage.join, Usage.Le]

private theorem Usage.forall₂_join_le {a b whole : List Usage}
    (ha : List.Forall₂ Usage.Le a whole) (hb : List.Forall₂ Usage.Le b whole) :
    List.Forall₂ Usage.Le (List.zipWith Usage.join a b) whole := by
  induction ha generalizing b with
  | nil => cases hb; exact .nil
  | cons head _ ih =>
      cases hb with
      | cons head' tail' => exact .cons (Usage.join_le head head') (ih tail')

private theorem Usage.forall₂_foldl_join_le {acc whole : List Usage} {afters : List (List Usage)}
    (hacc : List.Forall₂ Usage.Le acc whole)
    (hafters : ∀ after ∈ afters, List.Forall₂ Usage.Le after whole) :
    List.Forall₂ Usage.Le (afters.foldl (List.zipWith Usage.join) acc) whole := by
  induction afters generalizing acc with
  | nil => exact hacc
  | cons head rest ih =>
      exact ih (Usage.forall₂_join_le hacc (hafters head List.mem_cons_self))
        (fun after mem => hafters after (List.mem_cons_of_mem _ mem))

private theorem Usage.forall₂_le_get {less more : List Usage} {index : Nat} {usage : Usage}
    (le : List.Forall₂ Usage.Le less more) (found : more[index]? = some usage) :
    ∃ usage', less[index]? = some usage' ∧ Usage.Le usage' usage := by
  induction le generalizing index with
  | nil => simp at found
  | cons head _ ih =>
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found ⊢
          subst found
          exact ⟨_, rfl, head⟩
      | succ index => simpa using ih (by simpa using found)

private theorem Usage.forall₂_le_set_set {less more : List Usage} (index : Nat) (usage : Usage)
    (le : List.Forall₂ Usage.Le less more) :
    List.Forall₂ Usage.Le (less.set index usage) (more.set index usage) := by
  induction le generalizing index with
  | nil => exact .nil
  | cons head tail ih =>
      cases index with
      | zero => exact .cons (.refl _) tail
      | succ index => exact .cons head (ih index)

/-- Inside a function body it does not matter whether an outer variable has been
consumed. -/
private theorem Usage.enter_eq {less more : List Usage} (le : List.Forall₂ Usage.Le less more) :
    less.map Usage.enter = more.map Usage.enter := by
  induction le with
  | nil => rfl
  | cons head _ ih =>
      rw [List.map_cons, List.map_cons, ih]
      rcases head with rfl | ⟨rfl, rfl⟩ | ⟨level, rfl, rfl⟩ <;> rfl

private theorem Usage.Live.of_le {less more : Usage} (live : more.Live)
    (le : Usage.Le less more) : less.Live := by
  rcases le with rfl | ⟨rfl, rfl⟩ | ⟨level, rfl, rfl⟩
  · exact live
  all_goals cases live

private theorem Usage.isLive_complete {less more : List Usage} {index : Nat}
    (le : List.Forall₂ Usage.Le less more)
    (live : ∃ usage, more[index]? = some usage ∧ usage.Live) :
    (less[index]?.map Usage.isLive).getD false = true := by
  obtain ⟨usage, found, live⟩ := live
  obtain ⟨usage', found', le'⟩ := Usage.forall₂_le_get le found
  have live' := live.of_le le'
  rw [found']
  rcases usage' with _ | (_ | (_ | _) | ⟨_, (_ | _)⟩) <;> first | rfl | cases live'

private theorem viaLive_complete {less more : List Usage} {via : Via Elab}
    (le : List.Forall₂ Usage.Le less more) (live : Usage.ViaLive more via) :
    viaLive less via = true := by
  cases via with
  | pure => rfl
  | caller => rfl
  | db expr => cases expr <;> first | exact Usage.isLive_complete le live | cases live

private theorem Usage.passAt_complete {level : Nat} {usage usage' passed : Usage}
    (pass : Usage.PassAt level usage passed) (le : Usage.Le usage' usage) :
    usage'.passAt level = .ok passed := by
  rcases usage with _ | (_ | (_ | _) | ⟨level', (_ | _)⟩) <;> try cases pass
  · rcases le with rfl | ⟨_, h⟩ | ⟨_, _, h⟩
    · rfl
    all_goals cases h
  · rename_i same after
    subst same after
    rcases le with rfl | ⟨_, h⟩ | ⟨_, _, h⟩
    · simp [Usage.passAt, pure, Except.pure]
    all_goals cases h

/-- If every branch passes the check, and leaves the outer variables below
`whole`, then so does `checkBranches`. -/
private theorem checkBranches_complete {sig : Signature} {middle whole : List Usage}
    {branches : List (Pattern × Elab)} (start : Nat)
    (bodies : ∀ (i : Nat) pattern body decl ctor,
      branches[i]? = some (pattern, body) →
      sig.data? pattern.ctor.type = some decl →
      decl.ctors[pattern.ctor.index]? = some ctor →
      ∃ after, checkAffine sig (ctor.fieldUsages sig ++ middle) body = .ok after ∧
        List.Forall₂ Usage.Le (after.drop ctor.fields.length) whole) :
    ∃ afters, checkBranches sig middle start branches = .ok afters ∧
      ∀ after ∈ afters, List.Forall₂ Usage.Le after whole := by
  induction branches generalizing start with
  | nil => exact ⟨[], by simp [checkBranches, pure, Except.pure], fun _ mem => nomatch mem⟩
  | cons head rest ih =>
      obtain ⟨pattern, body⟩ := head
      obtain ⟨afters, restOk, restLe⟩ := ih (start + 1)
        (fun i pattern body decl ctor branch => bodies (i + 1) pattern body decl ctor (by simpa))
      simp only [checkBranches]
      split
      · exact ⟨afters, restOk, restLe⟩
      · rename_i ctor found
        obtain ⟨decl, data, found⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨after, bodyOk, le⟩ := bodies 0 pattern body decl ctor (by simp) data found
        refine ⟨after.drop ctor.fields.length :: afters, ?_, ?_⟩
        · rw [Except.mapError_bind bodyOk, restOk]
          rfl
        · intro result mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact le
          · exact restLe result mem

/-- What the relation allows, the check accepts, also if fewer variables were
consumed before; and it counts no more of them as consumed afterwards. -/
private theorem checkAffine_complete_le {sig : Signature} {before after : List Usage} {expr : Elab}
    (affine : Affine sig before expr after) :
    ∀ less, List.Forall₂ Usage.Le less before →
      ∃ least, checkAffine sig less expr = .ok least ∧ List.Forall₂ Usage.Le least after := by
  induction affine with
  | lit | primOp | ctor | entity =>
      intro less le
      exact ⟨less, by simp [checkAffine, pure, Except.pure], le⟩
  | varFree found =>
      intro less le
      obtain ⟨usage, found', le'⟩ := Usage.forall₂_le_get le found
      rcases le' with rfl | ⟨_, h⟩ | ⟨_, _, h⟩
      · exact ⟨less, by simp [checkAffine, found', pure, Except.pure], le⟩
      all_goals cases h
  | varConsume found =>
      intro less le
      obtain ⟨usage, found', le'⟩ := Usage.forall₂_le_get le found
      rcases le' with rfl | ⟨_, h⟩ | ⟨_, _, h⟩
      · exact ⟨_, by simp only [checkAffine, found']; rfl, Usage.forall₂_le_set_set _ _ le⟩
      all_goals cases h
  | lambda _ ih =>
      intro less le
      obtain ⟨bodyAfter, bodyOk, _⟩ := ih _ (Usage.forall₂_le_refl _)
      exact ⟨less, by simp only [checkAffine, Usage.enter_eq le]; rw [Except.mapError_bind bodyOk]; rfl, le⟩
  | fix _ ih =>
      intro less le
      obtain ⟨bodyAfter, bodyOk, _⟩ := ih _ (Usage.forall₂_le_refl _)
      exact ⟨less, by simp only [checkAffine, Usage.enter_eq le]; rw [Except.mapError_bind bodyOk]; rfl, le⟩
  | app _ _ live ihFunction ihArgument =>
      intro less le
      obtain ⟨middle, functionOk, middleLe⟩ := ihFunction _ le
      obtain ⟨least, argumentOk, leastLe⟩ := ihArgument _ middleLe
      refine ⟨least, ?_, leastLe⟩
      simp [checkAffine, functionOk, argumentOk, viaLive_complete leastLe live, Except.mapError,
        bind, Except.bind, pure, Except.pure]
  | appLent _ lent live ihFunction =>
      intro less le
      obtain ⟨least, functionOk, leastLe⟩ := ihFunction _ le
      refine ⟨least, ?_, leastLe⟩
      simp [checkAffine, functionOk, Usage.isLive_complete leastLe lent,
        viaLive_complete leastLe live, Except.mapError, bind, Except.bind, pure, Except.pure]
  | @appAt _ _ middle index _ _ passed _ _ found pass live ihFunction =>
      intro less le
      obtain ⟨middle, functionOk, middleLe⟩ := ihFunction _ le
      obtain ⟨usage, found', le'⟩ := Usage.forall₂_le_get middleLe found
      have leastLe := Usage.forall₂_le_set_set index passed middleLe
      refine ⟨_, ?_, leastLe⟩
      simp [checkAffine, functionOk, found', Usage.passAt_complete pass le',
        viaLive_complete leastLe live, Except.mapError, bind, Except.bind, pure, Except.pure]
  | letIn _ _ ihRhs ihBody =>
      intro less le
      obtain ⟨middle, rhsOk, middleLe⟩ := ihRhs _ le
      obtain ⟨least, bodyOk, leastLe⟩ := ihBody _ (.cons (.refl _) middleLe)
      cases leastLe with
      | cons _ tail =>
          exact ⟨_, by
            simp only [checkAffine]
            rw [Except.mapError_bind rhsOk, Except.mapError_bind bodyOk]
            rfl, tail⟩
  | «match» _ whole _ afters ihScrutinee ihBranches =>
      intro less le
      obtain ⟨middle, scrutineeOk, middleLe⟩ := ihScrutinee _ le
      obtain ⟨results, branchesOk, resultsLe⟩ := checkBranches_complete (sig := sig) 0
        (fun i pattern body decl ctor branch data found => by
          obtain ⟨least, bodyOk, leastLe⟩ := ihBranches i pattern body decl ctor branch data found _
            (List.rel_append (Usage.forall₂_le_refl (ctor.fieldUsages sig)) middleLe)
          exact ⟨least, bodyOk, Usage.forall₂_le_trans (List.forall₂_drop _ leastLe)
            (afters i pattern body decl ctor branch data found)⟩)
      exact ⟨_, by
          simp only [checkAffine]
          rw [Except.mapError_bind scrutineeOk, branchesOk]
          rfl,
        Usage.forall₂_foldl_join_le (Usage.forall₂_le_trans middleLe whole) resultsLe⟩

/-- `checkAffine` accepts what `Affine` allows, and counts no more variables as
consumed afterwards. -/
theorem checkAffine_complete {sig : Signature} {usages after : List Usage} {expr : Elab}
    (affine : Affine sig usages expr after) :
    ∃ least, checkAffine sig usages expr = .ok least ∧ List.Forall₂ Usage.Le least after :=
  checkAffine_complete_le affine usages (Usage.forall₂_le_refl _)

/-- **The db check decides the rules.** `checkAffine` accepts exactly the
programs that are `Affine`. -/
theorem checkAffine_iff {sig : Signature} {usages : List Usage} {expr : Elab} :
    (∃ after, checkAffine sig usages expr = .ok after) ↔ ∃ after, Affine sig usages expr after :=
  ⟨fun ⟨after, ok⟩ => ⟨after, checkAffine_sound ok⟩,
    fun ⟨_, affine⟩ => (checkAffine_complete affine).imp fun _ found => found.1⟩

end EPL
