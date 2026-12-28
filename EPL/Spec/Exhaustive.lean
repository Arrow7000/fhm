import EPL.Spec.Syntax
import EPL.Runtime

/-!
# Exhaustiveness

The check agrees with the relation. Exhaustiveness only depends on the shape of
a program, so it carries over from a source program to its elaboration and to
and from its erasure; and it survives evaluation, so progress can be applied
after every step.
-/

namespace EPL

variable {A B : Type}

/-- The check `Signature.covers` decides the relation `Signature.Covers`. -/
private theorem Signature.covers_iff {sig : Signature} {patterns : List CtorRef} :
    sig.covers patterns = true ↔ sig.Covers patterns := by
  rw [Signature.covers, List.all_eq_true]
  constructor
  · intro covered pattern mem decl found index inRange
    have patternCovered := covered pattern mem
    rw [found, List.all_eq_true] at patternCovered
    exact List.contains_iff_mem.mp
      (patternCovered index (List.mem_range.mpr inRange))
  · intro covered pattern mem
    cases found : sig[pattern.type]? with
    | none => rfl
    | some decl =>
        cases decl with
        | entity decl => rfl
        | data decl =>
            change (List.range decl.ctors.length).all
              (fun index => patterns.contains ⟨pattern.type, index⟩) = true
            rw [List.all_eq_true]
            intro index inRange
            exact List.contains_iff_mem.mpr
              (covered pattern mem decl found index (List.mem_range.mp inRange))

/-- `Expr.exhaustiveBranches` accepts exactly the lists whose branch bodies
are exhaustive. -/
private theorem Expr.exhaustiveBranches_eq_true {sig : Signature}
    {branches : List (Pattern × Expr A)} :
    Expr.exhaustiveBranches sig branches = true ↔
      ∀ branch ∈ branches, branch.2.exhaustive sig = true := by
  induction branches with
  | nil => simp [Expr.exhaustiveBranches]
  | cons branch rest ih =>
      obtain ⟨pattern, body⟩ := branch
      simp only [Expr.exhaustiveBranches, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨bodyExhaustive, restExhaustive⟩ next nextMem
        rcases List.mem_cons.mp nextMem with rfl | nextMem
        · exact bodyExhaustive
        · exact restExhaustive next nextMem
      · intro allExhaustive
        exact ⟨allExhaustive (pattern, body) (by simp),
          fun next nextMem => allExhaustive next (List.mem_cons_of_mem _ nextMem)⟩

/-- The check decides the relation. -/
theorem Expr.exhaustive_iff {sig : Signature} {expr : Expr A} :
    expr.exhaustive sig = true ↔ Exhaustive sig expr := by
  induction expr using Expr.induction with
  | lit literal => exact ⟨fun _ => .lit, fun _ => rfl⟩
  | primOp op => exact ⟨fun _ => .primOp, fun _ => rfl⟩
  | ctor ref => exact ⟨fun _ => .ctor, fun _ => rfl⟩
  | var index => exact ⟨fun _ => .var, fun _ => rfl⟩
  | versioned value => exact ⟨fun _ => .versioned, fun _ => rfl⟩
  | lambda param mode body ih =>
      simp only [Expr.exhaustive]
      exact ⟨fun bodyExhaustive => .lambda (ih.mp bodyExhaustive),
        fun exhaustive => by cases exhaustive with | lambda bodyExhaustive => exact ih.mpr bodyExhaustive⟩
  | app function argument passing via functionIh argumentIh viaIh =>
      cases via with
      | db db =>
          simp only [Expr.exhaustive, Bool.and_eq_true]
          exact ⟨fun ⟨⟨functionExhaustive, argumentExhaustive⟩, dbExhaustive⟩ =>
              .app (functionIh.mp functionExhaustive) (argumentIh.mp argumentExhaustive)
                (by intro db' h; cases h; exact viaIh db rfl |>.mp dbExhaustive),
            fun exhaustive => by
              cases exhaustive with
              | app functionExhaustive argumentExhaustive viaExhaustive =>
                  exact ⟨⟨functionIh.mpr functionExhaustive, argumentIh.mpr argumentExhaustive⟩,
                    (viaIh db rfl).mpr (viaExhaustive db rfl)⟩⟩
      | _ =>
          simp only [Expr.exhaustive, Bool.and_eq_true]
          exact ⟨fun ⟨functionExhaustive, argumentExhaustive⟩ =>
              .app (functionIh.mp functionExhaustive) (argumentIh.mp argumentExhaustive)
                (by intro db h; cases h),
            fun exhaustive => by
              cases exhaustive with
              | app functionExhaustive argumentExhaustive _ =>
                  exact ⟨functionIh.mpr functionExhaustive, argumentIh.mpr argumentExhaustive⟩⟩
  | letIn ann rhs body rhsIh bodyIh =>
      simp only [Expr.exhaustive, Bool.and_eq_true]
      exact ⟨fun ⟨rhsExhaustive, bodyExhaustive⟩ =>
          .letIn (rhsIh.mp rhsExhaustive) (bodyIh.mp bodyExhaustive),
        fun exhaustive => by
          cases exhaustive with
          | letIn rhsExhaustive bodyExhaustive =>
              exact ⟨rhsIh.mpr rhsExhaustive, bodyIh.mpr bodyExhaustive⟩⟩
  | fix self body ih =>
      simp only [Expr.exhaustive]
      exact ⟨fun bodyExhaustive => .fix (ih.mp bodyExhaustive),
        fun exhaustive => by cases exhaustive with | fix bodyExhaustive => exact ih.mpr bodyExhaustive⟩
  | «match» scrutinee branches scrutineeIh branchIhs =>
      have branchesIff : Expr.exhaustiveBranches sig branches = true ↔
          ∀ branch ∈ branches, Exhaustive sig branch.2 := by
        rw [Expr.exhaustiveBranches_eq_true]
        constructor
        · intro allExhaustive branch branchMem
          exact (branchIhs branch branchMem).mp (allExhaustive branch branchMem)
        · intro allExhaustive branch branchMem
          exact (branchIhs branch branchMem).mpr (allExhaustive branch branchMem)
      simp only [Expr.exhaustive, Bool.and_eq_true, scrutineeIh, branchesIff,
        Signature.covers_iff]
      exact ⟨fun ⟨⟨scrutineeExhaustive, branchesExhaustive⟩, covers⟩ =>
          .match scrutineeExhaustive branchesExhaustive covers,
        fun exhaustive => by
          cases exhaustive with
          | «match» scrutineeExhaustive branchesExhaustive covers =>
              exact ⟨⟨scrutineeExhaustive, branchesExhaustive⟩, covers⟩⟩

instance (sig : Signature) (expr : Expr A) : Decidable (Exhaustive sig expr) :=
  decidable_of_iff _ Expr.exhaustive_iff

/-- Erasure keeps every match and its patterns. -/
theorem Exhaustive.erase {sig : Signature} {expr : Expr A} (exhaustive : Exhaustive sig expr) :
    Exhaustive sig expr.erase := by
  induction exhaustive with
  | lit => exact .lit
  | primOp => exact .primOp
  | ctor => exact .ctor
  | var => exact .var
  | lambda _ ih => exact .lambda ih
  | app functionExh argumentExh viaExh functionIh argumentIh viaIh =>
      rename_i function argument via passing
      cases via with
      | db db =>
          simp only [Expr.erase]
          exact .app functionIh argumentIh (by intro db' h; cases h; exact viaIh db rfl)
      | _ =>
          simp only [Expr.erase]
          exact .app functionIh argumentIh (by intro db h; cases h)
  | letIn _ _ rhsIh bodyIh => exact .letIn rhsIh bodyIh
  | fix _ ih => exact .fix ih
  | «match» _ branchesExhaustive covers scrutineeIh branchIhs =>
      simp only [Expr.erase, Expr.eraseBranches_eq]
      refine .match scrutineeIh ?_ ?_
      · intro branch branchMem
        obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp branchMem
        exact branchIhs original originalMem
      · simpa only [List.map_map, Function.comp_def] using covers
  | versioned => exact .versioned

/-- Erasure changes no match and no pattern, so an expression with an
exhaustive erasure is exhaustive. -/
theorem Exhaustive.of_erase {sig : Signature} {expr : Expr A}
    (exhaustive : Exhaustive sig expr.erase) : Exhaustive sig expr := by
  induction expr using Expr.induction with
  | lit => exact .lit
  | primOp => exact .primOp
  | ctor => exact .ctor
  | var => exact .var
  | lambda _ _ _ ih =>
      simp only [Expr.erase] at exhaustive
      cases exhaustive with
      | lambda bodyExhaustive => exact .lambda (ih bodyExhaustive)
  | app function argument passing via functionIh argumentIh viaIh =>
      cases via with
      | db db =>
          simp only [Expr.erase] at exhaustive
          cases exhaustive with
          | app functionExhaustive argumentExhaustive viaExhaustive =>
              exact .app (functionIh functionExhaustive) (argumentIh argumentExhaustive)
                (by intro db' h; cases h; exact viaIh db rfl (viaExhaustive _ rfl))
      | _ =>
          simp only [Expr.erase] at exhaustive
          cases exhaustive with
          | app functionExhaustive argumentExhaustive _ =>
              exact .app (functionIh functionExhaustive) (argumentIh argumentExhaustive)
                (by intro db h; cases h)
  | letIn _ _ _ rhsIh bodyIh =>
      simp only [Expr.erase] at exhaustive
      cases exhaustive with
      | letIn rhsExhaustive bodyExhaustive =>
          exact .letIn (rhsIh rhsExhaustive) (bodyIh bodyExhaustive)
  | fix _ _ ih =>
      simp only [Expr.erase] at exhaustive
      cases exhaustive with
      | fix bodyExhaustive => exact .fix (ih bodyExhaustive)
  | «match» scrutinee branches scrutineeIh branchIhs =>
      simp only [Expr.erase, Expr.eraseBranches_eq] at exhaustive
      cases exhaustive with
      | «match» scrutineeExhaustive branchesExhaustive covers =>
          refine .match (scrutineeIh scrutineeExhaustive) ?_ ?_
          · intro branch branchMem
            exact branchIhs branch branchMem
              (branchesExhaustive _ (List.mem_map_of_mem branchMem))
          · simpa only [List.map_map, Function.comp_def] using covers
  | versioned => exact .versioned

mutual
/-- The same tree, ignoring annotations, lambda modes and the notes on
applications: what a source program and its elaboration share. -/
def Expr.sameShape : Expr A → Expr B → Prop
  | .lit literal, .lit literal' => literal = literal'
  | .primOp op, .primOp op' => op = op'
  | .ctor ref, .ctor ref' => ref = ref'
  | .var index, .var index' => index = index'
  | .lambda _ _ body, .lambda _ _ body' => body.sameShape body'
  | .app function argument _ _, .app function' argument' _ _ =>
      function.sameShape function' ∧ argument.sameShape argument'
  | .letIn _ rhs body, .letIn _ rhs' body' => rhs.sameShape rhs' ∧ body.sameShape body'
  | .fix _ body, .fix _ body' => body.sameShape body'
  | .match scrutinee branches, .match scrutinee' branches' =>
      scrutinee.sameShape scrutinee' ∧ Expr.sameShapeBranches branches branches'
  | .versioned value, .versioned value' => value = value'
  | _, _ => False

/-- `Expr.sameShape` on branch lists: the same patterns, with bodies of the
same shape. -/
def Expr.sameShapeBranches : List (Pattern × Expr A) → List (Pattern × Expr B) → Prop
  | [], [] => True
  | (pattern, body) :: rest, (pattern', body') :: rest' =>
      pattern = pattern' ∧ body.sameShape body' ∧ Expr.sameShapeBranches rest rest'
  | _, _ => False
end

mutual
/-- Every db that an application's note reads through is a variable, as in an
elaborated program. -/
def Expr.NotesAreVars : Expr A → Prop
  | .lit _ | .primOp _ | .ctor _ | .var _ | .versioned _ => True
  | .lambda _ _ body | .fix _ body => body.NotesAreVars
  | .app function argument _ .pure | .app function argument _ .caller =>
      function.NotesAreVars ∧ argument.NotesAreVars
  | .app function argument _ (.db db) =>
      function.NotesAreVars ∧ argument.NotesAreVars ∧ ∃ index, db = .var index
  | .letIn _ rhs body => rhs.NotesAreVars ∧ body.NotesAreVars
  | .match scrutinee branches => scrutinee.NotesAreVars ∧ Expr.NotesAreVarsBranches branches

/-- `Expr.NotesAreVars` on every branch body. -/
def Expr.NotesAreVarsBranches : List (Pattern × Expr A) → Prop
  | [] => True
  | (_, body) :: rest => body.NotesAreVars ∧ Expr.NotesAreVarsBranches rest
end

/-- Branch lists of the same shape have the same patterns, and each body on
the right has the shape of one on the left. -/
private theorem Expr.sameShapeBranches_spec {branches : List (Pattern × Expr A)}
    {branches' : List (Pattern × Expr B)} (same : Expr.sameShapeBranches branches branches') :
    branches.map (·.1) = branches'.map (·.1) ∧
      ∀ branch' ∈ branches', ∃ branch ∈ branches, branch.2.sameShape branch'.2 := by
  induction branches generalizing branches' with
  | nil =>
      cases branches' with
      | nil => simp
      | cons => simp [Expr.sameShapeBranches] at same
  | cons branch rest ih =>
      obtain ⟨pattern, body⟩ := branch
      cases branches' with
      | nil => simp [Expr.sameShapeBranches] at same
      | cons branch' rest' =>
          obtain ⟨pattern', body'⟩ := branch'
          simp only [Expr.sameShapeBranches] at same
          obtain ⟨rfl, sameBody, sameRest⟩ := same
          obtain ⟨patterns, bodies⟩ := ih sameRest
          refine ⟨by simp [patterns], fun next nextMem => ?_⟩
          rcases List.mem_cons.mp nextMem with rfl | nextMem
          · exact ⟨(pattern, body), by simp, sameBody⟩
          · obtain ⟨original, originalMem, sameOriginal⟩ := bodies next nextMem
            exact ⟨original, List.mem_cons_of_mem _ originalMem, sameOriginal⟩

private theorem Expr.notesAreVars_of_mem {branches : List (Pattern × Expr A)}
    (vars : Expr.NotesAreVarsBranches branches) :
    ∀ branch ∈ branches, branch.2.NotesAreVars := by
  induction branches with
  | nil => simp
  | cons branch rest ih =>
      obtain ⟨pattern, body⟩ := branch
      simp only [Expr.NotesAreVarsBranches] at vars
      intro next nextMem
      rcases List.mem_cons.mp nextMem with rfl | nextMem
      · exact vars.1
      · exact ih vars.2 next nextMem

/-- Exhaustiveness only depends on the shape, given that the dbs in the other
expression's notes are variables. -/
theorem Exhaustive.of_sameShape {sig : Signature} {expr : Expr A} {expr' : Expr B}
    (same : expr.sameShape expr') (exhaustive : Exhaustive sig expr)
    (viaClosed : expr'.NotesAreVars) : Exhaustive sig expr' := by
  induction exhaustive generalizing expr' with
  | lit => cases expr' <;> simp [Expr.sameShape] at same; exact .lit
  | primOp => cases expr' <;> simp [Expr.sameShape] at same; exact .primOp
  | ctor => cases expr' <;> simp [Expr.sameShape] at same; exact .ctor
  | var => cases expr' <;> simp [Expr.sameShape] at same; exact .var
  | versioned => cases expr' <;> simp [Expr.sameShape] at same; exact .versioned
  | lambda _ ih =>
      cases expr' <;> simp only [Expr.sameShape] at same
      simp only [Expr.NotesAreVars] at viaClosed
      exact .lambda (ih same viaClosed)
  | app _ _ _ functionIh argumentIh _ =>
      cases expr' <;> simp only [Expr.sameShape] at same
      rename_i function' argument' passing' via'
      cases via' with
      | db db =>
          simp only [Expr.NotesAreVars] at viaClosed
          obtain ⟨functionVars, argumentVars, index, rfl⟩ := viaClosed
          exact .app (functionIh same.1 functionVars) (argumentIh same.2 argumentVars)
            (by intro db' h; cases h; exact .var)
      | _ =>
          simp only [Expr.NotesAreVars] at viaClosed
          exact .app (functionIh same.1 viaClosed.1) (argumentIh same.2 viaClosed.2)
            (by intro db h; cases h)
  | letIn _ _ rhsIh bodyIh =>
      cases expr' <;> simp only [Expr.sameShape] at same
      simp only [Expr.NotesAreVars] at viaClosed
      exact .letIn (rhsIh same.1 viaClosed.1) (bodyIh same.2 viaClosed.2)
  | fix _ ih =>
      cases expr' <;> simp only [Expr.sameShape] at same
      simp only [Expr.NotesAreVars] at viaClosed
      exact .fix (ih same viaClosed)
  | «match» _ _ covers scrutineeIh branchIhs =>
      cases expr' <;> simp only [Expr.sameShape] at same
      simp only [Expr.NotesAreVars] at viaClosed
      obtain ⟨patterns, bodies⟩ := Expr.sameShapeBranches_spec same.2
      refine .match (scrutineeIh same.1 viaClosed.1) ?_ ?_
      · intro branch' branchMem
        obtain ⟨branch, mem, sameBody⟩ := bodies branch' branchMem
        exact branchIhs branch mem sameBody (Expr.notesAreVars_of_mem viaClosed.2 _ branchMem)
      · have ctors := congrArg (List.map Pattern.ctor) patterns
        simp only [List.map_map, Function.comp_def] at ctors
        rwa [← ctors]

/-- Shifting keeps every match and its patterns. -/
theorem Exhaustive.shift {sig : Signature} {expr : Expr A} (exhaustive : Exhaustive sig expr)
    (cutoff amount : Nat) : Exhaustive sig (expr.shift cutoff amount) := by
  induction exhaustive generalizing cutoff with
  | lit => exact .lit
  | primOp => exact .primOp
  | ctor => exact .ctor
  | var => exact .var
  | lambda _ ih => exact .lambda (ih (cutoff + 1))
  | app functionExh argumentExh viaExh functionIh argumentIh viaIh =>
      rename_i function argument via passing
      cases via with
      | db db =>
          simp only [Expr.shift]
          exact .app (functionIh cutoff) (argumentIh cutoff)
            (by intro db' h; cases h; exact viaIh db rfl cutoff)
      | _ =>
          simp only [Expr.shift]
          exact .app (functionIh cutoff) (argumentIh cutoff) (by intro db h; cases h)
  | letIn _ _ rhsIh bodyIh => exact .letIn (rhsIh cutoff) (bodyIh (cutoff + 1))
  | fix _ ih => exact .fix (ih (cutoff + 1))
  | «match» _ branchesExhaustive covers scrutineeIh branchIhs =>
      simp only [Expr.shift, Expr.shiftBranches_eq]
      refine .match (scrutineeIh cutoff) ?_ ?_
      · intro branch branchMem
        obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp branchMem
        exact branchIhs original originalMem (cutoff + original.1.binders)
      · simpa only [List.map_map, Function.comp_def] using covers
  | versioned => exact .versioned

/-- Substituting an exhaustive value into an exhaustive term. -/
theorem Exhaustive.substAt {sig : Signature} {expr value : Expr A}
    (exhaustive : Exhaustive sig expr) (valueExhaustive : Exhaustive sig value) (depth : Nat) :
    Exhaustive sig (expr.substAt depth value) := by
  induction exhaustive generalizing depth with
  | lit => exact .lit
  | primOp => exact .primOp
  | ctor => exact .ctor
  | var =>
      simp only [Expr.substAt]
      split_ifs
      · exact .var
      · exact valueExhaustive.shift 0 depth
      · exact .var
  | lambda _ ih => exact .lambda (ih (depth + 1))
  | app functionExh argumentExh viaExh functionIh argumentIh viaIh =>
      rename_i function argument via passing
      cases via with
      | db db =>
          simp only [Expr.substAt]
          exact .app (functionIh depth) (argumentIh depth)
            (by intro db' h; cases h; exact viaIh db rfl depth)
      | _ =>
          simp only [Expr.substAt]
          exact .app (functionIh depth) (argumentIh depth) (by intro db h; cases h)
  | letIn _ _ rhsIh bodyIh => exact .letIn (rhsIh depth) (bodyIh (depth + 1))
  | fix _ ih => exact .fix (ih (depth + 1))
  | «match» _ branchesExhaustive covers scrutineeIh branchIhs =>
      simp only [Expr.substAt, Expr.substAtBranches_eq]
      refine .match (scrutineeIh depth) ?_ ?_
      · intro branch branchMem
        obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp branchMem
        exact branchIhs original originalMem (depth + original.1.binders)
      · simpa only [List.map_map, Function.comp_def] using covers
  | versioned => exact .versioned

/-- Substituting exhaustive values into an exhaustive body is exhaustive. -/
private theorem Expr.substMany_exhaustive {sig : Signature} {body : Expr A}
    {values : List (Expr A)} (bodyExhaustive : Exhaustive sig body)
    (valuesExhaustive : ∀ value ∈ values, Exhaustive sig value) :
    Exhaustive sig (body.substMany values) := by
  induction values generalizing body with
  | nil => simpa [Expr.substMany] using bodyExhaustive
  | cons value rest ih =>
      exact ih (Exhaustive.substAt bodyExhaustive (valuesExhaustive value (by simp)) _)
        fun next nextMem => valuesExhaustive next (by simp [nextMem])

/-- The fields of an exhaustive expression's spine are exhaustive. -/
private theorem Exhaustive.spine {sig : Signature} {expr : Expr A} (exhaustive : Exhaustive sig expr) :
    Exhaustive sig expr.spine.1 ∧ ∀ field ∈ expr.spine.2, Exhaustive sig field := by
  induction exhaustive with
  | lit => exact ⟨.lit, by simp [Expr.spine]⟩
  | primOp => exact ⟨.primOp, by simp [Expr.spine]⟩
  | ctor => exact ⟨.ctor, by simp [Expr.spine]⟩
  | var => exact ⟨.var, by simp [Expr.spine]⟩
  | versioned => exact ⟨.versioned, by simp [Expr.spine]⟩
  | lambda bodyExhaustive ih =>
      exact ⟨.lambda bodyExhaustive, by simp [Expr.spine]⟩
  | app functionExhaustive argumentExhaustive _ functionIh argumentIh _ =>
      simp only [Expr.spine]
      refine ⟨functionIh.1, ?_⟩
      intro field fieldMem
      rcases List.mem_append.mp fieldMem with fieldMem | fieldMem
      · exact functionIh.2 field fieldMem
      · rw [List.mem_singleton] at fieldMem
        subst fieldMem
        exact argumentExhaustive
  | letIn rhsExhaustive bodyExhaustive rhsIh bodyIh =>
      exact ⟨.letIn rhsExhaustive bodyExhaustive, by simp [Expr.spine]⟩
  | fix bodyExhaustive ih =>
      exact ⟨.fix bodyExhaustive, by simp [Expr.spine]⟩
  | «match» scrutineeExhaustive branchesExhaustive covers scrutineeIh branchIhs =>
      exact ⟨.match scrutineeExhaustive branchesExhaustive covers, by simp [Expr.spine]⟩

/-- A successful primitive operation produces an exhaustive expression. -/
private theorem Exhaustive.eval {sig : Signature} {op : PrimOp} {left right : PrimLit}
    {result : Expr A} (eval : op.eval left right = some result) :
    Exhaustive sig result := by
  cases op <;> cases left <;> cases right <;>
    simp [PrimOp.eval] at eval
  all_goals
    first
    | subst result; exact .lit
    | subst result; exact .ctor

/-! ## The `via` db and retagging

An application's `via` db is part of the expression, so exhaustiveness covers
it. `Expr.retag` only changes the version tags of entity and db values, which
exhaustiveness does not see. -/

/-- `Expr.retag` on a branch list, as a map. -/
private theorem Expr.retagBranches_eq (tag : VersionTag) (branches : List (Pattern × Expr A)) :
    Expr.retagBranches tag branches =
      branches.map (fun branch => (branch.1, branch.2.retag tag)) := by
  induction branches with
  | nil => rfl
  | cons branch rest ih =>
      obtain ⟨pattern, body⟩ := branch
      simp [Expr.retagBranches, ih]

/-- Retagging keeps every match and its patterns. -/
private theorem Expr.retag_exhaustive {sig : Signature} {expr : Expr A}
    (exhaustive : Exhaustive sig expr) (tag : VersionTag) :
    Exhaustive sig (Expr.retag tag expr) := by
  induction exhaustive generalizing tag with
  | lit => simp only [Expr.retag]; exact .lit
  | primOp => simp only [Expr.retag]; exact .primOp
  | ctor => simp only [Expr.retag]; exact .ctor
  | var => simp only [Expr.retag]; exact .var
  | lambda _ ih => simp only [Expr.retag]; exact .lambda (ih tag)
  | app functionExh argumentExh viaExh functionIh argumentIh viaIh =>
      rename_i function argument via passing
      cases via with
      | db db =>
          simp only [Expr.retag]
          exact .app (functionIh tag) (argumentIh tag)
            (by intro db' h; cases h; exact viaIh db rfl tag)
      | _ =>
          simp only [Expr.retag]
          exact .app (functionIh tag) (argumentIh tag) (by intro db h; cases h)
  | letIn _ _ rhsIh bodyIh =>
      simp only [Expr.retag]
      exact .letIn (rhsIh tag) (bodyIh tag)
  | fix _ ih => simp only [Expr.retag]; exact .fix (ih tag)
  | «match» _ branchesExhaustive covers scrutineeIh branchIhs =>
      simp only [Expr.retag, Expr.retagBranches_eq]
      refine .match (scrutineeIh tag) ?_ ?_
      · intro branch branchMem
        obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp branchMem
        exact branchIhs original originalMem tag
      · simpa only [List.map_map, Function.comp_def] using covers
  | versioned =>
      rename_i value
      cases value with
      | entity entity row version => simp only [Expr.retag]; exact .versioned
      | db version => simp only [Expr.retag]; exact .versioned

/-- One unfolding of `Eval.foldRows`. -/
private theorem foldRows_succ (entity : DeclId) (tag : VersionTag) (n : Nat)
    (function init : Expr A) :
    Eval.foldRows entity tag (n + 1) function init =
      .call (.call function (.versioned (.entity entity n tag)))
        (Eval.foldRows entity tag n function init) := by
  simp only [Eval.foldRows, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- `foldRows` of exhaustive data is exhaustive. -/
private theorem Exhaustive.foldRows {sig : Signature} {entity : DeclId} {tag : VersionTag}
    {count : Nat} {function init : Expr A}
    (functionExhaustive : Exhaustive sig function)
    (initExhaustive : Exhaustive sig init) :
    Exhaustive sig (Eval.foldRows entity tag count function init) := by
  induction count with
  | zero => simpa [Eval.foldRows] using initExhaustive
  | succ n ih =>
      rw [foldRows_succ]
      exact .app (.app functionExhaustive .versioned (by intro db h; cases h)) ih
        (by intro db h; cases h)

/-- Every value held by the store is exhaustive. A field read returns one. -/
def DbStore.Exhaustive (sig : Signature) (store : DbStore A) : Prop :=
  ∀ (entity : DeclId) (row : RowId) (column : ColumnIndex) (value : Expr A),
    store.column? entity row column = some value → EPL.Exhaustive sig value

/-- Exhaustiveness survives a step, provided the store's values are
exhaustive. Proof: induction on the step; `beta`/`letValue`/`fixUnfold` by
`Exhaustive.substAt`;
`matchCtor` because the taken branch and the scrutinee's fields are exhaustive
(substituting exhaustive values into an exhaustive body is exhaustive);
`field` because the stored value is exhaustive and retagging keeps it so;
`fold`/`persist` because they build applications from exhaustive pieces. -/
theorem Exhaustive.step {sig : Signature} {store store' : DbStore A} {expr next : Expr A}
    (stored : DbStore.Exhaustive sig store)
    (exhaustive : Exhaustive sig expr) (step : Eval.Step store expr store' next) :
    Exhaustive sig next := by
  revert exhaustive stored
  induction step with
  | beta value =>
      intro stored exhaustive
      cases exhaustive with
      | app lambdaExhaustive argumentExhaustive _ =>
          cases lambdaExhaustive with
          | lambda bodyExhaustive =>
              simpa only [Expr.subst1] using
                Exhaustive.substAt bodyExhaustive argumentExhaustive 0
  | appFunction step ih =>
      intro stored exhaustive
      cases exhaustive with
      | app functionExhaustive argumentExhaustive viaExhaustive =>
          exact .app (ih stored functionExhaustive) argumentExhaustive viaExhaustive
  | appArgument value step ih =>
      intro stored exhaustive
      cases exhaustive with
      | app functionExhaustive argumentExhaustive viaExhaustive =>
          exact .app functionExhaustive (ih stored argumentExhaustive) viaExhaustive
  | primOp eval =>
      intro stored exhaustive
      cases exhaustive with
      | app outerExhaustive _ _ =>
          cases outerExhaustive with
          | app operatorExhaustive _ _ =>
              cases operatorExhaustive with
              | primOp => exact Exhaustive.eval eval
  | field htag hcolumn =>
      intro stored exhaustive
      cases exhaustive with
      | app operatorExhaustive argumentExhaustive _ =>
          cases operatorExhaustive with
          | primOp =>
              exact Expr.retag_exhaustive (stored _ _ _ _ hcolumn) _
  | id =>
      intro stored exhaustive
      cases exhaustive with
      | app operatorExhaustive argumentExhaustive _ =>
          cases operatorExhaustive with
          | primOp => exact .lit
  | fold htag hinit hfunction =>
      intro stored exhaustive
      cases exhaustive with
      | app outerExhaustive functionExhaustive _ =>
          cases outerExhaustive with
          | app middleExhaustive initExhaustive _ =>
              cases middleExhaustive with
              | app operatorExhaustive _ _ =>
                  cases operatorExhaustive with
                  | primOp => exact Exhaustive.foldRows functionExhaustive initExhaustive
  | persist htag hvalue hpersist =>
      intro stored exhaustive
      exact .app .ctor .versioned (by intro db h; cases h)
  | matchScrutinee step ih =>
      intro stored exhaustive
      cases exhaustive with
      | «match» scrutineeExhaustive branchesExhaustive covers =>
          exact .match (ih stored scrutineeExhaustive) branchesExhaustive covers
  | matchCtor value spine find =>
      intro stored exhaustive
      cases exhaustive with
      | «match» scrutineeExhaustive branchesExhaustive covers =>
          have fieldsExhaustive := (Exhaustive.spine scrutineeExhaustive).2
          rw [spine] at fieldsExhaustive
          obtain ⟨_, _, mem⟩ := Expr.findBranch_mem find
          exact Expr.substMany_exhaustive (branchesExhaustive _ mem) fieldsExhaustive
  | letRhs step ih =>
      intro stored exhaustive
      cases exhaustive with
      | letIn rhsExhaustive bodyExhaustive =>
          exact .letIn (ih stored rhsExhaustive) bodyExhaustive
  | letValue value =>
      intro stored exhaustive
      cases exhaustive with
      | letIn rhsExhaustive bodyExhaustive =>
          simpa only [Expr.subst1] using
            Exhaustive.substAt bodyExhaustive rhsExhaustive 0
  | fixUnfold =>
      intro stored exhaustive
      cases exhaustive with
      | fix bodyExhaustive =>
          simpa only [Expr.subst1] using
            Exhaustive.substAt bodyExhaustive (.fix bodyExhaustive) 0

private theorem DbStore.column?_of_lookups {store : DbStore A} {entity : DeclId}
    {rows : List (List (Expr A))} {row : RowId} {items : List (Expr A)}
    {column : ColumnIndex} {value : Expr A}
    (hrows : store.rows[entity]? = some rows)
    (hrow : rows[row]? = some items)
    (hitem : items[column]? = some value) :
    store.column? entity row column = some value := by
  simp [DbStore.column?, hrows, hrow, hitem]

private theorem DbStore.column?_set_other {store : DbStore A} {entity : DeclId} {row : RowId}
    {column : ColumnIndex} {value : Expr A} {e : DeclId} {r : RowId} {c : ColumnIndex}
    (he : e ≠ entity) :
    (store.set entity row column value).column? e r c = store.column? e r c := by
  unfold DbStore.set DbStore.column?
  rw [List.getElem?_modify_ne (fun rows => rows.modify row (·.set column value)) store.rows
    (Ne.symm he)]

private theorem DbStore.column?_set_other_row {store : DbStore A} {entity : DeclId} {row : RowId}
    {column : ColumnIndex} {value : Expr A} {r : RowId} {c : ColumnIndex}
    {rows : List (List (Expr A))}
    (hrows : store.rows[entity]? = some rows) (hr : r ≠ row) :
    (store.set entity row column value).column? entity r c = store.column? entity r c := by
  unfold DbStore.set DbStore.column?
  rw [List.getElem?_modify_eq, hrows]
  rw [show ((fun rows => rows.modify row (·.set column value)) <$> some rows) =
    some (rows.modify row (·.set column value)) from rfl]
  change ((rows.modify row (·.set column value))[r]? >>= fun item => item[c]?) =
    (rows[r]? >>= fun item => item[c]?)
  rw [List.getElem?_modify_ne (fun items => items.set column value) rows (Ne.symm hr)]

private theorem DbStore.column?_set_same {store : DbStore A} {entity : DeclId} {row : RowId}
    {column : ColumnIndex} {value : Expr A} {c : ColumnIndex}
    {rows : List (List (Expr A))} {items : List (Expr A)}
    (hrows : store.rows[entity]? = some rows) (hrow : rows[row]? = some items) :
    (store.set entity row column value).column? entity row c = (items.set column value)[c]? := by
  unfold DbStore.set DbStore.column?
  rw [List.getElem?_modify_eq, hrows]
  rw [show ((fun rows => rows.modify row (·.set column value)) <$> some rows) =
    some (rows.modify row (·.set column value)) from rfl]
  change ((rows.modify row (·.set column value))[row]? >>= fun item => item[c]?) =
    (items.set column value)[c]?
  rw [List.getElem?_modify_eq, hrow]
  change (some (items.set column value) >>= fun item => item[c]?) =
    (items.set column value)[c]?
  rfl

private theorem DbStore.column?_set_same_none {store : DbStore A} {entity : DeclId} {row : RowId}
    {column : ColumnIndex} {value : Expr A} {c : ColumnIndex}
    {rows : List (List (Expr A))}
    (hrows : store.rows[entity]? = some rows) (hrow : rows[row]? = none) :
    (store.set entity row column value).column? entity row c = none := by
  unfold DbStore.set DbStore.column?
  rw [List.getElem?_modify_eq, hrows]
  rw [show ((fun rows => rows.modify row (·.set column value)) <$> some rows) =
    some (rows.modify row (·.set column value)) from rfl]
  change ((rows.modify row (·.set column value))[row]? >>= fun item => item[c]?) = none
  rw [List.getElem?_modify_eq, hrow]
  rfl

private theorem DbStore.column?_set_none {store : DbStore A} {entity : DeclId} {row : RowId}
    {column : ColumnIndex} {value : Expr A} {r : RowId} {c : ColumnIndex}
    (hrows : store.rows[entity]? = none) :
    (store.set entity row column value).column? entity r c = none := by
  unfold DbStore.set DbStore.column?
  rw [List.getElem?_modify_eq, hrows]
  rw [show ((fun rows => rows.modify row (·.set column value)) <$>
    (none : Option (List (List (Expr A))))) = none from rfl]
  rfl

private theorem DbStore.exhaustive_set {sig : Signature} {store : DbStore A}
    (exhaustive : EPL.DbStore.Exhaustive sig store)
    {entity : DeclId} {row : RowId} {column : ColumnIndex} {value : Expr A}
    (valueExhaustive : EPL.Exhaustive sig value) :
    EPL.DbStore.Exhaustive sig (store.set entity row column value) := by
  intro e r c w hw
  by_cases he : e = entity
  · subst he
    cases hrows : store.rows[e]? with
    | none =>
        rw [DbStore.column?_set_none hrows] at hw
        simp at hw
    | some rows =>
        by_cases hr : r = row
        · subst hr
          cases hrow : rows[r]? with
          | none =>
              rw [DbStore.column?_set_same_none hrows hrow] at hw
              simp at hw
          | some items =>
              rw [DbStore.column?_set_same hrows hrow] at hw
              rw [List.getElem?_set] at hw
              by_cases hc : column = c
              · rw [if_pos hc] at hw
                by_cases hlen : column < items.length
                · rw [if_pos hlen] at hw
                  simp only [Option.some.injEq] at hw
                  subst hw
                  exact valueExhaustive
                · rw [if_neg hlen] at hw
                  simp at hw
              · rw [if_neg hc] at hw
                exact exhaustive e r c w (DbStore.column?_of_lookups hrows hrow hw)
        · rw [DbStore.column?_set_other_row hrows hr] at hw
          exact exhaustive e r c w hw
  · rw [DbStore.column?_set_other he] at hw
    exact exhaustive e r c w hw


private theorem DbStore.exhaustive_insert {sig : Signature} {store : DbStore A}
    (exhaustive : EPL.DbStore.Exhaustive sig store)
    {entity : DeclId} {values : List (Expr A)}
    (valuesExhaustive : ∀ value ∈ values, EPL.Exhaustive sig value) :
    EPL.DbStore.Exhaustive sig (store.insert entity values) := by
  intro e r c w hw
  unfold DbStore.insert at hw
  dsimp only at hw
  unfold DbStore.column? at hw
  by_cases he : e = entity
  · subst he
    by_cases hentity : e < store.rows.length
    · rw [if_pos hentity] at hw
      rw [List.getElem?_modify_eq] at hw
      have hrows : store.rows[e]? = some store.rows[e] :=
        List.getElem?_eq_some_iff.mpr ⟨hentity, rfl⟩
      rw [hrows] at hw
      rw [show ((fun items => items ++ [values]) <$> some store.rows[e]) =
        some (store.rows[e] ++ [values]) from rfl] at hw
      change ((store.rows[e] ++ [values])[r]? >>= fun row => row[c]?) = some w at hw
      rw [List.getElem?_append] at hw
      by_cases hr : r < (store.rows[e]).length
      · rw [if_pos hr] at hw
        change ((store.rows[e])[r]? >>= fun row => row[c]?) = some w at hw
        cases hrow : (store.rows[e])[r]? with
        | none => simp [hrow] at hw
        | some item =>
            rw [hrow] at hw
            change item[c]? = some w at hw
            exact exhaustive e r c w (DbStore.column?_of_lookups hrows hrow hw)
      · rw [if_neg hr] at hw
        change ((([values] : List (List (Expr A)))[r - (store.rows[e]).length]?) >>=
          fun row => row[c]?) = some w at hw
        cases hk : r - (store.rows[e]).length with
        | zero =>
            rw [hk, show ([values] : List (List (Expr A)))[0]? = some values from
              List.getElem?_cons_zero] at hw
            change values[c]? = some w at hw
            exact valuesExhaustive w (List.mem_iff_getElem?.mpr ⟨c, hw⟩)
        | succ j =>
            rw [hk, show ([values] : List (List (Expr A)))[j + 1]? = none from by
              rw [List.getElem?_cons_succ]; rfl] at hw
            simp at hw
    · rw [if_neg hentity] at hw
      have hsome : (store.rows ++ List.replicate (e + 1 - store.rows.length) [])[e]?
          = some [] := by
        rw [List.getElem?_append, if_neg hentity, List.getElem?_replicate,
          if_pos (Nat.sub_lt_sub_right (Nat.le_of_not_lt hentity) (Nat.lt_succ_self e))]
      rw [List.getElem?_modify_eq, hsome] at hw
      change ((([values] : List (List (Expr A)))[r]?) >>= fun row => row[c]?) = some w at hw
      cases r with
      | zero =>
          rw [show ([values] : List (List (Expr A)))[0]? = some values from
            List.getElem?_cons_zero] at hw
          change values[c]? = some w at hw
          exact valuesExhaustive w (List.mem_iff_getElem?.mpr ⟨c, hw⟩)
      | succ j =>
          rw [show ([values] : List (List (Expr A)))[j + 1]? = none from by
            rw [List.getElem?_cons_succ]; rfl] at hw
          simp at hw
  · rw [List.getElem?_modify_ne (fun items => items ++ [values])
      (if entity < store.rows.length then store.rows
        else store.rows ++ List.replicate (entity + 1 - store.rows.length) [])
      (Ne.symm he)] at hw
    by_cases hentity : entity < store.rows.length
    · rw [if_pos hentity] at hw
      cases hrows : store.rows[e]? with
      | none =>
          rw [hrows] at hw
          simp at hw
      | some items =>
          rw [hrows] at hw
          change (items[r]? >>= fun row => row[c]?) = some w at hw
          cases hrow : items[r]? with
          | none => simp [hrow] at hw
          | some item =>
              rw [hrow] at hw
              change item[c]? = some w at hw
              exact exhaustive e r c w (DbStore.column?_of_lookups hrows hrow hw)
    · rw [if_neg hentity] at hw
      rw [List.getElem?_append] at hw
      by_cases hee : e < store.rows.length
      · rw [if_pos hee] at hw
        have hrows : store.rows[e]? = some store.rows[e] :=
          List.getElem?_eq_some_iff.mpr ⟨hee, rfl⟩
        rw [hrows] at hw
        change ((store.rows[e])[r]? >>= fun row => row[c]?) = some w at hw
        cases hrow : (store.rows[e])[r]? with
        | none => simp [hrow] at hw
        | some item =>
            rw [hrow] at hw
            change item[c]? = some w at hw
            exact exhaustive e r c w (DbStore.column?_of_lookups hrows hrow hw)
      · rw [if_neg hee, List.getElem?_replicate] at hw
        by_cases hindex : e - store.rows.length < entity + 1 - store.rows.length
        · rw [if_pos hindex] at hw
          change (([ ] : List (List (Expr A)))[r]? >>= fun row => row[c]?) = some w at hw
          simp at hw
        · rw [if_neg hindex] at hw
          simp at hw

private theorem DbStore.exhaustive_applyDraft {sig : Signature} {store : DbStore A} {draft : Expr A}
    (stored : EPL.DbStore.Exhaustive sig store) (exhaustive : EPL.Exhaustive sig draft) :
    ∀ result, store.applyDraft draft = some result → EPL.DbStore.Exhaustive sig result := by
  revert stored exhaustive
  refine DbStore.applyDraft.induct
    (motive := fun st e => EPL.DbStore.Exhaustive sig st → EPL.Exhaustive sig e →
      ∀ result, st.applyDraft e = some result → EPL.DbStore.Exhaustive sig result)
    ?_ ?_ ?_ ?_ ?_ store draft
  · intro st entity column entity' row tag passing via value passing₁ via₁ hcond hstored hexhaustive
      result hfound
    simp only [DbStore.applyDraft] at hfound
    rw [if_pos hcond] at hfound
    simp only [Option.some.injEq] at hfound
    subst hfound
    cases hexhaustive with
    | app _ valueExhaustive _ =>
        exact DbStore.exhaustive_set hstored valueExhaustive
  · intro st entity column entity' row tag passing via value passing₁ via₁ hcond hstored hexhaustive
      result hfound
    simp only [DbStore.applyDraft] at hfound
    rw [if_neg hcond] at hfound
    simp at hfound
  · intro st first passing via second passing₁ via₁ ihFirst ihSecond hstored hexhaustive result hfound
    simp only [DbStore.applyDraft] at hfound
    cases hexhaustive with
    | app innerExhaustive secondExhaustive _ =>
        cases innerExhaustive with
        | app _ firstExhaustive _ =>
            cases hfirst : st.applyDraft first with
            | none => simp [hfirst] at hfound
            | some middle =>
                simp only [hfirst] at hfound
                exact ihSecond middle (ihFirst hstored firstExhaustive middle hfirst)
                  secondExhaustive result hfound
  · intro st draft hnotAssign hnotAndThen entity values hspine hstored hexhaustive result hfound
    simp only [DbStore.applyDraft] at hfound
    rw [hspine] at hfound
    simp only [Option.some.injEq] at hfound
    subst hfound
    exact DbStore.exhaustive_insert hstored (by
      intro value hvalue
      exact (Exhaustive.spine hexhaustive).2 value (by rw [hspine]; exact hvalue))
  · intro st draft hnotAssign hnotAndThen hnotInsert hstored hexhaustive result hfound
    simp only [DbStore.applyDraft] at hfound
    simp at hfound

private theorem DbStore.exhaustive_persist {sig : Signature} {store store' : DbStore A}
    {draft : Expr A}
    (stored : EPL.DbStore.Exhaustive sig store) (exhaustive : EPL.Exhaustive sig draft)
    (hpersist : store.persist draft = some store') :
    EPL.DbStore.Exhaustive sig store' := by
  unfold DbStore.persist at hpersist
  cases happly : store.applyDraft draft with
  | none => simp [happly] at hpersist
  | some applied =>
      simp only [happly] at hpersist
      change some { applied with current := store.fresh, fresh := store.fresh + 1 } =
        some store' at hpersist
      simp only [Option.some.injEq] at hpersist
      subst hpersist
      exact DbStore.exhaustive_applyDraft stored exhaustive applied happly

/-- A step preserves the store's exhaustive values, given an exhaustive
expression. Only `persist` changes the store; the values it writes are
subexpressions of the exhaustive draft. -/
theorem DbStore.exhaustive_step {sig : Signature} {store store' : DbStore A}
    {expr next : Expr A}
    (stored : EPL.DbStore.Exhaustive sig store) (exhaustive : EPL.Exhaustive sig expr)
    (step : Eval.Step store expr store' next) :
    EPL.DbStore.Exhaustive sig store' := by
  revert stored exhaustive
  induction step with
  | beta value =>
      intro stored exhaustive
      exact stored
  | appFunction step ih =>
      intro stored exhaustive
      cases exhaustive with
      | app functionExhaustive _ _ => exact ih stored functionExhaustive
  | appArgument value step ih =>
      intro stored exhaustive
      cases exhaustive with
      | app _ argumentExhaustive _ => exact ih stored argumentExhaustive
  | primOp eval =>
      intro stored exhaustive
      exact stored
  | field htag hcolumn =>
      intro stored exhaustive
      exact stored
  | id =>
      intro stored exhaustive
      exact stored
  | fold htag hinit hfunction =>
      intro stored exhaustive
      exact stored
  | persist htag hvalue hpersist =>
      intro stored exhaustive
      cases exhaustive with
      | app outerExhaustive _ _ =>
          cases outerExhaustive with
          | app _ draftExhaustive _ =>
              exact DbStore.exhaustive_persist stored draftExhaustive hpersist
  | matchScrutinee step ih =>
      intro stored exhaustive
      cases exhaustive with
      | «match» scrutineeExhaustive _ _ => exact ih stored scrutineeExhaustive
  | matchCtor value spine find =>
      intro stored exhaustive
      exact stored
  | letRhs step ih =>
      intro stored exhaustive
      cases exhaustive with
      | letIn rhsExhaustive _ => exact ih stored rhsExhaustive
  | letValue value =>
      intro stored exhaustive
      exact stored
  | fixUnfold =>
      intro stored exhaustive
      exact stored
end EPL
