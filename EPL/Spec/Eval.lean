import EPL.Runtime

/-!
# The evaluator

`Eval.step?` computes exactly the `Eval.Step` relation, which is
deterministic, and values are exactly the expressions `isValue` accepts.
None of this mentions types.
-/

namespace EPL
namespace Eval

variable {A : Type}

/-! ## Spine facts -/

/-- The spine is its head and its arguments. -/
private theorem spine_eta (expr : Expr A) : expr.spine = (expr.spine.1, expr.spine.2) := by
  cases expr.spine
  rfl

/-- Every argument on a value's spine is itself a value. -/
private theorem Value.mem_spine {expr : Expr A} (value : Value expr) :
    ∀ arg ∈ expr.spine.2, Value arg := by
  cases value with
  | lit => intro arg h; simp [Expr.spine] at h
  | primOp hspine _ _ hall =>
      intro arg h
      rw [hspine] at h
      exact hall arg h
  | draft hspine _ hall =>
      intro arg h
      rw [hspine] at h
      exact hall arg h
  | lambda => intro arg h; simp [Expr.spine] at h
  | ctor hspine hall =>
      intro arg h
      rw [hspine] at h
      exact hall arg h
  | versioned => intro arg h; simp [Expr.spine] at h

/-- The fields of an application's constructor spine are the arguments of the
function's spine together with the argument. -/
private theorem mem_spine_app {f a : Expr A} {passing : SemMode} {via : Via (Expr A)}
    {ref : CtorRef} {fields : List (Expr A)}
    (hspine : (Expr.app f a passing via).spine = (.ctor ref, fields)) :
    arg ∈ fields ↔ arg ∈ f.spine.2 ∨ arg = a := by
  have hsnd : f.spine.2 ++ [a] = fields := by simpa using congrArg Prod.snd hspine
  rw [← hsnd, List.mem_append, List.mem_singleton]

/-- If an application's spine is a constructor spine whose fields are values,
the function part is itself a value. -/
private theorem Value.of_app_spine {f a : Expr A} {passing : SemMode} {via : Via (Expr A)}
    {ref : CtorRef} {fields : List (Expr A)}
    (hspine : (Expr.app f a passing via).spine = (.ctor ref, fields))
    (hall : ∀ field ∈ fields, Value field) : Value f := by
  have hfst : f.spine.1 = .ctor ref := by simpa using congrArg Prod.fst hspine
  have hsnd : f.spine.2 ++ [a] = fields := by simpa using congrArg Prod.snd hspine
  refine Value.ctor (fields := f.spine.2) (ref := ref) ?_ ?_
  · rw [spine_eta, hfst]
  · intro field hfield
    exact hall field (by rw [← hsnd]; exact List.mem_append_left _ hfield)

/-- An application of a constructor-spined value to a value is a value. -/
private theorem Value.of_app_ctor {f a : Expr A} {passing : SemMode} {via : Via (Expr A)}
    {ref : CtorRef}
    (hf : Value f) (ha : Value a) (hfst : f.spine.1 = .ctor ref) :
    Value (.app f a passing via) := by
  have hspine : (Expr.app f a passing via).spine = (.ctor ref, f.spine.2 ++ [a]) := by
    rw [spine_eta]
    show (f.spine.1, f.spine.2 ++ [a]) = (.ctor ref, f.spine.2 ++ [a])
    rw [hfst]
  refine Value.ctor hspine ?_
  intro field hfield
  rcases List.mem_append.mp hfield with hfield | hfield
  · exact Value.mem_spine hf field hfield
  · rw [List.mem_singleton] at hfield
    subst hfield
    exact ha

/-- Applying a partial operator value to a value is a value, provided the
application is still partial. -/
private theorem Value.of_app_primOp {f a : Expr A} {passing : SemMode} {via : Via (Expr A)}
    {op : PrimOp} {arity : Nat}
    (hfst : f.spine.1 = .primOp op) (harity : op.arity = some arity)
    (hlen : f.spine.2.length + 1 < arity) (hf : Value f) (ha : Value a) :
    Value (.app f a passing via) := by
  have hspine : (Expr.app f a passing via).spine = (.primOp op, f.spine.2 ++ [a]) := by
    rw [spine_eta]
    show (f.spine.1, f.spine.2 ++ [a]) = (.primOp op, f.spine.2 ++ [a])
    rw [hfst]
  refine Value.primOp hspine harity ?_ ?_
  · simpa using hlen
  · intro o ho
    rw [List.mem_append, List.mem_singleton] at ho
    rcases ho with ho | rfl
    · exact Value.mem_spine hf o ho
    · exact ha

/-- Applying a draft-builder value to a value is a value. -/
private theorem Value.of_app_draft {f a : Expr A} {passing : SemMode} {via : Via (Expr A)}
    {op : PrimOp} (hfst : f.spine.1 = .primOp op) (harity : op.arity = none)
    (hf : Value f) (ha : Value a) : Value (.app f a passing via) := by
  have hspine : (Expr.app f a passing via).spine = (.primOp op, f.spine.2 ++ [a]) := by
    rw [spine_eta]
    show (f.spine.1, f.spine.2 ++ [a]) = (.primOp op, f.spine.2 ++ [a])
    rw [hfst]
  refine Value.draft hspine harity ?_
  intro o ho
  rw [List.mem_append, List.mem_singleton] at ho
  rcases ho with ho | rfl
  · exact Value.mem_spine hf o ho
  · exact ha

/-- The function part of a value application is a value. -/
private theorem Value.of_app_left {f a : Expr A} {passing : SemMode} {via : Via (Expr A)}
    (value : Value (.app f a passing via)) : Value f := by
  cases value with
  | primOp hspine harity hlen hall =>
      rename_i operands arity op
      have hfst : f.spine.1 = .primOp op := by simpa using congrArg Prod.fst hspine
      have hsnd : f.spine.2 ++ [a] = operands := by simpa using congrArg Prod.snd hspine
      have hlen' : f.spine.2.length < arity := by
        have h : (f.spine.2 ++ [a]).length = operands.length := by rw [hsnd]
        simp only [List.length_append, List.length_singleton] at h
        omega
      refine Value.primOp (by rw [spine_eta, hfst] :
        f.spine = (.primOp op, f.spine.2)) harity hlen' ?_
      · intro o ho
        exact hall o (by rw [← hsnd]; exact List.mem_append_left _ ho)
  | draft hspine harity hall =>
      rename_i operands op
      have hfst : f.spine.1 = .primOp op := by simpa using congrArg Prod.fst hspine
      have hsnd : f.spine.2 ++ [a] = operands := by simpa using congrArg Prod.snd hspine
      refine Value.draft (by rw [spine_eta, hfst] :
        f.spine = (.primOp op, f.spine.2)) harity ?_
      · intro o ho
        exact hall o (by rw [← hsnd]; exact List.mem_append_left _ ho)
  | ctor hspine hall => exact Value.of_app_spine hspine hall

/-- The argument part of a value application is a value. -/
private theorem Value.of_app_right {f a : Expr A} {passing : SemMode} {via : Via (Expr A)}
    (value : Value (.app f a passing via)) : Value a :=
  Value.mem_spine value a (by simp [Expr.spine])

/-- An application whose constructor spine is known passes the `isValue` check
as soon as its two parts do. -/
private theorem isValue_app_of_ctor_spine {f a : Expr A} {passing : SemMode}
    {via : Via (Expr A)} {ref : CtorRef} {fields : List (Expr A)}
    (hspine : (Expr.app f a passing via).spine = (.ctor ref, fields))
    (hf : isValue f = true) (ha : isValue a = true) : isValue (.app f a passing via) = true := by
  have hfst : f.spine.1 = .ctor ref := by simpa using congrArg Prod.fst hspine
  have hspinef : f.spine = (.ctor ref, f.spine.2) := by rw [spine_eta, hfst]
  simp only [isValue, hf, ha, Bool.true_and]
  rw [hspinef]

/-- An application whose operator spine is a partial operator passes the
`isValue` check as soon as its two parts do. -/
private theorem isValue_app_of_primOp_spine {f a : Expr A} {passing : SemMode}
    {via : Via (Expr A)} {op : PrimOp} {arity : Nat}
    (hfst : f.spine.1 = .primOp op) (harity : op.arity = some arity)
    (hlen : f.spine.2.length + 1 < arity)
    (hf : isValue f = true) (ha : isValue a = true) : isValue (.app f a passing via) = true := by
  have hspinef : f.spine = (.primOp op, f.spine.2) := by rw [spine_eta, hfst]
  simp only [isValue, hf, ha, Bool.true_and]
  rw [hspinef]
  dsimp only
  rw [harity]
  exact decide_eq_true hlen

/-- An application whose operator spine is a draft builder passes the
`isValue` check as soon as its two parts do. -/
private theorem isValue_app_of_draft_spine {f a : Expr A} {passing : SemMode}
    {via : Via (Expr A)} {op : PrimOp}
    (hfst : f.spine.1 = .primOp op) (harity : op.arity = none)
    (hf : isValue f = true) (ha : isValue a = true) : isValue (.app f a passing via) = true := by
  have hspinef : f.spine = (.primOp op, f.spine.2) := by rw [spine_eta, hfst]
  simp only [isValue, hf, ha, Bool.true_and]
  rw [hspinef]
  dsimp only
  rw [harity]

/-- Values pass the `isValue` check. -/
private theorem isValue_of_value {expr : Expr A} (value : Value expr) : isValue expr = true := by
  induction expr using Expr.induction with
  | lit _ =>
      cases value with
      | lit => rfl
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | primOp op =>
      cases value with
      | primOp _ _ _ _ => rfl
      | draft _ _ _ => rfl
      | ctor hspine _ => simp [Expr.spine] at hspine
  | ctor ref =>
      cases value with
      | ctor _ _ => rfl
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
  | var i =>
      cases value with
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | lambda param mode body ih =>
      cases value with
      | lambda => rfl
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | letIn ann rhs body ihr ihb =>
      cases value with
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | fix self body ih =>
      cases value with
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | «match» scrutinee branches ih ihs =>
      cases value with
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | versioned value' =>
      cases value with
      | versioned => rfl
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | app f a passing via ihf iha ihvia =>
      cases value with
      | primOp hspine harity hlen hall =>
          rename_i operands arity op
          have hvalue : Value (.app f a passing via) := .primOp hspine harity hlen hall
          have hfst : f.spine.1 = .primOp op := by simpa using congrArg Prod.fst hspine
          have hsnd : f.spine.2 ++ [a] = operands := by simpa using congrArg Prod.snd hspine
          have hlen' : f.spine.2.length + 1 < arity := by
            have h : (f.spine.2 ++ [a]).length = operands.length := by rw [hsnd]
            simp only [List.length_append, List.length_singleton] at h
            omega
          exact isValue_app_of_primOp_spine hfst harity hlen'
            (ihf (Value.of_app_left hvalue)) (iha (Value.of_app_right hvalue))
      | draft hspine harity hall =>
          rename_i operands op
          have hvalue : Value (.app f a passing via) := .draft hspine harity hall
          have hfst : f.spine.1 = .primOp op := by simpa using congrArg Prod.fst hspine
          exact isValue_app_of_draft_spine hfst harity
            (ihf (Value.of_app_left hvalue)) (iha (Value.of_app_right hvalue))
      | ctor hspine hall =>
          have hvalue : Value (.app f a passing via) := .ctor hspine hall
          exact isValue_app_of_ctor_spine hspine
            (ihf (Value.of_app_left hvalue)) (iha (Value.of_app_right hvalue))

/-- An operator with a computable value has arity two. -/
private theorem PrimOp.arity_of_eval {op : PrimOp} {left right : PrimLit} {result : Expr A}
    (h : op.eval left right = some result) : op.arity = some 2 := by
  cases op with
  | intAdd => rfl
  | intSub => rfl
  | intLt => rfl
  | charLt => rfl
  | db d => simp [PrimOp.eval] at h

/-- Every operator with an arity has a positive one. -/
private theorem PrimOp.arity_pos {op : PrimOp} {arity : Nat} (h : op.arity = some arity) :
    0 < arity := by
  cases op with
  | intAdd => simp [PrimOp.arity] at h; omega
  | intSub => simp [PrimOp.arity] at h; omega
  | intLt => simp [PrimOp.arity] at h; omega
  | charLt => simp [PrimOp.arity] at h; omega
  | db d =>
      cases d <;> simp [PrimOp.arity] at h <;> omega

/-- An expression whose spine head is a saturated operator is not a value. -/
private theorem not_value_of_primOp_spine {expr : Expr A} {op : PrimOp} {arity : Nat}
    (value : Value expr) (hfst : expr.spine.1 = .primOp op)
    (harity : op.arity = some arity) (hlen : arity ≤ expr.spine.2.length) :
    False := by
  cases value with
  | lit => simp [Expr.spine] at hfst
  | lambda => simp [Expr.spine] at hfst
  | versioned => simp [Expr.spine] at hfst
  | primOp hspine' harity' hlen' _ =>
      rename_i operands' arity' op' hall'
      rw [hspine'] at hfst
      injection hfst with hop
      cases hop
      rw [hspine'] at hlen
      dsimp only at hlen
      have har : arity = arity' := by
        rw [harity] at harity'
        exact Option.some.inj harity'
      omega
  | draft hspine' harity' _ =>
      rename_i operands' op' hall'
      rw [hspine'] at hfst
      injection hfst with hop
      cases hop
      rw [harity] at harity'
      simp at harity'
  | ctor hspine' _ =>
      rw [hspine'] at hfst
      simp at hfst

/-- The `isValue` check for an application with an operator head. -/
private theorem isValue_app_primOp_iff {op : PrimOp} {a : Expr A} {passing : SemMode}
    {via : Via (Expr A)} {arity : Nat} (harity : op.arity = some arity) :
    isValue (.app (.primOp op) a passing via) = true ↔ isValue a = true ∧ 1 < arity := by
  simp [isValue, Expr.spine, harity]

/-- The `isValue` check for an application with a draft-builder head. -/
private theorem isValue_app_primOp_none {op : PrimOp} {a : Expr A} {passing : SemMode}
    {via : Via (Expr A)} (harity : op.arity = none) :
    isValue (.app (.primOp op) a passing via) = true ↔ isValue a = true := by
  simp [isValue, Expr.spine, harity]

/-- The `isValue` check for an application with a constructor head. -/
private theorem isValue_app_ctor_iff {ref : CtorRef} {a : Expr A} {passing : SemMode}
    {via : Via (Expr A)} :
    isValue (.app (.ctor ref) a passing via) = true ↔ isValue a = true := by
  simp [isValue, Expr.spine]

theorem isValue_iff {expr : Expr A} : isValue expr = true ↔ Value expr := by
  constructor
  · intro h
    induction expr using Expr.induction with
    | lit _ => exact .lit
    | primOp op =>
        cases harity : op.arity with
        | none => exact .draft rfl harity (by intro o ho; simp at ho)
        | some arity =>
            exact .primOp rfl harity (by simpa using PrimOp.arity_pos harity)
              (by intro o ho; simp at ho)
    | ctor _ => exact .ctor rfl (by intro field hfield; simp at hfield)
    | var _ => simp [isValue] at h
    | lambda _ _ _ => exact .lambda
    | letIn _ _ _ => simp [isValue] at h
    | fix _ _ => simp [isValue] at h
    | «match» _ _ => simp [isValue] at h
    | versioned _ => exact .versioned
    | app f a passing via ihf iha ihvia =>
        cases hf : f with
        | primOp op =>
            subst hf
            cases harity : op.arity with
            | none =>
                have ha : isValue a = true := (isValue_app_primOp_none harity).mp h
                exact .draft (by
                    simp [Expr.spine] :
                    (Expr.app (.primOp op) a passing via).spine = (.primOp op, [a]))
                  harity (by
                  intro o ho
                  simp only [List.mem_singleton] at ho
                  subst ho
                  exact iha ha)
            | some arity =>
                obtain ⟨ha, hlen⟩ := (isValue_app_primOp_iff harity).mp h
                refine .primOp (by
                    simp [Expr.spine] :
                    (Expr.app (.primOp op) a passing via).spine = (.primOp op, [a]))
                  harity ?_ ?_
                · simpa using hlen
                · intro o ho
                  simp only [List.mem_singleton] at ho
                  subst ho
                  exact iha ha
        | lit l => subst hf; simp [isValue, Expr.spine] at h
        | var i => subst hf; simp [isValue, Expr.spine] at h
        | lambda param mode body => subst hf; simp [isValue, Expr.spine] at h
        | letIn ann rhs body => subst hf; simp [isValue, Expr.spine] at h
        | fix self body => subst hf; simp [isValue, Expr.spine] at h
        | «match» scrutinee branches => subst hf; simp [isValue, Expr.spine] at h
        | versioned v => subst hf; simp [isValue, Expr.spine] at h
        | ctor ref =>
            subst hf
            have ha : isValue a = true := (isValue_app_ctor_iff).mp h
            exact .of_app_ctor (.ctor rfl (by intro field hfield; simp at hfield))
              (iha ha) rfl
        | app g b passing₂ via₂ =>
            subst hf
            nth_rewrite 1 [isValue.eq_6] at h
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨hvf, hva⟩, hsp⟩ := h
            cases hs : (Expr.app g b passing₂ via₂).spine.1 with
            | ctor ref =>
                exact Value.of_app_ctor (ihf hvf) (iha hva) hs
            | primOp op =>
                have hspine : (Expr.app g b passing₂ via₂).spine =
                    (.primOp op, (Expr.app g b passing₂ via₂).spine.2) := by
                  rw [spine_eta, hs]
                cases harity : op.arity with
                | none =>
                    exact Value.of_app_draft hs harity (ihf hvf) (iha hva)
                | some arity =>
                    have hlen : (Expr.app g b passing₂ via₂).spine.2.length + 1 < arity := by
                      have hsimp := hsp
                      rw [hspine] at hsimp
                      dsimp only at hsimp
                      rw [harity] at hsimp
                      exact of_decide_eq_true hsimp
                    exact Value.of_app_primOp hs harity hlen (ihf hvf) (iha hva)
            | lit l =>
                rw [spine_eta] at hsp; rw [hs] at hsp; simp at hsp
            | var i =>
                rw [spine_eta] at hsp; rw [hs] at hsp; simp at hsp
            | lambda param mode body =>
                rw [spine_eta] at hsp; rw [hs] at hsp; simp at hsp
            | letIn ann rhs body =>
                rw [spine_eta] at hsp; rw [hs] at hsp; simp at hsp
            | fix self body =>
                rw [spine_eta] at hsp; rw [hs] at hsp; simp at hsp
            | «match» scrutinee branches =>
                rw [spine_eta] at hsp; rw [hs] at hsp; simp at hsp
            | versioned v =>
                rw [spine_eta] at hsp; rw [hs] at hsp; simp at hsp
            | app x y passing₃ via₃ =>
                rw [spine_eta] at hsp; rw [hs] at hsp; simp at hsp
  · exact isValue_of_value

/-- A successful `reduceMatch` is the scrutinee's constructor's branch with
its fields substituted. -/
private theorem reduceMatch_some {scrutinee result : Expr A}
    {branches : List (Pattern × Expr A)}
    (found : reduceMatch scrutinee branches = some result) :
    ∃ (ref : CtorRef) (fields : List (Expr A)) (body : Expr A),
      scrutinee.spine = (.ctor ref, fields) ∧
        Expr.findBranch ref branches = some body ∧ result = body.substMany fields := by
  unfold reduceMatch at found
  split at found
  · rename_i ref fields hspine
    cases hfind : Expr.findBranch ref branches with
    | none => simp [hfind] at found
    | some body =>
        simp only [hfind, Option.map_some, Option.some.injEq] at found
        exact ⟨ref, fields, body, hspine, hfind, found.symm⟩
  · simp at found

/-- A constructor scrutinee with a branch reduces to that branch with the
scrutinee's fields substituted. -/
private theorem reduceMatch_eq_some {scrutinee : Expr A}
    {branches : List (Pattern × Expr A)} {ref : CtorRef} {fields : List (Expr A)}
    {body : Expr A} (hspine : scrutinee.spine = (.ctor ref, fields))
    (hfind : Expr.findBranch ref branches = some body) :
    reduceMatch scrutinee branches = some (body.substMany fields) := by
  simp [reduceMatch, hspine, hfind]

/-- Contracting an application of two values is a step. -/
private theorem reduceApp_sound {store store' : DbStore A} {via : Via (Expr A)}
    {passing : SemMode} {f a next : Expr A}
    (found : reduceApp store via f a = some (store', next))
    (hf : Value f) (ha : Value a) : Step store (.app f a passing via) store' next := by
  simp only [reduceApp] at found
  split at found
  · cases found
    exact .beta ha
  · rename_i op left passing₁ via₁ right
    cases heval : (op.eval left right : Option (Expr A)) with
    | none => simp [heval] at found
    | some result =>
        simp only [heval, Option.map_some, Option.some.injEq] at found
        obtain ⟨rfl, rfl⟩ := found
        exact .primOp heval
  · rename_i entity column entity' row tag
    by_cases hcond : entity = entity' ∧ tag = store.current
    · rw [if_pos hcond] at found
      cases hcol : store.column? entity row column with
      | none => simp [hcol] at found
      | some value =>
          simp only [hcol, Option.map_some, Option.some.injEq] at found
          obtain ⟨rfl, rfl⟩ := found
          obtain ⟨rfl, htag⟩ := hcond
          exact .field htag hcol
    · rw [if_neg hcond] at found
      simp at found
  · rename_i entity entity' row tag
    by_cases hentity : entity = entity'
    · rw [if_pos hentity] at found
      cases found
      cases hentity
      exact .id
    · rw [if_neg hentity] at found
      simp at found
  · rename_i entity tag passing₁ via₁ init passing₂ via₂
    by_cases htag : tag = store.current
    · rw [if_pos htag] at found
      cases found
      have hinit : Value init := Value.mem_spine hf init (by simp [Expr.spine])
      exact .fold htag hinit ha
    · rw [if_neg htag] at found
      simp at found
  · rename_i draft passing₁ via₁ tag
    by_cases htag : tag = store.current
    · rw [if_pos htag] at found
      cases hpersist : store.persist draft with
      | none => simp [hpersist] at found
      | some store'' =>
          simp only [hpersist, Option.map_some, Option.some.injEq] at found
          obtain ⟨rfl, rfl⟩ := found
          have hdraft : Value draft := Value.mem_spine hf draft (by simp [Expr.spine])
          exact .persist htag hdraft hpersist
    · rw [if_neg htag] at found
      simp at found
  · simp at found

/-- Values do not step. -/
theorem Value.irreducible {store store' : DbStore A} {next : Expr A}
    {expr : Expr A} (value : Value expr) : ¬ Step store expr store' next := by
  intro step
  induction step with
  | beta argument =>
      cases value with
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | appFunction step ih =>
      exact ih (Value.of_app_left value)
  | appArgument functionValue step ih =>
      exact ih (Value.of_app_right value)
  | primOp h =>
      exact not_value_of_primOp_spine value rfl (arity := 2)
        (PrimOp.arity_of_eval h) (by simp [Expr.spine])
  | field htag hcol =>
      exact not_value_of_primOp_spine value rfl (arity := 1) rfl (by simp [Expr.spine])
  | id =>
      exact not_value_of_primOp_spine value rfl (arity := 1) rfl (by simp [Expr.spine])
  | fold htag hinit hfun =>
      exact not_value_of_primOp_spine value rfl (arity := 3) rfl (by simp [Expr.spine])
  | persist htag hval hpersist =>
      exact not_value_of_primOp_spine value rfl (arity := 2) rfl (by simp [Expr.spine])
  | matchScrutinee step ih =>
      cases value with
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | matchCtor scrutineeValue hspine hfind =>
      cases value with
      | primOp hspine' _ _ _ => simp [Expr.spine] at hspine'
      | draft hspine' _ _ => simp [Expr.spine] at hspine'
      | ctor hspine' _ => simp [Expr.spine] at hspine'
  | letRhs step ih =>
      cases value with
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | letValue h =>
      cases value with
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine
  | fixUnfold =>
      cases value with
      | primOp hspine _ _ _ => simp [Expr.spine] at hspine
      | draft hspine _ _ => simp [Expr.spine] at hspine
      | ctor hspine _ => simp [Expr.spine] at hspine

theorem step?_sound {store : DbStore A} {expr : Expr A} {next : DbStore A × Expr A}
    (found : step? store expr = some next) : Step store expr next.1 next.2 := by
  induction expr using Expr.induction generalizing next with
  | lit _ | primOp _ | ctor _ | var _ | lambda _ _ _ | versioned _ => simp [step?] at found
  | letIn ann rhs body ihr ihb =>
      simp only [step?] at found
      cases hstep : step? store rhs with
      | some pair =>
          obtain ⟨store', rhs'⟩ := pair
          simp only [hstep] at found
          cases found
          exact .letRhs (ihr hstep)
      | none =>
          simp only [hstep] at found
          cases hval : isValue rhs with
          | true =>
              simp only [hval] at found
              cases found
              exact .letValue (isValue_iff.mp hval)
          | false =>
              simp only [hval] at found
              simp at found
  | fix self body ih =>
      simp only [step?] at found
      cases found
      exact .fixUnfold
  | app f a passing via ihf iha ihvia =>
      simp only [step?] at found
      cases hstepf : step? store f with
      | some pair =>
          obtain ⟨store', f'⟩ := pair
          simp only [hstepf] at found
          cases found
          exact .appFunction (ihf hstepf)
      | none =>
          simp only [hstepf] at found
          cases hval : isValue f with
          | true =>
              simp only [hval] at found
              cases hstepa : step? store a with
              | some pair =>
                  obtain ⟨store', a'⟩ := pair
                  simp only [hstepa] at found
                  cases found
                  exact .appArgument (isValue_iff.mp hval) (iha hstepa)
              | none =>
                  simp only [hstepa] at found
                  cases hvala : isValue a with
                  | true =>
                      simp only [hvala] at found
                      exact reduceApp_sound found (isValue_iff.mp hval) (isValue_iff.mp hvala)
                  | false =>
                      simp only [hvala] at found
                      simp at found
          | false =>
              simp only [hval] at found
              simp at found
  | «match» scrutinee branches ih ihs =>
      simp only [step?] at found
      cases hstep : step? store scrutinee with
      | some pair =>
          obtain ⟨store', scrutinee'⟩ := pair
          simp only [hstep] at found
          cases found
          exact .matchScrutinee (ih hstep)
      | none =>
          simp only [hstep] at found
          cases hval : isValue scrutinee with
          | true =>
              simp only [hval] at found
              cases hrm : reduceMatch scrutinee branches with
              | none => simp [hrm] at found
              | some result =>
                  simp only [hrm, Option.map_some] at found
                  obtain ⟨ref, fields, body, hspine, hfind, rfl⟩ := reduceMatch_some hrm
                  cases found
                  exact .matchCtor (isValue_iff.mp hval) hspine hfind
          | false =>
              simp only [hval] at found
              simp at found

/-- Values do not step. -/
theorem step?_none_of_value {store : DbStore A} {expr : Expr A} (value : Value expr) :
    step? store expr = none := by
  cases h : step? store expr with
  | none => rfl
  | some next => exact absurd (step?_sound h) (Value.irreducible value)

theorem step?_complete {store store' : DbStore A} {expr next : Expr A}
    (step : Step store expr store' next) : step? store expr = some (store', next) := by
  induction step with
  | beta valueArg =>
      simp [isValue, step?, reduceApp, step?_none_of_value valueArg,
        isValue_iff.mpr valueArg]
  | appFunction hstep ih =>
      simp [step?, ih]
  | appArgument valueFunction hstep ih =>
      simp [step?, step?_none_of_value valueFunction, isValue_iff.mpr valueFunction, ih]
  | primOp h =>
      simp [isValue, Expr.spine, step?, reduceApp, h, PrimOp.arity_of_eval h]
  | field htag hcol =>
      simp [isValue, step?, reduceApp, htag, hcol]
  | id =>
      simp [isValue, step?, reduceApp]
  | fold htag hinit hfun =>
      simp [isValue, Expr.spine, PrimOp.arity, step?, reduceApp, htag,
        step?_none_of_value hinit, isValue_iff.mpr hinit, step?_none_of_value hfun,
        isValue_iff.mpr hfun]
  | persist htag hval hpersist =>
      simp [isValue, Expr.spine, PrimOp.arity, step?, reduceApp, htag, hpersist,
        step?_none_of_value hval, isValue_iff.mpr hval]
  | matchScrutinee hstep ih =>
      simp [step?, ih]
  | matchCtor value hspine hfind =>
      simp [step?, step?_none_of_value value, isValue_iff.mpr value,
        reduceMatch_eq_some hspine hfind]
  | letRhs hstep ih =>
      simp [step?, ih]
  | letValue h =>
      simp [step?, step?_none_of_value h, isValue_iff.mpr h]
  | fixUnfold =>
      simp [step?]

theorem Step.deterministic {store : DbStore A} {expr : Expr A} {s₁ s₂ : DbStore A}
    {e₁ e₂ : Expr A} (first : Step store expr s₁ e₁) (second : Step store expr s₂ e₂) :
    s₁ = s₂ ∧ e₁ = e₂ := by
  have h1 := step?_complete first
  have h2 := step?_complete second
  have h : some (s₁, e₁) = some (s₂, e₂) := by rw [← h1, h2]
  have hp : (s₁, e₁) = (s₂, e₂) := Option.some.inj h
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

theorem run_steps (fuel : Nat) (store : DbStore A) (expr : Expr A) :
    Steps (store, expr) (run fuel store expr) := by
  induction fuel generalizing store expr with
  | zero => exact Relation.ReflTransGen.refl
  | succ fuel ih =>
      rw [run]
      cases h : step? store expr with
      | none => exact Relation.ReflTransGen.refl
      | some pair =>
          obtain ⟨store', next⟩ := pair
          exact Relation.ReflTransGen.head (step?_sound h) (ih store' next)

/-- `run` stays at a value. -/
theorem run_value {store : DbStore A} {expr : Expr A} (value : Value expr) (fuel : Nat) :
    run fuel store expr = (store, expr) := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [run, step?_none_of_value value]

/-- Every execution reaching a value is found by `run` with enough fuel. -/
private theorem run_complete_aux {before after : DbStore A × Expr A}
    (steps : Steps before after) (value : Value after.2) :
    ∃ fuel, ∀ extra, run (fuel + extra) before.1 before.2 = after := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun extra => by rw [Nat.zero_add, run_value value]⟩
  | head step _ ih =>
      obtain ⟨fuel, found⟩ := ih
      refine ⟨fuel + 1, fun extra => ?_⟩
      rw [Nat.add_right_comm, run, step?_complete step]
      exact found extra

/-- Every execution reaching a value is found by `run` with enough fuel, and
any more fuel finds the same value. -/
theorem run_complete {store store' : DbStore A} {expr result : Expr A}
    (steps : Steps (store, expr) (store', result)) (value : Value result) :
    ∃ fuel, ∀ extra, run (fuel + extra) store expr = (store', result) :=
  run_complete_aux steps value

end Eval
end EPL
