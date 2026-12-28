import EPL.Typing

/-!
# Printing elaborated programs, with their notes

A debugging aid: `Elab.show` prints an elaborated (or running) program with
the notes that typing wrote on its applications, which no surface syntax
shows. No theorem is about it.
-/

namespace EPL

/-- Names for a signature's numbers, which the core does not have. -/
structure ShowNames where
  type : DeclId → String := fun
    | 0 => "Bool" | 1 => "Db" | 2 => "AnyDb" | 3 => "Draft" | id => s!"T{id}"
  ctor : CtorRef → String := fun
    | ⟨0, 0⟩ => "True" | ⟨0, 1⟩ => "False" | ⟨2, 0⟩ => "MkAnyDb"
    | ⟨type, index⟩ => s!"C{type}.{index}"
  column : DeclId → ColumnIndex → String := fun _ column => s!"col{column}"
  /-- A rigid variable (a version or a type), by level. -/
  rigid : Nat → String := fun level => s!"v{level}"

namespace Show

/-- Parenthesise if `condition`. -/
def parens (condition : Bool) (text : String) : String :=
  if condition then s!"({text})" else text

/-- How a parameter is taken, before its type: `!` if owned, `!m ` if at mode
variable `m`, nothing if borrowed. -/
def modePrefix (names : ShowNames) : SemMode → String
  | .own => "!"
  | .rigid level => s!"!{names.rigid level} "
  | .bvar index => s!"!m{index} "
  | .borrow => ""

mutual
/-- A type; `prec` 0 at the top, 1 left of an arrow, 2 as an argument. -/
def ty (names : ShowNames) (prec : Nat) : SemTy → String
  | .prim .unit => "Unit"
  | .prim .int => "Int"
  | .prim .char => "Char"
  | .con id => names.type id
  | .bvar index => s!"b{index}"
  | .rigid level => names.rigid level
  | .app function argument => parens (prec ≥ 2) s!"{ty names 1 function} {ty names 2 argument}"
  | .arrow domain mode effect codomain =>
      let domain := ty names 1 domain
      parens (prec ≥ 1)
        s!"{modePrefix names mode}{domain} ->{eff names effect} {ty names 0 codomain}"

/-- An arrow's effect: `{v}`, or nothing if it is pure. -/
def eff (names : ShowNames) : SemEff → String
  | .pure => ""
  | .reads version => "{" ++ ty names 0 version ++ "}"
  | .bvar index => "{" ++ s!"e{index}" ++ "}"
  | .rigid level => "{" ++ names.rigid level ++ "}"
end

/-- A name for a new variable: a letter for what it is, and how many
variables are already in scope. -/
def binder (sig : Signature) (scope : List String) (type : SemTy) : String :=
  let letter := match type with
    | .app (.con 1) _ | .con 2 => "db"
    | .arrow .. => "f"
    | _ => if (type.head?.bind sig.entity?).isSome then "p" else "x"
  s!"{letter}{scope.length}"

def lit : PrimLit → String
  | .unit => "()"
  | .int value => if value < 0 then s!"({value})" else toString value
  | .char value => s!"'{value}'"

def primOp (names : ShowNames) : PrimOp → String
  | .intAdd => "(+)"
  | .intSub => "(-)"
  | .intLt | .charLt => "(<)"
  | .db (.field entity column) => s!"{names.type entity}.{names.column entity column}"
  | .db (.id entity) => s!"{names.type entity}.id"
  | .db (.fold entity) => s!"fold {names.type entity}"
  | .db (.assign entity column) => s!"assign {names.type entity}.{names.column entity column}"
  | .db (.insert entity) => s!"insert {names.type entity}"
  | .db .andThen => "andThen"
  | .db .persist => "persist"

/-- What a call's notes say, after the argument that completes the call:
`⟨lent⟩`, `⟨at m⟩`, `⟨via db0⟩`, `⟨via caller⟩`, or nothing for a pure call
that gives its argument. `via` has been printed already. -/
def notes (names : ShowNames) (passing : SemMode) (via : Option String) : String :=
  let passed := match passing with
    | .borrow => ["lent"]
    | .rigid level => [s!"at {names.rigid level}"]
    | _ => []
  match passed ++ via.toList.map (s!"via {·}") with
  | [] => ""
  | all => "⟨" ++ ", ".intercalate all ++ "⟩"

/-- `names`, one per level from `k`. -/
def levels (names : ShowNames) (k count : Nat) : List String :=
  (List.range count).map fun i => names.rigid (k + i)

def newline (indent : Nat) : String := "\n" ++ String.ofList (List.replicate (2 * indent) ' ')

mutual
/-- An expression at rigid depth `k`, the variables in scope named by
`scope` (innermost first), at an indentation; `prec` 0 at the top, 1 as an
operand or a function, 2 as an argument. -/
def expr (names : ShowNames) (sig : Signature) (k : Nat) (scope : List String)
    (indent prec : Nat) : Elab → String
  | .lit literal => lit literal
  | .primOp op => parens (prec ≥ 2) (primOp names op)
  | .ctor ref => names.ctor ref
  | .var index => scope.getD index s!"?{index}"
  | .versioned (.entity entity row tag) => s!"{names.type entity}#{row}@{names.rigid tag}"
  | .versioned (.db tag) => s!"db@{names.rigid tag}"
  | .lambda param mode body =>
      let type := param.getD (.prim .unit)
      let name := binder sig scope type
      let taken := modePrefix names mode
      parens (prec ≥ 1)
        (s!"fun ({name} : {taken}{ty names (if taken.isEmpty then 0 else 1) type}) =>" ++
        " " ++ expr names sig k (name :: scope) indent 0 body)
  | .app (.app (.primOp .intAdd) left .own .pure) right .own .pure =>
      parens (prec ≥ 1) (expr names sig k scope indent 1 left ++ " + " ++
        expr names sig k scope indent 1 right)
  | .app (.primOp (.db (.field entity column))) argument passing via =>
      expr names sig k scope indent 2 argument ++ "." ++ names.column entity column ++
        notes names passing (viaNote names sig k scope indent via)
  | .app function argument passing via =>
      parens (prec ≥ 2) (expr names sig k scope indent 1 function ++ " " ++
        expr names sig k scope indent 2 argument ++
        notes names passing (viaNote names sig k scope indent via))
  | .letIn ann rhs body =>
      let ann := ann.getD ⟨0, 0, 0, .prim .unit⟩
      let name := binder sig scope ann.body
      let binders := levels names k (ann.arity + ann.effects + ann.modes)
      let scheme := (if binders.isEmpty then "" else s!"forall {" ".intercalate binders}. ") ++
        ty names 0 ann.body
      parens (prec ≥ 1) (s!"let {name} : {scheme} =" ++ newline (indent + 2) ++
        expr names sig (k + ann.arity + ann.effects + ann.modes) scope (indent + 2) 0 rhs ++
        newline indent ++ "in " ++ expr names sig k (name :: scope) indent 0 body)
  | .fix self body =>
      let type := self.getD (.prim .unit)
      let name := binder sig scope type
      parens (prec ≥ 1) (s!"fix ({name} : {ty names 0 type}) => " ++
        expr names sig k (name :: scope) indent 0 body)
  | .match scrutinee branches =>
      parens (prec ≥ 1) ("match " ++ expr names sig k scope indent 0 scrutinee ++ " with" ++
        exprBranches names sig k scope indent branches)

/-- The db of a `via` note, or `caller`; `none` for a pure call. -/
def viaNote (names : ShowNames) (sig : Signature) (k : Nat) (scope : List String)
    (indent : Nat) : Via Elab → Option String
  | .pure => none
  | .caller => some "caller"
  | .db db => some (expr names sig k scope indent 2 db)

/-- The branches of a match, one per line; a constructor's own variables are
shown as `{v}`. -/
def exprBranches (names : ShowNames) (sig : Signature) (k : Nat) (scope : List String)
    (indent : Nat) : List (Pattern × Elab) → String
  | [] => ""
  | (pattern, body) :: rest =>
      let ctor := ((sig.data? pattern.ctor.type).bind (·.ctors[pattern.ctor.index]?)).getD
        (.plain (List.replicate pattern.binders (.prim .unit)))
      let hidden := levels names k ctor.existentials
      let inner := ctor.fields.foldl (fun scope field => binder sig scope field :: scope) scope
      let fields := (inner.take ctor.fields.length).reverse
      newline indent ++ "| " ++
        " ".intercalate ([names.ctor pattern.ctor] ++ hidden.map (fun name => "{" ++ name ++ "}") ++
          fields) ++
        " => " ++ expr names sig (k + ctor.existentials) inner (indent + 1) 0 body ++
        exprBranches names sig k scope indent rest
end

end Show

/-- An elaborated program with its notes, for debugging. After the argument
that completes a call:

* `⟨lent⟩`: the argument is only lent to the function;
* `⟨at m⟩`: the function takes the argument at mode variable `m`, so it is
  lent or given as `m` turns out to be;
* `⟨via db0⟩`: the call reads through `db0`;
* `⟨via caller⟩`: the call reads, through whichever db the caller of the
  enclosing function supplies;
* nothing: the call reads nothing, and its argument is given.

Variables are named after what they are (`db`, `p` for an entity, `f` for a
function) and how many are in scope. `k` is how many rigid levels are in scope
and `scope` names the free variables, innermost first: `1` and `["db0"]` for
the elaboration of a whole program (`programCtx`). -/
def Expr.showNotes (expr : Elab) (sig : Signature) (names : ShowNames := {}) (k : Nat := 0)
    (scope : List String := []) : String :=
  Show.expr names sig k scope 0 0 expr

end EPL
