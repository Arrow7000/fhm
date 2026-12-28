import EPL.Typing

/-!
# Affinity

The check that affine variables (dbs) are used at most once, and only while
they have not been consumed: `Affine`.
-/

namespace EPL

/-- How the current function body holds an affine variable. -/
inductive Access where
  /-- Someone outside the current function body keeps it live for the whole
  body: the caller, for a parameter the function borrows, or the enclosing
  function, for a variable from outside the body (lending such a variable is
  a read of the function, see `TypingWith.appLent`, so the function can only
  be called while it is live). It may be lent, or read through, never
  consumed. -/
  | borrowed
  /-- The current function body holds it: it was bound here (by a `let`, a
  match, or a parameter the function owns, `x : !T`). It may be lent and read
  through until it is consumed, and consumed once. `consumed` says whether it
  has been. -/
  | owned (consumed : Bool)
  /-- A parameter that the current function takes at mode variable `level`
  (in `apply : forall m. (!m Db v -> T) -> !m Db v -> T`, `apply`'s `db`): the
  caller may lend it or give it, so the body must be right both ways. It may
  be lent and read through, and passed on once at the same mode
  (`TypingWith.appAt`), which may consume it; but not consumed outright,
  since the caller may only have lent it. `consumed` says whether it has
  been passed on. -/
  | atMode (level : Nat) (consumed : Bool)
  deriving DecidableEq, Repr

/-- How a variable in scope may still be used. -/
inductive Usage where
  /-- Not affine: any number of times. -/
  | unrestricted
  /-- Affine, held as `access` says. -/
  | affine (access : Access)
  deriving DecidableEq, Repr

/-- The usage of a variable bound in the current function body at type `ty`. -/
def Usage.ofTy (sig : Signature) (ty : SemTy) : Usage :=
  if ty.Affine sig then .affine (.owned false) else .unrestricted

/-- The usage of a lambda parameter of type `paramTy` taken in `mode`: owned
if the function owns it, borrowed if it only borrows it, and `atMode` if it
takes it at a mode variable. -/
def Usage.ofParam (sig : Signature) (paramTy : SemTy) : SemMode → Usage
  | .own => Usage.ofTy sig paramTy
  | .rigid level => if paramTy.Affine sig then .affine (.atMode level false) else .unrestricted
  | .borrow | .bvar _ => if paramTy.Affine sig then .affine .borrowed else .unrestricted

/-- A variable as seen from inside a new function body (a lambda's or a
`fix`'s): an affine variable from outside is borrowed there (see
`Access.borrowed`), whatever it was outside. -/
def Usage.enter : Usage → Usage
  | .unrestricted => .unrestricted
  | .affine _ => .affine .borrowed

/-- The variable is live here: it may be lent or read through. -/
def Usage.Live : Usage → Prop
  | .affine .borrowed | .affine (.owned false) | .affine (.atMode _ false) => True
  | _ => False

/-- One branch of a match leaves the variable as the whole match does: the
same, or not consumed where the match as a whole counts it consumed (another
branch consumed it). -/
def Usage.Le (branch whole : Usage) : Prop :=
  branch = whole ∨ (branch = .affine (.owned false) ∧ whole = .affine (.owned true)) ∨
    ∃ level, branch = .affine (.atMode level false) ∧ whole = .affine (.atMode level true)

/-- Passing the variable on at mode variable `level` leaves it as `after`: an
owned variable or one taken at the same mode variable, not yet consumed,
becomes consumed. -/
def Usage.PassAt (level : Nat) : Usage → Usage → Prop
  | .affine (.owned false), after => after = .affine (.owned true)
  | .affine (.atMode level' false), after =>
      level' = level ∧ after = .affine (.atMode level true)
  | _, _ => False

/-- The `via` note of a call (see `Via`) is fine here: if the call reads
through a db variable, that variable is live when the call happens. A call
whose read is left to the caller needs nothing here: it is checked wherever
the function is called. -/
def Usage.ViaLive (usages : List Usage) : Via Elab → Prop
  | .pure | .caller => True
  | .db (.var index) => ∃ usage, usages[index]? = some usage ∧ usage.Live
  | .db _ => False

/-- The usages of a constructor's fields as a match binds them, last field
innermost (as `CtorDecl.fieldCtx`). A field whose type is a parameter is
never affine: parameters are never instantiated with affine types. -/
def CtorDecl.fieldUsages (sig : Signature) (ctor : CtorDecl) : List Usage :=
  (ctor.fields.map (Usage.ofTy sig)).reverse

/-- `Affine sig before elab after`: the elaborated program uses its affine
variables (dbs) at most once, and only while they are live. Like
`Exhaustive`, it is separate from typing, and reads what it needs off the
elaborated term: which binders are affine (from the recorded parameter and
`let` types and the constructors' field types), and where a db must be live
(the notes `passing` and `via` that typing wrote on applications).

`before` and `after` give each variable in scope a `Usage`, innermost first,
before and after evaluating `elab`; consuming an owned variable marks it
consumed. Threading the usages through subterms in **evaluation order**
(function, then argument, then the call itself; right-hand side, then body;
scrutinee, then one branch) is what makes "live" mean "not consumed yet at
this point of the run". So `persist d db0` followed by a read through `db0`
is rejected, and so is `f (persist d db0) p0.name` if `f`'s call reads
through `db0`: the argument consumes `db0` before the call happens. -/
inductive Affine (sig : Signature) : List Usage → Elab → List Usage → Prop

  | lit : Affine sig usages (.lit literal) usages

  | primOp : Affine sig usages (.primOp op) usages

  | ctor : Affine sig usages (.ctor ref) usages

  /-- An entity: only evaluation writes one, in a program or in the rows of a
  store. There is no rule for a db value: it is not known here whether it is
  still live. -/
  | entity : Affine sig usages (.versioned (.entity entity row tag)) usages

  /-- A use of a variable that is not affine. -/
  | varFree :
      usages[index]? = some .unrestricted →
      Affine sig usages (.var index) usages

  /-- Any other use of an affine variable consumes it: as an argument that is
  not lent, a right-hand side, a scrutinee or a result. Only an owned,
  live variable can be consumed. -/
  | varConsume :
      usages[index]? = some (.affine (.owned false)) →
      Affine sig usages (.var index) (usages.set index (.affine (.owned true)))

  /-- A lambda's body is a new function body: affine variables from outside
  are borrowed there (`Usage.enter`). Making the closure consumes nothing. -/
  | lambda :
      Affine sig (Usage.ofParam sig paramTy mode :: usages.map Usage.enter) body bodyAfter →
      Affine sig usages (.lambda (some paramTy) mode body) usages

  /-- Function, then argument, then the call, which needs its `via` db live. -/
  | app :
      Affine sig before function middle →
      Affine sig middle argument after →
      Usage.ViaLive after via →
      Affine sig before (.app function argument .own via) after

  /-- Function, then the call with a lent db, which needs the lent db (and
  its `via` db) live. Lending consumes nothing. -/
  | appLent :
      Affine sig before function after →
      (∃ usage, after[index]? = some usage ∧ usage.Live) →
      Usage.ViaLive after via →
      Affine sig before (.app function (.var index) .borrow via) after

  /-- Function, then the call passing a db at mode variable `level`: it may
  be lent or given, so the db must be one the current function body may
  give (owned, or taken at the same mode variable), and it counts as
  consumed afterwards. The call's `via` db must be live with the db already
  passed on, as for a given argument: so a call that reads through the db it
  is passed is ruled out, since `m` may be `own`. -/
  | appAt :
      Affine sig before function middle →
      middle[index]? = some usage →
      Usage.PassAt level usage passed →
      Usage.ViaLive (middle.set index passed) via →
      Affine sig before (.app function (.var index) (.rigid level) via)
        (middle.set index passed)

  /-- Right-hand side, then body, with the binder affine if its type is. -/
  | letIn :
      Affine sig before rhs middle →
      Affine sig (Usage.ofTy sig ann.body :: middle) body (bound :: after) →
      Affine sig before (.letIn (some ann) rhs body) after

  /-- `fix` runs its body once per unfolding, so like a lambda's, its body may
  not consume anything from outside. (Outside nested lambdas it does not
  read through or lend anything from outside either, see
  `TypingWith.fix`.) -/
  | fix :
      Affine sig (Usage.ofTy sig selfTy :: usages.map Usage.enter) body bodyAfter →
      Affine sig usages (.fix (some selfTy) body) usages

  /-- Scrutinee, then one branch: each branch starts where the scrutinee left
  off, with its fields bound, and ends in some state `branchAfter i` (its
  fields first); the match leaves every outer variable as some branch does
  (`Usage.Le`). What the scrutinee consumed stays consumed, also if there are
  no branches. Patterns that typing would reject need no premise. -/
  | «match» {branchAfter : Nat → List Usage} :
      Affine sig before scrutinee middle →
      List.Forall₂ Usage.Le middle after →
      (∀ (i : Nat) pattern body decl ctor,
        branches[i]? = some (pattern, body) →
        sig.data? pattern.ctor.type = some decl →
        decl.ctors[pattern.ctor.index]? = some ctor →
        Affine sig (ctor.fieldUsages sig ++ middle) body (branchAfter i)) →
      (∀ (i : Nat) pattern body decl ctor,
        branches[i]? = some (pattern, body) →
        sig.data? pattern.ctor.type = some decl →
        decl.ctors[pattern.ctor.index]? = some ctor →
        List.Forall₂ Usage.Le ((branchAfter i).drop ctor.fields.length) after) →
      Affine sig before (.match scrutinee branches) after

end EPL
