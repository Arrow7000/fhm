import EPL.Infer

/-!
# Signatures for definitions that have none

`let getAge = \p -> p.age` reads a row of some version `v`, and should work at
every version: before and after a write. The core generalises a `let` only
over the binders that its signature lists, so the surface writes the signature
that the programmer left out, `{v} Person v ->{v} Int`, and the core checks the
definition against it like any other. Nothing here has to be right for an
accepted program to be safe.

Only versions and effects are generalised. A function that is polymorphic in
an ordinary type still says so, with `{a}`.

The signature comes from inference (see `Lowering.decide`): in one round the
definition is lowered with a signature that leaves everything open, which
inference rejects, saying what it found and which parts of it are free
(`InferErrorReason.ambiguousSignature`). `generalise` turns that into the
signature for the next round.
-/

namespace EPL.Surface

/-! ## Which type variables are versions -/

/-- For each declaration, which of its parameters are versions. -/
abbrev VersionParams := List (List Bool)

/-- The declaration that `ty` applies, and to how many arguments. -/
def headArgs : EPL.Ty V → Option (DeclId × Nat)
  | .con id => some (id, 0)
  | .app function _ => (headArgs function).map fun (id, count) => (id, count + 1)
  | _ => none

mutual
/-- The variables of `ty` that stand where a version goes: `v` in `Person v`,
`Db v` and `->{v}`. `here` says that `ty` itself is in such a place. -/
def versionLeaves (params : VersionParams) (here : Bool) : EPL.Ty V → List (EPL.Ty V)
  | .prim _ | .con _ => []
  | .arrow domain _ effect codomain =>
      versionLeaves params false domain ++ versionLeavesEff params effect ++
        versionLeaves params false codomain
  | .app function argument =>
      let isVersion := (headArgs function).any fun (id, index) =>
        ((params[id]?).bind (·[index]?)).getD false
      versionLeaves params false function ++ versionLeaves params isVersion argument
  | .bvar index => if here then [.bvar index] else []
  | .rigid level => if here then [.rigid level] else []
  | .var v => if here then [.var v] else []

def versionLeavesEff (params : VersionParams) : EPL.Eff V → List (EPL.Ty V)
  | .reads version => versionLeaves params true version
  | .pure | .bvar _ | .rigid _ | .var _ => []
end

/-- The version parameters of `sig`'s declarations: those of `Db`, `Draft`
and every entity, and a data type's parameter that one of its fields uses as a
version, like `v` in `type Team v = MkTeam (List (Person v))`. Each round finds
the ones that depend on those already found. -/
def versionParams (sig : Signature) : VersionParams :=
  let start := sig.zipIdx.map fun
    | (.entity _, _) => [true]
    | (.data decl, id) => List.replicate decl.params (id == 1 || id == 3)
  let round (params : VersionParams) : VersionParams :=
    (sig.zip params).map fun
      | (.entity _, known) => known
      | (.data decl, known) =>
          let used := decl.ctors.flatMap fun ctor =>
            ctor.fields.flatMap fun field => (versionLeaves params false field).filterMap fun
              | .bvar index => some index
              | _ => none
          known.zipIdx.map fun (known, index) => known || used.contains index
  let count := (start.map (·.length)).sum
  (List.range count).foldl (fun params _ => round params) start

/-! ## Reading a signature off an inferred type -/

mutual
/-- The type metavariables of `ty`, in order. -/
def typeVars : InfTy → List Nat
  | .var id => [id]
  | .arrow domain _ effect codomain => typeVars domain ++ typeVarsEff effect ++ typeVars codomain
  | .app function argument => typeVars function ++ typeVars argument
  | .prim _ | .con _ | .bvar _ | .rigid _ => []

def typeVarsEff : InfEff → List Nat
  | .reads version => typeVars version
  | .pure | .bvar _ | .rigid _ | .var _ => []
end

/-- The effect metavariables of `ty`, in order. -/
def effectVars : InfTy → List Nat
  | .arrow domain _ effect codomain =>
      effectVars domain ++ (match effect with | .var id => [id] | _ => []) ++ effectVars codomain
  | .app function argument => effectVars function ++ effectVars argument
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => []

/-- The mode metavariables of `ty`, in order. -/
def modeVars : InfTy → List Nat
  | .arrow domain mode _ codomain =>
      modeVars domain ++ (match mode with | .var id => [id] | _ => []) ++ modeVars codomain
  | .app function argument => modeVars function ++ modeVars argument
  | .prim _ | .con _ | .bvar _ | .rigid _ | .var _ => []

/-- The types of a function's parameters. -/
def parameters : InfTy → List InfTy
  | .arrow domain _ _ codomain => domain :: parameters codomain
  | _ => []

/-- The effects of a function's own arrows, the first argument's first. -/
def ownEffects : InfTy → List InfEff
  | .arrow _ _ effect codomain => effect :: ownEffects codomain
  | _ => []

/-- A signature that inference found. Its binders are numbered from 0 in
`body`: the versions, then the effects, then the modes. -/
structure FoundSignature where
  versions : Nat
  /-- Each effect variable's name, for display: `e` for what a callback
  reads, and a name starting with `_` for an effect that nothing constrains
  (it is not shown). -/
  effects : List String
  modes : Nat
  body : Template
  deriving Repr

/-- What is known about a definition without `{...}` binders. While nothing is
(no `Generalised` for it), its signature is left open. -/
inductive Generalised where
  /-- Inference found this signature. `shared`: see `generalise`. -/
  | signature (found : FoundSignature) (shared : Bool)
  /-- The definition does not check with the signature found first: find
  another, `shared`. -/
  | retry
  /-- There is no signature to give it: it has one type, which its uses may
  determine. -/
  | mono
  deriving Repr

/-- The binders that a definition was lowered with when its signature was left
open: at level `k` a type variable that nothing mentions (it makes what the
definition leaves free visible), then the implicit effect and mode variables
of its annotations. -/
structure OpenBinders where
  k : Nat
  effects : Nat
  modes : Nat
  deriving Repr, Inhabited

/-- The signature of a definition whose type is `ty`, in which nothing
determines the metavariables `free`. `none` if one of them is an ordinary
type.

A free version becomes a binder, and so does a free effect. Usually these are
independent: `\x -> x + 1` can be given to a function that takes a callback
reading `v`, whatever `v` is. But in `\f p -> p.age + f p` the callback may
only read what the function itself does, which inference only notices when it
checks the signature. If that fails, `shared` gives every effect in it the
effect of the last arrow, the function's own (`v` here), except the arrows
before the last, which read nothing.

If a callback takes a db and nothing says how, it and the function's own
unmarked db parameters share a mode variable, as in a written signature:
`\f db -> f db` is `{v} (!m Db v ->{e} T) -> !m Db v ->{e} T`.

Whatever is not free the definition determined, and will again, so it is left
as a hole wherever it mentions something from outside the definition. -/
def generalise (sig : Signature) (binders : OpenBinders) (shared : Bool) (ty : InfTy)
    (free : List Nat) : Option FoundSignature := do
  let isVersion := (versionLeaves (versionParams sig) false ty).filterMap fun
    | .var id => some id
    | _ => none
  let versions := ((typeVars ty).filter free.contains).dedup
  guard (versions.all isVersion.contains)
  let ofCallbacks := parameters ty
  let newMode := (ofCallbacks.flatMap modeVars).any free.contains
  let effects := ((effectVars ty).filter free.contains).dedup
  let inCallback := ofCallbacks.flatMap effectVars
  let early := (ownEffects ty).dropLast.filterMap fun
    | .var id => some id
    | _ => none
  let alone (id : Nat) : Bool := !shared || (early.contains id && !inCallback.contains id)
  -- One group of metavariables per binder; `rest` have the last arrow's effect,
  -- which is a binder of its own if it is not known.
  let rest := effects.filter (!alone ·)
  let own := match (ownEffects ty).getLast? with
    | none | some (.var _) => none
    | some effect => some effect
  let groups := (effects.filter alone).map ([·]) ++
    (if rest.isEmpty || own.isSome then [] else [rest])
  let firstEffect := versions.length
  let firstNew := firstEffect + binders.effects
  let firstMode := firstNew + groups.length
  -- The levels of the open signature's implicit binders.
  let openEffect := binders.k + 1
  let openMode := openEffect + binders.effects
  let ty := match own with
    | some own => ty.bind .var (fun id => if rest.contains id then own else .var id) .var
    | none => ty
  let body : Template := ty.subst
    { bvar := .bvar
      rigid := fun level => .var s!"_r{level}"
      var := fun id => if free.contains id then .rigid (versions.idxOf id) else .var s!"_t{id}"
      effBvar := .bvar
      effRigid := fun level =>
        if openEffect ≤ level then .rigid (firstEffect + (level - openEffect))
        else .var s!"_r{level}"
      effVar := fun id =>
        if free.contains id then .rigid (firstNew + groups.findIdx (·.contains id))
        else .var s!"_t{id}"
      modeBvar := .bvar
      modeRigid := fun level =>
        if openMode ≤ level then .rigid (firstMode + (level - openMode)) else .var s!"_r{level}"
      modeVar := fun id =>
        if !free.contains id then .var s!"_t{id}"
        else if newMode then .rigid (firstMode + binders.modes)
        else .borrow }
  pure { versions := versions.length
         effects := List.replicate binders.effects "e" ++
           groups.map fun group => if group.any inCallback.contains then "e" else "_"
         modes := binders.modes + newMode.toNat
         body }

/-- The signature's body where its binders start at level `k`. -/
def FoundSignature.bodyAt (found : FoundSignature) (k : Nat) : Template :=
  found.body.substRigids (fun i => .rigid (k + i)) (fun i => .rigid (k + i))
    fun i => .rigid (k + i)

end EPL.Surface
