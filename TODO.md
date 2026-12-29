# TODO

Known bugs and smaller tasks. The bigger picture lives in the
[README roadmap](./README.md#roadmap).

## Suggested order

Bugs and cleanup can be picked up at any time. The larger items build
on each other:

1. **Errors as data**: the foundation for everything below.
2. **Better error messages**, with locations, built on (1).
3. **Error recovery**, so one error doesn't take down the rest of the file.
   Needs (1) to collect errors and carry on.
4. **Richer hovers**: most useful once (3) keeps them working in files with
   errors.

Separately, the annotation features go in this order:

5. **Type holes**, then **named holes**.
6. **Head-binder syntax**, which needs (5) for anything not fully annotated.

And patterns in bindings:

7. **Nested-match exhaustiveness** (under Bugs), which otherwise rejects
   tuple patterns such as `\((a, b), c) -> …` straight away.
8. **Patterns in lambda parameters**, then **pattern lets**.

## Next implementation batches

After pattern lets, keep one bounded reliability fix ahead of the larger
annotation work. Commit independently reviewable slices within each batch.

1. **Evaluator depth guard — complete.** The CLI/playground runner checks the
   whole erased expression with an explicit work stack before every step and
   before value checks/printing. Depth above 512 returns a located
   `eval.depthLimit` error, with the completed step count. Deep non-tail
   recursion and `let x = x + 1` stop cleanly; shallow tail loops retain their
   fuel behavior. This is a conservative runtime safeguard, not a proved native
   stack bound; an explicit continuation evaluator remains a larger project.
2. **Type holes, then named holes.** First settle how incomplete annotations
   become inference constraints while preserving the verified acceptance path.
   Implement `_`, then sharing for repeated `_a`. Test holes in arrows, tuples,
   lists and constructors, scoped rigid variables, incompatible constraints,
   and the rule that incomplete recursive signatures do not grant polymorphic
   recursive calls. Give hole failures typed reasons and source spans as part
   of this work.
3. **Function-head binders.** Build on holes for independently optional parameter
   and return annotations, plus explicit `{a}` binders. Check equivalence to
   explicit RHS lambdas, scope/hover/definition locations, and complete versus
   incomplete recursive signatures. Keep the fully annotated and inferred
   cases in separately reviewable commits.

Playground embeds stay deferred until the playground has been battle-tested.
Error recovery and formatter work remain separate from these batches.

## Bugs

- [x] **Exhaustiveness checker rejects complete nested matches.**
      Fixed: infer candidate type arguments from constructor patterns across all
      branches, then use the existing proved decision-tree coverage checker.
      Nested tuples, parameterised constructors and lists now work; missing inner
      cases are still rejected. Regression cases:
      The simplest case is a nested tuple, which has only one case to cover:

  ```
  let f = \p ->
    match p with
    | ((a, b), c) -> a

  f ((1, 2), 3)
  ```

  `(a, (b, c))` is covered too. With constructors:

  ```
  type Maybe a = Just a | Nothing

  let g = \m ->
    match m with
    | Just (Just x) -> x
    | Just Nothing -> 0
    | Nothing -> 0

  g (Just (Just 3))
  ```

  And nested lists:

  ```
  let h = \xs ->
    match xs with
    | [] -> 0
    | [] :: _ -> 1
    | (y :: _) :: _ -> y

  h [[5]]
  ```

  The cause was `tyArgsGuess` in `FHM/SurfaceBridge.lean` using `Unit`
  placeholders, which erased the type structure needed by nested switches.

- [x] **Self-referential constructor fields only parsed last.** In a type
      without parameters, `type T = Leaf | Node T Int T` was read as
      `Node (T Int T)`, and parentheses didn't help. Fixed in 897be46: constructor
      fields are now type atoms, as in Haskell and Elm. Worth a look at what else
      the field parser accepts too eagerly (see the next entry).

- [x] **Parser swallows a bare program body after a `type` declaration.** If
      a `type` declaration is followed directly by the program's final
      expression, the parser reads that expression as an extra constructor field
      of the declaration's last constructor:

  ```
  type Color = Red | Green | Blue

  Red
  ```

  This fails with `[lower] lowering failed`, because `Blue` now appears to
  take a `Red` argument. `(Red)` fails the same way. Any `let` between the
  declaration and the body hides the problem. The constructor-field parser
  (`dataCtor` / `ctorField` in `FHM/Unverified/Surface/Parse.lean`) should
  stop at the end of the declaration's layout block. Fixed: a constructor
  field on a later line must be indented past `type`, so the declaration ends
  at the next unindented line.

- [x] **Deep recursion crashes the evaluator with a native stack overflow.**
      Fixed in the CLI/playground runner: an iterative whole-expression depth
      check stops evaluation above depth 512 with `eval.depthLimit`, located at
      the program entry expression. This also checks zero-fuel and final-value
      paths, and preserves the completed step count. The verified `runSafe` and
      reduction theorems are unchanged; this guard does not establish a formal
      native-stack bound or protect earlier parsing/typechecking stages.

  Original reproductions:
  `fhm run` aborts with `Stack overflow detected. Aborting.` (in the
  playground the child process just dies) once evaluation gets deep enough,
  with or without `--fuel`:

  ```
  let sum = \n -> if n < 1 then 0 else n + sum (n - 1)

  sum 100000
  ```

  `sum 10000` works. `let x = x + 1` (top-level or local `let`s are
  recursive) hits the same wall: it unfolds to `((x + 1) + 1) + …`.
  Cause: `SmallStep.step` recurses down the evaluation context to find the
  redex, so one step needs native stack proportional to the context's depth,
  and the step budget can't help, since a single step overflows. Tail calls
  (`let loop = \n -> loop (n + 1)`) are fine and stop at the budget.

  Longer-term option: evaluate with an explicit continuation stack, so
  evaluation-context depth is limited by memory, not the native stack.
  Separately, OCaml rejects
  `let rec x = x + 1` outright ("This kind of expression is not allowed as
  right-hand side of let rec"); FHM could reject non-function recursive
  definitions too.

- [x] **A type and a constructor with the same name are confused by hover and
      go to definition.** Fixed: the parser records type-name, type-variable and
      pattern-constructor references with their namespace. With `type Box a = Box a`,
      annotations and constructor fields resolve to the type, while expressions
      and patterns resolve to the constructor. The shared editor resolver respects
      occurrence kinds; `hover-syntax` and CLI/editor canaries cover the fix.

## Future evaluation strategy

- [ ] **Call-by-need for ordinary and pattern lets.** Desired future behavior:
      defer a binding's RHS until its first actual use, then cache and share the
      result. An unused `loop 0` binding should not block returning `42`, including
      a binding mentioned only in a branch that is never taken; multiple demanded
      projections should not repeat RHS work.

  **Decision: defer this larger project.** For now, ordinary and pattern lets
  use call-by-name: unused computations can be discarded, but uses may repeat
  evaluation. Do not make pattern lets strict as an interim step. Call-by-need
  needs explicit shared runtime cells/environments, recursive-binding handling,
  and machine safety proofs; the HM typing rules and per-name generalisation
  can remain the same. Consider an explicit continuation stack alongside this
  work to address the native-stack overflow. Function-argument strictness is a
  separate decision. This does not replace the near-term evaluator depth guard.

- [ ] **Recursive-value checks — decision deferred.** Mull over the policy
  before implementing a new rejection check. Keep call-by-name lets and the
  operational depth guard; do not switch to eager bindings or restrict ordinary
  recursive definitions in the meantime.

  Takeaways from the discussion:
  - Fuel counts reductions; the guard measures expression depth. Unfolding
    `x = x + 1` grows pending additions almost every step, whereas `sum` also
    spends steps on calls, arithmetic, comparisons and branch selection.
  - Elm 0.19.1's top-level checker rejects cycles of direct dependencies,
    excluding references delayed under lambdas. Its local-let checker is
    stricter: every named member of a recursive component must have arguments;
    recursive destructuring is rejected. These are different acceptance rules.
    [Top-level source](https://github.com/elm/compiler/blob/0.19.1/compiler/src/Canonicalize/Module.hs)
    / [local-let source](https://github.com/elm/compiler/blob/0.19.1/compiler/src/Canonicalize/Expression.hs).
  - OCaml permits some recursive data values, not just functions. Its analysis
    checks recursive-variable access modes and allocation size to prevent
    inspection of unfinished values. `let rec ones = 1 :: ones` creates a
    cyclic cons cell: immutable after construction, with its tail pointing back
    to itself. Lists still use nil/cons. FHM's current finite expression/value
    representation and strict constructor arguments do not support that cyclic
    value; evaluating its FHM spelling keeps unfolding. Supporting such graphs
    would require runtime/operational-semantics work.
    [OCaml checker](https://github.com/ocaml/ocaml/blob/5.4/typing/value_rec_check.ml).
  - Evaluating every binding would make an unused `x = x + 1` diverge, but would
    not eliminate false positives: `x = if True then 42 else x` still terminates.
    Under current call-by-name semantics, `let x = x + 1; 42` also terminates.
  - Options: a simple recursive-lambdas-only restriction; a more permissive
    conservative initialization/dependency analysis; or a narrower detector
    proving divergence when a flagged binding is actually demanded. Passing
    any of these does not establish termination of arbitrary function calls.
  - A separate acceptance check can leave HM typing and existing safety
    theorems unchanged. Prove the checker implements its specified predicate;
    for a narrow mandatory-demand detector, aim to prove flagged bindings
    cannot produce a value when demanded. Conservative syntactic policies
    cannot promise rejection implies divergence. Actually changing let
    evaluation or adding cyclic runtime values would require corresponding
    operational-semantics/proof changes.

## Errors and diagnostics

- [x] **Errors as data in inference and lowering.** Native unification,
      annotation checks, expression/recursive inference, declaration elaboration,
      structural lowering and provenance construction now return typed failures.
      Compatibility `Option` APIs project the same workers. Native public APIs
      retain soundness, completeness, principality and rejection guarantees;
      lowering success is characterized by its declarative relation. CLI/editor
      diagnostics render native reasons and source paths without stripping
      annotations or rerunning inference. Provenance metadata failures are
      distinct from source rejection. See [typed-error migration](docs/typed-errors.md).
- [ ] **Better error messages.** Native reasons now distinguish unbound names,
      unknown types/type variables, arity errors, invalid declaration fields,
      duplicate names, annotation failures, rigidity, escaping variables and
      recursive-state failures. Application errors retain their precise spans.
      CLI and editor share codes, messages and source locations. Further wording
      and context improvements can build on the typed data without diagnostic
      rechecking.
- [x] **Error recovery.** The editor recovers independent declarations,
      top-level binding/SCC groups, and nested source regions, with safe parser
      and lexer resynchronisation. `fhm diagnose` reports independent failures
      together and preserves checked hovers, documentation and navigation.
      Complete valid annotations cut dependencies as declared editor interfaces;
      conditional types retain their assumptions. Other failed bindings
      display `type unknown (error in …)` instead of receiving guessed types.
      Fully checked programs retain the original artifact path. `fhm run` and
      the verified acceptance/safety APIs still require a fully checked program.

  - [x] Recover independent top-level groups using native contextual inference.
  - [x] Suppress dependent cascades and preserve lexical shadowing/navigation.
  - [x] Demonstrate multiple precise errors in [scratch/error-recovery.fhm](scratch/error-recovery.fhm).
  - [x] Recover independent regions within recursive groups and nested expressions;
      unsigned failed SCC members and failed expression results remain unavailable.
      See [the nested showcase](scratch/error-recovery-nested.fhm).
  - [x] Recover declaration environments by dependency/conflict groups.
  - [x] Resynchronise after top-level parse failures while withholding rejected headers.
  - [x] Shared handwritten partial expression parsing at delimiter/grammar boundaries,
      with a frozen strict baseline, independent generated ASTs, mutation/scope
      tests, and strict-success compatibility theorems. See [partial parsing](docs/partial-parser.md).
  - [x] Preserve healthy prefix code and recover safe boundaries after lexer failures.

      See [editor recovery](docs/error-recovery.md) for the current boundary.

## Editor tooling

- [ ] **Richer hovers.** Constructors now show their enclosing data declaration
      below the highlighted signature and documentation, at definitions, expression
      occurrences and pattern references in both editors. Use-site signatures stay
      instantiated, while the declaration preserves the source type-parameter names.
      Remaining ideas:

  - [x] Show a constructor's full declaration, not just its type.
  - [ ] For annotated bindings, show the inferred type when it differs from the
        annotation.
  - [x] With top-level recovery, show `type unknown (error in …)` for failed
        bindings and their dependants, preserving lexical identity.

- [x] **Missing-case witnesses.** Non-exhaustive matches now name missing
      patterns (`missing: Just Nothing`) in both `fhm run` and `fhm diagnose`.
      Examples come from the compiled decision tree and inferred scrutinee types,
      retaining tuple/list syntax and nested constructors. JSON includes
      `code: "match.notExhaustive"`, `missingPatterns` and `moreMissing`; at most
      four examples are shown. Hovers remain available alongside the diagnostic.
      If a scrutinee type is unavailable (such as an eliminated branch), the
      diagnostic keeps its generic wording. Pattern lambdas reuse this for rejected refutable parameters; pattern lets
      should do the same.

- [ ] **Formatter**: an elm-format equivalent. One canonical layout for FHM
      source, as `fhm format`, with format-on-save in the editors. Hovers would
      reuse its printer for declarations and long signatures. Today a type's hover
      uses a fixed one-constructor-per-line layout (so constructor docs fit), and
      long signatures stay on one line. The printer has to keep comments where
      they were, so the parser needs to keep them with their positions; the lexer
      already emits them as tokens.

## Playground

- [ ] **Embeds and "Open in playground" links.** Let the README, the language
      guide and other docs link each code block into the playground (a share
      link built at docs-build time), and maybe an embeddable read-only/runnable
      view for iframes. Deferred until the playground has been battle-tested.

## Language features

- [ ] **Type holes** in annotations, e.g. `Int -> (_, Bool) -> _ -> Int`.
      Each `_` is an unknown type to be inferred.
- [ ] **Named holes** `_a`: like `_`, but every `_a` in the same annotation
      stands for the same unknown type. They are inferred, not fixed.
- [ ] **Head-binder syntax**: `let f (x : a) y (z : c) : Int = ...`. The point
      of the syntax is that each parameter and the return type can be annotated or
      not, independently. A fully annotated head can already be lowered, but
      anything less is a partial annotation, so this needs type holes.

- [x] **Patterns in lambda parameters**, e.g. `\(a, b) -> a`.
      Compound parameters lower to a hidden argument and a singleton match, with
      verified lowering, typing and coverage proofs. Nested tuples and exhaustive
      single-constructor patterns work, including multiple parameters and whole
      pattern annotations (`\((x, y) : (Int, Bool)) -> x`). Constructor applications
      and cons patterns require parentheses. Refutable parameters are rejected with
      missing-case examples; pattern binders retain inferred hovers and definitions.
- [x] **Pattern lets**, e.g. `let (q, r) = divMod n 10`, locally and at the
      top level.

  - **Generalised, name by name.** Desugar `let p = e in b` to
    `let t = e in let x₁ = match t with p -> x₁ in … in b`, one `let` per
    name `xᵢ` that `p` binds, with `t` a hidden name that source can't
    write. This uses the Haskell Report's projection translation (§4.4.3.2),
    with FHM's existing **call-by-name** evaluation: unused bindings are skipped,
    and demanded projections may evaluate `e` again. Each `xᵢ` is an ordinary
    `let`, so it's generalised as usual: `let (f, n) = (\x -> x, 1)` gives
    `f : ∀ a. a → a` and `n : Int`. No new typing rules. Generalising is
    safe because FHM is pure; OCaml, F# and SML restrict it only because of
    mutable references (the value restriction).
  - **Not recursive.** `e` can't mention the names `p` binds, and a pattern
    binding can't join a recursive group with other definitions; that's an
    error naming the cycle, like Elm's.
  - **Refutable patterns are rejected** by the exhaustiveness check, as for
    pattern lambdas.
  - **Top level:** the same translation, with `t` and each `xᵢ` as
    top-level bindings.

  [`recursion-language-comparison/FINDINGS-pattern-bindings.md`](./recursion-language-comparison/FINDINGS-pattern-bindings.md)
  compares GHC, OCaml, F#, SML and Elm. Every strict language rejects
  recursive pattern bindings. Generalising matches Haskell and Elm, the
  pure ones; Elm doesn't allow pattern bindings at the top level at all.

**Design decisions for partial annotations:**

- **Recursion.** A partial annotation (one with holes, or a head binder with
  unannotated parts) is not a complete type, so the binding is inferred like
  an unannotated one: it doesn't cut dependency edges and can't be used
  polymorphically inside its own recursive group.
- **Type variables.** A plain type variable such as `a` in a partial
  annotation refers to a type variable already in scope (from an enclosing
  annotation). If none is in scope, that's an unknown-type-variable error,
  as it is for complete annotations. Unknown types to be inferred are written
  `_` or `_a`.
- **New type variables on heads.** A head binder introduces new type variables
  with `{a}`, as in `let f {a} (x : a) y : a = ...`.

## Cleanup

- [x] `FHM/AnnotatedPolyRecErasure.lean` and `FHM/AnnotatedPolyRecHybrid.lean`
      are prototype proofs from the annotated polymorphic recursion work, still in
      the tree as historical artifacts. Removed from the default build; both
      modules can still be checked explicitly with `lake build FHMHistorical`.
- [ ] Recursive grouping intentionally computes two different partitions: the
      runtime SCC during lowering and the residual typing SCC during inference.
      Complete signatures cut type-dependency edges but do not cut runtime
      recursion, so both partitions must remain. Explore sharing dependency-graph
      construction or a common graph data model without conflating their edge
      policies.

## Ideas

### `fails`: code that must not typecheck

- [ ] Sometimes you want code in the codebase that shows an expression does
      _not_ typecheck: documenting where the type system draws a line, or pinning
      down that a mistake is caught. Today that code has to be commented out or
      kept in a file outside the build. Instead, a top-level declaration like

  ```
  fails (1 + True)
  ```

  would build only if its contents have a **type error**, and would itself be
  an error if they typecheck.

  Prior art: Idris 2's `failing "expected message"` blocks are almost exactly
  this. Also TypeScript's `// @ts-expect-error`, Rust's `compile_fail`
  doctests, and Haskell's `should-not-typecheck` (built on deferred type
  errors).

  Design notes:

  - **A declaration, not an expression or function.** Whether something
    typechecks is a property of an expression in its context, not of any
    value, so no function type could describe `fails`; giving it a type like
    `()` would misrepresent it. Like Idris's `failing`, it is a static
    assertion, in the same family as a type annotation (or Lean's `example`,
    or Rust's `const _: () = assert!(...)`). It has no runtime meaning, so
    purity is untouched.
  - **Only type errors count.** Parse errors inside the block are ordinary
    parse errors, and scope errors (unbound names, unknown type variables)
    should be too; otherwise `fails (lenght xs)` would pass because of a
    typo. Type mismatches are the valuable case.
  - **Expected errors.** Idris-style, a block could also state _which_ error
    it expects, so it can't pass for the wrong reason. With errors as data
    (see above) that could name an error kind (`fails TypeMismatch (...)`)
    rather than match a message string. Worth considering once errors are
    data; type mismatch alone covers the main use.
  - **Checked after inference.** Each block is recorded with its context
    during inference and checked once the whole program has been inferred,
    under the final substitution. Nothing flows back into inference, so this
    can be a separate pass (a side condition on the program) rather than
    part of the verified `Infer` relation. Blocks are dropped before Core and
    don't affect evaluation or the safety theorems.
  - **Leftover type variables are flexible.** Some types never become
    concrete, because the code really is polymorphic. Matching apartness
    (below), such variables are flexible: the block holds only if no choice
    of them makes its contents typecheck. Type variables bound by enclosing
    annotations stay fixed.
  - **Failures are real.** Inference is proved complete
    (`typecheck_accepts_iff`), so rejection means no typing exists at all,
    not that the algorithm gave up.
  - **Start at the top level.** Top-level `fails` declarations, where every
    name has its final type, avoid most of the questions about surrounding
    local variables. Nested blocks can come later, using the rules above.

### Type apartness via `fails`

- [ ] Assert that two expressions _cannot_ have the same type: the opposite
      of the usual "these have the same type" check, and often just as useful to
      document. The meaning wanted is **apartness**, as in GHC: the two types
      can't be unified however their type variables are chosen. Types that can
      be reconciled (`a -> a` and `b -> Int`, say) are not apart.

  No new type-system machinery is needed:

  ```
  let asTypeOf : {a} a -> a -> a = \x y -> x

  fails (asTypeOf e1 e2)   -- e1 and e2 are apart
  ```

  `asTypeOf e1 e2` typechecks exactly when the two types unify, so the `fails`
  block holds exactly when they're apart.

  This can't be wrapped in a user-defined function: inside
  `let apart = \a b -> fails (asTypeOf a b)`, the parameters `a` and `b` are
  just flexible type variables, so `asTypeOf a b` typechecks and the
  definition is itself an error. A nicer spelling (such as `e1 <!=> e2`) would
  have to be notation that expands to the `fails` idiom. (Comparing the
  _values_ isn't part of this: in HM, comparing values of different types is
  already a type error.)

  Building disequality into inference as a constraint instead (like Prolog's
  `dif/2`) would be much harder, and a type such as "`x`'s type differs from
  `y`'s" in `\x y -> x <!=> y` can't be expressed as a plain HM type.

### Row types

- [ ] Investigate row types (extensible records, maybe variants) before
      building anything: what changes in `Ty`, unification (Rémy's rows or
      Leijen's scoped labels), the inference algorithm and above all its
      completeness proof (`typecheck_accepts_iff`), and whether pattern
      compilation has to know about records. Write it up as a brief with an
      estimate. Worth doing after errors as data.

## EPL: versioned databases

The design is in [docs/versioned-db.md](./docs/versioned-db.md).

- [ ] **A callback that reads, in a function that reads too.** In
      `f {v} (g : Person v -> Int) (p : Person v) : Int = g p + p.age`, `g`'s
      effect is the implicit `e`, so it cannot also be `v`: the callback has to
      be written `Person v ->{v} Int`. It could be inferred, or at least the
      message could say so.
- [ ] **An empty draft.** Folding rows into one draft needs a first draft to
      start from, and there is no "no changes".
- [ ] **Shorter build of `EPL/Spec/Safety.lean`.** Its substitution lemmas for a
      `fix` and for `locals` duplicate ones in `OwnedSubst` and `Start`.
- [ ] **Loading data.** A program's db starts with no rows.
- [ ] **A nicer `f db0` for `f : !Db v ->{v} T`.** It is rejected
      (`readConsumed`): the db is given before the call's read. Some rewriting
      or hoisting could make it work. Not a priority.
- [x] **3e: generalise lambda `let`s over versions automatically** (done
      2026-12-28, in the surface: `EPL/Surface/Generalise.lean`).
- [ ] **Aron's review of the commits after 2026-12-10 19:21** (`c12a0f2`,
      `de4adff`, `ab8e7e7`, `99dec61`): metavariable sorts, `checkAffine`, the
      `inferProgram` convention and, mainly, deciding the notes in a pass after
      inference.
- [ ] **A draft that links to rows it inserts itself.**
- [ ] **Variadic `persist`.**
- [ ] **Whether columns get names** in the core.
- [ ] **Whether inference accepts more than `infer_complete` promises.** The
      theorem says that a reported ambiguity is a real one (`Settled`,
      `Ambiguous`). The converse, that an accepted program is never one of
      these, is false for a `_` that stands for a function type whose mode only
      the kind rule fixes, and unproved otherwise.
- [ ] **Getting at a row just inserted.** `persist` returns only the db, so the
      new row has to be found with a query.
- [ ] **`==`** on rows of one version and on plain data. There is only `<`.
- [ ] **A draft in a `let` has one version.** `let x = P { n = 1 }` cannot be
      persisted twice, and is an error if it is not used (`this binder's type
      is not determined`). As a function, `let x n = P { n = n }`, it works.
- [ ] **A recursive function cannot write and call itself with the new db**,
      which has another version. Passing an `AnyDb` works (`hireAll` in
      `EPL/examples/database.epl`).
- [ ] **A column of another entity**, `p.owner` for a `Person`, is reported as
      `Person` is not `Car`, not as a missing column.
- [ ] **Editor: suggestions after a dot.** There are none. Any error also turns
      off hover for the whole file, and an unfinished `p.` is a parse error, so
      this needs error recovery first.
