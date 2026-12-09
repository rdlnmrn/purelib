# Repository agent instructions

Read the [constructive rules](#constructive-proofs-and-dependencies) before
choosing a mathematical construction or proof route.

## Modules, visibility and placement

- Use Lean's explicit module system (`module` header). Keep declarations private
  by default; expose only APIs needed by real clients (`public section` for
  coherent groups). Decide visibility, body exposure, re-export and execution
  phase separately: expose definition bodies only where client reduction needs
  them, keep proofs private, and never put `@[expose]` on theorems or
  theorem-only sections. Read
  [module interfaces](docs/lean-development.md#module-interfaces-and-execution-phases)
  before changing exposure, native bindings or tool-module phases.
- Prefer ordinary `import`; use `public import` only for deliberate API
  re-exports (facades or signatures), never for proof-only dependencies or
  non-facade relays. Give callers direct imports for symbols they use, verify
  retained public paths in the same phase, and preserve synthesized instances
  and precedence when narrowing imports. Keep tactics/elaborators as ordinary or
  `meta` imports; never use `import all`, unused lint/tactic imports, compat
  options or compiler-private names.
- Avoid deeply serialized import chains: prefer fan-out DAGs (compact shared
  base + parallel sibling modules + optional thin facade) over linear
  `public import` staircases (`A ← B ← C`). Keep cross-domain bridges in
  separate leaf modules instead of pulling heavy domains into lighter owners,
  split definitions/interfaces from heavy proofs on slow critical-path hubs, and
  split multi-case fat hops into parallel siblings. Audit chains and relay edges
  with `scripts/audit-chains.sh`
  ([profiling.md](docs/profiling.md#break-serialized-dependency-chains)).
- Reusable sources live under `Purelib/` (`Purelib.*`); regressions under
  `TestPurelib/` (`TestPurelib.*`), reachable from `TestPurelib.All` or a
  standalone executable (run `scripts/check-purelib-surfaces.sh` when
  adding/moving/removing modules). Keep publications, optional examples and
  generated fixtures in their established targets; use narrow standalone targets
  for interim checks. Group examples by subject (demonstrations in examples;
  exhaustive checks in regressions); retire superseded stepping-stone examples
  and internal-step tests once covered by final examples and
  public-contract/obstruction regressions. Library, example and publication
  modules must not depend on regressions; facades must not pull in chapters or
  optional fixtures; publication claims must stay publicly reachable from their
  facades. Check existing subject trees and singular/plural sibling names before
  adding a path (avoid parallel trees like `Algebra/Polynomial/` beside
  `Polynomial/`, or `Numerator/` beside `Numerators/`); delete emptied modules
  rather than leaving forwarding stubs (top-level publication facades excluded).
- Place declarations by mathematical object and operation, not caller or
  motivating theorem (intrinsic CCL operations belong in `Purelib.Data.CCL`),
  discoverable in the object's namespace. Name modules by subject/test role:
  never split into `Part1`/`Part2`, avoid vague `Common`/`Shared`/`Bridge`
  catch-alls (reserve `Common` for mathematical notions like common refinements;
  use specific names like `SharedDenominator`, `CommonTarget` or `Harness`),
  omit redundant `Finite`/`Constructive` qualifiers, and avoid catch-all
  contexts, suffix-based collections and one-definition files.
- Keep module trees shallow (aim for ≤ 7–8 path components; group related stages
  as siblings under one owner directory rather than staircase folders). Do not
  create a single-file `Foo/Basic.lean` leaf when no sibling `Foo.lean` exists:
  start with `Foo.lean` and add `Foo/` only once multiple real submodules need
  it.
- Declare groups inside their owner namespace (normally matching the module)
  with short names and references. Consolidate redundant namespace/section
  wrappers after checking variables, options, local instances and scoped
  registrations; do not wrap individual declarations in boilerplate
  `section ... end` blocks or leave unbalanced bare `section`s behind. Do not
  introduce authored `_`-prefixed namespace components (`_root_` and compiler
  private/hygiene names excluded). Read
  [namespaces and source moves](docs/lean-development.md#namespaces-openings-and-source-moves)
  before moving declarations or changing scope boundaries.
- Prefer opening a parent namespace with a short qualifier (`Matrix.determinant`);
  one alias for a disambiguated type/namespace is fine without renaming its
  functions. Share dependency openings across coherent groups, preserve name
  resolution, implicit parameters and instances, and follow
  [namespace linting](docs/linting.md#repeated-namespace-prefixes). Keep imports
  narrow and acyclic; do not impose namespace allowlists or mandatory
  core/adapter barriers.
- Document source declarations (one summary sentence for trivial declarations;
  blank line + brief explanation of object/claim/conditions for nontrivial
  ones), describing the declaration itself rather than callers. Keep `/-! ... -/`
  module docstrings to a brief subject summary without declaration inventories,
  migration ledgers or copy-pasted headers. Keep blank lines empty and use at
  most two consecutive newlines in Lean sources (preserving string literals).

## Constructive proofs and dependencies

- **Default to a maximal-rational, purely algebraic formulation** (Wildberger's
  rational trigonometry): where an exact rational or explicit-field construction
  exists (quadrance, spread, cross, rational turns, resultants/discriminants,
  Sturm/Cauchy indices, finite extensions, formal series), keep exact tiers
  (literal `=`) rather than introducing square roots, transcendentals, `2π`, or
  approximation machinery unnecessarily.
- **Use CCLs wherever approximation is needed**: do not relegate `CCL` to a thin
  outer layer. When a proof or construction genuinely requires ε-approximation
  or non-rational limits, use CCL properties (contracting cylinders, projective
  decoding, finite-prefix persistence, transducers, Möbius structure) wherever
  they simplify work over ad-hoc ε-ball or Cauchy plumbing—without turning exact
  rational proofs into approximation proofs.
- **Check the construction before choosing a proof, API or import.** Apply these
  rules even where automated admission checks are still being implemented.
  Exclude general quotient primitives (`Quot`, `Quot.mk`, `Quot.lift`,
  `Quot.ind`) and `Quotient` routes from the retained mathematical closure,
  including axiom-free uses; reuse explicit finite normalization and comparison
  at the mathematical owner.
- Exclude unrestricted recursive child families such as `Nat → Tree`, including
  their carriers and whole-structure recursors. Require finite coverage of all
  original child positions and an admitted finite whole construction. Beyond
  `Fin n`, retain an executable list of original indices and its exhaustive
  coverage law (reusing existing enumeration owners). Erased existence/finiteness
  proofs and finite samples do not supply executable coverage.
- Use structural recursion or a checked finite termination argument; generic
  `Acc` and `WellFounded.fix` routes require a specific admission rule. Review
  generated recursion, actual callees and callback contracts before relying on
  an executable construction, and preserve client unfolding and simplification.
- Apply mathematical restrictions to admitted constructions and their complete
  proof and execution dependencies. Untrusted producers, tactics and scripts may
  use host facilities when outputs are checked for the intended claim and
  inputs; retained helpers and unchecked verdicts remain dependencies regardless
  of name, location or meta status.
- Inspect the pinned Lean implementation before proposing foundation choices
  (distinguishing notation from elaborated dependencies and checking finite
  specializations; retain impredicative `Prop`). Enforce construction policy via
  the axiom-checking workflow's rule whitelist with checked side conditions,
  preserving explicit module scopes and full dependency checks; unknown cases
  block certification (add justified rules, never namespace exemptions). Use the
  checked Lake build for scoped verification and full coverage before `master`
  integration.
- No `noncomputable`, `classical`, choice-based shortcuts or choice-derived
  enumeration (`Fintype.ofFinite`). Retain executable finite constructions.
  Prefer direct proofs with explicit witnesses; use contradiction only for
  negative goals or when no comparably clear constructive proof exists.
- Audit Mathlib declarations, instances and transitive proof/import dependencies,
  not just statements or module names. Do not import or use infinity-dependent
  routes (infinite carriers/cardinality, completed infinite objects, compactness,
  completion, infinite series). Finite fields are the explicit exception when
  carrier, enumeration, decidability and witnesses are executable data (without
  relaxing choice restrictions). Use the narrowest audited finite algebraic
  dependencies.
- Do not introduce new `implemented_by` uses, including programmatic
  replacements (existing project/upstream uses remain permitted; removing them
  is not a prerequisite for unrelated work). Require admitted finite termination
  arguments and callback contracts (no step bound unless the API promises one).
- Admit selected standard runtime primitives under explicit execution-trust:
  inspect and identify their admitted finite logical definitions, pinned native
  implementations and input/result/callback contracts (Core origin alone is
  insufficient). Native correctness/termination under those contracts are
  trusted without a C correspondence proof; keep callback, mathematical-evidence
  and `implemented_by` checks. Project-added `extern` bindings remain deferred
  until a surviving certified use requires a decision.
- Keep source-facing mathematical declarations and their full transitive
  dependencies (including private/generated proofs) axiom-free under the
  authoritative checker; IR-only inventories are diagnostic only.
- Prefer direct proofs or kernel `decide`; never introduce `native_decide`
  proofs or axioms. Read
  [constructive proof techniques](docs/lean-development.md#constructive-proof-techniques)
  before changing proof routes and audit retained tactic, simp and indexing
  dependencies. Import `Purelib.Tactic.QuotientFreeOmega` directly for
  `omega0`/quotient-free `omega`, preserving the frontend when narrowing
  imports.

## Owned data and public APIs

- Separate mathematical owners, requests, retained realizations, comparison
  certificates and execution outcomes. Reference the parent owner
  (`parent : Parent`) instead of copying parent fields plus `*_original`
  equality witnesses; small certified views and reducible aliases may shorten
  interfaces while preserving parent identity and defining equations.
- Reuse existing owners before adding records. Enforced by
  `scripts/check-purelib-surfaces.sh` (with no-stale-ratchets) and
  `build verify`: cap `structure`s at **8 fields** (hard kernel cap **10**) /
  **15 header binders** / **3 `*_original` witnesses** / **3 uncached
  `(x, x_eq)` pairs**, `inductive` constructors at **15 binders**, declarations
  at **30 binders**, modules at **50 `variable` lines**, and disallow SoA
  parallel-field clusters, nested `Sigma`/`PSigma`, ≥ 4-way `Prod` (aliases &
  fields), multi-parent `extends`, and wide `extends` (> 8 own / > 12 flattened
  fields). Use named projections (never `.1`/`.2`) on named `structure`s
  (`linter.style.numericStructProj`). Pair caches with `Purelib.Data.Cached`,
  separate `Type` data from `Prop` laws, prefer composition (`base : A`) over
  `extends`, split SoA into AoS/`Fin k`, and bundle telescopes
  ([compact records](docs/lean-development.md#compact-record-design)). Share
  branch logic across interpreters, replay views and queries, verifying values,
  traces, failures, fuel and cache reuse.
- Cache expensive executable data with specification equalities and consume
  those exact caches downstream (readback equality alone does not prove reuse).
  Retain factors outside entry producers and pass retained tails with
  original-tail identities rather than recomputing them.
- Keep exact readback, refinement, operational agreement, quantitative
  comparison, geometric correspondence and replay agreement distinct, retaining
  input owners, relation witnesses, residuals, bounds, payments, ordered signed
  occurrences, chart witnesses, factors, constants, stage floors and
  paired/conjugate/magnitude data.
- Public checking/preparation APIs return typed certificates of success,
  invalidity (proving the violated condition) or inconclusive finite attempt
  (retaining attempted data, unresolved obligations, bounds, budget/depth and
  stopping reason linked to the procedure). Reuse cached work; a failed attempt
  proves no global impossibility; booleans are internal only.
- Provide named constructors, projections and transports so clients avoid
  rebuilding records or re-proving ownership. Introduce shared abstractions for
  demonstrated contracts (two+ consumers); avoid speculative metadata/tracing.

## Changes and consumer migration

- Replace APIs atomically across all consumers (`scripts/`, generators, tests,
  examples, publication/build tooling), removing unused implementations and
  compatibility wrappers and reporting blocked consumers explicitly. Preserve
  public contracts, executable bodies, fields, witnesses and failure semantics
  unless authorized; placement work is not algorithm replacement. Expose needed
  private originals under their mathematical name rather than copies or `_public`
  names.
- Check existing owners, active branches and handoffs before adding or exposing
  a claim; reuse or generalize owners rather than writing parallel proofs. When
  adding a third concrete instance of a finite structure or arithmetic family
  (e.g. per-prime fields or fixed-degree instances), or duplicating algebraic
  lemmas across scalars (`Rational`, `Gaussian`), factor shared proofs through
  one parameterized or generic owner with thin named instantiations.
- Match verification to the promised preservation contract; follow
  [source migration](docs/lean-development.md#namespaces-openings-and-source-moves)
  and [compiled comparisons](docs/compiled-tracing.md#choosing-a-comparison-contract).

## Documentation upkeep

- Keep documentation concise and current: delete completed plans, prune done
  roadmap items, repair links, extend existing guides and keep declaration
  contracts in source. Keep technique guides (`docs/profiling.md`) procedural
  (symptom, cause, repair) without logs, tables, temp paths, PIDs, receipts or
  routine audit counts.

## Generators and build performance

- Give each reusable module one Lake library owner, keep Lake namespace glob
  directories in Git, and verify a full build after adding a glob.
- Prefer executable library constructions and compact generic proofs over
  precomputed certificate dumps or bespoke search harnesses; keep expensive
  numerical/replay outputs in ignored worktree-local stores.
- Prefer direct Lean regressions with fixed inputs and finite budgets; avoid
  test-only persistence/serialization. Size numerical demos to small inputs and
  coarse accuracy; keep stress trajectories optional.
- External generators/oracles are allowed only as temporary branch scaffolding
  (kernel-checked within a compact source budget) and must be retired before
  completion so final Lean sources and regressions stand alone. Derive
  constructor injectivity via `constructive_injectivity TypeName`
  ([constructor certificates](docs/constructor-certificates.md),
  [proof generators](docs/lean-development.md#proof-generators)).
- For resumable jobs and Clojure tooling, use atomic incremental checkpoints
  separating provenance from validity (`purelib.verification.compatibility`),
  stop supervisors and detached descendants before replacing a worker, and
  follow [checkpoint guidance](docs/profiling.md#reuse-completed-work-not-just-logs)
  and [tooling conventions](scripts/README.md#tooling-tests).
- Keep ordinary Lean limits: never add `maxRecDepth`/`maxHeartbeats` overrides
  or weaken watchdogs. Diagnose slow builds via
  `scripts/run-lake.sh --profile --threshold 0 build MODULE` (not ad-hoc `lean`;
  [profiling.md](docs/profiling.md)). Use nominal `structure`s at cache/owner
  boundaries (`toLCNFType` ignores `def` aliases and `irreducible`), factor
  scalar steps (`ring1`, `simp`, `decide`) outside large telescopes, match
  recursive helpers on their spine alone, reuse table-readback lemmas or
  `decide +kernel` for large finite tables, and scope `local irreducible` around
  proofs unfolding large cached banks.
- Size host-audit pools from whole-worker RSS and available memory; budget
  subagents separately. Check full emission early
  (`scripts/run-lake.sh --profile --threshold 30 build ...`) after exposure,
  inlining or dependent-type edits, and update
  [profiling.md](docs/profiling.md) for new bottlenecks and repairs.

## Verification and working practice

- Tie supporting work to a deliverable or blocker; reuse passing checks when
  inputs are unchanged. Inspect each command's exit status and live output
  before staging, committing or publishing.
- Always work on a topic branch, never `master` or detached HEAD unless
  authorized. Continue existing tasks in place; create new task worktrees via
  `scripts/worktrees.sh create TOPIC` and retire merged ones with `retire TOPIC`
  ([task worktrees](scripts/README.md#task-worktrees)). Preserve pre-existing
  changes, stage only task changes, make coherent checkpoint commits, and keep
  work on its branch until integration is requested.
- Record pinned upstream revision, protected contract and removal test for any
  third-party patch; check upstream fixes first.
- Keep tracked PDFs in sync with TeX sources in the same commit
  (`scripts/build-papers.sh`, rebuilding both CCL PDFs for shared CCL edits).
- During branch work, run `scripts/run-lake.sh build <targets>` on changed
  modules and affected consumers (`--wfail` built in; authoritative for axiom
  policy; zero warnings). Reserve full `scripts/run-lake.sh build verify` for
  merge readiness; doc-only changes need no Lean build, and script-only changes
  need relevant `scripts/check-tooling.sh` suites. Bound concurrency explicitly:
  `LEAN_NUM_THREADS=<N>` (shared across `build verify` via
  `PURELIB_JOBSERVER_FIFO`), `--jobs <N>` on `check-tooling.sh`/`check-modular.sh`,
  and `--cores`/`--heap-mib` on `scripts/run-clojure.sh`
  ([resource limits](docs/verification.md#resource-limits-for-agents-and-standalone-commands)).
- Keep all declared libraries in `defaultTargets`, and only executables wired
  into `verifyRegressions` (opt-in harnesses/benchmarks stay non-default).
  Preserve native linter providers for Core-only sources
  ([linting.md](docs/linting.md)).
- Branch work may retain disclosed timing debt without waiving correctness or
  `--wfail`. Before `master` integration (`git merge --no-ff --no-commit <topic>`),
  changed modules, affected consumers and independent checks must compile freshly
  in < 30s with full emission. Follow [verification.md](docs/verification.md) for
  integration, watchdogs (2m module / 5m regression + 15s grace; never auto-raise),
  release checkpoints and `--no-build` currentness. Diagnose audit failures with
  `scripts/trace-axiom.sh` ([compiled tracing](docs/compiled-tracing.md)), not
  ad-hoc `#print axioms`.
- Serialize builds and artifact readers in the same worktree (freeze Lean source
  edits during checked builds; follow
  [profiling setup](docs/profiling.md#keep-profiling-setup-cheaper-than-the-probe)
  for `.lake/BUILD.lock` and canonical 7-part staging, and prefer `.ilean`
  `references` + reverse imports before launching an aligned LSP server per
  [LSP alignment](docs/profiling.md#align-lsp-workers-with-the-checked-native-frontend)).
- Keep `AGENTS.md` concise (< 20 KB), actionable and current: consolidate
  related rules and remove superseded ones. Give concrete progress updates
  roughly every 60 seconds.
