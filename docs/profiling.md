# Diagnosing and fixing slow Lean builds

Use this guide to locate expensive module builds and repair their causes across
elaboration, kernel checking, generated declarations, artifact emission,
imports, host readers and build scheduling. Keep chronological logs, benchmark
tables, temporary paths and receipt inventories out of this document.

Use ordinary Lean limits (`maxRecDepth`, `maxHeartbeats`) and preserve
mathematical contracts, retained owners, executable data and constructive proof
dependencies. Compiler internals below refer to the pinned toolchain; recheck
them after an upgrade.

## Timing targets and watchdogs

- **Integration target**: before merging into `master`, changed project modules
  and affected consumers must compile freshly in **under 30 seconds** with
  complete artifact and code emission (see
  [timing scope](verification.md#timing-scope-and-measurement)). Branch work may
  retain disclosed timing debt. Unaffected modules need no profiling; cached
  Lake checks establish no timing.
- **Watchdogs**: every module build runs under a **2-minute** wall-clock limit;
  regression tests, numerical runs, harnesses and generators run under a
  **5-minute** limit, each with a **15-second** termination grace (`SIGTERM`,
  then `SIGKILL`). Investigate overruns before retrying; never auto-raise
  deadlines. Only an explicitly user-authorized release budget may set
  `CCL_MODULE_TIMEOUT_SECONDS` (up to 300 s), which is recorded in the run's
  metadata and input bindings.
- **Stable SDK overlay**: host supervision updates (deadlines/helpers) reuse the
  validated overlay path so Lake traces are not invalidated when the compiler
  and headers are unchanged.

## Identify the expensive phase

Start with a focused profiled build:

```sh
scripts/run-lake.sh --profile --threshold 30 build MODULE
```

Reports live under `.lake/build-profiles/` and probe caches under
`.lake/build-profiles/probe-cache/`. Cached modules are unmeasured. Use
`--threshold SECONDS` for focused investigations (e.g. `0` for one module) and
`--profile-jobs N` (`1..4`, default `4`) for concurrent diagnostic replays,
keeping `LEAN_NUM_THREADS` fixed across comparisons.

- **Four replay modes**: quiet full, import-header, checking-only, and Lean
  profiler. Each mode is cached independently; a failed ordinary build or failed
  quiet replay fails the command, while a nonzero profiler exit is reported
  separately. Timeouts are always failures even after a zero raw exit.
- **Avoid trace-formatting skew**: nested profiler frames overlap (do not sum
  them), and pretty-printing huge shared terms can dominate or exhaust
  heartbeats. Set `trace.profiler.output` with `trace.profiler.output.pp=false`
  when formatting dominates, and judge repairs on quiet runs.
- **Separate contention from intrinsic cost**: broad parallel timings include
  worker contention and Lake slot waiting. Check `.lake/module-times/lean/` for
  the module's own elapsed time and replay threshold-crossing modules in
  isolation with the same `LEAN_NUM_THREADS` and explicit `-jN` (including
  `weakLeanArgs`).
- **Allocator and concurrency**: `scripts/run-lake.sh` defaults
  `MIMALLOC_EAGER_COMMIT=0` and `MIMALLOC_ARENA_EAGER_COMMIT=0` (honoring
  explicit overrides). If native stacks spend kernel time in the allocator,
  compare allocator settings under identical inputs. If a long `Kernel` frame
  waits in `to_kernel_env` or `Task.get`, inspect active compiler workers before
  editing proofs.
- **Check initializers and `#eval`s**: a dependent `#eval` expanding a large
  concrete fixture should call an abstract checked helper on that fixture (or
  move heavy numerical execution to a supervised native regression). If a native
  executable stalls before `main`, sample its module initializers for eager
  closed values.
- **Bounded dependency traces**: `scripts/trace-axiom.sh` bounds expression
  previews while still traversing complete dependency closures.

### Symptom-to-repair quick reference

| Symptom or sampled stack | Likely cause | First repair to try |
| --- | --- | --- |
| Small target launches many prerequisite jobs | Import fanout / broad facade | Narrow imports; build the actual provider before aggregate targets |
| `writeModule` / symbol-frequency → `collectDeps` | Traversing large dependent signatures | Name parameter, field and closed proposition `def` aliases; verify shared-node collector patch is active |
| `mkInjectiveEqTheorem` / `mkInjectiveTheorems` → `collectDeps` | Generated equality helpers over expanded types | Name dependent field types and ownership/bound propositions |
| `elabFunValues` → `containsFVar` / `hasAnyFVar` | Section-variable analysis / unused-section-var linter | Compact types; `include` already-retained variables or declare explicit telescope / closed `Prop` alias |
| `Meta.kabstract` during `rw` | Abstracting over a large dependent payload | Use `congrArg`, `congrArg₂` and explicit `Eq.mpr` / scalar transport |
| `LCNF.inlineMatchers` / `Meta.AbstractNestedProofs` | Nested dependent constructors and proof terms | Factor into named helpers; retain accessible theorem calls without dependent `let` capture |
| `LCNF.toLCNFType` / `isPropFormer` / `inferLambdaType` | Full-transparency unfolding of nested dependent tuples | Give the cache owner a nominal `structure` boundary (aliases/irreducibility do not stop `toLCNFType`) |
| `Meta.letToHave` / `letToHaveValue` | Unfolding dependent owner transports | Retain certified pair before payload construction, or scope `set_option cleanup.letToHave false in` |
| `isDefEqProjDelta`, `whnf`, `reduceMatcher?` | Conversion through computed owners or adapters | Retain preparation as field + equality; pass cached values explicitly; use `dsimp only [Adapter]` |
| `addSmartUnfoldingDefAux` / `processPreDef` | Large constructors or multi-discriminant matches in recursion | Factor nonrecursive constructor helpers; match only on the inductive spine |
| `ToDepElimPattern.savePatternInfo` | Deeply nested tuple pattern match | Read required fields via projections and bind shared tails |
| `environment::add_definition` / `Kernel` + `whnf` under `decide` | Kernel conversion, normalizing caches, or `decide +kernel` capturing a large `variable` telescope in its private `_decide` theorem | Factor closed scalar arithmetic and `decide` / `decide +kernel` lemmas outside large `variable` telescopes; specialize readback laws to scalars first |
| `Meta.mkNoConfusion` → failing `Meta.isDefEq` | `structure` parameter telescope expands through `abbrev`s into heavy semireducible helpers during `noConfusion` generation | Scope `attribute [local irreducible]` on the underlying semireducible helper definitions around the `structure` declaration |
| `Meta.realizeConst` on `.eq_1` / `.eq_2` | `rewrite [defName]` or multi-discriminant recursion case-splitting nested `if`/`match`es generates giant equational theorems | Factor structural recursion into a spine-first loop with non-recursive branch helpers, and unfold via `change` instead of `rewrite [defName]` |
| `foldRelevantConstants` / `getFunInfoAux` (`LibrarySuggestions`) | Theorem indexing over huge interfaces | Compact statements; split construction and readback groups along dependency order |
| `MetavarContext.MkBinding` under `elabLetDeclAux` | Nested term-style `have` retaining unresolved dependencies | Elaborate the pure branch in a `by` block with local proof statements |
| Delay after kernel/IR output before `.ilean` | UTF-16 column conversion on huge generated lines | Wrap generated source deterministically at ~120 columns |
| Repeated Lake `Task.get` without compiler children | Build-driver scheduling / stale overlay | Inspect process tree and see [build-driver recovery](#diagnose-the-build-driver-before-blaming-a-proof) |

## Isolate the expensive declaration

1. **Fix earliest errors first**: missing owner names become auto-implicits and
   missing public imports trigger long failed unification attempts.
2. **Bisect with complete prefixes**: run
   `scripts/run-lake.sh --profile --threshold 0 build MODULE`, or pass
   `--source-file CANDIDATE.lean` to test namespace-closed prefixes without
   editing production files (preserving imports, options, instances and
   sections). Always verify the complete module afterward: shortening an early
   declaration can push conversion onto a later one.
3. **Separate statement from proof**: test a tiny importing probe with only the
   declaration signature, then add the proof. For heartbeat failures, record
   `IO.getNumHeartbeats` / `Lean.getRemainingHeartbeats` relative to
   `Core.Context.initHeartbeats` at proof entry and before suspect steps.
4. **Isolated systemd probes**: the Clojure probe driver runs the checked native
   compiler in an owned systemd scope (`MemoryMax`, no swap, single admitted
   CPU) with `--seconds 1..120` (+ 15 s grace). Use `--emit-code` to require C
   and `.ilean` output, `--native-stack` for stack sampling, and
   `--reuse-provenance` / `--dependency-prefix` / `--dependency-module` to swap
   one direct import against a validated closure.
5. **Quick local unblocking**: if conversion stalls on nested scalar
   inequalities, add typed intermediates and type closed premises before
   `decide`; in a stalling `calc` term step, try `by exact`; for a single-theorem
   `variable`/`include` block, test declaring the binders directly on the
   theorem.

## Compact dependent signatures and generated helpers

A short declaration can hide a huge shared expression graph in its implicit
arguments, ownership equations and bounds.

- **Name type boundaries with `def` aliases**: name parameter types, dependent
  field types, proof-rich product element families, entry types (before naming
  the bank), and intermediate `Sigma` tails (`let` does not create a declaration
  boundary). Expose bodies only where client reduction requires them.
- **Annotate `@[expose]` projections on nested `Sigma` aliases**: omitting the
  return type on `@[expose] def proj (x : NestedSigma) := x.2.2...` causes Lean
  to infer a return type carrying nested `Sigma.snd` tails, multiplying
  downstream `Expr.app` counts exponentially and inflating `.olean` files,
  `maxSharing`, kernel checking, modular checkers and axiom readers. Give every
  `@[expose]` projection an explicit compact return type referencing earlier
  named projections (definitionally identical to the inferred type).
- **Use nominal `structure` boundaries for LCNF**: `LCNF.toLCNFType` unfolds
  `def` aliases even when marked `irreducible`. When `Lean.compileDecls` stalls
  in `whnf` or `toLCNFType`, replace the nested dependent tuple at the existing
  cache owner with a nominal `structure` keeping the same fields, tails and
  ownership equations.
- **Avoid nested-proof abstraction bloat**:
  - The checked frontend retains accessible theorem applications without
    dependent `let` capture; if a theorem call still generates a costly
    `_proof_` auxiliary because it captures dependent `let`s, apply it inside a
    local helper taking those cached values as typed parameters.
  - Give dependent factories constructors returning their exact named retained
    types (or annotate the payload type explicitly) so reflexive proofs do not
    re-specialize the factory per client.
  - Separate proof-only cache identities into opaque readback theorems rather
    than inflating executable return types.
- **Keep `DependentVector.ofFn` and bank laws cheap**: establish `bank = ofFn …`
  first, transport through `get`, then apply `ofFn_get`. Factor per-entry
  construction into one named operation shared by the builder and its factory
  law so kernel conversion does not compare two expanded dependent lambdas.
- **Scope `attribute [local irreducible]` narrowly**: protect computed parents,
  programme vectors, or expensive field aliases around specialization,
  certified-cache assembly, `structure` generation, or `constructive_injectivity`
  (`mkEqHEq`) — then close the scope and verify normal client reduction. Keep
  representation aliases reducible during certificate reconstruction if a field
  readback projects through them. See
  [constructor certificates](constructor-certificates.md).
- **Split coupled mega-records and transports**: factor repeated computed parent
  indices into an inherited sub-record built once; for index casts touching only
  proof fields, define a data-forwarding transport at the owner and prove it
  equal to the whole-record cast. Name concrete transport result families beside
  the generic transport (with abstract parameters) rather than only in concrete
  clients.
- **Match the adopter's equality recursor**: use `eqRec_heq` directly on
  `Eq.ndrec` bodies instead of applying cast laws that force conversion between
  different equality recursors.
- **Stage equality proofs**: compare staged procedures phase-by-phase with an
  abstract opaque suffix and compose with `congrArg`, instead of expanding all
  suffix closures in one proof.

## Automatic section-variable analysis

Look for `elabFunValues`, `Expr.containsFVar` or `hasAnyFVar`.

- Compact dependent types first.
- Explicitly `include` section variables already present in the compiled
  telescope so the unused-section-variable linter skips repeated proof scans
  without changing the API.
- If `Elab.definition.value` stays slow outside tactics (or theorem-symbol
  export is slow), put the complete quantified telescope and conclusion in a
  closed `Prop` definition (preserving binder names, modes and proof-only
  witnesses) and introduce the binders in the proof, or declare the theorem's
  parameter telescope directly instead of inferring it from the section.

## Thin wrappers and native compilation

- **Full-arity dictionaries**: partially applied equality dictionaries at a
  computed owner can force that owner in a closure even when ignored; call
  component comparisons at full arity in their tag branch and inline small
  comparison instances so the compiler discards unused owners.
- **`@[expose, macro_inline]` selectively**: useful for tiny projections and
  single-call forwarders where `Compiler`/`toMono` dominates, but dangerous if
  `macroInline`/`transform` expands huge cached interfaces before proof erasure
  — in that case use named carrier/predicate aliases and keep ordinary exposed
  calls.
- **Separate owner computation from payload construction**: if a constructor
  binds a computed owner and builds a large dependent payload inline, move
  payload construction into a named constructor taking the retained owner as a
  parameter.
- **Avoid `subst` on small finite indices**: use direct `Fin.cases` elimination
  with an empty-index eliminator instead of splitting equalities and running
  `subst` across a large dependent context.

## Control conversion through computed owners

- **Retain preparations as fields**: if a dependent field type projects from a
  computed preparation (or scalar magnitude/count/degree), store the preparation
  as a field with an exact defining equality and index later fields by that
  variable. Pass retained values, parents, indices and completions explicitly
  (check implicit arguments too — inference can re-insert computed expressions).
- **Avoid dependent pattern matches over concrete caches**:
  - Use generic selectors (e.g. `Sum.getRight?`) or owner-level views instead of
    directly matching a cached sum/option/container with huge owner arguments.
  - When matching two spines simultaneously, eliminate the geometric spine first
    via `casesOn` with an explicit motive over free indices, then consume the
    dependent request/cache spine.
  - Give getters on large certified tuples explicit result types reusing earlier
    getters; name intermediate `Sigma` tails so projections do not duplicate the
    remaining tuple type.
- **Keep runtime caches and proof transports distinct**:
  - Use `have` for nondependent already-computed results; keep executable
    attachments/trees as computational inputs and restrict canonical equalities
    to proof transports (check emitted C/IR to verify no producer replay).
  - Prefer `Eq.rec` with an explicit motive over `Eq.mp (congrArg family h)` when
    kernel checking repeatedly compares a large dependent family; eliminate
    owner equalities directly when the projected field type is owner-independent.
- **Prevent deep unfolding in readbacks**:
  - Use `dsimp only [Adapter]` for thin adapters; watch for accidental double
    normalizations (`cache.normalize.normalize`).
  - Prove generic projection/fold/tuple properties at the abstract owner (in a
    private theorem, not a local `let`/`generalize` that can inline) and
    specialize them; compose with `Eq.trans`/`Eq.symm` instead of relying on
    definitional equality between differently headed constructors (also helps
    independent modular checkers).
  - For modular-checker slowdowns on reflexive readbacks of identity transports,
    share the stored equality directly between value and readback and recheck
    under both `con-leche` and `con-ron`.

## Prove scalar facts before supplying large owners

- Factor arithmetic (`ring1`, `simp`, `decide`, `omega`) into standalone private
  lemmas over the few relevant scalars outside large `variable` telescopes, then
  supply geometry/cache readbacks at the call site.
- Split conjunctions and clear irrelevant existential assumptions before calling
  `omega`; use matrix associativity/distributivity or symmetric sums/recurrences
  before expanding high-degree entries.
- For list-indexed bounds, relate original inputs to stored values via
  `List.Forall₂` pointwise, then prove the scalar sum bound over the relation.
- Specialize projection/readback laws to closed scalar expressions *before*
  calling `decide` / `decide +kernel`; if several proofs share a closed table,
  check it once with `decide +kernel` and transport further factorizations.

## Keep rewrites local

- Avoid `rw` across large dependent records (`Meta.kabstract`): use `congrArg`,
  `congrArg₂`, explicit `Eq.mpr`, and `change` to expose exact scalar numerators
  and denominators before applying owned evaluation laws.
- Split finite constructors *before* introducing dependent cache arguments to
  avoid `substCore`/`replaceFVar` scanning already-elaborated owners.
- For dependent conditionals, use `byCasesDec` with the supplied decision and
  explicit `dif_pos`/`dif_neg` at the value head; give shared finite predicates
  one definition so signatures do not generate distinct opaque matcher helpers.
- Prefer pointwise recursion equations over generated whole-function `eq_def`,
  and keep shared list tails and cached records out of broad `simp`.

## Closed numeral proofs, casts and hot runtime arithmetic

- **Direct casts over generic ring casts**: inspect powers, loops and fixtures
  for recursive `Nat.unaryCast` / generic ring casts. Use `natCast_pos_direct`,
  `natCast_le_direct`, `natCast_eq_fromInt`, `Fraction.Cast.fromInt`, and
  coordinate cast readbacks before kernel decision. Keep small factors in closed
  rational bounds so modular checkers do not replay deep `Nat` reductions.
- **One scalar summary per closed scan**: for closed regressions reading the
  same row, kernel-decide one scalar summary and project its components.
- **Avoid unnecessary rational normalization at runtime**:
  - Use `Prepared.zeroDecision` for zero tests; share indexed traversals between
    point-selection (integer zero tests) and full-record consumers (forcing
    values once).
  - For point-only nonzero screens over huge denominators, reduce integer
    coefficients once outside the point function, screen via bounded residues
    (falling back to exact integer testing on zero residue), and defer the exact
    numerator in a memoized `Thunk`.
  - Clear denominators before dot products (see
    [Gaussian matrix action](../Purelib/LinearAlgebra/Matrix/Multiplication/Gaussian.lean)),
    use direct axis branches in `Canonical.preparedInverse`, combine cofactors
    before affine substitution, and read only requested coordinates for linear
    cofactors ([normalized path readers](../Purelib/Polynomial/Dense/Gaussian/Path/Components.lean)).
  - Prune zero-contribution boxes before subdividing uniform meshes; defer
    symbolic chart construction in thunks when stage selectors only read scalar
    bounds; avoid eager terminal encoding or full refinement when only a budget
    or prefix admission is requested.
- **Fast parsing & decoding**:
  - Merge equal-width decimal blocks with balanced carries instead of repeatedly
    multiplying a growing prefix.
  - Parallelize independent coefficient decodings via
    `Purelib.Data.Task.Parallel.mapExcept` (bounded, no nested groups; inspect
    emitted spawn/join order since pure `let` does not guarantee overlap).
  - Reuse expected retained polynomials (e.g. remainder = dividend on empty
    quotient) after checking parsed numerators/denominators.
  - Use packed-byte native comparators/UTF-8 validators (retaining constructive
    kernel definitions and verifying borrowed-byte ABIs) and scan ordinary JSON
    string spans in bulk while keeping escape/error semantics intact.

## Tactic frontends repeatedly visiting expressions

- Memoize expression reconstruction per proof keyed by binder depth and required
  binder metadata; prefer `Expr.traverseChildren` when binary child structure
  must be preserved.
- For certificate-graph validators, maintain a completed set (by exact owned
  identity) and an active set for cycle rejection, starting a fresh memo per
  validation.
- Skip non-constant nodes immediately in constant replacement and use a single
  finite-map lookup per constant.
- Check exact expression equality (`==`) and apply matching pointwise equations
  before invoking broad definitional conversion on recursive callbacks.

## Large dependent constructors inside recursion

- **Factor constructors out of recursion**: move large result constructors into
  small nonrecursive helpers taking the recursive result; this keeps
  `addSmartUnfoldingDefAux` and `addAndCompilePartialRec` fast.
- **Match only on the inductive spine**: inside a large `variable` telescope,
  never match a spine inductive jointly with many dependent payloads (`| _,
  .nil, _, … => …`). Use `termination_by structural` on the spine alone, bind
  dependent payloads explicitly in a lambda (via a private worker if the public
  API takes them implicitly), bind repeated projections once, and pass recursive
  conclusions via an explicit equality hypothesis.
- **Delay tails and decouple paired spines**: pass an abstract tail alias in
  head readers, or pass the original tail as `Unit → …` when head factories must
  finish first (verify emitted call order — pure `let`s can still float across
  callbacks). When jointly matching two certificates over the same constructor,
  add a constructor-specific field reader on one and recurse on the other.
- **Shared structural folds & reducible type algebras**: check executable
  emission early (direct induction can elaborate while failing codegen). Use a
  reducible type algebra (explicit motive matching binder modes) for erased type
  families that clients must reduce, and a separate abstract structural fold for
  executable values.
- **Targeted fixes**: use tuple packing *only* when diagnosed specifically in
  `Lean.Elab.WF.mkBinaryUnfoldEq`; use an exact named dependent function type
  with an opaque `noinline` constructor + complete factory equation when
  `transform` / `AbstractNestedProofs` still walks long section telescopes.

## Large finite tables and selectors

- Factor large decision trees into named certificate rows/bodies and state known
  concrete widths at data boundaries.
- Split structural cases/signs, then discharge quantified Boolean tables via
  `decide` or `decide +kernel` (benchmark `decide +kernel` and audit its
  auxiliaries under modular checkers).
- Match selector shape to client conversion: scalar index tests beat dependent
  `Fin.cases` on concrete two-entry lookups, while structural `0`/`n+1` matches
  reduce numerals where primitive recursors stick.
- Avoid quadratic scans in native regressions: keep predicates fixed and advance
  a direct offset instead of wrapping successor callbacks per step; materialize
  and cache indexed banks once instead of repeatedly indexing linked lists or
  re-filtering shared banks; cancel opposite interior occurrences before
  generating alignment cuts.

## Generated proof size and reference emission

- Emit compact theorem-schema applications rather than serialized elaborated
  terms; share subterms only within matching local contexts and bound nesting.
- If checking finishes quickly but `.ilean` emission stalls, wrap generated
  lines deterministically at ~120 columns (preserving strings, quoted
  identifiers and non-whitespace tokens) so UTF-16 column conversion does not
  re-scan massive lines.

## Module boundaries and dependency fanout

- Separate intrinsic module cost from consumer rebuild fanout: use narrow direct
  imports and standalone targets for interim checks.
- Split large modules at real object/dependency boundaries (shared construction
  first, independent proof families as siblings, late adapters last; keep
  private cache readbacks with their owning construction and preserve public
  import paths via deliberate re-exports).
- Give every reusable module **one** Lake library owner (overlapping roots in
  checkpoint libraries create native emission cycles).
- More workers cannot shorten a sequential import chain; measure whole-worker
  RSS (including imported environments) before increasing concurrency. See
  [linting](linting.md) and [verification](verification.md).

## Diagnose the build driver before blaming a proof

Repeated Lake `Task.get` / export-info backtraces with no compiler descendants
indicate driver work, not a slow proof. Stop the owned supervisor and
descendants, preserve completed artifacts, and inspect a bounded diagnostic
excerpt.

- Lean `4.37.0-rc1` includes Lake's atomic first-job selection
  ([PR #16471](https://github.com/leanprover/lean4/pull/16471)) and facet-alias
  resolution ([PR #15474](https://github.com/leanprover/lean4/pull/15474));
  duplicate pre-selection fetches remain tracked upstream
  ([issue #15809](https://github.com/leanprover/lean4/issues/15809)). Always
  build through `scripts/run-lake.sh` and await native linter providers in load
  order before project elaboration.
- Repair or inspect the Lake installation and tooling suites with:

```sh
scripts/toolchain/prepare_lake.sh \
  --prefix .lake/core-toolchain --cache .lake/lake-toolchain
scripts/check-tooling.sh --list
```

- When testing an independent native installation inside `lake env`, prepend its
  `lib/lean` to `LD_LIBRARY_PATH` so the matching `libLake_shared.so` loads.
- Isolate driver vs compiler issues using `MODULE:irArts`, direct
  `scripts/run-lake.sh env lean` with Lake's saved setup, or
  `LEAN_NUM_THREADS=1 --quiet`.
- If the first short child times out while warm children succeed, prepare native
  supervisor/pipe infrastructure under the bootstrap deadline before worker
  readiness.
- If cold modular checker setup times out after pin generation, check the last
  Lake target in the setup log. Build the con-leche reader proofs and checker
  modules through their `:olean` facets before linking the executables, so
  elaboration and native compilation have separate watchdogs and reuse the
  same Lake outputs.
- If a tooling fixture starts its own scheduler and stalls waiting for an inner
  job, check for an inherited Lake jobserver. Mark fixtures that create their
  own worker pools with `^{:isolated true}` so they get the test case environment
  without the outer jobserver.

## Bound host-reader memory

- Measure reader RSS separately across artifact binding, import-map construction
  and dependency traversal; measure cgroup memory rather than summing per-worker
  RSS (which double-counts shared mappings).
- Use bounded file pages with content hashes; resolve the complete import
  environment once in the parent, release temporary decoder indexes after root
  selection, intern common name prefixes/edge lists, and share immutable Clojure
  structures across reader threads while giving each thread its own mutable
  decode arena and bounded page cache.
- For JVM readers, compare worker CPU with GC CPU and heap occupancy: derive
  heap from the caller's memory budget with headroom for native memory, and test
  large closures under an enforced memory cap (scheduling reservations alone do
  not enforce caps).
- Enclose repeated cache reloads in one input-currentness boundary so filesystem
  validation is not repeated per cached item, and reject mid-boundary mutations.

## Keep profiling setup cheaper than the probe

- **Preserve Lake's exact setup**: capture the checked Lake environment once
  across small fixture batches while artifacts are stable; retain original
  `importArts`, options, phase selection, plugins and explicit `LEAN_PATH` ahead
  of SDK fallbacks (pass environment explicitly into systemd/managed workers).
- **Avoid redundant filesystem work**: reuse `importArts` mappings instead of
  rebuilding symlink overlays per probe; prefer descriptor-based regular-file
  observations over repeated path traversal (closing descriptors on every path).
- **Canonical staging and locking**:
  - Module lookup resolves package roots first, so never use sparse overlays;
    stage replacements in a complete owned canonical package replacing all seven
    Lean 4.37 parts together (`.olean`, `.olean.server`, `.olean.private`,
    `.ir.sig`, `.ir`, `.ilean`, `.c`).
  - Never overwrite inputs through hardlinks, and never create/remove hardlinked
    snapshots during a live build (changing link counts invalidates captures;
    use reflinks or independent copies).
  - Artifact readers reading the live build tree must hold a nonblocking shared
    lock on `.lake/BUILD.lock` through their final input checks while
    `scripts/run-lake.sh` holds its exclusive lock.
- **Bounded triage**: use structural fingerprints/shape reports rather than full
  `repr Expr` dumps; checkpoint rows incrementally instead of rewriting a
  growing aggregate report.

## Reuse completed work, not just logs

- **Elimination & replay caches**: keep expensive shared certificates (e.g.
  `Input.Elimination` and its degree) in one shared `Thunk` or explicit argument
  outside recursion so successors/readers never rebuild eliminants.
- **Separate provenance from validity**: bind atomic incremental checkpoints to
  actual artifacts, complete scopes/rules, and reviewed compatibility revisions
  in `purelib.verification.compatibility` — not scheduler code, pool sizes or
  transient launcher env vars (strip launcher IDs and per-launch cgroup paths
  before binding). Bump the compatibility revision whenever rule/coverage
  changes could reject a prior pass.
- **Batch validation cleanly**: use `purelib.verification.inputs/with-batch!` to
  share source censuses and content-hashed dependency summaries across cases,
  keeping optional compiled/native manifest groups separate and discarding
  incomplete discovery state on interruption.
- **Eliminate reflection & polling overhead in Clojure controllers**: check hot
  reader and validation loops with `*warn-on-reflection*` and add public Java
  interface type hints. On Linux, observe owned descendants via
  `/proc/PID/task/TID/children` across threads rather than whole-system process
  censuses. Use `SIGQUIT` (not dynamic JVM attach, which writes `.attach_pid`)
  for thread dumps during frozen verification.
- **Worker memory and lending**: keep hot small-file caches on local disk (back
  up as compressed archives after writers stop). Reserve prospective worker
  memory while a supervisor JVM boots, release at readiness, classify known
  families from whole-process-tree RSS, and lend completed sibling gate
  allowances only after owning waits and child cleanup succeed.
- **Process ownership & modular timings**: always record raw exits before
  closing streams or reading metadata (see
  [watchdogs and process ownership](verification.md#watchdogs-and-process-ownership));
  stop supervisors and descendants before replacing a driver. For fresh modular
  checker timings, freeze artifacts and pass `--cache DIR` to
  `scripts/check-modular.sh` (see
  [scoped checker command](../scripts/README.md#repository-tools)).
- **Preserve producer diagnostics**: keep historical generation snapshots
  unchanged during replay (`IntegrationCheckpoint.recordCounts` appends replay
  entries to `profile.jsonl` without overwriting producer counts).

## Align LSP workers with the checked native frontend

Native elaborator replacements live in the compiler executable, not just
`LEAN_PATH`, so an upstream server can reject declarations the checked build
accepts.

- Bind the server/worker executable, native archives/providers, options and
  private Core artifacts independently.
- Use the detached frontend executable selected by `scripts/run-lake.sh` and
  bind **both** its frontend receipt and parent Core receipt.
- Inspect worker processes across all threads (checking the server alone does
  not prove worker alignment) and keep verified host recipes in a durable
  worktree-local store.

## LSP with the private Core prefix

- **Prefer `.ilean` indices first**: for compiled consumer lookups, inspect
  retained `.ilean` `references` entries plus reverse source-import closures and
  source search before launching an LSP server.
- **Prevent background rebuilds**: build selected modules first, then run
  reference clients under `scripts/run-lake.sh --no-build env` with the aligned
  server and `LEAN_WORKER_PATH` (preserving `LEAN_SYSROOT`, `LEAN_PATH`,
  `LEAN_SRC_PATH`). Request `dependency_build_mode="never"` and verify
  `lake setup-file --no-build --no-cache` (enforcing via a reader-local `LAKE`
  wrapper if needed).
- **Serialize and bound queries**: finish source snapshots before starting
  readers; open and query bounded batches waiting for clean diagnostics and
  index readiness; reuse one reference index across a frozen query batch while
  holding the shared build lock (replacing recursive workspace watchers with
  before/after input checks for frozen read-only runs); close owned client
  process groups in `finally`.
- **Separate API verification from reference queries**: run full proof emission
  in CLI builds, then use a tiny ordinary-import inspector document for LSP
  reference queries instead of replaying heavy proofs inside the language
  server.

## Break serialized dependency chains

- **Symptom**: a cold multi-core `build` or `build verify` drops to a handful of
  active `lean` processes long before completion even though total CPU-seconds
  divided by core count is far smaller than wall time.
- **Cause**: deep serial import chains block downstream modules on every
  upstream module's complete elaboration, private proofs and C emission. Five
  recurring shapes drive most serialization:
  1. **Linear `public import` staircases**: splitting a subject into `A ← B ← C ← D`
     where each file `public import`s the previous one just to keep names in
     scope, forcing independent siblings to compile one by one.
  2. **Accidental cross-domain bridges**: a low-level module (e.g. geometry or
     dynamics) importing a heavy downstream domain (e.g. Riemann surfaces or
     hyperelliptic charts) for a single helper or optional bridge theorem.
  3. **Coupled definitions and heavy proofs**: slow critical-path hubs mixing
     core data types/signatures with large proof banks so every downstream
     consumer waits on proofs it never references.
  4. **Fat single hops**: 12–20s files proving several independent cases
     sequentially or elaborating nested `Sigma`/`Subtype` tuple types instead
     of nominal `structure`s.
  5. **Over-exported `public import`s**: non-facade modules marking proof-only
     or relay dependencies as `public import`, widening transitive closure for
     all downstream importers.
- **Diagnose**: run the dependency-chain auditor against a built tree (uses
  `.ilean` reference indexes plus `.lake/module-times/lean/*.json` receipts or
  a build log via `--log`):

  ```sh
  scripts/audit-chains.sh --top 15
  scripts/audit-chains.sh --only staircases --scope Purelib.Examples.Geometry.Sphere
  scripts/audit-chains.sh --log /path/to/cold-build.log --json
  ```

  Inspect each reported section (`critical-paths`, `staircases`, `cross-domain`,
  `hubs`, `fat-hops`, `public-imports`):
  - **Pure relays** (`0` direct symbol references to `D`, using only ancestors
    of `D`) can usually replace `import D` with direct imports of the listed
    ancestor owners.
  - **Thin-coupling staircase edges** (`≤ 3` referenced declarations from a
    heavy module `D`) point to the exact declarations to factor into a small
    shared base so `M` and `D` compile in parallel.
  - **Cross-domain bridges** show the added upstream wait and referenced
    declarations so the optional bridge can move into a separate leaf module.
  - **Heavy hubs** show downstream-referenced vs total/private declaration
    counts to guide splitting definitions/interfaces from proof banks.
  - **Private-only `public import`s** flag candidates to demote to ordinary
    `import`.
- **Repair**:
  - Replace linear `A ← B ← C` staircases with a fan-out DAG: one compact base
    module for shared structures/definitions, parallel sibling modules importing
    only what they directly use, and a thin facade at the end only when callers
    need a combined surface.
  - Move cross-domain glue theorems to a dedicated leaf module importing both
    domains rather than pulling the heavier domain into the lighter owner.
  - Split heavy critical-path hubs into lightweight definitions/interfaces plus
    parallel proof modules, and split multi-case fat hops into parallel
    siblings (converting nested `Sigma` boundaries to nominal `structure`s).
  - Demote proof-only `public import`s to ordinary `import` and drop relay
    `public import`s from non-facade modules.
  - Because `.ilean` references capture elaborated symbol references (not every
    implicit instance, `simp` lemma or deliberate facade re-export), always
    verify import narrowings with `scripts/run-lake.sh build <affected modules>`
    to preserve synthesized instances, public contracts and zero warnings.

## Evaluate the repair

Change one diagnosed cause, then compare equivalent quiet checking and complete
emission runs under identical imports, options, `LEAN_NUM_THREADS`, `-jN`, CPU
affinity and dependency state. Revert changes that do not help.

For a fresh full-project timing baseline:

```sh
scripts/run-lake.sh --profile --threshold 30 --cold build
```

`--cold` atomically moves the prior project build directory into the report's
`preserved-build/` (retaining toolchain/dependency caches and disabling cache
downloads) and refuses foreign `--dir`/`--file` scopes. Edits during the run
invalidate the summary.

Always measure **affected consumers** as well as the edited module (exposure,
inlining and type-boundary changes can shift cost downstream), verify defining
equations, witnesses and client reduction, and follow
[AGENTS.md](../AGENTS.md) and [verification.md](verification.md). Report timing
variability rather than cherry-picking the fastest run.
