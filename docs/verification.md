# Branch checks and master integration

## Incremental branch checks

During branch work, build and verify changed modules and affected consumers
after meaningful batches and before checkpoint commits:

```sh
scripts/run-lake.sh build +MODULE
```

`scripts/run-lake.sh` enables `--wfail` by default (zero warnings allowed) and
runs the authoritative axiom and construction policy on the selected project
closure. Use `scripts/run-lake.sh lint MODULE` for focused lint diagnostics.

Work on a topic branch unless the user explicitly permits `master`. Continue
existing tasks in their current worktrees; create fresh task worktrees under
`.worktrees/` via `scripts/worktrees.sh create TOPIC` and retire merged ones
with `retire TOPIC` (see [task worktrees](../scripts/README.md#task-worktrees)
and [AGENTS.md](../AGENTS.md)).

Changes to any temporary branch-development generator of mathematical Lean
sources require checking the emitted sources and their consumers as well as
producer checks; retire external generators before integration so checked-in
Lean modules stand on their own. Script-only changes that neither alter nor
generate mathematical Lean sources need focused tooling checks
(`scripts/check-tooling.sh`); documentation-only changes need no Lean build or
proof audit.

Run the complete verification target when ready to integrate into `master`.
Report pending integration checks separately from incremental branch checks.

## Preparing an integration

Integrate only when requested. `git merge --no-commit` alone cannot hold a
fast-forward for verification; combine `--no-ff --no-commit` to stop before
committing. Stage the candidate on a dedicated branch off current `master`:

```sh
git switch -c integrate/TASK master
git merge --no-ff --no-commit TOPIC
```

Resolve conflicts, build the combined tree, fix any `< 30s` timing overruns in
the affected scope below, and run the full integration gates on the finished
candidate. Only after all checks pass, commit the merge on `integrate/TASK`,
switch to `master`, and promote with `git merge --ff-only integrate/TASK`.

If `master` advances before promotion, incorporate the new `master` commit into
`integrate/TASK` and repeat affected checks and final gates. Never force
promotion past a diverged `master`.

## Full integration checks

Prepare the checked SDK and pinned modular checker executables once per
worktree before the first verification run:

```sh
scripts/run-lake.sh --prepare
scripts/prepare-modular-checkers.sh --supervisor "$(scripts/run-lake.sh --print-supervisor)"
```

SDK preparation and the Clojure tooling tests require JDK 25+ and Clojure CLI
(`scripts/run-clojure.sh` resolves pinned dependencies). Verification
controllers use Babashka, and the tooling tests use `rg` and `jq`.
Checker preparation builds `con-leche` (pinned Lean toolchain) and `con-ron`
(pinned Rust toolchain) from
`scripts/verification/modular-checkers.json`.

Run the full integration suite in one Lake invocation:

```sh
scripts/run-lake.sh build verify
```

This builds all declared libraries and default executables and composes five
standalone targets (each also runnable individually):

- `verifyModules` — per-module source policy, environment lint, and prepared
  projection checks.
- `verifyRegressions` — designated native runtime regressions (one Lake job per
  executable, with a separate watchdog for each configured mode; expensive
  numerical observations remain opt-in).
- `verifyAxioms` — authoritative axiom, constructive-exclusion, and physical IR
  execution-coverage audit across the full configured scope (including
  configured script owners), run in one multi-threaded Babashka/JVM controller
  with live progress (`axioms:k/16`), persistent execution-coverage pass
  caching, inline shortest retained dependency paths on unexpected axiom
  failures, and bounded per-batch extra imports on small runners (`<= 4` CPUs).
- `verifyModular` — both independent modular proof checkers (`con-leche` and
  `con-ron`) over the resolved compiled artifact graph (including private parts
  and generated declarations), with live progress (`modular:graph`,
  `modular:k/16`), automatic `--modular` (with `--only-modules=FILE` partial
  filtering and chunking for small-runner timeouts) vs `--module` selection
  within host RAM and watchdog limits, concurrent checker execution on large
  hosts (`>= 64` cores), and root-agnostic completion-driven `--no-graph`
  pre-check waves on large rebuild tails (disableable with
  `PURELIB_DISABLE_MODULAR_PIPELINE=1`). `verifyModularConLeche` and
  `verifyModularConRon` run one pinned checker individually while sharing
  `.lake/verification/modular/passes/`.
- `verifyTooling` — Clojure tooling suite in one supervised controller with
  reusable parallel worker JVMs, longest-case-first scheduling, and live
  per-case progress (`tooling:<suite>/<case>` + `tooling:summary`).

Checked `scripts/run-lake.sh` builds coordinate CPU slots across all five
stages via a shared POSIX FIFO jobserver (`PURELIB_JOBSERVER_FIFO`) seeded from
`PURELIB_TOTAL_CORES` (the total compiler worker × thread budget derived from
`LEAN_NUM_THREADS`, keeping `LEAN_NUM_THREADS` memory-bounded for Lean compiler
workers), raise `ulimit -Sn` up to `65536` when permitted, and suppress
subprocess output on passing checks (retaining full output on failure or `-v`).

Freeze source and tooling edits during a final run; the wrapper holds the
worktree build lock through verification. Completed stage results are reused
only when their inputs, scope, compatibility revisions, and checking contracts
still match. Interrupted or failed jobs retain diagnostics without publishing a
compatible pass.

### Resource limits for agents and standalone commands

- **Checked Lake builds (`scripts/run-lake.sh build ...`):** set
  `LEAN_NUM_THREADS=<N>` to cap total concurrency across compilation and all
  five verification stages (shared via `PURELIB_JOBSERVER_FIFO` and
  `purelib.resources/cpus`). When sharing a host with other builds or agents,
  budget a fraction of host cores rather than claiming the whole machine;
  `scripts/run-lake.sh` also raises `ulimit -Sn` up to `65536` within the hard
  limit. At four threads or fewer, complete verification runs the axiom audit,
  tooling suite, and modular checkers in order so their native workers have
  memory headroom.
- For checker preparation (`scripts/prepare-modular-checkers.sh`), pass
  `--jobs <N>` to bound both the Lean and Rust builds. The command also honors
  `LEAN_NUM_THREADS` and CPU affinity.
- **Standalone tooling and checker runs (`scripts/check-tooling.sh`,
  `scripts/check-modular.sh`):** pass `--jobs <N>` (or set
  `LEAN_NUM_THREADS=<N>`); both also cap admission from available host/cgroup
  memory (`MemAvailable` / cgroup `memory.max`).
- **Standalone Clojure scripts:** invoke via
  `scripts/run-clojure.sh --cores <N|auto> --heap-mib <MiB> -- ...` rather than
  bare `clojure`/`java` so JVM CPU (`auto` uses `LEAN_NUM_THREADS` capped by
  host cores) and heap stay bounded.
- **Watchdogs:** never raise or disable the default 2-minute module or 5-minute
  regression/checker watchdogs unless explicitly authorized for a release
  exception (`CCL_MODULE_TIMEOUT_SECONDS`).

## Timing scope and measurement

Before integration into `master`, every changed project module and affected
consumer must compile freshly in **under 30 seconds**, including complete
artifact and code emission, with the same 30-second target on each affected
independent module check. Branch work may retain documented timing debt without
waiving correctness or warning-fatal checks. Third-party code is outside this
target.

Affected scope starts from edited modules (including conflict-resolution edits)
and their relevant reverse-import/consumer closure—exposed bodies, inlining,
instances, notation, and elaborator registrations can slow unchanged consumers.
No cleanup is required for unrelated pre-existing slow modules; when attribution
is unclear, compare against `master` under identical quiet-host conditions
(same thread count, CPU affinity, and no competing heavy jobs). Report
variability rather than cherry-picking the fastest run. A cache hit establishes
no fresh timing; use [profiling.md](profiling.md) for isolated measurement and
diagnosis.

Durations are recorded in structured JSON receipts:

- `.lake/module-times/lean/*.json` (`"seconds"`, plus `"diagnostics"` when
  `>= 30s`),
- `.lake/verification/lint/<Module>.json` (`"elapsed_ms"`, `"slow": true` when
  `>= 30s`),
- `.lake/verification/modular/passes/*.json` (`"elapsed-ms"`), and
- `.lake/verification/full/tooling-tests/summary.json` (per-case `"seconds"`),

alongside Lake's `(time)` suffix on freshly built targets. There is currently
no automatic Git rejection for slow modules; verify controlled fresh timings in
the affected scope manually before integration.

## Watchdogs and process ownership

Every individual Lean module build (including split `leanir` code generation,
cold Core compiler workers, and standalone profiling builds) runs under a
**2-minute wall-clock watchdog** plus **15 seconds of termination grace**.
Individual native regressions, independent modular checks, and Clojure tooling
test cases run under a **5-minute watchdog** plus **15 seconds of grace**
(aggregate suites may exceed 5 minutes with live progress and child supervision
retained).

Terminate at the deadline and investigate before retrying; a timed-out child
fails even if it exits zero during signal handling. The native supervisor
adopts and reaps all descendant processes (via Linux subreaper ownership in
`purelib.verification.children/within!` and `purelib.verification.stage/run!`),
records raw exit codes before closing streams, and rejects any stage with
surviving descendants or log/receipt write failures. Before replacing a worker,
confirm its supervisor and detached descendants have stopped.

An explicit user-authorized release exception may set
`CCL_MODULE_TIMEOUT_SECONDS` (finite, positive, at most `300`) for guarded Lake
compilation. Receipts and checkpoints bind the selected timeout, so a
raised-timeout pass cannot satisfy a default 120-second check. This setting
never alters Lean's heartbeat/reduction limits or regression/checker deadlines.

A compatible prepared Core/frontend prefix (retaining the complete installed
Core owner inventory, seven emitted parts per owner, and native links) may be
reused via `CCL_CORE_PREFIX` after verifying its bound artifacts.

## Artifact currentness and audit coverage

`--no-build` requires current compiled artifacts for all selected and
audit-support modules, including private `.olean` parts and `.ir` files; a
public `.olean` alone never certifies private-body currentness. Split
code-generation traces bind the guarded launcher and native `leanir` driver,
and reject C emitted outside the driver-bound job.

During `verifyAxioms`, Lake passes the configured source scope, completed
module parts, and executable job outputs to the Clojure audit controller under
the exclusive worktree build lease. Input preparation hashes complete proof and
IR parts with bounded streaming reads and versioned Merkle keys binding exact
bytes and ordered import closures. When every logical and execution-coverage
rule passes and all pinned runtime files match, the controller publishes a
verified receipt (`status: "verified"`, `diagnostic_only: false`) under
`.lake/verification/axioms/full/result.json`; any violated rule, missing `.ir`,
or mismatched runtime pin fails closed under `execution-obligations/` without
caching a pass.

`con-leche` and `con-ron` run in verified mode on the same frozen artifact
graph; their reuse keys bind checker binary, options, complete inputs, and
checking contract.

### Finite construction and execution coverage

`verifyAxioms` enforces empty transitive axiom closures (`propext`, `funext`,
`Quot.sound`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
etc. all banned) across all selected safe non-meta declarations (including
private declarations and generated proof auxiliaries), plus two fail-closed
policy layers:

1. **Logical construction exclusions:**
   - `quotient-primitive-exclusion-v1`: excludes `Quot`, `Quot.mk`, `Quot.lift`,
     `Quot.ind` (and routes through `Quotient`) from the retained mathematical
     closure, even when axiom-free.
   - `large-eliminating-recursive-prop-v1`: structurally rejects private
     `Acc`-like large-eliminating recursive `Prop` inductives.
   - `infinity-namespace-exclusion-v1`: rejects retained logical dependencies
     on infinity-oriented Mathlib/Core namespaces (`SetTheory`, `Order.Filter`,
     `Topology`, `MeasureTheory`, `Analysis`, `Data.Set`, `Data.ENat`,
     `Data.Part`, `Data.PFun`, `Init.Data.Stream`).
   - Finite child-coverage, stored-field recursor, `Acc` specialization, and
     natural-measure recursion checks (rejecting unrestricted recursive child
     families such as `Nat → Tree` without executable finite coverage).

2. **Physical IR execution-coverage rules** (implemented in
   `scripts/clojure/src/purelib/artifacts/execution_coverage.clj`):
   - `standard-runtime-trust-v1`: pins exact SHA-256 digests of the five Lean
     `4.37.0-rc1` native runtime files (`include/lean/lean.h`,
     `include/lean/config.h`, `lib/lean/libleanrt.a`, `lib/lean/libInit.a`,
     `lib/libgmp.a`) and restricts reached `@[extern]` declarations to an
     explicit, ABI-checked whitelist of reviewed `Init.*` primitives (plus
     reviewed Core array/tag and host-IO/format helpers). Namespace origin alone
     never grants admission; project `@[extern]` declarations fail closed;
     `dbgTrace`/`dbgSleep` are rejected in all mathematical library modules
     (`Purelib.*`, `papers.*`, `formalisations.*`); and pure mathematical
     modules (`Purelib.*` outside `Purelib.System.*` and `Purelib.Examples.*`,
     plus `papers.*` and `formalisations.*`) additionally reject `panicCore`,
     host-IO externs (`IO.*`, `BaseIO.asTask`, `System.FilePath.*`), and Core
     `partial` helpers while permitting pure parallel `Task.*`, lazy `Thunk.*`,
     and `Nat.reprFast`.
   - `project-implemented-by-policy-v1`: scans every project module's
     `implemented_by` table (including private and programmatic
     `setImplementedBy` entries) and rejects every registration except
     compiler-generated `T.ctorIdx -> T.ctorIdx._impl` tag reads verified by
     `constructor-ordinal-tag-read-v1`; upstream `implemented_by` edges reached
     in IR fail closed unless explicitly whitelisted.
   - `physical-ir-execution-closure-v1`: requires compiled `.ir` artifacts for
     every assigned and canonical module, rejects non-meta
     `Lean.noncomputableExt` declarations in all assigned project modules,
     rejects non-meta `unsafe` declarations in mathematical library modules,
     audits compiled IR of safe data-valued project `opaque` definitions, and
     traverses the complete transitive physical IR call graph (direct calls,
     partial applications, `implemented_by` targets, and `csimp` rewrites—also
     auditing each `csimp` proof's logical axiom and construction closure) with
     zero IR `sorry`, unresolved callees, project `partial` definitions, or
     unadmitted `unsafe`/`extern` declarations.

### Opt-in audit diagnostics and CI

For scoped construction or execution diagnostics (which disable pass reuse):

- `scripts/check-axioms.sh MODULE_OR_FILE` runs a scoped logical and
  construction audit; set `AXIOM_AUDIT_REPORT_DIR` to emit per-worker
  `constructions.<worker>.jsonl` findings and root dependency paths (add
  `--report-ir-only` for diagnostic IR-only inventories).
- Plain `scripts/check-axioms.sh --full` excludes configured script owners;
  pass `--configured-scripts --full` (matching `verifyAxioms`) to require full
  configured execution coverage. When changing audit coverage, identify script
  roots by `(module, declaration)` since standalone scripts share `main`.

Verification manifests live under `.lake/verification/`. GitHub Actions CI
(`.github/workflows/lean-ci.yml`) runs checked Lake on pushes to `master`,
non-draft PRs targeting `master`, and manual dispatches. First, the `build` job
runs `verifyAxioms verifyTooling verifyModules` followed by `verifyRegressions`
(using one worker on runners with four or fewer CPUs so each native regression
mode gets dedicated CPU time within its watchdog).

The build caches the pinned Lean installation, Lake packages, checked SDK,
checker binaries and incremental project outputs separately. A cold build
compiles the required Mathlib imports with the checked SDK. It disables the
full upstream Mathlib download. The SDK cache stores identical Core files
once and restores independent copies before validation. Native Lake selection
uses input paths and hashes. Restored files with changed filesystem metadata
must pass byte validation before reuse.

After verification, `purelib.build.modular-archive` packages the source report's
module list, its resolved proof and interpreter files, the checked compiler
for temporary umbrella modules, the supervisor and both pinned checkers.
The two `modular` jobs check the same run's archive checksum and invoke
`scripts/check-modular.sh` directly. Each checker validates its own cached
passes and retains partial progress on failure. A missing or damaged archive
fails the job. Rerun the build if the artifact has expired.

The final `Build and audit` job requires the build and both modular checks
to succeed. Inspect the completion artifacts for logs and timings.
