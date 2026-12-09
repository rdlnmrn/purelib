# Repository tools

The build, verification and maintenance controllers use Babashka and JVM
Clojure. Install JDK 25 or newer and Clojure CLI for SDK preparation and the
JVM tooling. Select Java through
`JAVA_HOME` or `PATH`; `scripts/run-clojure.sh` resolves the versions
pinned in [`clojure/deps.edn`](clojure/deps.edn). CI installs Temurin 25 and Clojure
CLI and caches the JDK and Maven dependencies.

Shell entry points resolve the repository and launch the selected controller.
User-supplied relative paths retain the caller's working directory. Controllers
share checked source inventories, SDK selections and compiled-input observations
within an invocation. Native workers retain watchdogs, kernel process ownership,
raw exits and checked restart receipts.

The compiled reader opens public, server, private and IR parts directly. Axiom
root selection, ownership, closure queries and dirty-dependency reports share
that environment. Declaration contracts preserve exact Lean `Repr` text and
expression DAGs; raw graphs retain atomic groups and ordered complete closures.
Metadata commands use one JVM with a five-minute watchdog. Kernel type replay
and supplied-proof checks call the original native checked kernel; supplied
sessions retain their import graph, fresh source witnesses and checked environment.

The audit controller scales its heap up to 32 GiB based on available memory and shares one compiled-input
preparation across reader threads. Each reader has a separate decode arena and
bounded page cache over retained file observations. Cache identities bind the
JVM, jars, producer sources and canonical-owner policy. Audit cache publication
requires successful regression replay and final input and resolution checks.

Source-policy, name, module-surface and module-style commands inspect sources
without a Lean build. They share codepoint positions and raw UTF-8 hashes; scans
release each file's text and tokens after retaining its report and input identity.
Lake configuration uses the pinned TOML parser and rejects malformed input.
Lake runs source verification, environment lint (`BuiltinLint`, including
`[linter.unusedImports]`), prepared projection checks, sharded axiom and modular
proof audits, and the supervised Clojure tooling suite (`verifyTooling`).

Regression fixtures run in Clojure and exercise the shipped reader, native
workers and public commands. Fixed byte examples and independent protocol peers
check encoding and process contracts without a second production implementation.

| Command | Purpose |
| --- | --- |
| `scripts/run-lake.sh` | Checked Core prefix, pinned upstream Lake, warning-fatal builds (`--wfail` built in), builtin lint and optional build profiling |
| `scripts/run-lake.sh build verify` | Complete Lake build and verification, including the Clojure tooling suite |
| `scripts/check-tooling.sh [--resume \| --fresh] [--jobs N] [--quiet \| --progress] [--report-dir DIR] [--reuse-only] [--list \| --list-suites \| --suite SUITE_OR_CASE \| --case CASE]` | Clojure test discovery, reusable parallel worker JVMs and per-case checkpoints |
| `scripts/build-papers.sh` | Regenerate the four main publication PDFs |
| `scripts/worktrees.sh {list,create,retire}` | Nested topic checkouts, current Git inventory and retirement with ignored-data preservation |
| `scripts/check-purelib-surfaces.sh` | Current Lake ownership, publication/reusable boundaries and facade/executable coverage |
| `scripts/trace-axiom.sh` | Compiled axiom/use dependency diagnostics |
| `scripts/audit-chains.sh [--log FILE] [--scope PREFIX] [--only SECTION] [--top N] [--json]` | Critical-path, staircase/relay import, cross-domain bridge, heavy hub, fat-hop and `public import` audit |
| `scripts/check-modular.sh --supervisor PATH --search-dir DIR -- MODULE ...` | Verified direct checking by pinned con-leche and con-ron on a built scope |

The implementation families are `axioms`, `verification`, `linting`,
`profiling`, `toolchain`, `checkpoint`, `observations` and `maintenance`.
Clojure implementations live under `scripts/clojure/src/purelib/` and Babashka
verification drivers under `scripts/bb/purelib/build/`; shell entry points
retain their subject directories.
The Core configuration and its relative patch and template resources are
checked together. Prefix receipts bind their exact configuration bytes.
When updating a dependency, review each local patch against the target
revision and upstream fixes. Retain the reason, upstream reference when
available, and the check that would allow removal. Verify the original
failure case before dropping a patch from the selected build. Native binaries and
checkpoints remain under `.lake`; a producer change creates a new request key
without rewriting old receipts or deleting compatible completed work.

The wrapper uses the Lake executable shipped with the selected Lean release.
The pinned Lake build store atomically returns the first registered job for a
build key and resolves facet aliases before fetching them. Keep the concurrent
fetch and cold native provider checks when updating Lean.
[Resolved facet keys](https://github.com/leanprover/lean4/pull/15474)
[Pinned Lake build store](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/lake/Lake/Build/Store.lean#L78-L103)

Lean 4.37's `Fin` power retains the proof that its modular exponentiation
result is in range. The selected Core proves that bound through direct
natural arithmetic and the original halving recursion. Keep the existing
`lean_nat_powmod` runtime for positive moduli, as guaranteed by a finite
operand's bound. It computes a bounded remainder with no callbacks.
Remove the proof patches once upstream's retained `Fin` power and
value law pass the same constructive verification.
[Pinned Lean runtime](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/runtime/object.cpp#L1541-L1552)

Prepare both modular checkers with
`scripts/prepare-modular-checkers.sh --supervisor PATH`. The preparation uses
Babashka, elan and rustup. It fetches each checker's pinned Git revision, builds
it with its declared toolchain and retains the executable under
`.external/modular-checkers`. With a prepared Purelib SDK, obtain the supervisor
path from `scripts/run-lake.sh --print-supervisor`.

The pinned checkers carry digest-bound reader patches for Lean's format-4
artifacts. The patches read the new root slot and `ModuleData` layout while
keeping pointers within each part's object payload. The installer also
generates a Nat-operation certificate variant from the checked Core,
verifies the complete variant and prelude, and embeds the same checked
certificate data in both executables. Drop a reader patch when the upstream
release handles format 4 and accepts the checked Core and project artifacts
in verified module and graph mode.

Both checkers also carry digest-bound single-snapshot IO-cache patches
(`con-leche-io-cache.patch` against `cfa7cd1dff6631e28da0d7b72feae9334cce297b`
and `con-ron-io-cache.patch` against `87e353af060838482558421919b3f1bc79ab6ff6`)
confined strictly to their unverified runtime IO seams
(`ConLeche/Frontend/CheckerIO.lean` + `Main.lean` and
`crates/con-ron/src/{olean_fs.rs,std_io.rs}`), leaving all verified proof cores
untouched. The patches preserve the single-snapshot IO contract by sharding
path-metadata lookups and caching public `.olean` bytes (capped at 3 GiB) only
under `--modular`, avoiding kernel `statx`/`read` contention without growing
single-module RSS. Drop an IO-cache patch when the upstream release scales
`--modular` on `TestPurelib.All` at 48 threads cleanly within the 300-second
batch budget and passes `scripts/test/verification/modular-check.sh` without
the patch.

Both checkers also carry digest-bound `--only-modules=FILE` filter patches
(`con-leche-only-modules.patch` against `cfa7cd1dff6631e28da0d7b72feae9334cce297b`
and `con-ron-only-modules.patch` against `87e353af060838482558421919b3f1bc79ab6ff6`)
so partial rebuilds can verify only uncached modules within a single `--modular`
pass instead of falling back to per-module subprocesses or re-checking cached
dependencies. In `con-leche`, `checkModularOnlyG` is formally verified by the
machine-checked theorem `checkModularOnlyG_accept` in
`ConLeche/Verify/Driver/Modular.lean` (checked with `--wfail` by
`scripts/prepare-modular-checkers.sh`), proving every closure module selected by
the filter runs and is accepted by the worker; `checkModularG` is preserved as a
2-line specialization. In `con-ron`, the filter is a default no-op hook
(`CheckerIo::filter_modular_names`) called right before `par_map_codes` in
`crates/con-ron-core/src/driver/modular.rs`, keeping the Aeneas proof core
untouched and verified by `cargo test --locked --package con-ron`. Drop an
`--only-modules` patch when the upstream release accepts `--only-modules=FILE`
under `--modular` (reporting only filtered modules in the accepted count) and
passes `scripts/test/verification/modular-check.sh` without the patch.

Con-ron runs its upstream verified proof engine with the local format-4
reader. The port’s Aeneas model can be regenerated with Con-ron’s pinned
tools. Updating the Rust reader’s correspondence proof remains open.
[Upstream verification overview](https://github.com/leanprover/con-ron/blob/87e353af060838482558421919b3f1bc79ab6ff6/OVERVIEW.md)

Run the modular check from the project worktree after building the requested
scope. Supply each ordered artifact directory as a separate `--search-dir`,
including the checked Core library. Use `--manifest FILE` for a list of roots
with one module per line. Both checkers must accept the compiled import graph
and every module in its closure. Each module is checked in its own context, so
script owners with independent `main` declarations can share a request.
With `--receipt FILE`, the command publishes an aggregate pass after confirming
the resolved artifacts and native checkers are still current. Pass `--no-graph`
for pre-check waves that only populate reusable per-module passes (cannot be
combined with `--receipt` or `--graph-only`). Successful module checks are
reusable across requests with matching input closures.

The selected Lean release includes the upstream correction to the safety flag
on exported partial definitions.
[Upstream Lean fix](https://github.com/leanprover/lean4/pull/14609)

The local Core patches adjust `Init.Grind.Homo.BitVec` for the constructive
`BitVec.toNat_ofNat` proof and keep the dependent group insertion out of the
recursive definition in `Lean.ConstTrie`. `Lean.Elab.DocString` traverses its
existing argument array using structural recursion. The well-founded proof
normalizer skips expressions that contain neither recursive callback. Recheck
complete compilation under the ordinary limits with the patched Core
dependencies before removing these adjustments.
[Upstream trie implementation](https://github.com/leanprover/lean4/pull/14362)

The auto-parameter patch checks private constructor defaults in their defining
module. Lean retains these constructor records in the public artifact for kernel
checks, while their syntax helpers remain private. Recheck private structure
defaults and public signatures if upstream changes this retention behavior.
[Upstream declaration environment](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Environment.lean#L879-L898)

`scripts/toolchain/prepare_prefix.sh` launches the Clojure Core-prefix
materializer and checker. Materialization retains detached source, compiled and
native replacements, checks the native prefix selection and publishes the receipt
only while its inputs remain current. Checking verifies every retained part,
including private proof bytes, against the reviewed configuration. A private
checkpoint with compatibility review pending cannot pass the production check.

`scripts/toolchain/rebuild_prefix.sh` runs original-header discovery,
tracked patching, native bootstrap, dependency-ordered emissions and prefix
materialization in one Clojure workflow. Semantic input bindings select the
workspace; current reader controls get separate immutable records. Completed
native and compiler checkpoints survive unrelated tooling edits, and prefixes
retain immutable epoch records. `--stop-after-native` returns a native checkpoint
that still requires regressions. When a prior Core epoch is unfinished, that mode
checks existing native outputs without repairing its sources or replacing the
compiler; a full resume requires verifiable worker ownership. Production review
and proof gates remain separate from successful preparation.

The remaining Lean 4.37 compiler patches are narrow performance and cleanliness
repairs: `Lean.Meta.FunInfo` memoizes shared expression DAGs in `collectDeps`,
`Lean.Meta.CongrTheorems` avoids publishing unused reserved-name `.congr_simp`
theorems, `Lean.Meta.AbstractNestedProofs` skips redundant `_proof_` helpers
for direct theorem applications without dependent `let` capture, and
`Lean.Compiler.LCNF.Types` memoizes `toLCNFType` per visibility pass. Recheck
against upstream Lean on each toolchain upgrade before retaining them.

`scripts/toolchain/epoch_worker.sh --request REQUEST --out OUTPUT --jobs 4`
runs private Core emission jobs in dependency order through reusable Clojure
workers. Outputs stay within `.lake`; worker admission reserves measured compiler
memory plus JVM overhead. Each worker saves its input bindings, complete seven-part
emission and actual process exit before replying, so a coordinator disconnect
retains completed work. Reloads check every retained byte and preserve historical
receipts without interpreting their old process IDs as live handles. Unfinished
foreign or live workers require ownership review before replacement. An emission
receipt still requires downstream kernel auditing and final root acceptance.

The build wrapper validates and selects the official native Lake for the
pinned Lean compiler. To prepare only the native Lake view, use
`scripts/toolchain/prepare_lake.sh --prefix .lake/core-toolchain --cache
.lake/lake-toolchain`. The selector checks the official executable and library
digests and repairs damaged local copies. The pinned upstream release supplies
the scheduler fix described in the [build-driver guidance](../docs/profiling.md#diagnose-the-build-driver-before-blaming-a-proof).
The build wrapper and `scripts/toolchain/prepare.sh` share the Clojure
workflow that validates Core and selects the frontend, Lake and compiler guard.
The installers share input observations and bind their actual Clojure namespace
dependencies, JVM, jars and classpath resources. Unrelated generator edits do not
change SDK recipes.
Complete seven-part compile checkpoints survive interrupted selection publication;
each compiler job retains its default two-minute watchdog and owned-process cleanup.
The guard keeps its SDK path when helpers or deadlines change, checks the launcher,
detached Lake and SDK links before rebinding controls, and rejects damaged views.
Its lightweight shell launcher sends source jobs to reusable Clojure workers
during checked Lake builds. A small native client transfers the caller's actual
standard descriptors, retaining file offsets and binary streams. Standalone source
calls use the same Clojure watchdog in a dedicated JVM. Metadata queries, servers
and executed programs dispatch directly to the compiler. The diagnostic
pool admits up to four workers within CPU affinity and available memory.
Run its native integration regression with:

```sh
scripts/check-tooling.sh --list
```

Ordinary build dispatch, `--profile` and `--cold` also run in Clojure. One checked
SDK and compiler-service pool spans the build and its full, import-header,
checking-only and profiler replays. Completed replay modes have checked caches;
cold builds retain the previous project artifacts in their report. Failed builds
do not start replays, and timeouts remain failures even after a zero raw exit.
See the [profiling guide](../docs/profiling.md#identify-the-expensive-phase) for
thresholds, worker admission, cold scope and restart behavior.

Isolated module probes and resumable native-case requests also run as whole
Clojure commands. Probes use the checked SDK and an owned systemd scope for
memory limits; native cases retain the executable's actual protocol and original
framed input bytes. Both validate complete outputs before reusing checkpoints.

The optional graph and stream diagnostics, compiled trace command and four-paper
build command run in Clojure. Lake's prepared projection checks compare consumer
calls with the exact symbols in the original owner's emitted C. Paper builds
retain individual watchdogs and check TeX, bibliography and style inputs for
changes before reporting success.

Constructor injectivity proofs are generated inside their owning Lean modules
by `constructive_injectivity TypeName` from
`Purelib.Elab.ConstructiveInjectivity`. The datatype metadata supplies the
complete constructor contract; there are no maintained field recipes, serialized
certificate terms or constructor JSON manifests. See
[constructor certificates](../docs/constructor-certificates.md) for the command,
its original `.inj`/Iff `.injEq` APIs and verification scope.

Source and surface checks use current files, imports and Lake configuration.
Regression modules check ownership, reduction and runtime contracts.

Scoped axiom requests retain their named proof scope and always add the fraction
runner as an independent project owner. The canonical audit selects the same
mathematical roots in its support owners and follows their complete transitive
dependencies, including private and generated declarations. Use this command
for scoped mathematical source policy. For source candidates it checks current
compiler output and complete command ownership before excluding an independent
producer. See the [verification guide](../docs/verification.md#full-integration-checks).

## Task worktrees

The helper runs complete commands in JVM Clojure and uses Linux process
supervision for bounded Git operations. Install the JDK and Clojure runtime
described above before using it; a Lean build is unnecessary.

Continue existing tasks in their current worktrees, including legacy locations.
For a new task, use the helper to create a fresh worktree on its topic branch:

```sh
scripts/worktrees.sh list
scripts/worktrees.sh list --json
scripts/worktrees.sh create new-topic
scripts/worktrees.sh retire new-topic
```

`create` checks out the named branch or creates it from `master`; `--base REV`
selects another starting revision for a new branch. It places the checkout under
the original root's ignored `.worktrees/`, using the branch name with slashes
and other separators converted to hyphens. Existing destinations, checked-out
branches and `master` are rejected. Keep each directory with its original task.

The helper recovers the original root when invoked from a nested checkout of
the same repository. An explicit `--root ORIGINAL_ROOT` before the subcommand
selects that root, including when inspecting or retiring legacy sibling trees.
The inventory comes directly from Git and includes locks, missing checkouts,
merge ancestry, working changes and ignored stores. It creates no manual registry.
Git's NUL-delimited machine output is decoded as UTF-8; undecodable output
stops the operation.

`retire` accepts a branch name, task slug or registered absolute path. It requires
all commits to be contained in `master` (or the explicit `--base`), refuses
tracked changes, untracked files, locks, registered child worktrees and visible
process use, and retains the branch. Before removing the checkout, it moves all
ignored files and directories into `.worktrees/.retired/<topic>-<timestamp>-<id>/`
with a retirement receipt. This preserves caches, checkpoints and other ignored
work without copying whole stores. Cross-filesystem moves fail rather than
discarding data. A failed removal restores the stores when their original paths
remain available; otherwise the receipt identifies data retained in the archive.

Process checks inspect visible Linux working directories, executables and open
files. They cannot prove that another session has no planned work: finish or
coordinate with the owner before retiring its checkout. The helper never forces
removal, deletes branches, unlocks worktrees or prunes missing registrations.
Preserve detached tips before separately pruning stale registrations. Archived
data remains available for deliberate reuse or later cleanup.

Run the helper regressions with:

```sh
scripts/check-tooling.sh --case purelib.test.worktrees/archive-failures-and-rollback-retain-both-generations
```

## Tooling tests

The Clojure controller reads literal `deftest` declarations under `scripts/test/suites`,
reserves CPU and memory for each case, supervises owned descendants and retains
checked case checkpoints. Run the complete suite through:

```sh
scripts/check-tooling.sh
```

Install the pinned JVM/Clojure runtime and prepare the checked Core prefix first.
Set `CCL_CORE_PREFIX` when running native fixture tests directly against another
prepared prefix.

For focused branch checks, use `--list` or `--list-suites` and select an exact case or suite (pass `--jobs N`, `--quiet`, `--progress`, `--report-dir DIR`, or `--fresh` / `--resume` as needed), for example:

```sh
scripts/check-tooling.sh --case purelib.test.controls/trace-names-modes-and-shared-runtime
scripts/check-tooling.sh --resume --suite purelib.test.artifacts
```

Under `verifyTooling`, Lake runs one supervised `scripts/check-tooling.sh`
controller with shared input binding, reusable parallel worker JVMs,
longest-case-first scheduling, and live `--progress` reporting; `--reuse-only`
verifies that all selected checkpoints are already current without executing
new cases.

The suite tests the shipped Clojure tools directly. Fixed contract examples,
compact-artifact encoders and process/session helpers support isolated fixtures;
the tests check actual outputs and rejected inputs. Native fixtures compile into separate output
roots and exercise rejection, cache invalidation and interrupted-run recovery.
Intentional negative Lean inputs live under `scripts/test/fixtures` and remain
outside active proof discovery.

In Clojure tooling, prefer immutable transformations and explicit loop state.
Keep coupled lifecycle fields under one state owner rather than maps of atoms;
independently owned concurrent resources may retain separate state. Reuse
observations within their checked lifetime, and avoid duplicate verification
stages or diagnostic outputs for work the runner already covers. Parse requests
and configuration from the bytes whose digest is recorded, and recheck those
inputs before publishing a result.

## Numerical workloads

Three drivers cover distinct construction chains without generated certificate
fixtures. Build their targets once, then run `.lake/build/bin/EXECUTABLE`:

| Executable | Input and result |
| --- | --- |
| `initial_isolation_harness` | `real`, `negative`, `complex`, `cubic`, `period-cubic` or `all`: compute squarefreeness and isolate every root from exact coefficients; check counts, separation and winding data |
| `square_factor_observation_harness` | `budget LAYER`: report coefficient bounds and resolution for `y² = x²(x³+1)`; `observe BIT_COUNT`: integrate the original-coordinate differential along `[1,17/16]` and check accuracy and source-free replay |
| `canonical_period_preparation_harness` | `DEPTH`: prepare the first canonical cycle of the same curve's squarefree reduction and attempt its four complete path banks at that dyadic depth |

Period preparation reports either accepted bank sizes or an inconclusive finite
attempt with its failed prefix and obstruction. It performs one supplied depth;
it produces no period value. Observation can be expensive even for a short bit
prefix; use the square-factor budget report to inspect its computed resolution.

`project_query_replay_observation` supplies the native observation used by
compiled contract captures above.

## Standalone Lean regression coverage

Shared checkpoint implementations are owned by `checkpoint`, observations by
`observations` and benchmarks by `profiling`. Each reusable module has one Lake
library owner.
The default build selects the executables registered in `verifyRegressions`.
Build the remaining standalone executables explicitly by name.
`TestPurelib.All` covers ordinary regressions and projection consumers; standalone global
`main` modules are covered through their declared executable import closures.
`decimal_regression` runs the decimal renderer checks; `decimal_balanced_benchmark`
only times the two explicitly supplied codec fixtures.

Run these after building their named executables. Each checkpoint command needs
its own fresh directory, such as `/tmp/ccl-replay-TEST`:

| Executable | Required regression modes |
| --- | --- |
| `enclosure_observer_regression` | No arguments; enclosure execution and imported-record checks |
| `ccl_cursor_continuation_regression` | No arguments; all eight continuation groups (`--case NAME` selects one) |
| `fraction_regression` | No arguments; also executed by the authoritative axiom command |
| `real_sort_three_regression` | No arguments for exact sorting, cycle covers and closed-interval checks; `period-three`, `period-three-four` and `period-three-families` run the constructive period-three runtime suites |
| `io_reference_regression` | No arguments; original reference identity, shared updates, retained snapshots and cache writes preceding errors |
| `integration_replay_regression` | No arguments |
| `adaptive_prepared_banks_harness` | No arguments |
| `integration_checkpoint_harness` | `selftest DIRECTORY` (includes restart, corruption, source-free replay, import, certified/stateful and partial replies) |
| `polynomial_inverse_checkpoint_harness` | `self-test DIRECTORY` |
| `canonical_isolation_checkpoint_harness` | `self-test`, `family-self-test`, `frame-self-test`, `grid-frames-self-test`, `subdivision-self-test`, `newton-self-test`, each with a fresh directory; `newton-resume-test` on its completed Newton directory |

The sphere Gauss–Bonnet regression and CLI cover the closed curved unit sphere
(`StellarMesh.readRequested`), exact two-chart parallel-transport holonomy, and
coordinate-refined octant fillings:

```sh
scripts/run-lake.sh build gauss_bonnet sphere_gauss_bonnet_regression
timeout -k 15s 300s .lake/build/bin/sphere_gauss_bonnet_regression
timeout -k 15s 300s .lake/build/bin/gauss_bonnet square
timeout -k 15s 300s .lake/build/bin/gauss_bonnet sphere
timeout -k 15s 300s .lake/build/bin/gauss_bonnet holonomy
```

Prepared projection checks run natively via Lake's `preparedProjectionVerification`
facet during `verifyModules` / `verify`. Standalone regression targets retain
their own CLI contracts and full proof/build coverage; they are not facade
imports.
