# Lean linting

The project uses the pinned Lean release's built-in lint runner (`builtinLint? := true`)
with explicit options and native linter providers in `lakefile.lean`.
The selected syntax checks run in every project build, including Core-only
sources. The native providers load the pinned Mathlib linter implementations
without adding Mathlib or Batteries imports to the sources being checked.
There is no new dependency or separate Batteries lint driver.

## Configuration

Use Lean names in the `leanOptions` records. The long-line check configures both
`weak.linter.style.longLine` and its `maxLineLength` suboption.

Weak options support Lean's `set_option` mechanism and apply to project
sources without changing dependency-package settings. Any necessary exception
must have a concrete reason and the narrowest useful scope; do not use
`lake lint --record-exceptions` to generate blanket suppressions.

The package `dynlibs`/`plugins` settings load the required native dependencies
and reviewed syntax-linter providers in dependency order. Setting options alone
would not register Mathlib linters in Core-only files. Keep that provider order
consistent with the pinned dependency sources and rerun the Core-only fixtures
after changing providers or the dependency revision. Mathlib’s header linter
uses native support from ImportGraph’s syntax and import-formatting modules. Imported providers can
register additional checks, but we do not enable a blanket Mathlib linter set.

The project build prepares these native providers in order before elaborating
project modules. Resolving each provider after its predecessor avoids duplicate
cold writes to shared dependency artifacts. Preparation uses the dependency
packages' own settings and Lake's incremental traces.

## Selected checks

Every check below is explicitly enabled, including useful checks that already
default to true when their provider is loaded.

| Option | Diagnostic |
| --- | --- |
| `linter.unusedVariables` | Unused variables in supported terms and patterns. |
| `linter.unusedSectionVars` | Unused section variables retained as declaration parameters. |
| `linter.missingDocs` | Missing documentation on supported public declarations; skips private declarations and ordinary theorems. |
| `linter.unusedTactic` | Tactic calls that make no change, with exclusions for intentional assertions and control tactics. |
| `linter.dupNamespace` | Repeated components in declaration names. |
| `linter.style.nativeDecide` | Use of `native_decide`, which the project prohibits. |
| `linter.style.openClassical` | Unscoped `open Classical` or `open scoped Classical`. |
| `linter.style.maxHeartbeats` | Local heartbeat changes without an explanatory comment. |
| `linter.style.longLine` | Lines exceeding the configured **120-character** limit; import lines and lines containing URLs are exempt. |
| `linter.style.whitespace` | Declaration-header spacing and command placement. |
| `linter.style.docString` | Docstring formatting. |
| `linter.style.docString.empty` | Empty docstrings. |
| `linter.style.setOption` | Debugging options left in source and selected problematic option settings. |
| `linter.style.nameCheck` | Double underscores in declaration names. |
| `linter.style.numericStructProj` | Positional numeric projections (`.1`, `.2`, ...) on named `structure`s (standard positional wrappers `Prod`, `PProd`, `MProd`, `And`, `Iff`, `Subtype`, `Sigma`, `PSigma`, `ULift`, `PLift` remain allowed; native plugin `scripts/linting/NumericStructProj.lean`). |
| `linter.unusedImports` | Unused explicit private `import` statements in `module` files (checked natively by `BuiltinLint` via `Lake.CLI.Shake`). |
| `linter.privateOnlyPublicImport` | Explicit `public import` statements used only in private proofs/definitions and never needed by the exported public interface (checked natively by `BuiltinLint`). |
| `linter.structureFields` | Non-class `structure`s exceeding 10 own fields (hard zero-exception kernel check via `Lean.getStructureInfo?` in `BuiltinLint`). |
| `linter.structureOriginalWitnesses` | Non-class `structure`s exceeding 3 `*_original`/`*Original` witness fields (hard zero-exception kernel check in `BuiltinLint`). |
| `linter.structureSoA` | Non-class `structure`s with parallel SoA field clusters (hard zero-exception kernel check in `BuiltinLint`). |
| `linter.structureUncachedEqPairs` | Non-class `structure`s exceeding 3 uncached `(x, x_eq/xEq/x_spec)` pairs (hard zero-exception kernel check in `BuiltinLint`). |
| `linter.structureExtendsTotalFields` | Non-class `structure ... extends` hierarchies exceeding 12 total flattened (inherited + own) fields (checked natively by `BuiltinLint`). |
| `linter.structureNestedSigmaField` | Directly nested `Sigma`/`PSigma` (≥ 2 levels) in any non-class `structure` field type (checked natively by `BuiltinLint`). |
| `linter.structureWideProdField` | Top-level ≥ 4-way anonymous `Prod`/`PProd`/`MProd` tuples in any non-class `structure` field type (checked natively by `BuiltinLint`). |

The first three are Core checks. The other checks run through the native
providers even when a source has no direct or transitive Mathlib import.

`linter.unusedDecidableInType` and `linter.unusedFintypeInType` are explicitly
**disabled**. Their suggested repairs use `classical` or replace executable
`Fintype` data with `Finite` and `Fintype.ofFinite`, contrary to this project's
constructive rules. Retain explicit decidability and executable enumeration.

The constructive source rules remain stricter than the style checks:
`openClassical` allows declaration-local openings and does not reject the
`classical` tactic; `maxHeartbeats` accepts documented local changes and does
not prohibit `maxRecDepth`. Documentation checks do not enforce our requirement
to document every theorem and private declaration. Keep the authoritative axiom
audit and the independent modular checks under the full verification target.

## Repeated namespace prefixes

The ordinary `scripts/run-lake.sh lint` command also checks selected authored
sources for repeated long namespace prefixes before building selected modules
or starting native lint workers. Its fixed thresholds are at least **six uses**,
**three namespace components**, **24 prefix characters** and **three distinct
lines**. It fails on
findings, including with `--no-build`. Unscoped lint checks every active source
and configured script owner; explicit module scopes remain scoped. Dependency
modules outside the repository have no authored source to check.

The analyzer uses naming conventions and cannot establish that opening a
namespace preserves resolution. Repair a reported route with a shared parent
opening and a short qualifier, or use an existing owned type name; check
collisions, bindings and instance selection. Keep openings shared by the file
or coherent group rather than repeating them before individual declarations.

## Unused private imports and private-only public imports

The native `BuiltinLint` worker (`scripts/linting/BuiltinLint.lean`, run during
`environmentVerification` in `verifyModules` and `verify`) runs two import
hygiene checks over each `module` file's compiled environment:

- `[linter.unusedImports]` uses `Lake.CLI.Shake` to flag explicit private
  `import` lines that are neither directly referenced nor sole providers of any
  transitive dependency.
- `[linter.privateOnlyPublicImport]` splits each module's references into
  exported public-interface references (exported `.olean` types, un-erased
  `@[expose]` definition bodies and their generated `_proof_*` helpers, and
  exported extra module uses) versus full references, and flags explicit
  `public import` lines that are used only privately and are not the sole
  public provider of any transitively referenced public dependency.

- `import all` lines and pure re-export facade modules (modules with no local
  exported declarations) are always preserved by
  `[linter.privateOnlyPublicImport]`.
- Files containing top-level anonymous `example` / `#check` commands (whose
  references are not persisted to `.olean` constants) are skipped automatically
  by `[linter.unusedImports]`, and `meta import` lines are preserved in files
  using `#guard` or `#eval`.
- When a private or public import is intentionally kept for a compile-time or
  tactic/elaborator effect (such as a `deriving` handler, a reducible alias
  unfolded during elaboration, a `@[specialize]`/`@[inline]` compiler
  requirement, or a tactic's generated proof-term dependencies), append
  `-- shake: keep` to that import line. For pure regression/coverage aggregator
  modules (such as `TestPurelib/All.lean`), mark the header
  `module -- shake: keep-all`.

## Structure and declaration size limits

`purelib.source.structure-limits` (enforced by `scripts/check-purelib-surfaces.sh`
and every checked Lake build via `build_scan.clj`) enforces ratcheted ceilings
for new declarations while locking existing exceptions at their exact current
size:

- **8 fields** per `structure` (decompose into named AoS sub-records or use
  `Purelib.Data.Cached`; hard kernel cap of **10 fields** enforced by
  `[linter.structureFields]` with zero exceptions, and existing 9–10-field
  structures are ratcheted).
- **15 header binders** per `structure` (zero grandfathered exceptions; bundle
  repeated parameters into a compact context `structure` or scoped `variable`
  block).
- **At most 1 parent**, **at most 8 own fields**, and **at most 12 total
  flattened fields** on non-class `structure ... extends` (zero grandfathered
  exceptions; prefer explicit composition fields `base : A`).
- **No SoA parallel-field clusters** in a `structure` (zero grandfathered
  exceptions, enforced in both source scanning and kernel `[linter.structureSoA]`;
  flags ≥ 3 paired symmetric-prefix stems such as `left/right`,
  `lower/upper`, `lo/hi`, `num/den`, `min/max`, `source/target`, `before/after`,
  `inner/outer`, `start/end`, `prev/next`, `head/tail`, `top/bottom`, `old/new`,
  `pos/neg`, `re/im`, ≥ 2 `first/second/third` stems, or ≥ 4 numbered `*0`..`*3`
  fields; prefer named AoS sub-records or `Fin k`-indexed fields).
- **At most 3 `*_original`/`*Original` witness fields** per `structure` (zero
  grandfathered exceptions, enforced in both source scanning and kernel
  `[linter.structureOriginalWitnesses]`; reference the parent owner directly
  instead of copying parent fields).
- **At most 3 uncached `(x, x_eq/xEq/x_spec)` pairs** per `structure` (zero
  grandfathered exceptions, enforced in both source scanning and kernel
  `[linter.structureUncachedEqPairs]`; pair cached values with
  `Purelib.Data.Cached` or a separate `Prop` laws bundle).
- **15 binders** per `inductive` constructor (zero grandfathered exceptions;
  bundle non-recursive arguments into compact payload `structure`s while keeping
  recursive children directly on the constructor).
- **30 binders** per `def`/`abbrev`/`theorem`/`lemma` header (zero grandfathered
  exceptions).
- **No nested `Sigma`/`PSigma`** (≥ 2 levels) and **no ≥ 4-way `Prod` (`×`)**
  in `abbrev`/`def : Type*` type aliases or non-class `structure` field types
  (zero grandfathered exceptions; replace with nominal `structure`s).
- **50 `variable` lines** per module (zero grandfathered exceptions; bundle
  repeated telescopes into context `structure`s or multi-line `variable` blocks).
- **No stale ratchets** (enforced by `scripts/check-purelib-surfaces.sh`): every
  entry in every ratchet table must exist in the active inventory and match its
  exact observed count above the default limit; shrinking or removing an
  exception requires tightening or deleting its ratchet in the same change.

## Running and coverage

Run scoped checks incrementally during branch work, after meaningful edits and
before checkpoint commits; include affected consumers. Reserve the unscoped
full-inventory run for readiness to merge into `master`. A scoped pass establishes
only its stated coverage. See [verification](verification.md) for the build,
axiom-audit and merge-readiness workflow.

```sh
scripts/run-lake.sh build
scripts/run-lake.sh lint
scripts/run-lake.sh build Purelib.Data.Vector.Basic
scripts/run-lake.sh lint Purelib.Data.Vector.Basic
scripts/run-lake.sh --no-build lint Purelib.Data.Vector.Basic
scripts/run-lake.sh build verifyModules
```

`scripts/run-lake.sh` enables `--wfail` automatically on `build` invocations.
All declared libraries and executables registered in `defaultTargets` are built
by default, including examples, regressions, publications and configured
regression executables. Builds compile executables; they do not run the
harnesses. Explicit build targets remain scoped.

An unscoped `run-lake.sh lint` expands to the active project module inventory
(Purelib sources, examples, regressions, publications and configured script
owners) and forwards to `lake lint`. Under `verifyModules` and `verify`, Lake
schedules native `BuiltinLint` (`environmentVerification`) jobs directly in
parallel alongside module builds, coordinated by the shared FIFO jobserver
(`LEAN_NUM_THREADS`) and a 5-minute per-module watchdog (`purelib-supervise`)
with 15 seconds of termination grace. Lake caches `environmentVerification`
traces automatically against each module's compiled artifacts and the
`lintWorker` binary; `--no-build` verifies currentness without rebuilding.

`check-lint` checks runner configuration, not option validity or source
compliance. The focused tests verify actual diagnostics on Core-only sources,
the 120/121-character boundary, unchanged compiled import boundaries, default
source ownership and explicit scope preservation. Native-launcher fixtures
compare exit codes and full checker output with the original interpreted checker
for a clean module, a saved text warning and an interpreted meta environment
linter. The Mathlib-provider diagnostic fixtures require those providers to be
built first; focused project builds prepare them as dependencies.

The warning-fatal full build enforces the selected syntax linters across all
default targets, and `verifyModules` enforces `BuiltinLint` (including
`[linter.unusedImports]` and `[linter.privateOnlyPublicImport]`), source checks
and prepared projection checks across every active module.

The built-in environment pass reads exported module data; it is not a
private-body audit and does not run Batteries' separate `@[env_linter]` checks.

## Conventions left opt-in

We do not enable `linter.mathlibStandardSet` or `linter.all` wholesale.
Remaining optional conventions include:

- Copyright/license/author headers and module docstrings.
- A file-length limit; line length is configured separately at 120 characters.
- Preferred `fun`/`λ`, `<|`/`$` and tactic-focus spelling, blank-line rules,
  preferred tactic syntax and restrictions on tactic sequences.
- Explicit `end` commands for file-wide public sections (`missingEnd`).
- Warnings about modules with only private declarations (`privateModule`),
  which conflict with deliberate implementation and regression modules.
- Batteries' theorem-documentation and underscore-in-definition-name checks.

When removing or narrowing imports (including `public import`s flagged by
`[linter.privateOnlyPublicImport]`), check retained public paths, execution
phases, synthesized instances and proof routes as required by `AGENTS.md`; a
successful build alone is insufficient.
