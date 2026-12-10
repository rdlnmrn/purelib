module

import Lake
import Lake.CLI.Build
import Lake.CLI.Translate.Toml
import Lean.Data.Json
import Std.Sync.Semaphore

open System Lake DSL

package purelib where
  version := v!"4.1.2"
  builtinLint? := true
  -- These weak options apply to project modules, including Core-only sources.
  -- See docs/linting.md for the selected policies and intentional exclusions.
  leanOptions :=
  #[⟨`genInjectivity, false⟩,
    ⟨`weak.linter.unusedVariables, true⟩, ⟨`weak.linter.unusedSectionVars, true⟩, ⟨`weak.linter.missingDocs, true⟩,
    ⟨`weak.linter.unusedTactic, true⟩, ⟨`weak.linter.dupNamespace, true⟩, ⟨`weak.linter.style.nativeDecide, true⟩,
    ⟨`weak.linter.style.openClassical, true⟩, ⟨`weak.linter.style.maxHeartbeats, true⟩,
    ⟨`weak.linter.style.longLine, true⟩, ⟨`weak.linter.style.longLine.maxLineLength, 120⟩,
    ⟨`weak.linter.style.whitespace, true⟩, ⟨`weak.linter.style.docString, true⟩,
    ⟨`weak.linter.style.docString.empty, true⟩, ⟨`weak.linter.style.setOption, true⟩,
    ⟨`weak.linter.style.nameCheck, true⟩, ⟨`weak.linter.style.numericStructProj, true⟩,
    ⟨`weak.linter.unusedDecidableInType, false⟩, ⟨`weak.linter.unusedFintypeInType, false⟩]
  -- Native dependencies precede reviewed linter providers in load order.
  dynlibs := #[`@batteries/Batteries:shared, `@importGraph/+ImportGraph.Lean.Syntax:dynlib,
    `@importGraph/+ImportGraph.Imports.Pretty:dynlib]
  plugins :=
  #[`@mathlib/+Mathlib.Tactic.Linter.DirectoryDependency:dynlib, `@mathlib/+Mathlib.Tactic.Linter.Header:dynlib,
    `@mathlib/+Mathlib.Tactic.DeclarationNames:dynlib, `@mathlib/+Mathlib.Tactic.Linter.Style:dynlib,
    `@mathlib/+Mathlib.Tactic.Linter.DeprecatedSyntaxLinter:dynlib, `@mathlib/+Mathlib.Tactic.Linter.Whitespace:dynlib,
    `@mathlib/+Mathlib.Tactic.Linter.DocString:dynlib,
    `@mathlib/+Mathlib.Tactic.Linter.UnusedTactic:dynlib, `@mathlib/+Mathlib.Tactic.Linter.Lint:dynlib,
    `@purelib/numericStructProjLinter]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git"@"v4.37.0-rc1"

-- Order default libraries so the deepest serial chains (depth-286 `MappedBoxSewing` in
-- `PurelibExamples`, depth-256/222 leaves in `TestPurelib`, and depth-220
-- `Curves.Hyperelliptic` -> `Riemann` -> `Approximation.Gaussian` in `Purelib`) enter Lake's
-- work queue first instead of serializing the tail of a cold build.
@[default_target]
lean_lib PurelibExamples where
  roots := #[`Purelib.Examples.All]
  globs := #[`Purelib.Examples.RationalFunctions.+, `Purelib.Examples.+]

@[default_target]
lean_lib TestPurelib where
  roots := #[`TestPurelib.All]
  globs := #[`TestPurelib.+]

@[default_target]
lean_lib Purelib where
  roots :=
  #[`Purelib.Library, `Purelib.Measure, `Purelib.Riemann, `Purelib.Geometry.Rotations, `Purelib.Geometry,
    `Purelib.Curves]
  globs :=
  #[`Purelib.Approximation.+, `Purelib.Riemann.+, `Purelib.Curves.+, `Purelib.Geometry.+,
    `Purelib.RationalFunctions.+, `Purelib.Library, `Purelib.Measure, `Purelib.Riemann,
    `Purelib.Geometry.Rotations, `Purelib.Geometry, `Purelib.Curves, `Purelib.Algebra.+, `Purelib.CCL.+,
    `Purelib.Data.+, `Purelib.Dynamics.+, `Purelib.GameTheory.+, `Purelib.Elab.+, `Purelib.Integration.+, `Purelib.LinearAlgebra.+,
    `Purelib.Measure.+, `Purelib.NumberTheory.+, `Purelib.Polynomial.+, `Purelib.RootIsolation.+,
    `Purelib.Tactic.+, `Purelib.Topology.+, `Purelib.Calculus.+, `Purelib.Computation.+, `Purelib.Control.+,
    `Purelib.System.IO, `Purelib.System.FilePath, `Purelib.Logic.+, `Purelib.Physics.+]

@[default_target]
lean_lib CCLPublication where
  roots := #[`papers.CCL.CCL]
  globs := #[`papers.CCL.CCL, `papers.CCL.Chapters.+]

@[default_target]
lean_lib RFAPPublication where
  roots := #[`papers.RFAP.RFAP]
  globs := #[`papers.RFAP.RFAP, `papers.RFAP.Chapters.+]

@[default_target]
lean_lib RFAP2Publication where
  roots := #[`papers.RFAP.RFAP2]

@[default_target]
lean_lib DivineProportionsPublication where
  roots := #[`formalisations.DivineProportions.DivineProportions]
  globs :=
  #[`formalisations.DivineProportions.DivineProportions, `formalisations.DivineProportions.Chapters,
    `formalisations.DivineProportions.Chapters.+]

@[default_target]
lean_lib RationalRotationsPublication where
  roots := #[`formalisations.RationalRotations.RationalRotations]
  globs :=
  #[`formalisations.RationalRotations.RationalRotations, `formalisations.RationalRotations.Chapters,
    `formalisations.RationalRotations.Chapters.+]

@[default_target]
lean_lib MinkowskiRotationsPublication where
  roots :=
  #[`formalisations.MinkowskiRotations.MinkowskiRotations]

@[default_target]
lean_lib CCLExamples where
  roots := #[`papers.CCL.Examples]

@[default_target]
lean_lib DivineProportionsExamples where
  roots := #[`formalisations.DivineProportions.Examples]

@[default_target]
lean_lib RationalRotationsExamples where
  roots := #[`formalisations.RationalRotations.Examples]

@[default_target]
lean_lib IntegrationCheckpointIO where
  roots :=
  #[`scripts.checkpoint.Integration, `scripts.checkpoint.Integration.Import]

-- Reusable dependencies retain their Purelib owner and arrive by import.
@[default_target]
lean_lib RootStateCheckpointIO where
  roots := #[`scripts.checkpoint.RootState]

@[default_target]
lean_lib RootRefinementCheckpointIO where
  roots :=
  #[`scripts.checkpoint.RootRefinement, `scripts.checkpoint.RawSubdivision, `scripts.checkpoint.RawRefinement,
    `scripts.checkpoint.CoherentRoot, `scripts.checkpoint.CoherentRootSamples]

@[default_target]
lean_lib InitialExtractionCheckpointIO where
  roots :=
  #[`scripts.checkpoint.InitialExtraction, `scripts.checkpoint.Multiplicity, `scripts.checkpoint.RootSelection,
    `scripts.checkpoint.Circle]

@[default_target]
lean_lib SquareRootFamilyCheckpointIO where
  roots := #[`scripts.checkpoint.SquareRootFamily]

lean_exe canonical_isolation_checkpoint_harness where
  root :=
  `TestPurelib.RootIsolation.Checkpoint.Main

@[default_target]
lean_exe fraction_regression where
  root := `TestPurelib.Data.Rat.Fraction.RegressionMain

@[default_target]
lean_exe decimal_regression where
  root := `TestPurelib.Data.Nat.DecimalMain

lean_exe gauss_bonnet where
  root := `Purelib.Examples.Geometry.GraphStrip.Main

@[default_target]
lean_exe graph_strip_euler_regression where
  root := `TestPurelib.Geometry.GraphStripEulerMain

@[default_target]
lean_exe implicit_sphere_shell_regression where
  root := `TestPurelib.Geometry.ImplicitSphereShellMain

@[default_target]
lean_exe implicit_torus_mesh_regression where
  root := `TestPurelib.Geometry.ImplicitTorusMain

@[default_target]
lean_exe implicit_paraboloid_triangle_regression where
  root := `TestPurelib.Geometry.ParaboloidTrianglePeriodMain

@[default_target]
lean_exe implicit_height_trim_arc_regression where
  root := `TestPurelib.Geometry.ImplicitHeightTrimArcMain

lean_exe circle_winding_regression where
  root := `TestPurelib.Polynomial.Winding.CircleMain

@[default_target]
lean_exe unreserved_sharpness_regression where
  root :=
  `TestPurelib.NumberTheory.Approximation.UnreservedMain

@[default_target]
lean_exe real_sort_three_regression where
  root := `TestPurelib.Approximation.Gaussian.SortThreeMain

@[default_target]
lean_exe enclosure_observer_regression where
  root :=
  `TestPurelib.Approximation.Gaussian.Observation.Main

@[default_target]
lean_exe sphere_gauss_bonnet_regression where
  root := `TestPurelib.Geometry.SphereGaussBonnetMain

@[default_target]
lean_exe turning_coordinate_cover_regression where
  root := `TestPurelib.Geometry.Rational.TurningPathsMain

@[default_target]
lean_exe ccl_cursor_continuation_regression where
  root :=
  `TestPurelib.Data.CCL.Transducer.ContinuationMain

@[default_target]
lean_exe machine_simulation_regression where
  root := `TestPurelib.Computation.Machine.SimulationMain

@[default_target]
lean_exe observer_coverage_regression where
  root := `TestPurelib.Computation.Query.ObservationMain

@[default_target]
lean_exe terminal_refinement_regression where
  root :=
  `TestPurelib.RootIsolation.CCL.Persistent.Terminal.ObservationMain

lean_exe legendre_unit_root_regression where
  root := `TestPurelib.Curves.Legendre.UnitRootMain

@[default_target]
lean_exe integration_replay_regression where
  root := `TestPurelib.Integration.Replay.Runtime

lean_exe circle_integration_harness where
  root := `TestPurelib.Integration.CircleMain

lean_exe integration_checkpoint_harness where
  root := `TestPurelib.System.Checkpoint.Integration

lean_exe square_factor_observation_harness where
  root := `scripts.observations.SquareFactorObservation

lean_exe initial_isolation_harness where
  root := `scripts.observations.InitialIsolation

lean_exe accelerated_root_harness where
  root := `TestPurelib.Riemann.AcceleratedRootMain

lean_exe subdivision_checkpoint_harness where
  root :=
  `TestPurelib.RootIsolation.Checkpoint.Subdivision

lean_exe dyadic_checkpoint_harness where
  root := `TestPurelib.RootIsolation.Checkpoint.Dyadic

lean_exe algebraic_root_execution_harness where
  root :=
  `TestPurelib.Approximation.Gaussian.AlgebraicRootExecutionMain

lean_exe cubic_admission_harness where
  root := `TestPurelib.Approximation.Gaussian.CubicAdmissionMain

lean_exe multiplicity_admission_harness where
  root :=
  `TestPurelib.Approximation.Gaussian.MultiplicityAdmissionMain

lean_exe cubic_sheets_harness where
  root := `TestPurelib.Approximation.Gaussian.CubicSheetsMain

lean_exe quartic_admission_harness where
  root :=
  `TestPurelib.Approximation.Gaussian.QuarticAdmissionMain

lean_exe hyperelliptic_differential_harness where
  root :=
  `TestPurelib.Curves.Hyperelliptic.DifferentialReductionMain

lean_exe proposed_box_admission where
  root := `TestPurelib.RootIsolation.ProposedBoxAdmission

lean_exe operational_equivalence_harness where
  root :=
  `TestPurelib.Approximation.Gaussian.OperationalEquivalenceMain

lean_exe adaptive_prepared_banks_harness where
  root :=
  `TestPurelib.RootIsolation.SquareRoot.Preparation.Bank.AdaptiveRun

lean_exe canonical_period_preparation_harness where
  root :=
  `scripts.observations.CanonicalPeriodPreparation

lean_exe json_regression where
  root := `TestPurelib.Data.Json

lean_exe io_reference_regression where
  root := `TestPurelib.System.Reference

lean_exe polynomial_inverse_checkpoint_harness where
  root :=
  `TestPurelib.LinearAlgebra.PolynomialMatrix.Checkpoint

lean_exe project_query_replay_observation where
  root := `scripts.observations.ProjectQueryReplay

lean_exe normalized_cap_loop_harness where
  root :=
  `TestPurelib.Curves.Hyperelliptic.NormalizedCapLoop.ObservationMain

lean_exe spectral_flow_regression where
  root := `TestPurelib.LinearAlgebra.Matrix.HermitianAdmissionMain

lean_exe spectral_flow_index_regression where
  root := `TestPurelib.LinearAlgebra.SpectralFlow.Main

@[default_target]
lean_exe spectral_flow_branches_regression where
  root := `TestPurelib.LinearAlgebra.SpectralFlow.BranchesMain

@[default_target]
lean_exe sturm_cuts_regression where
  root := `TestPurelib.RootIsolation.SturmCuts

@[default_target]
lean_exe rational_dynamics_regression where
  root := `TestPurelib.Dynamics.Rational.Main

@[default_target]
lean_exe rational_primitive_regression where
  root := `TestPurelib.Polynomial.RationalPrimitiveDecision

@[default_target]
lean_exe riemann_periods_regression where
  root := `TestPurelib.Riemann.FastPeriodsMain

lean_exe laurent_extensions_regression where
  root := `TestPurelib.Polynomial.Laurent.ExtensionsMain

/-- Designated finite runtime checks, including the axiom policy's Fraction prerequisite. -/
private def runtimeRegressions : Array Lean.Name :=
  #[`fraction_regression, `decimal_regression, `unreserved_sharpness_regression, `real_sort_three_regression,
    `enclosure_observer_regression, `sphere_gauss_bonnet_regression, `turning_coordinate_cover_regression,
    `ccl_cursor_continuation_regression, `machine_simulation_regression, `observer_coverage_regression,
    `terminal_refinement_regression, `integration_replay_regression, `graph_strip_euler_regression,
    `implicit_sphere_shell_regression, `implicit_torus_mesh_regression, `implicit_paraboloid_triangle_regression,
    `implicit_height_trim_arc_regression, `spectral_flow_branches_regression, `rational_dynamics_regression,
    `rational_primitive_regression, `riemann_periods_regression, `sturm_cuts_regression]

/-- Render the declarative module owners and their default selection from the loaded package. -/
private def portableConfiguration (pkg : Package) : Toml.Table :=
  let defaults := pkg.defaultTargets.filter fun name =>
    (pkg.findLeanLib? name).isSome || (pkg.findLeanExe? name).isSome
  pkg.mkTomlConfig.insert `defaultTargets (toToml defaults)
    |>.insert `runtimeRegressions (toToml runtimeRegressions)

/-- Render the build metadata used by verification tools from the loaded package. -/
private def verificationConfigText (pkg : Package) : String :=
  let options := pkg.config.leanOptions.map fun ⟨name, value⟩ =>
    let pair : Toml.Table := (Toml.Table.empty.insert `name (toToml name))
      |>.insert `value (Toml.encodeLeanOptionValue value)
    Toml.Value.table .missing pair
  let table := (portableConfiguration pkg).filter fun key _ => key != `leanOptions && key != `builtinLint?
  let table := table.insert `builtinLint (toToml (pkg.config.builtinLint?.getD false))
  -- Option records allow a boolean option and its suboptions in one TOML document.
  s!"leanOptions = {Toml.ppInlineArray options}\n" ++ Toml.ppTable table

/-- Print the package's loaded build settings for standalone verification tools. -/
script verificationConfig do
  IO.print (verificationConfigText (← getRootPackage))
  return 0

open Lean (Json ToJson FromJson toJson fromJson?)

namespace PurelibBuild

/-- Bind the resolved file route and its actual binary contents. -/
private structure FileFingerprint where
  route : String
  sha256 : String
  deriving BEq, ToJson, FromJson

/-- A source report and the inputs used to select its module rows. -/
private structure SourceScan where
  report : FilePath
  modules : Json
  fingerprints : Std.HashMap String FileFingerprint

/-- Convert the portable target inventory to the source checker's data format. -/
private partial def inventoryValue : Toml.Value → Json
  | .string _ value => toJson value
  | .array _ values => .arr (values.map inventoryValue)
  | .table _ fields => Json.mkObj (fields.items.toList.map fun (key, value) => (key.toString, inventoryValue value))
  | value => toJson value.toString

/-- Export the source checker's inventory from the same loaded target declarations. -/
private def sourceConfiguration (pkg : Package) : Json :=
  let keys := #[`name, `lean_lib, `lean_exe, `defaultTargets, `runtimeRegressions]
  inventoryValue (.table .missing ((portableConfiguration pkg).filter (fun key _ => keys.contains key)))

/-- Export the four standard Lake package fields expected by the prepared axiom handoff. -/
private def axiomConfiguration (pkg : Package) : Json :=
  let keys := #[`name, `lean_lib, `lean_exe, `defaultTargets]
  inventoryValue (.table .missing ((portableConfiguration pkg).filter (fun key _ => keys.contains key)))

/-- Locate the authored Lean sources outside the explicitly excluded tool and cache directories. -/
private partial def authoredPaths (root directory : FilePath) : IO (Array String) := do
  -- Workspace tooling may mount these metadata directories only while a command is running.
  let ignored := #[".git", ".lake", ".elan", ".external", ".worktrees", ".agents", ".aws", ".codex",
    "scripts", "docs", ".github", "lakefile.lean"]
  let mut result := #[]
  for entry in ← directory.readDir do
    unless directory == root && ignored.contains entry.fileName do
      let kind := (← entry.path.symlinkMetadata).type
      if kind == .dir then
        result := result ++ (← authoredPaths root entry.path)
      else if entry.fileName.endsWith ".lean" && !(← entry.path.isDir) then
        result := result.push (relPathFrom root entry.path).toString
  return result

/-- Derive the script roots and the active-source census from the configured package. -/
private def sourcePaths (pkg : Package) : IO (Array String) := do
  let libraryRoots := pkg.leanLibs.flatMap fun lib =>
    lib.config.roots ++ lib.config.globs.filterMap (fun glob => match glob with
      | .one name => some name
      | _ => none)
  let executableRoots := pkg.leanExes.map (·.root.name)
  let scripts := (libraryRoots ++ executableRoots).filterMap fun name =>
    if (`scripts).isPrefixOf name then
      some (relPathFrom pkg.dir (Lean.modToFilePath pkg.dir name "lean")).toString
    else none
  let files ← authoredPaths pkg.dir pkg.dir
  let paths := (files ++ scripts).foldl (fun (paths : Std.HashSet String) path => paths.insert path) {}
  return paths.toArray.qsort (· < ·)

/-- Retain the status of glob directories, including namespace directories with no Lean files. -/
private def sourceGlobDirectories (pkg : Package) : IO (Array (String × Bool)) := do
  let names := pkg.leanLibs.flatMap fun lib =>
    lib.config.globs.filterMap fun glob => match glob with
      | .one _ => none
      | .submodules name | .andSubmodules name => some name
  names.mapM fun name => do
    let path := Lean.modToFilePath pkg.dir name ""
    return (name.toString, ← path.isDir)

/-- Parse the NUL-delimited digests in the exact path order supplied to the hash utility. -/
private def sha256Records (paths : Array String) (input : Option String := none) : IO (Array String) := do
  let result ← IO.Process.output {cmd := "/usr/bin/sha256sum", args := #["--zero", "--"] ++ paths} input
  unless result.exitCode == 0 do
    throw <| IO.userError s!"cannot fingerprint verification inputs: {result.stderr}"
  let rows := (result.stdout.splitOn "\x00").toArray
  unless rows.size == paths.size + 1 && rows.back? == some "" do
    throw <| IO.userError "invalid SHA-256 output length"
  (paths.zip (rows.extract 0 paths.size)).mapM fun (path, row) => do
    let digest := row.take 64 |>.toString
    unless digest.length == 64 && digest.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
        (row.drop 64).toString == "  " ++ path do
      throw <| IO.userError s!"invalid SHA-256 record for {path}"
    return digest

/-- Read the unchanged regular files of one batch and bind their resolved routes. -/
private def fingerprintBatch (files : Array FilePath) : IO (Array FileFingerprint) := do
  let actual ← files.mapM IO.FS.realPath
  let before ← actual.mapM FilePath.metadata
  unless before.all (·.type == .file) do
    throw <| IO.userError "expected a regular verification input"
  let routes := actual.map (·.toString)
  let digests ← sha256Records routes
  for ((file, real), stamp) in (files.zip actual).zip before do
    let after ← real.metadata
    unless after.type == .file && stamp.modified == after.modified && stamp.byteSize == after.byteSize &&
        stamp.numLinks == after.numLinks && (← IO.FS.realPath file) == real do
      throw <| IO.userError s!"verification input changed while fingerprinting: {file}"
  return routes.zipWith FileFingerprint.mk digests

/-- Bind resolved bytes in bounded batches, bypassing Lake's timestamp hash sidecars. -/
private def fileFingerprints (files : Array FilePath) : IO (Array FileFingerprint) := do
  if files.isEmpty then
    return #[]
  if files.size ≤ 128 then
    return ← fingerprintBatch files
  let mut tasks := #[]
  for start in [:files.size:128] do
    let batch := files.extract start (start + 128)
    tasks := tasks.push (← IO.asTask (fingerprintBatch batch))
  let mut bindings := #[]
  let mut fault? := none
  for task in tasks do
    match ← IO.wait task with
    | .ok batch => bindings := bindings ++ batch
    | .error fault => fault? := fault?.or (some fault)
  if let some fault := fault? then
    throw fault
  return bindings

/-- Bind one file for a receipt or a selected source row. -/
private def fileFingerprint (file : FilePath) : IO FileFingerprint := do
  let some fingerprint := (← fileFingerprints #[file])[0]?
    | throw <| IO.userError s!"missing verification fingerprint: {file}"
  return fingerprint

/-- Compact the complete binding record without reducing its content digest to a Lake trace hash. -/
private def inputDigest (value : Json) : IO String := do
  let some digest := (← sha256Records #["-"] (some value.compress))[0]?
    | throw <| IO.userError "missing verification input digest"
  return digest

/-- Load an unchanged, parseable evidence file. -/
private def readJson (file : FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile file))

/-- Write an output by rename while this job owns its destination. -/
private def writeAtomic (file : FilePath) (contents : String) : IO Unit := do
  createParentDirs file
  let temporary := file.addExtension "pending"
  IO.FS.writeFile temporary contents
  IO.FS.rename temporary file

/-- Preserve an unchanged request's file identity across compatible runs. -/
private def writeCurrent (file : FilePath) (contents : String) : IO Unit := do
  let current ← (IO.FS.readFile file).toBaseIO
  unless current.toOption == some contents do
    writeAtomic file contents

/-- Keep a digest of the actual output alongside the checking inputs. -/
private structure Pass where
  input : String
  output : FileFingerprint
  deriving ToJson, FromJson

/-- Reuse a pass only when both the expected inputs and the saved output still match. -/
private def currentPass (output : FilePath) (input : String) : IO Bool := do
  let attempt ← (do
    let receipt ← IO.ofExcept (fromJson? (α := Pass) (← readJson (output.addExtension "pass")))
    if receipt.input != input then
      return false
    return receipt.output == (← fileFingerprint output)).toBaseIO
  return attempt.toOption.getD false

/-- Publish a completed pass after the output and its checked inputs are ready. -/
private def publishPass (output : FilePath) (input : String) : IO Unit := do
  let receipt : Pass := ⟨input, ← fileFingerprint output⟩
  writeAtomic (output.addExtension "pass") (toJson receipt).compress

/-- Resolve the Babashka interpreter once for the package and bind its actual executable. -/
private def babashka : JobM FilePath := do
  let found ← captureProc {cmd := "sh", args := #["-c", "command -v bb"]}
  IO.FS.realPath ⟨found⟩

/-- Assemble a worker invocation under the checked native descendant supervisor. -/
private def workerCommand (pkg : Package) (seconds : Nat) (exe : FilePath) (args : Array String)
    (env : Array (String × Option String)) : JobM IO.Process.SpawnArgs := do
  let supervisor := (← getLeanSysroot) / "bin/purelib-supervise"
  let jobserverArgs ← match ← IO.getEnv "PURELIB_JOBSERVER_FIFO" with
    | some fifo => if fifo.isEmpty then pure #[] else pure #["--jobserver", fifo]
    | none => pure #[]
  let args := #["--timeout", toString seconds] ++ jobserverArgs ++ #["--", exe.toString] ++ args
  let env := env.push ("PURELIB_RELEASE_REQUEST", none) |>.push ("PURELIB_RELEASE_FRESH", none)
    |>.push ("PURELIB_JOBSERVER_FIFO", none)
  return {cmd := supervisor.toString, args, cwd := some pkg.dir, env}

/-- Run a finite worker under the checked native descendant supervisor. -/
private def worker (pkg : Package) (seconds : Nat) (exe : FilePath) (args : Array String)
    (env : Array (String × Option String) := #[]) : JobM Unit := do
  proc (← workerCommand pkg seconds exe args env) (quiet := true)

/-- Bind the actual native loader routes selected for an executable or shared library. -/
private def nativeRuntimeFiles (pkg : Package) (binary : FilePath)
    (env : Array (String × Option String)) : JobM (Array FilePath) := do
  let supervisor := (← getLeanSysroot) / "bin/purelib-supervise"
  let ldd : FilePath := "/usr/bin/ldd"
  let args := #["--timeout", "30", "--", ldd.toString, binary.toString]
  let env := env.push ("LC_ALL", some "C")
  let result ← IO.Process.output {cmd := supervisor.toString, args, cwd := some pkg.dir, env}
  let contents := result.stdout ++ result.stderr
  let static := contents.contains "statically linked" || contents.contains "not a dynamic executable"
  if contents.contains "not found" || (result.exitCode != 0 && !static) then
    error s!"cannot resolve native runtime of {binary}: {contents}"
  let dynamic := contents.splitOn "\n" |>.toArray.filterMap fun line => do
    let linked ← (line.splitOn " => ").getLast?
    let path ← (linked.splitOn " (0x").head?
    let path := path.trimAscii.toString
    if path.startsWith "/" then some (FilePath.mk path) else none
  unless static || !dynamic.isEmpty do
    error s!"no resolved native libraries for {binary}"
  let loaderConfig : Array FilePath := #["/etc/ld.so.cache", "/etc/ld.so.preload"]
  let optional ← loaderConfig.filterM (m := BaseIO) FilePath.pathExists
  return #[binary, ldd] ++ dynamic ++ optional

/-- Collect source input fingerprints once and retain them for scoped module checks. -/
private def sourceFingerprints (pkg : Package) (paths : Array String) :
    IO (Array (String × FileFingerprint)) := do
  let fingerprints ← fileFingerprints (paths.map fun file => pkg.dir / FilePath.mk file)
  return paths.zip fingerprints

/-- Discover the source census once for builds of the package and its verification targets. -/
package_facet verificationInventory pkg : Array String :=
  Job.async (sourcePaths pkg)

/-- Run package-wide surface checks and share the resulting source facts across module checks. -/
package_facet verificationSources pkg : SourceScan := do
  withRegisterJob "verificationSources" do
  let inventoryJob ← (pkg.facet `verificationInventory).fetch
  inventoryJob.mapM fun paths => do
    let defaultExecutables := pkg.defaultTargets.filter fun name => (pkg.findLeanExe? name).isSome
    unless defaultExecutables.size == runtimeRegressions.size &&
        defaultExecutables.all runtimeRegressions.contains do
      error "default executable targets must match the designated runtime regressions"
    let directory := pkg.lakeDir / "verification" / "sources"
    let inventory := directory / "inventory"
    let configFile := directory / "config.json"
    let manifest := directory / "sources.json"
    let config := (sourceConfiguration pkg).compress
    let runClojure := pkg.dir / "scripts/run-clojure.sh"
    let inputs : Array FilePath := #[
      "source/build_scan.clj", "source/census.clj", "source/scan.clj", "source/text.clj",
      "source/lex.clj", "source/facts.clj", "source/inventory.clj", "source/policy.clj",
      "source/namespace_prefixes.clj", "source/surfaces.clj", "file_input.clj", "unicode.clj",
      "validation.clj"]
    let scanTools := inputs.map ((pkg.dir / "scripts/clojure/src/purelib") / ·) |>.push runClojure
    let tools ← fileFingerprints scanTools
    let directories ← sourceGlobDirectories pkg
    let fingerprints ← sourceFingerprints pkg paths
    let key ← inputDigest <| toJson ("purelib-source-scan-v2", config, directories, tools, fingerprints)
    if ← currentPass manifest key then
      updateAction .reuse
    else
      updateAction .build
      if ← getNoBuild then
        error "source verification is missing or out of date"
      let startTime ← IO.monoMsNow
      try
        writeAtomic inventory (String.intercalate "\n" paths.toList ++ "\n")
        writeAtomic configFile config
        worker pkg 300 runClojure #["--cores", "16", "--heap-mib", "1024", "--",
          "-m", "purelib.source.build-scan",
          "--config", configFile.toString, "--inventory", inventory.toString, "--output", manifest.toString]
        unless paths == (← sourcePaths pkg) && directories == (← sourceGlobDirectories pkg) &&
            tools == (← fileFingerprints scanTools) && fingerprints == (← sourceFingerprints pkg paths) do
          error "package source inputs changed during verification"
        publishPass manifest key
      finally
        let elapsed := (← IO.monoMsNow) - startTime
        modify fun s => {s with buildTime := s.buildTime + elapsed}
    let report ← readJson manifest
    let modules ← IO.ofExcept (report.getObjVal? "modules")
    let fingerprints := fingerprints.foldl (fun rows (path, binding) => rows.insert path binding) {}
    return {report := manifest, modules, fingerprints}

/-- Select and enforce the source diagnostics for one requested module. -/
private def checkSource (mod : Module) (scan : SourceScan) : JobM Unit := do
  let row ← IO.ofExcept (scan.modules.getObjVal? mod.name.toString)
  let path := mod.relLeanFile.toString
  let declared ← IO.ofExcept (row.getObjValAs? String "path")
  unless path == declared && scan.fingerprints[path]? == some (← fileFingerprint mod.leanFile) do
    error s!"source input for {mod.name} changed during verification"
  let violations ← IO.ofExcept (row.getObjValAs? (Array String) "violations")
  unless violations.isEmpty do
    error (String.intercalate "\n" violations.toList)

/-- Apply project source rules to the module selected by Lake. -/
module_facet sourceVerification mod : Unit := do
  let scan ← (mod.pkg.facet `verificationSources).fetch
  scan.mapM (checkSource mod)

/--
Prepare the configured providers in load order before any project module asks for them.
Resolving each provider after its predecessor avoids redriving a cold shared dependency.
-/
package_facet verificationLintProviders pkg : Array Dynlib := do
  let mut providers := #[]
  for provider in pkg.dynlibs ++ pkg.plugins do
    providers := providers.push (← (← provider.fetchIn pkg).await)
  return Job.pure providers

/-- Bind the emitted parts that environment lint can load from this module. -/
private def lintFiles (arts : ModuleOutputArtifacts) : Array FilePath :=
  #[some arts.olean.path, arts.oleanServer?.map (·.path), arts.oleanPrivate?.map (·.path),
    some arts.ilean.path, arts.irSig?.map (·.path), arts.ir?.map (·.path)].filterMap id

/--
Bind the resolved artifacts and their workspace import closure.
Each module contributes its own file fingerprints once, even when it has many consumers.
-/
module_facet lintArtifactInputs mod : String := do
  let arts ← mod.irArts.fetch
  let imports ← (← mod.imports.fetch).await
  let imported ← imports.mapM fun imported => (imported.facet `lintArtifactInputs).fetch
  let importKeys := Job.collectArray imported
  (arts.zipWith Prod.mk importKeys).mapM fun (arts, dependencies) => do
    let bindings ← fileFingerprints ((lintFiles arts).push mod.leanFile)
    inputDigest <| toJson (mod.name.toString, dependencies, bindings)

/-- Compile the native numeric structure-projection linter plugin once per checked SDK. -/
target numericStructProjLinter pkg : Dynlib :=
  withRegisterJob "numericStructProjLinter" <| Job.async do
    let directory := pkg.lakeDir / "verification" / "lint" / "native"
    let moduleName := "NumericStructProj"
    let output := directory / s!"{moduleName}.so"
    let installer := pkg.dir / "scripts/linting/build-plugin.sh"
    let source := pkg.dir / "scripts/linting/NumericStructProj.lean"
    let sysroot ← getLeanSysroot
    let lean ← getLean
    let leanc ← getLeanc
    let cc ← getLeanCc
    let compiler ← if cc.toString.contains '/' then pure cc else do
      let resolved ← captureProc {cmd := "sh", args := #["-c", "command -v -- \"$1\"", "compiler", cc.toString]}
      pure ⟨resolved⟩
    let files := #[installer, source, lean, leanc, compiler]
    let bindings ← fileFingerprints files
    let ws ← getWorkspace
    let options ← #["LEAN_CC", "MACOSX_DEPLOYMENT_TARGET"].mapM (m := IO) fun name =>
      return (name, ← IO.getEnv name)
    let key ← inputDigest <| toJson ("purelib-numeric-struct-proj-plugin-v1", ws.lakeEnv.leanGithash, bindings, options)
    if ← currentPass output key then
      updateAction .reuse
    else
      updateAction .build
      if ← getNoBuild then
        error "the numericStructProj linter plugin is missing or out of date"
      let startTime ← IO.monoMsNow
      IO.FS.createDirAll directory
      let pending := directory / "pending-plugin.XXXXXXXX"
      let temporary ← captureProc {cmd := "/usr/bin/mktemp", args := #["-d", "--", pending.toString]}
      let temporary : FilePath := ⟨temporary⟩
      try
        let supervisor := sysroot / "bin/purelib-supervise"
        let args := #[installer.toString, supervisor.toString, lean.toString, leanc.toString, source.toString,
          temporary.toString, moduleName]
        let env := ws.augmentedEnvVars.push ("LEAN_SYSROOT", some sysroot.toString)
          |>.push ("LEAN_NUM_THREADS", some "1")
        worker pkg 300 "bash" args env
        unless bindings == (← fileFingerprints files) do
          error "numericStructProj plugin inputs changed while compiling"
        IO.FS.rename (temporary / s!"{moduleName}.so") output
        publishPass output key
      finally
        IO.FS.removeDirAll temporary
        let elapsed := (← IO.monoMsNow) - startTime
        modify fun s => {s with buildTime := s.buildTime + elapsed}
    addPureTrace key "numericStructProjLinter"
    return {path := output, name := moduleName, plugin := true}

/-- Compile the original interpreter-capable lint entrypoint once per checked native SDK. -/
package_facet lintWorker pkg : FilePath :=
  withRegisterJob "lintWorker" <| Job.async do
    let directory := pkg.lakeDir / "verification" / "lint" / "native"
    let output := directory / "worker"
    let installer := pkg.dir / "scripts/linting/build-worker.sh"
    let source := pkg.dir / "scripts/linting/BuiltinLint.lean"
    let sysroot ← getLeanSysroot
    let leanLib ← getLeanLibDir
    let lean ← getLean
    let leanc ← getLeanc
    let cc ← getLeanCc
    let compiler ← if cc.toString.contains '/' then pure cc else do
      let resolved ← captureProc {cmd := "sh", args := #["-c", "command -v -- \"$1\"", "compiler", cc.toString]}
      pure ⟨resolved⟩
    let libraries : Array FilePath := #["libLake.a", "libLean.a", "libInit.a", "libStd.a", "libleancpp.a", "libleanrt.a"]
    let libraries := libraries.map (leanLib / ·)
    let sharedLibs : Array FilePath := #["libLake_shared.so", "libleanshared.so", "libInit_shared.so"]
    let sharedLibs ← sharedLibs.map (leanLib / ·) |>.filterM (·.pathExists)
    let files := #[installer, source, lean, leanc, compiler] ++ libraries ++ sharedLibs
    let bindings ← fileFingerprints files
    let ws ← getWorkspace
    let options ← #["LEAN_CC", "MACOSX_DEPLOYMENT_TARGET"].mapM (m := IO) fun name =>
      return (name, ← IO.getEnv name)
    let key ← inputDigest <| toJson ("purelib-native-lint-worker-v2", ws.lakeEnv.leanGithash, bindings, options)
    if ← currentPass output key then
      updateAction .reuse
    else
      updateAction .build
      if ← getNoBuild then
        error "the native environment lint worker is missing or out of date"
      let startTime ← IO.monoMsNow
      IO.FS.createDirAll directory
      let pending := directory / "pending.XXXXXXXX"
      let temporary ← captureProc {cmd := "/usr/bin/mktemp", args := #["-d", "--", pending.toString]}
      let temporary : FilePath := ⟨temporary⟩
      try
        let supervisor := sysroot / "bin/purelib-supervise"
        let args := #[installer.toString, supervisor.toString, lean.toString, leanc.toString, source.toString,
          temporary.toString] ++ libraries.map (·.toString)
        let env := ws.augmentedEnvVars.push ("LEAN_SYSROOT", some sysroot.toString)
          |>.push ("LEAN_NUM_THREADS", some "1")
        worker pkg 300 "bash" args env
        unless bindings == (← fileFingerprints files) do
          error "native lint worker inputs changed while compiling"
        IO.FS.rename (temporary / "worker") output
        publishPass output key
      finally
        IO.FS.removeDirAll temporary
        let elapsed := (← IO.monoMsNow) - startTime
        modify fun s => {s with buildTime := s.buildTime + elapsed}
    return output

/-- Bind the lint launcher, SDK, ordered providers and effective linter configuration. -/
package_facet lintToolInputs pkg : String := do
  let providers ← (pkg.facet `verificationLintProviders).fetch
  let nativeWorker ← (pkg.facet `lintWorker).fetch
  providers.mapM fun providers => do
    let checker ← nativeWorker.await
    let ws ← getWorkspace
    let env := ws.augmentedEnvVars.filter fun (name, _) =>
      #["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_GITHASH", "LD_LIBRARY_PATH"].contains name
    let leanLib ← getLeanLibDir
    let runtime := (← leanLib.readDir).filterMap fun entry => do
      let name := entry.fileName
      guard <| name.endsWith ".so" &&
        #["libInit_shared", "libLake_shared", "libleanshared"].any (fun stem => name.startsWith stem)
      some entry.path
    let tools := #[pkg.dir / "lean-toolchain", pkg.dir / "lake-manifest.json"]
    let providers := providers.flatMap (fun provider => #[provider.path] ++ provider.deps.map (·.path))
    let runtime := runtime.qsort (fun a b => a.toString < b.toString)
    let native ← runtime.flatMapM (fun binary => nativeRuntimeFiles pkg binary ws.augmentedEnvVars)
    let checkerInputs ← nativeRuntimeFiles pkg checker ws.augmentedEnvVars
    let tools := (tools ++ providers ++ native ++ checkerInputs).toList.eraseDups.toArray
    let hashes ← fileFingerprints tools
    let options := pkg.config.leanOptions.map fun ⟨name, value⟩ => (name.toString, value.asCliFlagValue)
    let selected := (pkg.mkTomlConfig.filter fun k _ => k == `dynlibs || k == `plugins)
    inputDigest <| toJson ("purelib-environment-lint-v2", hashes, env, options, Toml.ppTable selected)

/-- Read the tightest cgroup v2 memory headroom (`memory.max` / `memory.high` minus `memory.current`)
in KiB across this process's cgroup hierarchy, if any finite limit is configured. -/
private def cgroupAvailableKiB : IO (Option Nat) := do
  let cgroup ← (IO.FS.readFile "/proc/self/cgroup").toBaseIO
  let some line := (cgroup.toOption.getD "").splitOn "\n" |>.find? (·.startsWith "0::")
    | return none
  let rel := (line.drop 3).trimAscii.toString
  let parts := (rel.splitOn "/").filter (!·.isEmpty)
  let mut best : Option Nat := none
  let mut cur : FilePath := "/sys/fs/cgroup"
  for part in parts do
    cur := cur / part
    let current? :=
      ((← (IO.FS.readFile (cur / "memory.current")).toBaseIO).toOption.map (·.trimAscii.toString)).bind String.toNat?
    if let some current := current? then
      for limitFile in #["memory.max", "memory.high"] do
        let limit? :=
          ((← (IO.FS.readFile (cur / limitFile)).toBaseIO).toOption.map (·.trimAscii.toString)).bind String.toNat?
        if let some limit := limit? then
          let headroomKiB := (limit - current) / 1024
          best := some (match best with | some b => min b headroomKiB | none => headroomKiB)
  return best

/-- Read available memory in KiB as the minimum of Linux `MemAvailable` and cgroup v2 headroom. -/
private def memAvailableKiB : IO (Option Nat) := do
  let available ← (IO.FS.readFile "/proc/meminfo").toBaseIO
  let line := (available.toOption.getD "").splitOn "\n" |>.find? (·.startsWith "MemAvailable:")
  let procKiB := line.bind fun line => (line.splitOn " ").findSome? String.toNat?
  let cgKiB ← cgroupAvailableKiB
  return match procKiB, cgKiB with
    | some p, some c => some (min p c)
    | some p, none => some p
    | none, some c => some c
    | none, none => none

/-- Size a Lake semaphore from available memory (reserving `gibPerWorker` GiB per worker) and
capped to one third of `LEAN_NUM_THREADS` so lint workers leave two thirds of build slots for
compilation. -/
private def memorySemaphore (gibPerWorker defaultLimit : Nat) : IO Std.Semaphore := do
  let kib ← memAvailableKiB
  let memLimit := (kib.map fun kib => max 1 (kib / (gibPerWorker * 1024 * 1024))).getD defaultLimit
  let cpuLimit := match (← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat? with
    | some n => max 1 (n / 3)
    | none => defaultLimit
  Std.Semaphore.new (max 1 (min memLimit cpuLimit))

/-- Share the memory- and CPU-bounded worker allowance across environment lint jobs. -/
package_facet lintWorkerPool _pkg : Std.Semaphore := Job.async do
  memorySemaphore 4 8

/-- Apply Lake's environment and persisted text checks to the exact build artifacts. -/
module_facet environmentVerification mod : FilePath := do
  withRegisterJob s!"{mod.name}:environmentVerification" do
  let tools ← (mod.pkg.facet `lintToolInputs).fetch
  let nativeWorker ← (mod.pkg.facet `lintWorker).fetch
  let pool ← (mod.pkg.facet `lintWorkerPool).fetch
  let inputs ← (mod.facet `lintArtifactInputs).fetch
  let ready := inputs.zipWith (fun keys (t, e, s) => (keys, t, e, s))
    (tools.zipWith (fun t (e, s) => (t, e, s)) (nativeWorker.zipWith Prod.mk pool))
  ready.bindM fun (keys, toolKey, executable, slots) => do
    let key ← inputDigest <| toJson (keys, toolKey)
    let base := mod.pkg.lakeDir / "verification" / "lint"
    let output := Lean.modToFilePath base mod.name "json"
    if ← currentPass output key then
      updateAction .reuse
      return Job.pure output
    else
      updateAction .build
      if ← getNoBuild then
        error s!"environment lint for {mod.name} is missing or out of date"
      let ws ← getWorkspace
      let sysroot ← getLeanSysroot
      let env := ws.augmentedEnvVars.push ("LEAN_SYSROOT", some sysroot.toString)
        |>.push ("LEAN_NUM_THREADS", some "1")
      -- Acquire the semaphore permit asynchronously so waiting lint jobs never pin Lake worker
      -- threads needed by `lean` compilation.
      let permit ← slots.acquire
      let gate : Job Unit := Job.ofTask (permit.result!.map (sync := true) fun _ => .ok () {})
      gate.mapM fun _ => do
        let startTime ← IO.monoMsNow
        let elapsed ← try
          worker mod.pkg 300 executable #[mod.name.toString, mod.setupFile.toString] env
          pure ((← IO.monoMsNow) - startTime)
        finally
          let elapsed := (← IO.monoMsNow) - startTime
          modify fun s => {s with buildTime := s.buildTime + elapsed}
          slots.release
        let fields := [("module", toJson mod.name.toString), ("input", toJson key), ("elapsed_ms", toJson elapsed)]
        let fields := if elapsed >= 30000 then fields ++ [("slow", toJson true)] else fields
        writeAtomic output <| (Json.mkObj fields).compress
        publishPass output key
        return output

/-- Publish a cached result after the selected check completes successfully. -/
private def checkMarker (output : FilePath) (kind : String) (key : String) (check : JobM Unit) : JobM FilePath := do
  if ← currentPass output key then
    updateAction .reuse
  else
    updateAction .build
    if ← getNoBuild then
      error s!"{kind} verification is missing or out of date: {output}"
    let startTime ← IO.monoMsNow
    try
      check
    finally
      let elapsed := (← IO.monoMsNow) - startTime
      modify fun s => {s with buildTime := s.buildTime + elapsed}
    writeAtomic output <| (Json.mkObj [("check", toJson kind), ("input", toJson key)]).compress
    publishPass output key
  return output

/-- The two prepared traversals, indexed by the actual consumer module. -/
private def projectionOwner (consumer : Lean.Name) : Option (Lean.Name × String) :=
  if consumer == `TestPurelib.Riemann.Prepared.SubdivisionProjections then
    some (`Purelib.Riemann.Branches.PreparedSheetContinuation, "subdivision")
  else if consumer == `TestPurelib.Riemann.Prepared.ModelProjections then
    some (`Purelib.Riemann.Integration.PreparedDirectDyadicRefinements.CenteredPaths, "centered")
  else
    none

/-- Check the consumer's emitted C and the owner's original stored-data traversal. -/
module_facet preparedProjectionVerification mod : Option FilePath := do
  let some (ownerName, mode) := projectionOwner mod.name | return Job.pure none
  withRegisterJob s!"{mod.name}:preparedProjectionVerification" do
  let some owner := mod.pkg.findTargetModule? ownerName | error s!"missing projection owner {ownerName}"
  let ownerC ← owner.c.fetch
  let ownerObject ← owner.coExport.fetch
  let consumer ← mod.c.fetch
  consumer.mapM fun consumerC => do
    let c ← ownerC.await
    let object ← ownerObject.await
    let bb ← babashka
    let tooling := mod.pkg.dir / "scripts/clojure/src/purelib"
    let paths := #[c, object, consumerC, bb, tooling / "verification/projection_c.clj",
      tooling / "validation.clj", tooling / "file_input.clj"]
    let fingerprints ← fileFingerprints paths
    let key ← inputDigest <| toJson ("purelib-prepared-traversal-v2", mode, fingerprints)
    let receipt := mod.pkg.lakeDir / "verification" / "projections" / s!"{mode}.json"
    some <$> checkMarker receipt "prepared projection" key do
      worker mod.pkg 120 bb #["--classpath", "scripts/clojure/src", "-m", "purelib.verification.projection-c",
        mode, c.toString, object.toString, consumerC.toString]
      unless fingerprints == (← fileFingerprints paths) do
        error s!"inputs changed while checking the {mode} prepared projection"

/-- The argument vectors of each designated regression, each run under its own watchdog. -/
private def regressionModes (name : Lean.Name) : Array (Array String) :=
  if name == `real_sort_three_regression then
    #[#[], #["period-three"], #["period-three-four"], #["period-three-families"],
      #["period-three-extensions"], #["period-three-chaos"]]
  else if name == `riemann_periods_regression then
    #[#["obstructions"], #["quartic"], #["quintic"], #["sextic"], #["septic"]]
  else if name == `implicit_sphere_shell_regression then
    #[#["--shell"], #["--overlay-euler"]]
  else #[#[]]

/-- The effective regression environment and its cache identity. -/
private structure RegressionEnvironment where
  overrides : Array (String × Option String)
  digest : String

/-- Bind an allowlisted environment passed to all regressions while keeping launcher state in the supervisor. -/
package_facet regressionEnvironment pkg : RegressionEnvironment := Job.async do
  let allowed : Array String := #["PATH", "HOME", "TMPDIR", "LC_ALL", "LANG", "TZ",
    "MIMALLOC_EAGER_COMMIT", "MIMALLOC_ARENA_EAGER_COMMIT"]
  let inherited ← IO.Process.output {cmd := "/usr/bin/env", args := #["-0"], cwd := some pkg.dir}
  unless inherited.exitCode == 0 do
    error "cannot observe the native regression environment"
  let mut overrides : Array (String × Option String) := #[]
  let mut rows : Array String := #[]
  for entry in inherited.stdout.splitOn "\x00" do
    if !entry.isEmpty then
      match entry.splitOn "=" with
      | name :: _ =>
        if allowed.contains name then
          rows := rows.push entry
        else
          overrides := overrides.push (name, none)
      | [] => pure ()
  overrides := overrides.push ("LEAN_NUM_THREADS", some "1")
  rows := (rows.push "LEAN_NUM_THREADS=1").qsort (· < ·)
  return ⟨overrides, ← inputDigest (toJson rows)⟩

/-- The current marker and its original runtime input binding. -/
private structure RegressionEvidence where
  marker : FilePath
  binding : String
  runtimeFiles : Array FilePath

/-- Run a regression on the executable linked from Lake's own executable library view. -/
library_facet runtimeVerification lib : RegressionEvidence := do
  withRegisterJob s!"{lib.name}:runtimeVerification" do
  let pkg := lib.pkg
  let name := lib.name
  let some exe := pkg.findLeanExe? name | error s!"missing regression executable {name}"
  let executable ← exe.exe.fetch
  let environment ← (pkg.facet `regressionEnvironment).fetch
  executable.mapM fun binary => do
    let ws ← getWorkspace
    let environment ← environment.await
    let env := environment.overrides
    let files ← nativeRuntimeFiles pkg binary env
    let inputs ← fileFingerprints files
    let modes := regressionModes name
    let binding :=
      if modes == #[#[]] then
        toJson ("purelib-runtime-regression-v2", inputs, ws.lakeEnv.leanGithash, environment.digest)
      else
        toJson ("purelib-runtime-regression-v3", inputs, ws.lakeEnv.leanGithash, environment.digest, modes)
    let key ← inputDigest binding
    let output := pkg.lakeDir / "verification" / "regressions" / s!"{name}.json"
    let marker ← checkMarker output "native regression" key do
      if modes.size ≤ 1 then
        for args in modes do
          worker pkg 300 binary args env
      else
        let mut tasks : Array (Array String × Task (Except IO.Error IO.Process.Output)) := #[]
        for args in modes do
          let spawn ← workerCommand pkg 300 binary args env
          tasks := tasks.push (args, ← IO.asTask (prio := .dedicated) (IO.Process.output spawn))
        let mut fault? : Option String := none
        for (args, task) in tasks do
          match ← IO.wait task with
          | .ok out =>
            if out.exitCode != 0 then
              let label := if args.isEmpty then "default" else " ".intercalate args.toList
              let detail := (out.stdout ++ out.stderr).trimAscii.toString
              let msg := s!"regression mode '{label}' failed (exit {out.exitCode}) for {name}:\n{detail}"
              fault? := fault?.or (some msg)
          | .error err =>
            let label := if args.isEmpty then "default" else " ".intercalate args.toList
            fault? := fault?.or (some s!"regression mode '{label}' failed for {name}: {err}")
        if let some msg := fault? then
          error msg
      unless files == (← nativeRuntimeFiles pkg binary env) && inputs == (← fileFingerprints files) do
        error s!"regression runtime changed while running: {name}"
    return ⟨marker, binding.compress, files⟩

/-- Fetch the shared runtime evidence for the exact configured executable. -/
private def runtimeRegressionEvidence (pkg : Package) (name : Lean.Name) : FetchM (Job RegressionEvidence) := do
  let some exe := pkg.findLeanExe? name | error s!"missing regression executable {name}"
  (exe.toLeanLib.facet `runtimeVerification).fetch

/-- Fetch the shared runtime marker for a configured executable. -/
private def runtimeRegression (pkg : Package) (name : Lean.Name) : FetchM (Job FilePath) := do
  (← runtimeRegressionEvidence pkg name).mapM (pure ·.marker)

/-- Retain the Fraction runtime prerequisite for all axiom policy scopes. -/
package_facet fractionRuntime pkg : FilePath :=
  runtimeRegression pkg `fraction_regression

/-- Require all designated runtime results for a full build. -/
target verifyRegressions pkg : Array FilePath := do
  let fraction ← (pkg.facet `fractionRuntime).fetch
  let other ← (runtimeRegressions.filter (· != `fraction_regression)).mapM (runtimeRegression pkg)
  return Job.collectArray (other.push fraction)

/-- Interpret the admitted means of locating a source in Lake's loaded package. -/
private def sourceModule (pkg : Package) (path : String) : FetchM Module := do
  let name := (path.dropEnd 5).toString.replace "/" "." |>.toName
  let some mod := pkg.findTargetModule? name
    | error s!"no configured Lake module owns {path}"
  unless mod.relLeanFile.toString == path do
    error s!"Lake resolves {name} to {mod.relLeanFile}, expected {path}"
  return mod

/-- Select every authored module, including each configured script owner. -/
package_facet verificationModules pkg : Array Module := do
  let paths ← (← (pkg.facet `verificationInventory).fetch).await
  Job.pure <$> paths.mapM (sourceModule pkg)

/-- Fetch all emitted parts for the selected module scope. -/
private def emittedModules (modules : Array Module) : FetchM (Job (Array ModuleOutputArtifacts)) :=
  Job.collectArray <$> modules.mapM (fun mod => mod.irArts.fetch)

/-- Fetch elaboration artifacts (`.olean`, `.olean.server`, `.olean.private`) for the selected scope. -/
private def elaboratedModules (modules : Array Module) : FetchM (Job Unit) := do
  let jobs ← modules.mapM (fun (mod : Module) => mod.elabArts.fetch)
  return (Job.collectArray jobs).map fun _ => ()

/-- Retain the configured executable and script owners which need isolated axiom environments. -/
private def axiomIsolates (pkg : Package) : Array Lean.Name :=
  let scripts := pkg.leanLibs.flatMap fun lib =>
    lib.config.roots.filter (fun name => (`scripts).isPrefixOf name)
  scripts ++ pkg.leanExes.map (·.root.name)

/-- Read the checked Lake wrapper's total CPU budget for verification workers. -/
private def verificationThreads : IO Nat := do
  let total := (← IO.getEnv "PURELIB_TOTAL_CORES").bind String.toNat?
  let fallback := (← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?
  return max 1 (total.orElse (fun _ => fallback) |>.getD 64)

/-- Add the checked SDK and exact Lake search paths to an artifact worker's environment. -/
private def artifactEnvironment : JobM (Array (String × Option String)) := do
  let ws ← getWorkspace
  let sysroot ← getLeanSysroot
  let threads ← verificationThreads
  return ws.augmentedEnvVars.push ("LEAN_SYSROOT", some sysroot.toString)
    |>.push ("LEAN_NUM_THREADS", some (toString threads))
    |>.push ("PURELIB_RELEASE_REQUEST", none)
    |>.push ("PURELIB_RELEASE_FRESH", none)
    |>.push ("PURELIB_NATIVE_BUILD", none)
    |>.push ("PURELIB_COMPILER_THREADS", none)

/-- A newline manifest of module names in the selected Lake scope. -/
private def moduleNames (modules : Array Module) : String :=
  arrayToLines modules (·.name.toString) ++ "\n"

/-- Pair each reader route with the artifact promised by the completed job. -/
private abbrev AxiomPartRoutes := Array (String × Option (FilePath × FilePath))

/-- Pair search-visible paths with the job's artifact paths, including cached outputs. -/
private def moduleAxiomParts (mod : Module) (arts : ModuleOutputArtifacts) : AxiomPartRoutes :=
  #[("olean", some (mod.oleanFile, arts.olean.path)),
    ("server", arts.oleanServer?.map fun art => (mod.oleanServerFile, art.path)),
    ("private", arts.oleanPrivate?.map fun art => (mod.oleanPrivateFile, art.path)),
    ("ir-sig", arts.irSig?.map fun art => (mod.irSigFile, art.path)),
    ("ir", arts.ir?.map fun art => (mod.irFile, art.path)),
    ("ilean", some (mod.ileanFile, arts.ilean.path)),
    ("c", arts.c?.map fun art => (mod.cFile, art.path))]

/-- Pin the artifact parts from the checked SDK for policy support outside the project. -/
private def sdkAxiomParts (leanLib : FilePath) (moduleName : Lean.Name) : IO AxiomPartRoutes := do
  let bind (ext : String) := do
    let path := Lean.modToFilePath leanLib moduleName ext
    return if ← path.pathExists then some (path, path) else none
  return #[("olean", ← bind "olean"), ("server", ← bind "olean.server"),
    ("private", ← bind "olean.private"), ("ir-sig", ← bind "ir.sig"), ("ir", ← bind "ir"),
    ("ilean", none), ("c", none)]

/-- Carry an exact routed file hash without exporting its contents. -/
private def auditPin (visible : FilePath) (binding : FileFingerprint) : Json :=
  Json.mkObj [("path", toJson visible.toString), ("sha256", toJson binding.sha256)]

/-- Bind all selected project and SDK parts to their original job outputs. -/
private def auditPartPins (modules : Array Module) (artifacts : Array ModuleOutputArtifacts)
    (sdk : Array String) (leanLib : FilePath) : IO Json := do
  unless modules.size == artifacts.size do
    throw <| IO.userError "axiom module jobs did not return their exact requested parts"
  let project := (modules.zip artifacts).map fun (mod, arts) =>
    (mod.name.toString, some mod.relLeanFile.toString, moduleAxiomParts mod arts)
  let external ← sdk.mapM fun name => do
    return (name, none, ← sdkAxiomParts leanLib name.toName)
  let rows := project ++ external
  let paths := rows.flatMap fun (_, _, parts) => parts.filterMap fun (_, route) => route.map Prod.snd
  let bindings ← fileFingerprints paths
  let fingerprints := (paths.zip bindings).foldl (fun (acc : Std.HashMap FilePath FileFingerprint) (path, binding) =>
    acc.insert path binding) {}
  let pins ← rows.mapM fun (name, source, parts) => do
    let parts ← parts.mapM fun (role, route) => do
      if let some (visible, actual) := route then
        let some binding := fingerprints[actual]? | throw <| IO.userError s!"missing axiom artifact: {actual}"
        return (role, auditPin visible binding)
      return (role, Json.null)
    return (name, Json.mkObj [("source", toJson source), ("parts", Json.mkObj parts.toList)])
  return Json.mkObj pins.toList

/-- Bind each configured target and root to the visible bytes from its completed executable job. -/
private def axiomExecutablePins (executables : Array (LeanExe × FilePath)) : IO Json := do
  let paths := executables.flatMap fun (exe, output) =>
    if exe.file == output then #[output] else #[exe.file, output]
  let fingerprints ← fileFingerprints paths
  let bindings := (paths.zip fingerprints).foldl
    (fun (acc : Std.HashMap FilePath FileFingerprint) (path, binding) => acc.insert path binding) {}
  let rows ← executables.mapM fun (exe, output) => do
    let some visible := bindings[exe.file]? | throw <| IO.userError s!"missing executable pin: {exe.name}"
    let some actual := bindings[output]? | throw <| IO.userError s!"missing executable job output: {exe.name}"
    unless visible.sha256 == actual.sha256 do
      throw <| IO.userError s!"configured executable differs from its job output: {exe.name}"
    return (exe.name.toString, Json.mkObj [
      ("root", toJson exe.root.name.toString), ("path", toJson exe.file.toString),
      ("route", toJson visible.route), ("sha256", toJson actual.sha256)])
  return Json.mkObj rows.toList

/-- Resolve every progress promise not yet settled with `result`. -/
private def finishPromises (promises : Std.HashMap String (IO.Promise (JobResult Unit)))
    (resolved : Std.HashSet String) (result : JobResult Unit) : BaseIO Unit := do
  for (id, promise) in promises do
    if !resolved.contains id then
      promise.resolve result

/-- Cancel all progress promises if `upstream` fails before the controller finishes them. -/
private def cancelOnFailure (upstream : Job α)
    (promises : Std.HashMap String (IO.Promise (JobResult Unit))) : BaseIO Unit := do
  let _ ← BaseIO.mapTask (fun res => do
    match res with
    | .ok .. => pure ()
    | .error .. => finishPromises promises {} (.error 0 {canceled := true})) upstream.task
  pure ()

/-- Register zero-thread-blocking Lake jobs driven by a single controller's `IO.Promise` map. -/
private def registerProgressJobs (prereq : Job α) (items : Array (String × String)) :
    FetchM (Std.HashMap String (IO.Promise (JobResult Unit)) × Job (Array Unit)) := do
  let mut promises : Std.HashMap String (IO.Promise (JobResult Unit)) := {}
  let mut jobs : Array (Job Unit) := #[]
  for (id, caption) in items do
    let promise ← IO.Promise.new
    promises := promises.insert id promise
    let job ← registerJob caption <| Job.ofTask <| promise.resultD (.error 0 {canceled := true})
    jobs := jobs.push job
  cancelOnFailure prereq promises
  return (promises, Job.collectArray jobs)

/-- Run one controller subprocess, resolving per-item promises as `@@PROGRESS` JSON lines arrive. -/
private def runWithProgress (cfg : IO.Process.SpawnArgs)
    (promises : Std.HashMap String (IO.Promise (JobResult Unit))) : JobM Unit := do
  let outcome : Except String (UInt32 × String × String) ← (do
    let mut resolved : Std.HashSet String := {}
    try
      let child ← IO.Process.spawn {cfg with stdin := .null, stdout := .piped, stderr := .piped}
      let stderrTask ← IO.asTask child.stderr.readToEnd
      let mut stdoutLines : Array String := #[]
      while true do
        let line ← child.stdout.getLine
        if line.isEmpty then break
        let trimmed := line.trimAsciiEnd.toString
        if trimmed.startsWith "@@PROGRESS " then
          let payload := (trimmed.drop 11).toString
          if let .ok json := Json.parse payload then
            if let .ok id := json.getObjValAs? String "id" then
              let ok := (json.getObjValAs? Bool "ok").toOption.getD false
              let reused := (json.getObjValAs? Bool "reused").toOption.getD false
              let buildTime := (json.getObjValAs? Nat "elapsedMs").toOption.getD 0
              let msg := (json.getObjValAs? String "message").toOption.getD s!"{id} failed"
              if let some promise := promises[id]? then
                if !resolved.contains id then
                  resolved := resolved.insert id
                  let res : JobResult Unit :=
                    if ok then .ok () {action := if reused then .reuse else .build, buildTime}
                    else .error 0 {log := Log.empty.push (.error msg), action := .build, buildTime}
                  promise.resolve res
        else if !trimmed.isEmpty then
          stdoutLines := stdoutLines.push trimmed
      let exitCode ← child.wait
      let stderrText ← match ← IO.wait stderrTask with
        | .ok text => pure text
        | .error err => pure err.toString
      let stdoutText := String.intercalate "\n" stdoutLines.toList
      if exitCode == 0 then
        finishPromises promises resolved (.ok () {action := .reuse})
      else
        finishPromises promises resolved (.error 0 {canceled := true})
      return .ok (exitCode, stdoutText, stderrText)
    catch err =>
      finishPromises promises resolved (.error 0 {canceled := true})
      return .error err.toString : IO _)
  match outcome with
  | .error msg => error msg
  | .ok (exitCode, stdoutText, stderrText) =>
    if exitCode == 0 then
      unless stdoutText.isEmpty do
        logVerbose s!"stdout:\n{stdoutText}"
      unless stderrText.isEmpty do
        logVerbose s!"stderr:\n{stderrText}"
    else
      unless stdoutText.isEmpty do
        logInfo s!"stdout:\n{stdoutText}"
      unless stderrText.isEmpty do
        logInfo s!"stderr:\n{stderrText}"
      error s!"external command '{cfg.cmd}' exited with code {exitCode}"

/-- Pass the full configured work to the same checker as the standalone audit. -/
private def checkPreparedAxioms (pkg : Package) (modules pinned : Array Module)
    (artifacts : Array ModuleOutputArtifacts) (canonical support sdk : Array String) (sources : SourceScan)
    (fraction : RegressionEvidence) (executables : Array (LeanExe × FilePath))
    (directory leanLib : FilePath)
    (promises : Option (Std.HashMap String (IO.Promise (JobResult Unit))) := none)
    (progressSteps : Nat := 0) : JobM FilePath := do
  let noBuild ← getNoBuild
  let root ← IO.FS.realPath pkg.dir
  let ws ← getWorkspace
  let sysroot ← getLeanSysroot
  let search := ws.augmentedLeanPath.toArray.push (sysroot / "lib/lean")
  let request := directory / "prepared.json"
  let output := directory / "result.json"
  let fractionPass := fraction.marker.addExtension "pass"
  let fractionReceipt := Json.mkObj [
    ("marker", auditPin fraction.marker (← fileFingerprint fraction.marker)),
    ("pass", auditPin fractionPass (← fileFingerprint fractionPass)),
    ("binding", toJson fraction.binding), ("runtime_paths", toJson (fraction.runtimeFiles.map (·.toString)))]
  let handoff := Json.mkObj [
    ("schema", toJson "purelib-lake-prepared-axiom-inputs-v4"),
    ("package_root", toJson root.toString), ("configuration", axiomConfiguration pkg),
    ("lakefile_sha256", toJson (← fileFingerprint (root / "lakefile.lean")).sha256),
    ("source_manifest", auditPin sources.report (← fileFingerprint sources.report)),
    ("fraction_receipt", fractionReceipt), ("executable_pins", ← axiomExecutablePins executables),
    ("modules", toJson (modules.map (·.name.toString))),
    ("canonical", toJson canonical), ("support", toJson support),
    ("module_pins", ← auditPartPins pinned artifacts sdk leanLib),
    ("sysroot", toJson sysroot.toString), ("search", toJson (search.map (·.toString))), ("reuse_only", toJson noBuild)]
  writeCurrent request handoff.compress
  let digest := (← fileFingerprint request).sha256
  let env ← artifactEnvironment
  let args := #["--lake-prepared", request.toString, digest]
  let args := if progressSteps > 0 then args ++ #["--progress", toString progressSteps] else args
  let cfg : IO.Process.SpawnArgs := {cmd := (root / "scripts/check-axioms.sh").toString, cwd := some root, env, args}
  match promises with
  | some ps => runWithProgress cfg ps
  | none => proc cfg (quiet := true)
  unless ← output.pathExists do
    error s!"combined axiom audit did not publish verified receipt: {output}"
  return output

/-- Run a full private-artifact axiom audit (prepared execution coverage for full `verifyAxioms`,
    or multi-threaded worker controller for scoped requests). -/
private def axiomAudit (pkg : Package) (modules : Array Module) (label : String)
    (requireExecution : Bool := false) : FetchM (Job FilePath) := do
  let policy ← readJson (pkg.dir / "scripts/clojure/src/purelib/artifacts/policy.json")
  let canonical ← IO.ofExcept (policy.getObjValAs? (Array String) "canonical")
  let support ← IO.ofExcept (policy.getObjValAs? (Array String) "support")
  let regression ← IO.ofExcept (policy.getObjValAs? String "regression_module")
  let some regression := pkg.findTargetModule? regression.toName
    | error "missing axiom-policy regression module"
  let modules := if modules.any (·.name == regression.name) then modules else modules.push regression
  let canonicalModules ← canonical.mapM fun name => do
    let some mod := pkg.findTargetModule? name.toName
      | error s!"missing axiom-policy module {name}"
    pure mod
  let leanLib ← getLeanLibDir
  let supportModules ← support.filterMapM fun name => do
    if let some mod := pkg.findTargetModule? name.toName then
      return some mod
    unless ← (Lean.modToFilePath leanLib name.toName "olean").pathExists do
      error s!"missing axiom-policy support module {name}"
    return none
  let mut seen : Lean.NameSet := {}
  let mut pinned := #[]
  for mod in modules ++ canonicalModules ++ supportModules do
    unless seen.contains mod.name do
      seen := seen.insert mod.name
      pinned := pinned.push mod
  let sdk := support.filter fun name => !seen.contains name.toName
  let prerequisites ← emittedModules pinned
  let scan ← (pkg.facet `verificationSources).fetch
  let directory := pkg.lakeDir / "verification" / "axioms" / label
  if requireExecution then
    let fraction ← runtimeRegressionEvidence pkg `fraction_regression
    let some exe := pkg.findLeanExe? `integration_replay_regression
      | error "missing integration replay executable"
    unless exe.root.name == `TestPurelib.Integration.Replay.Runtime do
      error "integration replay executable has an unexpected root"
    let jobs ← pkg.leanExes.mapM fun configured => do
      let job ← configured.exe.fetch
      return job.map fun path => (configured, path)
    let executables := Job.collectArray jobs
    let ready := Job.mixArray #[prerequisites.toOpaque, scan.toOpaque, fraction.toOpaque, executables.toOpaque]
    let progressSteps := if label == "full" || modules.size > 256 then 16 else 1
    let prefixLabel := if label == "full" then "axioms" else s!"axioms:{label}"
    let items := (Array.range progressSteps).map fun i =>
      let itemLabel := if progressSteps == 1 then prefixLabel else s!"{prefixLabel}:{i + 1}/{progressSteps}"
      (toString (i + 1), itemLabel)
    let (promises, progressJobs) ← registerProgressJobs ready items
    let controller ← ready.mapM fun _ => do
      checkPreparedAxioms pkg modules pinned (← prerequisites.await) canonical support sdk (← scan.await)
        (← fraction.await) (← executables.await) directory leanLib (some promises) progressSteps
    cancelOnFailure controller promises
    return ← controller.mapM fun file => do
      discard progressJobs.await
      return file
  let fraction ← (pkg.facet `fractionRuntime).fetch
  let request := directory / "modules"
  let isolates := directory / "isolates"
  let output := directory / "result.json"
  let noBuild ← getNoBuild
  let ready := Job.mixArray #[prerequisites.toOpaque, scan.toOpaque, fraction.toOpaque]
  let progressSteps := if label == "full" || modules.size > 256 then 16 else 1
  let prefixLabel := if label == "full" then "axioms" else s!"axioms:{label}"
  let items := (Array.range progressSteps).map fun i =>
    let itemLabel := if progressSteps == 1 then prefixLabel else s!"{prefixLabel}:{i + 1}/{progressSteps}"
    (toString (i + 1), itemLabel)
  let (promises, progressJobs) ← registerProgressJobs ready items
  let controller ← ready.mapM fun _ => do
    let sources ← scan.await
    discard fraction.await
    writeCurrent request (moduleNames modules)
    writeCurrent isolates (arrayToLines (axiomIsolates pkg) toString ++ "\n")
    let bb ← babashka
    let sysroot ← getLeanSysroot
    let args := #[
      "--classpath", "scripts/bb:scripts/clojure/src", "-m", "purelib.build.axioms",
      "--supervisor", (sysroot / "bin/purelib-supervise").toString,
      "--source-scan", sources.report.toString, "--output", output.toString,
      "--build-dir", pkg.buildDir.toString, "--canonical",
      "--manifest", request.toString, "--isolate", isolates.toString]
    let args := if noBuild then args.push "--reuse-only" else args
    let args := if progressSteps > 0 then args ++ #["--progress", toString progressSteps] else args
    let env ← artifactEnvironment
    runWithProgress {cmd := bb.toString, cwd := some pkg.dir, env, args} promises
    return output
  cancelOnFailure controller promises
  controller.mapM fun file => do
    discard progressJobs.await
    return file

/-- Audit the complete configured project scope and the canonical policy roots. -/
target verifyAxioms pkg : FilePath := do
  let modules ← (← (pkg.facet `verificationModules).fetch).await
  axiomAudit pkg modules "full" (requireExecution := true)

/-- Count live child processes spawned by this Lake process via Linux procfs. -/
private def countLiveChildren : IO Nat := do
  let mut total := 0
  if let .ok entries ← (System.FilePath.readDir "/proc/self/task").toBaseIO then
    for entry in entries do
      if let .ok text ← (IO.FS.readFile (entry.path / "children")).toBaseIO then
        for tok in text.splitOn " " do
          if !tok.trimAscii.isEmpty then
            total := total + 1
  return total

/-- Shared abort/completion state for root-agnostic pipelined modular verification waves. -/
private structure ModularPipelineState where
  failed : Bool := false
  allDone : Bool := false
  activeChild : Option (IO.Process.Child ⟨.null, .null, .null⟩) := none

/-- Check whether an elaborated artifact's `.olean` or `.olean.private` was written at or after `since`. -/
private def artifactFreshSince (arts : ModuleOutputArtifacts) (since : IO.FS.SystemTime) : IO Bool := do
  let check (p : FilePath) : IO Bool := do
    if let .ok md ← p.metadata.toBaseIO then
      return md.modified.sec > since.sec || (md.modified.sec == since.sec && md.modified.nsec >= since.nsec)
    return false
  if ← check arts.olean.path then
    return true
  if let some priv := arts.oleanPrivate? then
    return ← check priv.path
  return false

/-- Spawn a background completion-driven watcher that runs `--no-graph` modular pre-check waves
    whenever enough freshly elaborated modules have completed and compilation has entered the tail
    (leaving idle cores available). Completely root-agnostic: polls `IO.hasFinished` without adding
    any per-module task callbacks, and every completed module's transitive imports have already
    finished elaboration in Lake's DAG. -/
private def startModularPipeline (pkg : Package) (directory : FilePath) (startStamp : IO.FS.SystemTime)
    (elabJobs : Array (Module × Job ModuleOutputArtifacts)) (prerequisites : Job Unit) :
    FetchM (Task (Except IO.Error Unit)) := do
  let threads ← verificationThreads
  let compilerThreads := max 1 (((← IO.getEnv "PURELIB_COMPILER_THREADS").bind String.toNat?).getD 1)
  let ws ← getWorkspace
  let sysroot ← getLeanSysroot
  let roots := ws.augmentedLeanPath ++ [← getLeanLibDir]
  let searches := roots.toArray.flatMap (fun path => #["--search-dir", path.toString])
  let baseEnv := ws.augmentedEnvVars.push ("LEAN_SYSROOT", some sysroot.toString)
    |>.push ("PURELIB_RELEASE_REQUEST", none)
    |>.push ("PURELIB_RELEASE_FRESH", none)
    |>.push ("PURELIB_NATIVE_BUILD", none)
    |>.push ("PURELIB_COMPILER_THREADS", none)
  let state ← Std.Mutex.new ({} : ModularPipelineState)
  let _ ← BaseIO.mapTask (fun res => do
    let killChild ← state.atomically do
      let s ← get
      match res with
      | .ok .. =>
        set { s with allDone := true }
        return none
      | .error .. =>
        set { s with failed := true, activeChild := none }
        return s.activeChild
    if let some child := killChild then
      discard <| child.kill.toBaseIO) prerequisites.task
  let minFreshBatch := 512
  let minFreeCores := max 16 (min 24 (threads / 3))
  let busyThreshold := (threads * 60) / 100
  let maxWaveJobs := max 16 ((threads * 85) / 100)
  let hasJobserver := (← IO.getEnv "PURELIB_JOBSERVER_FIFO").isSome
  IO.asTask (prio := .dedicated) do
    let mut pending : Array (Module × Job ModuleOutputArtifacts) := elabJobs
    let mut completed : Array Lean.Name := Array.mkEmpty elabJobs.size
    let mut freshCount : Nat := 0
    let mut lastWaveFresh : Nat := 0
    let mut lowPolls : Nat := 0
    let mut waveIdx : Nat := 0
    while true do
      let snap ← state.atomically get
      if snap.failed || snap.allDone then
        break
      let mut nextPending : Array (Module × Job ModuleOutputArtifacts) := Array.mkEmpty pending.size
      let mut sawError := false
      for pair in pending do
        let (mod, job) := pair
        if ← IO.hasFinished job.task then
          match job.task.get with
          | .ok arts st =>
            completed := completed.push mod.name
            if st.action == .build || (← artifactFreshSince arts startStamp) then
              freshCount := freshCount + 1
          | .error _ _ =>
            sawError := true
        else
          nextPending := nextPending.push pair
      pending := nextPending
      if sawError || pending.isEmpty then
        break
      let freshNew := freshCount - lastWaveFresh
      if freshNew >= minFreshBatch then
        let live ← countLiveChildren
        let busyCores := live * compilerThreads
        let freeCores := if threads > busyCores + 4 then threads - busyCores - 4 else 0
        if busyCores <= busyThreshold && freeCores >= minFreeCores then
          lowPolls := lowPolls + 1
        else
          lowPolls := 0
        if lowPolls >= 4 then
          lowPolls := 0
          let snap2 ← state.atomically get
          if snap2.failed || snap2.allDone then
            break
          lastWaveFresh := freshCount
          waveIdx := waveIdx + 1
          let waveManifest := directory / s!"wave-{waveIdx}.modules"
          let content := arrayToLines completed (·.toString) ++ "\n"
          try
            writeCurrent waveManifest content
            let waveJobs := if hasJobserver then maxWaveJobs else min maxWaveJobs (max minFreeCores freeCores)
            let env := baseEnv.push ("LEAN_NUM_THREADS", some (toString waveJobs))
            let args := #[
              "--supervisor", (sysroot / "bin/purelib-supervise").toString,
              "--jobs", toString waveJobs, "--no-graph", "--quiet",
              "--manifest", waveManifest.toString] ++ searches
            let child ← IO.Process.spawn {
              cmd := (pkg.dir / "scripts/check-modular.sh").toString
              cwd := some pkg.dir
              env
              args
              stdin := .null
              stdout := .null
              stderr := .null
            }
            let aborted ← state.atomically do
              let s ← get
              if s.failed then
                return true
              set { s with activeChild := some child }
              return false
            if aborted then
              try child.kill catch _ => pure ()
              discard <| child.wait
              break
            discard <| child.wait
            let doneNow ← state.atomically do
              let s ← get
              set { s with activeChild := none }
              return s.failed || s.allDone
            if doneNow then
              break
          catch _ =>
            state.atomically do
              modify fun s => { s with activeChild := none }
      IO.sleep 2000

/-- Run pinned modular proof checker(s) against one elaborated artifact graph in parallel. -/
private def modularAudit (pkg : Package) (modules : Array Module) (label : String)
    (after : Job Unit := Job.pure ()) (checker? : Option String := none) : FetchM (Job FilePath) := do
  let directory := pkg.lakeDir / "verification" / "modular" / label
  let request := directory / "modules"
  let output := directory / "result.json"
  let noBuild ← getNoBuild
  let pipelineDisabled := (← IO.getEnv "PURELIB_DISABLE_MODULAR_PIPELINE") == some "1"
  let wantPipeline := !noBuild && !pipelineDisabled && checker?.isNone && label == "full" && modules.size > 512 && (← verificationThreads) >= 16
  let startStamp : Option IO.FS.SystemTime ←
    if wantPipeline then do
      let stampPath := directory / ".pipeline-start"
      let res ← (do
        IO.FS.createDirAll directory
        IO.FS.writeFile stampPath ""
        return (← stampPath.metadata).modified).toBaseIO
      pure res.toOption
    else
      pure none
  let elabJobs ← modules.mapM fun (mod : Module) => do
    return (mod, ← mod.elabArts.fetch)
  let prerequisites := ((Job.collectArray (elabJobs.map (·.2))).map fun _ => ()).mix after.toOpaque
  let pipelineTask : Option (Task (Except IO.Error Unit)) ←
    if let some stamp := startStamp then
      some <$> startModularPipeline pkg directory stamp elabJobs prerequisites
    else
      pure none
  let progressSteps := if label == "full" || modules.size > 256 then 16 else 1
  let prefixLabel := if label == "full" then "modular" else s!"modular:{label}"
  let items :=
    #[("graph", s!"{prefixLabel}:graph")] ++
      (Array.range progressSteps).map fun i =>
        let itemLabel := if progressSteps == 1 then prefixLabel else s!"{prefixLabel}:{i + 1}/{progressSteps}"
        (toString (i + 1), itemLabel)
  let (promises, progressJobs) ← registerProgressJobs prerequisites items
  let controller ← prerequisites.mapM fun _ => do
    if let some task := pipelineTask then
      discard <| IO.wait task
    writeCurrent request (moduleNames modules)
    let ws ← getWorkspace
    let sysroot ← getLeanSysroot
    let roots := ws.augmentedLeanPath ++ [← getLeanLibDir]
    let searches := roots.toArray.flatMap (fun path => #["--search-dir", path.toString])
    let modularJobs ← verificationThreads
    let args := #[
      "--supervisor", (sysroot / "bin/purelib-supervise").toString,
      "--jobs", toString modularJobs, "--receipt", output.toString, "--manifest", request.toString] ++ searches
    let args := match checker? with
      | some name => args ++ #["--checker", name]
      | none => args
    let args := if noBuild then args.push "--reuse-only" else args
    let args := if progressSteps > 0 then args ++ #["--progress", toString progressSteps] else args
    let env ← artifactEnvironment
    runWithProgress {cmd := (pkg.dir / "scripts/check-modular.sh").toString, cwd := some pkg.dir, env, args} promises
    return output
  cancelOnFailure controller promises
  controller.mapM fun file => do
    discard progressJobs.await
    return file

/-- Independently check all configured project artifacts and their resolved import closure. -/
target verifyModular pkg : FilePath := do
  let modules ← (← (pkg.facet `verificationModules).fetch).await
  modularAudit pkg modules "full"

/-- Independently check all configured project artifacts with `con-leche`. -/
target verifyModularConLeche pkg : FilePath := do
  let modules ← (← (pkg.facet `verificationModules).fetch).await
  modularAudit pkg modules "con-leche" (checker? := some "con-leche")

/-- Independently check all configured project artifacts with `con-ron`. -/
target verifyModularConRon pkg : FilePath := do
  let modules ← (← (pkg.facet `verificationModules).fetch).await
  modularAudit pkg modules "con-ron" (checker? := some "con-ron")

/-- Read the artifact and executable jobs registered in this Lake invocation. -/
private def buildStoreSnapshot : FetchM BuildStore :=
  FetchM.ofFn fun _ _ _ store _ log => return .ok (← store.get) log

/-- Collect the executable jobs registered by the preceding build specs. -/
private def requestedExecutables (pkg : Package) : FetchM (Array Lean.Name) := do
  let store ← buildStoreSnapshot
  let mut names := #[]
  for ⟨key, _⟩ in store do
    if let .facet (.packageTarget owner name) facet := key then
      if owner == pkg.keyName && facet == LeanExe.exeFacetConfig.name then
        names := names.push name
  return names

/--
Resolve the project module scope from the requested Lake jobs and their project imports.
Following imports also covers dependencies whose artifact jobs have yet to be registered.
-/
private def requestedModules (pkg : Package) : FetchM (Array Module) := do
  let store ← buildStoreSnapshot
  let artifacts := #[Module.elabArtsFacetConfig.name, Module.irArtsFacetConfig.name]
  let mut pending := #[]
  for ⟨key, _⟩ in store do
    if let .facet (.packageModule owner name) facet := key then
      if owner == pkg.keyName && artifacts.contains facet then
        let some mod := pkg.findTargetModule? name | error s!"cannot resolve requested module {name}"
        pending := pending.push mod
  let mut seen : Lean.NameSet := {}
  let mut scope := #[]
  while let some mod := pending.back? do
    pending := pending.pop
    unless seen.contains mod.name do
      seen := seen.insert mod.name
      let imports ← (← mod.imports.fetch).await
      pending := pending ++ imports.filter (·.pkg.keyName == pkg.keyName)
      scope := scope.push mod
  return scope.qsort (fun left right => left.name.toString < right.name.toString)

/-- Audit the project closure requested by preceding specifications in the same build. -/
target verifySelectedAxioms pkg : FilePath := do
  let modules ← requestedModules pkg
  if modules.isEmpty then
    error "verifySelectedAxioms requires preceding project build targets"
  let scope := hash ((modules.map (·.name.toString)).toList)
  axiomAudit pkg modules s!"scope-{scope}"

/-- Independently check the project closure requested by preceding build specifications. -/
target verifySelectedModular pkg : FilePath := do
  let modules ← requestedModules pkg
  if modules.isEmpty then
    error "verifySelectedModular requires preceding project build targets"
  let scope := hash ((modules.map (·.name.toString)).toList)
  modularAudit pkg modules s!"scope-{scope}"

/-- Wait for the source, lint, and additional gates of every owned module. -/
private def moduleChecks (modules : Array Module) : FetchM (Job (Array FilePath)) := do
  let mut checks := #[]
  for mod in modules do
    checks := checks.push (← (mod.facet `environmentVerification).fetch)
    if (projectionOwner mod.name).isSome then
      let projection ← (mod.facet `preparedProjectionVerification).fetch
      checks := checks.push <| ← projection.mapM fun result => do
        let some path := result | error s!"missing projection result for {mod.name}"
        return path
  let sourceJobs ← modules.mapM fun mod => (mod.facet `sourceVerification).fetch
  let sourceChecks := Job.collectArray sourceJobs
  (Job.collectArray checks).mapM fun receipts => do
    discard sourceChecks.await
    return receipts

/-- Require source, environment, proof, and runtime evidence for the requested project artifacts. -/
@[default_target]
target verifyRequested pkg : Array FilePath := do
  let modules ← requestedModules pkg
  let names ← requestedExecutables pkg
  let names := runtimeRegressions.filter names.contains
  let jobs ← names.mapM fun name =>
    if name == `fraction_regression then (pkg.facet `fractionRuntime).fetch else runtimeRegression pkg name
  let runtime := Job.collectArray jobs
  if modules.isEmpty then
    return runtime
  let store ← buildStoreSnapshot
  let scope := hash ((modules.map (·.name.toString)).toList)
  let axioms : Job FilePath ←
    if store.contains (pkg.targetKey `verifyAxioms) then
      verifyAxioms.fetch
    else if store.contains (pkg.targetKey `verifySelectedAxioms) then
      verifySelectedAxioms.fetch
    else axiomAudit pkg modules s!"scope-{scope}"
  let modular : Job FilePath ←
    if store.contains (pkg.targetKey `verifyModular) then
      verifyModular.fetch
    else if store.contains (pkg.targetKey `verifySelectedModular) then
      verifySelectedModular.fetch
    else modularAudit pkg modules s!"scope-{scope}"
  let checked ← moduleChecks modules
  let ready := Job.mixArray #[runtime.toOpaque, checked.toOpaque, axioms.toOpaque, modular.toOpaque]
  ready.mapM fun _ => do
    let files ← runtime.await
    let moduleFiles ← checked.await
    return (files ++ moduleFiles).push (← axioms.await) |>.push (← modular.await)

/-- Check source, environment lint, and prepared projections for every configured module. -/
target verifyModules pkg : Array FilePath := do
  let modules ← (← (pkg.facet `verificationModules).fetch).await
  moduleChecks modules

/-- Discover individual Clojure tooling test cases (`namespace/var`) from `scripts/test/suites/*.clj`. -/
private def discoverToolingCases (pkg : Package) : IO (Array String) := do
  let dir := pkg.dir / "scripts/test/suites"
  let entries ← dir.readDir
  let mut cases : Array String := #[]
  for entry in entries do
    if entry.fileName.endsWith ".clj" then
      let text ← IO.FS.readFile entry.path
      let lines := text.splitOn "\n"
      let firstLine := lines.headD "" |>.trimAscii.toString
      if firstLine.startsWith "(ns " then
        let rest := (firstLine.drop 4).toString.trimAsciiStart.toString
        let nsName := rest.takeWhile (fun c => !c.isWhitespace && c != ')') |>.toString
        if !nsName.isEmpty then
          for line in lines do
            if line.startsWith "(deftest " then
              let after := (line.drop 9).toString.trimAsciiStart.toString
              let afterMeta :=
                if after.startsWith "^{" then
                  match after.splitOn "}" with
                  | _ :: tail => (String.intercalate "}" tail).trimAsciiStart.toString
                  | [] => ""
                else after
              let varName := afterMeta.takeWhile (fun c => !c.isWhitespace && c != ')') |>.toString
              if !varName.isEmpty then
                cases := cases.push s!"{nsName}/{varName}"
  return cases.qsort (· < ·)

/-- Run the complete Clojure tooling suite after the native build prerequisites are ready. -/
private def toolingChecks (pkg : Package) (prerequisites : Job Unit) : FetchM (Job FilePath) := do
  let releaseRequest ← IO.getEnv "PURELIB_RELEASE_REQUEST"
  let directory :=
    match releaseRequest.bind (fun path => (FilePath.mk path).parent) with
    | some parent => parent
    | none => pkg.lakeDir / "verification" / "full"
  let summary := directory / "tooling-tests" / "summary.json"
  let fresh := (← IO.getEnv "PURELIB_RELEASE_FRESH") == some "1"
  let cases ← discoverToolingCases pkg
  let items := cases.map fun caseName =>
    let shortName := if caseName.startsWith "purelib.test." then (caseName.drop 13).toString else caseName
    (caseName, s!"tooling:{shortName}")
  let (promises, progressJobs) ← registerProgressJobs prerequisites items
  let validateSummary : JobM FilePath := do
    let report ← readJson summary
    unless (← IO.ofExcept (report.getObjValAs? String "status")) == "passed" do
      error "tooling suite did not write a complete pass"
    let inventory ← IO.ofExcept (report.getObjValAs? (Array String) "inventory")
    let results ← IO.ofExcept (report.getObjValAs? (Array Json) "results")
    let finished ← results.mapM fun row => IO.ofExcept (row.getObjValAs? String "name")
    unless !inventory.isEmpty && inventory.qsort (· < ·) == finished.qsort (· < ·) do
      error "tooling results do not cover the discovered inventory"
    return summary
  let controller ← withRegisterJob "tooling:summary" do
    prerequisites.mapM fun _ => do
      if ← getNoBuild then
        finishPromises promises {} (.error 0 {canceled := true})
        error "full verification requires a tooling-suite run"
      let env ← artifactEnvironment
      let toolingJobs := min 16 (max 1 ((← verificationThreads) / 6))
      let args := #["--report-dir", directory.toString, "--jobs", toString toolingJobs,
        "--quiet", "--progress", if fresh then "--fresh" else "--resume"]
      writeAtomic summary (Json.mkObj [("status", toJson "running")]).compress
      runWithProgress {cmd := (pkg.dir / "scripts/check-tooling.sh").toString, cwd := some pkg.dir, env, args} promises
      validateSummary
  cancelOnFailure controller promises
  controller.mapM fun file => do
    discard progressJobs.await
    return file

/-- Deep critical-path module tips and slow runtime-regression executables whose dependency
chains should enter Lake's FIFO task queue first so serial chains and long runtime regressions
overlap with the wide parallel bulk of a cold build. -/
private def criticalPathModules : Array Lean.Name :=
  #[`Purelib.Examples.Geometry.Sphere.ParallelHolonomy.Filling,
    `TestPurelib.Geometry.SphereGaussBonnetMain,
    `Purelib.Dynamics.Interval.AlgebraicCoeff,
    `Purelib.Data.Json.Parser,
    `Purelib.Approximation.Gaussian.FractionalAction.Integral.Acquisition.AlgebraicFold.Dispatch,
    `Purelib.Curves.Legendre.Acquisition.Words,
    `Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.ColumnProduct,
    `TestPurelib.All,
    `Purelib.Library,
    `TestPurelib.Geometry.ImplicitSphereShellMain,
    `TestPurelib.Geometry.ImplicitTorusMain]

private def criticalPathExes : Array Lean.Name :=
  #[`sphere_gauss_bonnet_regression, `implicit_sphere_shell_regression, `implicit_torus_mesh_regression]

/-- Schedule the configured libraries and executable links for full verification. -/
private def configuredBuild (pkg : Package) : FetchM (Job Unit) := do
  let mut priority : Array (Job Opaque) := #[]
  for name in criticalPathModules do
    if let some mod := pkg.findTargetModule? name then
      priority := priority.push (← mod.irArts.fetch).toOpaque
  for name in criticalPathExes do
    if let some exe := pkg.findLeanExe? name then
      priority := priority.push (← exe.exe.fetch).toOpaque
  let ws ← getWorkspace
  let .ok specs ← (parseTargetSpecs ws []).toBaseIO
    | error "cannot resolve the configured project build targets"
  let defaults ← buildSpecs (specs.filter fun spec => spec.info.key != pkg.targetKey `verifyRequested)
  let explicitExecutables := pkg.leanExes.filter fun exe => !pkg.defaultTargets.contains exe.name
  let executables ← Job.collectArray <$> explicitExecutables.mapM (fun exe => exe.exe.fetch)
  return (Job.mixArray (priority.push defaults.toOpaque |>.push executables.toOpaque)).map fun _ => ()

/-- Run the complete Clojure tooling suite once the compiled build tree is stable. -/
target verifyTooling pkg : FilePath := do
  let build ← configuredBuild pkg
  let store ← buildStoreSnapshot
  let prerequisites ←
    if (← verificationThreads) ≤ 4 && store.contains (pkg.targetKey `verifyAxioms) then
      pure (build.mix (← verifyAxioms.fetch))
    else pure build
  toolingChecks pkg prerequisites

/--
Build the complete configured project and require all verification stages.
The supervising wrapper receives the checked manifest paths after the stage jobs finish.
-/
target verify pkg : FilePath := do
  let modules ← (← (pkg.facet `verificationModules).fetch).await
  let defaults ← configuredBuild pkg
  let axioms : Job FilePath ← verifyAxioms.fetch
  let tooling : Job FilePath ← verifyTooling.fetch
  let beforeModular := if (← verificationThreads) ≤ 4 then tooling.mix axioms else Job.pure ()
  let modular ← modularAudit pkg modules "full" beforeModular
  let regressions : Job (Array FilePath) ← verifyRegressions.fetch
  let sourceScan ← (pkg.facet `verificationSources).fetch
  let checked : Job (Array FilePath) ← verifyModules.fetch
  let ready := Job.mixArray #[defaults.toOpaque, sourceScan.toOpaque, checked.toOpaque,
    regressions.toOpaque, axioms.toOpaque, modular.toOpaque, tooling.toOpaque]
  ready.mapM fun _ => do
    let checkedFiles ← checked.await
    discard defaults.await
    let sources ← sourceScan.await
    let axioms ← axioms.await
    let modular ← modular.await
    let regressions ← regressions.await
    let tooling ← tooling.await
    let files := checkedFiles ++ regressions
    let checkedInputs ← fileFingerprints files
    let rows := (files.zip checkedInputs).map fun (file, input) =>
      ((relPathFrom pkg.dir file).toString, toJson input)
    let output := pkg.lakeDir / "verification" / "full" / "module-checks.json"
    let manifest := Json.mkObj [("schema", toJson 1),
      ("modules", toJson (modules.map (·.name.toString))), ("results", Json.mkObj rows.toList)]
    writeAtomic output manifest.compress
    if let some request ← IO.getEnv "PURELIB_RELEASE_REQUEST" then
      let fields := [pkg.config.version.toString, sources.report.toString,
        output.toString, axioms.toString, modular.toString, tooling.toString]
      writeAtomic ⟨request⟩ (String.intercalate "\x00" fields ++ "\x00")
    return output

/-- Prepare native providers before elaboration and register source verification.

Artifact-dependent checks are scheduled by the requested and full verification targets
after Lake registers the build scope. -/
@[«module_facet»] private def projectElabArts : ModuleFacetDecl :=
  ⟨Module.elabArtsFacetConfig.name, mkFacetJobConfig fun (mod : Module) => do
    if mod.pkg.isRoot && mod.pkg.baseName == `purelib then
      discard <| (mod.pkg.facet `verificationLintProviders).fetch
      if (← IO.getEnv "PURELIB_AXIOM_ARTIFACTS") != some "1" then
        discard <| (mod.facet `sourceVerification).fetch
    Module.elabArtsFacetConfig.run mod⟩

/-- Bind the selected guarded and native split code generators once for the package. -/
package_facet leanIRDriverTrace _pkg : BuildTrace := Job.async do
  let sysroot ← getLeanSysroot
  let launcher ← getLeanir
  let guard ← readJson (sysroot / "MODULE-GUARD.json")
  let schema ← IO.ofExcept (guard.getObjValAs? String "schema")
  let selectedRoot ← IO.ofExcept (guard.getObjValAs? String "prefix")
  let driver ← IO.ofExcept (guard.getObjVal? "leanir")
  let native := FilePath.mk selectedRoot / "bin/leanir"
  let nativePath ← IO.ofExcept (driver.getObjValAs? String "path")
  let nativeDigest ← IO.ofExcept (driver.getObjValAs? String "sha256")
  let execution ← IO.ofExcept (guard.getObjVal? "execution_files")
  let launcherDigest ← IO.ofExcept (execution.getObjValAs? String "leanir")
  unless schema == "purelib-module-guard-v2" && launcher == sysroot / "bin/leanir" &&
      nativePath == native.toString do
    error "split code generation requires the selected module guard"
  let fingerprints ← fileFingerprints #[launcher, native]
  unless (fingerprints.map (·.sha256)) == #[launcherDigest, nativeDigest] do
    error "selected split code-generation driver changed"
  let key := toJson ("purelib-split-leanir-v1", launcher.toString, nativePath, fingerprints)
  return .ofHash (.ofString key.compress) "selected split code-generation driver"

/-- Extend only the official split code-generation input trace. -/
@[«module_facet»] private def projectPreSetup : ModuleFacetDecl :=
  ⟨Module.presetupFacetConfig.name, mkFacetJobConfig (buildable := false) fun (mod : Lake.Module) => do
    let preparation ← Module.presetupFacetConfig.run mod
    if mod.pkg.isRoot && mod.pkg.baseName == `purelib then
      preparation.mapM fun inputs => do
        if inputs.isModule && Lean.Compiler.compiler.postponeCompile.get inputs.leanOptions.toOptions then
          let driver ← (← (mod.pkg.facet `leanIRDriverTrace).fetch).await
          return {inputs with irSigTrace := inputs.irSigTrace.mix driver}
        return inputs
    else
      return preparation⟩

/-- Check a timestamp-mode split trace against the exact selected driver input and invocation. -/
private def checkOldSplitCodegen (mod : Module) (inputs : ModulePreSetup) : JobM Unit := do
  let failure := s!"{mod.name}: split code-generation trace lacks the current guarded driver"
  let .ok saved ← readTraceFile mod.irTraceFile | error failure
  let some expectedDriver := inputs.irSigTrace.inputs.back? | error failure
  let savedDriver := do
    let (caption, children) ← saved.inputs.back?
    guard (caption == inputs.irSigTrace.caption)
    let childInputs ← (fromJson? (α := Array (String × Json)) children).toOption
    childInputs.back?
  let invocation := mkCmdLog {
    cmd := (← getLeanir).toString
    args := #[mod.irSetupFile.toString, mod.irFile.toString, mod.cFile.toString]
    env := #[("LEAN_PATH", (← getLeanPath).toString)]
  }
  let commands := saved.log.entries.filter fun entry =>
    entry.level == .trace && entry.message.startsWith ".> "
  unless !saved.synthetic && savedDriver == some (expectedDriver.caption, toJson expectedDriver.hash) &&
      commands.map (·.message) == #[invocation] do
    error failure

/-- Preserve Lake's split codegen while checking the actual elaboration and timestamp-mode routes. -/
@[«module_facet»] private def projectIRArts : ModuleFacetDecl :=
  ⟨Module.irArtsFacetConfig.name, mkFacetJobConfig fun (mod : Module) => do
    let emission ← Module.irArtsFacetConfig.run mod
    if !mod.pkg.isRoot || mod.pkg.baseName != `purelib then
      return emission
    let overrides := (← getLeanOptOverrides).find? mod.pkg.baseName |>.getD {}
    unless Lean.Compiler.compiler.postponeCompile.get (mod.leanOptions ++ overrides).toOptions do
      return emission
    let preparation ← mod.presetup.fetch
    let elaboration ← mod.elabArts.fetch
    withRegisterJob s!"{mod.name}:checkedSplitCodegen" <| emission.mapM fun outputs => do
      let inputs ← preparation.await
      if inputs.isModule then
        unless (← elaboration.await).c?.isNone do
          error s!"{mod.name}: elaboration cache supplied code generation for a split module"
        if ← getIsOldMode then
          checkOldSplitCodegen mod inputs
      return outputs⟩

end PurelibBuild
