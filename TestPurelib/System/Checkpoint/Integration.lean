module

import Purelib.Data.Int.Decimal

meta import Purelib.Elab.ConstructiveInjectivity

import Purelib.System.FilePath
import Purelib.Data.String.Parsing

import Purelib.Data.Json.Codec
import Purelib.Data.String.Basic
-- IntegrationCheckpoint retains these deliberate public paths for exposed clients.
import Purelib.System.IO
import Purelib.Data.List.Control
import scripts.checkpoint.Integration
import Purelib.CCL.Progressive.IntegrationQueries
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
public import Purelib.Integration.Program.Gaussian.Exact
import Purelib.Polynomial.Ascending.Gaussian.Basic

import Purelib.Integration.CertifiedProgram

public import scripts.checkpoint.Integration.Import
import Init.Util
import all Init.Util
import Init.Control.Except
import Init.Core
import Init.Data.String.Defs
import Init.Data.List.Basic
import Init.Prelude
import Init.System.FilePath
import Init.System.IO
import Init.System.IOError
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Cached.Basic

open Purelib.Polynomial.Ascending.Gaussian

-- Use complete constructor eliminators for the original match arms.
set_option backward.match.sparseCases false

open Purelib.CCL.Progressive

open Purelib.Integration

open Purelib.Integration.Polynomial.Gaussian

open Purelib.Integration.Polynomial.Gaussian.Cell.Basic

open Purelib.Integration.Polynomial.Gaussian.Path.Basic

open Purelib.Integration.Program.Gaussian.Basic

open Purelib.Polynomial

open Purelib.Data (Json)
open Purelib.System.IO
open scoped Purelib.Data.List

public section

/-! Short native checkpoint regression: no Riemann preparation, generated
banks or expanded Lean limits.  Run it under an explicit SIGKILL timeout and
a systemd memory bound.  Completed stores are retained for separate-process
replay and restart tests rather than being silently deleted. -/

namespace IntegrationCheckpointHarness
/-- Compare the exact text returned by checkpoint operations. -/
local instance (priority := high) : BEq String :=
  ⟨fun left right => @decide _ (_root_.String.decEq left right)⟩

/-- Compare the original exit codes as fixed-width values. -/
local instance (priority := high) : BEq UInt32 :=
  ⟨fun left right => @decide _ (UInt32.decEq left right)⟩

/-- Compare every retained byte of the readback. -/
local instance (priority := high) : BEq ByteArray :=
  ⟨fun left right => @decide _ (Purelib.Data.ByteArray.decEq left right)⟩

open Purelib.Integration.CertifiedProgram (Request InvalidRequest)

open Purelib.CCL.Progressive.IntegrationReplay
open IntegrationCheckpoint

-- Compare original String values through the same decision used by checkpoint stores.
local notation "sameText" => (fun left right : String => @decide (left = right) (String.decEq left right))

/-- The checkpoint denominator readback retains the original rational denominator. -/
example (value : Purelib.Data.Rat.Fraction.Rational) :
    (IntegrationCheckpoint.fractionData value).denominator =
      String.ofList (Nat.toDigits 10 value.den) :=
  IntegrationCheckpoint.fractionData_denominator value

/-- The exact cached integration program for the constant polynomial one on the unit segment. -/
@[expose] def source : CachedProgram :=
  (RefinementProgram.exactPolynomial 0 1 (Basic.constant 1)).certifiedView.program

/-- The original index-zero observation request with target one. -/
@[expose] def request : Request := ⟨0, 1, by decide⟩

/-- Check typed rejection of malformed fractions, cells and cached replies.

Retain a positive control showing that a valid exact local observation is accepted. -/
@[expose] def unitChecks : IO Unit := do
  let zero := fractionData 0
  let one := fractionData 1
  match decodeFraction ⟨"1", "0"⟩ with
  | .error (.denominator 0 _) => pure ()
  | _ => throw (IO.userError "zero denominator was not certified invalid")
  let exact := CellModel.exact 0 1
    (Basic.constant 1)
  let raw := cellData exact
  match decodeCell { raw with allowance := fractionData (-1) } with
  | .error (.negative _ _ _) => pure ()
  | _ => throw (IO.userError "negative cell allowance was not certified invalid")
  let badLocal : LocalData := ⟨zero, gaussianData 1, gaussianData 1⟩
  match decodeCell { raw with observations := [badLocal] } with
  | .error (.gaussianMismatch _ _ _ _) => pure ()
  | _ => throw (IO.userError "altered local error was not certified invalid")
  let tooFar : LocalData := ⟨zero, gaussianData 2, gaussianData 1⟩
  match decodeCell { raw with observations := [tooFar] } with
  | .error (.localBound _ _ _) => pure ()
  | _ => throw (IO.userError "excessive local error was not certified invalid")
  let model : PathModel := ⟨[exact]⟩
  match decodeReply model ⟨gaussianData 2, zero⟩ with
  | .error (.gaussianMismatch _ _ _ _) => pure ()
  | _ => throw (IO.userError "altered sample was not certified invalid")
  match decodeReply model ⟨gaussianData 1, one⟩ with
  | .error (.rationalMismatch _ _ _ _) => pure ()
  | _ => throw (IO.userError "altered aggregate allowance was not certified invalid")
  let validLocal : LocalData := ⟨zero, gaussianData 1, gaussianData 0⟩
  discard <| checked "valid local observation" (decodeCell { raw with observations := [validLocal] })
  println "Typed malformed-data and valid local-observation checks passed."

/-- Generate and source-free replay the eight-bit checkpoint fixture. -/
@[expose] def generate (directory : System.FilePath) : IO Unit := do
  unitChecks
  let retained := Thunk.mk fun _ => source
  observe directory "checkpoint regression: integral of 1 on [0,1]" retained
    (fun index => pure ⟨(retained.get.stage index).model, some ⟨rfl⟩⟩) .numericalOnly request 8
  replayOnly directory 8

/-- Resume the complete observation while forbidding every source-generation callback.

The original completed checkpoints supply all requested replies. Any callback
would fail the action, so success certifies that the retained replay reused them. -/
@[expose] def resumeWithoutSource (directory : System.FilePath) : IO Unit := do
  let retained := Thunk.mk fun _ => source
  observe directory "checkpoint regression: integral of 1 on [0,1]" retained
    (fun _ => throw (IO.userError "restart unexpectedly invoked source generation")) .numericalOnly request 8
  println "Restart passed without calling the source generator."

/-- Evaluate the original source constructor with its diagnostic marker. -/
@[expose, noinline] def markedSource (token : Unit) : CachedProgram :=
  match token with
  | () =>
      dbg_trace "CHECKPOINT_ORIGINAL_CONSTRUCTOR_FORCED"
      source

/-- The traced constructor is definitionally the original source, but the native marker detects any accidental runtime
reconstruction. -/
@[expose] def phasedChild (directory : System.FilePath) (diskOnly : Bool := false) : IO Unit := do
  let retained := Thunk.mk fun _ => markedSource ()
  let prepare : IO (Preparation retained.get) := do
    let seeds : List (KnownReply retained.get) := (List.range 16).map fun index =>
      { index := index, reply := source.stage index, equal := by rfl }
    for seed in seeds do
      saveModel directory seed.index seed.reply.model
      saveReply directory seed.index seed.reply
    if diskOnly then
      pure (.checked (IntegrationReplay.control source)
        (seeds.map fun seed => (seed.index, seed.reply)))
    else pure (.certified ⟨IntegrationReplay.control source, by rfl, by rfl⟩ seeds)
  observeWithPreparation directory "phased checkpoint: exact original source, retained control" retained
    prepare (fun _ => throw (IO.userError "phased run unexpectedly requested an uncached source stage"))
    .numericalOnly request 8
  replayOnly directory 8
  let receipt : ReceiptData ← loadJson ((Purelib.System.FilePath.join directory (System.FilePath.mk
    ("receipt-8.json"))))
  unless receipt.freshSourceVerified == !diskOnly do
    throw (IO.userError "preparation reported the wrong source-verification boundary")

/-- Check that certified and numerical-only prepared replay avoid forcing the marked source constructor.

The original marker calibration and two child requests distinguish native source
reconstruction from retained prepared work. Their captured output and exit codes
must satisfy the same marker and replay checks. -/
@[expose] def phasedSelfTest (directory : System.FilePath) : IO Unit := do
  let executable := (← IO.appPath).toString
  let hasMarker (output : IO.Process.Output) :=
    ((Purelib.Data.String.splitOn (output.stdout ++ output.stderr) "CHECKPOINT_ORIGINAL_CONSTRUCTOR_FORCED")).length > 1
  let calibration ← Process.output { cmd := executable, args := #["marker-child"] }
  unless Nat.beq calibration.exitCode.toNat 0 && hasMarker calibration do
    throw (IO.userError "constructor-marker calibration failed")
  let output ← Process.output { cmd := executable, args := #["phased-child", directory.toString] }
  unless Nat.beq output.exitCode.toNat 0 do throw (IO.userError (output.stdout ++ output.stderr))
  unless !hasMarker output do throw (IO.userError "phased replay forced the original source constructor")
  IO.print output.stdout
  let checkedOutput ← Process.output
    { cmd := executable, args := #["checked-child", ((Purelib.System.FilePath.join directory (System.FilePath.mk
      ("checked")))).toString] }
  unless Nat.beq checkedOutput.exitCode.toNat 0 && !hasMarker checkedOutput do
    throw (IO.userError (checkedOutput.stdout ++ checkedOutput.stderr))
  IO.print checkedOutput.stdout
  println
    "Phased preparation, original-runner comparison and disk replay passed without forcing the marked source \
      constructor."

/-- Read through a completed line within a finite prefix of the captured output. -/
private def readThroughLine (handle : IO.FS.Handle) (expected : String) :
    Nat → String → IO (String × Bool)
  | 0, output => pure (output, false)
  | remaining + 1, output => do
      let line ← handle.getLine
      if line.isEmpty then return (output, false)
      let output := output ++ line
      if sameText line expected then return (output, true)
      readThroughLine handle expected remaining output

set_option genInjectivity false in
/-- The observed boundary of a child waiting to be interrupted. -/
private inductive ChildPublication where
  /-- The original completion condition held before the deadline. -/
  | ready
  /-- The child exited before publication and has already been reaped. -/
  | exited (code : UInt32)
  /-- The publication deadline elapsed. -/
  | expired

/-- Poll the original publication condition and child exit, retaining the absolute deadline. -/
private def awaitPublication (published : IO Bool) (tryWait : IO (Option UInt32))
    (deadline : Nat) : Nat → IO ChildPublication
  | 0 => pure .expired
  | remaining + 1 => do
      if deadline ≤ (← IO.monoMsNow) then return .expired
      let ready ← published
      if deadline ≤ (← IO.monoMsNow) then return .expired
      if ready then return .ready
      if let some code ← tryWait then return .exited code
      IO.sleep 10
      awaitPublication published tryWait deadline remaining

/-- Interrupt an original child after its existing atomic publication and reap both owned processes.

The child retains a piped stdin while waiting at its publication boundary.
The parent captures both streams and retains the thirty-second deadline. An
optional line request checks a finite stdout prefix before interruption. -/
def interruptPublishedChild (arguments : Array String) (published : IO Bool)
    (readyLine : Option (String × Nat) := none) : IO IO.Process.Output := do
  let executable := (← IO.appPath).toString
  let deadline := (← IO.monoMsNow) + 30000
  let child ← IO.Process.spawn
    { cmd := executable, args := arguments, stdin := .piped, stdout := .piped, stderr := .piped }
  let stdout ← IO.asTask (match readyLine with
    | none => do pure ((← FS.Handle.readToEnd child.stdout), true)
    | some (expected, lines) => readThroughLine child.stdout expected lines "") Task.Priority.dedicated
  let stderr ← IO.asTask (FS.Handle.readToEnd child.stderr) Task.Priority.dedicated
  let waitForPublication := awaitPublication (do
    unless ← published do return false
    if readyLine.isNone then return true
    unless ← IO.hasFinished stdout do return false
    return (← liftExcept (← IO.wait stdout)).2) child.tryWait deadline
  -- Sample once immediately, then allow one further poll per 10-millisecond interval.
  let publication ← (waitForPublication (30000 / 10 + 1)).toBaseIO
  let exitCode ← try
    match publication with
    | .ok (.exited code) => pure code
    | _ => do
        let killed ← try
          Process.output { cmd := "/bin/kill", args := #["-KILL", toString child.pid] }
        catch failure =>
          try child.kill finally discard <| child.wait
          throw failure
        unless Nat.beq killed.exitCode.toNat 0 do
          try child.kill finally discard <| child.wait
          throw (IO.userError ("checkpoint child interruption failed\n" ++ killed.stdout ++ killed.stderr))
        child.wait
  finally
    discard <| IO.wait stdout
    discard <| IO.wait stderr
  let publication ← liftExcept publication
  let stderr ← liftExcept (← IO.wait stderr)
  let (captured, _) ← liftExcept (← IO.wait stdout)
  let stdout ← if readyLine.isSome then pure (captured ++ (← FS.Handle.readToEnd child.stdout)) else pure captured
  match publication with
  | .ready => pure { exitCode, stdout, stderr }
  | .expired => throw (IO.userError ("checkpoint child did not publish within 30 seconds\n" ++ stdout ++ stderr))
  | .exited _ => throw (IO.userError ("checkpoint child exited before readiness\n" ++ stdout ++ stderr))

/-- Construct one adjacent exact constant-one cell with its per-index generation marker. -/
@[expose, noinline] def markedCell (index : Nat) : CellModel :=
  dbg_trace s!"CHECKPOINT_CELL_FORCED_{index}"
  .exact (index : Gaussian) ((index + 1 : Nat) : Gaussian)
    (Basic.constant 1)

/-- Materialize the requested cell prefix and preserve its exact numerical and source-evidence boundary.

The original mode determines the retained ordered cell requests. The crash mode
signals this child only after the first complete checkpoint has been published,
so later reuse preserves its data and numerical verification boundary. -/
@[expose] def cellsChild (directory : System.FilePath) (mode : String) : IO Unit := do
  openStore directory "incremental checkpoint regression: two adjacent constant-one cells"
  let work := [Thunk.mk fun _ => markedCell 0] ++
    (if sameText mode "prefix" || sameText mode "crash" then [] else [Thunk.mk fun _ => markedCell 1])
  let batch ← materializeCells directory 0 0 (work.map CellTask.numerical)
  unless batch.cells.length == work.length && batch.source_eq.isSome == (!sameText mode "resume") do
    throw (IO.userError "incremental cells lost count or incorrectly claimed a source equality")
  let model : PathModel := ⟨batch.cells⟩
  unless model.integralSample == (work.length : Gaussian) && model.aggregateAllowance == 0 do
    throw (IO.userError "incremental cell data failed exact numerical checks")
  println s!"Incremental cells {mode}: count={batch.cells.length}; fresh={batch.source_eq.isSome}"
  (← IO.getStdout).flush
  if sameText mode "crash" then
    -- The parent interrupts only after this original atomic checkpoint exists.
    -- Keep its input pipe open until that parent sends and waits the signal.
    discard <| (← IO.getStdin).getLine
    throw (IO.userError "SIGKILL did not terminate the checkpoint child")

/-- Check that interruption preserves the completed first cell and resume generates only the missing second cell.

The original fresh, interrupted and resumed process requests retain their marker
checks and exit codes. The saved first cell must survive interruption without
forcing its generator during resumed materialization. -/
@[expose] def cellsSelfTest (directory : System.FilePath) : IO Unit := do
  let executable := (← IO.appPath).toString
  let hasMarker (output : IO.Process.Output) (index : Nat) :=
    ((Purelib.Data.String.splitOn (output.stdout ++ output.stderr) s!"CHECKPOINT_CELL_FORCED_{index}")).length > 1
  let fresh ← Process.output
    { cmd := executable, args := #["cells-child", ((Purelib.System.FilePath.join directory (System.FilePath.mk
      ("fresh")))).toString, "fresh"] }
  unless Nat.beq fresh.exitCode.toNat 0 && hasMarker fresh 0 && hasMarker fresh 1 do
    throw (IO.userError ("fresh-cell marker calibration failed\n" ++ fresh.stdout ++ fresh.stderr))
  let resumedDirectory := Purelib.System.FilePath.join directory (System.FilePath.mk "resume")
  let published := Purelib.System.FilePath.join resumedDirectory (System.FilePath.mk "model-0.cells/cell-0.json")
  -- The fresh single cell emits store opening, generation start/end, then its checked summary.
  let partialOutput ← interruptPublishedChild #["cells-child", resumedDirectory.toString, "crash"]
    published.pathExists (some ("Incremental cells crash: count=1; fresh=true\n", 4))
  unless Nat.beq partialOutput.exitCode.toNat 137 && hasMarker partialOutput 0 && !hasMarker partialOutput 1 &&
      (← ((Purelib.System.FilePath.join (Purelib.System.FilePath.join (Purelib.System.FilePath.join directory
        (System.FilePath.mk ("resume"))) (System.FilePath.mk ("model-0.cells"))) (System.FilePath.mk
        ("cell-0.json")))).pathExists) do
    throw (IO.userError ("SIGKILL partial-cell checkpoint failed\n" ++ partialOutput.stdout ++ partialOutput.stderr))
  let resumed ← Process.output
    { cmd := executable, args := #["cells-child", ((Purelib.System.FilePath.join directory (System.FilePath.mk
      ("resume")))).toString, "resume"] }
  unless Nat.beq resumed.exitCode.toNat 0 && !hasMarker resumed 0 && hasMarker resumed 1 do
    throw (IO.userError ("restart regenerated a saved cell or failed to generate the missing cell\n" ++ resumed.stdout
      ++ resumed.stderr))
  IO.print fresh.stdout
  IO.print partialOutput.stdout
  IO.print resumed.stdout
  println
    "SIGKILL restart checked and reused cell zero without forcing its generator; only missing cell one was generated."

/-- Identify saved cells from restored finite source data without evaluating their marked constructors.

The retained per-index cached cells carry exact equations to their original
source cells. Crash mode publishes its certified prefix before interruption;
the other modes retain the same checked source identity. -/
@[expose] def certifiedCellsChild (directory : System.FilePath) (mode : String) : IO Unit := do
  openStore directory "source-certified incremental cell regression"
  let indices := if sameText mode "crash" then [0] else [0, 1]
  let tasks := indices.map fun index =>
    CellTask.fromCached (Thunk.mk fun _ => markedCell index)
      (Thunk.mk fun _ => CellModel.exact (index : Gaussian)
        ((index + 1 : Nat) : Gaussian) (Basic.constant 1)) (by rfl)
  let batch ← materializeCells directory 0 0 tasks
  unless batch.cells.length == indices.length && batch.source_eq.isSome do
    throw (IO.userError "checked cell reload lost its source equation")
  saveJson ((Purelib.System.FilePath.join directory (System.FilePath.mk (s!"certified-cells-{mode}.json"))))
    (batch.cells.length, batch.source_eq.isSome)
  if sameText mode "crash" then
    discard <| (← IO.getStdin).getLine
    throw (IO.userError "SIGKILL did not terminate the certified-cell child")
  println "Every loaded cell retains its original-source equation."

/-- Check interrupted certified-cell reuse and reject a different source polynomial with the same integral.

The original crash, resume and replay requests retain their captured outcomes.
A saved cell is reused only with its source equation; equal numerical integrals
do not justify replacing its original polynomial. -/
@[expose] def certifiedCellsSelfTest (directory : System.FilePath) : IO Unit := do
  if ← directory.pathExists then throw (IO.userError "certified-cell regression requires a fresh directory")
  let executable := (← IO.appPath).toString
  let child := fun mode =>
    if sameText mode "crash" then
      interruptPublishedChild #["certified-cells-child", directory.toString, mode]
        (Purelib.System.FilePath.join directory (System.FilePath.mk "certified-cells-crash.json")).pathExists
    else
      Process.output { cmd := "/usr/bin/timeout", args := #["--signal=KILL", "30s", executable,
        "certified-cells-child", directory.toString, mode] }
  let marked := fun (output : IO.Process.Output) index =>
    ((Purelib.Data.String.splitOn (output.stdout ++ output.stderr) s!"CHECKPOINT_CELL_FORCED_{index}")).length > 1
  let record := fun mode (output : IO.Process.Output) =>
    saveJson ((Purelib.System.FilePath.join directory (System.FilePath.mk (s!"certified-{mode}-result.json"))))
      (output.exitCode.toNat, output.stdout, output.stderr)
  let crash ← child "crash"
  record "crash" crash
  unless Nat.beq crash.exitCode.toNat 137 && marked crash 0 && !marked crash 1 do
    throw (IO.userError ("certified-cell interruption failed\n" ++ crash.stdout ++ crash.stderr))
  let resume ← child "resume"
  record "resume" resume
  unless Nat.beq resume.exitCode.toNat 0 && !marked resume 0 && marked resume 1 do
    throw (IO.userError ("certified-cell resume regenerated a completed cell\n" ++ resume.stdout ++ resume.stderr))
  let replay ← child "replay"
  record "replay" replay
  unless Nat.beq replay.exitCode.toNat 0 && !marked replay 0 && !marked replay 1 do
    throw (IO.userError ("cold certified-cell replay forced a generator\n" ++ replay.stdout ++ replay.stderr))
  let path := (Purelib.System.FilePath.join directory (System.FilePath.mk ("model-0.cells/cell-0.json")))
  let saved : CellData ← loadJson path
  -- Integral of 2t on [0,1] equals that of 1, but the source models differ.
  saveJson path { saved with coefficients := [gaussianData 0, gaussianData 2] }
  let corrupt ← child "replay"
  record "different-source-same-integral" corrupt
  unless !Nat.beq corrupt.exitCode.toNat 0 &&
      (← ((Purelib.System.FilePath.join directory (System.FilePath.mk
        ("model-0.cells/cell-0-source-mismatch.json")))).pathExists) do
    throw (IO.userError "same-integral replacement polynomial was accepted as the original source")
  saveJson path saved
  println
    "Certified cell restart: exact source equations, no repeated generators, and same-integral source substitution \
      rejected."

set_option genInjectivity false in
/-- Match the universe of actual prepared refinement caches. -/
structure HighState : Type 2 where
  /-- The retained sequence of newly acquired query indices. -/ seen : List Nat

constructive_injectivity HighState

/-- Thread the supplied preparation state through original requests and disk hits.

New requests retain their computed updates. Disk reuse preserves that state
without invoking a completed generator or inventing a new source equation. -/
@[expose] def stateful (directory : System.FilePath) : IO Unit := do
  openStore directory "state-threaded acquisition regression"
  let retained := Thunk.mk fun _ => source
  let generate : ModelGenerator retained.get HighState := fun {_} index state done =>
    done ⟨(retained.get.stage index).model, some ⟨rfl⟩⟩ ⟨index :: state.seen⟩
  acquireReply directory retained generate .numericalOnly 3 ⟨[]⟩ fun first firstKnown firstState => do
    unless first.sample == 1 && firstKnown.isSome && firstState.seen == [3] do
      throw (IO.userError "first stateful generation lost its reply, state or source equality")
    acquireReply directory retained generate .numericalOnly 0 firstState fun second secondKnown secondState => do
      unless second.sample == 1 && secondKnown.isSome && secondState.seen == [0, 3] do
        throw (IO.userError "out-of-order stateful generation lost the retained state")
      acquireReply directory retained generate .numericalOnly 3 secondState fun cached cachedKnown cachedState => do
        unless cached.sample == 1 && cachedKnown.isNone && cachedState.seen == [0, 3] do
          throw (IO.userError "disk hit changed state, regenerated a model or claimed fresh source evidence")
        acquireReply directory retained generate .numericalOnly 2 cachedState fun final finalKnown finalState => do
          unless final.sample == 1 && finalKnown.isSome && finalState.seen == [2, 0, 3] do
            throw (IO.userError "generation after disk reuse lost retained state")
          println "Higher-universe state survived new, out-of-order and disk-cached model requests."

/-- Exercise the complete observation through saved control and whole-model cache hits. The original source, preparation
and model generators are all forbidden on reload; only the independent finite restored data are available. -/
@[expose] def certifiedObservationChild (directory : System.FilePath) (mode : String) : IO Unit := do
  let identity := "source-certified whole observation reload regression"
  openStore directory identity
  let retained := Thunk.mk fun _ => markedSource ()
  if sameText mode "crash" || sameText mode "model-crash" then
    for index in List.range 16 do
      let reply := source.stage index
      saveModel directory index reply.model
      if sameText mode "crash" then saveReply directory index reply
    saveJson ((Purelib.System.FilePath.join directory (System.FilePath.mk ("control.json")))) (controlData
      (IntegrationReplay.control source))
    discard <| (← IO.getStdin).getLine
    throw (IO.userError "SIGKILL did not terminate the source-observation child")
  let prepare : IO (Preparation retained.get) := do
    unless sameText mode "numerical" do
      throw (IO.userError "saved control reran the preparation generator")
    let seeds : List (KnownReply retained.get) := (List.range 16).map fun index =>
      ⟨index, source.stage index, by rfl⟩
    for seed in seeds do
      saveModel directory seed.index seed.reply.model
      saveReply directory seed.index seed.reply
    pure (.checked (IntegrationReplay.control source)
      (seeds.map fun seed => (seed.index, seed.reply)))
  let reload : Reload retained.get HighState :=
    if sameText mode "numerical" then .numericalOnly else
      ⟨.certified (pure ⟨IntegrationReplay.control source, by rfl, by rfl⟩),
        .certified fun index state done =>
          done ⟨(source.stage index).model, by rfl⟩ ⟨index :: state.seen⟩⟩
  observeWithState directory identity retained prepare (HighState.mk [])
    (fun _ _ _ => throw (IO.userError "saved reply reran the model generator")) reload request 8
  replayOnly directory 8
  if !sameText mode "numerical" then
    let receipt : ReceiptData ← loadJson ((Purelib.System.FilePath.join directory (System.FilePath.mk
      ("source-verified-receipt-8.json"))))
    unless receipt.freshSourceVerified do
      throw (IO.userError "source-certified restart did not record new original-runner acceptance")
  println "Whole-observation cache reload retained source equations without calling the forbidden generators."

/-- Check certified control, model and reply restart without rerunning forbidden generators.

Preserve historical numerical receipts and reject numerically valid substitutes that lack the original source identity.
-/
@[expose] def certifiedObservationSelfTest (directory : System.FilePath) : IO Unit := do
  if ← directory.pathExists then throw (IO.userError "source-observation regression requires a fresh directory")
  IO.FS.createDirAll directory
  let executable := (← IO.appPath).toString
  let child := fun (store : System.FilePath) mode =>
    if sameText mode "crash" || sameText mode "model-crash" then
      interruptPublishedChild #["certified-observation-child", store.toString, mode]
        (Purelib.System.FilePath.join store (System.FilePath.mk "control.json")).pathExists
    else
      Process.output { cmd := "/usr/bin/timeout", args := #["--signal=KILL", "30s", executable,
        "certified-observation-child", store.toString, mode] }
  let run := fun name store mode => do
    let output ← child store mode
    saveJson ((Purelib.System.FilePath.join directory (System.FilePath.mk (s!"{name}.json")))) (output.exitCode.toNat,
      output.stdout, output.stderr)
    unless ((Purelib.Data.String.splitOn (output.stdout ++ output.stderr)
      "CHECKPOINT_ORIGINAL_CONSTRUCTOR_FORCED")).length == 1 do
      throw (IO.userError "source-certified reload forced the original source constructor")
    pure output
  for mode in ["crash", "model-crash"] do
    let store := (Purelib.System.FilePath.join directory (System.FilePath.mk (mode)))
    let crash ← run mode store mode
    unless Nat.beq crash.exitCode.toNat 137 do
      throw (IO.userError ("source-observation crash checkpoint failed\n" ++ crash.stdout ++ crash.stderr))
    let resumed ← run s!"{mode}-resume" store "resume"
    unless Nat.beq resumed.exitCode.toNat 0 do throw (IO.userError (resumed.stdout ++ resumed.stderr))
    if sameText mode "crash" then
      unless ((Purelib.Data.String.splitOn resumed.stdout "BEGIN aggregate integral/allowance")).length == 1 do
        throw (IO.userError "saved reply reran its aggregate generator")
    let cold ← run s!"{mode}-cold" store "resume"
    unless Nat.beq cold.exitCode.toNat 0 &&
      ((Purelib.Data.String.splitOn cold.stdout "BEGIN aggregate integral/allowance")).length == 1 do
      throw (IO.userError ("cold source-observation restart repeated aggregation\n" ++ cold.stdout ++ cold.stderr))
  let numericalStore := (Purelib.System.FilePath.join directory (System.FilePath.mk ("numerical")))
  let numerical ← run "numerical" numericalStore "numerical"
  unless Nat.beq numerical.exitCode.toNat 0 do throw (IO.userError (numerical.stdout ++ numerical.stderr))
  let historical ← FS.readFile ((Purelib.System.FilePath.join numericalStore (System.FilePath.mk ("receipt-8.json"))))
  let certified ← run "numerical-new-source-acceptance" numericalStore "resume"
  unless Nat.beq certified.exitCode.toNat 0 &&
      sameText historical (← FS.readFile ((Purelib.System.FilePath.join numericalStore
        (System.FilePath.mk ("receipt-8.json"))))) do
    throw (IO.userError "source re-verification failed or silently rewrote the historical numerical-only receipt")
  let store := (Purelib.System.FilePath.join directory (System.FilePath.mk ("crash")))
  let originalControl : ControlData ← loadJson ((Purelib.System.FilePath.join store (System.FilePath.mk
    ("control.json"))))
  saveJson ((Purelib.System.FilePath.join store (System.FilePath.mk ("control.json")))) { originalControl with
    centerBound := fractionData 99 }
  let badControl ← run "wrong-source-control" store "resume"
  unless !Nat.beq badControl.exitCode.toNat 0 && (← ((Purelib.System.FilePath.join store (System.FilePath.mk
    ("control-source-mismatch.json")))).pathExists) do
    throw (IO.userError "numerically valid but wrong-source control was not rejected")
  saveJson ((Purelib.System.FilePath.join store (System.FilePath.mk ("control.json")))) originalControl
  let queries : List Nat ← loadJson ((Purelib.System.FilePath.join store (System.FilePath.mk ("trace-8.json"))))
  let some index := queries.head? | throw (IO.userError "source-observation fixture had no query")
  let originalModel ← loadModel store index
  let substitute : PathModel :=
    ⟨[.exact 0 1 ⟨[0, 2]⟩]⟩
  unless substitute.integralSample == originalModel.integralSample do
    throw (IO.userError "whole-model source-substitution test is not same-integral")
  saveModel store index substitute
  let badModel ← run "same-integral-wrong-source-model" store "resume"
  unless !Nat.beq badModel.exitCode.toNat 0 && (← ((Purelib.System.FilePath.join store (System.FilePath.mk
    (s!"model-{index}-source-mismatch.json")))).pathExists) do
    throw (IO.userError "same-integral whole-model substitution bypassed source comparison")
  saveModel store index originalModel
  println
    "PASS source-certified control/model/reply restart, partial aggregation, historical-receipt preservation and \
      wrong-source rejection."

/-- Retain numerical reuse of a partial per-cell checkpoint.

Fresh controller preparation supplies its own source equations. It does not
identify previously saved cells with original source cells without comparison. -/
@[expose] def partialReply (directory : System.FilePath) : IO Unit := do
  let identity := "partial-model source-boundary regression"
  openStore directory identity
  let retained := Thunk.mk fun _ => source
  let work := [Thunk.mk fun _ => CellModel.exact 0 1
    (Basic.constant 1)]
  let first ← materializeCells directory 0 0 (work.map CellTask.numerical)
  unless first.source_eq.isSome do
    throw (IO.userError "partial-model regression requires a fresh directory")
  let generate : (index : Nat) → IO (PendingModel retained.get index) := fun index => do
    let batch ← materializeCells directory index 0 (work.map CellTask.numerical)
    let equal := batch.source_eq.map fun witness =>
      (PLift.up (show PathModel.mk batch.cells =
        (retained.get.stage index).model from by
        rw [witness.down]
        rfl))
    pure ⟨⟨batch.cells⟩, equal⟩
  observe directory identity retained generate .numericalOnly request 8
  replayOnly directory 8
  let receipt : ReceiptData ← loadJson ((Purelib.System.FilePath.join directory (System.FilePath.mk
    ("receipt-8.json"))))
  unless !receipt.freshSourceVerified do
    throw (IO.userError "partial disk reuse incorrectly claimed fresh source verification")
  println "Partial model reuse completed and replayed without claiming fresh source verification."

/-- Validate a retained model without accessing its source generator.

The original model checkpoint is checked independently of a complete observation
receipt. An interrupted enclosing observation does not invalidate completed data. -/
@[expose] def checkModel (directory : System.FilePath) (index : Nat) : IO Unit := do
  profile directory s!"BEGIN source-free checked model {index}"
  let reply ← loadReply directory index
  profile directory s!"PASS source-free checked model {index}; cells={reply.model.cells.length}"
  println "Numerical model consistency only; no source ownership reconstruction or complete observation claimed."

/-- Require the supplied regression action to fail. -/
@[expose] public def expectImportFailure (description : String) (action : IO Unit) : IO Unit := do
  let failed ← try action; pure false catch _ => pure true
  unless failed do throw (IO.userError s!"{description}: unexpected success")

/-- Only regression fixtures are retagged. Production import preserves the original fingerprint and writes a separate
destination provenance record. -/
@[expose] public def retagImportFixture (directory : System.FilePath) : IO Unit := do
  let manifest : Manifest ← loadJson ((Purelib.System.FilePath.join directory (System.FilePath.mk ("manifest.json"))))
  saveJson ((Purelib.System.FilePath.join directory (System.FilePath.mk ("manifest.json"))))
    { manifest with binarySha256 := "different-executable-regression-fixture" }

/-- Check explicit numerical import across executable identities and interruption recovery.

Preserve the original store, retain validated cell prefixes and avoid importing source-ownership claims. -/
@[expose] def importSelfTest (directory : System.FilePath) : IO Unit := do
  -- Exercise the actual filename recognizers, including the decimal parser's
  -- accepted separators which the canonical round trip subsequently rejects.
  for (name, expected) in [("model-0.cells.jsonl", some 0), ("model-12.reply.json", some 12),
      ("model-345.cells", some 345), ("model-01.cells", none), ("model-1_0.cells", none),
      ("model-١.cells", none), ("model-é.cells", none), ("model--1.cells", none),
      ("model-1..cells", none), ("model-1.cells.", none), ("model-1.cells-jsonl", none),
      ("model-1.cells.jsonl.extra", none), ("model-.cells", none)] do
    unless modelFileIndex name == expected do
      throw (IO.userError s!"model filename discovery mismatch: {name}")
  for (name, expected) in [("cell-0.json", some 0), ("cell-42.json", some 42),
      ("cell-00.json", none), ("cell-1_0.json", none), ("cell-１.json", none),
      ("cell-é.json", none), ("cell--1.json", none), ("cell-1..json", none),
      ("cell-1.json.", none), ("cell-1-json", none), ("cell-.json", none)] do
    unless cellFileIndex name == expected do
      throw (IO.userError s!"cell filename discovery mismatch: {name}")
  let identity := "checkpoint regression: integral of 1 on [0,1]"
  let original := (Purelib.System.FilePath.join directory (System.FilePath.mk ("original")))
  let imported := (Purelib.System.FilePath.join directory (System.FilePath.mk ("imported")))
  generate original
  retagImportFixture original
  let manifestBefore ← FS.readFile ((Purelib.System.FilePath.join original (System.FilePath.mk ("manifest.json"))))
  match checkImportIdentity "different input" (← loadJson ((Purelib.System.FilePath.join original (System.FilePath.mk
    ("manifest.json"))))) with
  | .error (.identity _ _ _) => pure ()
  | _ => throw (IO.userError "input mismatch did not return typed invalidity")
  expectImportFailure "ordinary open must reject changed executable" (openStore original identity)
  expectImportFailure "import must preserve the original directory" do
    discard <| importNumerical original original identity
  expectImportFailure "import must reject wrong input" do
    discard <| importNumerical original ((Purelib.System.FilePath.join directory (System.FilePath.mk ("wrong-input"))))
      "different input"
  unless !(← ((Purelib.System.FilePath.join directory (System.FilePath.mk ("wrong-input")))).pathExists) do
    throw (IO.userError "rejected input created a destination")
  let report ← importNumerical original imported identity
  unless report.control && report.request && !report.models.isEmpty do
    throw (IO.userError "import lost completed numerical work")
  unless !(← ((Purelib.System.FilePath.join imported (System.FilePath.mk ("receipt-8.json")))).pathExists) do
    throw (IO.userError "import copied a receipt/source-verification claim")
  unless sameText (← FS.readFile ((Purelib.System.FilePath.join original (System.FilePath.mk ("manifest.json")))))
    manifestBefore do
    throw (IO.userError "import changed the original store")
  let executable := (← IO.appPath).toString
  let resumed ← Process.output
    { cmd := executable, args := #["resume-without-source", imported.toString] }
  unless Nat.beq resumed.exitCode.toNat 0 do throw (IO.userError (resumed.stdout ++ resumed.stderr))
  let oldReceipt : ReceiptData ← loadJson ((Purelib.System.FilePath.join original (System.FilePath.mk
    ("receipt-8.json"))))
  let newReceipt : ReceiptData ← loadJson ((Purelib.System.FilePath.join imported (System.FilePath.mk
    ("receipt-8.json"))))
  unless sameText (jsonText { oldReceipt with freshSourceVerified := false }) (jsonText newReceipt) do
    throw (IO.userError "imported observation changed its numerical result or claimed fresh source ownership")
  replayOnly imported 8
  IO.print resumed.stdout
  let cellsIdentity := "incremental checkpoint regression: two adjacent constant-one cells"
  let originalCells := (Purelib.System.FilePath.join directory (System.FilePath.mk ("original-cells")))
  let importedCells := (Purelib.System.FilePath.join directory (System.FilePath.mk ("imported-cells")))
  let prefixRun ← Process.output
    { cmd := executable, args := #["cells-child", originalCells.toString, "prefix"] }
  unless Nat.beq prefixRun.exitCode.toNat 0 do throw (IO.userError (prefixRun.stdout ++ prefixRun.stderr))
  retagImportFixture originalCells
  discard <| importNumerical originalCells importedCells cellsIdentity
  let continued ← Process.output
    { cmd := executable, args := #["cells-child", importedCells.toString, "resume"] }
  let output := continued.stdout ++ continued.stderr
  unless Nat.beq continued.exitCode.toNat 0 &&
      ((Purelib.Data.String.splitOn output "CHECKPOINT_CELL_FORCED_0")).length == 1 &&
      1 < ((Purelib.Data.String.splitOn output "CHECKPOINT_CELL_FORCED_1")).length do
    throw (IO.userError ("cross-executable partial restart regenerated completed work\n" ++ output))
  IO.print continued.stdout
  -- Create entries in reverse index order. Multiple model suffixes identify
  -- the same index; malformed decoys must not be opened as canonical files.
  let discovery := Purelib.System.FilePath.join directory (System.FilePath.mk "discovery")
  let selected := Purelib.System.FilePath.join directory (System.FilePath.mk "selected")
  let model2 := Purelib.System.FilePath.join discovery (System.FilePath.mk "model-2.cells")
  openStore discovery cellsIdentity
  let model : PathModel := ⟨[CellModel.exact 0 1 (Basic.constant 1)]⟩
  saveModel discovery 10 model
  IO.FS.createDirAll model2
  let good := cellData (CellModel.exact 0 1 (Basic.constant 1))
  let bad := { good with allowance := fractionData (-1) }
  saveJson (Purelib.System.FilePath.join model2 (System.FilePath.mk "cell-11.json")) bad
  saveJson (Purelib.System.FilePath.join model2 (System.FilePath.mk "cell-10.json")) bad
  saveJson (Purelib.System.FilePath.join model2 (System.FilePath.mk "cell-2.json")) good
  saveJson (Purelib.System.FilePath.join model2 (System.FilePath.mk "cell-1.json")) good
  saveModel discovery 2 model
  saveModel discovery 1 model
  let decoys := ["model-01.cells.jsonl", "model-3_0.cells.jsonl", "model-４.cells.jsonl",
    "model-5..cells.jsonl", "model-6-cells.jsonl"]
  for name in decoys do
    IO.FS.writeFile (Purelib.System.FilePath.join discovery (System.FilePath.mk name)) "invalid decoy"
  for name in ["cell-01.json", "cell-3_0.json", "cell-４.json", "cell-5..json", "cell-6-json"] do
    IO.FS.writeFile (Purelib.System.FilePath.join model2 (System.FilePath.mk name)) "invalid decoy"
  let sourceManifestPath := Purelib.System.FilePath.join discovery (System.FilePath.mk "manifest.json")
  let sourceModelPath := Purelib.System.FilePath.join discovery (System.FilePath.mk "model-2.cells.jsonl")
  let sourceManifest ← IO.FS.readBinFile sourceManifestPath
  let sourceManifestData : Manifest ← loadJson sourceManifestPath
  let sourceModel ← IO.FS.readBinFile sourceModelPath
  let sourceBad ← IO.FS.readBinFile (Purelib.System.FilePath.join model2 (System.FilePath.mk "cell-10.json"))
  let failure ← try
    discard <| importNumerical discovery selected cellsIdentity
    pure "unexpected success"
  catch
    | .userError message => pure message
    | failure => throw failure
  unless 1 < (Purelib.Data.String.splitOn failure "import model 2, cell 10").length do
    throw (IO.userError s!"discovery did not report the first sorted failure: {failure}")
  let selected2 := Purelib.System.FilePath.join selected (System.FilePath.mk "model-2.cells")
  let firstPath := Purelib.System.FilePath.join selected2 (System.FilePath.mk "cell-1.json")
  let secondPath := Purelib.System.FilePath.join selected2 (System.FilePath.mk "cell-2.json")
  unless (← firstPath.pathExists) && (← secondPath.pathExists) &&
      !(← (Purelib.System.FilePath.join selected2 (System.FilePath.mk "cell-10.json")).pathExists) &&
      !(← (Purelib.System.FilePath.join selected (System.FilePath.mk "model-10.cells.jsonl")).pathExists) do
    throw (IO.userError "discovery did not retain exactly the sorted checked prefix")
  let progress : ImportReport ← loadJson
    (Purelib.System.FilePath.join selected (System.FilePath.mk "import-progress.json"))
  unless progress.models == [1] && progress.cells == 0 do
    throw (IO.userError "discovery progress did not retain the first sorted model")
  let firstBytes ← IO.FS.readBinFile firstPath
  let secondBytes ← IO.FS.readBinFile secondPath
  unless (← IO.FS.readBinFile sourceManifestPath) == sourceManifest &&
      (← IO.FS.readBinFile sourceModelPath) == sourceModel &&
      (← IO.FS.readBinFile (Purelib.System.FilePath.join model2 (System.FilePath.mk "cell-10.json"))) == sourceBad do
    throw (IO.userError "discovery import changed original source files")
  saveJson (Purelib.System.FilePath.join model2 (System.FilePath.mk "cell-10.json")) good
  saveJson (Purelib.System.FilePath.join model2 (System.FilePath.mk "cell-11.json")) good
  let selectedReport ← importNumerical discovery selected cellsIdentity
  unless selectedReport.models == [1, 2, 10] && selectedReport.cells == 4 &&
      (← IO.FS.readBinFile firstPath) == firstBytes && (← IO.FS.readBinFile secondPath) == secondBytes do
    throw (IO.userError "discovery resume changed order, counts or retained checked cells")
  let origin : ImportOrigin ← loadJson (Purelib.System.FilePath.join selected (System.FilePath.mk "import-origin.json"))
  let destinationManifest : Manifest ← loadJson
    (Purelib.System.FilePath.join selected (System.FilePath.mk "manifest.json"))
  unless sameText origin.sourceDirectory (← IO.FS.realPath discovery).toString &&
      origin.sourceManifest == sourceManifestData && origin.destinationManifest == destinationManifest &&
      sameText origin.sourceManifest.sourceIdentity cellsIdentity &&
      sameText origin.destinationManifest.sourceIdentity cellsIdentity do
    throw (IO.userError "discovery import lost its original source or destination identity")
  -- A malformed second cell stops an import after the first cell has been
  -- durably copied.  Repair only this test fixture, then resume that import.
  let malformed := (Purelib.System.FilePath.join directory (System.FilePath.mk ("malformed")))
  let repairedImport := (Purelib.System.FilePath.join directory (System.FilePath.mk ("repaired-import")))
  openStore malformed cellsIdentity
  IO.FS.createDirAll ((Purelib.System.FilePath.join malformed (System.FilePath.mk ("model-0.cells"))))
  let first := cellData (CellModel.exact 0 1
    (Basic.constant 1))
  let second := cellData (CellModel.exact 1 2
    (Basic.constant 1))
  saveJson ((Purelib.System.FilePath.join (Purelib.System.FilePath.join malformed (System.FilePath.mk
    ("model-0.cells"))) (System.FilePath.mk ("cell-0.json")))) first
  saveJson ((Purelib.System.FilePath.join (Purelib.System.FilePath.join malformed (System.FilePath.mk
    ("model-0.cells"))) (System.FilePath.mk ("cell-1.json"))))
    { second with allowance := fractionData (-1) }
  retagImportFixture malformed
  expectImportFailure "import must reject malformed cell" do
    discard <| importNumerical malformed repairedImport cellsIdentity
  unless (← ((Purelib.System.FilePath.join (Purelib.System.FilePath.join repairedImport (System.FilePath.mk
    ("model-0.cells"))) (System.FilePath.mk ("cell-0.json")))).pathExists) &&
      !(← ((Purelib.System.FilePath.join (Purelib.System.FilePath.join repairedImport (System.FilePath.mk
        ("model-0.cells"))) (System.FilePath.mk ("cell-1.json")))).pathExists) do
    throw (IO.userError "failed import did not preserve exactly the checked prefix")
  let firstBefore ← FS.readFile ((Purelib.System.FilePath.join (Purelib.System.FilePath.join repairedImport
    (System.FilePath.mk ("model-0.cells"))) (System.FilePath.mk ("cell-0.json"))))
  saveJson ((Purelib.System.FilePath.join (Purelib.System.FilePath.join malformed (System.FilePath.mk
    ("model-0.cells"))) (System.FilePath.mk ("cell-1.json")))) second
  let completed ← importNumerical malformed repairedImport cellsIdentity
  unless completed.cells == 2 &&
      sameText (← FS.readFile ((Purelib.System.FilePath.join (Purelib.System.FilePath.join repairedImport
        (System.FilePath.mk ("model-0.cells"))) (System.FilePath.mk ("cell-0.json"))))) firstBefore do
    throw (IO.userError "interrupted import did not resume with its checked prefix intact")
  println
    "PASS checked cross-executable numerical import, cold reply/cell reuse, typed identity rejection and \
      interrupted-import recovery; no source-ownership claim imported."

/-- Require exact equality between retained checkpoint bytes and the expected bytes. -/
@[expose] public def requireBytes (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  unless (← IO.FS.readBinFile path) == bytes do
    throw (IO.userError s!"shared JSON changed checkpoint bytes at {path}")

/-- Check real UTF8 byte fixtures and preserve the first file or codec failure. -/
@[expose] def readerSelfTest (directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let path := Purelib.System.FilePath.join directory (System.FilePath.mk "input ü.json")
  let valid := "[\"é\",\"𝄞\",\"\\u0000\"]\n".toUTF8
  IO.FS.writeBinFile path valid
  let values : List String ← loadJson path
  unless @List.beq String ⟨sameText⟩ values ["é", "𝄞", "\u0000"] do
    throw (IO.userError "checkpoint reader changed valid UTF-8 JSON values")
  requireBytes path valid
  let controls : List (ByteArray × Option String) := [
    (ByteArray.mk #[0], some "\u0000"), ("é𝄞".toUTF8, some "é𝄞"), (ByteArray.mk #[0xc0, 0x80], none),
    (ByteArray.mk #[0xed, 0xa0, 0x80], none), (ByteArray.mk #[0xf4, 0x90, 0x80, 0x80], none),
    (ByteArray.mk #[0xe2, 0x82], none), (ByteArray.mk #[0x80], none)]
  for (bytes, expected) in controls do
    IO.FS.writeBinFile path bytes
    match (← (FS.readFile path).toBaseIO), expected with
    | .ok text, some expected =>
        unless sameText text expected && text.toUTF8 == bytes do
          throw (IO.userError "text reader changed valid input bytes")
    | .error (.userError actual), none =>
        let expected := s!"Tried to read file '{path}' containing non UTF-8 data."
        unless sameText actual expected do
          throw (IO.userError "text reader changed invalid UTF-8 diagnostics")
        match (← (loadJson (α := List String) path).toBaseIO) with
        | .error (.userError message) =>
            unless sameText message expected do throw (IO.userError "UTF-8 failure lost precedence")
        | _ => throw (IO.userError "invalid UTF-8 JSON was accepted")
    | _, _ => throw (IO.userError "text reader changed fixture UTF-8 validity")
  let missing := Purelib.System.FilePath.join directory (System.FilePath.mk "missing.json")
  match (← (FS.readFile missing).toBaseIO), (← (loadJson (α := List String) missing).toBaseIO) with
  | .error (.noFileOrDirectory a b c), .error (.noFileOrDirectory x y z) =>
      unless sameText a x && Nat.beq b.toNat y.toNat && sameText c z do
        throw (IO.userError "missing-path error changed")
  | _, _ => throw (IO.userError "missing-path failure was not retained")
  let malformed := "[true,"
  IO.FS.writeBinFile path malformed.toUTF8
  match (← (parseJson (α := List Bool) path.toString malformed).toBaseIO),
      (← (loadJson (α := List Bool) path).toBaseIO) with
  | .error (.userError expected), .error (.userError actual) =>
      unless sameText actual expected do throw (IO.userError "JSON syntax error changed")
  | _, _ => throw (IO.userError "malformed JSON was accepted")
  IO.FS.writeBinFile path "{\"numerator\":false,\"denominator\":false}".toUTF8
  match (← (loadJson (α := FractionData) path).toBaseIO) with
  | .error (.userError actual) =>
      unless sameText actual s!"{path}: IntegrationCheckpoint.FractionData.numerator: String expected" do
        throw (IO.userError "first record codec failure changed")
  | _ => throw (IO.userError "invalid record was accepted")
  println "PASS checkpoint reader UTF-8, path, syntax and first codec-failure controls."

/-- Exercise counter journals and first snapshots through the original file-backed operations.

Check exact-path selection, legacy fallback and ordered failures with real journal
bytes, including invalid UTF-8 and a matching entry without counters. -/
@[expose] def countsSelfTest (directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let path := Purelib.System.FilePath.join directory "counts.json"
  let other := Purelib.System.FilePath.join directory "other.json"
  let legacy := Purelib.System.FilePath.join directory "legacy.json"
  let journal := Purelib.System.FilePath.join directory "profile.jsonl"
  recordCounts path (1 : Nat)
  let first ← IO.FS.readBinFile path
  recordCounts other (9 : Nat)
  recordCounts path (2 : Nat)
  requireBytes path first
  unless (← loadJson (α := Nat) path) == 1 && (← loadCounts (α := Nat) path) == 2 &&
      (← loadCounts (α := Nat) other) == 9 do
    throw (IO.userError "counter journal did not select the latest exact path")
  saveJson legacy (7 : Nat)
  profile directory "ordinary unrelated phase"
  profile directory "{\"countsPath\":false}"
  unless (← loadCounts (α := Nat) legacy) == 7 && (← loadCounts (α := Nat) path) == 2 do
    throw (IO.userError "unrelated phases changed counter selection or legacy fallback")
  let invalid := ByteArray.mk #[0xc0, 0x80]
  IO.FS.writeBinFile journal invalid
  match (← (FS.readFile journal).toBaseIO), (← (loadCounts (α := Nat) path).toBaseIO) with
  | .error (.userError expected), .error (.userError actual) =>
      unless sameText actual expected do throw (IO.userError "journal UTF-8 failure changed")
  | _, _ => throw (IO.userError "invalid journal UTF-8 was accepted")
  let malformed := "{\"phase\":false,\"monotonicMs\":false}"
  IO.FS.writeFile journal (malformed ++ "\nnot json\n")
  match (← (parseJson (α := Profile) journal.toString malformed).toBaseIO),
      (← (loadCounts (α := Nat) path).toBaseIO) with
  | .error (.userError expected), .error (.userError actual) =>
      unless sameText actual expected do throw (IO.userError "first malformed profile failure changed")
  | _, _ => throw (IO.userError "malformed profile was accepted")
  let missing := Json.mkObj [("countsPath", Json.ToJson.toJson path.toString)]
  let envelope : Profile := ⟨jsonText missing, 0, "0", "0", []⟩
  IO.FS.writeFile journal (jsonText envelope ++ "\nnot json\n")
  match missing.getObjVal? "counts", (← (loadCounts (α := Nat) path).toBaseIO) with
  | .error expected, .error (.userError actual) =>
      unless sameText actual s!"{journal}: {expected}" do
        throw (IO.userError "missing matching counts failure changed")
  | _, _ => throw (IO.userError "matching profile without counts was accepted")
  requireBytes path first
  println "PASS counter journal selection, fallback, ordered failures and first snapshot."

/-- Interrupt after publishing the first record. Subsequent processes must reuse it; a missing completed record fails
instead of invoking its producer. -/
@[expose] def sharedJsonChild (directory : System.FilePath) (mode : String) : IO Unit := do
  IO.FS.createDirAll directory
  let objects := (Purelib.System.FilePath.join directory (System.FilePath.mk ("objects")))
  let first := (Purelib.System.FilePath.join directory (System.FilePath.mk ("first.json")))
  let bytes := "{\"value\":1}\n".toUTF8
  if sameText mode "crash" then
    if ← first.pathExists then throw (IO.userError "completed producer called again")
    SharedJson.write objects first bytes
    discard <| (← IO.getStdin).getLine
    throw (IO.userError "shared JSON interruption unexpectedly returned")
  unless sameText mode "resume" || sameText mode "replay" do
    throw (IO.userError "unknown shared JSON child mode")
  requireBytes first bytes
  let second := (Purelib.System.FilePath.join directory (System.FilePath.mk ("second.json")))
  if sameText mode "resume" then SharedJson.write objects second bytes
  requireBytes second bytes
  unless 3 ≤ (← first.metadata).numLinks do
    throw (IO.userError "equal JSON records did not share an immutable object")
  println "PASS shared JSON restart: completed producer not called."

/-- Check immutable JSON sharing, collision handling and interrupted atomic-write recovery.

Verify unchanged retained objects, safe adoption and independent appendable logs. -/
@[expose] def sharedJsonSelfTest (directory : System.FilePath) : IO Unit := do
  if ← directory.pathExists then
    throw (IO.userError "shared JSON self-test requires a fresh directory")
  let executable := (← IO.appPath).toString
  let crash ← interruptPublishedChild #["shared-json-child", directory.toString, "crash"]
    (Purelib.System.FilePath.join directory (System.FilePath.mk "first.json")).pathExists
  unless Nat.beq crash.exitCode.toNat 137 do
    throw (IO.userError s!"shared JSON expected SIGKILL, received {crash.exitCode}")
  for mode in ["resume", "replay"] do
    let output ← Process.output
      { cmd := executable, args := #["shared-json-child", directory.toString, mode] }
    unless Nat.beq output.exitCode.toNat 0 do throw (IO.userError (output.stdout ++ output.stderr))
    IO.print output.stdout
  let objects := (Purelib.System.FilePath.join directory (System.FilePath.mk ("objects")))
  let first := (Purelib.System.FilePath.join directory (System.FilePath.mk ("first.json")))
  let second := (Purelib.System.FilePath.join directory (System.FilePath.mk ("second.json")))
  let oldBytes := "{\"value\":1}\n".toUTF8
  let newBytes := "{\"value\":2}\n".toUTF8
  SharedJson.write objects first newBytes
  requireBytes first newBytes
  requireBytes second oldBytes
  requireBytes (SharedJson.objectPath objects oldBytes) oldBytes
  -- Equal length, unequal bytes deliberately occupy the requested lookup key.
  let collisionBytes := "{\"value\":3}\n".toUTF8
  let collision := SharedJson.objectPath objects collisionBytes
  if let some parent := (Purelib.System.FilePath.parent collision) then IO.FS.createDirAll parent
  IO.FS.writeBinFile collision oldBytes
  let collisionTarget := (Purelib.System.FilePath.join directory (System.FilePath.mk ("collision.json")))
  SharedJson.write objects collisionTarget collisionBytes
  requireBytes collisionTarget collisionBytes
  requireBytes collision oldBytes
  -- Simulate a crash after publishing a temporary inode as an object. Reusing
  -- that pathname must unlink it before writing different bytes.
  let staleTarget := (Purelib.System.FilePath.join directory (System.FilePath.mk ("stale.json")))
  let stale := System.FilePath.mk (staleTarget.toString ++ ".shared-write.pending")
  IO.FS.hardLink (SharedJson.objectPath objects oldBytes) stale
  let staleBytes := "{\"value\":4}\n".toUTF8
  SharedJson.write objects staleTarget staleBytes
  requireBytes staleTarget staleBytes
  requireBytes second oldBytes
  requireBytes (SharedJson.objectPath objects oldBytes) oldBytes
  let adopted := (Purelib.System.FilePath.join directory (System.FilePath.mk ("adopted.json")))
  let adoptBytes := "{\"value\":5}\n".toUTF8
  atomicBytes adopted adoptBytes
  SharedJson.write objects adopted adoptBytes
  requireBytes adopted adoptBytes
  requireBytes (SharedJson.objectPath objects adoptBytes) adoptBytes
  unless 2 ≤ (← adopted.metadata).numLinks do
    throw (IO.userError "existing JSON was not adopted without copying")
  -- The common writer must leave appendable records independent even when
  -- CCL_CHECKPOINT_SHARED_JSON is enabled for the enclosing regression.
  let logA := (Purelib.System.FilePath.join directory (System.FilePath.mk ("a.jsonl")))
  let logB := (Purelib.System.FilePath.join directory (System.FilePath.mk ("b.jsonl")))
  atomicBytes logA oldBytes
  atomicBytes logB oldBytes
  IO.FS.withFile logA .append fun handle => handle.write newBytes
  requireBytes logB oldBytes
  requireBytes logA (oldBytes ++ newBytes)
  println
    "PASS immutable JSON byte equality, collision rejection, atomic replacement, interrupted temporary recovery, \
      adoption and independent append logs."

/-- Run the checkpoint persistence, exact source-boundary and state-threading regression suite. -/
@[expose] def selfTest (directory : System.FilePath) : IO Unit := do
  if ← directory.pathExists then
    throw (IO.userError "checkpoint self-test requires a fresh directory")
  readerSelfTest (Purelib.System.FilePath.join directory (System.FilePath.mk "reader"))
  countsSelfTest (Purelib.System.FilePath.join directory (System.FilePath.mk "counts"))
  sharedJsonSelfTest ((Purelib.System.FilePath.join directory (System.FilePath.mk ("shared-json"))))
  generate ((Purelib.System.FilePath.join directory (System.FilePath.mk ("generated"))))
  checkModel ((Purelib.System.FilePath.join directory (System.FilePath.mk ("generated")))) 0
  let executable := (← IO.appPath).toString
  for mode in ["resume-without-source", "replay"] do
    let output ← Process.output
      { cmd := executable, args := #[mode, ((Purelib.System.FilePath.join directory (System.FilePath.mk
        ("generated")))).toString] }
    unless Nat.beq output.exitCode.toNat 0 do throw (IO.userError (output.stdout ++ output.stderr))
    IO.print output.stdout
  phasedSelfTest ((Purelib.System.FilePath.join directory (System.FilePath.mk ("phased"))))
  cellsSelfTest ((Purelib.System.FilePath.join directory (System.FilePath.mk ("cells"))))
  certifiedCellsSelfTest ((Purelib.System.FilePath.join directory (System.FilePath.mk ("certified-cells"))))
  stateful ((Purelib.System.FilePath.join directory (System.FilePath.mk ("stateful"))))
  certifiedObservationSelfTest ((Purelib.System.FilePath.join directory (System.FilePath.mk ("certified-observation"))))
  partialReply ((Purelib.System.FilePath.join directory (System.FilePath.mk ("partial-reply"))))
  importSelfTest ((Purelib.System.FilePath.join directory (System.FilePath.mk ("import"))))
  println "PASS all checkpoint persistence, state-threading and source-boundary regressions."

end IntegrationCheckpointHarness

open scoped Purelib.Data.Int.Decimal in
/-- Dispatch the requested checkpoint generation, replay, import or regression phase. -/
@[expose] def main (arguments : List String) : IO Unit :=
  match arguments with
  | ["generate", directory] => IntegrationCheckpointHarness.generate directory
  | ["resume-without-source", directory] => IntegrationCheckpointHarness.resumeWithoutSource directory
  | ["phased", directory] => IntegrationCheckpointHarness.phasedSelfTest directory
  | ["phased-child", directory] => IntegrationCheckpointHarness.phasedChild directory
  | ["checked-child", directory] => IntegrationCheckpointHarness.phasedChild directory true
  | ["cells", directory] => IntegrationCheckpointHarness.cellsSelfTest directory
  | ["certified-cells", directory] => IntegrationCheckpointHarness.certifiedCellsSelfTest directory
  | ["certified-cells-child", directory, mode] => IntegrationCheckpointHarness.certifiedCellsChild directory mode
  | ["stateful", directory] => IntegrationCheckpointHarness.stateful directory
  | ["certified-observation", directory] => IntegrationCheckpointHarness.certifiedObservationSelfTest directory
  | ["certified-observation-child", directory, mode] =>
      IntegrationCheckpointHarness.certifiedObservationChild directory mode
  | ["partial-reply", directory] => IntegrationCheckpointHarness.partialReply directory
  | ["import-selftest", directory] => IntegrationCheckpointHarness.importSelfTest directory
  | ["shared-json", directory] => IntegrationCheckpointHarness.sharedJsonSelfTest directory
  | ["shared-json-child", directory, mode] => IntegrationCheckpointHarness.sharedJsonChild directory mode
  | ["selftest", directory] => IntegrationCheckpointHarness.selfTest directory
  | ["check-model", directory, index] =>
      match (Purelib.Data.String.toNat? index) with
      | some index => IntegrationCheckpointHarness.checkModel directory index
      | none => throw (IO.userError "model index must be a natural number")
  | ["cells-child", directory, mode] => IntegrationCheckpointHarness.cellsChild directory mode
  | ["marker-child"] => println s!"marker calibration: {(IntegrationCheckpointHarness.markedSource ()).errorScale.num}"
  | ["replay", directory] => IntegrationCheckpoint.replayOnly directory 8
  | _ => throw (IO.userError
    "usage: integration_checkpoint_harness generate|resume-without-source|phased|cells|certified-cells|\
      certified-observation|stateful|partial-reply|import-selftest|shared-json|selftest|replay DIRECTORY | check-model \
      DIRECTORY INDEX")
