module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterCircuit.Inputs
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.RegularCrops
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.PaymentProgramme
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.Crops
public import Purelib.Data.Cached
import Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence
import Purelib.Data.Subtype
import Purelib.Curves.Legendre.Periods.Jets.RegularCrops

open Purelib.Data.Rat (AccuracyRequest)
/-! # The actual source assembly and physical mesh of an intrinsic fine circuit

The four fine inputs and their paid execution remain given complete caches.
One source-family build feeds one original meshWord, which already retains
its assembly and signed root chain. The original cropped constructor then
uses that SAME mesh and its genuine fine origins. No old mesh, independent
Owner or regular-success premise is supplied by this construction.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

namespace Steps.Acquisition.Quarter.Circuit.FineInputs.Execution

open Purelib
open Circuit.Execution
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical
open Purelib.Data (Cached)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Riemann.Integration.PreparedDyadicRefinements (AllParentsProper)
open Purelib.Riemann.Meshes
open Purelib.Riemann.RootContinuation.SquareRootTrackEquivalence (ownerRootName)
open Purelib.Riemann.Topology.PreparedRefinementRootChains (RootChain)

variable {site : Fin 2} {parameter : Canonical} {circuit : Transport.Circuit site parameter}
variable {data : (index : Fin 6) →
  Waist.Differential.Bounds.Data site parameter (Specification.Table.forms parameter index)}
variable {row : Fin 6} {accuracy target : AccuracyRequest}
variable {sourceFactories : FineInputs.SourceFactories circuit} {targetFactories : FineInputs.TargetFactories circuit}
variable {kept : FineInputs circuit data row accuracy target sourceFactories targetFactories}
variable (execution : Execution kept)
variable {frame : Paths.Frame parameter} {basis : Differential 1}
variable {modelCount floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {sourcePath : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {sourceTargets : CellEndpoints.Targets sourcePath stage}
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {base : FramedPuncturedGrid (Fibre.frameCurve frame) branches higher}
variable (original : LiftedPuncturedGrid base) (meshTarget : Rational) (meshPositive : 0 < meshTarget)

namespace Mesh

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Riemann.RootContinuation.CoherentRoot.StateCache (Entry)
open Purelib.Riemann.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Riemann.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

set_option genInjectivity false in
/-- The retained fine circuit inputs, execution, lifted grid, frame, basis and source path. -/
structure CircuitInputs where
  /-- The retained fine circuit inputs linked to the supplied fine-input cache. -/
  fineInputs : Cached kept
  /-- The retained paid execution linked to the supplied execution. -/
  retainedExecution : Cached execution
  /-- The retained lifted punctured grid linked to the supplied original grid. -/
  grid : Cached original
  /-- The retained Legendre path frame linked to the supplied frame. -/
  retainedFrame : Cached frame
  /-- The retained hyperelliptic differential basis linked to the supplied basis. -/
  differential : Cached basis
  /-- The retained lifted source path linked to the supplied source path. -/
  path : Cached sourcePath

set_option genInjectivity false in
/-- The retained target schedule, model count, floor, sheet, stage and mesh tolerance. -/
structure ScheduleInputs where
  /-- The retained cell-endpoint targets linked to the supplied source targets. -/
  targets : Cached sourceTargets
  /-- The retained source model count linked to the supplied model count. -/
  count : Cached modelCount
  /-- The retained source preparation floor linked to the supplied floor. -/
  retainedFloor : Cached floor
  /-- The retained branch sheet index linked to the supplied sheet. -/
  retainedSheet : Cached sheet
  /-- The retained target schedule stage linked to the supplied stage. -/
  retainedStage : Cached stage
  /-- The retained mesh target tolerance linked to the supplied target. -/
  targetValue : Cached meshTarget

set_option genInjectivity false in
/-- The original fine inputs, execution, grid, frame, differential and independent requests are retained as data. -/
structure Inputs where
  /-- The retained fine circuit inputs, execution, lifted grid, frame, basis and source path. -/
  circuitData : CircuitInputs (frame := frame) (basis := basis) (sourcePath := sourcePath)
    (kept := kept) (execution := execution) (original := original)
  /-- The retained target schedule, model count, floor, sheet, stage and mesh tolerance. -/
  scheduleData : ScheduleInputs (sourceTargets := sourceTargets) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (stage := stage) (meshTarget := meshTarget)

end

/-- The same four actual original source families and their complete one-call factory on the retained execution. -/
@[expose] def Sources : Type _ :=
  {value : Cache.Sources (circuit := circuit) (firstInput := .inr kept.first)
      (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
      (initial := execution.initial) (secondInput := .inr kept.second) (thirdInput := .inr kept.third)
      (fourthInput := .inr kept.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) execution.paid //
    value = execution.sources (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets)}

/-- One original meshWord retains its own assembly, root chain, refined grid and saved walk on these SAME sources. -/
@[expose] def Word (sources : Sources (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution)) : Type _ :=
  {value : Cache.Sources.MeshWord (circuit := circuit) (firstInput := .inr kept.first)
      (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
      (initial := execution.initial) (secondInput := .inr kept.second) (thirdInput := .inr kept.third)
      (fourthInput := .inr kept.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets)
      (execution := execution.paid) (sources := sources.val) (original := original) //
    value = Cache.Sources.meshWord (circuit := circuit) (firstInput := .inr kept.first)
      (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
      (initial := execution.initial) (secondInput := .inr kept.second) (thirdInput := .inr kept.third)
      (fourthInput := .inr kept.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets)
      (execution := execution.paid) (sources := sources.val) (original := original)}

/-- Original physical crops retain this SAME word and all actual fine origins, requests and domain/comparison caches. -/
@[expose] def Crops {sources : Sources (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution)}
    (word : Word (execution := execution) (original := original) (sources := sources)) : Type _ :=
  {value : Cache.Sources.MeshWord.Cropped (circuit := circuit) (firstFine := kept.first)
      (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
      (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third) (fourthFine := kept.fourth)
      (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor) (sheet := sheet)
      (sourceTargets := sourceTargets) (execution := execution.paid) (sources := sources.val)
      (original := original) (mesh := word.val) (target := meshTarget) (positive := meshPositive) //
    value = Cache.Sources.MeshWord.cropped (circuit := circuit) (firstFine := kept.first)
      (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
      (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third) (fourthFine := kept.fourth)
      (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor) (sheet := sheet)
      (sourceTargets := sourceTargets) (execution := execution.paid) (sources := sources.val)
      (original := original) (mesh := word.val) (target := meshTarget) (positive := meshPositive)}

end Mesh

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Riemann.RootContinuation.CoherentRoot.StateCache (Entry)
open Purelib.Riemann.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Riemann.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

set_option genInjectivity false in
/-- Actual original source, mesh and crop products on the SAME four computed fine inputs and given lifted grid.

The original meshWord owns the unique assembly/root-chain construction.
The later original crop producer reads that exact retained assembly and
its actual fine origins; no old mesh or caller-supplied success is used.
-/
structure Mesh where
  /-- The complete original input/target product without rebuilding any fine input, execution or grid. -/
  inputs : Mesh.Inputs (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
    (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) (original := original)
    (meshTarget := meshTarget)
  /-- The same four original source families and their complete factory receipt. -/
  sourceData : Mesh.Sources (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
    (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution)
  /-- The same meshWord and its whole factory, including the retained assembly and signed root chain. -/
  word : Mesh.Word (execution := execution) (original := original) (sources := sourceData)
  /-- The physical crops with their retained requests, domains and fine-origin occurrence bank. -/
  cropped : Mesh.Crops (execution := execution) (original := original) (meshTarget := meshTarget)
    (meshPositive := meshPositive) (word := word)

end

namespace Mesh

/-- Build one source-family product, one meshWord and its physical crops with all whole factories. -/
def build : Mesh (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
    (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) (original := original)
    (meshTarget := meshTarget) (meshPositive := meshPositive) :=
  let sources := execution.sources (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets)
  let certifiedSources : Sources (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) :=
    Data.Subtype.withEq sources
  let word := Cache.Sources.meshWord (circuit := circuit) (firstInput := .inr kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondInput := .inr kept.second) (thirdInput := .inr kept.third)
    (fourthInput := .inr kept.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets)
    (execution := execution.paid) (sources := sources) (original := original)
  let certifiedWord : Word (execution := execution) (original := original) (sources := certifiedSources) :=
    Data.Subtype.withEq word
  let cropped := Cache.Sources.MeshWord.cropped (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third) (fourthFine := kept.fourth)
    (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor) (sheet := sheet)
    (sourceTargets := sourceTargets) (execution := execution.paid) (sources := sources)
    (original := original) (mesh := word) (target := meshTarget) (positive := meshPositive)
  let inputs : Inputs (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
      (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) (original := original)
      (meshTarget := meshTarget) :=
    ⟨⟨Cached.of kept, Cached.of execution, Cached.of original, Cached.of frame, Cached.of basis,
        Cached.of sourcePath⟩,
      ⟨Cached.of sourceTargets, Cached.of modelCount, Cached.of floor, Cached.of sheet,
        Cached.of stage, Cached.of meshTarget⟩⟩
  let certifiedCrops : Crops (execution := execution) (original := original) (meshTarget := meshTarget)
      (meshPositive := meshPositive) (word := certifiedWord) := Data.Subtype.withEq cropped
  ⟨inputs, certifiedSources, certifiedWord, certifiedCrops⟩

variable {execution original meshTarget meshPositive}
variable (retained : Mesh (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
  (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) (original := original)
    (meshTarget := meshTarget) (meshPositive := meshPositive))

namespace Inputs

variable (inputs : Inputs (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
  (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) (original := original)
  (meshTarget := meshTarget))

/-- The retained fine circuit inputs linked to the supplied fine-input cache. -/
abbrev fineInputs : Cached kept := inputs.circuitData.fineInputs

/-- The retained paid execution linked to the supplied execution. -/
abbrev retainedExecution : Cached execution := inputs.circuitData.retainedExecution

/-- The retained lifted punctured grid linked to the supplied original grid. -/
abbrev grid : Cached original := inputs.circuitData.grid

/-- The retained Legendre path frame linked to the supplied frame. -/
abbrev retainedFrame : Cached frame := inputs.circuitData.retainedFrame

/-- The retained hyperelliptic differential basis linked to the supplied basis. -/
abbrev differential : Cached basis := inputs.circuitData.differential

/-- The retained lifted source path linked to the supplied source path. -/
abbrev path : Cached sourcePath := inputs.circuitData.path

/-- The retained cell-endpoint targets linked to the supplied source targets. -/
abbrev targets : Cached sourceTargets := inputs.scheduleData.targets

/-- The retained source model count linked to the supplied model count. -/
abbrev count : Cached modelCount := inputs.scheduleData.count

/-- The retained source preparation floor linked to the supplied floor. -/
abbrev retainedFloor : Cached floor := inputs.scheduleData.retainedFloor

/-- The retained branch sheet index linked to the supplied sheet. -/
abbrev retainedSheet : Cached sheet := inputs.scheduleData.retainedSheet

/-- The retained target schedule stage linked to the supplied stage. -/
abbrev retainedStage : Cached stage := inputs.scheduleData.retainedStage

/-- The retained mesh target tolerance linked to the supplied target. -/
abbrev targetValue : Cached meshTarget := inputs.scheduleData.targetValue

end Inputs

/-- Read the retained input values as a tuple matching the original input order. -/
@[expose] def Inputs.val
    (inputs : Inputs (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
      (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) (original := original)
      (meshTarget := meshTarget)) :=
  (inputs.fineInputs.value, inputs.retainedExecution.value, inputs.grid.value, inputs.retainedFrame.value,
    inputs.differential.value, inputs.path.value, inputs.targets.value, inputs.count.value,
    inputs.retainedFloor.value, inputs.retainedSheet.value, inputs.retainedStage.value, inputs.targetValue.value)

/-- The input cache preserves the fine inputs, execution, grid, frame, path and independent requests. -/
theorem inputs_eq : retained.inputs.val =
    (kept, execution, original, frame, basis, sourcePath, sourceTargets, modelCount, floor, sheet, stage,
      meshTarget) := by
  change (retained.inputs.fineInputs.value, retained.inputs.retainedExecution.value, retained.inputs.grid.value,
    retained.inputs.retainedFrame.value, retained.inputs.differential.value, retained.inputs.path.value,
    retained.inputs.targets.value, retained.inputs.count.value, retained.inputs.retainedFloor.value,
    retained.inputs.retainedSheet.value, retained.inputs.retainedStage.value, retained.inputs.targetValue.value) = _
  rw [retained.inputs.fineInputs.eq, retained.inputs.retainedExecution.eq, retained.inputs.grid.eq,
    retained.inputs.retainedFrame.eq, retained.inputs.differential.eq, retained.inputs.path.eq,
    retained.inputs.targets.eq, retained.inputs.count.eq, retained.inputs.retainedFloor.eq,
    retained.inputs.retainedSheet.eq, retained.inputs.retainedStage.eq, retained.inputs.targetValue.eq]

/-- The source families are the original one-call producer on this SAME retained fine execution. -/
theorem sourceData_eq : retained.sourceData.val =
    execution.sources (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) := retained.sourceData.property

/-- The complete mesh word is its original producer on the SAME retained sources and original grid. -/
theorem word_eq : retained.word.val = Cache.Sources.meshWord
    (circuit := circuit) (firstInput := .inr kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondInput := .inr kept.second) (thirdInput := .inr kept.third)
    (fourthInput := .inr kept.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets)
    (execution := execution.paid) (sources := retained.sourceData.val) (original := original) := retained.word.property

/-- The crop product is its actual original producer on that SAME given new mesh; no successful crop is an input. -/
theorem cropped_eq : retained.cropped.val = Cache.Sources.MeshWord.cropped
    (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third) (fourthFine := kept.fourth)
    (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor) (sheet := sheet)
    (sourceTargets := sourceTargets) (execution := execution.paid) (sources := retained.sourceData.val)
    (original := original) (mesh := retained.word.val) (target := meshTarget) (positive := meshPositive) :=
  retained.cropped.property

/-- Read the actual original source assembly already retained inside the SAME original meshWord. -/
@[expose] def assembly : Cache.Sources.MeshAssembly
    (circuit := circuit) (firstInput := .inr kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondInput := .inr kept.second) (thirdInput := .inr kept.third)
    (fourthInput := .inr kept.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets)
    (execution := execution.paid) (sources := retained.sourceData.val) := retained.word.val.assembled

/-- The complete assembly is the original assembly of those SAME four retained source families. -/
theorem assembly_eq : retained.assembly.val =
    Cache.Sources.assemble (circuit := circuit) (firstInput := .inr kept.first)
      (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
      (initial := execution.initial) (secondInput := .inr kept.second) (thirdInput := .inr kept.third)
      (fourthInput := .inr kept.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets)
      (execution := execution.paid) (sources := retained.sourceData.val) := retained.assembly.property

/-- Read the SAME complete signed root chain retained by meshWord, including its real empty-return certificate. -/
@[expose] def rootChain :
    let owner := execution.source.owner (kept := kept)
    RootChain retained.assembly.val.geometry.parents (ownerRootName owner.parameterNonzero owner)
      (ownerRootName owner.parameterNonzero owner) := retained.word.val.roots.val

/-- Every assembled parent endpoint lies in the original ambient, by the retained assembly's own factory. -/
theorem parents_inside : ∀ parent ∈ retained.assembly.val.geometry.parents,
    (Cuts.Ambient (Fibre.frameCurve frame)).Contains (parent.edge.point 0) ∧
      (Cuts.Ambient (Fibre.frameCurve frame)).Contains (parent.edge.point 1) :=
  Cache.Sources.MeshAssembly.parents_inside (execution := execution.paid)
    (sources := retained.sourceData.val) (assembled := retained.assembly)

/-- Read the original physical occurrence at every assembled parent without a new origin selection. -/
@[expose] def occurrences : DependentProduct retained.assembly.val.geometry.parents (fun index =>
    Spine.Sources.ParentOccurrence (frame := frame) (basis := basis) (count := modelCount) (floor := floor)
      (sheet := sheet) (targets := sourceTargets)
      (retained.assembly.val.geometry.parents[index.val]'index.isLt)) := retained.cropped.val.2.1.val

/-- The physical occurrence bank is the original fine-origin producer on the actual retained assembly. -/
theorem occurrences_eq : retained.occurrences = Cache.Sources.physicalOccurrences
    (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third) (fourthFine := kept.fourth)
    (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor) (sheet := sheet)
    (sourceTargets := sourceTargets) (execution := execution.paid) (sources := retained.sourceData.val)
    (assembled := retained.assembly) := retained.cropped.val.2.1.property

/-- The actual physical origin of every parent derives its original strict request-width certificate internally. -/
theorem parents_proper : AllParentsProper retained.assembly.val.geometry.parents :=
  Spine.Sources.occurrences_proper retained.assembly.val.geometry.parents retained.occurrences

/-- The paid value-zero preparation on this retained mesh and its original crop owners. -/
@[expose] def Paid (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat) : Type _ :=
  Cache.Sources.MeshWord.ValueZeroPaid (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third) (fourthFine := kept.fourth)
    (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor) (sheet := sheet)
    (sourceTargets := sourceTargets) (execution := execution.paid) (original := original)
    retained.sourceData.val retained.word.val requested positive sourceMinimum requestMinimum

/-- Prepare one paid crop and face bank using this mesh's retained occurrences and domains.

The returned product has the original `ValueZeroPaid.programme_error_lt` comparison and
`ValueZeroPaid.selectedStage` projection on its retained source and face bank. -/
def preparePaid (requested : Rational) (positive : 0 < requested) (sourceMinimum requestMinimum : Nat) :
    retained.Paid requested positive sourceMinimum requestMinimum :=
  Cache.Sources.MeshWord.prepareValueZeroPaid (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third) (fourthFine := kept.fourth)
    (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor) (sheet := sheet)
    (sourceTargets := sourceTargets) (execution := execution.paid) (original := original)
    retained.sourceData.val retained.word.val retained.cropped.val requested positive sourceMinimum requestMinimum

/-- The paid value-zero bank and certified gap cache on this retained mesh. -/
@[expose] def GapData (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat) : Type _ :=
  Cache.Sources.MeshWord.ValueZeroGapData (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third) (fourthFine := kept.fourth)
    (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor) (sheet := sheet)
    (sourceTargets := sourceTargets) (execution := execution.paid) (original := original)
    retained.sourceData.val retained.word.val requested positive sourceMinimum requestMinimum

/-- Prepare one paid bank and its certified closed-gap cache on this mesh. -/
def prepareGapData (requested : Rational) (positive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (zero : basis.exponent = 0) (row : Jets.Source.Row) :
    retained.GapData requested positive sourceMinimum requestMinimum :=
  Cache.Sources.MeshWord.prepareValueZeroGapData (circuit := circuit) (firstFine := kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondFine := kept.second) (thirdFine := kept.third) (fourthFine := kept.fourth)
    (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor) (sheet := sheet)
    (sourceTargets := sourceTargets) (execution := execution.paid) (original := original)
    retained.sourceData.val retained.word.val retained.cropped.val requested positive sourceMinimum requestMinimum
    zero row

end Mesh

end Steps.Acquisition.Quarter.Circuit.FineInputs.Execution

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel

end
