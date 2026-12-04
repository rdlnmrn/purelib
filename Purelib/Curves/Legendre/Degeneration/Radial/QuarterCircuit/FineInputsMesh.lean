module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterCircuit.Inputs
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.RegularCrops
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.PaymentProgramme
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.Crops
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

/-- The original fine inputs, execution, grid, frame, differential and independent requests are retained as data. -/
@[expose] def Inputs : Type _ :=
  {value : FineInputs circuit data row accuracy target sourceFactories targetFactories × Execution kept ×
      LiftedPuncturedGrid base × Paths.Frame parameter × Differential 1 ×
      LiftedPath 2 baseStart baseFinish × CellEndpoints.Targets sourcePath stage × Nat × Nat × Fin 2 × Nat × Rational //
    value =
      (kept, execution, original, frame, basis, sourcePath, sourceTargets, modelCount, floor, sheet, stage, meshTarget)}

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

/-- Actual original source, mesh and crop products on the SAME four computed fine inputs and given lifted grid.

The original meshWord owns the unique assembly/root-chain construction.
The later original crop producer reads that exact retained assembly and
its actual fine origins; no old mesh or caller-supplied success is used.
-/
@[expose] def Mesh : Type _ :=
  Mesh.Inputs (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
      (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) (original := original)
      (meshTarget := meshTarget) ×
    Σ sources : Mesh.Sources (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
        (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution),
      Σ word : Mesh.Word (execution := execution) (original := original) (sources := sources),
        Mesh.Crops (execution := execution) (original := original) (meshTarget := meshTarget)
          (meshPositive := meshPositive) (word := word)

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
    Data.Subtype.withEq
      (kept, execution, original, frame, basis, sourcePath, sourceTargets, modelCount, floor, sheet, stage, meshTarget)
  let certifiedCrops : Crops (execution := execution) (original := original) (meshTarget := meshTarget)
      (meshPositive := meshPositive) (word := certifiedWord) := Data.Subtype.withEq cropped
  ⟨inputs, certifiedSources, certifiedWord, certifiedCrops⟩

variable {execution original meshTarget meshPositive}
variable (retained : Mesh (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
  (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) (original := original)
    (meshTarget := meshTarget) (meshPositive := meshPositive))

/-- Read the complete original input/target product without rebuilding any fine input, execution or grid. -/
@[expose] def inputs : Inputs (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
    (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) (original := original)
      (meshTarget := meshTarget) := retained.1

/-- The input cache preserves the fine inputs, execution, grid, frame, path and independent requests. -/
theorem inputs_eq : retained.inputs.val =
    (kept, execution, original, frame, basis, sourcePath, sourceTargets, modelCount, floor, sheet, stage, meshTarget) :=
  retained.inputs.property

/-- Read the same four original source families and their complete factory receipt. -/
@[expose] def sourceData : Sources (frame := frame) (basis := basis) (modelCount := modelCount) (floor := floor)
    (sheet := sheet) (sourceTargets := sourceTargets) (execution := execution) := retained.2.1

/-- The source families are the original one-call producer on this SAME retained fine execution. -/
theorem sourceData_eq : retained.sourceData.val =
    execution.sources (frame := frame) (basis := basis) (modelCount := modelCount)
      (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets) := retained.sourceData.property

/-- Read the same meshWord and its whole factory, including the retained assembly and signed root chain. -/
@[expose] def word : Word (execution := execution) (original := original) (sources := retained.sourceData) :=
  retained.2.2.1

/-- The complete mesh word is its original producer on the SAME retained sources and original grid. -/
theorem word_eq : retained.word.val = Cache.Sources.meshWord
    (circuit := circuit) (firstInput := .inr kept.first)
    (sourceOwner := execution.source.owner (kept := kept)) (agreement := execution.source.agreement (kept := kept))
    (initial := execution.initial) (secondInput := .inr kept.second) (thirdInput := .inr kept.third)
    (fourthInput := .inr kept.fourth) (frame := frame) (basis := basis) (modelCount := modelCount)
    (floor := floor) (sheet := sheet) (sourceTargets := sourceTargets)
    (execution := execution.paid) (sources := retained.sourceData.val) (original := original) := retained.word.property

/-- Read the physical crops with their retained requests, domains and fine-origin occurrence bank. -/
@[expose] def cropped : Crops (execution := execution) (original := original) (meshTarget := meshTarget)
    (meshPositive := meshPositive) (word := retained.word) := retained.2.2.2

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
    (execution := execution.paid) (sources := retained.sourceData.val) := retained.word.val.2.2.1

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
      (ownerRootName owner.parameterNonzero owner) := retained.word.val.2.2.2.1.val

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
