module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Word

/-! # Endpoint readings on retained parent boundaries -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank
open Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh (CoveredParents)
open Purelib.Curves.Legendre.Periods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives.SharedPrimitiveValues (atPoint)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents)
open ParentOccurrence.CroppedLeaf (EndpointReadings)

section

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} {splits : PrimitiveSplits axes parents}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat} {target : Rational} {requests : RequestedParents localCount target parents}
variable {occurrences : DependentProduct parents (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt))}
variable {domains : FaceDomainBank frames faces.regulars}
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)

open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings (Preparation)

namespace FaceBank

variable (kept : RegularCrops located classified regular requests occurrences domains)
variable {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
variable (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
variable (bank : FaceBank kept budgets tolerance positive) (views : EndpointBank kept budgets bank)
variable (index : Fin parents.length)

/-- Reindex an actual face and both endpoint views together to the selected original crop. -/
def selectedReadings (selected : Selected kept index) :
    EndpointReadings (tolerance := tolerance) (positive := positive) budgets selected.leaf :=
  Eq.mpr (congrArg (EndpointReadings (tolerance := tolerance) (positive := positive) budgets) selected.leaf_eq)
    ⟨bank.entry kept budgets tolerance positive index selected.position,
      views.entry kept budgets bank index selected.position⟩

variable (banked : ParentBank (kept := kept))

/-- Select both original boundary crop readings at every retained parent occurrence. -/
def boundaryReadings :=
  DependentProduct.ofFn parents (fun index =>
    (selectedReadings kept budgets bank views index (banked.last index).selected,
      selectedReadings kept budgets bank views index (banked.first index).selected))

/-- Select actual boundary reading pairs from the given controlled value-zero bank. -/
def ValueZeroReadings.boundaryReadings
    (domains : FaceDomainBank frames faces.regulars)
    (requested requestTarget coefficientTarget : Rational) (requestedPositive : 0 < requested) (minimum : Nat)
    (readings : ValueZeroReadings (localCount := localCount) (located := located)
      (classified := classified) (regular := regular) (occurrences := occurrences)
      domains requested requestTarget coefficientTarget requestedPositive minimum)
    (banked : ParentBank (kept := readings.crops)) :=
  let views := ValueZeroReadings.endpointBank domains requested requestTarget coefficientTarget
    requestedPositive minimum readings
  FaceBank.boundaryReadings readings.crops readings.budgets readings.faceBank views banked

end FaceBank
end

namespace FaceBank

/-- Reading a scalar commutes with reindexing a dependent record along equality. -/
private theorem read_reindex {α : Type u} {Reading : α → Type v}
    (read : (key : α) → Reading key → Canonical) {before after : α}
    (same : after = before) (reading : Reading before) :
    read after (Eq.mpr (congrArg Reading same) reading) = read before reading := by
  cases same
  rfl

/-- A selected endpoint view reads the original indexed endpoint value. -/
theorem selectedReadings_value
    {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
    {count floor : Nat} {sheet : Fin 2}
    {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
    {targets : CellEndpoints.Targets original stage}
    {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
    {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
    {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
    {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
    {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} {splits : PrimitiveSplits axes parents}
    {located : LocatedPrimitiveSplits axes splits}
    {classified : LocatedPrimitiveSplits.Classifications faces located}
    {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
    {localCount : Nat} {target : Rational} {requests : RequestedParents localCount target parents}
    {occurrences : DependentProduct parents (fun index =>
      ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
        (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt))}
    {domains : FaceDomainBank frames faces.regulars}
    (kept : RegularCrops located classified regular requests occurrences domains)
    {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
    (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
    (bank : FaceBank kept budgets tolerance positive) (views : EndpointBank kept budgets bank)
    (index : Fin parents.length) (selected : Selected kept index) (slot : Fin 2) :
    (selectedReadings kept budgets bank views index selected).2.values slot =
      (views.entry kept budgets bank index selected.position).values slot := by
  let Leaf := kept.Leaf index selected.position
  let Readings : Leaf → Type _ := EndpointReadings (tolerance := tolerance) (positive := positive) budgets
  let read (leaf : Leaf) (reading : Readings leaf) : Canonical := reading.2.values slot
  let originalLeaf : Leaf := kept.leaf index selected.position
  let originalReadings : Readings originalLeaf :=
    ⟨bank.entry kept budgets tolerance positive index selected.position,
      views.entry kept budgets bank index selected.position⟩
  exact @read_reindex Leaf Readings read originalLeaf selected.leaf selected.leaf_eq originalReadings

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
