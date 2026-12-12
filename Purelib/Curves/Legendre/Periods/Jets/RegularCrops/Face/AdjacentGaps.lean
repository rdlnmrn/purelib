module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.SelectedGaps

/-! # Primitive gaps on retained parent boundaries -/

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

open ParentOccurrence.CroppedLeaf (EndpointReadings)

namespace FaceBank

variable (kept : RegularCrops located classified regular requests occurrences domains)
variable {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
variable (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
variable (bank : FaceBank kept budgets tolerance positive) (views : EndpointBank kept budgets bank)

variable (banked : ParentBank (kept := kept))

/-- Cache the primitive gap at an actual retained adjacent-parent join. -/
def adjacentGap {sourceName finishName : Named} {start finish : LiftedPoint 2}
    (position : Fin (parents.length - 1))
    (geometry : CenteredPathChain parents (start := start) (finish := finish))
    (roots : RootChain parents sourceName finishName)
    (step : ParentBank.Adjacent (kept := kept) (banked := banked) (position := position)
      (geometry := geometry) (roots := roots)) :=
  selectedGap kept budgets bank views
    (banked.last ⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)⟩).selected
    (banked.first ⟨position.val + 1, Nat.add_lt_of_lt_sub position.isLt⟩).selected step.joined

end FaceBank
end

open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)

namespace FaceBank

/-- The adjacent gap reads the signed original outgoing and incoming endpoint values. -/
theorem adjacentGap_value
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

    (banked : ParentBank (kept := kept))

    {sourceName finishName : Named} {start finish : LiftedPoint 2}
    (position : Fin (parents.length - 1))
    (geometry : CenteredPathChain parents (start := start) (finish := finish))
    (roots : RootChain parents sourceName finishName)
    (step : ParentBank.Adjacent (kept := kept) (banked := banked) (position := position)
      (geometry := geometry) (roots := roots)) :
    (adjacentGap kept budgets bank views banked position geometry roots step).value =
      (selectedReadings kept budgets bank views _
        (banked.last ⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)⟩).selected).2.values 1 -
      (selectedReadings kept budgets bank views _
        (banked.first ⟨position.val + 1, Nat.add_lt_of_lt_sub position.isLt⟩).selected).2.values 0 :=
  selectedGap_value kept budgets bank views _ _ step.joined

/-- An adjacent gap reads the original indexed outgoing and incoming endpoints.

The values retain the two independently selected parent occurrences and their
original face readings.
-/
theorem adjacent_indexed_value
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

    (banked : ParentBank (kept := kept))

    {sourceName finishName : Named} {start finish : LiftedPoint 2}
    (position : Fin (parents.length - 1))
    (geometry : CenteredPathChain parents (start := start) (finish := finish))
    (roots : RootChain parents sourceName finishName)
    (step : ParentBank.Adjacent (kept := kept) (banked := banked) (position := position)
      (geometry := geometry) (roots := roots)) :
    (adjacentGap kept budgets bank views banked position geometry roots step).value =
      (views.entry kept budgets bank _
        (banked.last ⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)⟩).selected.position).values 1 -
      (views.entry kept budgets bank _
        (banked.first ⟨position.val + 1, Nat.add_lt_of_lt_sub position.isLt⟩).selected.position).values 0 :=
  selectedGap_indexed_value kept budgets bank views
    (banked.last ⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)⟩).selected
    (banked.first ⟨position.val + 1, Nat.add_lt_of_lt_sub position.isLt⟩).selected step.joined

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
