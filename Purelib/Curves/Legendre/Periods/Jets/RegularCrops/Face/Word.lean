module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Gap

/-! # Ordered primitive gaps of regular crops

The original nested endpoint readings and internal joins determine each
same-parent primitive gap without re-observation.
-/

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

namespace FaceBank

section

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {sourceStage : Nat} {sourceTargets : CellEndpoints.Targets original sourceStage}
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

variable (kept : RegularCrops located classified regular requests occurrences domains)
variable {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
variable (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
variable (bank : FaceBank kept budgets tolerance positive)

/-- The two existing physical endpoint views at every retained crop occurrence. -/
@[expose] def EndpointBank : Type _ :=
  DependentProduct parents (fun index =>
    DependentProduct (splits.partitionAt index).intervals (fun position =>
      let face := bank.entry kept budgets tolerance positive index position
      PointReadings face.observed.numerics.anchors face.observed.numerics.offsets
        (Preparation.endpointPoints (fragment := (located.fragmentsAt index).fragmentAt position))))

/-- Read one pair of endpoint views from the supplied whole occurrence bank. -/
@[expose] def EndpointBank.entry (views : EndpointBank kept budgets bank) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :=
  DependentProduct.get (splits.partitionAt index).intervals (DependentProduct.get parents views index) position

/-- The existing endpoint-bank factory has the occurrence-indexed reading type. -/
@[expose] def endpoints : EndpointBank kept budgets bank :=
  DependentProduct.ofFn parents (fun index =>
    DependentProduct.ofFn (splits.partitionAt index).intervals (fun position =>
      endpointReadings kept budgets bank index position))

variable (views : EndpointBank kept budgets bank) (banked : ParentBank (kept := kept))
variable (index : Fin parents.length)
variable (position : Fin ((splits.partitionAt index).intervals.length - 1))

/-- Cache the actual primitive gap at one retained internal parent seam. -/
def internalGap :=
  let left := leftSlot index position
  let right := rightSlot index position
  let step := (banked.internal index).val.get position
  step.seam.2.primitiveGap budgets
    (bank.entry kept budgets tolerance positive index left) (bank.entry kept budgets tolerance positive index right)
    (views.entry kept budgets bank index left) (views.entry kept budgets bank index right)

/-- Retain every actual internal gap in the original parent and interval order. -/
def internalGaps :=
  DependentProduct.ofFn parents (fun index =>
    DependentVector.ofFn (fun position => internalGap kept budgets bank views banked index position))

/-- Cache the actual internal gaps of the given controlled value-zero readings. -/
def ValueZeroReadings.internalGaps
    (domains : FaceDomainBank frames faces.regulars)
    (requested requestTarget coefficientTarget : Rational) (requestedPositive : 0 < requested) (minimum : Nat)
    (readings : ValueZeroReadings (localCount := localCount) (located := located)
      (classified := classified) (regular := regular) (occurrences := occurrences)
      domains requested requestTarget coefficientTarget requestedPositive minimum)
    (banked : ParentBank (kept := readings.crops)) :=
  let views := ValueZeroReadings.endpointBank domains requested requestTarget coefficientTarget
    requestedPositive minimum readings
  FaceBank.internalGaps readings.crops readings.budgets readings.faceBank views banked

end

/-- The cached internal gap reads the two original endpoint slots in their given order. -/
theorem internalGap_value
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
    (bank : FaceBank kept budgets tolerance positive)
    (views : EndpointBank kept budgets bank) (banked : ParentBank (kept := kept))
    (index : Fin parents.length)
    (position : Fin ((splits.partitionAt index).intervals.length - 1)) :
    (internalGap kept budgets bank views banked index position).value =
    (views.entry kept budgets bank index (leftSlot index position)).values 1 -
      (views.entry kept budgets bank index (rightSlot index position)).values 0 :=
  ParentOccurrence.CroppedLeaf.Joined.primitiveGap_value _ _ _ _ _ _

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
