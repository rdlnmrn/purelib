module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Joins
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData.Junction.Gap
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.Comparison

/-! # Primitive gaps on retained physical crop joins

Each gap uses the actual signed join and the two previously observed endpoint
views. Both independent primitive banks and their offsets remain in the cache.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

namespace PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence.CroppedLeaf

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData.DomainPrimitives
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells (PrimitiveFragmentCell)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.PrimitiveFragmentCell (RegularRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings (Preparation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.FaceModels (Entry)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {parent : CenteredEdge (Fibre.frameCurve frame) basis}
variable {occurrence : ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
  (sheet := sheet) (targets := targets) parent}
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {localCount : Nat} {target : Rational} {request : LocalRequest parent localCount target}
variable {cuts : List Rational} {partition : AxisPartition 0 1 cuts} {interval : Interval}
variable {domains : FaceDomainBank frames faces.regulars}
variable {fragment : PrimitiveFragmentCell axes parent partition interval}
variable {location : RegularLocation faces.regulars fragment.cell}
variable {retained : RegularRequest domains request fragment location}
variable {rightParent : CenteredEdge (Fibre.frameCurve frame) basis}
variable {rightCount : Nat} {rightTarget : Rational}
variable {rightRequest : LocalRequest rightParent rightCount rightTarget}
variable {rightCuts : List Rational} {rightPartition : AxisPartition 0 1 rightCuts} {rightInterval : Interval}
variable {rightFragment : PrimitiveFragmentCell axes rightParent rightPartition rightInterval}
variable {rightLocation : RegularLocation faces.regulars rightFragment.cell}
variable {rightRetained : RegularRequest domains rightRequest rightFragment rightLocation}
variable {rightOccurrence : ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
  (sheet := sheet) (targets := targets) rightParent}
variable {left : CroppedLeaf occurrence retained} {right : CroppedLeaf rightOccurrence rightRetained}
variable {pointEq : fragment.last = rightFragment.first}
variable {comparison : NamedEquivalent left.upper.sample.certificate.value.name
  rightRetained.sample.certificate.value.name}
variable (joined : Joined left pointEq comparison)

/-- One crop's actual face readings together with views of both physical endpoints. -/
@[expose] def EndpointReadings {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
    (budgets : FaceScalarBudgets basis fragments scalarTarget domains) (leaf : CroppedLeaf occurrence retained) :=
  (face : leaf.FaceReadings budgets tolerance positive) ×
    PointReadings face.observed.numerics.anchors face.observed.numerics.offsets
      (Preparation.endpointPoints (fragment := fragment))

namespace Joined

/-- The transported entry retains the original next crop's selected sheet. -/
theorem entry_sheet : joined.entry.sheet = rightRetained.compared.acquired.entry.sheet := by
  let transported := rightRetained.compared.acquired.entry.castPoint pointEq.symm joined.owner_heq
  have same : joined.entry = transported := eq_of_heq
    (joined.entry_heq.trans (rightRetained.compared.acquired.entry.castPoint_heq pointEq.symm joined.owner_heq).symm)
  exact (congrArg (fun entry => entry.sheet) same).trans
    (rightRetained.compared.acquired.entry.castPoint_sheet pointEq.symm joined.owner_heq)

/-- The outgoing entry on the original left crop domain's selected sheet. -/
@[expose] def leftPrimitiveEntry : Entry retained.compared.shared.models fragment.last left.upper.sample.owner :=
  left.upper.acquired.entry.withSheet retained.compared.acquired.entry.sheet left.upper.sheet_eq.symm

/-- The incoming entry on the original right crop domain's selected sheet. -/
@[expose] def rightPrimitiveEntry : Entry rightRetained.compared.shared.models fragment.last joined.sample.owner :=
  joined.entry.withSheet rightRetained.compared.acquired.entry.sheet joined.entry_sheet

variable {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
variable (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
variable (leftFace : left.FaceReadings budgets tolerance positive)
variable (rightFace : right.FaceReadings budgets tolerance positive)
variable (leftReading : PointReadings leftFace.observed.numerics.anchors leftFace.observed.numerics.offsets
  (Preparation.endpointPoints (fragment := fragment)))
variable (rightReading : PointReadings rightFace.observed.numerics.anchors rightFace.observed.numerics.offsets
  (Preparation.endpointPoints (fragment := rightFragment)))

include pointEq in
/-- Both selected old numerical cells contain the actual common endpoint. -/
theorem covered : Junction.EndInside leftFace.observed.numerics rightFace.observed.numerics leftReading rightReading 1 0
    (finish := fragment.last) :=
  ⟨leftFace.observed.numerics.readingCell_inside leftReading 1 rfl,
    rightFace.observed.numerics.readingCell_inside rightReading 0 pointEq.symm⟩

/-- Cache the actual primitive gap on the given joined endpoint readings. -/
def primitiveGap :=
  Junction.cacheGap left.upper.sample joined.sample (fragment.request_endpoints request).2
    (leftPrimitiveEntry (left := left)) joined.rightPrimitiveEntry joined.joined
    leftFace.observed.numerics rightFace.observed.numerics leftReading rightReading 1 0 rfl pointEq.symm
    (covered (pointEq := pointEq) budgets leftFace rightFace leftReading rightReading) (finish := fragment.last)

/-- The cached gap is the signed difference of the actual endpoint occurrences. -/
theorem primitiveGap_value : (primitiveGap joined budgets leftFace rightFace leftReading rightReading).value =
    leftReading.values 1 - rightReading.values 0 :=
  Junction.CachedGap.value_eq _

/-- Cache the joined primitive gap from the two retained face and endpoint-reading pairs. -/
def endpointGap (leftReadings : EndpointReadings (tolerance := tolerance) (positive := positive) budgets left)
    (rightReadings : EndpointReadings (tolerance := tolerance) (positive := positive) budgets right) :=
  primitiveGap joined budgets leftReadings.1 rightReadings.1 leftReadings.2 rightReadings.2

/-- The cached endpoint gap keeps the signed values of the two given endpoint slots. -/
theorem endpointGap_value
    (leftReadings : EndpointReadings (tolerance := tolerance) (positive := positive) budgets left)
    (rightReadings : EndpointReadings (tolerance := tolerance) (positive := positive) budgets right) :
    (endpointGap joined budgets leftReadings rightReadings).value = leftReadings.2.values 1 -
      rightReadings.2.values 0 :=
  primitiveGap_value joined budgets leftReadings.1 rightReadings.1 leftReadings.2 rightReadings.2

end Joined
end PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence.CroppedLeaf
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
