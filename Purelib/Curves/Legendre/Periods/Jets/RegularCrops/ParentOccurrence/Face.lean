module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.ParentOccurrence.Source
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.Endpoints.CommonReadings.PrimitiveJumps
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.ScalarBudgets
public import Purelib.Curves.Legendre.Periods.Jets.Source.Observations.Primitive
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Prepared.Primitive
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
public import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests.Covered
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive.Restriction

open Purelib.Roots.Coherent

/-! # Shared numerical readings on a retained physical crop

The original crop supplies both face endpoints and their actual connector
geometry. One preparation selects a common mesh before the two connector
requests and one shared reading bank are acquired. The resulting primitive
jumps retain both endpoint roles and their actual combined error charge.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

namespace PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence.CroppedLeaf

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank (FaceScalarBudgets)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells (PrimitiveFragmentCell)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.PrimitiveFragmentCell (RegularRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open PrimitiveFragmentCell.RegularRequest.UpperEndpoint
open Purelib.Curves.Legendre.Periods
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels (ParentCache)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {sourceStage : Nat} {sourceTargets : CellEndpoints.Targets original sourceStage}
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
variable (leaf : CroppedLeaf occurrence retained)
variable {fragments : Nat} {scalarTarget : Rational}
variable (budgets : FaceScalarBudgets basis fragments scalarTarget domains)

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)
open Purelib.Curves.Hyperelliptic.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

/-- The common numerical preparation, requests, readings and primitive jumps for one original crop.

Both connector paths start from the retained face entries. The common mesh
pays for their parent splits and the actual physical split before either
numerical request or shared reading is constructed.
-/
structure FaceReadings (tolerance : Rational) (positive : 0 < tolerance) where
  /-- The shared common-reading preparation on the traced lower and upper connector parent caches. -/
  prepared : CommonReadings.Preparation
    (lowerParents := ParentCache.build
      (CoveredTracedPath.build retained.compared.acquired.inward.path
        retained.compared.acquired.inward.within
        (retained.compared.acquired.pointFrame.owners retained.compared.acquired.selected.index))
      basis sheet)
    (upperParents := ParentCache.build
      (CoveredTracedPath.build leaf.upper.acquired.outward.path leaf.upper.acquired.outward.within
        (leaf.upper.acquired.faceFrame.owners leaf.upper.acquired.entry.sheet))
      basis sheet)
    (scalar := retained.compared.scalarBudget budgets) tolerance positive
  /-- The paired lower and upper numerical requests built on the retained preparation. -/
  requested : CommonReadings.Requests (prepared := prepared) (lowerEq := rfl) (lowerParentsEq := rfl)
    (lowerSelection := retained.compared.acquired.faceFrame.select
      (CoveredTracedPath.build retained.compared.acquired.inward.path
        retained.compared.acquired.inward.within
        (retained.compared.acquired.pointFrame.owners retained.compared.acquired.selected.index)).traced.finishOwner)
    (lowerSelectionEq := rfl) (forwardEq := rfl) (upperParentsEq := rfl)
    (upperSelection := leaf.upper.acquired.pointFrame.select
      (CoveredTracedPath.build leaf.upper.acquired.outward.path leaf.upper.acquired.outward.within
        (leaf.upper.acquired.faceFrame.owners leaf.upper.acquired.entry.sheet)).traced.finishOwner)
    (upperSelectionEq := rfl)
  /-- The shared numerical and primitive readings acquired from the paired requests. -/
  observed : CommonReadings.Readings (requested := requested)
  /-- The primitive endpoint jumps and error bounds derived from the shared readings. -/
  jumps : observed.PrimitiveJumps

end

/-- Construct one common reading and primitive-jump bank on the given physical crop.

Each numerical request retains its supplied traced path, parent cache and
selection in the original `Numerical.ofPrepared` result. The common
preparation and both requests consume the same locally bound input caches.
-/
def faceReadings (tolerance : Rational) (positive : 0 < tolerance) : leaf.FaceReadings budgets tolerance positive :=
  let lower := CoveredTracedPath.build retained.compared.acquired.inward.path
    retained.compared.acquired.inward.within
    (retained.compared.acquired.pointFrame.owners retained.compared.acquired.selected.index)
  let upper := CoveredTracedPath.build leaf.upper.acquired.outward.path leaf.upper.acquired.outward.within
    (leaf.upper.acquired.faceFrame.owners leaf.upper.acquired.entry.sheet)
  let lowerParents := ParentCache.build lower basis sheet
  let upperParents := ParentCache.build upper basis sheet
  let lowerSelection := retained.compared.acquired.faceFrame.select lower.traced.finishOwner
  let upperSelection := leaf.upper.acquired.pointFrame.select upper.traced.finishOwner
  let prepared := CommonReadings.Preparation.build (lowerParents := lowerParents) (upperParents := upperParents)
    (scalar := retained.compared.scalarBudget budgets) tolerance positive
  let requested := CommonReadings.Requests.build (prepared := prepared) (lowerEq := rfl) (lowerParentsEq := rfl)
    (lowerSelection := lowerSelection) (lowerSelectionEq := rfl) (forwardEq := rfl)
    (upperParentsEq := rfl) (upperSelection := upperSelection) (upperSelectionEq := rfl)
  let observed := CommonReadings.Readings.build (requested := requested)
  ⟨prepared, requested, observed, CommonReadings.Readings.PrimitiveJumps.build observed⟩

/-- The actual face replacement and the original value-zero crop satisfy their combined finite bound.

The source and request use the same original parent patch. The result
consumes the supplied restriction cache and the actual shared readings;
both primitive endpoint jumps and the separate numerical tolerance remain
in the resulting charge.
-/
theorem face_valueZero_error_le {tolerance : Rational} {positive : 0 < tolerance}
    (face : leaf.FaceReadings budgets tolerance positive) {sourceFloor : Nat}
    {sourceCovered : (request.patch.neighborhood localCount).box.Contains (parent.edge.point 1)}
    (source : PreparedParent request.patch localCount sourceFloor sourceCovered sourceTargets)
    (zero : basis.exponent = 0) (row : Row)
    (models : PreparedParent.CroppedModels source row interval.lower interval.upper) :
    Norm.Basic.normSq ((face.requested.lowerRequest.integralSample + face.requested.upperRequest.integralSample) -
      (models.cell 0).integralSample) ≤
      2 * (2 * (face.jumps.bound + tolerance) +
        2 * (source.preparation.query.valueZero_primitiveComparison frame basis zero
          (source.primitiveView request.patchPrimitive)).bound * (interval.upper - interval.lower) ^ 2) := by
  let comparison := source.preparation.query.valueZero_primitiveComparison frame basis zero
    (source.primitiveView request.patchPrimitive)
  have sourceBound := comparison.restricted_integral_error_le (models.channelCache 0)
    fragment.lower_inside fragment.upper_inside
  have point (input : Rational) :
      (Primitive.spatialPrimitive source.preparation.cell.models.valueZero.model
        (source.primitiveView request.patchPrimitive).primitive.value).eval (Cast.Path.ofCoordinate input) =
        request.request.model.primitive.value.eval (parent.edge.point input) := by
    rewrite [source.primitiveView_value, request.patchPrimitive_value,
      Primitive.spatialPrimitive, Polynomial.Dense.Gaussian.Substitution.Composition.eval_compose,
      Primitive.coordinate_eval]
    congr 1
    change source.preparation.cell.models.valueZero.model.point input = parent.edge.point input
    exact (source.preparation.cell.models.cell_point 0 input).trans (source.queryPoint_eq input)
  have valueEq := source.preparation.query.valueZero_primitiveComparison_value frame basis zero
    (source.primitiveView request.patchPrimitive)
  change Norm.Basic.normSq (comparison.value.eval (Cast.Path.ofCoordinate interval.upper) -
    comparison.value.eval (Cast.Path.ofCoordinate interval.lower) - (models.cell 0).integralSample) ≤ _ at sourceBound
  rewrite [valueEq, point interval.upper, point interval.lower, ← fragment.last_eq, ← fragment.first_eq] at sourceBound
  have faceBound := face.jumps.replacement_le
  have decomposition : (face.requested.lowerRequest.integralSample + face.requested.upperRequest.integralSample) -
      (models.cell 0).integralSample =
    (request.request.model.primitive.value.eval fragment.last -
      request.request.model.primitive.value.eval fragment.first - (models.cell 0).integralSample) -
    (request.request.model.primitive.value.eval fragment.last -
      request.request.model.primitive.value.eval fragment.first -
        (face.requested.lowerRequest.integralSample + face.requested.upperRequest.integralSample)) := by ring1
  rewrite [decomposition]
  exact (Norm.Bounds.normSq_sub_le_two _ _).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct sourceBound faceBound) (by decide)).trans_eq (by ring1))

/-- Compare the crop with a source on the same covered parent under its retained patch equality.

The equality transports the original request primitive to the source patch;
it does not reconstruct either preparation or its restricted models.
-/
theorem face_valueZero_of_patch {tolerance : Rational} {positive : 0 < tolerance}
    (face : leaf.FaceReadings budgets tolerance positive) {sourceFloor : Nat}
    {patch : PreparedPatch parent}
    {sourceCovered : (patch.neighborhood localCount).box.Contains (parent.edge.point 1)}
    (source : PreparedParent patch localCount sourceFloor sourceCovered sourceTargets)
    (same : request.patch = patch) (zero : basis.exponent = 0) (row : Row)
    (models : PreparedParent.CroppedModels source row interval.lower interval.upper) :
    let primitive := Eq.mp (congrArg (fun patch =>
      Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive.PrimitiveModel (patch.neighborhood localCount)
        request.request.index (Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples.differentialNumerator
          basis)) same)
      request.patchPrimitive
    Norm.Basic.normSq ((face.requested.lowerRequest.integralSample + face.requested.upperRequest.integralSample) -
      (models.cell 0).integralSample) ≤
      2 * (2 * (face.jumps.bound + tolerance) +
        2 * (source.preparation.query.valueZero_primitiveComparison frame basis zero
          (source.primitiveView primitive)).bound * (interval.upper - interval.lower) ^ 2) := by
  cases same
  exact leaf.face_valueZero_error_le budgets face source zero row models

end PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence.CroppedLeaf

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
