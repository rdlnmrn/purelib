module
import Purelib.Algebra.NatCast
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Monotonicity
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Bounds

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.LinearAlgebra.Grid.Offsets
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Integration.Rectangular.RectangularPrimitiveGluing
import Purelib.Integration.Rectangular.RectangularPrimitiveModels
import Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentSums
public import Purelib.Integration.Polynomial.Rectangle.Accuracy.Fragment
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.RectangularCommonMesh
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Roots.OwnerTraceReadings
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Curves.Hyperelliptic.Readings.RectangularExteriorBoundary
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.Ring

open Purelib.Integration.Rectangular

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Approximation.Rational

open Purelib.Approximation.Rational.Budget

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration.Polynomial.Rectangle.Accuracy

open Purelib.Polynomial.Dense.Gaussian.Bounds.Box


open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Readings

public section

/-!
# Requested accuracy of actual prepared mesh-fragment sums

The fixed enclosing-face majorants dominate every retained fragment. One
computed residual index pays their analytic errors; ownership has its own
computed tolerance. The estimate includes the complete fragment count.
-/

section

open Purelib.Algebra

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Normalization.RegularFaceInverseModels
open Purelib.Approximation.InverseRootPolynomial
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (GridCuts SegmentPiece SegmentSplit)
open Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting (ParentSplits PreparedSplitMesh)
open Purelib.Integration.Rectangular.RectangularPrimitiveModels (Primitives)
open Purelib.Integration.Rectangular.RectangularPrimitiveGluing (PrimitiveAnchors)
open Purelib.Integration.Rectangular.RectangularPrimitiveAccuracy (GridPrimitiveAccuracy)
open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives (SharedPrimitiveValues)
open Purelib.Integration.Polynomial.Rectangle.Accuracy.Fragment (FragmentAccuracy)
open Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels (RectangularPatch)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings (FragmentBounds)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentSums (FragmentReadings SplitReadings FragmentSum)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Integration.Rectangular.PrimitiveEdgeComparison (PrimitiveOverlapBounds)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest RequestedParents)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)
open Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests (ControlledSumRequest IndicesAbove)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Basic (normSq_nonneg)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Approximation.Rational.Budget.Aggregate (countCoordinate countCoordinate_eq)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {face :
    RegularFace bank} {models :
    FaceModels frames face}
  {sheet : Fin 2} {columns rows : Nat} {geometry : Geometry
    columns rows}
  {patch : RectangularPatch models.bounds (models.frame.owners sheet)
    geometry}
  {differential : Differential genus} {bounds :
    FragmentBounds patch differential}
  {globalBounds : PrimitiveOverlapBounds face.clearance
    (PreparedPrimitiveSamples.differentialNumerator differential)}
  {fragments : Nat} {tolerance : Coordinate}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentAccuracy

/-- At any later model stage, the original retained residual is bounded by the minimum-stage quarter-radius. -/
theorem uniform_residual {polynomial : InverseRootPolynomial.Polynomial} {box : Box}
  (model : Model polynomial box)
    {minimum index : Nat} (later : minimum ≤ index) :
    quarterRadius model.bound index ≤ quarterRadius (1 / 16) minimum :=
  (quarterRadius_antitone model.bound_nonnegative later).trans (by
    simp only [quarterRadius_eq_mul_pow]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct model.bound_sixteenth
      (Arithmetic.pow_nonneg_direct (by decide) minimum))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentAccuracy

section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings.FragmentBounds

/-- Every local cached numerator bound is dominated by the same enclosing face calculation; the inverse ceiling is
unchanged by restriction. -/
theorem product_le {numeratorPolynomial : InverseRootPolynomial.Polynomial}
    (bounds : FragmentBounds patch differential (numeratorPolynomial := numeratorPolynomial))
    (globalBounds : PrimitiveOverlapBounds face.clearance
      numeratorPolynomial)
    (column : Fin (columns + 1)) (row : Fin (rows + 1)) :
    bounds.numerator column row * bounds.inverse ≤ globalBounds.numeratorUpper * globalBounds.inverseUpper := by
  have numeratorLe : bounds.numerator column row ≤ globalBounds.numeratorUpper := by
    rw [bounds.numerator_eq, globalBounds.numeratorUpper_eq]
    exact (Monotonicity.denseHornerNormBounds_le_of_refines _ (patch.cell_refines
      column row)).1
  have inverseEq : bounds.inverse = globalBounds.inverseUpper := bounds.inverse_eq.trans
    globalBounds.inverseUpper_eq.symm
  rw [inverseEq]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct numeratorLe globalBounds.inverseUpper_positive.le

/-- The actual polynomial numerator and two residual floors pay half the retained per-fragment allowance.

The source residual bound is the original numerical model's quarter-radius
payment at its actual source floor. It is not an increment-error hypothesis.
-/
theorem residualCharge_accurate {numeratorPolynomial : InverseRootPolynomial.Polynomial}
    (bounds : FragmentBounds patch differential (numeratorPolynomial := numeratorPolynomial))
    {globalBounds : PrimitiveOverlapBounds face.clearance numeratorPolynomial}
    (budget : Fragment.FragmentAccuracy globalBounds columns fragments tolerance)
    {first last : InverseRootPolynomial.Gaussian}
    (piece : SegmentPiece geometry first last)
    {sourceResidual : Coordinate}
    (sourceLe : sourceResidual ≤ quarterRadius (1 / 16) budget.minimumIndex) :
    2 * bounds.residualCharge piece sourceResidual budget.grid.index < budget.perFragment / 2 := by
  let residual := quarterRadius (1 / 16) budget.minimumIndex
  have residualNonnegative : 0 ≤ residual := quarterRadius_nonneg (by decide +kernel) _
  have left := FragmentAccuracy.uniform_residual (patch.transported.cell
    piece.column piece.row).model (budget.grid_ge.trans (Nat.le_add_right _ 2))
  have productNonnegative : 0 ≤ bounds.numerator piece.column piece.row * bounds.inverse :=
    Arithmetic.mul_nonneg_direct (bounds.atCell piece.column piece.row).numeratorUpper_nonnegative
      (bounds.atCell piece.column piece.row).inverseUpper_positive.le
  have globalNonnegative := Arithmetic.mul_nonneg_direct
    globalBounds.numeratorUpper_nonnegative globalBounds.inverseUpper_positive.le
  have movement := Rational.Box.normSq_sub_le_diagonalSq
    ((patch.cell_refines piece.column piece.row).contains piece.last_inside)
    ((patch.cell_refines piece.column piece.row).contains piece.first_inside)
  have weightBound := Arithmetic.mul_le_mul_direct (bounds.product_le globalBounds piece.column piece.row)
    movement (Data.Gaussian.Norm.Basic.normSq_nonneg _) globalNonnegative
  have factorBound := Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add left sourceLe)
    (by decide : (0 : Coordinate) ≤ 12)
  have bound := Arithmetic.mul_le_mul_direct factorBound weightBound
    (Arithmetic.mul_nonneg_direct productNonnegative (Data.Gaussian.Norm.Basic.normSq_nonneg _))
    (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg residualNonnegative residualNonnegative))
  have charged : bounds.residualCharge piece sourceResidual budget.grid.index ≤
      24 * residual * (globalBounds.numeratorUpper * globalBounds.inverseUpper) * face.cell.box.diagonalSq := by
    exact (by
      unfold FragmentBounds.residualCharge
      ring1 : bounds.residualCharge piece sourceResidual budget.grid.index = _).trans_le
        (bound.trans_eq (by change 12 * (residual + residual) * _ = _; ring1))
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct charged (by
      decide : (0 : Coordinate) ≤ 2)).trans_lt
    ((by ring1 : 2 * (24 * residual * (globalBounds.numeratorUpper * globalBounds.inverseUpper) *
      face.cell.box.diagonalSq) =
      48 * residual * (globalBounds.numeratorUpper * globalBounds.inverseUpper) * face.cell.box.diagonalSq).trans_lt
        budget.analytic_accurate)

/-- The original requested fragment charge is less than half its retained per-fragment budget. -/
theorem charge_accurate
  (bounds : FragmentBounds patch differential)
    (budget : Fragment.FragmentAccuracy globalBounds columns fragments tolerance)
    {parent : CenteredEdge curve differential} (piece :
      SegmentPiece geometry (parent.edge.point 0) (parent.edge.point 1))
    {count : Nat} {target : Coordinate} (request : LocalRequest parent
      count target)
    (later : budget.minimumIndex ≤ request.request.index) :
    2 * bounds.charge piece request budget.grid.index < budget.perFragment / 2 := by
  exact bounds.residualCharge_accurate budget piece
    (FragmentAccuracy.uniform_residual request.neighborhood.base.model later)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings.FragmentBounds

end

variable {budget : FragmentAccuracy globalBounds columns
  fragments tolerance}
  {primitives : Primitives
    (RectangularSheetGauge.Transitions.oriented (patch.sheets.refine
    budget.grid.index).transitions (patch.sheets.refine budget.grid.index).gauge)
    (PreparedPrimitiveSamples.differentialNumerator differential)}
  {anchors : PrimitiveAnchors primitives} {offsets :
    LinearAlgebra.Grid.Offsets anchors.edges}
  {cuts : GridCuts geometry} {meshParents : List
    (CenteredEdge curve differential)} {extra : List
    InverseRootPolynomial.Gaussian}
  {mesh : PreparedSplitMesh cuts meshParents extra}
  {readings : SharedPrimitiveValues anchors offsets
    mesh.mesh.surface} {count : Nat} {target : Coordinate}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentSums.FragmentReadings

/-- The retained fragment charges meet their original count-weighted budget.

Each cached charge obeys the same per-fragment ceiling. The original finite
list or split count adds those ceilings without changing any selected reading. -/
theorem chargeSum_le
    {parent : CenteredEdge curve differential} {request :
      LocalRequest parent count target}
    {pieces : List (SegmentPiece geometry (parent.edge.point 0) (parent.edge.point 1))}
    (entries : FragmentReadings (gridRequest := budget.grid) bounds readings request pieces)
    (later : budget.minimumIndex ≤ request.request.index) :
    entries.chargeSum ≤ Aggregate.countCoordinate pieces.length * budget.perFragment := by
  rw [Aggregate.countCoordinate_eq]
  induction entries with
  | nil => change (0 : Coordinate) ≤ 0 * budget.perFragment; rw [Fraction.Field.zero_mul_direct]
  | @cons piece pieces reading tail ih =>
      have charged : reading.charge < budget.perFragment := by
        rw [reading.charge_eq]
        exact (Arithmetic.add_lt_add_direct budget.ownership_accurate (bounds.charge_accurate budget
          piece request later)).trans_eq (by
          rw [show budget.perFragment / 2 + budget.perFragment / 2 = (budget.perFragment / 2) * 2 by ring1]
          exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
      exact (add_le_add charged.le ih).trans_eq (by
        simp only [List.length_cons, NatCast.add, Nat.cast_one]
        ring1)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentSums.FragmentReadings

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentSums.SplitReadings

/-- The retained fragment charges meet their original count-weighted budget.

Each cached charge obeys the same per-fragment ceiling. The original finite
list or split count adds those ceilings without changing any selected reading. -/
theorem chargeSum_le {parents :
  List (CenteredEdge curve differential)} {splits : ParentSplits
  cuts parents}
    {requests : RequestedParents count target parents}
    (entries : SplitReadings (gridRequest := budget.grid) bounds readings splits requests)
    (later : IndicesAbove budget.minimumIndex requests) :
    entries.chargeSum ≤ Aggregate.countCoordinate splits.pieceCount * budget.perFragment := by
  induction entries with
  | nil => change (0 : Coordinate) ≤ Aggregate.countCoordinate 0 * budget.perFragment
           rw [Aggregate.countCoordinate_eq, Nat.cast_zero, Fraction.Field.zero_mul_direct]
  | @cons parent parents split splits request requests entries tail ih =>
      exact (add_le_add (entries.chargeSum_le later.1) (ih later.2)).trans_eq (by
        simp only [ParentSplits.pieceCount, Aggregate.countCoordinate_eq, NatCast.add, split.count_eq]
        ring1)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentSums.SplitReadings

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentSums.FragmentSum

/-- A retained subspine is paid by the same budget for a larger actual fragment count.

The original per-fragment allowance pays both factors of the shorter count.
The shared grid, readings, request indices and actual charge cache remain
unchanged; no combined request bank is constructed.
-/
theorem bound_lt_of_count_le {parents : List (CenteredEdge curve differential)}
    {splits : ParentSplits cuts parents} {requests : RequestedParents count target parents}
    (summary : FragmentSum (gridRequest := budget.grid) bounds readings splits requests)
    (countLe : splits.pieceCount ≤ fragments) (later : IndicesAbove budget.minimumIndex requests) :
    summary.bound < tolerance := by
  rw [summary.bound_eq, summary.fragmentCount_eq, summary.chargeSum_eq]
  have estimate := Arithmetic.mul_le_mul_of_nonneg_left_direct (summary.entries.chargeSum_le later)
    ((Fraction.Cast.Order.natCast_le_direct (Nat.zero_le splits.pieceCount)).trans_eq
      (Aggregate.countCoordinate_eq _).symm)
  have allowance : budget.perFragment ≤ Aggregate.perTerm tolerance fragments := by
    rewrite [budget.perFragment_eq]
    exact Fraction.Order.Basic.le_refl _
  exact estimate.trans_lt (Aggregate.count_mul_allowance_lt countLe budget.target_positive allowance)

/-- The original requested fragment sum pays the full retained tolerance using its exact fragment count and stage
floors. -/
theorem bound_lt {parents : List
  (CenteredEdge curve differential)} {splits : ParentSplits cuts
  parents}
    {requests : RequestedParents count target parents}
    (summary : FragmentSum (gridRequest := budget.grid) bounds readings splits requests)
    (countEq : splits.pieceCount = fragments) (later : IndicesAbove
      budget.minimumIndex requests) :
    summary.bound < tolerance := by
  exact summary.bound_lt_of_count_le countEq.le later

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentSums.FragmentSum

end
