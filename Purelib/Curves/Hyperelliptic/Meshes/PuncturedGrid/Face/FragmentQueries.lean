module
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Segment

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes
import Purelib.Curves.Hyperelliptic.Branches.ContainedPreparedPolynomialSheets
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Integration.Rectangular.RectangularPrimitiveModels
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot
import Purelib.Integration.Rectangular.RectangularSegmentSplitting
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings
import Purelib.Curves.Hyperelliptic.Comparison.RectangularSharedPrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Init.Data.Nat.Basic
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive
import Purelib.Curves.Hyperelliptic.Normalization.TransportedFaceInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Integration.Readings.PreparedPrimitiveRequests
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Approximation.Rational

open Purelib.Approximation.Rational.Geometric

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Curves.Hyperelliptic.Integration.Observation

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Geometry.Rectangle.Partition

open Purelib.Integration.Rectangular.RectangularSheetGauge

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Normalization.OwnerSeededInverseRoot

open Purelib.Curves.Hyperelliptic.Paths

open Purelib.Curves.Hyperelliptic.Readings

@[expose] public section

/-! The retained fragment cell compares arbitrary fine queries with the
original parent primitive. No new subedge or primitive is prepared. -/
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentQueries

open Purelib.Integration.Rectangular.PrimitiveEdgeComparison (PrimitiveOverlapBounds)

open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace (TracedPath)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Normalization.RegularFaceInverseModels
open Purelib.Approximation.InverseRootPolynomial
open Purelib.Integration.InverseModel.RectangularInverseModels (Geometry)
open Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels (RectangularPatch)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentReadings (FragmentBounds)
open Purelib.Integration.Rectangular.RectangularSegmentSplitting (SegmentPiece)
open Purelib.Integration.Rectangular.RectangularPrimitiveModels (Primitives)
open Purelib.Curves.Hyperelliptic.Integration.PreparedParentSplitting (prepared_point_eq)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.Observation.PreparedFaceTracePrefixes (ParentReached)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)
open Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples (differentialNumerator)
open Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {face :
    RegularFace bank} {models :
    FaceModels frames face}
  {sheet : Fin 2} {columns rows : Nat} {geometry : Geometry
    columns rows}
  {patch : RectangularPatch models.bounds (models.frame.owners sheet)
    geometry}
  {differential : Differential genus}

/-- The retained cell and original request residual charge per squared query displacement. -/
def queryDensity
    (bounds : FragmentBounds patch differential) (column : Fin (columns + 1)) (row : Fin (rows + 1))
    {parent : CenteredEdge curve differential} {count : Nat} {target :
      InverseRootPolynomial.Coordinate}
    (request : LocalRequest parent count target) (index : Nat) : Fraction.Rational :=
  12 * (quarterRadius (patch.transported.cell column row).model.bound (index + 2) +
    quarterRadius request.neighborhood.base.model.bound request.request.index) *
      (bounds.numerator column row * bounds.inverse)

/-- The original residual and coefficient ceilings make the query discrepancy density nonnegative. -/
theorem queryDensity_nonnegative
    (bounds : FragmentBounds patch differential)
    (column : Fin (columns + 1)) (row : Fin (rows + 1))
    {parent : CenteredEdge curve differential} {count : Nat} {target :
      InverseRootPolynomial.Coordinate}
    (request : LocalRequest parent count target) (index : Nat) :
    0 ≤ queryDensity bounds column row request index :=
  Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg
        (quarterRadius_nonneg (patch.transported.cell column row).model.bound_nonnegative _)
        (quarterRadius_nonneg request.neighborhood.base.model.bound_nonnegative _)))
    (Arithmetic.mul_nonneg_direct (bounds.atCell column row).numeratorUpper_nonnegative
      (bounds.atCell column row).inverseUpper_positive.le)

/-- A fixed query density ceiling from the original coarse cell and shared coefficient bounds, independent of later
refinement. -/
def uniformQueryDensity
    (bounds : FragmentBounds patch differential)
    (column : Fin (columns + 1)) (row : Fin (rows + 1)) : Fraction.Rational :=
  12 * ((patch.transported.cell column row).model.bound + 1 / 16) *
    (bounds.numerator column row * bounds.inverse)

/-- Every original request and shared cell stage satisfies the retained uniform query density ceiling. -/
theorem queryDensity_uniform_le
    (bounds : FragmentBounds patch differential)
    (column : Fin (columns + 1)) (row : Fin (rows + 1))
    {parent : CenteredEdge curve differential} {count : Nat} {target :
      InverseRootPolynomial.Coordinate}
    (request : LocalRequest parent count target) (index : Nat) :
    queryDensity bounds column row request index ≤
      uniformQueryDensity bounds column row := by
  have face := quarterRadius_le_scale (patch.transported.cell column row).model.bound_nonnegative (index
    + 2)
  have source := (quarterRadius_le_scale request.neighborhood.base.model.bound_nonnegative
    request.request.index).trans request.neighborhood.base.model.bound_sixteenth
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct face source) (by decide))
    (Arithmetic.mul_nonneg_direct (bounds.atCell column row).numeratorUpper_nonnegative
      (bounds.atCell column row).inverseUpper_positive.le)

/-- A finite face-refinement request retains the irreducible contribution of the already chosen source primitive request
explicitly. -/
structure QueryTail (bounds : FragmentBounds patch differential)
    (column : Fin (columns + 1)) (row : Fin (rows + 1))
    {parent : CenteredEdge curve differential} {count : Nat} {target :
      InverseRootPolynomial.Coordinate}
    (request : LocalRequest parent count target) (radius : InverseRootPolynomial.Coordinate)
      where
  /-- The cached face-refinement stage selected for the original requested radius. -/ index : Nat
  /-- The face stage is the first original model quarter-radius search result below the requested radius. -/ index_eq :
    index = Search.firstQuarterBelow (patch.transported.cell column row).model.bound 0 radius
  /-- The retained residual contribution of the already selected original source request. -/ sourceRadius :
    InverseRootPolynomial.Coordinate
  /-- The source contribution is exactly its original model quarter-radius at the retained request index. -/ source_eq :
    sourceRadius = quarterRadius request.neighborhood.base.model.bound request.request.index
  /-- The cached query discrepancy density ceiling at all later face stages. -/ ceiling :
    InverseRootPolynomial.Coordinate
  /-- The ceiling combines the requested face radius and unchanged source residual with the original coefficient bounds.
  -/
  ceiling_eq : ceiling = 12 * (radius + sourceRadius) * (bounds.numerator column row * bounds.inverse)
  /-- Every later shared face stage satisfies the cached query density ceiling. -/ accurate : ∀ later, index ≤ later →
    queryDensity bounds column row request later ≤
    ceiling

constructive_injectivity QueryTail

/-- If the original source residual fits the requested radius, the retained query ceiling is at most twice the radius
contribution. -/
theorem QueryTail.ceiling_le {bounds : FragmentBounds patch differential}
    {column : Fin (columns + 1)} {row : Fin (rows + 1)}
    {parent : CenteredEdge curve differential} {count : Nat} {target radius :
      InverseRootPolynomial.Coordinate}
    {request : LocalRequest parent count target} (tail :
      QueryTail bounds column row request radius)
    (sourceSmall : tail.sourceRadius ≤ radius) :
    tail.ceiling ≤ 24 * radius * (bounds.numerator column row * bounds.inverse) := by
  rw [tail.ceiling_eq]
  have nonnegative : 0 ≤ bounds.numerator column row * bounds.inverse :=
    Arithmetic.mul_nonneg_direct (bounds.atCell column row).numeratorUpper_nonnegative
      (bounds.atCell column row).inverseUpper_positive.le
  have bounded := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (le_refl radius) sourceSmall) (by
          decide : (0 : InverseRootPolynomial.Coordinate) ≤ 12))
    nonnegative
  exact bounded.trans_eq (by ring1)

/-- The paid query-tail ceiling is bounded by the requested radius times the original uniform density scale. -/
theorem QueryTail.ceiling_le_uniform {bounds : FragmentBounds patch differential}
    {column : Fin (columns + 1)} {row : Fin (rows + 1)}
    {parent : CenteredEdge curve differential} {count : Nat} {target radius :
      InverseRootPolynomial.Coordinate}
    {request : LocalRequest parent count target} (tail :
      QueryTail bounds column row request radius)
    (nonnegative : 0 ≤ radius) (sourceSmall : tail.sourceRadius ≤ radius) :
    tail.ceiling ≤ 32 * radius *
      uniformQueryDensity bounds column row := by
  have scaleNonnegative : 0 ≤ bounds.numerator column row * bounds.inverse :=
    Arithmetic.mul_nonneg_direct (bounds.atCell column row).numeratorUpper_nonnegative
      (bounds.atCell column row).inverseUpper_positive.le
  have extra : 0 ≤ 384 * radius * (patch.transported.cell column row).model.bound *
      (bounds.numerator column row * bounds.inverse) :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide +kernel) nonnegative)
        (patch.transported.cell column row).model.bound_nonnegative) scaleNonnegative
  exact (tail.ceiling_le sourceSmall).trans ((le_add_of_nonneg_right extra).trans_eq (by
    unfold uniformQueryDensity
    have scalar : (384 : InverseRootPolynomial.Coordinate) * (1 / 16) = 24 := by decide +kernel
    symm
    calc
      _ = 384 * radius * (patch.transported.cell column row).model.bound * (bounds.numerator column row *
        bounds.inverse) +
          (384 * (1 / 16)) * radius * (bounds.numerator column row * bounds.inverse) := by ring1
      _ = _ := by rw [scalar]; ring1))

/-- Select a finite face-refinement stage while retaining the unchanged original source-request residual contribution
explicitly. -/
def queryTail (bounds : FragmentBounds patch differential)
    (column : Fin (columns + 1)) (row : Fin (rows + 1))
    {parent : CenteredEdge curve differential} {count : Nat} {target :
      InverseRootPolynomial.Coordinate}
    (request : LocalRequest parent count target) (radius : InverseRootPolynomial.Coordinate)
      (positive : 0 < radius) :
    QueryTail bounds column row request radius := by
  let index := Search.firstQuarterBelow (patch.transported.cell column row).model.bound 0 radius
  let sourceRadius := quarterRadius request.neighborhood.base.model.bound request.request.index
  let ceiling := 12 * (radius + sourceRadius) * (bounds.numerator column row * bounds.inverse)
  refine ⟨index, rfl, sourceRadius, rfl, ceiling, rfl, ?_⟩
  intro later after
  have chosen := Search.firstQuarterBelow_accurate
    (patch.transported.cell column row).model.bound
    (patch.transported.cell column row).model.bound_nonnegative 0 radius positive
  have small := (quarterRadius_antitone
    (patch.transported.cell column row).model.bound_nonnegative
    (after.trans (Nat.le_add_right later 2))).trans chosen.le
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct small (le_refl sourceRadius)) (by decide))
    (Arithmetic.mul_nonneg_direct (bounds.atCell column row).numeratorUpper_nonnegative
      (bounds.atCell column row).inverseUpper_positive.le)

/-- Both query parameters may coincide or occur in either order. Closed containment is inherited from the actual
assigned fragment cell. -/
theorem query_increment_le (bounds : FragmentBounds patch differential)
    {parent : CenteredEdge curve differential} (piece :
      SegmentPiece geometry (parent.edge.point 0) (parent.edge.point 1))
    {index : Nat} (primitives : Primitives (Transitions.oriented (patch.sheets.refine
      index).transitions (patch.sheets.refine index).gauge) (PreparedPrimitiveSamples.differentialNumerator
      differential))
    (reached : ParentReached face.cell.box (models.frame.owners sheet) parent)
    {count : Nat} {target : InverseRootPolynomial.Coordinate} (request : LocalRequest parent
      count target)
    (first last : InverseRootPolynomial.Coordinate)
    (firstInside : piece.interval.lower ≤ first ∧ first ≤ piece.interval.upper)
    (lastInside : piece.interval.lower ≤ last ∧ last ≤ piece.interval.upper) :
    Data.Gaussian.Norm.Basic.normSq ((primitives.value piece.column piece.row (parent.edge.point last) -
        primitives.value piece.column piece.row (parent.edge.point first)) -
      (request.request.model.primitive.value.eval (parent.edge.point last) -
        request.request.model.primitive.value.eval (parent.edge.point first))) ≤
      queryDensity bounds piece.column piece.row request
        index * Data.Gaussian.Norm.Basic.normSq (parent.edge.point last - parent.edge.point first) := by
  have unit (fraction : InverseRootPolynomial.Coordinate) (inside : piece.interval.lower ≤ fraction ∧ fraction ≤
    piece.interval.upper) :
      0 ≤ fraction ∧ fraction ≤ 1 := ⟨piece.within.1.trans inside.1, inside.2.trans piece.within.2⟩
  have cellInside (fraction : InverseRootPolynomial.Coordinate) (inside : piece.interval.lower ≤ fraction ∧ fraction ≤
    piece.interval.upper) :
      (geometry.box piece.column piece.row).Contains (parent.edge.point fraction) := by
    rw [PreparedParentSplitting.prepared_point_eq parent fraction]
    exact piece.contains_query fraction inside
  have requestInside (fraction : InverseRootPolynomial.Coordinate) (inside : piece.interval.lower ≤ fraction ∧ fraction
    ≤ piece.interval.upper) :
      request.neighborhood.box.Contains (parent.edge.point fraction) := by
    rw [PreparedParentSplitting.prepared_point_eq parent fraction, PreparedSegmentCuts.point_eq_line]
    have start : request.neighborhood.box.Contains (parent.edge.point 0) := by
      rw [request.neighborhood_eq]
      exact request.patch.start_inside count
    exact Rational.Box.contains_line start request.finishInside (unit fraction inside)
  have rightStart := requestInside first firstInside
  have rightFinish := requestInside last lastInside
  rcases request with ⟨localPatch, neighborhood, neighborhoodEq, request, finishInside⟩
  subst neighborhood
  have bounded := TransportedFaceInverseModels.TransportedCell.prepared_subedge_primitive_increment_le
    (pairs := 0) (numerator := differentialNumerator differential)
    (patch.transported.cell piece.column piece.row) differential parent
    first last (unit first firstInside) (cellInside first firstInside)
    localPatch count index request.index
      (by
        intro otherCount otherPatch otherInside otherSample roots otherIndex
        exact (patch.transported.cell piece.column piece.row).prepared_query_aligned
          (entered := TracedPath.build
            (Polynomial.Geometry.ClearPath.nil (polynomial := curve.polynomial)
              (ambient := face.cell.box) face.cell.box.anchor) (.nil face.cell.box.anchor) _)
          face.cell.box.contains_anchor differential (Branches.BranchIsolation.degreePositive curve)
          (LoopMonodromy.BranchCellBank.referenceAt bank _ (face.cell.anchor_mem face.member)).toLoop
          parent reached first (unit first firstInside) (cellInside first firstInside) index
          otherPatch otherInside otherSample roots otherIndex)
      (primitives.dense piece.column piece.row)
    (patch.primitive_coefficient_eq (pairs := 0)
      (entered := TracedPath.build
        (Polynomial.Geometry.ClearPath.nil (polynomial := curve.polynomial)
          (ambient := face.cell.box) face.cell.box.anchor)
        (.nil face.cell.box.anchor) _)
      face.cell.box.contains_anchor differential
      (Branches.BranchIsolation.degreePositive curve)
      (LoopMonodromy.BranchCellBank.referenceAt bank _
        (face.cell.anchor_mem face.member)).toLoop
      primitives piece.column piece.row)
    request.model (bounds.atCell piece.column piece.row)
    (cellInside last lastInside) rightStart rightFinish
  rewrite [PrimitiveOverlapBounds.weight_zero] at bounded
  exact bounded.trans_eq (by
    change _ = 12 * (quarterRadius _ (index + 2) + quarterRadius _ request.index) * _ *
      _
    rw [Model.refine_bound,
      SeededNeighborhood.refine,
      Model.refine_bound]
    rfl)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentQueries
