module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChord
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Continuation
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Contraction.Continuation.Projected
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Match the whole original source perimeter to the retained inverse of its own normal rays -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap (DominantChart NormalEquations NamedPreimage originalNormal originalNormal_eq projectiveCoordinates
  projectiveCoordinates_eq projectiveGraphJacobian chordDeterminant graphChord chordDeterminantAllowance
  abs_chordDeterminant_sub_le)
open GaussMap.Census (Named)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter} {row column : Fin original.cells.length}
variable {depth : Nat} {base : Point Rational} {system : NormalEquations equation base}
variable {census : Named system input.partition}
variable {name : NamedPreimage system (input.partition.leaves.get (divNat seed.cell))}
variable {corners : CornerCrossings original row column depth}

/-- Read each original retained finite corner in the ambient order of its original normal equations. -/
@[expose] public def point (corners : CornerCrossings original row column depth) (slot : Fin 4) : Vector3 Rational :=
  let original := (corners.get slot).point
  ⟨original 0, original 1, original 2⟩

/-- The original normal-equation reading has exactly the same ambient coordinates as the stored crossing. -/
public theorem point_coordinate (corners : CornerCrossings original row column depth) (slot : Fin 4)
    (axis : Fin 3) : spatialCoordinate (corners.point slot) axis = (corners.get slot).point axis :=
  spatialCoordinate_assembled _ axis

/-- Project the original finite corner in the ambient third-axis chart of the original inverse census. -/
@[expose] public def ray (corners : CornerCrossings original row column depth) (slot : Fin 4) : Point Rational :=
  projectiveCoordinates (PolynomialJet.gradient original.first 2 (spatialCoordinate (corners.point slot)))

private theorem coordinate_derivative (corners : CornerCrossings original row column depth) (slot : Fin 4)
    (axis : Fin 3) :
    originalNormal original.first (corners.get slot).point axis =
      (equation.coordinateDerivative axis).eval (spatialCoordinate (corners.point slot)) :=
  (originalNormal_eq _ _ _).trans
    (Sparse.eval_congr _ _ _ (fun coordinate => (corners.point_coordinate slot coordinate).symm))

private theorem sourceInside (corners : CornerCrossings original row column depth) (slot : Fin 4) :
    (input.partition.leaves.get (divNat seed.cell)).Contains (spatialCoordinate (corners.point slot)) := by
  intro axis
  rw [corners.point_coordinate slot axis]
  exact (corners.get slot).in_leaf axis

private theorem ray_eq_chart (corners : CornerCrossings original row column depth)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = 2) (slot : Fin 4) :
    corners.ray slot = image.chart.read (originalNormal original.first (corners.get slot).point) := by
  rw [ray, projectiveCoordinates_eq, PolynomialJet.gradient_original, DominantChart.read, sameAxis]
  apply Point.ext
  · change (equation.coordinateDerivative 0).eval (spatialCoordinate (corners.point slot)) /
      (equation.coordinateDerivative 2).eval (spatialCoordinate (corners.point slot)) =
        originalNormal original.first (corners.get slot).point 0 /
          originalNormal original.first (corners.get slot).point 2
    rw [corners.coordinate_derivative slot 0, corners.coordinate_derivative slot 2]
  · change (equation.coordinateDerivative 1).eval (spatialCoordinate (corners.point slot)) /
      (equation.coordinateDerivative 2).eval (spatialCoordinate (corners.point slot)) =
        originalNormal original.first (corners.get slot).point 1 /
          originalNormal original.first (corners.get slot).point 2
    rw [corners.coordinate_derivative slot 1, corners.coordinate_derivative slot 2]

/-- The original fixed third coordinate is nonzero at each actual lifted corner of the retained image. -/
public theorem corner_regular (corners : CornerCrossings original row column depth)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = 2)
    (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth) (slot : Fin 4) :
    (PolynomialJet.gradient original.first 2 (spatialCoordinate (corners.point slot))).s ≠ 0 := by
  have floor := (image.preservesPivot positive (cornerParameter_inside _ slot) (corners.get slot) late).1
  rw [sameAxis, corners.coordinate_derivative slot 2, ← PolynomialJet.gradient_pivot] at floor
  intro vanished
  rw [vanished, Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)] at floor
  exact positive.2 floor

/-- Whole original source-cell coverage puts each actual projected corner in the retained inverse domain. -/
public theorem ray_inside (corners : CornerCrossings original row column depth)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = 2)
    (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth)
    (continued : Named.Continuation census) (fits : (image.imageBox positive).Refines continued.target)
    (slot : Fin 4) :
    continued.target.Contains ⟨(corners.ray slot).x, (corners.ray slot).y⟩ := by
  rw [corners.ray_eq_chart image sameAxis slot]
  exact fits.contains (image.contains positive (cornerParameter_inside _ slot) (corners.get slot) late)

set_option genInjectivity false in
/-- A materialized bank of the actual inverse queries at the projected source perimeter.

Both owners are kept. The original ordered radial corners determine
the exact rational target rays. The existing continuation on the
same original name supplies the four stored inverse points.
-/
public structure InverseCorners (corners : CornerCrossings original row column depth)
    (continued : Named.Continuation census) (same : census.leaf (divNat seed.cell) = .inr name)
    (request : Rational) where
  /-- Every original projected source corner belongs to the same retained target continuation. -/
  covered : ∀ slot, continued.target.Contains ⟨(corners.ray slot).x, (corners.ray slot).y⟩
  /-- The retained ambient inverse on the same original named box for each perimeter occurrence. -/
  points : DependentVector fun _ : Fin 4 =>
    {value : Vector3 Rational // (input.partition.leaves.get (divNat seed.cell)).Contains (spatialCoordinate value)}
  /-- Every inverse corner is the actual unchanged census reader at that original forward ray. -/
  points_eq : ∀ slot, points.get slot = continued.read (covered slot) same request

namespace InverseCorners

variable {continued : Named.Continuation census} {same : census.leaf (divNat seed.cell) = .inr name}
variable {request : Rational}

/-- Run the original inverse reader once per original projected corner and store its actual positions. -/
public def build (corners : CornerCrossings original row column depth)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = 2)
    (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth)
    (continued : Named.Continuation census) (same : census.leaf (divNat seed.cell) = .inr name)
    (fits : (image.imageBox positive).Refines continued.target) (request : Rational) :
    InverseCorners corners continued same request :=
  let covered := corners.ray_inside image sameAxis positive late continued fits
  let read := fun slot => continued.read (covered slot) same request
  ⟨covered, DependentVector.ofFn read, DependentVector.ofFn_get read⟩

/-- Each inverse offset is paid by the original level residual and the actual retained inverse request. -/
public def error (saved : InverseCorners corners continued same request) (slot : Fin 4) : Rational :=
  let localSheet := continued.sheet same
  let member := continued.sheet_contains same (saved.covered slot)
  (localSheet.certify member).correctionMagnitude *
    (ratAbs (equation.eval (spatialCoordinate (corners.point slot))) + request) / (1 - localSheet.rate)

/-- Original and continued points at one original actual ray obey the same retained contraction estimate. -/
public theorem point_gap_le (saved : InverseCorners corners continued same request)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = 2)
    (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth) (paid : 0 < request)
    (slot : Fin 4) (axis : Fin 3) :
    ratAbs (spatialCoordinate (saved.points.get slot).val axis - (corners.get slot).point axis) ≤ saved.error slot := by
  rw [saved.points_eq, continued.read_eq_sheet, ← corners.point_coordinate slot axis]
  exact (continued.sheet same).abs_read_sub_projected_le original.first (corners.sourceInside slot)
    (corners.corner_regular image sameAxis positive late slot) (continued.sheet_contains same (saved.covered slot))
    paid axis

/-- The actual directed physical inverse fan uses the same original center as the forward fan. -/
public def physicalArea (saved : InverseCorners corners continued same request) : Rational :=
  let center := anchorPoint original row column
  sumFin fun slot : Fin 4 => chordDeterminant
    (graphChord center (spatialCoordinate (saved.points.get slot).val))
    (graphChord center (spatialCoordinate (saved.points.get (next slot)).val))

/-- The four paired physical chord position errors pay the actual original signed area discrepancy. -/
public def areaAllowance (saved : InverseCorners corners continued same request) : Rational :=
  let center := anchorPoint original row column
  sumFin fun slot : Fin 4 =>
    let first := graphChord center (spatialCoordinate (saved.points.get slot).val)
    let last := graphChord center (spatialCoordinate (saved.points.get (next slot)).val)
    let sourceFirst := graphChord center (corners.get slot).point
    let sourceLast := graphChord center (corners.get (next slot)).point
    let firstError := saved.error slot
    let lastError := saved.error (next slot)
    chordDeterminantAllowance first last sourceFirst sourceLast ⟨firstError, firstError⟩ ⟨lastError, lastError⟩

/-- The actual original forward and inverse physical fan areas have a paid signed discrepancy.

Both finite evaluations use the same original target directions with
the same perimeter order. Their difference is bounded using the
original inverse contraction and the original finite source residuals.
-/
public theorem abs_physicalArea_sub_le (saved : InverseCorners corners continued same request)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = 2)
    (positive : 0 < image.pivotFloor) (late : spatialDepth ≤ depth) (paid : 0 < request) :
    ratAbs (saved.physicalArea - corners.physicalArea) ≤ saved.areaAllowance := by
  let center := anchorPoint original row column
  have gap (slot : Fin 4) (axis : Fin 3) :
      ratAbs ((spatialCoordinate (saved.points.get slot).val axis - center axis) -
        ((corners.get slot).point axis - center axis)) ≤ saved.error slot := by
    rw [show (spatialCoordinate (saved.points.get slot).val axis - center axis) -
        ((corners.get slot).point axis - center axis) =
      spatialCoordinate (saved.points.get slot).val axis - (corners.get slot).point axis by ring1]
    exact saved.point_gap_le image sameAxis positive late paid slot axis
  unfold physicalArea areaAllowance
  rw [corners.physicalArea_eq]
  rw [← sumFin_sub]
  refine (abs_sumFin_le _).trans (sumFin_le fun slot => ?_)
  exact abs_chordDeterminant_sub_le (gap slot 0) (gap slot 1) (gap (next slot) 0) (gap (next slot) 1)

/-- The actual projected source fan and actual continued physical fan satisfy the signed Jacobian comparison.

The first term pays the original forward curvature of the chart. The
second term pays moving the identical ordered projected rays to their
actual named inverse readings in the original physical box.
-/
public theorem abs_projectedArea_sub_inverseJacobian_le (saved : InverseCorners corners continued same request)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = 2)
    (positive : 0 < image.pivotFloor) (early : spatialDepth ≤ extraDepth) (late : spatialDepth ≤ depth)
    (paid : 0 < request) :
    let center := anchorPoint original row column
    let jacobian := projectiveGraphJacobian (PolynomialJet.gradient original.first 2 center)
      (original.jet.hessian 2 center)
    ratAbs (corners.projectedArea - jacobian * saved.physicalArea) ≤
      corners.allowance image + ratAbs jacobian * saved.areaAllowance := by
  let center := anchorPoint original row column
  let jacobian := projectiveGraphJacobian (PolynomialJet.gradient original.first 2 center)
    (original.jet.hessian 2 center)
  let forward := corners.physicalArea
  let inverse := saved.physicalArea
  let projected := corners.projectedArea
  have first := corners.abs_projectedArea_sub_jacobian_le image sameAxis positive early late
  have second := saved.abs_physicalArea_sub_le image sameAxis positive late paid
  rw [Bounds.Abs.abs_sub_comm_direct] at second
  change ratAbs (projected - jacobian * inverse) ≤ _
  rw [show projected - jacobian * inverse =
    (projected - jacobian * forward) + jacobian * (forward - inverse) by ring1]
  apply (Bounds.Abs.abs_add_le_direct _ _).trans
  rw [Bounds.Abs.abs_mul_direct]
  exact Arithmetic.add_le_add_direct first
    (Arithmetic.mul_le_mul_of_nonneg_left_direct second (Arithmetic.abs_nonneg_direct _))

end InverseCorners
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
