module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordQuarterProjected
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.BoundaryCofactor
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.AbsoluteArea
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Chord
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Coordinates
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Bound the absolute projected fan of an original near-fold radial cell -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap (chordDeterminant graphChord projectiveGraphJacobian_mul_four NormalEquations)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_right sumFin_succ)
open Purelib.Algebra.FiniteSum.Fin.Rational (sum_constant)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.List.OfFn.Basic (ofFn_succ)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (absoluteAreaSum)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed spatialDepth extraDepth quarter}
  {row column : Fin original.cells.length} {depth : Nat}
  {corners : CornerCrossings original row column depth} {axis : Fin 3}

namespace ChartedCorners

/-- One actual doubled physical triangle is bounded by its two coordinate displacements. -/
private theorem abs_doubledPhysicalTriangle_le (source : ChartedCorners corners axis)
    (early : spatialDepth ≤ extraDepth) (late : spatialDepth ≤ depth) (slot : Fin 4) :
    ratAbs (source.doubledPhysicalTriangle slot) ≤ 2 * coordinateMotion seed spatialDepth ^ 2 := by
  let center := spatialCoordinate source.anchor.val
  let first := graphChord center (spatialCoordinate (source.points.get slot).val)
  let last := graphChord center (spatialCoordinate (source.points.get (next slot)).val)
  let radius := coordinateMotion seed spatialDepth
  have nonnegative := coordinateMotion_nonneg seed spatialDepth
  have boundedX (slot : Fin 4) :
      ratAbs ((graphChord center (spatialCoordinate (source.points.get slot).val)).x) ≤ radius :=
    source.chordMotion early late slot 0
  have boundedY (slot : Fin 4) :
      ratAbs ((graphChord center (spatialCoordinate (source.points.get slot).val)).y) ≤ radius :=
    source.chordMotion early late slot 1
  have firstProduct : ratAbs first.x * ratAbs last.y ≤ radius * radius :=
    Arithmetic.mul_le_mul_direct (boundedX slot) (boundedY (next slot)) (Arithmetic.abs_nonneg_direct _) nonnegative
  have lastProduct : ratAbs last.x * ratAbs first.y ≤ radius * radius :=
    Arithmetic.mul_le_mul_direct (boundedX (next slot)) (boundedY slot) (Arithmetic.abs_nonneg_direct _) nonnegative
  change ratAbs (first.x * last.y - last.x * first.y) ≤ 2 * radius ^ 2
  rw [show first.x * last.y - last.x * first.y = first.x * last.y + -(last.x * first.y) by ring1]
  apply (Bounds.Abs.abs_add_le_direct _ _).trans
  rw [Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct]
  exact (Arithmetic.add_le_add_direct firstProduct lastProduct).trans_eq (by ring1)

/-- The signed area of the actual projected triangle is half its original doubled chord area. -/
private theorem twice_projectedTriangle_eq (source : ChartedCorners corners axis) (slot : Fin 4) :
    let triangle := source.projectedTriangle slot
    2 * coordinateTriangleArea triangle.first triangle.second triangle.third =
      source.doubledProjectedTriangle slot := by
  let anchor := source.projectedTag
  let start := source.ray slot
  let finish := source.ray (next slot)
  let determinant := (start.x - anchor.x) * (finish.y - anchor.y) -
    (start.y - anchor.y) * (finish.x - anchor.x)
  rw [source.doubledProjectedTriangle_eq]
  change 2 * (determinant / 2) =
    (start.x - anchor.x) * (finish.y - anchor.y) - (finish.x - anchor.x) * (start.y - anchor.y)
  calc
    _ = (determinant / 2) * 2 := Fraction.Field.mul_comm _ _
    _ = determinant := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
    _ = _ := by unfold determinant; ring1

/-- Summing a finite original triangle table keeps all absolute signed areas in its indexed order. -/
private theorem abs_area_ofFn {count : Nat} (triangles : Fin count → CoordinateTriangle) :
    absoluteAreaSum (List.ofFn triangles) =
      sumFin (fun slot => let triangle := triangles slot
        ratAbs (coordinateTriangleArea triangle.first triangle.second triangle.third)) := by
  induction count with
  | zero => rfl
  | succ count previous =>
    rw [ofFn_succ, sumFin_succ]
    exact congrArg
      (fun tail =>
        ratAbs (coordinateTriangleArea (triangles 0).first (triangles 0).second (triangles 0).third) + tail)
      (previous (fun slot => triangles slot.succ))

/-- The absolute area of the original projected fan is small when the actual projective Jacobian is small.

The individual triangle errors are paid before summation. Opposite
orientations at a fold can therefore contribute to the bound without
requiring cancellation, a fixed orientation, or a known inverse count.
-/
public theorem absoluteArea_le_jacobian (source : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (early : spatialDepth ≤ extraDepth) (late : spatialDepth ≤ depth) :
    absoluteAreaSum (List.ofFn source.projectedTriangle) ≤
      4 * ratAbs source.jacobian * coordinateMotion seed spatialDepth ^ 2 + source.allowance image / 2 := by
  let radius := coordinateMotion seed spatialDepth
  let cap := ratAbs source.jacobian * (2 * radius ^ 2)
  let area (slot : Fin 4) :=
    let triangle := source.projectedTriangle slot
    coordinateTriangleArea triangle.first triangle.second triangle.third
  have each (slot : Fin 4) : ratAbs (area slot) ≤ (source.chordAllowance image slot + cap) / 2 := by
    let observed := source.doubledProjectedTriangle slot
    let predicted := source.jacobian * source.doubledPhysicalTriangle slot
    have proof := source.abs_doubledProjectedTriangle_sub_jacobian_le image sameAxis positive early late slot
    have physical := source.abs_doubledPhysicalTriangle_le early late slot
    have linear : ratAbs predicted ≤ cap := by
      unfold predicted cap
      rw [Bounds.Abs.abs_mul_direct]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct physical (Arithmetic.abs_nonneg_direct _)
    have full : ratAbs observed ≤ source.chordAllowance image slot + cap := by
      rw [show observed = (observed - predicted) + predicted by ring1]
      exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct proof linear)
    apply (Field.le_div_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
    have scalar := source.twice_projectedTriangle_eq slot
    change (2 : Rational) * area slot = observed at scalar
    rw [← scalar, Bounds.Abs.abs_mul_direct, show ratAbs (2 : Rational) = 2 by decide +kernel] at full
    exact (show ratAbs (area slot) * 2 = 2 * ratAbs (area slot) by ring1).trans_le full
  rw [abs_area_ofFn]
  calc
    _ ≤ sumFin (fun slot => (source.chordAllowance image slot + cap) / 2) := sumFin_le each
    _ = (sumFin (fun slot => source.chordAllowance image slot + cap)) * (2 : Rational)⁻¹ :=
      (sumFin_congr (fun slot => Fraction.Field.div_eq_mul_inv_direct (source.chordAllowance image slot + cap) 2)).trans
        (sumFin_mul_right _ _)
    _ = _ := by
      rw [sumFin_add, ← source.allowance_eq, sum_constant, Fraction.Field.div_eq_mul_inv_direct]
      change (source.allowance image + (4 : Rational) * cap) * (2 : Rational)⁻¹ = _
      unfold cap radius
      have two : (2 : Rational) * 2⁻¹ = 1 := by decide +kernel
      calc
        _ = 4 * ratAbs source.jacobian * coordinateMotion seed spatialDepth ^ 2 *
          ((2 : Rational) * 2⁻¹) + source.allowance image * (2 : Rational)⁻¹ := by ring1
        _ = _ := by rw [two]; ring1

/-- Clearing the original selected derivative gives the cofactor at this original source anchor. -/
private theorem jacobian_mul_pivot_four (source : ChartedCorners corners axis)
    (regular : (PolynomialJet.gradient original.first axis (anchorPoint original row column)).s ≠ 0) :
    let center := anchorPoint original row column
    let pivot := (PolynomialJet.gradient original.first axis center).s
    source.jacobian * pivot ^ 4 = (PolynomialJet.cofactorPolynomial equation).eval center := by
  let center := anchorPoint original row column
  let gradient := PolynomialJet.gradient original.first axis center
  let hessian := original.jet.hessian axis center
  dsimp only
  rw [source.jacobian_eq_original]
  exact (projectiveGraphJacobian_mul_four gradient hessian regular).trans
    ((NormalEquations.cofactorPairing_eq_original axis original.jet center).trans
      (PolynomialJet.cofactorPolynomial_eval original.jet center).symm)

/-- The original interval contains the cofactor at the same source anchor as the projected derivative. -/
private theorem cofactorRange_contains_anchor :
    (original.cofactorRange row column).Contains
      ((PolynomialJet.cofactorPolynomial equation).eval (anchorPoint original row column)) := by
  have membership := original.cofactorRange_contains_sample row column
  dsimp only at membership
  rw [((original.samples.get row).get column).periodInput_cofactor_eq] at membership
  exact membership

/-- A fourth-power pivot floor converts a bound for the cleared numerator to the corresponding quotient bound. -/
private theorem abs_le_of_cleared_four {value pivot cofactor floor width : Rational}
    (positive : 0 < floor) (below : floor ≤ ratAbs pivot)
    (cleared : value * pivot ^ 4 = cofactor) (bounded : ratAbs cofactor ≤ width) :
    ratAbs value ≤ width / floor ^ 4 := by
  have pivotNonnegative : 0 ≤ pivot ^ 4 :=
    (Arithmetic.sq_nonneg_direct (pivot ^ 2)).trans_eq (by ring1)
  have power : floor ^ 4 ≤ pivot ^ 4 := by
    have identity : ratAbs pivot ^ 4 = pivot ^ 4 := by
      calc
        _ = (ratAbs pivot ^ 2) ^ 2 := by ring1
        _ = _ := by rw [Bounds.Abs.abs_sq_direct]; ring1
    exact (Arithmetic.pow_le_pow_direct positive.le below 4).trans_eq identity
  have magnitude : ratAbs value * pivot ^ 4 = ratAbs cofactor := by
    have read := congrArg ratAbs cleared
    rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative pivotNonnegative] at read
    exact read
  apply (Field.le_div_iff_pos (Arithmetic.pow_pos_direct positive 4)).mpr
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct power (Arithmetic.abs_nonneg_direct _)).trans
    (magnitude.trans_le bounded)

/-- The original signed cofactor width bounds the actual chart Jacobian at its original center.

The fourth power of the retained positive pivot floor converts the
original cofactor bound into a bound for the same projected source
row. An interval meeting zero supplies the near-fold width.
-/
public theorem abs_jacobian_le_cofactorWidth (source : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (meetsFold : (original.cofactorRange row column).Contains 0) :
    ratAbs source.jacobian ≤ (original.cofactorRange row column).width / image.pivotFloor ^ 4 := by
  let center := anchorPoint original row column
  let gradient := PolynomialJet.gradient original.first axis center
  let cofactor := (PolynomialJet.cofactorPolynomial equation).eval center
  have anchor : image.pivotFloor ≤ ratAbs gradient.s := by
    have paid := source.anchorPivotFloor image sameAxis
    rw [source.anchorGradient_eq] at paid
    exact paid
  have regular : gradient.s ≠ 0 := by
    intro zero
    rw [zero, show ratAbs (0 : Rational) = 0 by decide +kernel] at anchor
    exact positive.2 anchor
  have membership : (original.cofactorRange row column).Contains cofactor := cofactorRange_contains_anchor
  have small : ratAbs (cofactor - 0) ≤ (original.cofactorRange row column).width :=
    Bounds.abs_sub_le_width membership meetsFold
  have bounded : ratAbs cofactor ≤ (original.cofactorRange row column).width :=
    (congrArg ratAbs (show cofactor = cofactor - 0 by ring1)).trans_le small
  exact abs_le_of_cleared_four positive anchor (source.jacobian_mul_pivot_four regular) bounded

/-- An actual near-fold cofactor enclosure pays the original projected fan's absolute area. -/
public theorem absoluteArea_le_cofactorWidth (source : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (early : spatialDepth ≤ extraDepth) (late : spatialDepth ≤ depth)
    (meetsFold : (original.cofactorRange row column).Contains 0) :
    absoluteAreaSum (List.ofFn source.projectedTriangle) ≤
      4 * ((original.cofactorRange row column).width / image.pivotFloor ^ 4) *
        coordinateMotion seed spatialDepth ^ 2 + source.allowance image / 2 := by
  have supplied := source.abs_jacobian_le_cofactorWidth image sameAxis positive meetsFold
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct supplied
    (by decide +kernel : (0 : Rational) ≤ 4)
  have widened := Arithmetic.mul_le_mul_of_nonneg_right_direct scaled
    (Arithmetic.sq_nonneg_direct (coordinateMotion seed spatialDepth))
  exact (source.absoluteArea_le_jacobian image sameAxis positive early late).trans
    (Arithmetic.add_le_add_direct widened (Basic.le_refl _))

end ChartedCorners
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
