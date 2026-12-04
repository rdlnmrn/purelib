module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Area
-- The comparison reads the same physical clip predicate on both original mesh observations.
import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Chart
import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Bounds
import Purelib.Geometry.Plane.Metric.Field.Denominator
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Auxiliary Green payment on the exact original ambient Gaussian mask -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Curvature)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density (periodExteriorDefectScale)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density.Period
  (areaAt areaAt_eq defectCeiling exteriorAt exteriorAt_sub_areaAt_le)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The original auxiliary connection exterior in negative full-turn units. -/
public def negativeExteriorSource (height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical) : Rational :=
  -exteriorAt (Curvature.Expressions.ofConnection (polynomialConnection height)) grid ⟨tag.re, tag.im⟩ /
    grid.fullTurnDenominator

/-- A computable bound on the actual auxiliary exterior defect on the original parameter box. -/
public def exteriorDefectRate (height : Sparse Rational 2) (root : Box) : Rational :=
  let original := Curvature.Expressions.ofConnection (polynomialConnection height)
  let admitted := polynomialMetric_admission height (fun point => root.Contains ⟨point.x, point.y⟩)
  let upper := admitted.determinantDenominator.magnitudeCeiling root (fun _ inside => inside)
  let defect := defectCeiling original admitted root (fun _ inside => inside)
  ((1 / 2 : Rational)⁻¹ ^ 2 * (5 + 3 * upper.val)) * defect.val

private theorem exteriorDefectRate_nonneg (height : Sparse Rational 2) (root : Box) :
    0 ≤ exteriorDefectRate height root := by
  let original := Curvature.Expressions.ofConnection (polynomialConnection height)
  let admitted := polynomialMetric_admission height (fun point => root.Contains ⟨point.x, point.y⟩)
  let upper := admitted.determinantDenominator.magnitudeCeiling root (fun _ inside => inside)
  let defect := defectCeiling original admitted root (fun _ inside => inside)
  have norm : 0 ≤ (5 : Rational) + 3 * upper.val := by
    exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le (Arithmetic.add_le_add_direct
      (by decide +kernel) (Arithmetic.mul_nonneg_direct (by decide +kernel) upper.property.1.le))
  exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) norm)
    defect.property.1

private theorem negativeExteriorSource_close (height : Sparse Rational 2) (grid : Quadrature) (root : Box)
    {tag : Canonical} (inside : root.Contains tag) :
    Fraction.abs (negativeExteriorSource height grid tag - graphGaussianPeriodSource height grid tag) ≤
      ((1 / 2 : Rational) ^ grid.depth * exteriorDefectRate height root) / grid.fullTurnDenominator := by
  let atPoint : Point Rational := ⟨tag.re, tag.im⟩
  let connection := polynomialConnection height
  let curvature := Curvature.Expressions.ofConnection connection
  let admitted := polynomialMetric_admission height (fun point => root.Contains ⟨point.x, point.y⟩)
  let values := Curvature.Values.ofExpressions connection atPoint (admitted.admitted atPoint inside)
  let upper := admitted.determinantDenominator.magnitudeCeiling root (fun _ place => place)
  let defect := defectCeiling curvature admitted root (fun _ place => place)
  let det := connection.determinant.eval atPoint.environment
  let weight := (1 / 2 : Rational) ^ grid.depth
  let norm := (1 / 2 : Rational)⁻¹ ^ 2
  have exactDet : det = ((polynomialMetric height).formAt atPoint).determinant :=
    connection.determinant_eval atPoint (admitted.admitted atPoint inside).1
  have floor : 1 ≤ det := by
    rw [exactDet, polynomialMetric_formAt]
    exact gram_determinant_floor _
  have ceiling : det ≤ upper.val := by
    unfold det
    rw [connection.determinant_eq]
    exact (Basic.le_max_left _ _).trans (upper.property.2 atPoint inside)
  have exterior := exteriorAt_sub_areaAt_le curvature grid atPoint values
    (by decide +kernel : (0 : Rational) < 1) le_rfl floor
  have firstFactor : weight * (norm * (5 + 3 * det)) ≤ weight * (norm * (5 + 3 * upper.val)) := by
    have raised : 5 + 3 * det ≤ 5 + 3 * upper.val := by
      have paid := Arithmetic.add_le_add_right_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct ceiling (by decide +kernel : (0 : Rational) ≤ 3)) 5
      exact (show 5 + 3 * det = 3 * det + 5 by ring1).trans_le (paid.trans_eq (by ring1))
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct raised (Arithmetic.sq_nonneg_direct _))
      (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
  have firstPositive : 0 ≤ weight * (norm * (5 + 3 * upper.val)) := by
    apply Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
    apply Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
    exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct (by decide +kernel)
        (Arithmetic.mul_nonneg_direct (by decide +kernel) upper.property.1.le))
  have weighted := Arithmetic.mul_le_mul_direct firstFactor (defect.property.2 atPoint inside)
    (Arithmetic.abs_nonneg_direct (periodExteriorDefectScale values.differential)) firstPositive
  have unified : Fraction.abs (exteriorAt curvature grid atPoint - areaAt curvature grid atPoint) ≤
      weight * exteriorDefectRate height root :=
    exterior.trans (weighted.trans_eq (by unfold exteriorDefectRate; ring1))
  have denPositive : 0 < grid.fullTurnDenominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  have same : negativeExteriorSource height grid tag - graphGaussianPeriodSource height grid tag =
      -(exteriorAt curvature grid atPoint - areaAt curvature grid atPoint) / grid.fullTurnDenominator := by
    rw [graphGaussianPeriodSource_eq height grid tag curvature, areaAt_eq,
      connection.determinant_eval atPoint (admitted.admitted atPoint inside).1]
    unfold negativeExteriorSource
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [same, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_neg_direct,
    abs_of_nonnegative (Field.inv_pos_direct denPositive).le, Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct unified (Field.inv_pos_direct denPositive).le

/-- The masked Gaussian area and negative connection exterior share the exact original trim and spatial tags.

The computed auxiliary allowance pays only their density discrepancy.
Spatial clipping and clock uncertainties keep their original owners.
-/
public theorem maskedExterior_sub_area_le {root : Box} {mesh : Mesh root} (height : Sparse Rational 2)
    (normal : Fin 3) (ambient : Sparse Rational 3) (grid : Quadrature)
    (original : Observation mesh (graphGaussianPeriodSource height grid)) :
    Fraction.abs (maskedArea height normal ambient (mesh.observe (negativeExteriorSource height grid)) -
        maskedArea height normal ambient original) ≤
      Box.Content.boxContent root *
        (((1 / 2 : Rational) ^ grid.depth * exteriorDefectRate height root) / grid.fullTurnDenominator) := by
  unfold maskedArea
  rw [Observation.total_reading, Observation.total_reading]
  apply mesh.reading_sub_le
  intro tag inside
  split
  · exact negativeExteriorSource_close height grid root inside
  · have weight := Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) grid.depth
    have nonnegative := Arithmetic.mul_nonneg_direct weight (exteriorDefectRate_nonneg height root)
    have denPositive : 0 < grid.fullTurnDenominator :=
      (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
    exact (show Fraction.abs ((0 : Rational) - 0) = 0 by decide +kernel).trans_le
      (Field.div_nonneg_direct nonnegative denPositive.le)

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
