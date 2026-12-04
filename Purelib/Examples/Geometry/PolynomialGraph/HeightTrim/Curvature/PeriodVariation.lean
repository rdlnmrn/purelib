module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.Bounds
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.NormalizedDensity
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Independent period grids on the same original signed height-trim curvature -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Rational (Box)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The original graph determinant is at most eighteen throughout the unit parameter square. -/
private theorem graphDeterminant_upper (tag : Canonical) (inside : Box.unit.Contains tag) :
    graphDeterminant tag.re tag.im ≤ 18 := by
  let x := tag.re
  let y := tag.im
  have xInside : (0 : Rational) ≤ x ∧ x ≤ 1 := ⟨inside.1, inside.2.1⟩
  have yInside : (0 : Rational) ≤ y ∧ y ≤ 1 := inside.2.2
  have ordinate : 0 ≤ 1 + y :=
    (show (0 : Rational) ≤ 1 + 0 by decide +kernel).trans
      (Arithmetic.add_le_add_direct le_rfl yInside.1)
  have ordinateCeiling : 1 + y ≤ 2 :=
    (Arithmetic.add_le_add_direct (show (1 : Rational) ≤ 1 from le_rfl) yInside.2).trans_eq (by decide +kernel)
  have across : 0 ≤ 2 * x := Arithmetic.mul_nonneg_direct (by decide +kernel) xInside.1
  have acrossCeiling : 2 * x ≤ 2 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct xInside.2 (by decide +kernel)).trans_eq (by decide +kernel)
  have slope := Arithmetic.mul_le_mul_direct acrossCeiling ordinateCeiling ordinate
    (by decide +kernel : (0 : Rational) ≤ 2)
  have slopeSq := Arithmetic.pow_le_pow_direct (Arithmetic.mul_nonneg_direct across ordinate)
    (slope.trans_eq (by decide +kernel : (2 : Rational) * 2 = 4)) 2
  have xSq : x ^ 2 ≤ 1 := (Arithmetic.pow_le_pow_direct xInside.1 xInside.2 2).trans_eq (by decide +kernel)
  have other := Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct x) xSq 2
  exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (show (1 : Rational) ≤ 1 from le_rfl)
    slopeSq) other).trans_eq (by decide +kernel)

/-- A uniform rational rate for changing the period grid on the same original area tag. -/
public def curvaturePeriodRate : Rational :=
  4 * (Quadrature.densityTimeSlope 1 18 + 18 * (1 / 2 : Rational)⁻¹ * (16 * Quadrature.densityTimeSlope 1 1))

/-- The two original period grids read the same signed curvature at every retained spatial tag.

The original Hessian and metric are unchanged. The payment scales with
the two independently chosen period widths at that same determinant.
-/
public theorem curvatureSource_period_sub_le (first last : Quadrature) (tag : Canonical)
    (inside : Box.unit.Contains tag) :
    Fraction.abs (curvatureSource first tag - curvatureSource last tag) ≤
      curvaturePeriodRate * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) := by
  let det := graphDeterminant tag.re tag.im
  let gaussian : Rational := -(4 * tag.re ^ 2) / det ^ 2
  let weight (grid : Quadrature) := grid.density det / grid.fullTurnDenominator
  have floor := one_le_graphDeterminant tag.re tag.im
  have upper := graphDeterminant_upper tag inside
  have detSquare : 1 ≤ det ^ 2 :=
    (show (1 : Rational) = 1 ^ 2 by decide +kernel).trans_le
      (Arithmetic.pow_le_pow_direct (by decide +kernel) floor 2)
  have denom := (show (0 : Rational) < 1 by decide +kernel).trans_le detSquare
  have xSq : tag.re ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct inside.1 inside.2.1 2).trans_eq (by decide +kernel)
  have numeratorNonnegative : 0 ≤ 4 * tag.re ^ 2 :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct _)
  have numerator : 4 * tag.re ^ 2 ≤ 4 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct xSq (by decide +kernel)).trans_eq (by decide +kernel)
  have gaussianBound : Fraction.abs gaussian ≤ 4 := by
    unfold gaussian
    rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_neg_direct,
      abs_of_nonnegative numeratorNonnegative, abs_of_nonnegative (Field.inv_pos_direct denom).le]
    exact (Field.divide_le_self numeratorNonnegative detSquare).trans numerator
  have comparison := first.normalized_density_depth_error last (lower := 1) (upper := 18)
    (by decide +kernel) le_rfl floor upper
  have geometry (grid : Quadrature) : curvatureSource grid tag = gaussian * weight grid := by
    rw [curvatureSource_formula]
    dsimp only [gaussian, weight, det]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [geometry, geometry]
  rw [show gaussian * weight first - gaussian * weight last = gaussian * (weight first - weight last) by ring1,
    abs_mul_direct]
  exact (Arithmetic.mul_le_mul_direct gaussianBound comparison (Arithmetic.abs_nonneg_direct _)
    (by decide +kernel)).trans_eq (by unfold curvaturePeriodRate; ring1)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
