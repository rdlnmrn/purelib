module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The unit graph's normalized signed curvature has a uniform rational bound -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Curvature)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialHessian polynomialGaussian_eq polynomialConnection)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The exact original signed height-graph coefficient uses its Hessian determinant and original Gram form. -/
public theorem curvatureSource_formula (grid : Quadrature) (tag : Canonical) :
    let det := graphDeterminant tag.re tag.im
    curvatureSource grid tag = -(4 * tag.re ^ 2) / det ^ 2 * grid.density det / grid.fullTurnDenominator := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let expression := Curvature.Expressions.ofConnection (polynomialConnection height)
  let det := graphDeterminant tag.re tag.im
  have identity := curvatureSource_intrinsic expression grid tag
  dsimp only at identity
  rw [polynomialGaussian_eq, graphDeterminant_eq, Arc.hessian_eq] at identity
  change curvatureSource grid tag = (⟨2 * (1 + tag.im), 2 * tag.re, 2 * tag.re, 0⟩ :
    Matrix Rational).determinant / det ^ 2 * grid.density det / grid.fullTurnDenominator at identity
  have hessian : (⟨2 * (1 + tag.im), 2 * tag.re, 2 * tag.re, 0⟩ : Matrix Rational).determinant =
      -(4 * tag.re ^ 2) := by unfold Matrix.determinant; ring1
  rw [hessian] at identity
  exact identity

/-- The same original sampled Gaussian coefficient is bounded by two in every retained period grid.

The original Hessian determinant is negative four times the squared
abscissa. One original Gram determinant cancels against the rational
density upper bound, and the Euclidean denominator is at least four.
-/
public theorem curvatureSource_uniform (grid : Quadrature) (tag : Canonical) (inside : Box.unit.Contains tag) :
    -(2 : Rational) ≤ curvatureSource grid tag ∧ curvatureSource grid tag ≤ 0 := by
  let det := graphDeterminant tag.re tag.im
  let weight := grid.density det / det
  let curvature := (4 * tag.re ^ 2 * weight / det) / grid.fullTurnDenominator
  have identity := curvatureSource_formula grid tag
  have signed : curvatureSource grid tag = -curvature := identity.trans (by
    dsimp only [curvature, weight]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_pow_direct]
    ring1)
  have detFloor : 1 ≤ det := one_le_graphDeterminant tag.re tag.im
  have detPos := (show (0 : Rational) < 1 by decide +kernel).trans_le detFloor
  have density := grid.density_bounds (lower := 1) (upper := det) (by decide +kernel) le_rfl detFloor le_rfl
  have weightNonnegative : 0 ≤ weight := Field.div_nonneg_direct density.1 detPos.le
  have weightBound : weight ≤ 2 :=
    (Field.div_le_iff_pos detPos).mpr (density.2.trans_eq (by
      rw [show ((1 / 2 : Rational)⁻¹) = 2 by decide +kernel]
      ring1))
  have xBound := (Arithmetic.pow_le_pow_direct inside.1 inside.2.1 2).trans_eq
    (show (1 : Rational) ^ 2 = 1 by decide +kernel)
  have xSq := Arithmetic.sq_nonneg_direct tag.re
  have rawNonnegative : 0 ≤ 4 * tag.re ^ 2 * weight :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) xSq) weightNonnegative
  have rawBound : 4 * tag.re ^ 2 * weight ≤ 8 :=
    (Arithmetic.mul_le_mul_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct xBound (by decide +kernel))
      weightBound weightNonnegative (by decide +kernel)).trans_eq (by decide +kernel)
  have denomBound := grid.four_le_fullTurnDenominator
  have denomPositive := (show (0 : Rational) < 4 by decide +kernel).trans_le denomBound
  have small : curvature ≤ 2 := (Field.div_le_iff_pos denomPositive).mpr
    (((Field.divide_le_self rawNonnegative detFloor).trans rawBound).trans
      ((show (8 : Rational) = 2 * 4 by decide +kernel).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct denomBound (by decide +kernel))))
  have nonnegative : 0 ≤ curvature :=
    Field.div_nonneg_direct (Field.div_nonneg_direct rawNonnegative detPos.le) denomPositive.le
  rw [signed]
  exact ⟨Arithmetic.neg_le_neg_direct small,
    (Arithmetic.neg_le_neg_direct nonnegative).trans_eq (by decide +kernel)⟩

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
