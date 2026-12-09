module

import Purelib.Curves.Superelliptic.Differentials.Polynomial.Ceiling
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Variation
public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Approximation.Rational.Budget.Quotient
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Tactic.Ring

/-! # A common error multiplier for the original branch density models -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.Approximation.Rational.Budget.Quotient (quotientBound)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- The cleared variation multiplier increases with the supplied squared parameter radius. -/
private theorem xVariation_le (rows : curve.RowPolynomials coefficients) (source : Box)
    {region envelope : Box} (radius : region.normSqBound ≤ envelope.normSqBound) :
    rows.xVariationBound source region ≤ rows.xVariationBound source envelope := by
  rw [rows.xVariationBound_eq, rows.xVariationBound_eq]
  apply Arithmetic.mul_le_mul_of_nonneg_left_direct _
    (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le (sheets - 1)))
  apply IndexedBudget.sumFin_le
  intro row
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct region.normSqBound_nonneg radius _)
    (Bounds.Box.denseLipschitzBound_pos (rows.val row) source).le

/-- A positive uniform multiplier for the original branch density error on the parameter envelope.

A single source box bounds the cleared numerator and the original
polynomial derivative at every paid base reading. The original inverse
margin and derivative variation coefficient remain the scalar denominators.
-/
public def densityGain (rows : curve.RowPolynomials coefficients) (source envelope : Box)
    (margin remainder : Rational) : Rational :=
  let motion := 16 / margin
  max 1 (normSq (sheets : Canonical) *
    quotientBound (2 * rows.xVariationBound source envelope) (max 1 (rows.clearedHornerCeiling source envelope).value)
      (Bounds.Box.denseEvalNormMajorant (GCD.derivative curve.polynomial) source) margin motion
      (4 * remainder * motion))

/-- The source gain has a fixed positive floor, even when the mixed differential vanishes. -/
public theorem densityGain_positive (rows : curve.RowPolynomials coefficients) (source envelope : Box)
    (margin remainder : Rational) : 0 < densityGain rows source envelope margin remainder :=
  (by decide : (0 : Rational) < 1).trans_le (Basic.le_max_left _ _)

/-- The original density error is bounded by a uniform multiplier times its actual spatial and stage allowance.

Only the original retained coefficient and derivative readings at the
actual paid base enter the coefficient comparisons. The radius may be
reduced without replacing the original source chart or inverse margin.
-/
public theorem density_le_gain_of_paid (rows : curve.RowPolynomials coefficients) (source envelope region : Box)
    {base : Canonical} (baseInside : source.Contains base)
    (radius : region.normSqBound ≤ envelope.normSqBound)
    {margin remainder : Rational} (marginPositive : 0 < margin) (remainderNonnegative : 0 ≤ remainder)
    (paid : Rational) (paidNonnegative : 0 ≤ paid) :
    let motion := 16 * paid / margin
    normSq (sheets : Canonical) * quotientBound (2 * rows.xVariationBound source region)
      (Bounds.Box.denseEvalNormMajorant (curve.clearedPolynomial coefficients rows base) region)
      (normSq ((GCD.derivative curve.polynomial).eval base)) margin motion (4 * remainder * motion) ≤
        densityGain rows source envelope margin remainder * paid := by
  let motion := 16 * paid / margin
  let remainderMotion := 4 * remainder * motion
  let originalSlope := 2 * rows.xVariationBound source region
  let originalNumerator := Bounds.Box.denseEvalNormMajorant (curve.clearedPolynomial coefficients rows base) region
  let originalDenominator := normSq ((GCD.derivative curve.polynomial).eval base)
  let slope := 2 * rows.xVariationBound source envelope
  let numerator := max 1 (rows.clearedHornerCeiling source envelope).value
  let denominator := Bounds.Box.denseEvalNormMajorant (GCD.derivative curve.polynomial) source
  let sheetNorm := normSq (sheets : Canonical)
  have motionNonnegative : 0 ≤ motion := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) paidNonnegative) marginPositive.le
  have remainderMotionNonnegative : 0 ≤ remainderMotion :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) remainderNonnegative) motionNonnegative
  have slopeBound : originalSlope ≤ slope := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (xVariation_le rows source radius) (by decide)
  have slopeNonnegative : 0 ≤ slope := Arithmetic.mul_nonneg_direct (by decide)
    (rows.xVariationBound_nonneg source envelope)
  have numeratorBound : originalNumerator ≤ numerator := rows.clearedNormMajorant_le source envelope baseInside radius
  have denominatorBound : originalDenominator ≤ denominator :=
    Bounds.Box.normSq_eval_le_denseEvalNormMajorant (GCD.derivative curve.polynomial) baseInside
  have first : originalSlope * motion * originalDenominator ≤ slope * motion * denominator :=
    Arithmetic.mul_le_mul_direct (Arithmetic.mul_le_mul_of_nonneg_right_direct slopeBound motionNonnegative)
      denominatorBound (normSq_nonneg _) (Arithmetic.mul_nonneg_direct slopeNonnegative motionNonnegative)
  have second : originalNumerator * remainderMotion ≤ numerator * remainderMotion :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct numeratorBound remainderMotionNonnegative
  have quotient : quotientBound originalSlope originalNumerator originalDenominator margin motion remainderMotion ≤
      quotientBound slope numerator denominator margin motion remainderMotion :=
    Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add first second) (by decide))
      (Arithmetic.mul_pos_direct marginPositive marginPositive)
  let factor := sheetNorm * quotientBound slope numerator denominator margin
    (16 / margin) (4 * remainder * (16 / margin))
  have exactFactor : sheetNorm * quotientBound slope numerator denominator margin motion remainderMotion =
      factor * paid := by
    unfold factor quotientBound remainderMotion motion
    simp only [Algebra.Field.ExplicitField.div_eq_mul_inv]
    ring1
  exact ((Arithmetic.mul_le_mul_of_nonneg_left_direct quotient (normSq_nonneg _)).trans_eq exactFactor).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right (1 : Rational) factor) paidNonnegative)

/-- The original density error is bounded by a uniform multiplier times its actual spatial and stage allowance.

Only the original retained coefficient and derivative readings at the
actual paid base enter the coefficient comparisons. The radius may be
reduced without replacing the original source chart or inverse margin.
-/
public theorem density_le_gain (rows : curve.RowPolynomials coefficients) (source envelope region : Box)
    {base : Canonical} (baseInside : source.Contains base)
    (radius : region.normSqBound ≤ envelope.normSqBound)
    {margin remainder : Rational} (marginPositive : 0 < margin) (remainderNonnegative : 0 ≤ remainder)
    (stage : Nat) :
    let paid := region.normSqBound ^ sheets + quarterRadius 1 stage + quarterRadius 1 stage
    let motion := 16 * paid / margin
    normSq (sheets : Canonical) * quotientBound (2 * rows.xVariationBound source region)
      (Bounds.Box.denseEvalNormMajorant (curve.clearedPolynomial coefficients rows base) region)
      (normSq ((GCD.derivative curve.polynomial).eval base)) margin motion (4 * remainder * motion) ≤
        densityGain rows source envelope margin remainder * paid := by
  let quarter := quarterRadius 1 stage
  have nonnegative : 0 ≤ quarter := quarterRadius_nonneg (by decide) stage
  exact density_le_gain_of_paid rows source envelope region baseInside radius marginPositive remainderNonnegative
    (region.normSqBound ^ sheets + quarter + quarter)
    (add_nonneg (add_nonneg (Arithmetic.pow_nonneg_direct region.normSqBound_nonneg sheets) nonnegative) nonnegative)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial
