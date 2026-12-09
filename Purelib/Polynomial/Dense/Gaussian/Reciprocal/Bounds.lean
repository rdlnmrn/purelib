module
import Purelib.Data.Rat.Fraction
import Purelib.Polynomial.Dense.Gaussian.Degree
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.LeadingDominance
public import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.Polynomial.Dense.Gaussian.Coefficients.LeadingSplit
import Purelib.Polynomial.Dense.Gaussian.Coefficients.Tail
public import Purelib.Polynomial.Dense.Gaussian.Reciprocal
import Mathlib.Algebra.Ring.Defs
import Purelib.Algebra.Semiring.Normalization
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Data.Rat.Fraction.Order

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients renaming CoefficientPolynomial -> GaussianPolynomial

/-!
# Reciprocal polynomial bounds at the coefficient radius

The original coefficient radius controls the reversed polynomial throughout
its reciprocal disk. A quarter-sized tail bound supplies a uniform positive
radicand margin, including the chart origin.
-/

namespace Purelib.Polynomial.Dense.Gaussian.Reciprocal.Bounds

open Purelib.Data Purelib.Data.Rat Purelib.Polynomial
open Purelib.Algebra.Semiring.Normalization (product_pow)

public section

/-- Four times the lower coefficient weight fits below the outer-radius bound.

A nonzero polynomial has positive leading quadrance. Multiplying the scalar
quotient bound by that same quadrance yields the coefficient-radius inequality. -/
theorem four_weight_le (polynomial : GaussianPolynomial) (nonzero : polynomial.isZero =
  false) :
    4 * Bounds.RootRadius.denseLowerCoefficientWeight polynomial ≤
      Gaussian.Norm.Basic.normSq polynomial.leadingCoeff *
        Bounds.RootRadius.denseLargeSquareRadius polynomial ^ 2 := by
  let weight := Bounds.RootRadius.denseLowerCoefficientWeight polynomial
  let leading := Gaussian.Norm.Basic.normSq polynomial.leadingCoeff
  let quotient := weight / leading
  have leadingPositive : 0 < leading :=
    Gaussian.Norm.Basic.normSq_pos (Basic.DensePolynomial.leadingCoeff_ne_zero nonzero)
  have quotientNonnegative : 0 ≤ quotient :=
    Field.div_nonneg_direct (Bounds.RootRadius.denseLowerCoefficientWeight_nonneg
      polynomial) leadingPositive.le
  have quotient_eq : leading * quotient = weight := by
    rw [_root_.mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ leadingPositive.ne'
  have elementary : 4 * quotient ≤ (quotient + 1) ^ 2 := by
    calc
      _ ≤ 4 * quotient + (quotient - 1) ^ 2 :=
        le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _)
      _ = _ := by ring1
  have radiusBound : quotient + 1 ≤ Bounds.RootRadius.denseLargeSquareRadius polynomial :=
    Basic.le_max_right _ _
  have squares := Arithmetic.pow_le_pow_direct
    (add_nonneg quotientNonnegative (by decide : (0 : Fraction.Rational) ≤ 1)) radiusBound 2
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (elementary.trans squares) leadingPositive.le
  change 4 * weight ≤ _
  calc
    _ = leading * (4 * quotient) := by rw [show leading * (4 * quotient) = 4 * (leading * quotient) by ring1,
      quotient_eq]
    _ ≤ _ := scaled

/-- The reversed nonconstant tail equals a scaled lower-term inverse evaluation.

For a positive-degree polynomial and nonzero point, the original leading term
cancels using the product of the point and inverse-point powers. -/
private theorem reversed_tail (polynomial : GaussianPolynomial) (degreePositive : 0 <
  polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (pointNonzero : point ≠ 0) :
    (reversed polynomial).eval point - polynomial.leadingCoeff =
      point ^ polynomial.natDegree * (Coefficients.Tail.lowerTermsPolynomial polynomial).eval point⁻¹ :=
        open Purelib.Algebra.Field in by
  have powers : point ^ polynomial.natDegree * (point⁻¹) ^ polynomial.natDegree = 1 := by
    rw [← product_pow, ExplicitField.mul_inv_cancel point pointNonzero, one_pow]
  rw [reversed_identity polynomial point pointNonzero,
    ← Coefficients.LeadingSplit.leadingMonomial_add_lowerTerms_eval degreePositive,
      Coefficients.LeadingSplit.leadingMonomial_eval degreePositive]
  calc
    _ = polynomial.leadingCoeff * (point ^ polynomial.natDegree * (point⁻¹) ^ polynomial.natDegree) +
        point ^ polynomial.natDegree * (Coefficients.Tail.lowerTermsPolynomial polynomial).eval point⁻¹ -
          polynomial.leadingCoeff := by ring1
    _ = _ := by rw [powers]; ring1

/-- The original coefficient weight bounds the reversed tail quadrance.

The point has quadrance at most one and the polynomial has positive degree.
Zero gives an explicit constant readback; elsewhere inverse powers cancel. -/
theorem tail_bound (polynomial : GaussianPolynomial) (degreePositive : 0 <
  polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (unitBound : Gaussian.Norm.Basic.normSq point ≤ 1) :
    Gaussian.Norm.Basic.normSq ((reversed polynomial).eval point -
      polynomial.leadingCoeff) ≤
      Bounds.RootRadius.denseLowerCoefficientWeight polynomial * Gaussian.Norm.Basic.normSq
        point := open Purelib.Algebra.Field in by
  by_cases zero : point = 0
  · subst point
    rw [reversed_origin, _root_.sub_self, Gaussian.Norm.Basic.normSq_zero]
    have zeroProduct : Bounds.RootRadius.denseLowerCoefficientWeight polynomial * 0 = (0 :
      Fraction.Rational) := by ring1
    rw [zeroProduct]
  · have reciprocalNorm : Gaussian.Norm.Basic.normSq point⁻¹ = (Gaussian.Norm.Basic.normSq point)⁻¹ :=
      by rw [Gaussian.Field.inv_eq, Gaussian.Field.normSq_inv point zero]
    have inverseLower : 1 ≤ Gaussian.Norm.Basic.normSq point⁻¹ := by
      rw [reciprocalNorm]
      have inverse := Field.inv_le_inv_of_pos_direct (Gaussian.Norm.Basic.normSq_pos zero) unitBound
      simpa only [show (1 : Fraction.Rational)⁻¹ = 1 from by decide] using inverse
    have upper : Gaussian.Norm.Basic.normSq point⁻¹ ≤ 2 * Gaussian.Norm.Basic.normSq point⁻¹ := by
      calc
        _ ≤ Gaussian.Norm.Basic.normSq point⁻¹ + Gaussian.Norm.Basic.normSq point⁻¹ :=
          le_add_of_nonneg_right (Gaussian.Norm.Basic.normSq_nonneg _)
        _ = _ := by ring1
    have lower := Bounds.LeadingDominance.normSq_lowerTermsPolynomial_eval_le degreePositive upper
      inverseLower
    rw [reversed_tail polynomial degreePositive point zero, Gaussian.Norm.Basic.normSq_mul, Gaussian.Power.normSq_pow]
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct lower
      (Arithmetic.pow_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg point) polynomial.natDegree)
    apply scaled.trans_eq
    have cancel : Gaussian.Norm.Basic.normSq point * Gaussian.Norm.Basic.normSq point⁻¹ = 1 := by
      rw [← Gaussian.Norm.Basic.normSq_mul, ExplicitField.mul_inv_cancel point zero, Gaussian.Norm.Basic.normSq_one]
    have degree : polynomial.natDegree = (polynomial.natDegree - 1) + 1 := by omega
    have step := congrArg (fun exponent => Gaussian.Norm.Basic.normSq point ^ exponent) degree
    rw [pow_succ] at step
    rw [step]
    calc
      _ = Bounds.RootRadius.denseLowerCoefficientWeight polynomial * Gaussian.Norm.Basic.normSq
        point *
          (Gaussian.Norm.Basic.normSq point * Gaussian.Norm.Basic.normSq point⁻¹) ^
            (polynomial.natDegree - 1) := by rw [product_pow]; ring1
      _ = _ := by rw [cancel, one_pow]; ring1

/-- The coefficient-computed outer radius has square at least one. -/
theorem radius_square_one_le (polynomial : GaussianPolynomial) : 1 ≤
  Bounds.RootRadius.denseLargeSquareRadius polynomial ^ 2 := by
  simpa only [one_pow] using Arithmetic.pow_le_pow_direct
    (by decide : (0 : Fraction.Rational) ≤ 1) (Bounds.RootRadius.one_le_denseLargeSquareRadius
      polynomial) 2

/-- The disk is defined by a denominator-cleared inequality at the same
coefficient radius as the original outer square. -/
@[expose] def InDisk (polynomial : GaussianPolynomial) (point :
  Gaussian.Basic.Canonical) : Prop :=
  Bounds.RootRadius.denseLargeSquareRadius polynomial ^ 2 * Gaussian.Norm.Basic.normSq point ≤ 1

/-- The denominator-cleared reciprocal-disk condition implies quadrance at most one. -/
theorem disk_unit_bound {polynomial : GaussianPolynomial} {point :
  Gaussian.Basic.Canonical} (inside :
  InDisk polynomial point) :
    Gaussian.Norm.Basic.normSq point ≤ 1 := by
  calc
    _ = 1 * Gaussian.Norm.Basic.normSq point := by ring1
    _ ≤ Bounds.RootRadius.denseLargeSquareRadius polynomial ^ 2 * Gaussian.Norm.Basic.normSq
      point :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (radius_square_one_le polynomial)
        (Gaussian.Norm.Basic.normSq_nonneg point)
    _ ≤ _ := inside

/-- On the reciprocal disk, four times the reversed-tail quadrance is bounded by the original leading-coefficient
quadrance. -/
theorem disk_tail_bound (polynomial : GaussianPolynomial) (degreePositive : 0 <
  polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (inside : InDisk polynomial point) :
    4 * Gaussian.Norm.Basic.normSq ((reversed polynomial).eval point -
      polynomial.leadingCoeff) ≤ Gaussian.Norm.Basic.normSq polynomial.leadingCoeff := by
  have tail := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (tail_bound polynomial degreePositive point (disk_unit_bound inside)) (by decide : (0 : Fraction.Rational) ≤ 4)
  have weight := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (four_weight_le polynomial (Degree.Global.isZero_false_of_natDegree_pos degreePositive))
      (Gaussian.Norm.Basic.normSq_nonneg point)
  have radius := Arithmetic.mul_le_mul_of_nonneg_left_direct inside (Gaussian.Norm.Basic.normSq_nonneg
    polynomial.leadingCoeff)
  calc
    _ ≤ 4 * (Bounds.RootRadius.denseLowerCoefficientWeight polynomial *
      Gaussian.Norm.Basic.normSq point) := tail
    _ = (4 * Bounds.RootRadius.denseLowerCoefficientWeight polynomial) *
      Gaussian.Norm.Basic.normSq point := by
      ring1
    _ ≤ (Gaussian.Norm.Basic.normSq polynomial.leadingCoeff *
      Bounds.RootRadius.denseLargeSquareRadius polynomial ^ 2) * Gaussian.Norm.Basic.normSq
      point := weight
    _ = Gaussian.Norm.Basic.normSq polynomial.leadingCoeff *
      (Bounds.RootRadius.denseLargeSquareRadius polynomial ^ 2 * Gaussian.Norm.Basic.normSq
      point) := by
      ring1
    _ ≤ Gaussian.Norm.Basic.normSq polynomial.leadingCoeff * 1 := radius
    _ = _ := by ring1

/-- A uniform positive radicand margin on the entire reciprocal disk,
not just on boundary samples or a finite list of corners. -/
theorem disk_lower (polynomial : GaussianPolynomial) (degreePositive : 0 <
  polynomial.natDegree)
    (point : Gaussian.Basic.Canonical) (inside : InDisk polynomial point) :
    Gaussian.Norm.Basic.normSq polynomial.leadingCoeff / 4 ≤ Gaussian.Norm.Basic.normSq
      ((reversed polynomial).eval point) :=
  Gaussian.Norm.Bounds.lower_of_tail _ _ (disk_tail_bound polynomial degreePositive point
    inside)

/-- Throughout the closed exterior, the residual quadrance grows at least as the leading quadrance
times the radial degree power, divided by four.

The reciprocal point lies in the closed disk, where the reversed polynomial has a uniform floor.
The exact homogenization identity restores the original radial power. -/
theorem exterior_lower (polynomial : GaussianPolynomial) (degreePositive : 0 < polynomial.natDegree)
    (point : Gaussian.Basic.Canonical)
    (outside : Bounds.RootRadius.denseLargeSquareRadius polynomial ^ 2 ≤ Gaussian.Norm.Basic.normSq point) :
    Gaussian.Norm.Basic.normSq polynomial.leadingCoeff / 4 * Gaussian.Norm.Basic.normSq point ^ polynomial.natDegree ≤
      Gaussian.Norm.Basic.normSq (polynomial.eval point) := open Purelib.Algebra.Field Gaussian.Norm.Basic in by
  have positive : 0 < normSq point :=
    (show (0 : Fraction.Rational) < 1 by decide).trans_le ((radius_square_one_le polynomial).trans outside)
  have nonzero : point ≠ 0 := fun equal => positive.ne' (equal ▸ normSq_zero)
  have unit : normSq point * normSq point⁻¹ = 1 := by
    rw [← normSq_mul, ExplicitField.mul_inv_cancel point nonzero, normSq_one]
  have inside : InDisk polynomial point⁻¹ :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct outside (normSq_nonneg point⁻¹)).trans_eq unit
  have floor := disk_lower polynomial degreePositive point⁻¹ inside
  rw [reversed_identity polynomial point⁻¹ (ExplicitField.inv_ne_zero nonzero),
    ExplicitField.inverse_inverse_nonzero nonzero, normSq_mul, Gaussian.Power.normSq_pow] at floor
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct floor
    (Arithmetic.pow_nonneg_direct (normSq_nonneg point) polynomial.natDegree)
  apply scaled.trans_eq
  calc
    _ = (normSq point * normSq point⁻¹) ^ polynomial.natDegree * normSq (polynomial.eval point) := by
      rw [product_pow]; ring1
    _ = _ := by rw [unit, one_pow, Fraction.Field.one_mul]

end

end Purelib.Polynomial.Dense.Gaussian.Reciprocal.Bounds
