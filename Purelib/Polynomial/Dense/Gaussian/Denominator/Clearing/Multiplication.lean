module

import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Polynomial.Dense.Multiplication.Basic
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing.LCM
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.GaussianInt.Multiplication
import Purelib.Tactic.Ring

/-! # Dense Gaussian multiplication with cleared denominators -/

namespace Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Polynomial
open _root_.Purelib.Polynomial.Dense.Basic (DensePolynomial)
open _root_.Purelib.Polynomial.Dense.Basic.DensePolynomial (eval_mul eval_scale normalize_mul normalize_scale)

/-- The real Gaussian image of a natural common denominator. -/
private def denominator (scale : Nat) : Basic.Canonical := ⟨Fraction.Cast.fromInt (Int.ofNat scale), 0⟩

/-- The direct denominator-one representation agrees with the usual natural cast. -/
private theorem denominator_eq (scale : Nat) :
    denominator scale = ⟨(scale : Fraction.Rational), 0⟩ := by
  rw [denominator, Int.ofNat_eq_natCast, Fraction.Cast.natCast_eq_fromInt]

/-- The real embedding preserves common-denominator products. -/
private theorem denominator_mul (left right : Nat) :
    denominator (left * right) = denominator left * denominator right := by
  rw [denominator_eq, denominator_eq, denominator_eq]
  apply Basic.Canonical.ext
  · change ((left * right : Nat) : Fraction.Rational) = (left : Fraction.Rational) * right - 0 * 0
    rw [Fraction.Cast.natCast_mul_direct, zero_mul,
      Fraction.Arithmetic.sub_eq_add_neg_direct, neg_zero, add_zero]
  · change (0 : Fraction.Rational) = (left : Fraction.Rational) * 0 + 0 * right
    rw [mul_zero, zero_mul, zero_add]

/-- A positive common denominator gives a nonzero real Gaussian value. -/
private theorem denominator_ne_zero {scale : Nat} (positive : 0 < scale) : denominator scale ≠ 0 := by
  rw [denominator_eq]
  intro equal
  exact (Nat.ne_of_gt positive) (Fraction.Cast.Compatibility.natCast_injective_direct
    (congrArg Basic.Canonical.re equal))

/-- Multiply dense Gaussian polynomials after clearing their two least common denominators.

The coefficient convolution uses packed signed integer products. The
product of the two original denominators is restored across the output once. -/
public def multiply (left right : DensePolynomial Basic.Canonical) : DensePolynomial Basic.Canonical :=
  let a := LCM.lcmClear left.coeffs
  let b := LCM.lcmClear right.coeffs
  (Dense.GaussianInt.Multiplication.multiply a.coefficients b.coefficients).scale (denominator (a.scale * b.scale))⁻¹

/-- Clearing restores exactly the original normalized dense product. -/
public theorem multiply_eq (left right : DensePolynomial Basic.Canonical) :
    multiply left right = left * right := by
  unfold multiply
  apply Extensionality.gaussian_normalized_eq_of_eval_eq (normalize_scale _ _) (normalize_mul _ _)
  intro point
  rw [eval_scale, Dense.GaussianInt.Multiplication.eval_multiply, eval_mul]
  let dl := denominator (LCM.lcmClear left.coeffs).scale
  let dr := denominator (LCM.lcmClear right.coeffs).scale
  let dp := denominator ((LCM.lcmClear left.coeffs).scale * (LCM.lcmClear right.coeffs).scale)
  change dp⁻¹ *
    (Dense.GaussianInt.Evaluation.evalIntegers point (LCM.lcmClear left.coeffs).coefficients *
      Dense.GaussianInt.Evaluation.evalIntegers point (LCM.lcmClear right.coeffs).coefficients) =
    left.eval point * right.eval point
  rw [LCM.eval_lcmClear, LCM.eval_lcmClear, ← denominator_eq, ← denominator_eq]
  change dp⁻¹ * ((dl * left.eval point) * (dr * right.eval point)) = left.eval point * right.eval point
  have denominatorProduct : dp = dl * dr := denominator_mul _ _
  have inverseProduct : dp⁻¹ * dp = 1 :=
    Basic.Canonical.inv_mul_cancel dp (denominator_ne_zero
      (Nat.mul_pos (LCM.lcmClear left.coeffs).scalePositive (LCM.lcmClear right.coeffs).scalePositive))
  calc
    _ = (dp⁻¹ * dp) * (left.eval point * right.eval point) := by rw [denominatorProduct]; ring1
    _ = _ := by rw [inverseProduct, one_mul]

end Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing
