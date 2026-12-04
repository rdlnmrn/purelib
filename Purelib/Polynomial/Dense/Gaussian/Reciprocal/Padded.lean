module

public import Purelib.Polynomial.Dense.Gaussian.Reciprocal
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.NatCast
import Purelib.Algebra.Semiring.Normalization
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Tactic.Ring

/-! # Differentiation of finite padded reciprocals -/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Reciprocal

open Purelib.Algebra
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Derivative (derivative)

/-- Successive dense degree shifts preserve the same normalized polynomial. -/
private theorem shift_succ (polynomial : CoefficientPolynomial) (degree : Nat) :
    shift (degree + 1) polynomial = shift 1 (shift degree polynomial) := by
  apply Extensionality.gaussian_normalized_eq_of_eval_eq (normalize_shift _ _) (normalize_shift _ _)
  intro point
  rewrite [eval_shift, eval_shift, eval_shift, pow_succ, pow_one]
  ring1

/-- The derivative of a retained shift splits into the original derivative and the degree weight. -/
private theorem shift_derivative (polynomial : CoefficientPolynomial) (point : Scalar) (degree : Nat) :
    point * (derivative (shift degree polynomial)).eval point =
      (degree : Scalar) * (shift degree polynomial).eval point +
        point ^ (degree + 1) * (derivative polynomial).eval point := by
  induction degree with
  | zero =>
      rewrite [shift_zero_exponent, Dense.Derivative.derivative_normalize, Nat.cast_zero, pow_one]
      ring1
  | succ degree previous =>
      rewrite [shift_succ, Dense.Derivative.eval_derivative_shift_one,
        eval_shift 1 (shift degree polynomial) point, pow_one, NatCast.add, Nat.cast_one]
      calc
        _ = point * (point * (derivative (shift degree polynomial)).eval point) +
            point * (shift degree polynomial).eval point := by ring1
        _ = _ := by rewrite [previous, pow_succ point (degree + 1)]; ring1

/-- The derivative identity for a reciprocal padded to its displayed clearing degree.

The same padded reciprocal is used in both terms. Its derivative retains
the additional power contribution even when the original polynomial has
lower natural degree or is zero.
-/
theorem padded_derivative_identity (polynomial : CoefficientPolynomial) (degree : Nat)
    (bound : polynomial.natDegree ≤ degree) (point : Scalar) (pointNonzero : point ≠ 0) :
    point ^ degree * (derivative polynomial).eval point⁻¹ +
      point ^ 2 * (derivative (padded polynomial degree)).eval point =
        (degree : Scalar) * point * (padded polynomial degree).eval point := by
  cases zero : polynomial.isZero with
  | true =>
      have originalZero := normalize_eq_zero_of_isZero zero
      have reversedZero : reversed polynomial = 0 := by
        unfold reversed
        rewrite [originalZero]
        rfl
      have paddedZero : padded polynomial degree = 0 := by
        unfold padded
        rewrite [reversedZero, shift_zero]
        rfl
      rewrite [← Dense.Derivative.derivative_normalize polynomial, originalZero, paddedZero,
        Dense.Derivative.derivative_zero, eval_zero point⁻¹, eval_zero point]
      ring1
  | false =>
      let offset := degree - polynomial.natDegree
      have degreeEq : offset + polynomial.natDegree = degree := Nat.sub_add_cancel bound
      have shiftValue := eval_shift offset (reversed polynomial) point
      have derivativeShift := shift_derivative (reversed polynomial) point offset
      have original := reversed_derivative_identity polynomial zero point pointNonzero
      change point ^ degree * (derivative polynomial).eval point⁻¹ +
        point ^ 2 * (derivative (shift offset (reversed polynomial))).eval point =
          (degree : Scalar) * point * (shift offset (reversed polynomial)).eval point
      rewrite [← degreeEq, pow_add point offset polynomial.natDegree, NatCast.add]
      calc
        _ = point ^ offset * point ^ polynomial.natDegree * (derivative polynomial).eval point⁻¹ +
            point * (point * (derivative (shift offset (reversed polynomial))).eval point) := by ring1
        _ = point ^ offset * (point ^ polynomial.natDegree * (derivative polynomial).eval point⁻¹ +
            point ^ 2 * (derivative (reversed polynomial)).eval point) +
            (offset : Scalar) * point * (shift offset (reversed polynomial)).eval point := by
              rewrite [derivativeShift, pow_succ point offset]
              ring1
        _ = _ := by rewrite [original, shiftValue]; ring1

/-- Reversing a finite coefficient list uses its displayed slot count, including any leading zeros. -/
private theorem raw_reversal (point : Scalar) (nonzero : point ≠ 0) :
    ∀ coefficients : List Scalar,
    Ascending.Gaussian.Evaluation.evalCoeffs coefficients point =
      point ^ (coefficients.length - 1) * evalCoeffs point⁻¹ coefficients
  | [] => by
      change (0 : Scalar) = 1 * 0
      ring1
  | [head] => by
      rewrite [evalCoeffs_cons_expansion]
      change head + point * 0 = 1 * (head * 1 + 0)
      ring1
  | head :: next :: tail => by
      let remaining := next :: tail
      have power : point * point ^ (remaining.length - 1) = point ^ remaining.length := by
        cases tail with
        | nil => change point * point ^ 0 = point ^ (0 + 1); rewrite [pow_zero, pow_one, mul_one]; rfl
        | cons first rest =>
            change point * point ^ (rest.length + 1) = point ^ (rest.length + 1 + 1)
            rewrite [pow_succ point (rest.length + 1)]
            exact mul_comm _ _
      have cancel : point ^ remaining.length * (point⁻¹) ^ remaining.length = 1 := by
        rewrite [← Semiring.Normalization.product_pow,
          Field.ExplicitField.mul_inv_cancel point nonzero, one_pow]
        rfl
      change head + point * Ascending.Gaussian.Evaluation.evalCoeffs remaining point =
        point ^ remaining.length * evalCoeffs point⁻¹ (head :: remaining)
      rewrite [raw_reversal point nonzero remaining, evalCoeffs_cons_expansion point⁻¹ head remaining]
      calc
        _ = head + point ^ remaining.length * evalCoeffs point⁻¹ remaining := by
              rewrite [← power]
              ring1
        _ = (point ^ remaining.length * (point⁻¹) ^ remaining.length) * head +
            point ^ remaining.length * evalCoeffs point⁻¹ remaining := by
              rewrite [cancel, one_mul]
              rfl
        _ = _ := by ring1

/-- The actual unnormalized descending slots evaluate as a padded reciprocal.

The displayed count fixes the clearing power independently of which high
coefficient slots vanish. The original slot sequence is used unchanged.
-/
theorem raw_reversal_eval (polynomial : CoefficientPolynomial) (degree : Nat)
    (length : polynomial.coeffs.length = degree + 1) (point : Scalar) (nonzero : point ≠ 0) :
    Ascending.Gaussian.Evaluation.eval ⟨polynomial.coeffs⟩ point =
      point ^ degree * polynomial.eval point⁻¹ := by
  have reading := raw_reversal point nonzero polynomial.coeffs
  rewrite [length, Nat.add_sub_cancel] at reading
  exact reading

end Purelib.Polynomial.Dense.Gaussian.Reciprocal

end
