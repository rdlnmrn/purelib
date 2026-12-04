module

public import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Data.List.Fold
import Purelib.Data.List.GetD
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Tactic.Ring

namespace Purelib.Polynomial.Dense.Rational.Bounds.Taylor.Zero

open Purelib.Algebra.Field
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Basic.DensePolynomial (evalCoeffs)
open Purelib.Polynomial.Dense.Derivative (derivative derivativeState derivativeStep)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- Reversing an ascending coefficient list adds the current head last in Horner evaluation. -/
private theorem eval_reverse_cons (point coefficient : Rational) (rest : List Rational) :
    evalCoeffs point (coefficient :: rest).reverse = evalCoeffs point rest.reverse * point + coefficient := by
  unfold evalCoeffs
  rw [Reverse.reverse_cons, Fold.foldl_append]
  rfl

/-- Reversing an ascending coefficient list adds the current head last in the original derivative state. -/
private theorem derivativeState_reverse_cons (coefficient : Rational) (rest : List Rational) :
    derivativeState (coefficient :: rest).reverse = derivativeStep (derivativeState rest.reverse) coefficient := by
  unfold derivativeState
  rw [Reverse.reverse_cons, Fold.foldl_append]
  rfl

/-- The value and first two derivatives at zero read the final three original coefficient slots.

The first polynomial in the original derivative state supplies the preceding
Horner value and its derivative. The second polynomial is the retained actual
derivative. Tracking the four scalar readbacks requires only the original
shift, sum and constant identities at zero. -/
private theorem derivativeState_at_zero (coefficients : List Rational) :
    let state := derivativeState coefficients.reverse
    state.1.eval 0 = getD coefficients 0 0 ∧
      state.2.eval 0 = getD coefficients 1 0 ∧
      (derivative state.1).eval 0 = getD coefficients 1 0 ∧
      (derivative state.2).eval 0 = 2 * getD coefficients 2 0 := by
  induction coefficients with
  | nil => exact ⟨rfl, rfl, rfl, by decide⟩
  | cons coefficient rest previous =>
    let state := derivativeState rest.reverse
    have stateReads :
        state.1.eval 0 = getD rest 0 0 ∧ state.2.eval 0 = getD rest 1 0 ∧
          (derivative state.1).eval 0 = getD rest 1 0 := ⟨previous.1, previous.2.1, previous.2.2.1⟩
    dsimp only
    rw [derivativeState_reverse_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (DensePolynomial.shift 1 state.1 + DensePolynomial.constant coefficient).eval 0 = coefficient
      rw [DensePolynomial.eval_add, DensePolynomial.eval_shift, pow_one, mul_zero, zero_add,
        DensePolynomial.eval_constant]
    · change (DensePolynomial.shift 1 state.2 + state.1).eval 0 = getD rest 0 0
      rw [DensePolynomial.eval_add, DensePolynomial.eval_shift, pow_one, mul_zero, zero_add]
      exact stateReads.1
    · change (derivative (DensePolynomial.shift 1 state.1 + DensePolynomial.constant coefficient)).eval 0 =
        getD rest 0 0
      rw [Derivative.eval_derivative_add, Derivative.eval_derivative_shift_one, mul_zero, zero_add,
        Derivative.derivative_constant, DensePolynomial.eval_zero, add_zero]
      exact stateReads.1
    · change (derivative (DensePolynomial.shift 1 state.2 + state.1)).eval 0 = 2 * getD rest 1 0
      rw [Derivative.eval_derivative_add, Derivative.eval_derivative_shift_one, mul_zero, zero_add,
        stateReads.2.1, stateReads.2.2]
      ring1

/-- Three Horner steps separate the constant, linear and quadratic slots from the higher tail. -/
private theorem eval_reverse_split (coefficients : List Rational) (point : Rational) :
    evalCoeffs point coefficients.reverse =
      getD coefficients 0 0 + getD coefficients 1 0 * point + getD coefficients 2 0 * point ^ 2 +
        evalCoeffs point (coefficients.drop 3).reverse * point ^ 3 := by
  cases coefficients with
  | nil =>
    change (0 : Rational) = 0 + 0 * point + 0 * point ^ 2 + 0 * point ^ 3
    ring1
  | cons constant rest =>
    rw [eval_reverse_cons]
    cases rest with
    | nil =>
      change 0 * point + constant = constant + 0 * point + 0 * point ^ 2 + 0 * point ^ 3
      ring1
    | cons linear rest =>
      rw [eval_reverse_cons]
      cases rest with
      | nil =>
        change (0 * point + linear) * point + constant = constant + linear * point + 0 * point ^ 2 + 0 * point ^ 3
        ring1
      | cons quadratic higher =>
        rw [eval_reverse_cons]
        change ((evalCoeffs point higher.reverse * point + quadratic) * point + linear) * point + constant =
          constant + linear * point + quadratic * point ^ 2 + evalCoeffs point higher.reverse * point ^ 3
        ring1

/-- On the unit interval in absolute value, a retained coefficient list pays its Horner value. -/
private theorem eval_reverse_abs_le (coefficients : List Rational) (point : Rational) (unit : Fraction.abs point ≤ 1) :
    Fraction.abs (evalCoeffs point coefficients.reverse) ≤ (coefficients.map Fraction.abs).sum := by
  induction coefficients with
  | nil =>
    change Fraction.abs (0 : Rational) ≤ 0
    decide
  | cons coefficient rest previous =>
    rw [eval_reverse_cons]
    calc
      _ ≤ Fraction.abs (evalCoeffs point rest.reverse * point) + Fraction.abs coefficient := Abs.abs_add_le_direct _ _
      _ = Fraction.abs (evalCoeffs point rest.reverse) * Fraction.abs point
          + Fraction.abs coefficient := by rw [Abs.abs_mul_direct]
      _ ≤ Fraction.abs (evalCoeffs point rest.reverse) + Fraction.abs coefficient := by
        apply Arithmetic.add_le_add_direct _ (le_rfl : Fraction.abs coefficient ≤ Fraction.abs coefficient)
        have contracted := Arithmetic.mul_le_mul_of_nonneg_left_direct unit
          (Arithmetic.abs_nonneg_direct (evalCoeffs point rest.reverse))
        rwa [mul_one] at contracted
      _ ≤ (rest.map Fraction.abs).sum + Fraction.abs coefficient := Arithmetic.add_le_add_direct previous le_rfl
      _ = ((coefficient :: rest).map Fraction.abs).sum := add_comm _ _

/-- Sum the absolute values of the original coefficients of degree at least three.

Reversal locates the low-degree end of the original descending list. Dropping
three slots leaves exactly the coefficients that contribute to a cubic
Taylor remainder at zero. -/
@[expose] public def cubicRemainderBound (polynomial : CoordinatePolynomial) : Rational :=
  ((polynomial.coeffs.reverse.drop 3).map Fraction.abs).sum

/-- The coefficient sum paying the cubic remainder is nonnegative. -/
public theorem cubicRemainderBound_nonnegative (polynomial : CoordinatePolynomial) :
    0 ≤ cubicRemainderBound polynomial := by
  let higher := polynomial.coeffs.reverse.drop 3
  exact (Arithmetic.abs_nonneg_direct (evalCoeffs 0 higher.reverse)).trans
    (eval_reverse_abs_le higher 0 (by decide))

/-- The actual second-order Taylor error is the retained high-degree tail times the clock cubed.

The linear and quadratic terms use the original executable formal derivative,
evaluated once and twice at zero. Terms missing from a short coefficient table
contribute zero. -/
public theorem cubic_remainder_eq (polynomial : CoordinatePolynomial) (point : Rational) :
    polynomial.eval point - polynomial.eval 0 - (derivative polynomial).eval 0 * point -
        (derivative (derivative polynomial)).eval 0 / 2 * point ^ 2 =
      evalCoeffs point (polynomial.coeffs.reverse.drop 3).reverse * point ^ 3 := by
  have derivatives := derivativeState_at_zero polynomial.coeffs.reverse
  dsimp only at derivatives
  rw [Reverse.reverse_reverse] at derivatives
  have linear : (derivative polynomial).eval 0 = getD polynomial.coeffs.reverse 1 0 := derivatives.2.1
  have second : (derivative (derivative polynomial)).eval 0 = 2 * getD polynomial.coeffs.reverse 2 0 :=
    derivatives.2.2.2
  have half : (derivative (derivative polynomial)).eval 0 / 2 = getD polynomial.coeffs.reverse 2 0 := by
    rw [second, mul_comm (2 : Rational)]
    exact ExplicitField.mul_div_cancel_right _ 2 (by decide)
  have expanded := eval_reverse_split polynomial.coeffs.reverse point
  rw [Reverse.reverse_reverse] at expanded
  change polynomial.eval point = _ at expanded
  rw [half, linear, DensePolynomial.eval_at_zero, expanded]
  ring1

/-- The original coefficient sum pays the cubic Taylor error on the rational unit clock.

The bound uses only finite coefficient arithmetic and holds for either sign
of the clock, including zero and both unit endpoints. -/
public theorem cubic_remainder_abs_le
    (polynomial : CoordinatePolynomial) {point : Rational} (unit : Fraction.abs point ≤ 1) :
    Fraction.abs (polynomial.eval point - polynomial.eval 0 - (derivative polynomial).eval 0 * point -
        (derivative (derivative polynomial)).eval 0 / 2 * point ^ 2) ≤
      cubicRemainderBound polynomial * Fraction.abs point ^ 3 := by
  have absCube : Fraction.abs (point ^ 3) = Fraction.abs point ^ 3 := by
    rw [pow_succ point 2, pow_succ point 1, pow_one, Abs.abs_mul_direct, Abs.abs_mul_direct]
    ring1
  rw [cubic_remainder_eq, Abs.abs_mul_direct, absCube]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (eval_reverse_abs_le _ point unit) (Arithmetic.pow_nonneg_direct (Arithmetic.abs_nonneg_direct point) 3)

end Purelib.Polynomial.Dense.Rational.Bounds.Taylor.Zero
