module

import Purelib.RationalFunctions.Ascending.Rational.Bounds.FirstOrder
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Tactic.Ring

/-! Nonincreasing rational quotient with a vanishing interior derivative. -/

namespace TestPurelib.RationalFunctions.Monotonicity

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- The original quotient `-t³ / (1 + t²)`. -/
private def expression : RationalPolynomial := ⟨⟨[0, 0, 0, -1]⟩, ⟨[1, 0, 1]⟩⟩

/-- The exact cleared numerator is nonpositive, including at zero. -/
private theorem numeratorNonpositive (time : Rational) :
    Evaluation.scalarEval time expression.derivative.numerator ≤ 0 := by
  have coefficients : expression.derivative.numerator = ⟨[0, 0, -3, 0, -1]⟩ := by
    decide +kernel
  rw [coefficients]
  have factor :
      Evaluation.scalarEval time ⟨[0, 0, -3, 0, -1]⟩ = -(time ^ 2 * (3 + time ^ 2)) := by
    change 0 + time * (0 + time * (-3 + time * (0 + time * (-1 + time * 0)))) = _
    ring1
  rw [factor]
  have right := (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 3)
    (Arithmetic.sq_nonneg_direct time)).le
  have product := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct time) right
  simpa only [neg_zero] using Arithmetic.neg_le_neg_direct product

example : (expression.derivativeEval (ofCoordinate 0)).re = 0 := by decide +kernel

example (interval : Interval.Bounds) (bound : Rational)
    (floor : RationalPolynomial.ReducedFloor expression interval bound)
    (rates : RationalPolynomial.FirstOrderBounds floor)
    {first last : Rational} (firstInside : interval.Contains first) (lastInside : interval.Contains last)
    (ordered : first ≤ last) :
    (expression.eval (ofCoordinate last)).re ≤ (expression.eval (ofCoordinate first)).re :=
  rates.nonincreasing_of_numerator_nonpositive firstInside lastInside ordered
    (fun time _ _ => numeratorNonpositive time)

/-- The pointwise sign theorem also covers the totalized quotient-rule reading at a pole. -/
example :
    ((⟨⟨[1]⟩, ⟨[0, 1]⟩⟩ : RationalPolynomial).derivativeEval (ofCoordinate 0)).re ≤ 0 :=
  RationalPolynomial.derivativeEval_re_nonpositive _ 0 (by decide +kernel)

end TestPurelib.RationalFunctions.Monotonicity
