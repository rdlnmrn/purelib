module

import Purelib.Examples.Dynamics.Interval.ThreeCycle
import Purelib.Polynomial.Ascending.Rational.Iteration
import Purelib.Data.Rat.Fraction.Cast

/-! Fixed rational checks for the polynomial interval-map examples. -/

namespace TestPurelib.Dynamics.Interval.ThreeCycle

open Purelib.Data.Rat
open Purelib.Polynomial.Ascending.Rational
open Purelib.Examples.Dynamics.Interval.ThreeCycle

/-- The quadratic reaches its stated interior maximum. -/
example : Evaluation.scalarEval (-(1 / 6)) quadratic = (25 / 24 : Fraction.Rational) := by
  decide

/-- The quadratic has the stated values at both interval endpoints. -/
example : Evaluation.scalarEval (-(6 / 5)) quadratic = (-(14 / 25) : Fraction.Rational) ∧
    Evaluation.scalarEval (21 / 20) quadratic = (-(943 / 800) : Fraction.Rational) := by
  constructor
  · decide
  · rw [show (943 : Fraction.Rational) = Fraction.Cast.fromInt 943 by
          simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 943,
        show (800 : Fraction.Rational) = Fraction.Cast.fromInt 800 by
          simpa only [Nat.cast_ofNat] using Fraction.Cast.natCast_eq_fromInt 800]
    decide

/-- The cubic reaches the upper boundary at its interior critical point. -/
example : Evaluation.scalarEval (1 / 2) cubic = (1 : Fraction.Rational) := by
  exact cubic_cycle.2.1

/-- The cubic's interval assumption matters: outside it the value can be negative. -/
example : Evaluation.scalarEval (11 / 10) cubic < (0 : Fraction.Rational) := by
  decide

/-- The retained polynomial iterate follows the quadratic cycle. -/
example : Evaluation.scalarEval (-1) (Iteration.iterate quadratic 3) = (-1 : Fraction.Rational) := by
  rw [Iteration.scalarEval_iterate]
  decide

end TestPurelib.Dynamics.Interval.ThreeCycle
