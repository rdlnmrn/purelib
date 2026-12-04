module
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Data.Rat.Interval.UniformLocalEquality
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Evaluation

open Purelib.Data.Rat

open Purelib

open Purelib.Polynomial

public section

/-!
# Sign constancy for rational polynomial evaluation

The coefficient-computed squared Lipschitz bound specializes the rational
interval sign theorem to the original polynomial evaluations.
-/

namespace Purelib.Polynomial.Dense.Rational.Sign.Interval.Uniform

/-- A positive uniform squared clearance fixes the sign throughout a rational interval.

The coefficient-computed Lipschitz bound supplies a positive local radius.
Finite midpoint subdivisions extend the same nonnegative decision between
any two retained interval points. -/
theorem sign_eq_of_squared_lower (polynomial : (Dense.Basic.DensePolynomial Fraction.Rational)) (interval :
  Data.Rat.Interval.Bounds)
    {lower : Fraction.Rational} (positive : 0 < lower)
    (clearance : ∀ point, interval.Contains point → lower ≤ polynomial.eval point ^ 2)
    {x y : Fraction.Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    decide (0 ≤ polynomial.eval x) = decide (0 ≤ polynomial.eval y) :=
  interval.sign_eq_of_squared_lower polynomial.eval positive
    (Dense.Rational.Bounds.Lipschitz.denseHornerSqBounds_nonneg polynomial interval).2 clearance
    (Dense.Rational.Bounds.Lipschitz.eval_sub_sq_le polynomial interval) xInside yInside

end Purelib.Polynomial.Dense.Rational.Sign.Interval.Uniform

end
