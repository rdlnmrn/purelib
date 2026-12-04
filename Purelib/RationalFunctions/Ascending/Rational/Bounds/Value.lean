module

public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Secant
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field

/-!
# Retained interval value bounds

A successful original denominator attempt pays the value bound using the same
retained numerator Horner bank.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Rational

variable {expression : RationalPolynomial} {interval : Rat.Interval.Bounds}

namespace SecantAttempt

/-- The same successful denominator certificate and original bank pay each bounded value. -/
theorem valueBounds (attempt : SecantAttempt expression interval)
    (certificate : Sign.Interval.Basic.Certificate attempt.denominator.val interval)
    (time : Rational) (inside : interval.Contains time) :
    attempt.original.val.ValueBounds (Gaussian.Cast.Path.ofCoordinate time)
      certificate.squaredFloor attempt.values.numeratorBounds.value :=
  valueBounds_ofSign attempt.original.val attempt.numerator.property attempt.denominator.property attempt.values
    certificate time inside

/-- A retained quotient value bound pays its domain and real-coordinate square ceiling. -/
private theorem value_real_sq_ofBounds (attempt : SecantAttempt expression interval)
    (floor : Rational) (time : Rational)
    (bounds : attempt.original.val.ValueBounds ⟨time, 0⟩ floor attempt.values.numeratorBounds.value) :
    attempt.original.val.Defined ⟨time, 0⟩ ∧
      0 ≤ attempt.values.numeratorBounds.value / floor ∧
      (attempt.original.val.eval ⟨time, 0⟩).re ^ 2 ≤
        attempt.values.numeratorBounds.value / floor := by
  have defined : attempt.original.val.Defined ⟨time, 0⟩ := by
    intro zero
    have lower := bounds.2.1
    rewrite [zero, Canonical.normSq_zero] at lower
    exact (not_lt_of_ge lower) bounds.1
  have normBound := attempt.original.val.eval_normSq_le ⟨time, 0⟩ defined
    floor attempt.values.numeratorBounds.value bounds.1 bounds.2.1 bounds.2.2
  let value := attempt.original.val.eval ⟨time, 0⟩
  have imaginaryNonnegative : 0 ≤ value.im * value.im :=
    (Fraction.Order.Arithmetic.sq_nonneg_direct value.im).trans_eq (pow_two value.im)
  have realBound : value.re ^ 2 ≤ value.normSq := by
    have paid := Fraction.Order.Arithmetic.add_le_add_right_direct imaginaryNonnegative (value.re * value.re)
    calc
      value.re ^ 2 = 0 + value.re * value.re := (pow_two value.re).trans (Fraction.Field.zero_add _).symm
      _ ≤ value.im * value.im + value.re * value.re := paid
      _ = value.normSq := Fraction.Field.add_comm _ _
  have actual := realBound.trans normBound
  exact ⟨defined, (Fraction.Order.Arithmetic.sq_nonneg_direct _).trans actual, actual⟩

/-- A genuine denominator floor bounds the original quotient's real value.

The same original dense tables and numerator Horner cache pay the domain and
square bound at the admitted interval point. No sign classifier or positivity
of the quotient is required.
-/
theorem value_real_sq_ofFloor (attempt : SecantAttempt expression interval)
    (floor : Rational) (positive : 0 < floor) (time : Rational) (inside : interval.Contains time)
    (lower : floor ≤ attempt.denominator.val.eval time ^ 2) :
    attempt.original.val.Defined ⟨time, 0⟩ ∧
      0 ≤ attempt.values.numeratorBounds.value / floor ∧
      (attempt.original.val.eval ⟨time, 0⟩).re ^ 2 ≤ attempt.values.numeratorBounds.value / floor :=
  attempt.value_real_sq_ofBounds floor time
    (valueBounds_ofFloor attempt.original.val attempt.numerator.property attempt.denominator.property attempt.values
      floor positive time inside lower)

/-- A retained denominator certificate gives the original domain and real-coordinate square bound.

The same quotient's retained numerator value and positive denominator floor
supply both the nonzero domain and the bound; no classifier, coefficient or
new observation is constructed.
-/
theorem value_real_sq (attempt : SecantAttempt expression interval)
    (certificate : Sign.Interval.Basic.Certificate attempt.denominator.val interval)
    (time : Rational) (inside : interval.Contains time) :
    attempt.original.val.Defined ⟨time, 0⟩ ∧
      0 ≤ attempt.values.numeratorBounds.value / certificate.squaredFloor ∧
      (attempt.original.val.eval ⟨time, 0⟩).re ^ 2 ≤
        attempt.values.numeratorBounds.value / certificate.squaredFloor :=
  attempt.value_real_sq_ofBounds certificate.squaredFloor time (attempt.valueBounds certificate time inside)

end SecantAttempt

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

end
