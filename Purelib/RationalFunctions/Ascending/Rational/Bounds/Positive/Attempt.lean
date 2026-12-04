module

public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Positive
public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Secant

/-!
# Numerator clearance from a retained quotient attempt

A separate finite endpoint classification uses the original numerator and its
retained Horner bank. An inconclusive numerator attempt is distinct from the
original denominator outcome.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.SecantAttempt

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational

variable {expression : RationalPolynomial} {interval : Rat.Interval.Bounds}

set_option genInjectivity false in
/-- The actual numerator sample, allowance and independent finite classification.

Both branches retain the original classifier outcome; failure records only the failed endpoint margin.
The numerator and Horner cache remain those indexed by the supplied original quotient attempt.
-/
structure NumeratorAttempt (attempt : SecantAttempt expression interval) where
  /-- The retained original numerator endpoint sample value. -/
  sampleValue : {actual : Rational // actual = attempt.numerator.val.eval interval.lower}
  /-- The retained exact numerator allowance tested at that endpoint. -/
  allowance : {actual : Rational // actual = attempt.values.numeratorBounds.slope *
    Rat.Interval.Radius.sampleRadiusSq interval interval.lower}
  /-- The actual successful or inconclusive original numerator endpoint classification. -/
  classification :
    {certificate : Sign.Interval.Basic.Certificate attempt.numerator.val interval //
      Sign.Interval.Prepare.certificate? attempt.numerator.val interval = some certificate} ⊕
    {_actual : PUnit.{1} // Sign.Interval.Prepare.certificate? attempt.numerator.val interval = none ∧
      ¬ allowance.val < sampleValue.val ^ 2}

/-- Classify the actual numerator once using its retained quotient Horner cache.

The sample and allowance are computed from the same original table and cache. The classifier returns either
its original certificate or the independently inconclusive failed margin, without rebuilding either Horner bank.
-/
def prepareNumerator (attempt : SecantAttempt expression interval) : NumeratorAttempt attempt := by
  let sampleValue := attempt.numerator.val.eval interval.lower
  let allowance := attempt.values.numeratorBounds.slope * Rat.Interval.Radius.sampleRadiusSq interval interval.lower
  let result := Sign.Interval.Prepare.certificateFromCaches? attempt.numerator.val interval
    attempt.values.numeratorBounds attempt.values.numeratorBounds_original sampleValue rfl allowance rfl
  have original := Sign.Interval.Prepare.certificateFromCaches?_original attempt.numerator.val interval
    attempt.values.numeratorBounds attempt.values.numeratorBounds_original sampleValue rfl allowance rfl
  let classification :
      ({certificate : Sign.Interval.Basic.Certificate attempt.numerator.val interval //
        Sign.Interval.Prepare.certificate? attempt.numerator.val interval = some certificate} ⊕
      {_actual : PUnit.{1} // Sign.Interval.Prepare.certificate? attempt.numerator.val interval = none ∧
        ¬ allowance < sampleValue ^ 2}) := by
    match found : result with
    | some certificate => exact Sum.inl ⟨certificate, original.symm.trans found⟩
    | none =>
        exact Sum.inr ⟨PUnit.unit, original.symm.trans found,
          Sign.Interval.Prepare.certificateFromCaches?_none_margin attempt.numerator.val interval
            attempt.values.numeratorBounds attempt.values.numeratorBounds_original sampleValue rfl allowance rfl found⟩
  exact ⟨⟨sampleValue, rfl⟩, ⟨allowance, rfl⟩, classification⟩

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.SecantAttempt

end
