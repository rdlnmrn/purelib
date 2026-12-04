module

public import Purelib.RationalFunctions.Ascending.Rational.Bounds.Interval
public import Purelib.Polynomial.Dense.Rational.Sign.Interval.Prepare

/-!
# Finite secant-bound preparation

The original rational expression and its retained dense tables own the
single finite Horner and endpoint-sign attempt. Failure is inconclusive.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Rational

set_option genInjectivity false in
/-- A finite original-expression attempt with its tables, Horner caches and actual classifier outcome.

The two branches retain either the original returned sign certificate or the original failed strict margin.
The latter records only this one lower-endpoint attempt, not a zero or impossibility claim.
-/
structure SecantAttempt (expression : RationalPolynomial) (interval : Rat.Interval.Bounds) where
  /-- The same original rational expression. -/
  original : {actual : RationalPolynomial // actual = expression}
  /-- The retained original dense numerator table. -/
  numerator : {actual : DensePolynomial Rational // actual = Dense.toDense original.val.numerator}
  /-- The retained original dense denominator table. -/
  denominator : {actual : DensePolynomial Rational // actual = Dense.toDense original.val.denominator}
  /-- The retained derivative of the original numerator table. -/
  numeratorDerivative : {actual : DensePolynomial Rational // actual = Dense.Derivative.derivative numerator.val}
  /-- The retained derivative of the original denominator table. -/
  denominatorDerivative : {actual : DensePolynomial Rational //
    actual = Dense.Derivative.derivative denominator.val}
  /-- The same complete quotient-bound bank. -/
  values : Quotient.Values numerator.val denominator.val numeratorDerivative.val denominatorDerivative.val interval
  /-- The retained original endpoint sample value. -/
  sampleValue : {actual : Rational // actual = denominator.val.eval interval.lower}
  /-- The retained exact allowance tested at that endpoint. -/
  allowance : {actual : Rational // actual = values.denominatorBounds.slope *
    Rat.Interval.Radius.sampleRadiusSq interval interval.lower}
  /-- The actual successful or inconclusive original endpoint classification. -/
  classification :
    {certificate : Sign.Interval.Basic.Certificate denominator.val interval //
      Sign.Interval.Prepare.certificate? denominator.val interval = some certificate} ⊕
    {_actual : PUnit.{1} // Sign.Interval.Prepare.certificate? denominator.val interval = none ∧
      ¬ allowance.val < sampleValue.val ^ 2}

/-- Attempt the original endpoint sign while adopting the supplied original quotient caches.

The four tables and six-value quotient bank remain the supplied values. Its denominator Horner slope,
the actual endpoint sample and the computed allowance feed the same original classifier once.
-/
def prepareSecantOfValues (expression : RationalPolynomial) (interval : Rat.Interval.Bounds)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    SecantAttempt expression interval := by
  let sampleValue := denominator.eval interval.lower
  let allowance := values.denominatorBounds.slope * Rat.Interval.Radius.sampleRadiusSq interval interval.lower
  let result := Sign.Interval.Prepare.certificateFromCaches? denominator interval
    values.denominatorBounds values.denominatorBounds_original sampleValue rfl allowance rfl
  have original := Sign.Interval.Prepare.certificateFromCaches?_original denominator interval
    values.denominatorBounds values.denominatorBounds_original sampleValue rfl allowance rfl
  let classification :
      ({certificate : Sign.Interval.Basic.Certificate denominator interval //
        Sign.Interval.Prepare.certificate? denominator interval = some certificate} ⊕
      {_actual : PUnit.{1} // Sign.Interval.Prepare.certificate? denominator interval = none ∧
        ¬ allowance < sampleValue ^ 2}) := by
    match found : result with
    | some certificate =>
        exact Sum.inl ⟨certificate, original.symm.trans found⟩
    | none =>
        exact Sum.inr ⟨PUnit.unit, original.symm.trans found,
          Sign.Interval.Prepare.certificateFromCaches?_none_margin denominator interval
            values.denominatorBounds values.denominatorBounds_original sampleValue rfl allowance rfl found⟩
  exact ⟨⟨expression, rfl⟩, ⟨numerator, numeratorOriginal⟩, ⟨denominator, denominatorOriginal⟩,
    ⟨numeratorDerivative, numeratorDerivativeOriginal⟩, ⟨denominatorDerivative, denominatorDerivativeOriginal⟩, values,
    ⟨sampleValue, rfl⟩, ⟨allowance, rfl⟩, classification⟩

/-- The cache-adopting attempt retains the exact supplied expression and quotient bank. -/
theorem prepareSecantOfValues_original (expression : RationalPolynomial) (interval : Rat.Interval.Bounds)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval) :
    let actual := prepareSecantOfValues expression interval numerator denominator numeratorDerivative
      denominatorDerivative
      numeratorOriginal denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal values
    actual.original.val = expression ∧ HEq actual.values values := by
  exact ⟨rfl, HEq.rfl⟩

/-- Build the original finite quotient caches once, then attempt their same endpoint classifier. -/
def prepareSecant (expression : RationalPolynomial) (interval : Rat.Interval.Bounds) :
    SecantAttempt expression interval :=
  let numerator := Dense.toDense expression.numerator
  let denominator := Dense.toDense expression.denominator
  let numeratorDerivative := Dense.Derivative.derivative numerator
  let denominatorDerivative := Dense.Derivative.derivative denominator
  let values := Quotient.Values.ofPolynomials numerator denominator numeratorDerivative denominatorDerivative interval
  prepareSecantOfValues expression interval numerator denominator numeratorDerivative denominatorDerivative
    rfl rfl rfl rfl values

namespace SecantAttempt

variable {expression : RationalPolynomial} {interval : Rat.Interval.Bounds}

/-- A successful retained certificate and the same quotient bank pay every original bounded secant. -/
theorem bounds (attempt : SecantAttempt expression interval)
    (certificate : Sign.Interval.Basic.Certificate attempt.denominator.val interval)
    (first second : Rational) (firstInside : interval.Contains first) (secondInside : interval.Contains second) :
    attempt.original.val.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
      certificate.squaredFloor (secantBound attempt.values) :=
  secantBounds_ofSign attempt.original.val attempt.numerator.property attempt.denominator.property
    attempt.numeratorDerivative.property attempt.denominatorDerivative.property attempt.values certificate
    first second firstInside secondInside

end SecantAttempt

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

end
