module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Preparation.Fibre
import Purelib.Geometry.Rational.Affine
public import Purelib.Polynomial.Geometry.PolynomialPathDiagnostics
import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Prepare
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Regular hyperelliptic fibres along an affine interval

Two polynomial path bounds track the leading coefficient and the derivative
resultant of the original bivariate coefficient table on the same closed
rational interval. Positive floors certify each fixed-genus fibre. An exact
endpoint zero certifies an obstruction. Remaining cases retain the actual
diagnostic for each affected polynomial.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Preparation.Path

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Basic (Data)

set_option genInjectivity false in
/-- The original leading and derivative-resultant bounds over one oriented affine interval.

Each cache is indexed by its exact source coefficient table, the same origin
and direction, and the same closed interval. The stored path bounds relate
their retained coordinate tables to the corresponding original evaluations.
-/
structure Prepared (family : Bivariate.Basic.DenseBivariate Canonical) (origin direction : Canonical)
    (interval : Interval.Bounds) where
  /-- Affine path bounds for the original leading coefficient table. -/
  leading : Data (family.coeffs.headD 0) origin direction interval
  /-- Affine path bounds for the original derivative resultant. -/
  resultant : Data (Bivariate.Resultant.derivativeResultant family (family.coeffs.length - 1))
    origin direction interval

constructive_injectivity Prepared

/-- Prepare and retain the exact path data before checking or refining the two scalar clearances.

The original leading coefficient and derivative resultant each retain
their affine coefficient table, enclosures and first endpoint sample.
-/
@[expose] def prepareCoarse (family : Bivariate.Basic.DenseBivariate Canonical) (origin direction : Canonical)
    (interval : Interval.Bounds) : Prepared family origin direction interval :=
  ⟨Gaussian.Path.Bounds.Basic.prepareCoarse (family.coeffs.headD 0) origin direction interval,
    Gaussian.Path.Bounds.Basic.prepareCoarse
      (Bivariate.Resultant.derivativeResultant family (family.coeffs.length - 1)) origin direction interval⟩

/-- Compute both original affine path bounds and retain their finite clearance attempts. -/
@[expose] def prepare (family : Bivariate.Basic.DenseBivariate Canonical) (origin direction : Canonical)
    (interval : Interval.Bounds) : Prepared family origin direction interval :=
  let data := prepareCoarse family origin direction interval
  ⟨data.leading.sharpen, data.resultant.sharpen⟩

namespace Prepared

variable {family : Bivariate.Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds}

set_option genInjectivity false in
/-- Positive floors for both original scalars on the retained affine interval. -/
structure Regular (data : Prepared family origin direction interval) : Prop where
  /-- The original leading coefficient quadrance has a positive uniform floor. -/
  leadingPositive : 0 < data.leading.lowerBound
  /-- The original derivative-resultant quadrance has a positive uniform floor. -/
  resultantPositive : 0 < data.resultant.lowerBound

set_option genInjectivity false in
/-- The original retained diagnostics for each scalar whose floor remains unresolved. -/
inductive Unresolved (data : Prepared family origin direction interval) where
  /-- Only the leading coefficient floor remains unresolved. -/
  | leading (failure : data.leading.Inconclusive) (resultantPositive : 0 < data.resultant.lowerBound)
  /-- Only the derivative-resultant floor remains unresolved. -/
  | resultant (leadingPositive : 0 < data.leading.lowerBound) (failure : data.resultant.Inconclusive)
  /-- Both original path-bound attempts remain unresolved. -/
  | both (leading : data.leading.Inconclusive) (resultant : data.resultant.Inconclusive)

constructive_injectivity Unresolved

set_option genInjectivity false in
/-- Checked whole-interval regularity, an exact endpoint zero or all unresolved margin attempts. -/
inductive Outcome (data : Prepared family origin direction interval) where
  /-- Both original scalars are uniformly nonzero on the interval. -/
  | regular (certificate : data.Regular)
  /-- The original leading coefficient vanishes at the retained parameter. -/
  | leadingZero (endpoint : Fraction.Rational) (inside : interval.Contains endpoint)
      (zero : (family.coeffs.headD 0).eval (Affine.line origin direction endpoint) = 0)
  /-- The original derivative resultant vanishes at the retained parameter. -/
  | resultantZero (endpoint : Fraction.Rational) (inside : interval.Contains endpoint)
      (zero : (Bivariate.Resultant.derivativeResultant family (family.coeffs.length - 1)).eval
        (Affine.line origin direction endpoint) = 0)
  /-- At least one original scalar bound has no positive floor in the retained attempt. -/
  | inconclusive (failure : data.Unresolved)

constructive_injectivity Outcome

/-- Check exact endpoint zeros using the cached first sample and the cached affine polynomial. -/
@[expose] def endpointZero? {polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (bounds : Data polynomial origin direction interval) :
    Option {point : Fraction.Rational //
      interval.Contains point ∧ polynomial.eval (Affine.line origin direction point) = 0} :=
  if first : bounds.sample = 0 then
    some ⟨interval.lower, ⟨Fraction.Order.Basic.le_refl _, interval.valid⟩,
      (bounds.value_eq _).symm.trans (bounds.sample_eq.symm.trans first)⟩
  else if last : bounds.value interval.upper = 0 then
    some ⟨interval.upper, ⟨interval.valid, Fraction.Order.Basic.le_refl _⟩,
      (bounds.value_eq _).symm.trans last⟩
  else none

/-- Check the retained floors and classify exact endpoint zeros when a floor remains unresolved.

Positive floors establish whole-interval regularity. A failed floor first
checks the original endpoints for a vanishing scalar. If no exact zero is
found, the original path diagnostics retain every unsuccessful floor test.
-/
@[expose] def check (data : Prepared family origin direction interval) : data.Outcome :=
  let resultantFailure (failure : Unit → data.Unresolved) :=
    match endpointZero? data.resultant with
    | some endpoint => Outcome.resultantZero endpoint.val endpoint.property.1 endpoint.property.2
    | none => Outcome.inconclusive (failure ())
  if leadingPositive : 0 < data.leading.lowerBound then
    if resultantPositive : 0 < data.resultant.lowerBound then
      .regular ⟨leadingPositive, resultantPositive⟩
    else
      resultantFailure (fun _ => .resultant leadingPositive
        (data.resultant.inconclusiveCertificate (le_of_not_gt resultantPositive)))
  else
    match endpointZero? data.leading with
    | some endpoint => .leadingZero endpoint.val endpoint.property.1 endpoint.property.2
    | none =>
      let leading := fun () => data.leading.inconclusiveCertificate (le_of_not_gt leadingPositive)
      if resultantPositive : 0 < data.resultant.lowerBound then
        .inconclusive (.leading (leading ()) resultantPositive)
      else
        resultantFailure (fun _ => .both (leading ())
          (data.resultant.inconclusiveCertificate (le_of_not_gt resultantPositive)))

/-- The two positive retained floors give the regular branch of the exact checker. -/
theorem check_of_regular {data : Prepared family origin direction interval} (certificate : data.Regular) :
    data.check = .regular certificate := by
  rewrite [check, dite_eq_left certificate.leadingPositive, dite_eq_left certificate.resultantPositive]
  rfl

/-- Read the original fixed-genus fibre at a contained affine parameter.

The two retained floors show nonvanishing of the original leading and
resultant tables at this exact affine point. The original specialized
polynomial is the retained curve polynomial.
-/
def Regular.fibre {data : Prepared family origin direction interval} (certificate : data.Regular)
    {genus : Nat} (degreeShape : family.coeffs.length - 1 = 2 * genus + 1 ∨
      family.coeffs.length - 1 = 2 * genus + 2)
    {parameter : Fraction.Rational} (inside : interval.Contains parameter) :
    {curve : HyperellipticCurve genus //
      curve.polynomial = Bivariate.Specialization.atInner (Affine.line origin direction parameter) family} :=
  HyperellipticCurve.ofRegularSpecialization family degreeShape (Affine.line origin direction parameter)
    (data.leading.eval_nonzero certificate.leadingPositive inside)
    (data.resultant.eval_nonzero certificate.resultantPositive inside)

end Prepared

end Purelib.Curves.Hyperelliptic.Preparation.Path

end
