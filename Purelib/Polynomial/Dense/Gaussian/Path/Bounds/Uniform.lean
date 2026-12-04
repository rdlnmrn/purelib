module

public import Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Prepare
public import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Clearance.Pair.Cover.Uniform
import Purelib.Polynomial.Dense.Evaluation

/-! # Prepare the original affine path using a uniform polynomial floor

The original coarse preparation retains the exact affine polynomial and
its two evaluated coordinate tables. The supplied floor pays the original
dyadic clearance construction on those same caches.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Path.Bounds

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational
open Purelib.Polynomial

namespace Basic.Data

variable {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {origin direction : Canonical}
  {interval : Interval.Bounds}

/-- Attach finite clearance to the original affine data using a prescribed uniform quadrance floor.

An already positive cache is returned unchanged. Otherwise the finite
dyadic cover consumes the retained enclosures and original endpoint sample.
-/
def withUniformFloor (data : Data polynomial origin direction interval)
    (floor : Fraction.Rational) (positive : 0 < floor)
    (uniform : ∀ point, interval.Contains point →
      floor ≤ Norm.Basic.normSq (polynomial.eval (Affine.line origin direction point))) :
    {result : Data polynomial origin direction interval // 0 < result.lowerBound} := by
  if clear : 0 < data.lowerBound then
    exact ⟨data, clear⟩
  else
    have raw point (inside : interval.Contains point) :
        floor ≤ data.realPolynomial.eval point ^ 2 + data.imagPolynomial.eval point ^ 2 := by
      rw [data.real_eval, data.imag_eval, data.value_eq]
      exact uniform point inside
    let prepared := Clearance.Pair.Cover.Prepare.fromUniformFloor data.enclosures (some data.sampleCertificate)
      floor positive raw
    let retained := prepared.2.val
    let result := data.withClearance retained
    have enough := retained.result.cover.positive_of_all prepared.2.property.2
    exact ⟨result, enough.trans_le (Order.Basic.le_max_right _ _)⟩

/-- Attach the finite cover paid by a clearance certificate for the exact original coordinate pair.

The retained coefficient equalities transport the coordinate floor to the
same Gaussian affine path. The existing data supply all coarse caches.
-/
def withCoordinateClearance (data : Data polynomial origin direction interval)
    (certificate : Clearance.Pair.Basic.Certificate data.realPolynomial data.imagPolynomial interval) :
    {result : Data polynomial origin direction interval // 0 < result.lowerBound} :=
  data.withUniformFloor certificate.bound certificate.positive (fun point inside => by
    have lower := certificate.lower point inside
    rw [data.real_eval, data.imag_eval, data.value_eq] at lower
    exact lower)

end Basic.Data

namespace Prepare

/-- Prepare positive clearance on the original affine path from its given uniform quadrance floor. -/
def fromUniformFloor (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    (origin direction : Canonical) (interval : Interval.Bounds) (floor : Fraction.Rational) (positive : 0 < floor)
    (uniform : ∀ point, interval.Contains point →
      floor ≤ Norm.Basic.normSq (polynomial.eval (Affine.line origin direction point))) :
    {result : Basic.Data polynomial origin direction interval // 0 < result.lowerBound} :=
  (Basic.prepareCoarse polynomial origin direction interval).withUniformFloor floor positive uniform

end Prepare

end Purelib.Polynomial.Dense.Gaussian.Path.Bounds

end
