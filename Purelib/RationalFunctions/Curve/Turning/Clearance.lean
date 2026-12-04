module

public import Purelib.RationalFunctions.Curve.Turning
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Quantitative clearance of an original rational curve

The retained denominator-cleared edge reads the original point multiplied
by its denominator quadrance. Positive bounds on those two original
quantities therefore construct finite polynomial clearance without a
proposed winding or a replacement path.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

variable {curve : RationalCurve} {start stop : Rational}

/-- The original cleared polynomial norm is the squared denominator quadrance times the actual point quadrance. -/
theorem path_normSq (prepared : Prepared curve start stop) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2 =
      (curve.denominatorAt time).normSq ^ 2 * (curve.point time).normSq := by
  have actual := congrArg (fun point : Pair Rational 1 => point.re ^ 2 + point.im ^ 2)
    (prepared.value_eq 1 time defined)
  change prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2 =
    ((curve.denominatorAt time).normSq * (curve.point time).re) ^ 2 +
      ((curve.denominatorAt time).normSq * (curve.point time).im) ^ 2 at actual
  exact actual.trans (by dsimp only [Canonical.normSq]; ring1)

/-- Construct actual polynomial clearance from positive bounds on the original denominator and point quadrances.

The certificate retains the supplied preparation's exact edge and interval.
Its bound is the squared denominator lower bound times the point lower
bound; all evidence concerns those same original evaluations.
-/
def clearance (prepared : Prepared curve start stop) (interval : Interval.Bounds)
    (denominatorLower pointLower : Rational)
    (denominatorPositive : 0 < denominatorLower) (pointPositive : 0 < pointLower)
    (defined : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
    (denominatorBound : ∀ time, interval.Contains time → denominatorLower ≤ (curve.denominatorAt time).normSq)
    (pointBound : ∀ time, interval.Contains time → pointLower ≤ (curve.point time).normSq) :
    Certificate prepared.edge.realPart prepared.edge.imagPart interval where
  bound := denominatorLower ^ 2 * pointLower
  positive := Arithmetic.mul_pos_direct
    ((Arithmetic.mul_pos_direct denominatorPositive denominatorPositive).trans_eq (by ring1)) pointPositive
  lower := by
    intro time inside
    rewrite [prepared.path_normSq time (defined time inside)]
    exact Arithmetic.mul_le_mul_direct
      (Arithmetic.pow_le_pow_direct denominatorPositive.le (denominatorBound time inside) 2)
      (pointBound time inside) pointPositive.le (Arithmetic.sq_nonneg_direct _)

/-- The original opaque clearance branch has its same supplied lower-bound value. -/
private theorem clearance_bound_proof (prepared : Prepared curve start stop) (interval : Interval.Bounds)
    (denominatorLower pointLower : Rational)
    (denominatorPositive : 0 < denominatorLower) (pointPositive : 0 < pointLower)
    (defined : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
    (denominatorBound : ∀ time, interval.Contains time → denominatorLower ≤ (curve.denominatorAt time).normSq)
    (pointBound : ∀ time, interval.Contains time → pointLower ≤ (curve.point time).normSq) :
    (prepared.clearance interval denominatorLower pointLower denominatorPositive pointPositive
      defined denominatorBound pointBound).bound = denominatorLower ^ 2 * pointLower := rfl

/-- The original clearance constructor retains its exact supplied denominator and point lower bounds. -/
theorem clearance_bound (prepared : Prepared curve start stop) (interval : Interval.Bounds)
    (denominatorLower pointLower : Rational)
    (denominatorPositive : 0 < denominatorLower) (pointPositive : 0 < pointLower)
    (defined : ∀ time, interval.Contains time → curve.denominatorAt time ≠ 0)
    (denominatorBound : ∀ time, interval.Contains time → denominatorLower ≤ (curve.denominatorAt time).normSq)
    (pointBound : ∀ time, interval.Contains time → pointLower ≤ (curve.point time).normSq) :
    (prepared.clearance interval denominatorLower pointLower denominatorPositive pointPositive
      defined denominatorBound pointBound).bound = denominatorLower ^ 2 * pointLower :=
  clearance_bound_proof prepared interval denominatorLower pointLower denominatorPositive pointPositive
    defined denominatorBound pointBound

/-- A true upper bound on denominator quadrance converts original cleared-path clearance to point quadrance.

The certificate remains indexed by the supplied preparation's original
edge and interval. The denominator bound concerns its squared norm, so the
payment divides by the square of that actual bound. No pointwise domain
claim is strengthened to uniform clearance without this quantitative input.
-/
theorem point_normSq_lower (prepared : Prepared curve start stop) {interval : Interval.Bounds}
    (certificate : Certificate prepared.edge.realPart prepared.edge.imagPart interval)
    (upper : Rational) (positive : 0 < upper) (time : Rational) (inside : interval.Contains time)
    (defined : curve.denominatorAt time ≠ 0) (bound : (curve.denominatorAt time).normSq ≤ upper) :
    certificate.bound / upper ^ 2 ≤ (curve.point time).normSq := by
  have original := certificate.lower time inside
  rewrite [prepared.path_normSq time defined] at original
  have power := Arithmetic.pow_le_pow_direct (Canonical.normSq_nonneg _) bound 2
  have enlarged := Arithmetic.mul_le_mul_of_nonneg_right_direct power (Canonical.normSq_nonneg (curve.point time))
  have squarePositive : 0 < upper ^ 2 :=
    (Arithmetic.mul_pos_direct positive positive).trans_eq (by ring1)
  have squareNonzero := ne_of_gt squarePositive
  have inverseNonnegative := (Fraction.Order.Field.inv_pos_direct squarePositive).le
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct (original.trans enlarged) inverseNonnegative
  rewrite [Fraction.Field.div_eq_mul_inv_direct]
  have cancel (denominator value : Rational) (nonzero : denominator ≠ 0) :
      (denominator * value) * denominator⁻¹ = value := by
    calc
      _ = value * (denominator * denominator⁻¹) := by ring1
      _ = value := by
        rewrite [Fraction.Field.mul_inv_cancel denominator nonzero]
        exact Fraction.Field.mul_one_direct _
  exact paid.trans_eq (cancel _ _ squareNonzero)

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
