module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
public import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Clearance of retained original unit-circle paths

The supplied original preparation keeps its derivative and cleared polynomial
tables. The actual unit-base circle norm and original real denominator give
a whole-interval clearance for those same tables, with no sampled nonzero
inference or proposed winding.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)

/-- The same original prepared unit-base circle edge has the fourth-power norm of its actual real denominator. -/
theorem edge_norm {base : Canonical} (unit : base.normSq = 1) {start stop : Rational}
    (prepared : Turning.Prepared (circle base) start stop) (time : Rational) :
    (Turn.Path.value prepared.edge 1 time).norm = (time ^ 2 + 1) ^ 4 := by
  rewrite [prepared.value_eq 1 time (circle_denominator_ne base time), Pair.norm_scale]
  have norm : (prepared.position 1 time).norm = 1 := by
    change ((circle base).point time).re * ((circle base).point time).re +
      1 * ((circle base).point time).im * ((circle base).point time).im = 1
    rewrite [Purelib.Data.Rat.Fraction.one_mul]
    exact (normSq_circle_point base time).trans unit
  rewrite [norm, circle_denominatorAt]
  change ((time ^ 2 + 1) * (time ^ 2 + 1) + 0 * 0) *
    ((time ^ 2 + 1) * (time ^ 2 + 1) + 0 * 0) * 1 = _
  ring1

/-- The original unit-base preparation has positive uniform coordinate clearance with bound one on any interval. -/
@[expose] def unitClearance {base : Canonical} (unit : base.normSq = 1) {start stop : Rational}
    (prepared : Turning.Prepared (circle base) start stop) (interval : Interval.Bounds) :
    Certificate prepared.edge.realPart prepared.edge.imagPart interval where
  bound := 1
  positive := by decide
  lower := by
    intro time _inside
    have denominator : (1 : Rational) ≤ time ^ 2 + 1 := by
      have translated := Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct time) 1
      rewrite [Purelib.Data.Rat.Fraction.Field.zero_add] at translated
      exact translated
    have power := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) denominator 4
    have onePower : (1 : Rational) ^ 4 = 1 := by decide
    rewrite [onePower] at power
    have norm := edge_norm unit prepared time
    have sum : (Turn.Path.value prepared.edge 1 time).norm =
        prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2 := by
      change prepared.edge.realPart.eval time * prepared.edge.realPart.eval time +
        1 * prepared.edge.imagPart.eval time * prepared.edge.imagPart.eval time = _
      ring1
    exact power.trans_eq (norm.symm.trans sum)

/-- The supplied original unit-circle clearance retains its exact constant bound. -/
theorem unitClearance_bound {base : Canonical} (unit : base.normSq = 1) {start stop : Rational}
    (prepared : Turning.Prepared (circle base) start stop) (interval : Interval.Bounds) :
    (unitClearance unit prepared interval).bound = 1 := rfl

end Purelib.RationalFunctions.Curve.Canonical.Circle
