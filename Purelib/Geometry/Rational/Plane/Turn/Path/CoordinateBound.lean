module

public import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Whole-interval bounds for a polynomial path coordinate

A bound retains one original edge, interval and coordinate axis together
with a positive rational magnitude and a signed bound at every parameter.
Its quantitative and sign consequences concern those same original values.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Select the original real or imaginary polynomial of a path edge. -/
@[expose] def coordinate (edge : PolynomialEdge) (imaginary : Bool) :=
  if imaginary then edge.imagPart else edge.realPart

set_option genInjectivity false in
/-- A positive magnitude bounding one original path coordinate away from zero.

The selected coordinate is either at least the retained magnitude or at
most its negation throughout the entire original interval. The two cases
retain their actual signs and the same edge and axis indices.
-/
inductive CoordinateBound (edge : PolynomialEdge) (interval : Interval.Bounds) (imaginary : Bool) where
  /-- Retain a positive lower bound for the original selected coordinate. -/
  | lower (magnitude : Rational) (positive : 0 < magnitude)
      (bounded : ∀ time, interval.Contains time → magnitude ≤ (coordinate edge imaginary).eval time) :
      CoordinateBound edge interval imaginary
  /-- Retain a negative upper bound for the original selected coordinate. -/
  | upper (magnitude : Rational) (positive : 0 < magnitude)
      (bounded : ∀ time, interval.Contains time → (coordinate edge imaginary).eval time ≤ -magnitude) :
      CoordinateBound edge interval imaginary

constructive_injectivity CoordinateBound

namespace CoordinateBound

/-- Read the positive magnitude retained by this whole-interval bound. -/
@[expose] def magnitude {edge : PolynomialEdge} {interval : Interval.Bounds} {imaginary : Bool}
    (bound : CoordinateBound edge interval imaginary) : Rational :=
  match bound with
  | .lower value _ _ => value
  | .upper value _ _ => value

/-- The retained magnitude is strictly positive. -/
theorem magnitude_pos {edge : PolynomialEdge} {interval : Interval.Bounds} {imaginary : Bool}
    (bound : CoordinateBound edge interval imaginary) : 0 < bound.magnitude := by
  cases bound with
  | lower _ positive _ => exact positive
  | upper _ positive _ => exact positive

/-- The squared magnitude is the retained coordinate's quantitative floor. -/
@[expose] def squaredFloor {edge : PolynomialEdge} {interval : Interval.Bounds} {imaginary : Bool}
    (bound : CoordinateBound edge interval imaginary) : Rational :=
  bound.magnitude ^ 2

/-- The retained squared floor is positive. -/
theorem squaredFloor_pos {edge : PolynomialEdge} {interval : Interval.Bounds} {imaginary : Bool}
    (bound : CoordinateBound edge interval imaginary) : 0 < bound.squaredFloor :=
  Arithmetic.exact_rational_sq_pos bound.magnitude_pos.ne'

/-- Every selected-coordinate value in the original interval pays the same squared floor. -/
theorem squaredFloor_le_eval_sq {edge : PolynomialEdge} {interval : Interval.Bounds} {imaginary : Bool}
    (bound : CoordinateBound edge interval imaginary) {time : Rational} (inside : interval.Contains time) :
    bound.squaredFloor ≤ (coordinate edge imaginary).eval time ^ 2 := by
  cases bound with
  | lower magnitude positive bounded =>
      exact Arithmetic.pow_le_pow_direct positive.le (bounded time inside) 2
  | upper magnitude positive bounded =>
      have negative := Arithmetic.neg_le_neg_direct (bounded time inside)
      have magnitudeBound : magnitude ≤ -(coordinate edge imaginary).eval time :=
        (show magnitude = -(-magnitude) by ring1).trans_le negative
      exact (Arithmetic.pow_le_pow_direct positive.le magnitudeBound 2).trans_eq (by ring1)

/-- The same selected coordinate is nonzero at every point of the original interval. -/
theorem eval_ne_zero {edge : PolynomialEdge} {interval : Interval.Bounds} {imaginary : Bool}
    (bound : CoordinateBound edge interval imaginary) {time : Rational} (inside : interval.Contains time) :
    (coordinate edge imaginary).eval time ≠ 0 := by
  intro zero
  have paid := bound.squaredFloor_le_eval_sq inside
  rewrite [zero] at paid
  have impossible : bound.squaredFloor ≤ 0 := paid.trans_eq (by ring1)
  exact (not_lt_of_ge impossible) bound.squaredFloor_pos

/-- Any two original interval values of the selected coordinate have positive product. -/
theorem eval_mul_pos {edge : PolynomialEdge} {interval : Interval.Bounds} {imaginary : Bool}
    (bound : CoordinateBound edge interval imaginary) {first last : Rational}
    (firstInside : interval.Contains first) (lastInside : interval.Contains last) :
    0 < (coordinate edge imaginary).eval first * (coordinate edge imaginary).eval last := by
  cases bound with
  | lower magnitude positive bounded =>
      exact Arithmetic.mul_pos_direct (positive.trans_le (bounded first firstInside))
        (positive.trans_le (bounded last lastInside))
  | upper magnitude positive bounded =>
      have firstBound := Arithmetic.neg_le_neg_direct (bounded first firstInside)
      have lastBound := Arithmetic.neg_le_neg_direct (bounded last lastInside)
      have firstPositive := positive.trans_le
        ((show magnitude = -(-magnitude) by ring1).trans_le firstBound)
      have lastPositive := positive.trans_le
        ((show magnitude = -(-magnitude) by ring1).trans_le lastBound)
      exact (Arithmetic.mul_pos_direct firstPositive lastPositive).trans_eq (by ring1)

end CoordinateBound

end Purelib.Geometry.Rational.Plane.Turn.Path
