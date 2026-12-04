module

public import Purelib.Approximation.Gaussian.Observation.Transcript
public import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Approximation.Rational.Request.Square
public import Purelib.Data.Rat.Bounds.Abs
public import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Shared rational error budgets for period-normalized Euler readings -/

namespace Purelib.Geometry.Plane.Metric.Turning.Period.Budget

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Data.Rat.Dyadic (half_pow_sq)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Approximation.Rational.Request
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Bounds.Quarter (quarter_pos four_quarters)

/-- Choose a finite dyadic stage from a rational multiplier and positive target radius. -/
@[expose] public def halfDepth (rate radius : Rational) : Nat :=
  firstQuarterBelow (rate ^ 2) 0 (radius ^ 2)

/-- Every stage at or beyond `halfDepth` pays the original scalar dyadic error. -/
public theorem halfDepth_paid (rate radius : Rational) (positive : 0 < radius) {stage : Nat}
    (later : halfDepth rate radius ≤ stage) : rate * (1 / 2 : Rational) ^ stage ≤ radius := by
  have square := Arithmetic.sq_nonneg_direct rate
  have paid := (quarterRadius_antitone square later).trans
    (firstQuarterBelow_accurate _ square 0 _ (Arithmetic.exact_rational_sq_pos positive.ne')).le
  apply Arithmetic.le_of_sq_le_sq_direct positive.le
  rw [Fraction.Field.mul_pow_direct, half_pow_sq, ← quarterRadius_eq_mul_pow]
  exact paid

/-- Reserve one quarter of the squared comparison error for each participant in a two-reading comparison. -/
@[expose] public def quarterRequest (request : Observation.Request) : Observation.Request :=
  .ofPositive (request.targetSq / 4) (quarter_pos request.positive)

/-- Two scalar residuals below one quarter of a target pay twice their sum below that target. -/
public theorem two_quarter_lt {target first last : Rational}
    (firstPaid : first < target / 4) (lastPaid : last < target / 4) :
    2 * (first + last) < target := by
  have combined := Arithmetic.add_lt_add_direct firstPaid lastPaid
  calc
    2 * (first + last) < 2 * (target / 4 + target / 4) :=
      Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel) combined
    _ = target := four_quarters target

/-- Two values within quarter squared error of a common count agree to the full squared target. -/
public theorem quarter_sq_sub_lt {first last count target : Rational}
    (firstPaid : (first - count) ^ 2 < target / 4)
    (lastPaid : (last - count) ^ 2 < target / 4) :
    (first - last) ^ 2 < target := by
  have lastSwapped : (count - last) ^ 2 < target / 4 := by
    rw [show (count - last) ^ 2 = (last - count) ^ 2 by ring1]
    exact lastPaid
  calc
    (first - last) ^ 2 = ((first - count) + (count - last)) ^ 2 := by ring1
    _ ≤ 2 * ((first - count) ^ 2 + (count - last) ^ 2) := Bounds.Square.sq_add_le_two _ _
    _ < target := two_quarter_lt firstPaid lastSwapped

/-- Pay the normalized Euler residual from the original Green and winding readings.

Both estimates refer to the terms actually used by the sum. The smooth
boundary observation reads the angular and connection samples at the same
request, and the total uses the retained positive period.
-/
public theorem paidPeriodEuler
    (curvature smooth corner angular connection period count floor target : Rational)
    (floorPositive : 0 < floor) (periodFloor : floor ≤ period) (targetPositive : 0 < target)
    (smooth_eq : smooth = angular + connection)
    (green : Fraction.abs (curvature + connection) ≤ Square.pairTarget floor 1 target)
    (winding : Fraction.abs (angular + corner - count * period) ≤ Square.pairTarget floor 1 target) :
    ((curvature + smooth + corner) / period - count) ^ 2 < target := by
  have periodPositive := floorPositive.trans_le periodFloor
  let first := curvature + connection
  let last := angular + corner - count * period
  let residual := (curvature + smooth + corner) / period - count
  have scaled : residual * period = first + last := by
    change ((curvature + smooth + corner) / period - count) * period = _
    calc
      _ = ((curvature + smooth + corner) / period) * period - count * period := by ring1
      _ = first + last := by
        rw [Fraction.Field.div_mul_cancel_of_ne _ _ periodPositive.ne', smooth_eq]
        dsimp only [first, last]
        ring1
  have absolute := congrArg Fraction.abs scaled
  rw [abs_mul_direct, abs_of_nonnegative periodPositive.le] at absolute
  have bound : Fraction.abs residual ≤ (Fraction.abs first + Fraction.abs last) / floor :=
    (Field.le_div_iff_pos floorPositive).mpr
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct periodFloor (Arithmetic.abs_nonneg_direct residual)).trans
        (absolute.trans_le (abs_add_le_direct first last)))
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct residual) bound 2
  rw [abs_sq_direct] at squared
  have requested := Square.pairTarget_paid floorPositive (by decide : (0 : Rational) ≤ 1)
    targetPositive (Arithmetic.abs_nonneg_direct first) (Arithmetic.abs_nonneg_direct last) green winding
  rw [mul_one] at requested
  exact squared.trans_lt requested

end Purelib.Geometry.Plane.Metric.Turning.Period.Budget
