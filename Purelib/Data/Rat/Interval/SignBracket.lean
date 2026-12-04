module

public import Purelib.Data.Rat.Interval.Bisection
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Refinement
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Finite sign brackets

A sign bracket retains a closed rational interval and weak opposite signs at
its endpoints. Finite bisection preserves those signs, including an endpoint
whose value is exactly zero.
-/

public section
namespace Purelib.Data.Rat.Interval.SignBracket

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

set_option genInjectivity false in
/-- A rational interval whose endpoints bracket zero for the same function.

The left value is nonpositive and the right value is nonnegative. The
interval may be degenerate, and either endpoint may itself have value zero.
-/
structure Bracket (f : Fraction.Rational → Fraction.Rational) where
  /-- The original ordered rational endpoints. -/
  interval : Interval.Bounds
  /-- The function value at the left endpoint is nonpositive. -/
  left : f interval.lower ≤ 0
  /-- The function value at the right endpoint is nonnegative. -/
  right : 0 ≤ f interval.upper

constructive_injectivity Bracket

namespace Bracket

/-- Bisect a sign bracket using the actual rational midpoint value.

A positive midpoint value selects the left half; otherwise the right half
retains the nonpositive midpoint, including the exact-zero case. -/
@[expose] def bisect {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f) : Bracket f :=
  if positive : 0 < f (Bisection.midpoint bracket.interval) then
    ⟨Bisection.leftHalf bracket.interval, bracket.left, Arithmetic.le_of_lt_direct positive⟩
  else
    ⟨Bisection.rightHalf bracket.interval, Arithmetic.le_of_not_gt_direct positive, bracket.right⟩

/-- The selected half refines the original rational interval. -/
theorem bisect_refines {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f) :
    bracket.bisect.interval.Refines bracket.interval := by
  unfold bisect
  split
  · exact ⟨le_rfl, Bisection.midpoint_le_upper bracket.interval⟩
  · exact ⟨Bisection.lower_le_midpoint bracket.interval, le_rfl⟩

/-- The selected half has exactly half the original width. -/
theorem bisect_width {f : Fraction.Rational → Fraction.Rational} (bracket : Bracket f) :
    bracket.bisect.interval.width = bracket.interval.width / 2 := by
  unfold bisect
  split
  · exact Bisection.leftHalf_width bracket.interval
  · exact Bisection.rightHalf_width bracket.interval

/-- Apply finitely many bisections to the same function and its retained bracket. -/
@[expose] def iterate {f : Fraction.Rational → Fraction.Rational} : Nat → Bracket f → Bracket f
  | 0, bracket => bracket
  | count + 1, bracket => iterate count bracket.bisect

/-- Every finite bisection sequence refines its initial interval. -/
theorem iterate_refines {f : Fraction.Rational → Fraction.Rational} :
    ∀ (count : Nat) (bracket : Bracket f), (iterate count bracket).interval.Refines bracket.interval
  | 0, _ => ⟨le_rfl, le_rfl⟩
  | count + 1, bracket =>
    Interval.Refinement.intervalRefines_trans (iterate_refines count bracket.bisect) bracket.bisect_refines

end Bracket
end Purelib.Data.Rat.Interval.SignBracket

namespace Purelib.Data.Rat.Interval.SignBracket.Bracket

open Purelib.Data.Rat

/-- Applying two finite bisection counts in succession gives their summed count. -/
theorem iterate_add {f : Fraction.Rational → Fraction.Rational} :
    ∀ (first extra : Nat) (bracket : Bracket f),
      iterate (first + extra) bracket = iterate extra (iterate first bracket)
  | 0, extra, bracket => by
      rw [Nat.zero_add]
      rfl
  | first + 1, extra, bracket => by
      rw [Nat.succ_add]
      change iterate (first + extra) bracket.bisect =
        iterate extra (iterate first bracket.bisect)
      exact iterate_add first extra bracket.bisect

/-- A later finite bisection interval refines the earlier retained interval. -/
theorem iterate_later_refines {f : Fraction.Rational → Fraction.Rational}
    (bracket : Bracket f) {earlier later : Nat} (order : earlier ≤ later) :
    (iterate later bracket).interval.Refines (iterate earlier bracket).interval := by
  have count : earlier + (later - earlier) = later := Nat.add_sub_of_le order
  rw [← count, iterate_add]
  exact iterate_refines (later - earlier) (iterate earlier bracket)

/-- A later lower-endpoint sample remains inside the earlier bisection interval. -/
theorem iterate_lower_inside {f : Fraction.Rational → Fraction.Rational}
    (bracket : Bracket f) {earlier later : Nat} (order : earlier ≤ later) :
    (iterate earlier bracket).interval.Contains (iterate later bracket).interval.lower := by
  have refines := iterate_later_refines bracket order
  exact ⟨refines.1, (iterate later bracket).interval.valid.trans refines.2⟩

/-- Squaring a rational half divides the square by four. -/
private theorem half_square (value : Fraction.Rational) :
    (value / 2) ^ 2 = value ^ 2 * (1 / 4) := by
  have half : value / 2 = value * (1 / 2) := by
    change value * (2 : Fraction.Rational)⁻¹ = value * (1 * (2 : Fraction.Rational)⁻¹)
    rw [Fraction.Field.one_mul]
  rw [half, Fraction.Field.mul_pow_direct]
  have quarter : (1 / 2 : Fraction.Rational) ^ 2 = 1 / 4 := by decide
  rw [quarter]

/-- The squared width of the indexed bracket is the original quarter-radius schedule. -/
theorem iterate_width_sq {f : Fraction.Rational → Fraction.Rational} :
    ∀ (count : Nat) (bracket : Bracket f),
      (iterate count bracket).interval.width ^ 2 = quarterRadius (bracket.interval.width ^ 2) count
  | 0, bracket => by
      rw [quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct]
      rfl
  | count + 1, bracket => by
      change (iterate count bracket.bisect).interval.width ^ 2 = _
      rw [iterate_width_sq count bracket.bisect, bracket.bisect_width,
        quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, half_square, pow_succ]
      ring1

/-- Any later lower endpoint is within the earlier squared-width allowance. -/
theorem iterate_lower_distance_sq {f : Fraction.Rational → Fraction.Rational}
    (bracket : Bracket f) {earlier later : Nat} (order : earlier ≤ later) :
    ((iterate later bracket).interval.lower - (iterate earlier bracket).interval.lower) ^ 2 ≤
      quarterRadius (bracket.interval.width ^ 2) earlier := by
  have inside := iterate_lower_inside bracket order
  have nonnegative := Fraction.Order.Arithmetic.sub_nonneg_direct inside.1
  have distance := Fraction.Order.Arithmetic.sub_le_sub_right_direct inside.2
    (iterate earlier bracket).interval.lower
  have squared := Fraction.Order.Arithmetic.pow_le_pow_direct nonnegative distance 2
  change ((iterate later bracket).interval.lower - (iterate earlier bracket).interval.lower) ^ 2 ≤
    (iterate earlier bracket).interval.width ^ 2 at squared
  rw [← iterate_width_sq earlier bracket]
  exact squared

end Purelib.Data.Rat.Interval.SignBracket.Bracket

end
