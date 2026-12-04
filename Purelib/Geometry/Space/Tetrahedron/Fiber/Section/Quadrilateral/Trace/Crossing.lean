module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Quadrilateral.Trace
public import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Polynomial.Quadratic.RationalBounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Brackets for strictly crossing bilinear graphs -/

namespace Purelib.Geometry.Space.Tetrahedron.Quadrilateral.Trace

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Polynomial.Quadratic

/-- The quadratic coefficient of the cross-multiplied right-minus-left graph difference. -/
private def differenceQuadratic (left right : Trace) : Rational :=
  left.first * right.mixed - right.first * left.mixed

/-- The linear coefficient of the cross-multiplied right-minus-left graph difference. -/
private def differenceLinear (left right : Trace) : Rational :=
  left.constant * right.mixed + left.first * right.last -
    (right.constant * left.mixed + right.first * left.last)

/-- Evaluate the cross-multiplied right-minus-left graph difference, without evaluating either quotient. -/
public def difference (left right : Trace) (first : Rational) : Rational :=
  RationalBounds.value (left.differenceQuadratic right) (left.differenceLinear right)
    (left.constant * right.last - right.constant * left.last) first

/-- The original two affine pairs give the exact cross-multiplied difference. -/
public theorem difference_eq_cross (left right : Trace) (first : Rational) :
    left.difference right first = left.offset first * right.vertical first -
      right.offset first * left.vertical first := by
  unfold difference RationalBounds.value differenceQuadratic differenceLinear offset vertical
  ring1

/-- The same quadratic compares the actual rational graph ordinates after multiplying their vertical coefficients. -/
public theorem difference_eq_scaled (left right : Trace) (first : Rational)
    (leftNonzero : left.vertical first ≠ 0) (rightNonzero : right.vertical first ≠ 0) :
    left.difference right first = (right.ordinate first - left.ordinate first) *
      (left.vertical first * right.vertical first) := by
  calc
    _ = left.offset first * right.vertical first - right.offset first * left.vertical first :=
      difference_eq_cross left right first
    _ = ((-(right.offset first) / right.vertical first) * right.vertical first) * left.vertical first -
        ((-(left.offset first) / left.vertical first) * left.vertical first) * right.vertical first := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ leftNonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ rightNonzero]
      ring1
    _ = _ := by unfold ordinate; ring1

/-- Read the exact derivative of the cross-multiplied graph difference. -/
public def differenceDerivative (left right : Trace) (first : Rational) : Rational :=
  2 * left.differenceQuadratic right * first + left.differenceLinear right

/-- An affine scalar with positive endpoint readings is positive throughout the closed interval. -/
private theorem affine_pos {interval : Bounds} {first offset slope : Rational}
    (inside : interval.Contains first) (lower : 0 < offset + slope * interval.lower)
    (upper : 0 < offset + slope * interval.upper) : 0 < offset + slope * first := by
  by_cases increasing : 0 ≤ slope
  · exact lower.trans_le (Arithmetic.add_le_add_direct (Basic.le_refl offset)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1 increasing))
  · exact upper.trans_le (Arithmetic.add_le_add_direct (Basic.le_refl offset)
      (Arithmetic.mul_le_mul_of_nonpositive_left inside.2 (Arithmetic.lt_of_not_ge_direct increasing).le))

/-- A certificate for one simple crossing of two graph traces on the original parameter interval.

The two positive vertical coefficients make graph order agree with the
quadratic sign. Endpoint derivative tests give a strict increase inside
this interval. The endpoint quadratic readings retain its crossing.
-/
public structure Crossing (left right : Trace) (interval : Bounds) : Prop where
  /-- The left graph has a positive vertical coefficient at the original lower parameter. -/
  leftLower : 0 < left.vertical interval.lower
  /-- The left graph has a positive vertical coefficient at the original upper parameter. -/
  leftUpper : 0 < left.vertical interval.upper
  /-- The right graph has a positive vertical coefficient at the original lower parameter. -/
  rightLower : 0 < right.vertical interval.lower
  /-- The right graph has a positive vertical coefficient at the original upper parameter. -/
  rightUpper : 0 < right.vertical interval.upper
  /-- The difference has positive derivative at the original lower parameter. -/
  derivativeLower : 0 < left.differenceDerivative right interval.lower
  /-- The difference has positive derivative at the original upper parameter. -/
  derivativeUpper : 0 < left.differenceDerivative right interval.upper
  /-- The original lower difference is strictly negative. -/
  lower : left.difference right interval.lower < 0
  /-- The original upper difference is strictly positive. -/
  upper : 0 < left.difference right interval.upper

namespace Crossing

variable {left right : Trace} {interval : Bounds}

set_option genInjectivity false in
/-- The finite checks either admit a simple graph crossing or retain the first unfulfilled condition. -/
public inductive Inspection (left right : Trace) (interval : Bounds) where
  /-- The two original traces satisfy the complete sufficient crossing check. -/
  | accepted (crossing : Crossing left right interval)
  /-- The left trace failed the positive vertical coefficient test. -/
  | leftVertical (failed : ¬ (0 < left.vertical interval.lower ∧ 0 < left.vertical interval.upper))
  /-- The right trace failed the positive vertical coefficient test. -/
  | rightVertical (failed : ¬ (0 < right.vertical interval.lower ∧ 0 < right.vertical interval.upper))
  /-- The quadratic difference failed the positive derivative test. -/
  | derivative (failed : ¬ (0 < left.differenceDerivative right interval.lower ∧
      0 < left.differenceDerivative right interval.upper))
  /-- The original endpoint differences failed the strict crossing test. -/
  | endpointOrder (failed : ¬ (left.difference right interval.lower < 0 ∧
      0 < left.difference right interval.upper))

/-- Run the finite sufficient checks on the original two traces and their original parameter interval. -/
public def inspect (left right : Trace) (interval : Bounds) : Inspection left right interval :=
  if first : 0 < left.vertical interval.lower ∧ 0 < left.vertical interval.upper then
    if last : 0 < right.vertical interval.lower ∧ 0 < right.vertical interval.upper then
      if derivative : 0 < left.differenceDerivative right interval.lower ∧
          0 < left.differenceDerivative right interval.upper then
        if order : left.difference right interval.lower < 0 ∧ 0 < left.difference right interval.upper then
          .accepted ⟨first.1, first.2, last.1, last.2, derivative.1, derivative.2, order.1, order.2⟩
        else .endpointOrder order
      else .derivative derivative
    else .rightVertical last
  else .leftVertical first

/-- Both retained graph ordinates have positive denominators at every original parameter. -/
public theorem vertical_pos (crossing : Crossing left right interval)
    {first : Rational} (inside : interval.Contains first) :
    0 < left.vertical first ∧ 0 < right.vertical first :=
  ⟨affine_pos inside crossing.leftLower crossing.leftUpper,
    affine_pos inside crossing.rightLower crossing.rightUpper⟩

/-- The checked quadratic difference strictly increases on the original interval.

The exact secant slope equals the derivative at the midpoint of those
same two readings. Affine endpoint tests cover it without a root formula.
-/
public theorem strict (crossing : Crossing left right interval) {first last : Rational}
    (firstInside : interval.Contains first) (lastInside : interval.Contains last) (ordered : first < last) :
    left.difference right first < left.difference right last := by
  let pair : Bounds := ⟨first, last, ordered.le⟩
  let middle := Interval.Bisection.midpoint pair
  have middleInside : interval.Contains middle :=
    ⟨firstInside.1.trans (Interval.Bisection.lower_le_midpoint pair),
      (Interval.Bisection.midpoint_le_upper pair).trans lastInside.2⟩
  have derivative : 0 < left.differenceDerivative right middle := by
    have lower : 0 < left.differenceLinear right + (2 * left.differenceQuadratic right) * interval.lower :=
      crossing.derivativeLower.trans_eq (by unfold differenceDerivative; ring1)
    have upper : 0 < left.differenceLinear right + (2 * left.differenceQuadratic right) * interval.upper :=
      crossing.derivativeUpper.trans_eq (by unfold differenceDerivative; ring1)
    exact (affine_pos middleInside lower upper).trans_eq (by unfold differenceDerivative; ring1)
  have midEquation : 2 * middle = first + last := calc
    _ = middle * 2 := mul_comm _ _
    _ = _ := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  apply Arithmetic.lt_of_sub_pos_direct
  calc
    0 < (last - first) * left.differenceDerivative right middle :=
      Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered) derivative
    _ = (last - first) * (left.differenceQuadratic right * (2 * middle) + left.differenceLinear right) := by
      unfold differenceDerivative
      ring1
    _ = left.difference right last - left.difference right first := by
      rw [midEquation]
      unfold difference RationalBounds.value
      ring1

/-- Keep the original two graph observations as the initial rational contact bracket. -/
public def initial (crossing : Crossing left right interval) : Bracket (left.difference right) 0 :=
  Bracket.ofInterval _ _ interval crossing.lower.le crossing.upper.le

/-- Refine the original graph-contact bracket to the requested finite depth. -/
public def contactBand (crossing : Crossing left right interval) (depth : Nat) :
    Bracket (left.difference right) 0 :=
  Bracket.latest (crossing.initial.refine depth)

/-- The retained contact interval refines the exact original overlap extent. -/
public theorem contactBand_within (crossing : Crossing left right interval) (depth : Nat) :
    (crossing.contactBand depth).interval.Refines interval :=
  crossing.initial.refine_latest_refines depth

/-- Before the retained contact band, the right original graph lies strictly below the left graph. -/
public theorem right_below (crossing : Crossing left right interval) (depth : Nat) {first : Rational}
    (inside : interval.Contains first) (before : first < (crossing.contactBand depth).interval.lower) :
    right.ordinate first < left.ordinate first := by
  let saved := crossing.contactBand depth
  have within : saved.interval.Refines interval := crossing.contactBand_within depth
  have endpoint : interval.Contains saved.interval.lower := ⟨within.1, saved.interval.valid.trans within.2⟩
  have sign : left.difference right first < 0 :=
    (crossing.strict inside endpoint before).trans_le (saved.lower_eq ▸ saved.below)
  have denominators := crossing.vertical_pos inside
  rw [difference_eq_scaled left right first denominators.1.ne' denominators.2.ne'] at sign
  have scale := Arithmetic.mul_pos_direct denominators.1 denominators.2
  rw [← zero_mul (left.vertical first * right.vertical first)] at sign
  exact Arithmetic.lt_of_sub_neg_direct (Arithmetic.lt_of_mul_lt_mul_right_direct sign scale)

/-- After the retained contact band, the right original graph lies strictly above the left graph. -/
public theorem left_below (crossing : Crossing left right interval) (depth : Nat) {first : Rational}
    (inside : interval.Contains first) (after : (crossing.contactBand depth).interval.upper < first) :
    left.ordinate first < right.ordinate first := by
  let saved := crossing.contactBand depth
  have within : saved.interval.Refines interval := crossing.contactBand_within depth
  have endpoint : interval.Contains saved.interval.upper := ⟨within.1.trans saved.interval.valid, within.2⟩
  have sign : 0 < left.difference right first :=
    ((saved.upper_eq ▸ saved.above) : 0 ≤ left.difference right saved.interval.upper).trans_lt
      (crossing.strict endpoint inside after)
  have denominators := crossing.vertical_pos inside
  rw [difference_eq_scaled left right first denominators.1.ne' denominators.2.ne'] at sign
  have scale := Arithmetic.mul_pos_direct denominators.1 denominators.2
  rw [← zero_mul (left.vertical first * right.vertical first)] at sign
  exact Arithmetic.lt_of_sub_pos_direct (Arithmetic.lt_of_mul_lt_mul_right_direct sign scale)

/-- Any common original trace zero has first coordinate in every retained contact band. -/
public theorem contains_contact (crossing : Crossing left right interval) (depth : Nat) {first last : Rational}
    (inside : interval.Contains first) (leftZero : left.level first last = 0)
    (rightZero : right.level first last = 0) : (crossing.contactBand depth).interval.Contains first := by
  have denominators := crossing.vertical_pos inside
  have onLeft := (left.level_eq_zero_iff first last denominators.1.ne').mp leftZero
  have onRight := (right.level_eq_zero_iff first last denominators.2.ne').mp rightZero
  have same := onLeft.symm.trans onRight
  constructor
  · by_cases after : (crossing.contactBand depth).interval.lower ≤ first
    · exact after
    · exact ((crossing.right_below depth inside (Arithmetic.lt_of_not_ge_direct after)).ne
        same.symm).elim
  · by_cases before : first ≤ (crossing.contactBand depth).interval.upper
    · exact before
    · exact ((crossing.left_below depth inside (Arithmetic.lt_of_not_ge_direct before)).ne
        same).elim

end Crossing

end Purelib.Geometry.Space.Tetrahedron.Quadrilateral.Trace
