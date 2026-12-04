module

public import Purelib.Data.Rat.Interval.SplitTransport
-- Affine covariance reduces the original physical split formula.
import Purelib.Data.Rat.Interval.SplitTransport
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Physical affine changes of coordinates for supported split transport -/

namespace Purelib.Data.Rat.Interval.SplitTransport

open Fraction (Rational)
open Fraction.Order

/-- Reversing the unit coordinate interchanges the two original affine pieces. -/
private theorem reflected {source target x : Rational} (positive : 0 < source) (belowOne : source < 1) :
    map (1 - source) (1 - target) (1 - x) = 1 - map source target x := by
  by_cases early : x < source
  · have later := Arithmetic.sub_lt_sub_left_direct early 1
    unfold map
    rw [ite_eq_right later.2, ite_eq_left early.le]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    have score : 1 - (1 - x) = x := by ring1
    have segment : 1 - (1 - source) = source := by ring1
    have image : 1 - (1 - target) = target := by ring1
    rw [score, segment, image]
  · have after := Arithmetic.le_of_not_gt_direct early
    by_cases late : source < x
    · have ordered := Arithmetic.sub_lt_sub_left_direct late 1
      unfold map
      rw [ite_eq_left ordered.le, ite_eq_right late.2]
      ring1
    · have atSplit := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct late) after
      rw [atSplit, split_point positive, split_point (Arithmetic.sub_pos_direct belowOne)]

/-- A positive physical affine change transports the same original rational split. -/
public theorem onBounds_affine (span image : Bounds) (start slope : Rational) (positive : 0 < slope)
    (lower : image.lower = start + slope * span.lower) (upper : image.upper = start + slope * span.upper)
    (source target x : Rational) :
    onBounds image (start + slope * source) (start + slope * target) (start + slope * x) =
      start + slope * onBounds span source target x := by
  have width : image.upper - image.lower = slope * (span.upper - span.lower) := by
    rw [lower, upper]
    ring1
  have normalized (p : Rational) :
      (start + slope * p - image.lower) / (image.upper - image.lower) =
        (p - span.lower) / (span.upper - span.lower) := by
    rw [width, lower, show start + slope * p - (start + slope * span.lower) = slope * (p - span.lower) by ring1]
    exact Fraction.Field.mul_div_mul_left_direct _ _ _ positive.ne'
  unfold onBounds
  dsimp only
  rw [normalized, normalized, normalized, width, lower]
  ring1

/-- A decreasing affine change also commutes with split transport, reversing its source coordinate. -/
public theorem onBounds_affine_reverse (span image : Bounds) (start slope : Rational) (negative : slope < 0)
    (lower : image.lower = start + slope * span.upper) (upper : image.upper = start + slope * span.lower)
    {source target x : Rational} (sourceInside : span.lower < source ∧ source < span.upper) :
    onBounds image (start + slope * source) (start + slope * target) (start + slope * x) =
      start + slope * onBounds span source target x := by
  let w := span.upper - span.lower
  have proper : 0 < w := Arithmetic.sub_pos_direct (sourceInside.1.trans sourceInside.2)
  have width : image.upper - image.lower = -(slope * w) := by
    rw [lower, upper]
    unfold w
    ring1
  have normalized (p : Rational) :
      (start + slope * p - image.lower) / (image.upper - image.lower) = 1 - (p - span.lower) / w := by
    have ratio : (span.upper - p) / w = 1 - (p - span.lower) / w := by
      apply Fraction.Field.mul_right_cancel_of_ne proper.ne'
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ proper.ne',
        show (1 - (p - span.lower) / w) * w = w - ((p - span.lower) / w) * w by ring1,
        Fraction.Field.div_mul_cancel_of_ne _ _ proper.ne']
      unfold w
      ring1
    have n := Arithmetic.neg_lt_neg_direct negative
    rw [neg_zero] at n
    rw [width, lower,
      show start + slope * p - (start + slope * span.upper) = -slope * (span.upper - p) by ring1,
      show -(slope * w) = -slope * w by ring1,
      Fraction.Field.mul_div_mul_left_direct _ _ _ n.ne', ratio]
  have interior : 0 < (source - span.lower) / w ∧ (source - span.lower) / w < 1 := by
    constructor
    · exact Field.div_pos_direct (Arithmetic.sub_pos_direct sourceInside.1) proper
    · apply (Field.div_lt_iff_pos proper).mpr
      rw [Fraction.Field.one_mul]
      exact Arithmetic.sub_lt_sub_right_direct sourceInside.2 _
  unfold onBounds
  dsimp only
  have reflection := reflected (target := (target - span.lower) / w)
    (x := (x - span.lower) / w) interior.1 interior.2
  rw [normalized, normalized, normalized, reflection, width, lower]
  unfold w
  ring1

/-- Positive affine maps reflect weak order of the original coordinates. -/
public theorem affine_le {start slope first last : Rational} (positive : 0 < slope) :
    start + slope * first ≤ start + slope * last ↔ first ≤ last := by
  constructor
  · intro mapped
    apply Arithmetic.le_of_not_gt_direct
    intro before
    exact (Arithmetic.add_lt_add_left_direct
      (Arithmetic.mul_lt_mul_of_pos_left_direct positive before) start).2 mapped
  · intro before
    exact Arithmetic.add_le_add_direct (Basic.le_refl start)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct before positive.le)

/-- Negative affine maps reverse weak order of the original coordinates. -/
public theorem affine_le_reverse {start slope first last : Rational} (negative : slope < 0) :
    start + slope * first ≤ start + slope * last ↔ last ≤ first := by
  have positive := Arithmetic.neg_lt_neg_direct negative
  rw [neg_zero] at positive
  have reverse := Arithmetic.neg_le_neg_iff_direct (start + slope * last) (start + slope * first)
  have firstEq : -(start + slope * first) = -start + -slope * first := by ring1
  have lastEq : -(start + slope * last) = -start + -slope * last := by ring1
  exact reverse.symm.trans (firstEq.symm ▸ lastEq.symm ▸
    (affine_le (start := -start) (first := last) (last := first) positive))

end Purelib.Data.Rat.Interval.SplitTransport
