module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # An owner-preserving perturbation of a triple projection tie

A positive or negative horizontal offset moves the middle contained
reading in its own original box. On the rotating leg the offset is fixed,
so the two incident ties pass on opposite sides of the unchanged outer
tie. Affine collars at the original fixed slopes insert and remove the
offset while retaining the exact original endpoints.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates.Rotation (rotate rotate_real)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation
open Purelib.Topology.Knot.Braid (CrossingSign)

/-- Translate a displayed Gaussian reading in its original horizontal coordinate. -/
@[expose] public def shiftReal (point : Canonical) (offset : Rational) : Canonical :=
  ⟨point.re + offset, point.im⟩

/-- Zero horizontal motion preserves the literal original reading. -/
public theorem shiftReal_zero (point : Canonical) : shiftReal point 0 = point := by
  apply Purelib.Data.Gaussian.Basic.ext
  · change point.re + 0 = point.re
    ring1
  · rfl

/-- Horizontal translation adds exactly the same offset to any projected real reading. -/
public theorem shiftReal_rotate_real (slope : Rational) (point : Canonical) (offset : Rational) :
    (rotate slope (shiftReal point offset)).re = (rotate slope point).re + offset := by
  rw [rotate_real, rotate_real]
  change (point.re + offset) + slope * point.im = _
  ring1

/-- A strictly positive projected gap is before the unique inverted-pair time, and a negative gap is after it. -/
private theorem Inversion.time_order {first last t : Rational} {left right : Box}
    (inversion : Inversion first last left right) {a b : Canonical}
    (inLeft : left.Contains a) (inRight : right.Contains b) :
    (0 < readingGap (interpolate first last t) a b → t < crossingParameter first last a b) ∧
    (readingGap (interpolate first last t) a b < 0 → crossingParameter first last a b < t) := by
  have initial := Arithmetic.sub_pos_direct (inversion.initial.readings inLeft inRight)
  have final := Arithmetic.sub_pos_direct (inversion.final.readings inRight inLeft)
  have total : 0 < readingGap first a b + readingGap last b a :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct initial final.le
  have factor := inversion.readingGap_factor inLeft inRight t
  constructor
  · intro positive
    rw [factor] at positive
    exact Arithmetic.lt_of_sub_pos_direct (Arithmetic.positive_of_mul_pos_right_pos positive total)
  · intro negative
    have positive := Arithmetic.neg_lt_neg_direct negative
    rw [show -(0 : Rational) = 0 by ring1, factor] at positive
    have direct : 0 < (t - crossingParameter first last a b) *
        (readingGap first a b + readingGap last b a) :=
      positive.trans_eq (by ring1)
    exact Arithmetic.lt_of_sub_pos_direct (Arithmetic.positive_of_mul_pos_right_pos direct total)

set_option genInjectivity false in
/-- A triple tie of three actual pair occurrences on the same retained frame.

The three pair certificates keep their own original boxes and window data.
The supplied readings lie in those boxes and tie at the same displayed
interpolation parameter. The middle horizontal reading has room on both
sides inside its original owner.
-/
public structure TripleTie (first last : Rational) (left middle right : Box) where
  /-- The original signed event on the first two owners. -/
  leftMiddle : Crossing first last left middle
  /-- The original signed event on the two outer owners. -/
  leftRight : Crossing first last left right
  /-- The original signed event on the last two owners. -/
  middleRight : Crossing first last middle right
  /-- The first original contained reading. -/
  leftReading : {point : Canonical // left.Contains point}
  /-- The second original contained reading. -/
  middleReading : {point : Canonical // middle.Contains point}
  /-- The last original contained reading. -/
  rightReading : {point : Canonical // right.Contains point}
  /-- The middle reading has positive room both to its left and to its right. -/
  middleRoom : middle.xLower < middleReading.val.re ∧ middleReading.val.re < middle.xUpper
  /-- The displayed common tie parameter of the three readings. -/
  time : Rational
  /-- The first and middle readings share their actual projection. -/
  leftTie : (rotate (interpolate first last time) leftReading.val).re =
    (rotate (interpolate first last time) middleReading.val).re
  /-- The middle and last readings share their actual projection. -/
  rightTie : (rotate (interpolate first last time) middleReading.val).re =
    (rotate (interpolate first last time) rightReading.val).re

namespace TripleTie

variable {first last : Rational} {left middle right : Box}

/-- The exact original outer event has the displayed triple tie time. -/
public theorem outer_time (tie : TripleTie first last left middle right) :
    crossingParameter first last tie.leftReading.val tie.rightReading.val = tie.time :=
  ((tie.leftRight.inversion.reading_eq_iff tie.leftReading.property tie.rightReading.property tie.time).mp
    (tie.leftTie.trans tie.rightTie)).symm

/-- The tied occurrences all use the first pair's signed height convention. -/
public theorem same_sign (tie : TripleTie first last left middle right) :
    tie.leftMiddle.sign = tie.leftRight.sign ∧ tie.leftMiddle.sign = tie.middleRight.sign :=
  ⟨tie.leftMiddle.sign_eq.trans tie.leftRight.sign_eq.symm,
    tie.leftMiddle.sign_eq.trans tie.middleRight.sign_eq.symm⟩

/-- The computed positive shift uses the smaller actual horizontal room in the middle owner. -/
@[expose] public def radius (tie : TripleTie first last left middle right) : Rational :=
  min (tie.middleReading.val.re - middle.xLower) (middle.xUpper - tie.middleReading.val.re)

/-- The centre's two strict horizontal inequalities make the common perturbation radius positive. -/
public theorem radius_positive (tie : TripleTie first last left middle right) : 0 < tie.radius :=
  Basic.lt_min (Arithmetic.sub_pos_direct tie.middleRoom.1) (Arithmetic.sub_pos_direct tie.middleRoom.2)

/-- A permitted horizontal shift stays within the same original middle owner box. -/
public theorem shifted_inside (tie : TripleTie first last left middle right) {offset : Rational}
    (inside : -tie.radius ≤ offset ∧ offset ≤ tie.radius) :
    middle.Contains (shiftReal tie.middleReading.val offset) := by
  let x := tie.middleReading.val.re
  have lower := Basic.min_le_left (x - middle.xLower) (middle.xUpper - x)
  have upper := Basic.min_le_right (x - middle.xLower) (middle.xUpper - x)
  have leftPaid := Arithmetic.neg_le_neg_direct lower
  change middle.xLower ≤ x + offset ∧ x + offset ≤ middle.xUpper ∧
    middle.yLower ≤ tie.middleReading.val.im ∧ tie.middleReading.val.im ≤ middle.yUpper
  refine ⟨?_, ?_, tie.middleReading.property.2.2.1, tie.middleReading.property.2.2.2⟩
  · calc
      middle.xLower = x + -(x - middle.xLower) := by ring1
      _ ≤ x + offset := Arithmetic.add_le_add_direct le_rfl (leftPaid.trans inside.1)
  · calc
      x + offset ≤ x + (middle.xUpper - x) := Arithmetic.add_le_add_direct le_rfl (inside.2.trans upper)
      _ = middle.xUpper := by ring1

/-- The literal middle reading along an affine original horizontal offset collar. -/
@[expose] public def collar (tie : TripleTie first last left middle right)
    (offset fraction : Rational) : Canonical :=
  shiftReal tie.middleReading.val (fraction * offset)

/-- Affine insertion and removal of the exact offset stay in the same original middle box. -/
public theorem collar_inside (tie : TripleTie first last left middle right) {offset fraction : Rational}
    (offsetInside : -tie.radius ≤ offset ∧ offset ≤ tie.radius)
    (unit : 0 ≤ fraction ∧ fraction ≤ 1) :
    middle.Contains (tie.collar offset fraction) := by
  let x := tie.middleReading.val.re
  have old := tie.middleReading.property
  have shifted := tie.shifted_inside offsetInside
  have bounded := Box.coordinate_between (first := x) (last := x + offset)
    ⟨old.1, old.2.1⟩ ⟨shifted.1, shifted.2.1⟩ unit
  rw [show x + offset - x = offset by ring1] at bounded
  exact ⟨bounded.1, bounded.2, old.2.2.1, old.2.2.2⟩

/-- The original offset collar begins at the unshifted middle reading. -/
public theorem collar_zero (tie : TripleTie first last left middle right) (offset : Rational) :
    tie.collar offset 0 = tie.middleReading.val := by
  unfold collar
  rw [Fraction.Field.zero_mul_direct, shiftReal_zero]

/-- At unit collar parameter the actual offset is fully applied. -/
public theorem collar_one (tie : TripleTie first last left middle right) (offset : Rational) :
    tie.collar offset 1 = shiftReal tie.middleReading.val offset := by
  unfold collar
  rw [Fraction.Field.one_mul]

/-- The three exact pair times of the same original readings with the middle reading shifted. -/
@[expose] public def leftTime (tie : TripleTie first last left middle right) (offset : Rational) : Rational :=
  crossingParameter first last tie.leftReading.val (shiftReal tie.middleReading.val offset)

/-- The middle-right pair uses the same displaced middle reading. -/
@[expose] public def rightTime (tie : TripleTie first last left middle right) (offset : Rational) : Rational :=
  crossingParameter first last (shiftReal tie.middleReading.val offset) tie.rightReading.val

/-- The first perturbed gap at the original triple tie is exactly the supplied offset. -/
private theorem leftGap_at_time (tie : TripleTie first last left middle right) (offset : Rational) :
    readingGap (interpolate first last tie.time) tie.leftReading.val (shiftReal tie.middleReading.val offset) =
      offset := by
  unfold readingGap
  rw [shiftReal_rotate_real, tie.leftTie]
  ring1

/-- The last perturbed gap at the original triple tie is exactly the opposite offset. -/
private theorem rightGap_at_time (tie : TripleTie first last left middle right) (offset : Rational) :
    readingGap (interpolate first last tie.time) (shiftReal tie.middleReading.val offset) tie.rightReading.val =
      -offset := by
  unfold readingGap
  rw [shiftReal_rotate_real, tie.rightTie]
  ring1

/-- A positive middle offset meets the right owner first, then the outer pair, then the left owner. -/
public theorem positive_order (tie : TripleTie first last left middle right) {offset : Rational}
    (positive : 0 < offset) (fits : -tie.radius ≤ offset ∧ offset ≤ tie.radius) :
    tie.rightTime offset < tie.time ∧ tie.time < tie.leftTime offset := by
  let inside := tie.shifted_inside fits
  have rightGap := tie.rightGap_at_time offset
  have leftGap := tie.leftGap_at_time offset
  have negative := Arithmetic.neg_lt_neg_direct positive
  rw [show -(0 : Rational) = 0 by ring1] at negative
  exact ⟨(Inversion.time_order tie.middleRight.inversion inside tie.rightReading.property).2
      (rightGap.trans_lt negative),
    (Inversion.time_order tie.leftMiddle.inversion tie.leftReading.property inside).1 (positive.trans_eq leftGap.symm)⟩

/-- A negative middle offset meets the left owner first, then the outer pair, then the right owner. -/
public theorem negative_order (tie : TripleTie first last left middle right) {offset : Rational}
    (negative : offset < 0) (fits : -tie.radius ≤ offset ∧ offset ≤ tie.radius) :
    tie.leftTime offset < tie.time ∧ tie.time < tie.rightTime offset := by
  let inside := tie.shifted_inside fits
  have rightGap := tie.rightGap_at_time offset
  have leftGap := tie.leftGap_at_time offset
  have positive := Arithmetic.neg_lt_neg_direct negative
  rw [show -(0 : Rational) = 0 by ring1] at positive
  exact ⟨(Inversion.time_order tie.leftMiddle.inversion tie.leftReading.property inside).2
      (leftGap.trans_lt negative),
    (Inversion.time_order tie.middleRight.inversion inside tie.rightReading.property).1
      (positive.trans_eq rightGap.symm)⟩

/-- Both perturbed incident times lie inside their own original certified crossing windows. -/
public theorem times_in_original_windows (tie : TripleTie first last left middle right) {offset : Rational}
    (fits : -tie.radius ≤ offset ∧ offset ≤ tie.radius) :
    tie.leftMiddle.window.Contains (tie.leftTime offset) ∧
      tie.leftRight.window.Contains tie.time ∧ tie.middleRight.window.Contains (tie.rightTime offset) := by
  let inside := tie.shifted_inside fits
  rw [tie.leftMiddle.window_eq, tie.leftRight.window_eq, tie.middleRight.window_eq, ← tie.outer_time]
  exact ⟨tie.leftMiddle.inversion.window_contains tie.leftReading.property inside,
    tie.leftRight.inversion.window_contains tie.leftReading.property tie.rightReading.property,
    tie.middleRight.inversion.window_contains inside tie.rightReading.property⟩

end TripleTie

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
