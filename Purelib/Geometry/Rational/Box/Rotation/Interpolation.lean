module

public import Purelib.Geometry.Rational.Box.Rotation
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Change of rational projection direction on fixed boxes

Two strict endpoint projections supply an affine comparison of the exact
readings. A reversed pair has one tie for each fixed pair of contained
points and a positive interior window containing every such tie. Its
rotated height at a tie is determined by the orientation of the change.
-/

namespace Purelib.Geometry.Rational.Box.Rotation

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates.Rotation (rotate rotate_real relative_imaginary_of_real_eq scale_positive)

/-- Interpolate the two exact rational rotation slopes at the displayed parameter. -/
@[expose] public def interpolate (first last parameter : Rational) : Rational :=
  first + parameter * (last - first)

/-- The interpolation starts at the literal original direction. -/
public theorem interpolate_zero (first last : Rational) : interpolate first last 0 = first := by
  unfold interpolate
  ring1

/-- The interpolation ends at the literal target direction. -/
public theorem interpolate_one (first last : Rational) : interpolate first last 1 = last := by
  unfold interpolate
  ring1

/-- Strict horizontal separation of two actual rotated box enclosures. -/
@[expose] public def Before (slope : Rational) (left right : Box) : Prop :=
  (realBounds slope left).upper < (realBounds slope right).lower

/-- The original endpoint comparison decides horizontal separation. -/
public instance beforeDecidable (slope : Rational) (left right : Box) : Decidable (Before slope left right) := by
  unfold Before
  infer_instance

/-- The original projected intervals place all of their contained readings in the same strict order. -/
public theorem Before.readings {slope : Rational} {left right : Box} (before : Before slope left right)
    {first last : Canonical} (insideFirst : left.Contains first) (insideLast : right.Contains last) :
    (rotate slope first).re < (rotate slope last).re :=
  (realBounds_contains slope left insideFirst).2.trans_lt
    (before.trans_le (realBounds_contains slope right insideLast).1)

/-- An ordered pair of projected intervals cannot also have the reverse order. -/
public theorem Before.not_reverse {slope : Rational} {left right : Box}
    (before : Before slope left right) : ¬ Before slope right left := by
  intro reverse
  exact reverse.2 ((realBounds slope left).valid.trans (before.le.trans (realBounds slope right).valid))

/-- Read the difference between the actual right and left projected points. -/
@[expose] public def readingGap (slope : Rational) (left right : Canonical) : Rational :=
  (rotate slope right).re - (rotate slope left).re

/-- The actual projected pair gap is affine in the original slope interpolation. -/
public theorem readingGap_interpolate (first last parameter : Rational) (left right : Canonical) :
    readingGap (interpolate first last parameter) left right =
      readingGap first left right + parameter * (readingGap last left right - readingGap first left right) := by
  unfold readingGap interpolate
  rw [rotate_real, rotate_real, rotate_real, rotate_real, rotate_real, rotate_real]
  ring1

/-- If the same pair order pays both charts, any two contained readings keep that order throughout. -/
public theorem before_interpolate {first last parameter : Rational} {left right : Box}
    (initial : Before first left right) (final : Before last left right)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) {leftPoint rightPoint : Canonical}
    (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint) :
    (rotate (interpolate first last parameter) leftPoint).re <
      (rotate (interpolate first last parameter) rightPoint).re := by
  let start := readingGap first leftPoint rightPoint
  let finish := readingGap last leftPoint rightPoint
  have positive : 0 < min start finish := Basic.lt_min
    (Arithmetic.sub_pos_direct (initial.readings leftInside rightInside))
    (Arithmetic.sub_pos_direct (final.readings leftInside rightInside))
  have interpolated := Box.coordinate_between
    (first := start) (last := finish)
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩ ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ inside
  apply Arithmetic.lt_of_sub_pos_direct
  change 0 < readingGap (interpolate first last parameter) leftPoint rightPoint
  rw [readingGap_interpolate]
  exact positive.trans_le interpolated.1

/-- One pair reverses strict order between its two actual endpoint projections. -/
public structure Inversion (first last : Rational) (left right : Box) : Prop where
  /-- The same original left box precedes the right box in the first chart. -/
  initial : Before first left right
  /-- The same right box precedes the left box in the last chart. -/
  final : Before last right left

/-- The exact crossing parameter of two displayed readings in the same inverted pair. -/
@[expose] public def crossingParameter (first last : Rational) (left right : Canonical) : Rational :=
  readingGap first left right / (readingGap first left right + readingGap last right left)

/-- Both original signed endpoint gaps are positive at every contained pair of readings. -/
private theorem Inversion.positiveReadings {first last : Rational} {left right : Box}
    (inverted : Inversion first last left right) {leftPoint rightPoint : Canonical}
    (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint) :
    0 < readingGap first leftPoint rightPoint ∧ 0 < readingGap last rightPoint leftPoint :=
  ⟨Arithmetic.sub_pos_direct (inverted.initial.readings leftInside rightInside),
    Arithmetic.sub_pos_direct (inverted.final.readings rightInside leftInside)⟩

/-- The actual tie time lies strictly between the original two chart parameters. -/
public theorem Inversion.crossingParameter_inside {first last : Rational} {left right : Box}
    (inverted : Inversion first last left right) {leftPoint rightPoint : Canonical}
    (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint) :
    0 < crossingParameter first last leftPoint rightPoint ∧ crossingParameter first last leftPoint rightPoint < 1 := by
  let start := readingGap first leftPoint rightPoint
  let finish := readingGap last rightPoint leftPoint
  obtain ⟨startPositive, finishPositive⟩ := inverted.positiveReadings leftInside rightInside
  have totalPositive : 0 < start + finish := Arithmetic.add_pos_of_pos_of_nonneg_direct startPositive finishPositive.le
  refine ⟨Field.div_pos_direct startPositive totalPositive, (Field.div_lt_iff_pos totalPositive).mpr ?_⟩
  have increment := Arithmetic.add_lt_add_left_direct finishPositive start
  rw [show start + 0 = start by ring1] at increment
  exact increment.trans_eq (by ring1)

/-- The true projected pair gap is its signed distance in parameter from the unique tie times the positive total gap. -/
public theorem Inversion.readingGap_factor {first last : Rational} {left right : Box}
    (inverted : Inversion first last left right) {leftPoint rightPoint : Canonical}
    (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint) (parameter : Rational) :
    readingGap (interpolate first last parameter) leftPoint rightPoint =
      (crossingParameter first last leftPoint rightPoint - parameter) *
        (readingGap first leftPoint rightPoint + readingGap last rightPoint leftPoint) := by
  let start := readingGap first leftPoint rightPoint
  let finish := readingGap last rightPoint leftPoint
  obtain ⟨startPositive, finishPositive⟩ := inverted.positiveReadings leftInside rightInside
  have positive : 0 < start + finish := Arithmetic.add_pos_of_pos_of_nonneg_direct startPositive finishPositive.le
  have cancel := Fraction.Field.div_mul_cancel_of_ne start (start + finish) positive.ne'
  have finishEq : readingGap last leftPoint rightPoint = -finish := by
    unfold finish readingGap
    ring1
  rw [readingGap_interpolate, finishEq]
  change start + parameter * (-finish - start) = (start / (start + finish) - parameter) * (start + finish)
  calc
    _ = start - parameter * (start + finish) := by ring1
    _ = (start / (start + finish)) * (start + finish) - parameter * (start + finish) :=
      congrArg (fun value : Rational => value - parameter * (start + finish)) cancel.symm
    _ = _ := by ring1

/-- A zero rational difference gives equality by adding back the same subtracted value. -/
private theorem eqOfSubZero {left right : Rational} (zero : left - right = 0) : left = right := by
  calc
    left = (left - right) + right := by ring1
    _ = 0 + right := congrArg (fun value : Rational => value + right) zero
    _ = right := by ring1

/-- The actual projected readings tie precisely at their one computed parameter. -/
public theorem Inversion.reading_eq_iff {first last : Rational} {left right : Box}
    (inverted : Inversion first last left right) {leftPoint rightPoint : Canonical}
    (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint) (parameter : Rational) :
    (rotate (interpolate first last parameter) leftPoint).re =
      (rotate (interpolate first last parameter) rightPoint).re ↔
    parameter = crossingParameter first last leftPoint rightPoint := by
  obtain ⟨startPositive, finishPositive⟩ := inverted.positiveReadings leftInside rightInside
  have totalPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct startPositive finishPositive.le
  have factor := inverted.readingGap_factor leftInside rightInside parameter
  constructor
  · intro tie
    have gapZero : readingGap (interpolate first last parameter) leftPoint rightPoint = 0 := by
      unfold readingGap
      rw [tie]
      ring1
    have zeroProduct := factor.symm.trans gapZero
    have zeroDifference := Fraction.Field.mul_right_cancel_of_ne totalPositive.ne'
      (zeroProduct.trans (Fraction.Field.zero_mul_direct _).symm)
    exact (eqOfSubZero zeroDifference).symm
  · intro tie
    have zero : readingGap (interpolate first last parameter) leftPoint rightPoint = 0 := by
      rw [factor, tie]
      ring1
    exact (eqOfSubZero zero).symm

/-- The same contained readings reverse their strict horizontal order across their unique tie. -/
public theorem Inversion.order_at {first last : Rational} {left right : Box}
    (inverted : Inversion first last left right) {leftPoint rightPoint : Canonical}
    (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint) (parameter : Rational) :
    (parameter < crossingParameter first last leftPoint rightPoint →
      (rotate (interpolate first last parameter) leftPoint).re <
        (rotate (interpolate first last parameter) rightPoint).re) ∧
    (crossingParameter first last leftPoint rightPoint < parameter →
      (rotate (interpolate first last parameter) rightPoint).re <
        (rotate (interpolate first last parameter) leftPoint).re) := by
  obtain ⟨startPositive, finishPositive⟩ := inverted.positiveReadings leftInside rightInside
  have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct startPositive finishPositive.le
  have factor := inverted.readingGap_factor leftInside rightInside parameter
  constructor
  · intro before
    apply Arithmetic.lt_of_sub_pos_direct
    change 0 < readingGap (interpolate first last parameter) leftPoint rightPoint
    rw [factor]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct before) positive
  · intro after
    apply Arithmetic.lt_of_sub_pos_direct
    let total := readingGap first leftPoint rightPoint + readingGap last rightPoint leftPoint
    let time := crossingParameter first last leftPoint rightPoint
    have shifted : 0 < (parameter - time) * total :=
      Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct after) positive
    calc
      _ < (parameter - time) * total := shifted
      _ = -((time - parameter) * total) := by ring1
      _ = -readingGap (interpolate first last parameter) leftPoint rightPoint := congrArg Neg.neg factor.symm
      _ = _ := by unfold readingGap; ring1

/-- Increasing the slope puts the initially left reading strictly above at a tie.

The endpoint reversal forces a positive imaginary difference before
rotation. At equal real readings the rotation multiplies that same
imaginary difference by its positive squared scale.
-/
public theorem Inversion.above_at_tie {first last slope : Rational} {left right : Box}
    (inverted : Inversion first last left right) (direction : first < last)
    {leftPoint rightPoint : Canonical} (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint)
    (tie : (rotate slope leftPoint).re = (rotate slope rightPoint).re) :
    (rotate slope rightPoint).im < (rotate slope leftPoint).im := by
  obtain ⟨startPositive, finishPositive⟩ := inverted.positiveReadings leftInside rightInside
  have scaled : 0 < (last - first) * (leftPoint.im - rightPoint.im) := by
    have paid := Arithmetic.add_pos_of_pos_of_nonneg_direct startPositive finishPositive.le
    unfold readingGap at paid
    rw [rotate_real, rotate_real, rotate_real, rotate_real] at paid
    exact paid.trans_eq (by ring1)
  have height := Arithmetic.pos_of_mul_pos_right_direct scaled (Arithmetic.sub_pos_direct direction).le
  apply Arithmetic.lt_of_sub_pos_direct
  rw [relative_imaginary_of_real_eq slope tie]
  exact Arithmetic.mul_pos_direct (scale_positive slope) height

/-- Decreasing the slope puts the initially left reading strictly below at a tie. -/
public theorem Inversion.below_at_tie {first last slope : Rational} {left right : Box}
    (inverted : Inversion first last left right) (direction : last < first)
    {leftPoint rightPoint : Canonical} (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint)
    (tie : (rotate slope leftPoint).re = (rotate slope rightPoint).re) :
    (rotate slope leftPoint).im < (rotate slope rightPoint).im :=
  (show Inversion last first right left from ⟨inverted.final, inverted.initial⟩).above_at_tie
    direction rightInside leftInside tie.symm

/-- A reversed pair requires genuinely distinct original slopes. -/
public theorem Inversion.slopes_ne {first last : Rational} {left right : Box}
    (inverted : Inversion first last left right) : first ≠ last := by
  intro same
  exact inverted.initial.not_reverse (same.symm ▸ inverted.final)

/-- The exact interval enclosing the oriented gap of the two original rotated boxes. -/
private def gapRange (slope : Rational) (left right : Box) : Interval.Bounds :=
  Interval.Arithmetic.sub (realBounds slope right) (realBounds slope left)

/-- An ordered pair has a positive lower gap in its nominal interval. -/
private theorem gapRange_positive {slope : Rational} {left right : Box} (before : Before slope left right) :
    0 < (gapRange slope left right).lower :=
  Arithmetic.sub_pos_direct before

/-- The original gap interval encloses the exact readings of any retained members. -/
private theorem gapRange_contains (slope : Rational) {left right : Box}
    {leftPoint rightPoint : Canonical} (leftInside : left.Contains leftPoint)
    (rightInside : right.Contains rightPoint) :
    (gapRange slope left right).Contains (readingGap slope leftPoint rightPoint) :=
  Interval.Arithmetic.sub_contains (realBounds_contains slope right rightInside)
    (realBounds_contains slope left leftInside)

/-- Both endpoint comparison intervals bound the same actual crossing parameter. -/
private theorem Inversion.time_bounds {first last : Rational} {left right : Box}
    (inverted : Inversion first last left right) {leftPoint rightPoint : Canonical}
    (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint) :
    let initial := gapRange first left right
    let final := gapRange last right left
    let sum := initial.upper + final.upper
    initial.lower / sum ≤ crossingParameter first last leftPoint rightPoint ∧
      crossingParameter first last leftPoint rightPoint ≤ 1 - final.lower / sum := by
  let start := readingGap first leftPoint rightPoint
  let finish := readingGap last rightPoint leftPoint
  let firstRange := gapRange first left right
  let lastRange := gapRange last right left
  let total := firstRange.upper + lastRange.upper
  let time := crossingParameter first last leftPoint rightPoint
  have firstInside := gapRange_contains first leftInside rightInside
  have lastInside := gapRange_contains last rightInside leftInside
  have bounded : start + finish ≤ total := Arithmetic.add_le_add_direct firstInside.2 lastInside.2
  obtain ⟨startPositive, finishPositive⟩ := inverted.positiveReadings leftInside rightInside
  obtain ⟨timePositive, timeLt⟩ := inverted.crossingParameter_inside leftInside rightInside
  have timeCompl := Arithmetic.sub_nonneg_direct timeLt.le
  have positive : 0 < start + finish := Arithmetic.add_pos_of_pos_of_nonneg_direct startPositive finishPositive.le
  have totalPositive := positive.trans_le bounded
  have paid : time * (start + finish) = start :=
    Fraction.Field.div_mul_cancel_of_ne start (start + finish) positive.ne'
  have otherPaid : (1 - time) * (start + finish) = finish := by
    calc
      _ = start + finish - time * (start + finish) := by ring1
      _ = _ := by rw [paid]; ring1
  change firstRange.lower / total ≤ time ∧ time ≤ 1 - lastRange.lower / total
  constructor
  · exact (Field.div_le_iff_pos totalPositive).mpr
      ((firstInside.1.trans_eq paid.symm).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded timePositive.le))
  · have complement := (Field.div_le_iff_pos totalPositive).mpr
      ((lastInside.1.trans_eq otherPaid.symm).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded timeCompl))
    exact (show time = 1 - (1 - time) by ring1).le.trans (Arithmetic.sub_le_sub_left_direct complement 1)

/-- The finite rational window enclosing every pair tie of the same two original boxes.

The endpoints use the original positive projected separation at both
charts and the same sum of the two endpoint gap ceilings. Distinct
crossing windows can overlap or even coincide.
-/
public def Inversion.window {first last : Rational} {left right : Box}
    (inverted : Inversion first last left right) : Interval.Bounds :=
  let initial := gapRange first left right
  let final := gapRange last right left
  let sum := initial.upper + final.upper
  let paid := inverted.time_bounds left.contains_anchor right.contains_anchor
  ⟨initial.lower / sum, 1 - final.lower / sum, paid.1.trans paid.2⟩

/-- Every original reading pair has its computed crossing in the same retained window. -/
public theorem Inversion.window_contains {first last : Rational} {left right : Box}
    (inverted : Inversion first last left right) {leftPoint rightPoint : Canonical}
    (leftInside : left.Contains leftPoint) (rightInside : right.Contains rightPoint) :
    inverted.window.Contains (crossingParameter first last leftPoint rightPoint) :=
  inverted.time_bounds leftInside rightInside

/-- The entire retained tie window lies strictly inside the original unit parameter interval. -/
public theorem Inversion.window_inside {first last : Rational} {left right : Box}
    (inverted : Inversion first last left right) :
    0 < inverted.window.lower ∧ inverted.window.upper < 1 := by
  let initial := gapRange first left right
  let final := gapRange last right left
  have startPositive : 0 < initial.lower := gapRange_positive inverted.initial
  have finishPositive : 0 < final.lower := gapRange_positive inverted.final
  have positive : 0 < initial.upper + final.upper := Arithmetic.add_pos_of_pos_of_nonneg_direct
    (startPositive.trans_le initial.valid) ((finishPositive.trans_le final.valid).le)
  refine ⟨Field.div_pos_direct startPositive positive, ?_⟩
  change 1 - final.lower / (initial.upper + final.upper) < 1
  exact (Arithmetic.sub_lt_sub_left_direct (Field.div_pos_direct finishPositive positive) 1).trans_eq (by ring1)

end Purelib.Geometry.Rational.Box.Rotation
