module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Variation
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Tail
-- Use the original directed tags and the saved bottom extension, preserving their exact widths.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Enclosure
import Purelib.Integration.Partition.Interval.Reading.Split
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Independent original sampling of the directed horizontal traces -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- Changing the auxiliary period at the same actual directed tags pays their total width. -/
private theorem readHorizontal_period_sub_le (first last : Quadrature) (direction y : Rational)
    (span : Bounds) (clockDepth : Nat)
    (unitTags : ∀ time, span.Contains time → unit.Contains (direction * time))
    (unitDirection : Fraction.abs direction = 1) :
    Fraction.abs (readHorizontal first direction y span clockDepth -
      readHorizontal last direction y span clockDepth) ≤
      span.width * (horizontalReadingPeriodSlope y *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)) := by
  refine (Clock.dyadic_chain span clockDepth).weightedReading_sub_le
    (Clock.dyadic_ordered span clockDepth)
    (fun cell => horizontalCoefficient first direction (direction * cell.start) y)
    (fun cell => horizontalCoefficient last direction (direction * cell.start) y) (fun cell member => ?_)
  have paid := horizontalCoefficient_period_sub_le first last direction y
    (unitTags cell.start (Clock.dyadic_contained span clockDepth member).1)
  rw [unitDirection, Fraction.Field.one_mul] at paid
  exact paid

/-- Both directed horizontal orientations preserve the physical abscissa distance. -/
private theorem horizontalClock_secant (grid : Quadrature) (direction y : Rational)
    (unitDirection : Fraction.abs direction = 1) {first last : Rational}
    (firstInside : unit.Contains (direction * first)) (lastInside : unit.Contains (direction * last)) :
    Fraction.abs (horizontalCoefficient grid direction (direction * first) y -
      horizontalCoefficient grid direction (direction * last) y) ≤
      horizontalReadingSlope y * Fraction.abs (first - last) := by
  have paid := horizontalCoefficient_clock_sub_le grid direction y firstInside lastInside
  rw [show direction * first - direction * last = direction * (first - last) by ring1,
    abs_mul_direct, unitDirection, Fraction.Field.one_mul, Fraction.Field.one_mul] at paid
  exact paid

/-- The original top clock runs in the negative horizontal direction. -/
private theorem topTags_unit (time : Rational) (inside : topSpan.Contains time) :
    unit.Contains ((-1 : Rational) * time) := by
  rw [show (-1 : Rational) * time = -time by ring1]
  exact ⟨((by decide +kernel : (0 : Rational) = -0).trans_le (Arithmetic.neg_le_neg_direct inside.2)),
    (Arithmetic.neg_le_neg_direct inside.1).trans ((by decide +kernel : -(-(1 / 2 : Rational)) ≤ 1))⟩

/-- The two actual independent clock depths on the fixed original top pay the widths of their overlapping tags. -/
private theorem readTop_clock_sub_le (grid : Quadrature) (firstDepth lastDepth : Nat) :
    Fraction.abs (readHorizontal grid (-1) 1 topSpan firstDepth -
      readHorizontal grid (-1) 1 topSpan lastDepth) ≤
      topSpan.width * (horizontalReadingSlope 1 * (topSpan.width *
        ((1 / 2 : Rational) ^ firstDepth + (1 / 2 : Rational) ^ lastDepth))) := by
  let span := topSpan
  let region : Clock := ⟨span.lower, span.upper⟩
  let read := fun time => horizontalCoefficient grid (-1) ((-1) * time) 1
  have ordered (stage : Nat) (cell : Clock) (belongs : cell ∈ Clock.dyadic span stage) :
      region.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ region.finish := by
    have inside := Clock.dyadic_contained span stage belongs
    exact ⟨inside.1.1, Clock.dyadic_ordered span stage cell belongs, inside.2.2⟩
  have paid := (Clock.dyadic_chain span firstDepth).taggedReading_sub_le (region := region)
    (Clock.dyadic_chain span lastDepth) span.valid (ordered firstDepth) (ordered lastDepth) read
    (error := horizontalReadingSlope 1 * (span.width *
      ((1 / 2 : Rational) ^ firstDepth + (1 / 2 : Rational) ^ lastDepth))) (fun a ma b mb overlap => by
        have ainside := Clock.dyadic_contained span firstDepth ma
        have binside := Clock.dyadic_contained span lastDepth mb
        have nearby := Clock.abs_sub_start_le (Clock.dyadic_ordered span firstDepth a ma)
          (Clock.dyadic_ordered span lastDepth b mb) overlap
        rw [Clock.dyadic_signedLength span firstDepth ma, Clock.dyadic_signedLength span lastDepth mb] at nearby
        refine (horizontalClock_secant grid (-1) 1 (by decide +kernel)
          (topTags_unit a.start ainside.1) (topTags_unit b.start binside.1)).trans ?_
        apply Arithmetic.mul_le_mul_of_nonneg_left_direct _ (horizontalReadingSlope_nonnegative 1)
        exact nearby.trans_eq (by ring1))
  exact paid

/-- The directed top reading permits independent side clocks and independent period grids. -/
public theorem readTop_sub_le (first last : Quadrature) (firstDepth lastDepth : Nat) :
    Fraction.abs (readHorizontal first (-1) 1 topSpan firstDepth -
      readHorizontal last (-1) 1 topSpan lastDepth) ≤
      topSpan.width * (horizontalReadingSlope 1 * (topSpan.width *
        ((1 / 2 : Rational) ^ firstDepth + (1 / 2 : Rational) ^ lastDepth))) +
      topSpan.width * (horizontalReadingPeriodSlope 1 *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)) := by
  let a := readHorizontal first (-1) 1 topSpan firstDepth
  let b := readHorizontal first (-1) 1 topSpan lastDepth
  let c := readHorizontal last (-1) 1 topSpan lastDepth
  change Fraction.abs (a - c) ≤ _
  rw [show a - c = (a - b) + (b - c) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (readTop_clock_sub_le first firstDepth lastDepth)
    (readHorizontal_period_sub_le first last (-1) 1 topSpan lastDepth topTags_unit (by decide +kernel)))

variable {depth : Nat} (saved : Slab unit depth)

/-- The original bottom traversal and its later directed tail are both in the original unit extent. -/
private theorem bottomTags_unit (time : Rational) (inside : saved.bottomSpan.Contains time) :
    unit.Contains ((1 : Rational) * time) := by
  rw [Fraction.Field.one_mul]
  exact ⟨inside.1, inside.2.trans (saved.lower.interval.valid.trans saved.refines.1.2)⟩

/-- Two independently sampled original bottom traversals use the earlier bracket to pay the added tail. -/
private theorem readBottom_clock_sub_le {later : Nat} (next : Slab unit later) (nested : depth ≤ later)
    (grid : Quadrature) (firstDepth lastDepth endpointDepth : Nat) :
    Fraction.abs (readHorizontal grid 1 0 saved.bottomSpan firstDepth -
      readHorizontal grid 1 0 next.bottomSpan lastDepth) ≤
      next.bottomSpan.width * (horizontalReadingSlope 0 * (next.bottomSpan.width * ((1 / 2 : Rational) ^ lastDepth +
        max ((1 / 2 : Rational) ^ firstDepth) ((1 / 2 : Rational) ^ endpointDepth)))) +
      saved.lower.interval.width := by
  let span := next.bottomSpan
  let read := fun time => horizontalCoefficient grid 1 (1 * time) 0
  let earlier := readHorizontal grid 1 0 saved.bottomSpan firstDepth
  let wider := readHorizontal grid 1 0 next.bottomSpan lastDepth
  let tail := saved.readBottomExtension next nested grid endpointDepth
  have cut : span.Contains saved.bottomSpan.upper :=
    ⟨saved.bottomSpan.valid, (saved.bottomBracket_refines next nested).1⟩
  have localBound (a b : Rational) (first : span.Contains a) (last : span.Contains b) :
      Fraction.abs (read a - read b) ≤ horizontalReadingSlope 0 * Fraction.abs (a - b) :=
    horizontalClock_secant grid 1 0 (by decide +kernel : Fraction.abs (1 : Rational) = 1)
      (next.bottomTags_unit a first) (next.bottomTags_unit b last)
  have actual := Clock.taggedReading_split_error span (cut := saved.bottomSpan.upper) cut
    lastDepth firstDepth endpointDepth read (horizontalReadingSlope 0) (horizontalReadingSlope_nonnegative 0)
    localBound
  change Fraction.abs (earlier + tail - wider) ≤ _ at actual
  change Fraction.abs (earlier - wider) ≤ _
  rw [show earlier - wider = (earlier + tail - wider) + (-tail) by ring1]
  refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct actual ?_)
  rw [abs_neg_direct]
  exact saved.readBottomExtension_abs_le next nested grid endpointDepth

/-- The actual original bottom reading estimates independent endpoint, side-clock and period schedules. -/
public theorem readBottom_sub_le {later : Nat} (next : Slab unit later) (nested : depth ≤ later)
    (first last : Quadrature) (firstDepth lastDepth endpointDepth : Nat) :
    Fraction.abs (readHorizontal first 1 0 saved.bottomSpan firstDepth -
      readHorizontal last 1 0 next.bottomSpan lastDepth) ≤
      (next.bottomSpan.width * (horizontalReadingSlope 0 * (next.bottomSpan.width * ((1 / 2 : Rational) ^ lastDepth +
        max ((1 / 2 : Rational) ^ firstDepth) ((1 / 2 : Rational) ^ endpointDepth)))) +
        saved.lower.interval.width) +
      next.bottomSpan.width * (horizontalReadingPeriodSlope 0 *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)) := by
  let a := readHorizontal first 1 0 saved.bottomSpan firstDepth
  let b := readHorizontal first 1 0 next.bottomSpan lastDepth
  let c := readHorizontal last 1 0 next.bottomSpan lastDepth
  change Fraction.abs (a - c) ≤ _
  rw [show a - c = (a - b) + (b - c) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (saved.readBottom_clock_sub_le next nested first firstDepth lastDepth endpointDepth)
    (readHorizontal_period_sub_le first last 1 0 next.bottomSpan lastDepth next.bottomTags_unit (by decide +kernel)))

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
