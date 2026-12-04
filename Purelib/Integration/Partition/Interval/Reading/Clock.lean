module

public import Purelib.Integration.Partition.Interval.Reading
public import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Integration.Partition.Interval.Chain.Map
import Purelib.Integration.Partition.Interval.Reading.Reversal.Independent
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Comparing signed finite readings at the actual mapped interval clock -/

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)

/-- A smooth rational clock pays the original signed finite readings on its mapped cells.

The target receives the exact image of each original endpoint. A decreasing
clock gives negative target widths. The pointwise coefficient comparison
uses the derivative at the original start tag. The remaining term pays
the difference between that derivative and the actual mapped width.
-/
public theorem taggedReading_clock_error (span : Bounds) (depth : Nat)
    (clock speed source target : Rational → Rational) (coefficientError remainder magnitude : Rational)
    (remainderNonnegative : 0 ≤ remainder)
    (coefficient : ∀ time, span.Contains time →
      Fraction.abs (source time - speed time * target (clock time)) ≤ coefficientError)
    (clockRate : ∀ cell ∈ dyadic span depth,
      Fraction.abs (clock cell.finish - clock cell.start - speed cell.start * cell.signedLength) ≤
        remainder * cell.signedLength ^ 2)
    (targetMagnitude : ∀ time, span.Contains time → Fraction.abs (target (clock time)) ≤ magnitude) :
    Fraction.abs (taggedReading (dyadic span depth) source -
      taggedReading ((dyadic span depth).map fun cell => ⟨clock cell.start, clock cell.finish⟩) target) ≤
      span.width * (coefficientError + span.width * (1 / 2 : Rational) ^ depth * remainder * magnitude) := by
  let cells := dyadic span depth
  let step := span.width * (1 / 2 : Rational) ^ depth
  let cost := coefficientError + step * remainder * magnitude
  let first (cell : Interval) := cell.signedLength * source cell.start
  let last (cell : Interval) := (clock cell.finish - clock cell.start) * target (clock cell.start)
  have lastReading : taggedReading (cells.map fun cell => ⟨clock cell.start, clock cell.finish⟩) target =
      (cells.map last).sum := by
    unfold taggedReading
    rw [Map.map_map]
    rfl
  have localBound (cell : Interval) (member : cell ∈ cells) :
      Fraction.abs (first cell - last cell) ≤ cell.signedLength * cost := by
    let h := cell.signedLength
    let f := source cell.start
    let g := target (clock cell.start)
    let slope := speed cell.start
    let imageWidth := clock cell.finish - clock cell.start
    have hNonnegative : 0 ≤ h := Arithmetic.sub_nonneg_direct (dyadic_ordered span depth cell member)
    have stepReadback : h = step := dyadic_signedLength span depth member
    have inside : span.Contains cell.start := (dyadic_contained span depth member).1
    have split : first cell - last cell = h * (f - slope * g) + (slope * h - imageWidth) * g := by
      dsimp only [first, last, f, g, slope, imageWidth, h]
      ring1
    have derivative : Fraction.abs (slope * h - imageWidth) ≤ remainder * h ^ 2 := by
      rw [Bounds.Abs.abs_sub_comm_direct]
      exact clockRate cell member
    have firstBound : Fraction.abs (h * (f - slope * g)) ≤ h * coefficientError := by
      rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative hNonnegative]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (coefficient cell.start inside) hNonnegative
    have lastBound : Fraction.abs ((slope * h - imageWidth) * g) ≤ (remainder * h ^ 2) * magnitude := by
      rw [Bounds.Abs.abs_mul_direct]
      exact Arithmetic.mul_le_mul_direct derivative (targetMagnitude cell.start inside)
        (Arithmetic.abs_nonneg_direct _) (Arithmetic.mul_nonneg_direct remainderNonnegative
          (Arithmetic.sq_nonneg_direct h))
    rw [split]
    refine (Bounds.Abs.abs_add_le_direct _ _).trans
      ((Arithmetic.add_le_add_direct firstBound lastBound).trans_eq ?_)
    change h * coefficientError + (remainder * h ^ 2) * magnitude = h * cost
    rw [stepReadback]
    unfold cost
    ring1
  have folded := Rat.sum_sub_le first last (fun cell => cell.signedLength * cost) cells localBound
  have mass := (dyadic_chain span depth).taggedReading_bounds (dyadic_ordered span depth) (fun _ => cost)
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
  rw [← lastReading] at folded
  change Fraction.abs (taggedReading cells source -
      taggedReading (cells.map fun cell => ⟨clock cell.start, clock cell.finish⟩) target) ≤ span.width * cost
  exact folded.trans mass.2

/-- Independently tagged readings of two opposite clocked sides pay the chart and retagging errors.

Each actual directed integrand uses its own original dyadic schedule.
The clock maps the source span onto the oppositely traversed target span.
Its signed derivative gives the pointwise comparison. The same actual
mapped interval widths pay the endpoint shifts and the independent tags.
-/
public theorem taggedReading_opposite_clock_error (sourceSpan targetSpan : Bounds)
    (sourceDepth targetDepth : Nat) (clock speed source target : Rational → Rational)
    (startImage : clock sourceSpan.lower = targetSpan.upper)
    (finishImage : clock sourceSpan.upper = targetSpan.lower)
    (insideClock : ∀ time, sourceSpan.Contains time → targetSpan.Contains (clock time))
    (decreasing : ∀ first last, sourceSpan.Contains first → sourceSpan.Contains last →
      first ≤ last → clock last ≤ clock first)
    (coefficientError remainder magnitude clockSlope targetSlope : Rational)
    (remainderNonnegative : 0 ≤ remainder) (targetSlopeNonnegative : 0 ≤ targetSlope)
    (coefficient : ∀ time, sourceSpan.Contains time →
      Fraction.abs (source time - speed time * target (clock time)) ≤ coefficientError)
    (clockRate : ∀ cell ∈ dyadic sourceSpan sourceDepth,
      Fraction.abs (clock cell.finish - clock cell.start - speed cell.start * cell.signedLength) ≤
        remainder * cell.signedLength ^ 2)
    (targetMagnitude : ∀ time, sourceSpan.Contains time → Fraction.abs (target (clock time)) ≤ magnitude)
    (clockVariation : ∀ first last, sourceSpan.Contains first → sourceSpan.Contains last →
      Fraction.abs (clock first - clock last) ≤ clockSlope * Fraction.abs (first - last))
    (targetVariation : ∀ first last, targetSpan.Contains first → targetSpan.Contains last →
      Fraction.abs (target first - target last) ≤ targetSlope * Fraction.abs (first - last)) :
    let sourceStep := sourceSpan.width * (1 / 2 : Rational) ^ sourceDepth
    let targetStep := targetSpan.width * (1 / 2 : Rational) ^ targetDepth
    Fraction.abs (taggedReading (dyadic sourceSpan sourceDepth) source +
      taggedReading (dyadic targetSpan targetDepth) target) ≤
      sourceSpan.width * (coefficientError + sourceStep * remainder * magnitude) +
        targetSpan.width * (targetSlope * (clockSlope * sourceStep) +
          targetSlope * (clockSlope * sourceStep + targetStep)) := by
  let sourceCells := dyadic sourceSpan sourceDepth
  let targetCells := dyadic targetSpan targetDepth
  let image (cell : Interval) : Interval := ⟨clock cell.start, clock cell.finish⟩
  let mapped := sourceCells.map image
  let targetInterval : Interval := ⟨targetSpan.lower, targetSpan.upper⟩
  let sourceStep := sourceSpan.width * (1 / 2 : Rational) ^ sourceDepth
  let targetStep := targetSpan.width * (1 / 2 : Rational) ^ targetDepth
  have mappedChain : Chain targetInterval.finish targetInterval.start mapped := by
    have actual := (dyadic_chain sourceSpan sourceDepth).map clock
    rw [startImage, finishImage] at actual
    exact actual
  have mappedInside (cell : Interval) (member : cell ∈ mapped) :
      targetInterval.start ≤ cell.finish ∧ cell.finish ≤ cell.start ∧ cell.start ≤ targetInterval.finish := by
    obtain ⟨original, originalMem, same⟩ := Map.mem_map.mp member
    have originalInside := dyadic_contained sourceSpan sourceDepth originalMem
    have order := dyadic_ordered sourceSpan sourceDepth original originalMem
    rw [← same]
    exact ⟨(insideClock original.finish originalInside.2).1,
      decreasing original.start original.finish originalInside.1 originalInside.2 order,
      (insideClock original.start originalInside.1).2⟩
  have mappedSmall (cell : Interval) (member : cell ∈ mapped) : cell.start - cell.finish ≤ clockSlope * sourceStep := by
    obtain ⟨original, originalMem, same⟩ := Map.mem_map.mp member
    rw [← same]
    have originalInside := dyadic_contained sourceSpan sourceDepth originalMem
    have order := dyadic_ordered sourceSpan sourceDepth original originalMem
    have bound := clockVariation original.start original.finish originalInside.1 originalInside.2
    rw [Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct
        (decreasing original.start original.finish originalInside.1 originalInside.2 order)),
      Bounds.Abs.abs_sub_comm_direct original.start original.finish,
      Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct order)] at bound
    exact bound.trans_eq (congrArg (clockSlope * ·) (dyadic_signedLength sourceSpan sourceDepth originalMem))
  have mappedError :=
    taggedReading_clock_error sourceSpan sourceDepth clock speed source target coefficientError remainder magnitude
      remainderNonnegative coefficient clockRate targetMagnitude
  have reverseError := mappedChain.taggedReading_add_reversed_le (dyadic_chain targetSpan targetDepth)
    targetSpan.valid mappedInside
    (fun cell member => ⟨(dyadic_contained targetSpan targetDepth member).1.1,
      dyadic_ordered targetSpan targetDepth cell member, (dyadic_contained targetSpan targetDepth member).2.2⟩)
    target targetSlope (clockSlope * sourceStep) targetStep targetSlopeNonnegative mappedSmall
    (fun _ member => (dyadic_signedLength targetSpan targetDepth member).le)
    (fun first last low high lower upper => targetVariation first last ⟨low, high⟩ ⟨lower, upper⟩)
  have split : taggedReading sourceCells source + taggedReading targetCells target =
      (taggedReading sourceCells source - taggedReading mapped target) +
        (taggedReading mapped target + taggedReading targetCells target) := by ring1
  dsimp only
  rw [split]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct mappedError reverseError)

end Purelib.Integration.Partition.Interval
