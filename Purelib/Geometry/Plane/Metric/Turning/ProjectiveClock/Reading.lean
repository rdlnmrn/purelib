module

public import Purelib.Geometry.Plane.Metric.Turning.ProjectiveClock
import Purelib.Integration.Partition.Interval.Reading.Clock
import Purelib.Integration.Partition.Interval.Chain.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite corner readings under independent positive endpoint rescaling -/

namespace Purelib.Geometry.Plane.Metric.Gram.CornerClock

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature span)

/-- The exact coefficient of the original affine corner in the common full-turn units. -/
@[expose] public def normalizedCoefficient (form : Gram Rational) (grid : Quadrature)
    (first last : Point Rational) (time : Rational) : Rational :=
  grid.density form.determinant * form.affineTurningForm first last time / grid.fullTurnDenominator

/-- The two clock widths separately pay the finite positive ray rescaling.

The source keeps the original dyadic cells on the two positively
rescaled rays. The projective clock maps their actual endpoints onto
the original ray connector. The derivative error pays the source clock
first, then the actual overlap weights compare with the target dyadic
tags. Both readings use the same original metric and period density.
-/
public theorem affineCornerReading_sub_le (form : Gram Rational) (grid sourceClock targetClock : Quadrature)
    (first last : Point Rational) {initial terminal floor : Rational}
    (positive : 0 < floor) (firstFloor : floor ≤ initial) (lastFloor : floor ≤ terminal)
    (magnitude slope : Rational) (slopeNonnegative : 0 ≤ slope)
    (bounded : ∀ time, span.Contains time → Fraction.abs (normalizedCoefficient form grid first last time) ≤ magnitude)
    (variation : ∀ a b, span.Contains a → span.Contains b →
      Fraction.abs (normalizedCoefficient form grid first last a - normalizedCoefficient form grid first last b) ≤
        slope * Fraction.abs (a - b)) :
    Fraction.abs (form.affineCornerReading grid sourceClock ⟨initial * first.x, initial * first.y⟩
        ⟨terminal * last.x, terminal * last.y⟩ - form.affineCornerReading grid targetClock first last) ≤
      (1 / 2 : Rational) ^ sourceClock.depth *
        (initial * terminal * Fraction.abs (initial - terminal) * (floor⁻¹) ^ 3) * magnitude +
      slope * ((initial * terminal / floor ^ 2) * (1 / 2 : Rational) ^ sourceClock.depth +
        (1 / 2 : Rational) ^ targetClock.depth) := by
  let scaledFirst : Point Rational := ⟨initial * first.x, initial * first.y⟩
  let scaledLast : Point Rational := ⟨terminal * last.x, terminal * last.y⟩
  let clock := value initial terminal
  let derivative := speed initial terminal
  let source := normalizedCoefficient form grid scaledFirst scaledLast
  let target := normalizedCoefficient form grid first last
  let remainder := initial * terminal * Fraction.abs (initial - terminal) * (floor⁻¹) ^ 3
  let rate := initial * terminal / floor ^ 2
  let invPositive := Field.inv_pos_direct positive
  have remainderNonnegative : 0 ≤ remainder := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_pos_direct (positive.trans_le firstFloor) (positive.trans_le lastFloor)).le
      (Arithmetic.abs_nonneg_direct _)) (Arithmetic.pow_nonneg_direct invPositive.le _)
  have endValues := endpoints (initial := initial) (positive.trans_le lastFloor).ne'
  have inside {time : Rational} (contained : span.Contains time) : span.Contains (clock time) := by
    have start := (step_bounds positive firstFloor lastFloor (by decide +kernel) (by decide +kernel)
      contained.1 contained.2 contained.1).1
    have finish := (step_bounds positive firstFloor lastFloor contained.1 contained.2 (by decide +kernel)
      (by decide +kernel) contained.2).1
    change 0 ≤ value initial terminal time - value initial terminal 0 at start
    change 0 ≤ value initial terminal 1 - value initial terminal time at finish
    rw [endValues.1] at start
    rw [endValues.2] at finish
    exact ⟨Arithmetic.le_of_sub_nonneg_direct start, Arithmetic.le_of_sub_nonneg_direct finish⟩
  have coefficient (time : Rational) (contained : span.Contains time) :
      Fraction.abs (source time - derivative time * target (clock time)) ≤ 0 := by
    have equal : source time = derivative time * target (clock time) := by
      dsimp only [source, target, normalizedCoefficient, scaledFirst, scaledLast, clock]
      rw [affineTurningForm_eq form first last positive firstFloor lastFloor contained.1 contained.2]
      simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [equal, show ∀ value : Rational, value - value = 0 from fun value => by ring1]
    decide +kernel
  have mappedError := Cell.taggedReading_clock_error span sourceClock.depth clock derivative source target
    0 remainder magnitude remainderNonnegative coefficient
    (fun cell member => by
      have contained := Cell.dyadic_contained span sourceClock.depth member
      exact step_remainder positive firstFloor lastFloor contained.1.1 contained.1.2 contained.2.1 contained.2.2)
    (fun time contained => bounded (clock time) (inside contained))
  let mapped : List Cell := (Cell.dyadic span sourceClock.depth).map fun cell => ⟨clock cell.start, clock cell.finish⟩
  have mappedChain : Cell.Chain 0 1 mapped := by
    have exactChain := (Cell.dyadic_chain span sourceClock.depth).map clock
    change Cell.Chain (value initial terminal 0) (value initial terminal 1) mapped at exactChain
    rw [endValues.1, endValues.2] at exactChain
    exact exactChain
  let sourceWidth := rate * (1 / 2 : Rational) ^ sourceClock.depth
  let targetWidth := (1 / 2 : Rational) ^ targetClock.depth
  have mappedBounds (cell : Cell) (member : cell ∈ mapped) :
      (0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1) ∧ cell.signedLength ≤ sourceWidth := by
    obtain ⟨original, present, rfl⟩ := Map.mem_map.mp member
    have contained := Cell.dyadic_contained span sourceClock.depth present
    have ordered := Cell.dyadic_ordered span sourceClock.depth original present
    have shorter := step_bounds positive firstFloor lastFloor contained.1.1 contained.1.2
      contained.2.1 contained.2.2 ordered
    have width : original.finish - original.start = (1 / 2 : Rational) ^ sourceClock.depth := by
      rw [show original.finish - original.start = original.signedLength from rfl,
        Cell.dyadic_signedLength span sourceClock.depth present]
      change (1 - 0) * _ = _
      ring1
    exact ⟨⟨(inside contained.1).1, Arithmetic.le_of_sub_nonneg_direct shorter.1, (inside contained.2).2⟩,
      shorter.2.trans_eq (congrArg (rate * ·) width)⟩
  have targetError := mappedChain.taggedReading_sub_le (region := ⟨0, 1⟩) targetClock.chain
    (by decide +kernel) (fun cell member => (mappedBounds cell member).1)
    (fun cell member => ⟨(targetClock.contained member).1.1,
      targetClock.ordered cell member, (targetClock.contained member).2.2⟩)
    target (error := slope * (sourceWidth + targetWidth)) (fun a ha b hb overlap => by
      have ap := (mappedBounds a ha).1
      have bp := (targetClock.contained hb).1
      have paid := variation a.start b.start ⟨ap.1, ap.2.1.trans ap.2.2⟩ bp
      have distance := Cell.abs_sub_start_le ap.2.1 (targetClock.ordered b hb) overlap
      have widths := Arithmetic.add_le_add_direct (mappedBounds a ha).2 (targetClock.signedLength hb).le
      exact paid.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (distance.trans widths) slopeNonnegative))
  have sourceRead : form.affineCornerReading grid sourceClock scaledFirst scaledLast =
      Cell.taggedReading (Cell.dyadic span sourceClock.depth) source := by
    unfold affineCornerReading
    rw [← Cell.taggedReading_div, sourceClock.cells_eq]
    rfl
  have targetRead : form.affineCornerReading grid targetClock first last =
      Cell.taggedReading targetClock.cells target := by
    unfold affineCornerReading
    rw [← Cell.taggedReading_div]
    rfl
  rw [sourceRead, targetRead]
  rw [show Cell.taggedReading (Cell.dyadic span sourceClock.depth) source -
      Cell.taggedReading targetClock.cells target =
    (Cell.taggedReading (Cell.dyadic span sourceClock.depth) source - Cell.taggedReading mapped target) +
      (Cell.taggedReading mapped target - Cell.taggedReading targetClock.cells target) by ring1]
  exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct mappedError targetError).trans_eq (by
    change (1 - 0) * (0 + (1 - 0) * (1 / 2 : Rational) ^ sourceClock.depth * remainder * magnitude) +
      (1 - 0) * (slope * (sourceWidth + targetWidth)) = _
    dsimp only [sourceWidth, targetWidth]
    ring1))

end Purelib.Geometry.Plane.Metric.Gram.CornerClock
