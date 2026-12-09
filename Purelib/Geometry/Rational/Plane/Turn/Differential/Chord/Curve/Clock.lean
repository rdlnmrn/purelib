module
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.HalfPlane
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Curve.Scan
import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Clock
import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Independent quadrature clocks of a retained affine ray scan -/

namespace Purelib.Geometry.Rational.Plane.Turn.Differential

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature span)

/-- The actual geometric affine scan supplies a fallback norm floor throughout its unit interval. -/
private def originalFloor (first last : Pair Rational 1) (saved : Comparison (Comparison.raySegment first last) 1) :
    {floor : Rational // 0 < floor ∧ ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      floor ≤ (chordPoint first last time).norm} :=
  let known := saved.retained_clearance
  ⟨known.bound, known.positive, fun time low high => by
    have begin := saved.start_eq.trans (Comparison.raySegment_unit first last).1
    have finish := saved.stop_eq.trans (Comparison.raySegment_unit first last).2
    have original := known.lower time ⟨begin.trans_le low, high.trans_eq finish.symm⟩
    have affine : value (Comparison.raySegment first last) 1 time = chordPoint first last time :=
      Comparison.raySegment_value first last time
    have squared : (Comparison.raySegment first last).realPart.eval time ^ 2 +
        (Comparison.raySegment first last).imagPart.eval time ^ 2 =
          (value (Comparison.raySegment first last) 1 time).norm := by
      dsimp only [Pair.norm, value]
      ring1
    exact original.trans_eq (squared.trans (congrArg Pair.norm affine))⟩

/-- Prefer the common endpoint dot floor when it is positive, retaining the original geometric fallback otherwise. -/
private def chordFloor (first last : Pair Rational 1) (saved : Comparison (Comparison.raySegment first last) 1) :
    {floor : Rational // 0 < floor ∧ ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      floor ≤ (chordPoint first last time).norm} :=
  let floor := chordDotFloor first last
  if positive : 0 < floor then ⟨floor, positive, chordDotFloor_le first last⟩
  else originalFloor first last saved


/-- The unit clock integrand reads this exact affine path and its constant derivative. -/
private def kernel (first last : Pair Rational 1) (time : Rational) : Rational :=
  eta (chordPoint first last time) (chordIncrement first last)

/-- Reversing the affine clock preserves the ray and negates its signed derivative. -/
private theorem kernel_reverse (first last : Pair Rational 1) (time : Rational) :
    kernel last first time = -kernel first last (1 - time) := by
  have same : chordPoint last first time = chordPoint first last (1 - time) := by
    apply Pair.ext <;> dsimp only [chordPoint, chordIncrement] <;> ring1
  have direction : chordIncrement last first = -chordIncrement first last := by
    apply Pair.ext <;> simp only [chordIncrement, Pair.neg_re, Pair.neg_im] <;> ring1
  unfold kernel
  rw [same, direction]
  simp only [eta, Pair.neg_re, Pair.neg_im, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Giving both original endpoint rays the opposite common sign preserves the angular kernel. -/
private theorem kernel_opposite (first last : Pair Rational 1) (time : Rational) :
    kernel (-first) (-last) time = kernel first last time := by
  have same : chordPoint (-first) (-last) time = -chordPoint first last time := by
    apply Pair.ext <;> simp only [chordPoint, chordIncrement, Pair.neg_re, Pair.neg_im] <;> ring1
  have direction : chordIncrement (-first) (-last) = -chordIncrement first last := by
    apply Pair.ext <;> simp only [chordIncrement, Pair.neg_re, Pair.neg_im] <;> ring1
  unfold kernel
  rw [same, direction]
  have norm : (-chordPoint first last time).norm = (chordPoint first last time).norm := by
    simp only [Pair.norm, Pair.neg_re, Pair.neg_im]
    ring1
  simp only [eta, Pair.neg_re, Pair.neg_im, norm, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original angular chord clock is the tagged reading of its affine kernel. -/
private theorem chordReading_eq_kernel (first last : Pair Rational 1) (clock : Quadrature) :
    chordReading first last clock = Cell.taggedReading clock.cells (kernel first last) := by
  let original := Prepared.ofCurve (chordCurve first last) 0 1
  rw [chordReading_eq_curve first last original clock]
  exact Cell.taggedReading_congr _ (fun cell _ =>
    congrArg (fun reading : Canonical => reading.re) (chordCurve_coefficient first last original cell.start))

/-- Opposite common ray signs leave the exact finite chord reading unchanged. -/
public theorem chordReading_opposite (first last : Pair Rational 1) (clock : Quadrature) :
    chordReading (-first) (-last) clock = chordReading first last clock := by
  rw [chordReading_eq_kernel, chordReading_eq_kernel]
  exact Cell.taggedReading_congr clock.cells (fun cell _ => kernel_opposite first last cell.start)

/-- Reversing a left-tagged chord incurs exactly the endpoint correction on its own clock.

The reversed chord's tags are the original finishing tags. Their
difference from the original starting tags telescopes with the common
dyadic width, so the finite correction keeps its exact sign.
-/
public theorem chordReading_add_reverse (first last : Pair Rational 1) (clock : Quadrature) :
    chordReading first last clock + chordReading last first clock =
      (1 / 2 : Rational) ^ clock.depth *
        (eta (chordPoint first last 0) (chordIncrement first last) -
          eta (chordPoint first last 1) (chordIncrement first last)) := by
  rw [chordReading_eq_kernel, chordReading_eq_kernel, clock.cells_eq]
  have exact := Cell.taggedReading_add_reverse_eq span clock.depth (kernel first last) (kernel last first)
    (fun time _ => (kernel_reverse first last time).trans (by
      change _ = -kernel first last (0 + 1 - time)
      rw [show (0 : Rational) + 1 = 1 by decide +kernel]))
  rw [show span.width = 1 by decide +kernel, Fraction.Field.one_mul] at exact
  exact exact

/-- Read both affine clock comparisons using one retained original norm floor.

The same nonnegative coefficient pays two independently chosen clocks
and the finite phase correction when an ascending reading is negated
instead of moving its tags.
-/
public def affineClockModulus (first last : Pair Rational 1)
    (saved : Comparison (Comparison.raySegment first last) 1) :
    {slope : Rational // 0 ≤ slope ∧
      (∀ a b : Quadrature, Fraction.abs (chordReading first last a - chordReading first last b) ≤
        slope * ((1 / 2 : Rational) ^ a.depth + (1 / 2 : Rational) ^ b.depth)) ∧
      ∀ clock : Quadrature, Fraction.abs (-chordReading (-last) (-first) clock -
        chordReading first last clock) ≤ slope * (1 / 2 : Rational) ^ clock.depth} := by
  let floor := chordFloor first last saved
  let slope := chordClockSlope first last floor.val
  refine ⟨slope, chordClockSlope_nonneg first last floor.val,
    (fun a b => chordReading_clockGap_le first last a b floor.property.1 floor.property.2), ?_⟩
  intro clock
  rw [chordReading_opposite, show -chordReading last first clock - chordReading first last clock =
      -(chordReading first last clock + chordReading last first clock) by ring1,
    Bounds.Abs.abs_neg_direct, chordReading_add_reverse, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Arithmetic.pow_nonneg_direct (by decide +kernel) _)]
  have bound := chordClockSlope_paid first last floor.property.1 floor.property.2 0 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show Fraction.abs ((0 : Rational) - 1) = 1 by decide +kernel, Fraction.Field.mul_one_direct] at bound
  change _ ≤ slope at bound
  rw [Fraction.Field.mul_comm slope ((1 / 2 : Rational) ^ clock.depth)]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct bound (Arithmetic.pow_nonneg_direct (by decide +kernel) _)

end Purelib.Geometry.Rational.Plane.Turn.Differential
