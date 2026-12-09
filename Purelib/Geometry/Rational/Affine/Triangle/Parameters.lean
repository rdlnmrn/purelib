module

public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Exact parameter selection for closed rational triangles

Signed area readings select both original unit clocks for either nonzero
orientation. A zero-area triangle is the union of its three original
closed sides, including stationary sides and repeated vertices. Exact
projection clocks select those sides without enumerating rational points.
-/

namespace Purelib.Geometry.Rational.Affine.Triangle

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval
open Purelib.Geometry.Rational

/-- Normalize the candidate's projection onto the original side, using total division at a stationary side. -/
private def sideClock (first last candidate : Canonical) : Rational :=
  let direction := last - first
  let displacement := candidate - first
  (displacement.re * direction.re + displacement.im * direction.im) / Norm.Basic.normSq direction

/-- A contained point of an original side is recovered by its computed projection clock, including a stationary side. -/
private theorem sideClock_spec (first last candidate : Canonical)
    (member : ∃ time : Rational, (0 ≤ time ∧ time ≤ 1) ∧ line first (last - first) time = candidate) :
    (0 ≤ sideClock first last candidate ∧ sideClock first last candidate ≤ 1) ∧
      line first (last - first) (sideClock first last candidate) = candidate := by
  obtain ⟨time, unit, same⟩ := member
  by_cases stationary : first = last
  · cases stationary
    have clockZero : sideClock first first candidate = 0 := by
      dsimp only [sideClock]
      rewrite [Basic.sub_self, Norm.Basic.normSq_zero, Fraction.Field.div_zero_direct]
      rfl
    have candidateRead : first = candidate := (Segment.line_self first time).symm.trans same
    refine ⟨?_, ?_⟩
    · rewrite [clockZero]
      exact ⟨by decide, by decide⟩
    · rewrite [clockZero]
      exact (line_zero first (first - first)).trans candidateRead
  · have directionNonzero : last - first ≠ 0 := fun zero =>
      stationary (Basic.gaussian_eq_of_sub_eq_zero zero).symm
    have quadranceNonzero := (Norm.Basic.normSq_pos directionNonzero).ne'
    have projection :
        (candidate - first).re * (last - first).re + (candidate - first).im * (last - first).im =
          time * Norm.Basic.normSq (last - first) := by
      rewrite [← same]
      simp only [-eq_self, -iff_self, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
        Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im, Norm.Basic.normSq]
      ring1
    have clockRead : sideClock first last candidate = time :=
      Fraction.Field.mul_right_cancel_of_ne quadranceNonzero
        ((Fraction.Field.div_mul_cancel_of_ne _ _ quadranceNonzero).trans projection)
    exact ⟨⟨unit.1.trans_eq clockRead.symm, clockRead.trans_le unit.2⟩,
      (congrArg (line first (last - first)) clockRead).trans same⟩

/-- Decide an original closed side by its exact computed clock and retain a proof of exclusion on failure. -/
public def locateSide (first last candidate : Canonical) :
    PSum {time : Rational // (0 ≤ time ∧ time ≤ 1) ∧ line first (last - first) time = candidate}
      (¬∃ time : Rational, (0 ≤ time ∧ time ≤ 1) ∧ line first (last - first) time = candidate) :=
  let time := sideClock first last candidate
  if valid : (0 ≤ time ∧ time ≤ 1) ∧ line first (last - first) time = candidate then
    .inl ⟨time, valid⟩
  else .inr (fun member => valid (sideClock_spec first last candidate member))

/-- The original triangle on two repeated initial vertices follows its remaining side with the product clock. -/
private theorem point_repeated (first last : Canonical) (outer inner : Rational) :
    point first first last outer inner = line first (last - first) (outer * inner) := by
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, point, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- Three collinear original vertices have one affine-line reading with its actual composed scalar clock. -/
private theorem point_on_line (first second third : Canonical) (thirdClock outer inner : Rational)
    (thirdRead : line first (second - first) thirdClock = third) :
    point first second third outer inner =
      line first (second - first) (outer * (1 + inner * (thirdClock - 1))) := by
  rewrite [← thirdRead]
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, point, line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1

/-- A unit product remains a unit clock on the same retained directed segment. -/
private theorem product_unit {first last : Rational}
    (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    0 ≤ first * last ∧ first * last ≤ 1 :=
  ⟨Order.Arithmetic.mul_nonneg_direct firstUnit.1 lastUnit.1,
    ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct lastUnit.2 firstUnit.1).trans_eq
      (Fraction.Field.mul_one_direct first)).trans firstUnit.2⟩

/-- Every point of a zero-area triangle lies on one of its three original closed sides.

When its first two vertices differ, their original line supplies the
third vertex's scalar position. Its position below, within or above the
unit interval selects one original side containing the whole triangle.
Repeated first vertices use the product of the two original unit clocks.
-/
private theorem side_of_determinant_zero (first second third candidate : Canonical)
    (zero : determinant first second third = 0) (member : Contains first second third candidate) :
    (∃ time : Rational, (0 ≤ time ∧ time ≤ 1) ∧ line first (second - first) time = candidate) ∨
      (∃ time : Rational, (0 ≤ time ∧ time ≤ 1) ∧ line second (third - second) time = candidate) ∨
        (∃ time : Rational, (0 ≤ time ∧ time ≤ 1) ∧ line first (third - first) time = candidate) := by
  obtain ⟨outer, inner, outerUnit, innerUnit, same⟩ := member
  by_cases stationary : first = second
  · cases stationary
    exact .inr (.inr ⟨outer * inner, product_unit outerUnit innerUnit,
      (point_repeated first third outer inner).symm.trans same⟩)
  · have directionNonzero : second - first ≠ 0 := fun missing =>
      stationary (Basic.gaussian_eq_of_sub_eq_zero missing).symm
    have collinear :
        (second - first).re * (third - first).im - (second - first).im * (third - first).re = 0 := by
      change (second.re - first.re) * (third.im - first.im) -
        (second.im - first.im) * (third.re - first.re) = 0
      exact zero
    obtain ⟨thirdClock, reading⟩ :=
      Segment.parameter_of_determinant_zero first (second - first) (third - first) directionNonzero collinear
    have thirdRead : line first (second - first) thirdClock = third :=
      reading.trans (by ring1)
    let sideClock := 1 + inner * (thirdClock - 1)
    let clock := outer * sideClock
    have candidateRead : line first (second - first) clock = candidate :=
      (point_on_line first second third thirdClock outer inner thirdRead).symm.trans same
    by_cases below : thirdClock ≤ 0
    · have upper : thirdClock ≤ 1 := below.trans (by decide)
      have innerBounds : thirdClock ≤ sideClock ∧ sideClock ≤ 1 :=
        Box.coordinate_between ⟨upper, by decide⟩ ⟨Fraction.Order.Basic.le_refl _, upper⟩ innerUnit
      have bounds : thirdClock ≤ clock ∧ clock ≤ 1 := by
        have retained := Box.coordinate_between ⟨below, by decide⟩ innerBounds outerUnit
        exact ⟨retained.1.trans_eq (by ring1), (show clock = 0 + outer * (sideClock - 0) by ring1).trans_le retained.2⟩
      have inside : min (1 : Rational) thirdClock ≤ clock ∧ clock ≤ max (1 : Rational) thirdClock :=
        ⟨(Fraction.Order.Basic.min_eq_right upper).trans_le bounds.1,
          bounds.2.trans_eq (Fraction.Order.Basic.max_eq_left upper).symm⟩
      let time := ConvexCombination.segmentParameter 1 thirdClock clock
      have unit := ConvexCombination.segmentParameter_bounds 1 thirdClock clock inside
      have parameterRead := ConvexCombination.segmentParameter_interpolates 1 thirdClock clock inside
      have actual : line second (third - second) time = line first (second - first) clock :=
        ((congrArg₂ (fun start finish : Canonical => line start (finish - start) time)
          (line_one first second).symm thirdRead.symm).trans
            (line_between first second 1 thirdClock time)).trans
              (congrArg (line first (second - first)) parameterRead)
      exact .inr (.inl ⟨time, unit, actual.trans candidateRead⟩)
    · have nonnegative : 0 ≤ thirdClock := (Order.Arithmetic.lt_of_not_ge_direct below).le
      by_cases bounded : thirdClock ≤ 1
      · have innerBounds : 0 ≤ sideClock ∧ sideClock ≤ 1 :=
          Box.coordinate_between (by constructor <;> decide) ⟨nonnegative, bounded⟩ innerUnit
        have bounds := product_unit outerUnit innerBounds
        exact .inl ⟨clock, bounds, candidateRead⟩
      · have above : 1 ≤ thirdClock := (Order.Arithmetic.lt_of_not_ge_direct bounded).le
        have innerBounds : 0 ≤ sideClock ∧ sideClock ≤ thirdClock :=
          Box.coordinate_between ⟨by decide, above⟩ ⟨nonnegative, Fraction.Order.Basic.le_refl _⟩ innerUnit
        have bounds : 0 ≤ clock ∧ clock ≤ thirdClock := by
          have retained := Box.coordinate_between ⟨by decide, nonnegative⟩ innerBounds outerUnit
          exact ⟨retained.1.trans_eq (by ring1),
            (show clock = 0 + outer * (sideClock - 0) by ring1).trans_le retained.2⟩
        have inside : min (0 : Rational) thirdClock ≤ clock ∧ clock ≤ max (0 : Rational) thirdClock :=
          ⟨(Fraction.Order.Basic.min_eq_left nonnegative).trans_le bounds.1,
            bounds.2.trans_eq (Fraction.Order.Basic.max_eq_right nonnegative).symm⟩
        let time := ConvexCombination.segmentParameter 0 thirdClock clock
        have unit := ConvexCombination.segmentParameter_bounds 0 thirdClock clock inside
        have parameterRead := ConvexCombination.segmentParameter_interpolates 0 thirdClock clock inside
        have actual : line first (third - first) time = line first (second - first) clock :=
          ((congrArg₂ (fun start finish : Canonical => line start (finish - start) time)
            (line_zero first (second - first)).symm thirdRead.symm).trans
              (line_between first second 0 thirdClock time)).trans
                (congrArg (line first (second - first)) parameterRead)
        exact .inr (.inr ⟨time, unit, actual.trans candidateRead⟩)

/-- Positive-area triangle selection retains the original determinant-normalized parameters or proves invalidity. -/
private def locatePositive (first second third candidate : Canonical)
    (positive : 0 < determinant first second third) :
    PSum {times : Rational × Rational //
      (0 ≤ times.1 ∧ times.1 ≤ 1) ∧ (0 ≤ times.2 ∧ times.2 ≤ 1) ∧
        point first second third times.1 times.2 = candidate}
      (¬Contains first second third candidate) :=
  let firstSide := determinant first second candidate
  let middleSide := determinant second third candidate
  let lastSide := determinant third first candidate
  if readings : 0 ≤ firstSide ∧ 0 ≤ middleSide ∧ 0 ≤ lastSide then
    .inl ⟨parameters (determinant first second third) firstSide lastSide,
      parameters_spec first second third candidate positive readings.1 readings.2.1 readings.2.2⟩
  else .inr (fun member => readings (determinants_nonnegative first second third candidate positive.le member))

/-- Zero-area triangle selection checks each original closed side with its exact normalized projection clock. -/
private def locateDegenerate (first second third candidate : Canonical)
    (zero : determinant first second third = 0) :
    PSum {times : Rational × Rational //
      (0 ≤ times.1 ∧ times.1 ≤ 1) ∧ (0 ≤ times.2 ∧ times.2 ≤ 1) ∧
        point first second third times.1 times.2 = candidate}
      (¬Contains first second third candidate) :=
  match locateSide first second candidate with
  | .inl selected => .inl ⟨(selected.val, 0), selected.property.1,
      (show (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 by decide),
      (congrArg (fun endpoint : Canonical => line first (endpoint - first) selected.val)
        (line_zero second (third - second))).trans selected.property.2⟩
  | .inr noFirst =>
      match locateSide second third candidate with
      | .inl selected => .inl ⟨(1, selected.val),
          (show (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 by decide), selected.property.1,
          (point_one first second third selected.val).trans selected.property.2⟩
      | .inr noMiddle =>
          match locateSide first third candidate with
          | .inl selected => .inl ⟨(selected.val, 1), selected.property.1,
              (show (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 by decide),
              (point_last first second third selected.val).trans selected.property.2⟩
          | .inr noLast => .inr (fun member =>
              match side_of_determinant_zero first second third candidate zero member with
              | .inl side => noFirst side
              | .inr (.inl side) => noMiddle side
              | .inr (.inr side) => noLast side)

/-- Swapping the last two original vertices negates their same signed area. -/
private theorem determinant_swap_last (first second third : Canonical) :
    determinant first third second = -determinant first second third := by
  unfold determinant
  ring1

/-- Select two exact unit clocks of the original closed rational triangle, or prove that the point lies outside it.

Both nonzero orientations use the original determinant-normalized
parameters; reversing the orientation reflects only the inner clock.
A degenerate triangle checks its three original sides, including repeated
vertices and stationary sides, with exact finite rational arithmetic.
The result needs no supplied containment or nondegeneracy certificate.
-/
public def locate (first second third candidate : Canonical) :
    PSum {times : Rational × Rational //
      (0 ≤ times.1 ∧ times.1 ≤ 1) ∧ (0 ≤ times.2 ∧ times.2 ≤ 1) ∧
        point first second third times.1 times.2 = candidate}
      (¬Contains first second third candidate) :=
  if positive : 0 < determinant first second third then locatePositive first second third candidate positive
  else if negative : determinant first second third < 0 then
    have reversePositive : 0 < determinant first third second :=
      (Order.Arithmetic.sub_pos_direct negative).trans_eq
        ((show 0 - determinant first second third = -determinant first second third by ring1).trans
          (determinant_swap_last first second third).symm)
    match locatePositive first third second candidate reversePositive with
    | .inl selected =>
        let outer := selected.val.1
        let inner := selected.val.2
        have complement : 0 ≤ 1 - inner ∧ 1 - inner ≤ 1 :=
          ⟨Order.Arithmetic.sub_nonneg_direct selected.property.2.1.2,
            (Order.Arithmetic.sub_le_sub_left_direct selected.property.2.1.1 1).trans_eq (by ring1)⟩
        .inl ⟨(outer, 1 - inner), selected.property.1, complement,
          (congrArg (fun endpoint : Canonical => line first (endpoint - first) outer)
            (Segment.line_reverse third second inner)).trans selected.property.2.2⟩
    | .inr outside => .inr (fun member => outside ((contains_reverse_iff first second third candidate).mpr member))
  else
    have zero : determinant first second third = 0 :=
      Fraction.Order.Basic.le_antisymm _ _
        (Order.Arithmetic.le_of_not_gt_direct positive)
        (Order.Arithmetic.le_of_not_gt_direct negative)
    locateDegenerate first second third candidate zero

end Purelib.Geometry.Rational.Affine.Triangle
