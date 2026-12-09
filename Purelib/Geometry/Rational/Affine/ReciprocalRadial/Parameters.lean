module

public import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Exact parameter selection for reciprocal radial maps

Multiplication by a nonzero candidate turns the original source chord
into a rational segment meeting the positive real unit interval. A
transverse imaginary coordinate determines its unique source clock.
A real segment avoiding zero has an eligible original endpoint whenever
it has any positive unit meeting. These finite calculations select exact
original clocks or prove exclusion from the entire closed radial map.
-/

namespace Purelib.Geometry.Rational.Affine.ReciprocalRadial

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval
open Purelib.Geometry.Rational

/-- The original affine source has its scalar affine real-coordinate reading. -/
private theorem source_re (first last : Canonical) (time : Rational) :
    (source first last time).re = first.re + time * (last.re - first.re) := (rfl)

/-- The original affine source has its scalar affine imaginary-coordinate reading. -/
private theorem source_im (first last : Canonical) (time : Rational) :
    (source first last time).im = first.im + time * (last.im - first.im) := (rfl)

/-- Multiplication by the supplied candidate preserves the entire original affine source. -/
private theorem source_mul (first last candidate : Canonical) (time : Rational) :
    source (first * candidate) (last * candidate) time = source first last time * candidate :=
  (source_eq_line (first * candidate) (last * candidate) time).trans
    ((Segment.line_mul_right first last candidate time).trans
      (congrArg (· * candidate) (source_eq_line first last time).symm))

/-- Multiplying a reciprocal radial reading by its same nonzero source recovers its actual real radial scalar. -/
private theorem point_mul_source (first last : Canonical) (radial time : Rational)
    (apart : source first last time ≠ 0) :
    point first last ⟨radial, time⟩ * source first last time = scale radial 1 :=
  (Scale.scale_mul_product radial (source first last time)⁻¹ (source first last time)).symm.trans
    (congrArg (scale radial) (Basic.Canonical.inv_mul_cancel (source first last time) apart))

/-- An actual reciprocal radial hit reads its original radial scalar on the candidate-normalized source segment. -/
private theorem normalized_of_point (first last candidate : Canonical) (radial time : Rational)
    (apart : source first last time ≠ 0) (reading : point first last ⟨radial, time⟩ = candidate) :
    source (first * candidate) (last * candidate) time = scale radial 1 :=
  (source_mul first last candidate time).trans
    ((Basic.mul_comm (source first last time) candidate).trans
      ((congrArg (· * source first last time) reading.symm).trans
        (point_mul_source first last radial time apart)))

/-- A real radial scalar on the normalized original source recovers its actual reciprocal radial reading. -/
private theorem point_of_normalized (first last candidate : Canonical) (radial time : Rational)
    (apart : source first last time ≠ 0)
    (reading : source (first * candidate) (last * candidate) time = scale radial 1) :
    point first last ⟨radial, time⟩ = candidate :=
  Field.mul_right_cancel_of_ne apart
    ((point_mul_source first last radial time apart).trans
      (reading.symm.trans ((source_mul first last candidate time).trans
        (Basic.mul_comm (source first last time) candidate))))

/-- The real coordinate of a scaled Gaussian one is the original radial scalar. -/
private theorem scaled_one_re (radial : Rational) : (scale radial (1 : Canonical)).re = radial :=
  Fraction.Field.mul_one_direct radial

/-- The imaginary coordinate of a scaled Gaussian one is zero. -/
private theorem scaled_one_im (radial : Rational) : (scale radial (1 : Canonical)).im = 0 :=
  Fraction.Field.mul_zero_direct radial

/-- Radial zero maps to true zero on every original source, including a zero source. -/
private theorem point_zero_radial (first last : Canonical) (time : Rational) :
    point first last ⟨0, time⟩ = 0 := by
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, point, Scale.scale_re, Scale.scale_im,
      Basic.zero_re, Basic.zero_im, Fraction.Field.zero_mul_direct] <;> rfl

/-- A nonzero candidate can only be read at a strictly positive original unit radial clock. -/
private theorem radial_pos (first last candidate clock : Canonical) (nonzero : candidate ≠ 0)
    (unit : 0 ≤ clock.re ∧ clock.re ≤ 1) (reading : point first last clock = candidate) :
    0 < clock.re := by
  have radialNonzero : clock.re ≠ 0 := by
    intro zero
    have vanished : point first last clock = 0 :=
      (congrArg (fun radial : Rational => point first last ⟨radial, clock.im⟩) zero).trans
        (point_zero_radial first last clock.im)
    exact nonzero (reading.symm.trans vanished)
  exact ⟨unit.1, fun reverse => radialNonzero (Fraction.Order.Basic.le_antisymm _ _ reverse unit.1)⟩

/-- Candidate normalization preserves apartness of the complete original unit source segment. -/
private theorem normalized_apart (first last candidate : Canonical) (nonzero : candidate ≠ 0)
    (apart : ∀ time : Rational, (0 ≤ time ∧ time ≤ 1) → source first last time ≠ 0)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    source (first * candidate) (last * candidate) time ≠ 0 := by
  intro vanished
  apply apart time unit
  exact Field.mul_right_cancel_of_ne nonzero
    (((source_mul first last candidate time).symm.trans vanished).trans (Basic.zero_mul candidate).symm)

/-- The unique imaginary-axis crossing clock and its real source reading use the same normalized endpoints. -/
private def crossingClock (first last : Canonical) : Canonical :=
  let time := -first.im / (last.im - first.im)
  ⟨(source first last time).re, time⟩

/-- Every actual hit on a transverse normalized source has the computed crossing clock and original radial reading. -/
private theorem crossingClock_eq (first last candidate clock : Canonical)
    (apart : source first last clock.im ≠ 0)
    (transverse : (last * candidate).im - (first * candidate).im ≠ 0)
    (reading : point first last clock = candidate) :
    crossingClock (first * candidate) (last * candidate) = clock := by
  let a := first * candidate
  let b := last * candidate
  have normalized := normalized_of_point first last candidate clock.re clock.im apart reading
  have imaginary : a.im + clock.im * (b.im - a.im) = 0 :=
    (source_im a b clock.im).symm.trans ((congrArg Basic.Canonical.im normalized).trans (scaled_one_im clock.re))
  have product : clock.im * (b.im - a.im) = -a.im := by
    calc
      _ = (a.im + clock.im * (b.im - a.im)) - a.im := by ring1
      _ = -a.im := by rewrite [imaginary]; ring1
  have clockRead : -a.im / (b.im - a.im) = clock.im :=
    Fraction.Field.mul_right_cancel_of_ne transverse
      ((Fraction.Field.div_mul_cancel_of_ne (-a.im) (b.im - a.im) transverse).trans product.symm)
  apply Basic.ext
  · exact (congrArg (fun time : Rational => (source a b time).re) clockRead).trans
      ((congrArg Basic.Canonical.re normalized).trans (scaled_one_re clock.re))
  · exact clockRead

/-- A real source segment avoiding zero has a positive minimum endpoint
whenever an original unit reading is positive. -/
private theorem minimum_positive (first last : Canonical)
    (firstReal : first.im = 0) (lastReal : last.im = 0)
    (apart : ∀ time : Rational, (0 ≤ time ∧ time ≤ 1) → source first last time ≠ 0)
    {time radial : Rational} (unit : 0 ≤ time ∧ time ≤ 1)
    (positive : 0 < radial) (reading : (source first last time).re = radial) :
    0 < min first.re last.re := by
  have bounds := Box.coordinate_between
    ⟨Fraction.Order.Basic.min_le_left first.re last.re, Fraction.Order.Basic.le_max_left first.re last.re⟩
    ⟨Fraction.Order.Basic.min_le_right first.re last.re, Fraction.Order.Basic.le_max_right first.re last.re⟩ unit
  have upper : radial ≤ max first.re last.re := ((source_re first last time).symm.trans reading).symm.trans_le bounds.2
  have noNonpositive : ¬min first.re last.re ≤ 0 := by
    intro below
    have zeroInside : min first.re last.re ≤ 0 ∧ 0 ≤ max first.re last.re :=
      ⟨below, positive.le.trans upper⟩
    let zeroTime := ConvexCombination.segmentParameter first.re last.re 0
    have zeroUnit := ConvexCombination.segmentParameter_bounds first.re last.re 0 zeroInside
    have zeroRead := ConvexCombination.segmentParameter_interpolates first.re last.re 0 zeroInside
    have vanished : source first last zeroTime = 0 := by
      apply Basic.ext
      · exact (source_re first last zeroTime).trans zeroRead
      · have read := source_im first last zeroTime
        rewrite [firstReal, lastReal] at read
        exact read.trans (by rewrite [Basic.zero_im]; ring1)
    exact apart zeroTime zeroUnit vanished
  exact Fraction.Order.Arithmetic.lt_of_not_ge_direct noNonpositive

/-- A real normalized source with a positive unit reading has an eligible original endpoint.

The source's all-unit apartness excludes a zero crossing. Its smaller
real endpoint is therefore positive and no larger than the supplied
unit radial reading. No interior rational search is required.
-/
private theorem endpoint_of_real_source (first last : Canonical)
    (firstReal : first.im = 0) (lastReal : last.im = 0)
    (apart : ∀ time : Rational, (0 ≤ time ∧ time ≤ 1) → source first last time ≠ 0)
    {time radial : Rational} (unit : 0 ≤ time ∧ time ≤ 1)
    (positive : 0 < radial) (bounded : radial ≤ 1) (reading : (source first last time).re = radial) :
    (0 < first.re ∧ first.re ≤ 1) ∨ (0 < last.re ∧ last.re ≤ 1) := by
  have minimumPositive := minimum_positive first last firstReal lastReal apart unit positive reading
  have bounds := Box.coordinate_between
    ⟨Fraction.Order.Basic.min_le_left first.re last.re, Fraction.Order.Basic.le_max_left first.re last.re⟩
    ⟨Fraction.Order.Basic.min_le_right first.re last.re, Fraction.Order.Basic.le_max_right first.re last.re⟩ unit
  have lower : min first.re last.re ≤ radial :=
    bounds.1.trans_eq ((source_re first last time).symm.trans reading)
  by_cases ordered : first.re ≤ last.re
  · have selected := Fraction.Order.Basic.min_eq_left ordered
    exact .inl ⟨minimumPositive.trans_eq selected, (selected.symm.trans_le lower).trans bounded⟩
  · have selected := Fraction.Order.Basic.min_eq_right (Fraction.Order.Arithmetic.lt_of_not_ge_direct ordered).le
    exact .inr ⟨minimumPositive.trans_eq selected, (selected.symm.trans_le lower).trans bounded⟩

/-- Every actual hit on a parallel normalized source is detected at one original endpoint.

A nonzero imaginary offset excludes the hit directly. A zero offset
makes the whole normalized source real. Original source apartness then
forces a positive unit radial reading to have an eligible endpoint.
-/
private theorem parallel_complete (first last candidate clock : Canonical) (nonzero : candidate ≠ 0)
    (apart : ∀ time : Rational, (0 ≤ time ∧ time ≤ 1) → source first last time ≠ 0)
    (parallel : (last * candidate).im - (first * candidate).im = 0)
    (valid : (0 ≤ clock.re ∧ clock.re ≤ 1) ∧ (0 ≤ clock.im ∧ clock.im ≤ 1) ∧
      point first last clock = candidate) :
    (((0 ≤ (first * candidate).re ∧ (first * candidate).re ≤ 1) ∧
      (0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)) ∧
      point first last ⟨(first * candidate).re, 0⟩ = candidate) ∨
    (((0 ≤ (last * candidate).re ∧ (last * candidate).re ≤ 1) ∧
      (0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1)) ∧
      point first last ⟨(last * candidate).re, 1⟩ = candidate) := by
  let a := first * candidate
  let b := last * candidate
  have imaginarySame : b.im = a.im := by
    calc
      b.im = (b.im - a.im) + a.im := by ring1
      _ = a.im := by rewrite [parallel]; ring1
  have normalized := normalized_of_point first last candidate clock.re clock.im
    (apart clock.im valid.2.1) valid.2.2
  have firstReal : a.im = 0 :=
    ((Segment.line_im_of_eq a b imaginarySame.symm clock.im).symm.trans
      ((congrArg Basic.Canonical.im (source_eq_line a b clock.im)).symm.trans
        ((congrArg Basic.Canonical.im normalized).trans (scaled_one_im clock.re))))
  have lastReal : b.im = 0 := imaginarySame.trans firstReal
  have realRead : (source a b clock.im).re = clock.re :=
    (congrArg Basic.Canonical.re normalized).trans (scaled_one_re clock.re)
  have endpoint := endpoint_of_real_source a b firstReal lastReal
    (normalized_apart first last candidate nonzero apart) valid.2.1
      (radial_pos first last candidate clock nonzero valid.1 valid.2.2) valid.1.2 realRead
  cases endpoint with
  | inl firstUnit =>
      have sourceRead : source a b 0 = scale a.re 1 := by
        refine ((source_eq_line a b 0).trans (line_zero a (b - a))).trans ?_
        apply Basic.ext
        · exact (scaled_one_re a.re).symm
        · exact firstReal.trans (scaled_one_im a.re).symm
      exact .inl ⟨⟨⟨firstUnit.1.le, firstUnit.2⟩, by constructor <;> decide⟩,
        point_of_normalized first last candidate a.re 0 (apart 0 (by constructor <;> decide)) sourceRead⟩
  | inr lastUnit =>
      have sourceRead : source a b 1 = scale b.re 1 := by
        refine ((source_eq_line a b 1).trans (line_one a b)).trans ?_
        apply Basic.ext
        · exact (scaled_one_re b.re).symm
        · exact lastReal.trans (scaled_one_im b.re).symm
      exact .inr ⟨⟨⟨lastUnit.1.le, lastUnit.2⟩, by constructor <;> decide⟩,
        point_of_normalized first last candidate b.re 1 (apart 1 (by constructor <;> decide)) sourceRead⟩

/-- Select exact original unit clocks of a reciprocal radial map, or prove
exclusion from its whole closed image.

The original affine source must avoid zero at every unit source clock.
Zero candidates use radial zero. Nonzero candidates normalize the same
source by multiplication. A transverse imaginary coordinate determines
one exact crossing; a parallel real segment needs only its two original
endpoints. Every selected candidate is validated against the actual point
map, and failure excludes every pair of unit clocks constructively.
-/
public def locate (first last candidate : Canonical)
    (apart : ∀ time : Rational, (0 ≤ time ∧ time ≤ 1) → source first last time ≠ 0) :
    PSum {clock : Canonical //
      (0 ≤ clock.re ∧ clock.re ≤ 1) ∧ (0 ≤ clock.im ∧ clock.im ≤ 1) ∧ point first last clock = candidate}
      (¬∃ clock : Canonical,
        (0 ≤ clock.re ∧ clock.re ≤ 1) ∧ (0 ≤ clock.im ∧ clock.im ≤ 1) ∧ point first last clock = candidate) :=
  if zero : candidate = 0 then
    .inl ⟨0, by constructor <;> decide, by constructor <;> decide,
      (point_zero_radial first last 0).trans zero.symm⟩
  else
    let a := first * candidate
    let b := last * candidate
    if parallel : b.im - a.im = 0 then
      if atFirst : (0 ≤ a.re ∧ a.re ≤ 1) ∧ (0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1) ∧
          point first last ⟨a.re, 0⟩ = candidate then
        .inl ⟨⟨a.re, 0⟩, atFirst⟩
      else if atLast : (0 ≤ b.re ∧ b.re ≤ 1) ∧ (0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1) ∧
          point first last ⟨b.re, 1⟩ = candidate then
        .inl ⟨⟨b.re, 1⟩, atLast⟩
      else .inr (fun ⟨clock, valid⟩ =>
        match parallel_complete first last candidate clock zero apart parallel valid with
        | .inl selected => atFirst ⟨selected.1.1, selected.1.2, selected.2⟩
        | .inr selected => atLast ⟨selected.1.1, selected.1.2, selected.2⟩)
    else
      let clock := crossingClock a b
      if valid : (0 ≤ clock.re ∧ clock.re ≤ 1) ∧ (0 ≤ clock.im ∧ clock.im ≤ 1) ∧
          point first last clock = candidate then
        .inl ⟨clock, valid⟩
      else .inr (fun ⟨original, originalValid⟩ =>
        let same := crossingClock_eq first last candidate original (apart original.im originalValid.2.1)
          parallel originalValid.2.2
        valid (Eq.mpr (congrArg (fun selected : Canonical =>
          (0 ≤ selected.re ∧ selected.re ≤ 1) ∧ (0 ≤ selected.im ∧ selected.im ≤ 1) ∧
            point first last selected = candidate) same) originalValid))

end Purelib.Geometry.Rational.Affine.ReciprocalRadial
