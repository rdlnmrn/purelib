module

public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Positive harmonic interpolation of radial distances -/

namespace Purelib.Data.Rat.Interval.Harmonic

open Fraction (Rational)
open Fraction.Order

/-- Interpolate positive radii on rays whose far endpoints vary affinely. -/
@[expose] public def between (first last fraction : Rational) : Rational :=
  ((1 - fraction) * first⁻¹ + fraction * last⁻¹)⁻¹

/-- The reciprocal interpolant's displayed denominator is positive throughout the unit interval. -/
private theorem denominator_positive {first last fraction : Rational} (start : 0 < first) (finish : 0 < last)
    (within : 0 ≤ fraction ∧ fraction ≤ 1) :
    0 < (1 - fraction) * first⁻¹ + fraction * last⁻¹ := by
  have low := Field.inv_pos_direct start
  have high := Field.inv_pos_direct finish
  have complement := Arithmetic.sub_nonneg_direct within.2
  by_cases positive : 0 < fraction
  · have a := Arithmetic.mul_nonneg_direct complement low.le
    have b := Arithmetic.mul_pos_direct positive high
    have shifted : fraction * last⁻¹ = 0 + fraction * last⁻¹ := by ring1
    exact b.trans_le (shifted.trans_le (Arithmetic.add_le_add_direct a le_rfl))
  · have stationary : fraction = 0 :=
      Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct positive) within.1
    rw [stationary]
    have same : (1 - (0 : Rational)) * first⁻¹ + 0 * last⁻¹ = first⁻¹ := by ring1
    exact same.symm ▸ low

/-- Harmonic interpolation preserves positivity. -/
public theorem positive {first last fraction : Rational} (start : 0 < first) (finish : 0 < last)
    (within : 0 ≤ fraction ∧ fraction ≤ 1) : 0 < between first last fraction :=
  Field.inv_pos_direct (denominator_positive start finish within)

/-- A positive number is recovered by taking its reciprocal twice. -/
private theorem inv_inv_positive {value : Rational} (nonzero : 0 < value) : (value⁻¹)⁻¹ = value := by
  have inverse := Field.inv_pos_direct nonzero
  exact Fraction.Field.mul_right_cancel_of_ne inverse.ne'
    ((Fraction.Field.inv_mul_cancel _ inverse.ne').trans (Fraction.Field.mul_inv_cancel _ nonzero.ne').symm)

/-- Reciprocals reverse strict comparison between positive rationals. -/
private theorem inv_strict {first last : Rational} (positive : 0 < first) (ordered : first < last) :
    last⁻¹ < first⁻¹ := by
  have final := positive.trans ordered
  refine ⟨Field.inv_le_inv_of_pos_direct positive ordered.le, ?_⟩
  intro against
  have same := Basic.le_antisymm _ _ (Field.inv_le_inv_of_pos_direct positive ordered.le) against
  have reversed := congrArg (fun x : Rational => x⁻¹) same
  rw [inv_inv_positive final, inv_inv_positive positive] at reversed
  exact ordered.2 reversed.le

/-- With the same angular fraction, moving both anchor radii outwards moves the radial intersection outwards. -/
public theorem strict {a b c d fraction : Rational} (ap : 0 < a) (bp : 0 < b) (ac : a < c) (bd : b < d)
    (within : 0 ≤ fraction ∧ fraction ≤ 1) :
    between a b fraction < between c d fraction := by
  have ar := inv_strict ap ac
  have br := inv_strict bp bd
  have complement := Arithmetic.sub_nonneg_direct within.2
  have denominators : (1 - fraction) * c⁻¹ + fraction * d⁻¹ <
      (1 - fraction) * a⁻¹ + fraction * b⁻¹ := by
    by_cases positive : 0 < fraction
    · have early : (1 - fraction) * c⁻¹ ≤ (1 - fraction) * a⁻¹ :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct ar.le complement
      have late : fraction * d⁻¹ < fraction * b⁻¹ := Arithmetic.mul_lt_mul_of_pos_left_direct positive br
      exact (Arithmetic.add_le_add_right_direct early (fraction * d⁻¹)).trans_lt
        (Arithmetic.add_lt_add_left_direct late ((1 - fraction) * a⁻¹))
    · have stationary : fraction = 0 :=
        Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct positive) within.1
      rw [stationary]
      exact (show (1 - (0 : Rational)) * c⁻¹ + 0 * d⁻¹ = c⁻¹ by ring1).trans_lt
        (ar.trans_eq (show a⁻¹ = (1 - (0 : Rational)) * a⁻¹ + 0 * b⁻¹ by ring1))
  exact inv_strict (denominator_positive (ap.trans ac) (bp.trans bd) within) denominators

/-- The two ends of the angular interval read the original two anchor radii. -/
public theorem endpoints {first last : Rational} (start : 0 < first) (finish : 0 < last) :
    between first last 0 = first ∧ between first last 1 = last := by
  constructor
  · unfold between
    rw [show (1 - (0 : Rational)) * first⁻¹ + 0 * last⁻¹ = first⁻¹ by ring1]
    exact inv_inv_positive start
  · unfold between
    rw [show (1 - (1 : Rational)) * first⁻¹ + 1 * last⁻¹ = last⁻¹ by ring1]
    exact inv_inv_positive finish

/-- A pair of equal anchor radii stays constant across the entire angular interval. -/
public theorem stationary {radius : Rational} (positive : 0 < radius) (fraction : Rational) :
    between radius radius fraction = radius := by
  unfold between
  rw [show (1 - fraction) * radius⁻¹ + fraction * radius⁻¹ = radius⁻¹ by ring1]
  exact inv_inv_positive positive

/-- The source diagonal radius of a chord joining the two perpendicular positive coordinate rays. -/
@[expose] public def diagonal (x y : Rational) : Rational := (x⁻¹ + y⁻¹)⁻¹

/-- The diagonal radius is strictly between the corner and both positive chord endpoints. -/
public theorem diagonal_inside {x y : Rational} (positiveX : 0 < x) (positiveY : 0 < y) :
    0 < diagonal x y ∧ diagonal x y < x ∧ diagonal x y < y := by
  have xInv := Field.inv_pos_direct positiveX
  have yInv := Field.inv_pos_direct positiveY
  have sum : 0 < x⁻¹ + y⁻¹ :=
    ((show (0 : Rational) = 0 + 0 by ring1).trans_lt (Arithmetic.add_lt_add_direct xInv yInv))
  have xOrder : x⁻¹ < x⁻¹ + y⁻¹ :=
    (show x⁻¹ = x⁻¹ + 0 by ring1).trans_lt (Arithmetic.add_lt_add_left_direct yInv _)
  have yOrder : y⁻¹ < x⁻¹ + y⁻¹ :=
    (show y⁻¹ = 0 + y⁻¹ by ring1).trans_lt (Arithmetic.add_lt_add_right_direct xInv _)
  exact ⟨Field.inv_pos_direct sum,
    (inv_strict xInv xOrder).trans_eq (inv_inv_positive positiveX),
    (inv_strict yInv yOrder).trans_eq (inv_inv_positive positiveY)⟩

/-- A sector radius using the source chord diagonal lies on the unchanged two-axis source chord. -/
public theorem chord_equation {axis other fraction : Rational} (first : 0 < axis) (last : 0 < other)
    (within : 0 ≤ fraction ∧ fraction ≤ 1) :
    let r := between axis (diagonal axis other) fraction
    r * axis⁻¹ + (fraction * r) * other⁻¹ = 1 := by
  let r := between axis (diagonal axis other) fraction
  have d := (diagonal_inside first last).1
  have denom := denominator_positive first d within
  have sumPositive : 0 < axis⁻¹ + other⁻¹ :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_direct (Field.inv_pos_direct first) (Field.inv_pos_direct last))
  have inverse : (diagonal axis other)⁻¹ = axis⁻¹ + other⁻¹ := inv_inv_positive sumPositive
  have unit : r * ((1 - fraction) * axis⁻¹ + fraction * (diagonal axis other)⁻¹) = 1 :=
    Fraction.Field.inv_mul_cancel _ denom.ne'
  rw [inverse] at unit
  calc
    _ = r * ((1 - fraction) * axis⁻¹ + fraction * (axis⁻¹ + other⁻¹)) := by ring1
    _ = 1 := unit

/-- A radial interpolation point lies on the exact segment between the two original radial anchors.

Its coefficients are the two nonnegative barycentric fractions of that
segment. The radial fraction is always the original angular coordinate,
and the endpoint weights are computed using the actual anchor radii.
-/
public theorem affine_weights {first last fraction : Rational} (start : 0 < first) (finish : 0 < last)
    (within : 0 ≤ fraction ∧ fraction ≤ 1) :
    let r := between first last fraction
    let a := (1 - fraction) * r * first⁻¹
    let b := fraction * r * last⁻¹
    (0 ≤ a ∧ 0 ≤ b ∧ a + b = 1) ∧ a * first + b * last = r ∧ b * last = fraction * r := by
  let r := between first last fraction
  let a := (1 - fraction) * r * first⁻¹
  let b := fraction * r * last⁻¹
  have radius := positive start finish within
  have denominator := denominator_positive start finish within
  have firstTerm : a * first = (1 - fraction) * r := by
    unfold a
    rw [show (1 - fraction) * r * first⁻¹ * first = (1 - fraction) * r * (first⁻¹ * first) by ring1,
      Fraction.Field.inv_mul_cancel _ start.ne', Fraction.Field.mul_one_direct]
  have lastTerm : b * last = fraction * r := by
    unfold b
    rw [show fraction * r * last⁻¹ * last = fraction * r * (last⁻¹ * last) by ring1,
      Fraction.Field.inv_mul_cancel _ finish.ne', Fraction.Field.mul_one_direct]
  refine ⟨⟨Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct within.2)
      radius.le) (Field.inv_pos_direct start).le, Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct within.1 radius.le) (Field.inv_pos_direct finish).le, ?_⟩, ?_, lastTerm⟩
  · calc
      a + b = r * ((1 - fraction) * first⁻¹ + fraction * last⁻¹) := by unfold a b; ring1
      _ = 1 := Fraction.Field.inv_mul_cancel _ denominator.ne'
  · rw [firstTerm, lastTerm]
    ring1

end Purelib.Data.Rat.Interval.Harmonic
