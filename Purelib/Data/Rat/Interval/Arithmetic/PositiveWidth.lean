module

public import Purelib.Data.Rat.Interval.Arithmetic.Positive
public import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Data.Rat.Interval.Arithmetic.Reciprocal
-- The proof reads the exact reciprocal endpoints and the original positive quotient product.
import Purelib.Data.Rat.Interval.Arithmetic.Reciprocal
import Purelib.Data.Rat.Interval.Arithmetic.Positive
import Purelib.Tactic.Ring

/-! # Magnitude and variation under a positive interval denominator floor -/

namespace Purelib.Data.Rat.Interval.Arithmetic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Taking an interval difference adds the two retained widths. -/
public theorem sub_width (left right : Bounds) :
    (sub left right).width = left.width + right.width := by
  dsimp only [sub, Bounds.width]
  ring1

/-- Taking an interval difference is bounded by the two retained magnitudes. -/
public theorem sub_magnitude_le (left right : Bounds) :
    (sub left right).magnitude ≤ left.magnitude + right.magnitude := by
  change max (-(left.lower - right.upper)) (left.upper - right.lower) ≤ _
  apply Basic.max_le
  · calc
      _ = -left.lower + right.upper := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct (Basic.le_max_left _ _) (Basic.le_max_right _ _)
  · calc
      _ = left.upper + -right.lower := by ring1
      _ ≤ _ := Arithmetic.add_le_add_direct (Basic.le_max_right _ _) (Basic.le_max_left _ _)

/-- A common lower floor can only decrease the original interval's width. -/
public theorem floorAt_width_le (raw : Bounds) (floor : Rational) : (floorAt raw floor).width ≤ raw.width := by
  change max floor raw.upper - max floor raw.lower ≤ raw.upper - raw.lower
  by_cases below : floor ≤ raw.lower
  · rw [Basic.max_eq_right below, Basic.max_eq_right (below.trans raw.valid)]
  · have above : raw.lower ≤ floor := Arithmetic.le_of_not_gt_direct (fun strict => below strict.le)
    rw [Basic.max_eq_left above]
    by_cases inside : floor ≤ raw.upper
    · rw [Basic.max_eq_right inside]
      exact Arithmetic.sub_le_sub_left_direct above _
    · have upper : raw.upper ≤ floor := Arithmetic.le_of_not_gt_direct (fun strict => inside strict.le)
      rw [Basic.max_eq_left upper, show floor - floor = 0 by ring1]
      exact raw.width_nonneg

/-- Flooring introduces at most the positive magnitude of the common supplied floor. -/
public theorem floorAt_magnitude_le (raw : Bounds) (floor : Rational) :
    (floorAt raw floor).magnitude ≤ max raw.magnitude floor := by
  change max (-(max floor raw.lower)) (max floor raw.upper) ≤ max raw.magnitude floor
  apply Basic.max_le
  · exact (Arithmetic.neg_le_neg_direct (Basic.le_max_right floor raw.lower)).trans
      ((Basic.le_max_left _ _).trans (Basic.le_max_left _ _))
  · exact Basic.max_le (Basic.le_max_right _ _) ((Basic.le_max_right _ _).trans (Basic.le_max_left _ _))

/-- The reciprocal interval keeps magnitude at most the inverse of the original positive floor. -/
public theorem reciprocal_magnitude_le (input : Bounds) {floor : Rational} (positive : 0 < floor)
    (supported : floor ≤ input.lower) :
    (reciprocal input (positive.trans_le supported)).magnitude ≤ floor⁻¹ := by
  let lower := positive.trans_le supported
  let upper := lower.trans_le input.valid
  change max (-(input.upper⁻¹)) (input.lower⁻¹) ≤ _
  apply Basic.max_le
  · have sign := Arithmetic.neg_le_neg_direct (Field.inv_pos_direct upper).le
    exact (sign.trans_eq (by decide +kernel : -(0 : Rational) = 0)).trans (Field.inv_pos_direct positive).le
  · exact Field.inv_le_inv_of_pos_direct positive supported

/-- The actual positive reciprocal width is bounded by the original width times the squared inverse floor. -/
public theorem reciprocal_width_le (input : Bounds) {floor : Rational} (positive : 0 < floor)
    (supported : floor ≤ input.lower) :
    (reciprocal input (positive.trans_le supported)).width ≤ floor⁻¹ ^ 2 * input.width := by
  have lower := positive.trans_le supported
  have upper := lower.trans_le input.valid
  have exactWidth : input.lower⁻¹ - input.upper⁻¹ = input.width * (input.lower⁻¹ * input.upper⁻¹) := by
    have difference := Fraction.Field.div_sub_div_direct 1 input.lower 1 input.upper lower.ne' upper.ne'
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct, one_mul, one_mul] at difference
    dsimp only [Bounds.width]
    exact difference.trans (by ring1)
  change input.lower⁻¹ - input.upper⁻¹ ≤ _
  rw [exactWidth]
  have squared : input.lower⁻¹ * input.upper⁻¹ ≤ floor⁻¹ ^ 2 := by
    rw [pow_two]
    exact Arithmetic.mul_le_mul_direct (Field.inv_le_inv_of_pos_direct positive supported)
      (Field.inv_le_inv_of_pos_direct positive (supported.trans input.valid))
      (Field.inv_pos_direct upper).le (Field.inv_pos_direct positive).le
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct squared input.width_nonneg).trans_eq (by ring1)

/-- A positive quotient uses the retained numerator magnitude and the variance of its same denominator. -/
public theorem dividePositive_width_le (numerator denominator : Bounds) {floor : Rational} (positive : 0 < floor)
    (supported : floor ≤ denominator.lower) :
    (dividePositive numerator denominator (positive.trans_le supported)).width ≤
      numerator.magnitude * (floor⁻¹ ^ 2 * denominator.width) + floor⁻¹ * numerator.width := by
  let inverse := reciprocal denominator (positive.trans_le supported)
  change (mul numerator inverse).width ≤ _
  exact (mul_width_le numerator inverse).trans (Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (reciprocal_width_le denominator positive supported)
      numerator.magnitude_nonneg)
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (reciprocal_magnitude_le denominator positive supported)
      numerator.width_nonneg))

/-- A positive quotient magnitude uses only the numerator magnitude and the retained inverse floor. -/
public theorem dividePositive_magnitude_le (numerator denominator : Bounds) {floor : Rational} (positive : 0 < floor)
    (supported : floor ≤ denominator.lower) :
    (dividePositive numerator denominator (positive.trans_le supported)).magnitude ≤ numerator.magnitude * floor⁻¹ := by
  let inverse := reciprocal denominator (positive.trans_le supported)
  change (mul numerator inverse).magnitude ≤ _
  exact (mul_magnitude_le numerator inverse).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (reciprocal_magnitude_le denominator positive supported) numerator.magnitude_nonneg)

end Purelib.Data.Rat.Interval.Arithmetic
