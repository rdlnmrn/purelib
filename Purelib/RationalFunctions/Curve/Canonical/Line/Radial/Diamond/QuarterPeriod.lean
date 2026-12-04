module

public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Rational kernel of the positive diamond quarter turn -/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs

/-- The weighted squared norm on the affine segment from the first axis to the next. -/
@[expose] def norm (parameter time : Rational) : Rational :=
  (1 - time) ^ 2 + parameter * time ^ 2

/-- The turning coefficient of the positive quarter's affine segment. -/
@[expose] def kernel (parameter time : Rational) : Rational := (norm parameter time)⁻¹

/-- The partial of the rational turning coefficient in its quadratic parameter. -/
@[expose] def parameterDerivative (parameter time : Rational) : Rational :=
  -(time ^ 2) * kernel parameter time ^ 2

/-- The primitive of the parameter-law integrand in the original segment coordinate. -/
@[expose] def primitive (parameter time : Rational) : Rational :=
  time * (1 - time) * kernel parameter time

/-- The segment derivative of the original primitive. -/
@[expose] def primitiveDerivative (parameter time : Rational) : Rational :=
  ((1 - time) ^ 2 - parameter * time ^ 2) * kernel parameter time ^ 2

/-- The rational kernel whose quarter observation is weighted by the original parameter. -/
@[expose] def densityKernel (parameter time : Rational) : Rational := parameter * kernel parameter time

/-- The parameter derivative of the parameter-weighted quarter kernel. -/
@[expose] def densityDerivative (parameter time : Rational) : Rational :=
  kernel parameter time + parameter * parameterDerivative parameter time

/-- A common floor for the two axis weights supplies a uniform denominator floor.

The bound holds on the entire rational coordinate line. The same result
can therefore pay both endpoint and intermediate evaluations. -/
theorem floor_le_norm {parameter lower : Rational} (nonnegative : 0 ≤ lower)
    (unit : lower ≤ 1) (parameterFloor : lower ≤ parameter) (time : Rational) :
    lower / 2 ≤ norm parameter time := by
  have sumFloor : (1 / 2 : Rational) ≤ (1 - time) ^ 2 + time ^ 2 := by
    apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
    apply Arithmetic.le_of_sub_nonneg_direct
    rw [show ((1 - time) ^ 2 + time ^ 2) * 2 - 1 = (2 * time - 1) ^ 2 by ring1]
    exact Arithmetic.sq_nonneg_direct _
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct unit
    (Arithmetic.sq_nonneg_direct (1 - time))
  have last := Arithmetic.mul_le_mul_of_nonneg_right_direct parameterFloor
    (Arithmetic.sq_nonneg_direct time)
  unfold norm
  calc
    lower / 2 = lower * (1 / 2) := by
      rw [Fraction.Field.div_eq_mul_inv_direct lower, Fraction.Field.div_eq_mul_inv_direct 1,
        Fraction.Field.one_mul]
    _ ≤ lower * ((1 - time) ^ 2 + time ^ 2) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct sumFloor nonnegative
    _ = lower * (1 - time) ^ 2 + lower * time ^ 2 := by ring1
    _ ≤ 1 * (1 - time) ^ 2 + parameter * time ^ 2 := Arithmetic.add_le_add_direct first last
    _ = (1 - time) ^ 2 + parameter * time ^ 2 := by ring1

/-- A positive quadratic parameter gives a positive norm at every affine point. -/
theorem norm_pos {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    0 < norm parameter time := by
  have lower : 0 < min 1 parameter := Basic.lt_min (by decide +kernel) positive
  exact (Field.div_pos_direct lower (by decide +kernel)).trans_le
    (floor_le_norm lower.le (Basic.min_le_left _ _) (Basic.min_le_right _ _) time)

/-- Inversion of the actual norm preserves the positive quarter coefficient. -/
theorem kernel_pos {parameter : Rational} (positive : 0 < parameter) (time : Rational) :
    0 < kernel parameter time := Field.inv_pos_direct (norm_pos positive time)

/-- The two exact reciprocal norm readings satisfy the resolvent identity. -/
private theorem kernel_sub {first last : Rational} (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0) :
    last⁻¹ - first⁻¹ = (first - last) * (first⁻¹ * last⁻¹) := by
  rw [show (first - last) * (first⁻¹ * last⁻¹) =
    (first * first⁻¹) * last⁻¹ - (last * last⁻¹) * first⁻¹ by ring1,
    Fraction.Field.mul_inv_cancel _ firstNonzero, Fraction.Field.mul_inv_cancel _ lastNonzero]
  ring1

/-- The exact two-parameter difference uses the reciprocal original norms. -/
theorem parameter_sub (first last time : Rational)
    (firstNonzero : norm first time ≠ 0) (lastNonzero : norm last time ≠ 0) :
    kernel last time - kernel first time =
      -(last - first) * time ^ 2 * (kernel first time * kernel last time) := by
  change (norm last time)⁻¹ - (norm first time)⁻¹ = _
  rw [kernel_sub firstNonzero lastNonzero]
  change (norm first time - norm last time) * (kernel first time * kernel last time) = _
  unfold norm
  ring1

/-- The exact two-parameter kernel defect is quadratic in the parameter displacement. -/
theorem parameter_remainder (first last time : Rational)
    (firstNonzero : norm first time ≠ 0) (lastNonzero : norm last time ≠ 0) :
    kernel last time - kernel first time - (last - first) * parameterDerivative first time =
      (last - first) ^ 2 * time ^ 4 * (kernel first time ^ 2 * kernel last time) := by
  have difference := parameter_sub first last time firstNonzero lastNonzero
  unfold parameterDerivative
  calc
    kernel last time - kernel first time - (last - first) * (-(time ^ 2) * kernel first time ^ 2) =
        -(last - first) * time ^ 2 * kernel first time * (kernel last time - kernel first time) := by
      conv => lhs; rw [difference]
      ring1
    _ = _ := by rw [difference]; ring1

/-- The primitive's rational first-order remainder after a segment displacement.

The remaining coefficient only uses the two original reciprocal readings
and the original first endpoint. -/
theorem primitive_remainder (parameter first last : Rational)
    (firstNonzero : norm parameter first ≠ 0) (lastNonzero : norm parameter last ≠ 0) :
    primitive parameter last - primitive parameter first - (last - first) * primitiveDerivative parameter first =
      (last - first) ^ 2 * (kernel parameter first * kernel parameter last) *
        ((((1 - first) ^ 2 - parameter * first ^ 2) * kernel parameter first) *
          (2 - (1 + parameter) * (first + last)) - ((1 - first) + parameter * first)) := by
  have inverseFirst : norm parameter first * kernel parameter first = 1 :=
    Fraction.Field.mul_inv_cancel _ firstNonzero
  have inverseLast : norm parameter last * kernel parameter last = 1 :=
    Fraction.Field.mul_inv_cancel _ lastNonzero
  have difference : primitive parameter last - primitive parameter first =
      (last - first) * ((1 - first) * (1 - last) - parameter * first * last) *
        (kernel parameter first * kernel parameter last) := by
    unfold primitive
    calc
      _ = last * (1 - last) * ((norm parameter first * kernel parameter first) * kernel parameter last) -
          first * (1 - first) * ((norm parameter last * kernel parameter last) * kernel parameter first) := by
        rw [inverseFirst, inverseLast]
        ring1
      _ = _ := by unfold norm; ring1
  have kernelDifference : kernel parameter last - kernel parameter first =
      (last - first) * (2 - (1 + parameter) * (first + last)) *
        (kernel parameter first * kernel parameter last) := by
    change (norm parameter last)⁻¹ - (norm parameter first)⁻¹ = _
    rw [kernel_sub firstNonzero lastNonzero]
    change (norm parameter first - norm parameter last) *
      (kernel parameter first * kernel parameter last) = _
    unfold norm
    ring1
  let firstCoefficient := (1 - first) ^ 2 - parameter * first ^ 2
  calc
    _ = (last - first) * firstCoefficient * kernel parameter first *
          (kernel parameter last - kernel parameter first) -
        (last - first) ^ 2 * (kernel parameter first * kernel parameter last) *
          ((1 - first) + parameter * first) := by
      rw [difference]
      unfold primitiveDerivative firstCoefficient
      ring1
    _ = _ := by rw [kernelDifference]; unfold firstCoefficient; ring1

/-- A positive common norm floor bounds every reciprocal reading from above. -/
theorem kernel_le {parameter lower : Rational} (positive : 0 < lower)
    (unit : lower ≤ 1) (parameterFloor : lower ≤ parameter) (time : Rational) :
    kernel parameter time ≤ (lower / 2)⁻¹ :=
  Field.inv_le_inv_of_pos_direct (Field.div_pos_direct positive (by decide +kernel))
    (floor_le_norm positive.le unit parameterFloor time)

/-- Sum two original nonnegative scalars by direct rational translation. -/
private theorem nonnegative_add {left right : Rational} (first : 0 ≤ left) (last : 0 ≤ right) :
    0 ≤ left + right :=
  (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le (Arithmetic.add_le_add_direct first last)

/-- On the closed parameter segment the primitive has a uniform quadratic remainder.

The supplied lower weight controls the two reciprocal evaluations. The
coefficient uses a polynomial bound valid for every pair of unit times. -/
theorem abs_primitive_remainder_le {parameter lower first last : Rational}
    (positive : 0 < lower) (unit : lower ≤ 1) (parameterFloor : lower ≤ parameter)
    (firstInside : 0 ≤ first ∧ first ≤ 1) (lastInside : 0 ≤ last ∧ last ≤ 1) :
    Fraction.abs (primitive parameter last - primitive parameter first -
      (last - first) * primitiveDerivative parameter first) ≤
      (last - first) ^ 2 * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * parameter)) := by
  have parameterPositive := positive.trans_le parameterFloor
  have firstPositive := kernel_pos parameterPositive first
  have lastPositive := kernel_pos parameterPositive last
  have firstSquare := Arithmetic.sq_nonneg_direct (1 - first)
  have lastSquare := Arithmetic.mul_nonneg_direct parameterPositive.le (Arithmetic.sq_nonneg_direct first)
  have numerator : Fraction.abs ((1 - first) ^ 2 - parameter * first ^ 2) ≤ norm parameter first := by
    rw [Fraction.Arithmetic.sub_eq_add_neg_direct ((1 - first) ^ 2) (parameter * first ^ 2)]
    refine (abs_add_le_direct _ _).trans_eq ?_
    rw [abs_neg_direct, abs_of_nonnegative firstSquare, abs_of_nonnegative lastSquare]
    rfl
  have scaled : Fraction.abs (((1 - first) ^ 2 - parameter * first ^ 2) * kernel parameter first) ≤ 1 := by
    rw [abs_mul_direct, abs_of_nonnegative firstPositive.le]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct numerator firstPositive.le).trans_eq
      (Fraction.Field.mul_inv_cancel _ (norm_pos parameterPositive first).ne')
  have sumNonnegative := nonnegative_add firstInside.1 lastInside.1
  have multiplierNonnegative := nonnegative_add (by decide +kernel : (0 : Rational) ≤ 1)
    parameterPositive.le
  have mulNonnegative := Arithmetic.mul_nonneg_direct multiplierNonnegative sumNonnegative
  have linear : Fraction.abs (2 - (1 + parameter) * (first + last)) ≤ 4 + 2 * parameter := by
    rw [Fraction.Arithmetic.sub_eq_add_neg_direct 2 ((1 + parameter) * (first + last))]
    refine (abs_add_le_direct _ _).trans ?_
    rw [abs_neg_direct, abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 2),
      abs_of_nonnegative mulNonnegative]
    exact (Arithmetic.add_le_add_direct (Basic.le_refl _)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstInside.2 lastInside.2)
        multiplierNonnegative)).trans_eq (by ring1)
  have other : Fraction.abs ((1 - first) + parameter * first) ≤ 1 + parameter := by
    rw [abs_of_nonnegative (nonnegative_add (Arithmetic.sub_nonneg_direct firstInside.2)
      (Arithmetic.mul_nonneg_direct parameterPositive.le firstInside.1))]
    have left : 1 - first ≤ 1 := by
      have original := Arithmetic.sub_le_sub_left_direct firstInside.1 1
      exact original.trans_eq (by ring1)
    exact (Arithmetic.add_le_add_direct left
      (Arithmetic.mul_le_mul_of_nonneg_left_direct firstInside.2 parameterPositive.le)).trans_eq (by ring1)
  let coefficient := (((1 - first) ^ 2 - parameter * first ^ 2) * kernel parameter first) *
    (2 - (1 + parameter) * (first + last)) - ((1 - first) + parameter * first)
  have coefficientBound : Fraction.abs coefficient ≤ 5 + 3 * parameter := by
    unfold coefficient
    rw [Fraction.Arithmetic.sub_eq_add_neg_direct
      ((((1 - first) ^ 2 - parameter * first ^ 2) * kernel parameter first) *
        (2 - (1 + parameter) * (first + last))) ((1 - first) + parameter * first)]
    refine (abs_add_le_direct _ _).trans ?_
    rw [abs_mul_direct, abs_neg_direct]
    have product := Arithmetic.mul_le_mul_direct scaled linear (Arithmetic.abs_nonneg_direct _)
      (by decide +kernel : (0 : Rational) ≤ 1)
    exact (Arithmetic.add_le_add_direct product other).trans_eq (by ring1)
  have ceiling := Field.inv_pos_direct (Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 2))
  have kernelProduct : kernel parameter first * kernel parameter last ≤ (lower / 2)⁻¹ ^ 2 :=
    (Arithmetic.mul_le_mul_direct (kernel_le positive unit parameterFloor first)
      (kernel_le positive unit parameterFloor last) lastPositive.le ceiling.le).trans_eq (by ring1)
  rw [primitive_remainder parameter first last (norm_pos parameterPositive first).ne'
    (norm_pos parameterPositive last).ne', abs_mul_direct, abs_mul_direct,
    abs_of_nonnegative (Arithmetic.sq_nonneg_direct (last - first)),
    abs_of_nonnegative (Arithmetic.mul_nonneg_direct firstPositive.le lastPositive.le)]
  change (last - first) ^ 2 * (kernel parameter first * kernel parameter last) * Fraction.abs coefficient ≤ _
  have bound := Arithmetic.mul_le_mul_direct kernelProduct coefficientBound
    (Arithmetic.abs_nonneg_direct coefficient) (Arithmetic.sq_nonneg_direct ((lower / 2)⁻¹))
  rw [show (last - first) ^ 2 * (kernel parameter first * kernel parameter last) * Fraction.abs coefficient =
    (last - first) ^ 2 * ((kernel parameter first * kernel parameter last) * Fraction.abs coefficient) by ring1]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct bound (Arithmetic.sq_nonneg_direct _)

/-- The parameter-law integrand is the exact segment derivative of the primitive. -/
theorem kernel_derivative_identity (parameter time : Rational) (nonzero : norm parameter time ≠ 0) :
    2 * parameter * parameterDerivative parameter time + kernel parameter time =
      primitiveDerivative parameter time := by
  have inverse : norm parameter time * kernel parameter time = 1 :=
    Fraction.Field.mul_inv_cancel _ nonzero
  unfold parameterDerivative primitiveDerivative
  calc
    2 * parameter * (-(time ^ 2) * kernel parameter time ^ 2) + kernel parameter time =
        2 * parameter * (-(time ^ 2) * kernel parameter time ^ 2) +
          (norm parameter time * kernel parameter time) * kernel parameter time := by
      rw [inverse]
      ring1
    _ = ((1 - time) ^ 2 - parameter * time ^ 2) * kernel parameter time ^ 2 := by
      unfold norm
      ring1

/-- The weighted parameter derivative has the same original segment primitive. -/
theorem density_derivative_identity (parameter time : Rational) (nonzero : norm parameter time ≠ 0) :
    2 * parameter * densityDerivative parameter time - densityKernel parameter time =
      parameter * primitiveDerivative parameter time := by
  rw [← kernel_derivative_identity parameter time nonzero]
  unfold densityDerivative densityKernel
  ring1

/-- The parameter-law primitive vanishes at the starting axis. -/
theorem primitive_start (parameter : Rational) : primitive parameter 0 = 0 := by
  unfold primitive
  ring1

/-- The parameter-law primitive vanishes at the finishing axis. -/
theorem primitive_finish (parameter : Rational) : primitive parameter 1 = 0 := by
  unfold primitive
  ring1

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
