module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Comparing independent full-turn density normalizations at the same original parameter -/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs

/-- The actual full-turn normalization compares at the same determinant on independent period grids.

The two auxiliary widths pay both the original density variation and
the difference of their independently observed Euclidean denominators.
The retained positive denominator floors also pay the reciprocal step.
-/
public theorem normalized_density_depth_error (first last : Quadrature)
    {parameter lower upper : Rational} (positive : 0 < lower) (lowerUnit : lower ≤ 1)
    (lowerParameter : lower ≤ parameter) (upperParameter : parameter ≤ upper) :
    Fraction.abs (first.density parameter / first.fullTurnDenominator -
      last.density parameter / last.fullTurnDenominator) ≤
      (densityTimeSlope lower upper + upper * (lower / 2)⁻¹ * (16 * densityTimeSlope 1 1)) *
        ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) := by
  let a := first.density parameter
  let b := last.density parameter
  let p := first.fullTurnDenominator
  let q := last.fullTurnDenominator
  let u := p⁻¹
  let v := q⁻¹
  let widths := (1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth
  have pFloor : 1 ≤ p := (by decide +kernel : (1 : Rational) ≤ 4).trans first.four_le_fullTurnDenominator
  have qFloor : 1 ≤ q := (by decide +kernel : (1 : Rational) ≤ 4).trans last.four_le_fullTurnDenominator
  have pPos := (show (0 : Rational) < 1 by decide +kernel).trans_le pFloor
  have qPos := (show (0 : Rational) < 1 by decide +kernel).trans_le qFloor
  have uPos := Field.inv_pos_direct pPos
  have vPos := Field.inv_pos_direct qPos
  have uUpper : u ≤ 1 :=
    (Field.inv_le_inv_of_pos_direct (by decide +kernel : (0 : Rational) < 1) pFloor).trans_eq (by decide +kernel)
  have vUpper : v ≤ 1 :=
    (Field.inv_le_inv_of_pos_direct (by decide +kernel : (0 : Rational) < 1) qFloor).trans_eq (by decide +kernel)
  have productNonnegative : 0 ≤ u * v := Arithmetic.mul_nonneg_direct uPos.le vPos.le
  have productUpper : u * v ≤ 1 :=
    (Arithmetic.mul_le_mul_direct uUpper vUpper vPos.le (by decide +kernel)).trans_eq (by decide +kernel)
  have reciprocal : u - v = (q - p) * (u * v) := by
    have firstOne : p * u = 1 := Fraction.Field.mul_inv_cancel _ pPos.ne'
    have lastOne : q * v = 1 := Fraction.Field.mul_inv_cancel _ qPos.ne'
    calc
      _ = u * (q * v) - v * (p * u) := by rw [firstOne, lastOne]; ring1
      _ = _ := by ring1
  have reciprocalBound : Fraction.abs (u - v) ≤ 16 * (densityTimeSlope 1 1 * widths) := by
    rw [reciprocal, abs_mul_direct, abs_of_nonnegative productNonnegative, abs_sub_comm_direct q p]
    calc
      _ ≤ Fraction.abs (p - q) * 1 :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct productUpper (Arithmetic.abs_nonneg_direct _)
      _ = Fraction.abs (p - q) := by ring1
      _ ≤ _ := first.fullTurnDenominator_sub_le last
  have rawBound := first.density_depth_error last positive lowerUnit lowerParameter upperParameter
  have lastBound := last.density_bounds positive lowerUnit lowerParameter upperParameter
  change Fraction.abs (a * u - b * v) ≤ _
  rw [show a * u - b * v = (a - b) * u + b * (u - v) by ring1]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative uPos.le, abs_of_nonnegative lastBound.1]
  calc
    _ ≤ (densityTimeSlope lower upper * widths) * 1 +
        (upper * (lower / 2)⁻¹) * (16 * (densityTimeSlope 1 1 * widths)) :=
      Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_direct rawBound uUpper uPos.le
          ((Arithmetic.abs_nonneg_direct _).trans rawBound))
        (Arithmetic.mul_le_mul_direct lastBound.2 reciprocalBound (Arithmetic.abs_nonneg_direct _)
          (lastBound.1.trans lastBound.2))
    _ = _ := by ring1

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
