module

public import Purelib.Data.Rat.Interval.Arithmetic.PositiveWidth
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.DeterminantRange
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Propagate interval magnitudes and width coefficients through a turning reading -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactTurningRange

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

set_option genInjectivity false in
/-- An actual rational interval and its retained magnitude and linear-width coefficients. -/
public structure Budget (inputWidth : Rational) where
  /-- The exact interval read by the underlying expression. -/
  range : Bounds
  /-- The original coefficient controlling its magnitude. -/
  magnitude : Rational
  /-- The original coefficient controlling variation relative to the input width. -/
  slope : Rational
  /-- The exact interval's endpoint magnitude receives the retained bound. -/
  boundsMagnitude : range.magnitude ≤ magnitude
  /-- The exact interval's width is paid by the retained coefficient. -/
  boundsWidth : range.width ≤ slope * inputWidth

namespace Budget

variable {inputWidth : Rational}

/-- A retained magnitude coefficient is nonnegative. -/
public theorem magnitude_nonneg (saved : Budget inputWidth) : 0 ≤ saved.magnitude :=
  saved.range.magnitude_nonneg.trans saved.boundsMagnitude

/-- The constant interval is exact, with zero width. -/
@[expose] public def literal (value : Rational) : Budget inputWidth :=
  ⟨constant value, Fraction.abs value, 0, (constant_magnitude value).le,
    (constant_width value).trans_le (by rw [zero_mul])⟩

/-- Add the original interval magnitudes and width coefficients. -/
@[expose] public def sum (left right : Budget inputWidth) : Budget inputWidth :=
  ⟨Interval.Arithmetic.add left.range right.range, left.magnitude + right.magnitude, left.slope + right.slope,
    (add_magnitude_le _ _).trans (Arithmetic.add_le_add_direct left.boundsMagnitude right.boundsMagnitude), by
      rw [add_width]
      exact (Arithmetic.add_le_add_direct left.boundsWidth right.boundsWidth).trans_eq (by ring1)⟩

/-- Subtraction has the same magnitude and variation coefficients as addition. -/
@[expose] public def difference (left right : Budget inputWidth) : Budget inputWidth :=
  ⟨Interval.Arithmetic.sub left.range right.range, left.magnitude + right.magnitude, left.slope + right.slope,
    (sub_magnitude_le _ _).trans (Arithmetic.add_le_add_direct left.boundsMagnitude right.boundsMagnitude), by
      rw [sub_width]
      exact (Arithmetic.add_le_add_direct left.boundsWidth right.boundsWidth).trans_eq (by ring1)⟩

/-- Multiply two original intervals using the opposite magnitudes for variation. -/
@[expose] public def product (left right : Budget inputWidth) : Budget inputWidth :=
  ⟨Interval.Arithmetic.mul left.range right.range, left.magnitude * right.magnitude,
    left.magnitude * right.slope + right.magnitude * left.slope,
    (mul_magnitude_le _ _).trans (Arithmetic.mul_le_mul_direct left.boundsMagnitude right.boundsMagnitude
      right.range.magnitude_nonneg left.magnitude_nonneg), by
      calc
        _ ≤ left.range.magnitude * right.range.width + right.range.magnitude * left.range.width := mul_width_le _ _
        _ ≤ left.magnitude * (right.slope * inputWidth) + right.magnitude * (left.slope * inputWidth) :=
          Arithmetic.add_le_add_direct
            (Arithmetic.mul_le_mul_direct left.boundsMagnitude right.boundsWidth right.range.width_nonneg
              left.magnitude_nonneg)
            (Arithmetic.mul_le_mul_direct right.boundsMagnitude left.boundsWidth left.range.width_nonneg
              right.magnitude_nonneg)
        _ = _ := by ring1⟩

/-- The original interval square has the product width coefficient with its actual tightened endpoints. -/
@[expose] public def square (input : Budget inputWidth) : Budget inputWidth :=
  ⟨input.range.square, input.magnitude * input.magnitude, 2 * input.magnitude * input.slope,
    (square_magnitude_le _).trans (Arithmetic.mul_le_mul_direct input.boundsMagnitude input.boundsMagnitude
      input.range.magnitude_nonneg input.magnitude_nonneg), by
      calc
        _ ≤ 2 * input.range.magnitude * input.range.width := square_width_le _
        _ = 2 * (input.range.magnitude * input.range.width) := by ring1
        _ ≤ 2 * (input.magnitude * (input.slope * inputWidth)) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Arithmetic.mul_le_mul_direct input.boundsMagnitude input.boundsWidth input.range.width_nonneg
              input.magnitude_nonneg) (by decide +kernel)
        _ = _ := by ring1⟩

/-- An analytic lower floor retains the original width coefficient and pays any increased magnitude. -/
@[expose] public def floor (input : Budget inputWidth) (value ceiling : Rational) (paid : value ≤ ceiling) :
    Budget inputWidth :=
  ⟨floorAt input.range value, max input.magnitude ceiling, input.slope,
    (floorAt_magnitude_le _ _).trans (Basic.max_le (input.boundsMagnitude.trans (Basic.le_max_left _ _))
      (paid.trans (Basic.le_max_right _ _))), (floorAt_width_le _ _).trans input.boundsWidth⟩

/-- The same original positive quotient uses the squared inverse floor for denominator variation. -/
@[expose] public def divide (numerator denominator : Budget inputWidth) (floor : Rational) (positive : 0 < floor)
    (supported : floor ≤ denominator.range.lower) : Budget inputWidth :=
  let inverse := floor⁻¹
  have inverseNonnegative := (Field.inv_pos_direct positive).le
  ⟨dividePositive numerator.range denominator.range (positive.trans_le supported), numerator.magnitude * inverse,
    numerator.magnitude * (inverse ^ 2 * denominator.slope) + inverse * numerator.slope,
    (dividePositive_magnitude_le _ _ positive supported).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct numerator.boundsMagnitude inverseNonnegative), by
      have inverseSquare := Arithmetic.sq_nonneg_direct inverse
      have denominatorGrowth := Arithmetic.mul_le_mul_of_nonneg_left_direct denominator.boundsWidth inverseSquare
      calc
        _ ≤ numerator.range.magnitude * (inverse ^ 2 * denominator.range.width) + inverse * numerator.range.width :=
          dividePositive_width_le _ _ positive supported
        _ ≤ numerator.magnitude * (inverse ^ 2 * (denominator.slope * inputWidth)) +
            inverse * (numerator.slope * inputWidth) := Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_direct numerator.boundsMagnitude denominatorGrowth
            (Arithmetic.mul_nonneg_direct inverseSquare denominator.range.width_nonneg) numerator.magnitude_nonneg)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct numerator.boundsWidth inverseNonnegative)
        _ = _ := by ring1⟩

/-- The retained determinant density has its actual endpoint evaluations with a uniform width coefficient. -/
@[expose] public def density (determinant : Budget inputWidth) (grid : Quadrature)
    (unitFloor : 1 ≤ determinant.range.lower) : Budget inputWidth :=
  let positive := (by decide +kernel : (0 : Rational) < 1).trans_le unitFloor
  ⟨grid.determinantDensityRange determinant.range positive,
    2 * determinant.magnitude, 4 * determinant.slope,
    (grid.determinantDensityRange_magnitude_le determinant.range unitFloor).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct determinant.boundsMagnitude (by decide +kernel)),
    ((grid.determinantDensityRange_width_le determinant.range unitFloor).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct determinant.boundsWidth (by decide +kernel))).trans_eq (by ring1)⟩

end Budget

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactTurningRange
