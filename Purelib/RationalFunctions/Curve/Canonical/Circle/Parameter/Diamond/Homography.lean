module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond
public import Purelib.Geometry.Projective.Homography.Parameter.Chordal
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Diamond coordinates after an original fractional-linear change

The same matrix, denominator floor and original unit-quarter coordinates
supply genuine finite tangent, displacement and quadratic-remainder bounds.
The original circle-to-diamond quotient remains unchanged.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Projective

/-- The genuine denominator floor gives a nonnegative square budget for the original matrix derivative. -/
theorem homography_budget_nonneg (matrix : Matrix2 Rational) (floor : Rational) (positive : 0 < floor) :
    0 ≤ matrix.determinant ^ 2 / floor ^ 4 :=
  Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.pow_nonneg_direct positive.le 4)

/-- The genuine original matrix floor gives a nonnegative composed fourth-order remainder budget. -/
theorem homography_remainder_budget_nonneg (matrix : Matrix2 Rational) (floor : Rational) (positive : 0 < floor) :
    0 ≤ 32 * ((matrix.determinant ^ 2 / floor ^ 4) ^ 2 +
      (matrix.determinant * matrix.c) ^ 2 / floor ^ 6) := by
  have firstBudget : 0 ≤ (matrix.determinant ^ 2 / floor ^ 4) ^ 2 := Arithmetic.sq_nonneg_direct _
  have lastBudget : 0 ≤ (matrix.determinant * matrix.c) ^ 2 / floor ^ 6 :=
    Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.pow_nonneg_direct positive.le 6)
  have sum : 0 ≤ (matrix.determinant ^ 2 / floor ^ 4) ^ 2 +
      (matrix.determinant * matrix.c) ^ 2 / floor ^ 6 :=
    (show (0 : Rational) = 0 + 0 by decide).trans_le (Arithmetic.add_le_add_direct firstBudget lastBudget)
  exact Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 32) (Nat.zero_le 32)) sum

/-- The actual composed circle-to-diamond tangent consumes the same matrix denominator and unit-quarter point. -/
theorem homography_tangent_bound (matrix : Matrix2 Rational) (floor time : Rational)
    (positive : 0 < floor) (bounded : floor ≤ Homography.Parameter.denominator matrix time)
    (inside : 0 ≤ Homography.Parameter.value matrix time ∧ Homography.Parameter.value matrix time ≤ 1) :
    (tangent (Homography.Parameter.value matrix time) * Homography.Parameter.derivative matrix time) ^ 2 ≤
      16 * (matrix.determinant ^ 2 / floor ^ 4) := by
  have original := Homography.Parameter.derivative_square_le matrix time floor positive bounded
  have quarter := tangent_bound inside.1 inside.2
  exact (show (tangent (Homography.Parameter.value matrix time) * Homography.Parameter.derivative matrix time) ^ 2 =
      tangent (Homography.Parameter.value matrix time) ^ 2 * Homography.Parameter.derivative matrix time ^ 2 by
        ring1).trans_le
    (Arithmetic.mul_le_mul_direct quarter original (Arithmetic.sq_nonneg_direct _) (by decide))

/-- Two actual unit-quarter images retain a squared displacement budget from the same original matrix floor. -/
theorem homography_displacement_bound (matrix : Matrix2 Rational) (floor first last : Rational)
    (positive : 0 < floor)
    (firstFloor : floor ≤ Homography.Parameter.denominator matrix first)
    (lastFloor : floor ≤ Homography.Parameter.denominator matrix last)
    (firstInside : 0 ≤ Homography.Parameter.value matrix first ∧ Homography.Parameter.value matrix first ≤ 1)
    (lastInside : 0 ≤ Homography.Parameter.value matrix last ∧ Homography.Parameter.value matrix last ≤ 1) :
    (value (Homography.Parameter.value matrix first) - value (Homography.Parameter.value matrix last)) ^ 2 ≤
      (16 * (matrix.determinant ^ 2 / floor ^ 4)) * (first - last) ^ 2 := by
  have quarter := displacement_bound firstInside.1 firstInside.2 lastInside.1 lastInside.2
  have original := Homography.Parameter.displacement_square_le matrix first last floor positive firstFloor lastFloor
  exact (quarter.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct original (by decide))).trans_eq (by ring1)

/-- Two defined unit-quarter images give a displacement bound without a uniform denominator floor.

The chart may cross a pole between the endpoints. Only the endpoint images
enter the affine conversion from squared chordal quadrance.
-/
theorem homography_displacement_bound_of_defined (matrix : Matrix2 Rational) (first last : Rational)
    (firstDefined : Homography.Parameter.denominator matrix first ≠ 0)
    (lastDefined : Homography.Parameter.denominator matrix last ≠ 0)
    (firstInside : 0 ≤ Homography.Parameter.value matrix first ∧ Homography.Parameter.value matrix first ≤ 1)
    (lastInside : 0 ≤ Homography.Parameter.value matrix last ∧ Homography.Parameter.value matrix last ≤ 1) :
    (value (Homography.Parameter.value matrix first) - value (Homography.Parameter.value matrix last)) ^ 2 ≤
      64 * Chordal.Transport.transportCoefficient (matrix.map Purelib.Data.Gaussian.RationalEmbedding.realPoint) *
        (first - last) ^ 2 := by
  have square {z : Rational} (inside : 0 ≤ z ∧ z ≤ 1) : z ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq (by decide +kernel)
  have image := Homography.Parameter.displacement_square_le_of_bounded_image matrix first last 1
    firstDefined lastDefined (square firstInside) (square lastInside)
  exact ((displacement_bound firstInside.1 firstInside.2 lastInside.1 lastInside.2).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct image (by decide))).trans_eq (by ring1)

/-- The genuine composed first-order remainder has an explicit fourth-power budget.

Both original quotient remainders are retained. The circle-to-diamond
remainder consumes the square of the actual matrix displacement budget;
the original matrix remainder is multiplied by its actual quarter tangent.
-/
theorem homography_remainder_bound (matrix : Matrix2 Rational) (floor first last : Rational)
    (positive : 0 < floor)
    (firstFloor : floor ≤ Homography.Parameter.denominator matrix first)
    (lastFloor : floor ≤ Homography.Parameter.denominator matrix last)
    (firstInside : 0 ≤ Homography.Parameter.value matrix first ∧ Homography.Parameter.value matrix first ≤ 1)
    (lastInside : 0 ≤ Homography.Parameter.value matrix last ∧ Homography.Parameter.value matrix last ≤ 1) :
    (value (Homography.Parameter.value matrix first) - value (Homography.Parameter.value matrix last) -
      (tangent (Homography.Parameter.value matrix last) * Homography.Parameter.derivative matrix last) *
        (first - last)) ^ 2 ≤
      (32 * ((matrix.determinant ^ 2 / floor ^ 4) ^ 2 +
        (matrix.determinant * matrix.c) ^ 2 / floor ^ 6)) * (first - last) ^ 4 := by
  let displacementBudget := matrix.determinant ^ 2 / floor ^ 4
  let remainderBudget := (matrix.determinant * matrix.c) ^ 2 / floor ^ 6
  let quarterRemainder :=
    value (Homography.Parameter.value matrix first) - value (Homography.Parameter.value matrix last) -
    tangent (Homography.Parameter.value matrix last) *
      (Homography.Parameter.value matrix first - Homography.Parameter.value matrix last)
  let matrixRemainder := Homography.Parameter.value matrix first - Homography.Parameter.value matrix last -
    Homography.Parameter.derivative matrix last * (first - last)
  have displacement := Homography.Parameter.displacement_square_le matrix first last floor positive firstFloor lastFloor
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct _) displacement 2
  have fourth : (Homography.Parameter.value matrix first - Homography.Parameter.value matrix last) ^ 4 ≤
      displacementBudget ^ 2 * (first - last) ^ 4 :=
    (show (Homography.Parameter.value matrix first - Homography.Parameter.value matrix last) ^ 4 =
      ((Homography.Parameter.value matrix first - Homography.Parameter.value matrix last) ^ 2) ^ 2 by ring1).trans_le
      (squared.trans_eq (by dsimp only [displacementBudget]; ring1))
  have outer : quarterRemainder ^ 2 ≤ 16 * displacementBudget ^ 2 * (first - last) ^ 4 := by
    have original := remainder_bound firstInside.1 firstInside.2 lastInside.1 lastInside.2
    exact (original.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct fourth (by decide))).trans_eq (by ring1)
  have inner : (tangent (Homography.Parameter.value matrix last) * matrixRemainder) ^ 2 ≤
      16 * remainderBudget * (first - last) ^ 4 := by
    have original := Homography.Parameter.remainder_square_le matrix first last floor positive firstFloor lastFloor
    have quarter := tangent_bound lastInside.1 lastInside.2
    have bounded := Arithmetic.mul_le_mul_direct quarter original (Arithmetic.sq_nonneg_direct _) (by decide)
    exact (show (tangent (Homography.Parameter.value matrix last) * matrixRemainder) ^ 2 =
      tangent (Homography.Parameter.value matrix last) ^ 2 * matrixRemainder ^ 2 by ring1).trans_le
        (bounded.trans_eq (by dsimp only [remainderBudget]; ring1))
  have reading : value (Homography.Parameter.value matrix first) - value (Homography.Parameter.value matrix last) -
      (tangent (Homography.Parameter.value matrix last) * Homography.Parameter.derivative matrix last) *
        (first - last) =
      quarterRemainder + tangent (Homography.Parameter.value matrix last) * matrixRemainder := by
    dsimp only [quarterRemainder, matrixRemainder]
    ring1
  rewrite [reading]
  exact ((Bounds.Square.add_sq_le_two _ _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct outer inner)
      (by decide))).trans_eq (by dsimp only [displacementBudget, remainderBudget]; ring1)

end Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond
