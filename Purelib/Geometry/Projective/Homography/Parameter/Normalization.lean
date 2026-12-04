module

public import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Original fractional-linear parameters on normalized actual intervals

The two actual original endpoint denominators and original interval width
construct one retained matrix. Its value maps the original unit coordinate
to the original image interval's unit coordinate, with exact point and
true derivative increment laws. No quotient or derivative owner is replaced.
-/

public section

namespace Purelib.Geometry.Projective.Homography.Parameter

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- Normalize the same original matrix on its actual source endpoints, computing both endpoint denominators once. -/
@[expose] def normalize (matrix : Matrix2 Rational) (lower upper : Rational) : Matrix2 Rational :=
  let first := denominator matrix lower
  let last := denominator matrix upper
  let width := upper - lower
  ⟨last, 0, matrix.c * width, first⟩

/-- The normalized numerator reads the same original terminal denominator times the actual unit parameter. -/
theorem normalize_numerator (matrix : Matrix2 Rational) (lower upper time : Rational) :
    numerator (normalize matrix lower upper) time = denominator matrix upper * time := by
  dsimp only [normalize, numerator]
  ring1

/-- The retained normalized denominator reads the actual original denominator at the same affine source parameter. -/
theorem normalize_denominator (matrix : Matrix2 Rational) (lower upper time : Rational) :
    denominator (normalize matrix lower upper) time = denominator matrix (lower + (upper - lower) * time) := by
  dsimp only [normalize, denominator]
  ring1

/-- The actual normalized determinant is the product of the same two original endpoint denominator readings. -/
theorem normalize_determinant (matrix : Matrix2 Rational) (lower upper : Rational) :
    (normalize matrix lower upper).determinant = denominator matrix upper * denominator matrix lower := by
  dsimp only [normalize, Matrix2.determinant]
  ring1

/-- The actual normalized denominator at its initial endpoint is the same original initial denominator. -/
theorem normalize_initial_denominator (matrix : Matrix2 Rational) (lower upper : Rational) :
    denominator (normalize matrix lower upper) 0 = denominator matrix lower := by
  rewrite [normalize_denominator, show lower + (upper - lower) * 0 = lower by ring1]
  rfl

/-- The actual normalized denominator at its terminal endpoint is the same original terminal denominator. -/
theorem normalize_terminal_denominator (matrix : Matrix2 Rational) (lower upper : Rational) :
    denominator (normalize matrix lower upper) 1 = denominator matrix upper := by
  rewrite [normalize_denominator, show lower + (upper - lower) * 1 = upper by ring1]
  rfl

/-- The normalized initial quotient is zero on the same original initial denominator domain. -/
theorem normalize_initial (matrix : Matrix2 Rational) (lower upper : Rational)
    (_defined : denominator matrix lower ≠ 0) : value (normalize matrix lower upper) 0 = 0 := by
  rewrite [value, normalize_numerator, show denominator matrix upper * 0 = 0 by ring1]
  exact Fraction.Field.zero_div_direct _

/-- The normalized terminal quotient is one on the same original terminal denominator domain. -/
theorem normalize_terminal (matrix : Matrix2 Rational) (lower upper : Rational)
    (defined : denominator matrix upper ≠ 0) : value (normalize matrix lower upper) 1 = 1 := by
  rewrite [value, normalize_numerator, normalize_terminal_denominator,
    show denominator matrix upper * 1 = denominator matrix upper by ring1, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.mul_inv_cancel _ defined]
  rfl

/-- Positive original endpoint denominators certify the actual normalized whole-unit denominator. -/
theorem normalize_positive (matrix : Matrix2 Rational) (lower upper time : Rational)
    (initial : 0 < denominator matrix lower) (terminal : 0 < denominator matrix upper)
    (inside : 0 ≤ time ∧ time ≤ 1) : 0 < denominator (normalize matrix lower upper) time :=
  denominator_positive_between (normalize matrix lower upper) 0 1 time
    ((normalize_initial_denominator matrix lower upper).trans_gt initial)
    ((normalize_terminal_denominator matrix lower upper).trans_gt terminal) inside

/-- Both normalized endpoints and the whole-unit domain keep its actual quotient in the original unit interval. -/
theorem normalize_inside (matrix : Matrix2 Rational) (lower upper time : Rational)
    (initial : 0 < denominator matrix lower) (terminal : 0 < denominator matrix upper)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ value (normalize matrix lower upper) time ∧ value (normalize matrix lower upper) time ≤ 1 := by
  have positive := normalize_positive matrix lower upper time initial terminal inside
  have numeratorNonnegative : 0 ≤ denominator matrix upper * time := Arithmetic.mul_nonneg_direct terminal.le inside.1
  have complement : denominator (normalize matrix lower upper) time - denominator matrix upper * time =
      denominator matrix lower * (1 - time) := by
    dsimp only [normalize, denominator]
    ring1
  have numeratorBound : denominator matrix upper * time ≤ denominator (normalize matrix lower upper) time := by
    have nonnegative := Arithmetic.mul_nonneg_direct initial.le (Arithmetic.sub_nonneg_direct inside.2)
    rewrite [← complement] at nonnegative
    exact Arithmetic.le_of_sub_nonneg_direct nonnegative
  rewrite [value, normalize_numerator]
  exact ⟨Fraction.Order.Field.div_nonneg_direct numeratorNonnegative positive.le,
    (Fraction.Order.Field.div_le_iff_pos positive).mpr (numeratorBound.trans_eq (by ring1))⟩

/-- The same retained original endpoint floor bounds every actual normalized denominator on the whole unit cell. -/
theorem normalize_floor_le (matrix : Matrix2 Rational) (lower upper floor time : Rational)
    (first : floor ≤ denominator matrix lower) (last : floor ≤ denominator matrix upper)
    (inside : 0 ≤ time ∧ time ≤ 1) : floor ≤ denominator (normalize matrix lower upper) time := by
  have firstBound := Arithmetic.mul_le_mul_of_nonneg_right_direct first (Arithmetic.sub_nonneg_direct inside.2)
  have lastBound := Arithmetic.mul_le_mul_of_nonneg_right_direct last inside.1
  exact (show floor = floor * (1 - time) + floor * time by ring1).trans_le
    ((Arithmetic.add_le_add_direct firstBound lastBound).trans_eq (by
      dsimp only [normalize, denominator]
      ring1))

/-- The original image width is positive for the actual oriented matrix and proper cell. -/
theorem image_width_positive (matrix : Matrix2 Rational) (lower upper : Rational)
    (oriented : 0 < matrix.determinant) (initial : 0 < denominator matrix lower)
    (terminal : 0 < denominator matrix upper) (ordered : lower < upper) :
    0 < value matrix upper - value matrix lower :=
  Arithmetic.sub_pos_direct (value_increasing matrix lower upper oriented initial terminal ordered)

/-- The original quotient increment equals its actual image width times the same retained normalized parameter. -/
theorem normalize_value (matrix : Matrix2 Rational) (lower upper time : Rational)
    (initial : denominator matrix lower ≠ 0) (terminal : denominator matrix upper ≠ 0)
    (defined : denominator matrix (lower + (upper - lower) * time) ≠ 0) :
    value matrix (lower + (upper - lower) * time) = value matrix lower +
      (value matrix upper - value matrix lower) * value (normalize matrix lower upper) time := by
  have normalized : value (normalize matrix lower upper) time =
      denominator matrix upper * time / denominator matrix (lower + (upper - lower) * time) := by
    rewrite [value, normalize_numerator, normalize_denominator]
    rfl
  have image := difference matrix upper lower terminal initial
  have moved := difference matrix (lower + (upper - lower) * time) lower defined initial
  have product : (value matrix upper - value matrix lower) * value (normalize matrix lower upper) time =
      value matrix (lower + (upper - lower) * time) - value matrix lower := by
    rewrite [image, normalized, moved, Fraction.Field.div_mul_div_direct]
    calc
      _ = (denominator matrix upper * (matrix.determinant * (upper - lower) * time)) /
          (denominator matrix upper *
            (denominator matrix lower * denominator matrix (lower + (upper - lower) * time))) := by
        apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator) <;> ring1
      _ = (matrix.determinant * (upper - lower) * time) /
          (denominator matrix lower * denominator matrix (lower + (upper - lower) * time)) :=
        Fraction.Field.mul_div_mul_left_direct _ _ _ terminal
      _ = _ := by
        apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator) <;> ring1
  rewrite [product]
  ring1

/-- The actual normalized quotient derivative gives the genuine original image-width chain rule. -/
theorem normalize_derivative (matrix : Matrix2 Rational) (lower upper time : Rational)
    (initial : denominator matrix lower ≠ 0) (terminal : denominator matrix upper ≠ 0) :
    (value matrix upper - value matrix lower) * derivative (normalize matrix lower upper) time =
      (upper - lower) * derivative matrix (lower + (upper - lower) * time) := by
  rewrite [difference matrix upper lower terminal initial, derivative, derivative,
    normalize_determinant, normalize_denominator, Fraction.Field.div_mul_div_direct]
  calc
    _ = ((denominator matrix upper * denominator matrix lower) * (matrix.determinant * (upper - lower))) /
        ((denominator matrix upper * denominator matrix lower) *
          (denominator matrix (lower + (upper - lower) * time)) ^ 2) := by
      apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator) <;> ring1
    _ = (matrix.determinant * (upper - lower)) /
        (denominator matrix (lower + (upper - lower) * time)) ^ 2 :=
      Fraction.Field.mul_div_mul_left_direct _ _ _ (Fraction.Field.mul_ne_zero_direct terminal initial)
    _ = _ := by
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1

end Purelib.Geometry.Projective.Homography.Parameter
