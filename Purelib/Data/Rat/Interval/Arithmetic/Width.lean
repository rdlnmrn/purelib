module

public import Purelib.Data.Rat.Interval.Arithmetic
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Data.Rat.Interval.Arithmetic.Square
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Magnitude and width bounds for interval arithmetic -/

namespace Purelib.Data.Rat.Interval.Bounds

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The rational distance of the farther retained endpoint from zero. -/
@[expose] public def magnitude (interval : Bounds) : Rational :=
  max (-interval.lower) interval.upper

/-- Every retained value has absolute value at most the farther endpoint distance. -/
public theorem abs_le_magnitude {interval : Bounds} {value : Rational} (inside : interval.Contains value) :
    Fraction.abs value ≤ interval.magnitude :=
  Basic.max_le (inside.2.trans (Basic.le_max_right _ _))
    ((Arithmetic.neg_le_neg_direct inside.1).trans (Basic.le_max_left _ _))

/-- The rational magnitude of an interval is nonnegative. -/
public theorem magnitude_nonneg (interval : Bounds) : 0 ≤ interval.magnitude :=
  (Arithmetic.abs_nonneg_direct interval.lower).trans
    (abs_le_magnitude ⟨le_rfl, interval.valid⟩)

/-- Two original readings differ in absolute value by at most the retained width. -/
public theorem abs_sub_le_width {interval : Bounds} {left right : Rational}
    (leftInside : interval.Contains left) (rightInside : interval.Contains right) :
    Fraction.abs (left - right) ≤ interval.width := by
  have sides := Interval.pairwise_difference_le
    (bound := ⟨interval.lower, interval.upper, interval.valid⟩) leftInside rightInside
  change max (left - right) (-(left - right)) ≤ _
  have opposite : -(left - right) = right - left := by ring1
  rw [opposite]
  exact Basic.max_le sides.1 sides.2

end Purelib.Data.Rat.Interval.Bounds

namespace Purelib.Data.Rat.Interval.Arithmetic

open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic (abs_nonneg_direct add_le_add_direct mul_le_mul_direct)

/-- Two evaluations of the original multiplication satisfy the product width estimate. -/
private theorem product_difference_le (left right : Bounds) {a b c d : Rational}
    (aIn : left.Contains a) (bIn : right.Contains b) (cIn : left.Contains c) (dIn : right.Contains d) :
    a * b - c * d ≤ left.magnitude * right.width + right.magnitude * left.width := by
  have first := mul_le_mul_direct (left.abs_le_magnitude aIn) (right.abs_sub_le_width bIn dIn)
    (abs_nonneg_direct (b - d)) left.magnitude_nonneg
  have last := mul_le_mul_direct (right.abs_le_magnitude dIn) (left.abs_sub_le_width aIn cIn)
    (abs_nonneg_direct (a - c)) right.magnitude_nonneg
  calc
    _ = a * (b - d) + d * (a - c) := by ring1
    _ ≤ Fraction.abs (a * (b - d) + d * (a - c)) := Basic.le_max_left _ _
    _ ≤ _ := (abs_add_le_direct _ _).trans (by
      rw [abs_mul_direct, abs_mul_direct]
      exact add_le_add_direct first last)

/-- A lower endpoint of the scaled right interval is an original endpoint product. -/
private theorem scale_lower (factor : Rational) (input : Bounds) :
    ∃ point, input.Contains point ∧ (scale factor input).lower = factor * point := by
  rcases Basic.le_total (factor * input.lower) (factor * input.upper) with ordered | ordered
  · exact ⟨input.lower, ⟨le_rfl, input.valid⟩, Basic.min_eq_left ordered⟩
  · exact ⟨input.upper, ⟨input.valid, le_rfl⟩, Basic.min_eq_right ordered⟩

/-- An upper endpoint of the scaled right interval is an original endpoint product. -/
private theorem scale_upper (factor : Rational) (input : Bounds) :
    ∃ point, input.Contains point ∧ (scale factor input).upper = factor * point := by
  rcases Basic.le_total (factor * input.lower) (factor * input.upper) with ordered | ordered
  · exact ⟨input.upper, ⟨input.valid, le_rfl⟩, Basic.max_eq_right ordered⟩
  · exact ⟨input.lower, ⟨le_rfl, input.valid⟩, Basic.max_eq_left ordered⟩

/-- The retained lower product endpoint is attained by contained input values. -/
private theorem mul_lower (left right : Bounds) :
    ∃ first last, left.Contains first ∧ right.Contains last ∧ (mul left right).lower = first * last := by
  let leftScale := scale left.lower right
  let rightScale := scale left.upper right
  change ∃ first last, left.Contains first ∧ right.Contains last ∧
    min leftScale.lower rightScale.lower = first * last
  rcases Basic.le_total leftScale.lower rightScale.lower with ordered | ordered
  · rcases scale_lower left.lower right with ⟨point, inside, read⟩
    exact ⟨left.lower, point, ⟨le_rfl, left.valid⟩, inside, (Basic.min_eq_left ordered).trans read⟩
  · rcases scale_lower left.upper right with ⟨point, inside, read⟩
    exact ⟨left.upper, point, ⟨left.valid, le_rfl⟩, inside, (Basic.min_eq_right ordered).trans read⟩

/-- The retained upper product endpoint is attained by contained input values. -/
private theorem mul_upper (left right : Bounds) :
    ∃ first last, left.Contains first ∧ right.Contains last ∧ (mul left right).upper = first * last := by
  let leftScale := scale left.lower right
  let rightScale := scale left.upper right
  change ∃ first last, left.Contains first ∧ right.Contains last ∧
    max leftScale.upper rightScale.upper = first * last
  rcases Basic.le_total leftScale.upper rightScale.upper with ordered | ordered
  · rcases scale_upper left.upper right with ⟨point, inside, read⟩
    exact ⟨left.upper, point, ⟨left.valid, le_rfl⟩, inside, (Basic.max_eq_right ordered).trans read⟩
  · rcases scale_upper left.lower right with ⟨point, inside, read⟩
    exact ⟨left.lower, point, ⟨le_rfl, left.valid⟩, inside, (Basic.max_eq_left ordered).trans read⟩

/-- The width of an interval product is bounded by the two opposite width times magnitude products. -/
public theorem mul_width_le (left right : Bounds) :
    (mul left right).width ≤ left.magnitude * right.width + right.magnitude * left.width := by
  rcases mul_upper left right with ⟨a, b, aIn, bIn, upper⟩
  rcases mul_lower left right with ⟨c, d, cIn, dIn, lower⟩
  change (mul left right).upper - (mul left right).lower ≤ _
  rw [upper, lower]
  exact product_difference_le left right aIn bIn cIn dIn

/-- The magnitude of an interval product is at most the product of the original magnitudes. -/
public theorem mul_magnitude_le (left right : Bounds) :
    (mul left right).magnitude ≤ left.magnitude * right.magnitude := by
  rcases mul_upper left right with ⟨a, b, aIn, bIn, upper⟩
  rcases mul_lower left right with ⟨c, d, cIn, dIn, lower⟩
  change max (-(mul left right).lower) (mul left right).upper ≤ _
  rw [upper, lower]
  have pay {first last : Rational} (firstIn : left.Contains first) (lastIn : right.Contains last) :
      Fraction.abs (first * last) ≤ left.magnitude * right.magnitude := by
    rw [abs_mul_direct]
    exact mul_le_mul_direct (left.abs_le_magnitude firstIn)
      (right.abs_le_magnitude lastIn) (abs_nonneg_direct last) left.magnitude_nonneg
  exact Basic.max_le ((Basic.le_max_right _ _).trans (pay cIn dIn))
    ((Basic.le_max_left _ _).trans (pay aIn bIn))

/-- The width of a constant interval is zero. -/
public theorem constant_width (value : Rational) : (constant value).width = 0 := sub_self value

/-- The magnitude of a constant interval is the absolute value of its reading. -/
public theorem constant_magnitude (value : Rational) : (constant value).magnitude = Fraction.abs value :=
  Basic.max_comm _ _

/-- The scaled width is at most the original width times the magnitude of the scalar.
-/
public theorem scale_width_le (factor : Rational) (input : Bounds) :
    (scale factor input).width ≤ Fraction.abs factor * input.width := by
  have inside : ∀ value, input.Contains value → (mul (constant factor) input).Contains (factor * value) :=
    fun _ retained => mul_contains _ _ ⟨le_rfl, le_rfl⟩ retained
  rcases scale_lower factor input with ⟨lower, lowerIn, lowerRead⟩
  rcases scale_upper factor input with ⟨upper, upperIn, upperRead⟩
  have lowerLe := (inside lower lowerIn).1
  have upperLe := (inside upper upperIn).2
  rw [← lowerRead] at lowerLe
  rw [← upperRead] at upperLe
  have productWidth := mul_width_le (constant factor) input
  rw [constant_magnitude, constant_width, mul_zero, add_zero] at productWidth
  exact (Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_le_sub_direct upperLe lowerLe).trans productWidth

/-- The magnitude of a scaled interval is at most the scalar magnitude times the original magnitude. -/
public theorem scale_magnitude_le (factor : Rational) (input : Bounds) :
    (scale factor input).magnitude ≤ Fraction.abs factor * input.magnitude := by
  rcases scale_lower factor input with ⟨lower, lowerIn, lowerRead⟩
  rcases scale_upper factor input with ⟨upper, upperIn, upperRead⟩
  change max (-(scale factor input).lower) (scale factor input).upper ≤ _
  rw [lowerRead, upperRead]
  have pay {value : Rational} (inside : input.Contains value) :
      Fraction.abs (factor * value) ≤ Fraction.abs factor * input.magnitude := by
    rw [abs_mul_direct]
    exact Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (input.abs_le_magnitude inside) (abs_nonneg_direct factor)
  exact Basic.max_le ((Basic.le_max_right _ _).trans (pay lowerIn))
    ((Basic.le_max_left _ _).trans (pay upperIn))

/-- The square enclosure refines the interval product of the original interval with itself. -/
private theorem square_refines_mul (input : Bounds) : input.square.Refines (mul input input) := by
  have squareInside {value : Rational} (inside : input.Contains value) :
      (mul input input).Contains (value ^ 2) := by
    rw [pow_two]
    exact mul_contains _ _ inside inside
  have lower := squareInside (value := input.lower) ⟨le_rfl, input.valid⟩
  have upper := squareInside (value := input.upper) ⟨input.valid, le_rfl⟩
  constructor
  · by_cases crosses : input.Contains 0
    · have zero := squareInside crosses
      rw [input.square_lower_of_crossesZero crosses]
      have zeroSquare : (0 : Rational) ^ 2 = 0 := by decide
      rw [zeroSquare] at zero
      exact zero.1
    · rw [input.square_lower_of_not_crossesZero crosses]
      exact Basic.le_min lower.1 upper.1
  · rw [input.square_upper]
    exact Basic.max_le lower.2 upper.2

/-- A square enclosure's width is bounded by twice the original magnitude times the original width. -/
public theorem square_width_le (input : Bounds) :
    input.square.width ≤ 2 * input.magnitude * input.width := by
  have refinement := square_refines_mul input
  have narrower : input.square.width ≤ (mul input input).width :=
    Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_le_sub_direct refinement.2 refinement.1
  exact (narrower.trans (mul_width_le input input)).trans_eq (by ring1)

/-- A square enclosure's magnitude is at most the squared original magnitude. -/
public theorem square_magnitude_le (input : Bounds) :
    input.square.magnitude ≤ input.magnitude * input.magnitude := by
  have refinement := square_refines_mul input
  apply (Basic.max_le ?_ ?_).trans (mul_magnitude_le input input)
  · exact (Purelib.Data.Rat.Fraction.Order.Arithmetic.neg_le_neg_direct refinement.1).trans
      (Basic.le_max_left _ _)
  · exact refinement.2.trans (Basic.le_max_right _ _)

/-- The sum interval has width equal to the sum of the retained input widths. -/
public theorem add_width (left right : Bounds) :
    (add left right).width = left.width + right.width := by
  dsimp only [add, Bounds.width]
  ring1

/-- The sum interval has magnitude at most the sum of the retained input magnitudes. -/
public theorem add_magnitude_le (left right : Bounds) :
    (add left right).magnitude ≤ left.magnitude + right.magnitude := by
  change max (-(left.lower + right.lower)) (left.upper + right.upper) ≤ _
  apply Basic.max_le
  · calc
      _ = -left.lower + -right.lower := by ring1
      _ ≤ _ := add_le_add_direct (Basic.le_max_left _ _) (Basic.le_max_left _ _)
  · exact add_le_add_direct (Basic.le_max_right _ _) (Basic.le_max_right _ _)

end Purelib.Data.Rat.Interval.Arithmetic
