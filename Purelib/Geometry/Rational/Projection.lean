module

public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-! Rational shear projections retain the original points and boxes. The
horizontal image coordinate is exact, and signed endpoint bounds cover
every point of the original box without rotating its polynomial owner. -/

public section

namespace Purelib.Geometry.Rational.Projection

open Purelib.Data
open Purelib.Data.Rat

/-- The horizontal coordinate after the orientation-preserving shear of the supplied rational slope. -/
@[expose] def value (slope : Fraction.Rational) (point : Gaussian.Basic.Canonical) : Fraction.Rational :=
  point.re + slope * point.im

/-- Every shear projection reads the original real coordinate of a point on the real axis. -/
theorem value_horizontal (slope coordinate : Fraction.Rational) : value slope ⟨coordinate, 0⟩ = coordinate := by
  change coordinate + slope * 0 = coordinate
  ring1

/-- The lower projected coordinate of the original box, accounting for the slope's sign.

Slope zero reads the original horizontal endpoint directly. Positive and
negative slopes select the corresponding original vertical endpoint.
-/
@[expose] def lower (slope : Fraction.Rational) (box : Box) : Fraction.Rational :=
  if slope = 0 then box.xLower
  else if 0 ≤ slope then box.xLower + slope * box.yLower
  else box.xLower + slope * box.yUpper

/-- The upper projected coordinate of the original box, accounting for the slope's sign. -/
@[expose] def upper (slope : Fraction.Rational) (box : Box) : Fraction.Rational :=
  if slope = 0 then box.xUpper
  else if 0 ≤ slope then box.xUpper + slope * box.yUpper
  else box.xUpper + slope * box.yLower

/-- The horizontal projection reads the original lower real-coordinate endpoint. -/
theorem lower_zero (box : Box) : lower 0 box = box.xLower := rfl

/-- The horizontal projection reads the original upper real-coordinate endpoint. -/
theorem upper_zero (box : Box) : upper 0 box = box.xUpper := rfl

/-- Every original box point lies above its retained lower projected coordinate. -/
theorem lower_le_value (slope : Fraction.Rational) {box : Box} {point : Gaussian.Basic.Canonical}
    (inside : box.Contains point) : lower slope box ≤ value slope point := by
  unfold lower
  split
  next zero =>
    subst slope
    have original : value 0 point = point.re := by unfold value; ring1
    rewrite [original]
    exact inside.1
  next nonzero =>
    split
    next nonnegative =>
      exact Order.Arithmetic.add_le_add_direct inside.1
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2.2.1 nonnegative)
    next negative =>
      exact Order.Arithmetic.add_le_add_direct inside.1
        (Order.Arithmetic.mul_le_mul_of_nonpositive_left inside.2.2.2
          ((Fraction.Order.Basic.le_total slope 0).resolve_right negative))

/-- Every original box point lies below its retained upper projected coordinate. -/
theorem value_le_upper (slope : Fraction.Rational) {box : Box} {point : Gaussian.Basic.Canonical}
    (inside : box.Contains point) : value slope point ≤ upper slope box := by
  unfold upper
  split
  next zero =>
    subst slope
    have original : value 0 point = point.re := by unfold value; ring1
    rewrite [original]
    exact inside.2.1
  next nonzero =>
    split
    next nonnegative =>
      exact Order.Arithmetic.add_le_add_direct inside.2.1
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2.2.2 nonnegative)
    next negative =>
      exact Order.Arithmetic.add_le_add_direct inside.2.1
        (Order.Arithmetic.mul_le_mul_of_nonpositive_left inside.2.2.1
          ((Fraction.Order.Basic.le_total slope 0).resolve_right negative))

/-- Ordered original boxes give separated projected coordinates for every retained pair of points. -/
theorem values_lt_of_gap (slope : Fraction.Rational) {first second : Box}
    {left right : Gaussian.Basic.Canonical} (leftInside : first.Contains left) (rightInside : second.Contains right)
    (gap : upper slope first < lower slope second) : value slope left < value slope right :=
  ((value_le_upper slope leftInside).trans_lt gap).trans_le (lower_le_value slope rightInside)

/-- The exact shear retains the original imaginary coordinate and the selected horizontal projection. -/
@[expose] def shear (slope : Fraction.Rational) (point : Gaussian.Basic.Canonical) : Gaussian.Basic.Canonical :=
  ⟨value slope point, point.im⟩

/-- The opposite shear recovers the exact original point. -/
theorem shear_inverse (slope : Fraction.Rational) (point : Gaussian.Basic.Canonical) :
    shear (-slope) (shear slope point) = point := by
  apply Gaussian.Basic.ext
  · change point.re + slope * point.im + (-slope) * point.im = point.re
    ring1
  · rfl

/-- The shear preserves the original oriented determinant of every pair of vectors. -/
theorem shear_determinant (slope : Fraction.Rational) (first second : Gaussian.Basic.Canonical) :
    (shear slope first).re * (shear slope second).im -
      (shear slope first).im * (shear slope second).re = first.re * second.im - first.im * second.re := by
  change (first.re + slope * first.im) * second.im -
    first.im * (second.re + slope * second.im) = first.re * second.im - first.im * second.re
  ring1

end Purelib.Geometry.Rational.Projection
