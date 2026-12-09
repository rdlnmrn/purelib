module

public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-!
# A rational segment strictly inside a positive triangle

A fixed outer parameter one half and inner parameters from one quarter to
three quarters give a nonconstant closed affine segment. Every point has
three strictly positive original directed side readings.
-/

public section

namespace Purelib.Geometry.Rational.Affine.Triangle.Interior

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order

/-- The original inner simplex clock along a fixed interior segment. -/
@[expose] def clock (time : Fraction.Rational) : Fraction.Rational := 1 / 4 + time * (1 / 2)

/-- The initial point at outer one half and inner one quarter. -/
@[expose] def origin (first second third : Canonical) : Canonical := point first second third (1 / 2) (1 / 4)

/-- The original second-to-third displacement scaled by one quarter. -/
@[expose] def direction (second third : Canonical) : Canonical :=
  Gaussian.Cast.Path.ofCoordinate (1 / 4) * (third - second)

/-- Every unit segment parameter gives two strict inner simplex weights. -/
theorem clock_bounds {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    0 < clock time ∧ clock time < 1 := by
  have nonnegative := Arithmetic.mul_nonneg_direct unit.1 (by decide : (0 : Fraction.Rational) ≤ 1 / 2)
  have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct unit.2
    (by decide : (0 : Fraction.Rational) ≤ 1 / 2)
  have clockUpper : clock time ≤ (3 / 4 : Fraction.Rational) :=
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (1 / 4)) upper).trans_eq (by decide)
  exact ⟨Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) nonnegative,
    clockUpper.trans_lt (by decide)⟩

/-- The retained affine segment is exactly the original triangle at its fixed outer and affine inner clock. -/
theorem point_eq (first second third : Canonical) (time : Fraction.Rational) :
    line (origin first second third) (direction second third) time =
      point first second third (1 / 2) (clock time) := by
  have quarter : (1 / 4 : Fraction.Rational) = (1 / 2) * (1 / 2) := by decide
  apply Gaussian.Basic.ext <;>
    simp only [-eq_self, -iff_self, origin, direction, clock, point, line,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re,
      Gaussian.Cast.ofCoordinate_im, quarter] <;> ring1

/-- A positive original triangle gives its interior segment a nonzero direction. -/
theorem direction_nonzero (first second third : Canonical) (positive : 0 < determinant first second third) :
    direction second third ≠ 0 := by
  have displacement : third - second ≠ 0 := by
    intro zero
    have same := Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero
    have reading : determinant first second third = 0 := by
      rewrite [same]
      unfold determinant
      ring1
    exact positive.ne' reading
  have scale : Gaussian.Cast.Path.ofCoordinate (1 / 4) ≠ (0 : Canonical) := by
    intro zero
    have real := congrArg Gaussian.Basic.re zero
    change (1 / 4 : Fraction.Rational) = 0 at real
    exact (by decide : (1 / 4 : Fraction.Rational) ≠ 0) real
  exact Gaussian.Field.mul_ne_zero_direct scale displacement

/-- Every original unit parameter has three strictly positive directed side readings on the same triangle. -/
theorem strict (first second third : Canonical) (positive : 0 < determinant first second third)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    0 < determinant first second (line (origin first second third) (direction second third) time) ∧
      0 < determinant second third (line (origin first second third) (direction second third) time) ∧
        0 < determinant third first (line (origin first second third) (direction second third) time) := by
  have clockPositive := clock_bounds unit
  have complement : 0 < 1 - clock time := Arithmetic.sub_pos_direct clockPositive.2
  have readings := determinant_point first second third (1 / 2) (clock time)
  have firstPositive := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 1 / 2) clockPositive.1) positive
  have middlePositive := Arithmetic.mul_pos_direct
    (by decide : (0 : Fraction.Rational) < 1 - 1 / 2) positive
  have lastPositive := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 1 / 2) complement) positive
  have firstEq := congrArg (determinant first second) (point_eq first second third time)
  have middleEq := congrArg (determinant second third) (point_eq first second third time)
  have lastEq := congrArg (determinant third first) (point_eq first second third time)
  exact ⟨firstPositive.trans_eq (firstEq.trans readings.1).symm,
    middlePositive.trans_eq (middleEq.trans readings.2.1).symm,
    lastPositive.trans_eq (lastEq.trans readings.2.2).symm⟩

end Purelib.Geometry.Rational.Affine.Triangle.Interior
