module
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Cast

import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Tactic.Ring

open Purelib

open Purelib.Data.Gaussian.Cast

open Purelib.Data.Rat

/-!
# Rational affine lines

An affine line retains its Gaussian origin and direction and uses a rational
parameter. Its distance law and endpoint identities describe that same line.
-/

public section

namespace Purelib.Geometry.Rational.Affine

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order

/-- Affine parameterization `origin + t · direction`. -/
@[expose] def line (origin direction : Data.Gaussian.Basic.Canonical) (t :
  Fraction.Rational) : Data.Gaussian.Basic.Canonical :=
  origin + Path.ofCoordinate t * direction

/-- The squared distance between affine parameters is the direction quadrance times their squared difference. -/
theorem normSq_line_sub (origin direction : Data.Gaussian.Basic.Canonical)
  (first last : Fraction.Rational) :
    Data.Gaussian.Norm.Basic.normSq (line origin direction first -
      line origin direction last) =
      Data.Gaussian.Norm.Basic.normSq direction * (first - last) ^ 2 := by
  simp only [line, Data.Gaussian.Norm.Basic.normSq, Data.Gaussian.Basic.add_re,
    Data.Gaussian.Basic.add_im, Data.Gaussian.Basic.sub_re, Data.Gaussian.Basic.sub_im, Data.Gaussian.Basic.mul_re,
    Data.Gaussian.Basic.mul_im,
    Data.Gaussian.Cast.ofCoordinate_re, Data.Gaussian.Cast.ofCoordinate_im]
  ring1

/-- The zero parameter of an affine line is its starting point. -/
public theorem line_zero (start direction : Data.Gaussian.Basic.Canonical) :
  line start direction 0 = start := by
  change start + (0 : Data.Gaussian.Basic.Canonical) * direction = start
  rw [Data.Gaussian.Basic.zero_mul, _root_.add_zero]

/-- The unit parameter on the line from start to finish is the finish point. -/
public theorem line_one (start finish : Data.Gaussian.Basic.Canonical) :
  line start (finish - start) 1 = finish := by
  change start + (1 : Data.Gaussian.Basic.Canonical) * (finish - start) = finish
  rw [_root_.one_mul]
  ring1

/-- Reversing both original segment endpoints gives the same affine point at the reversed unit parameter. -/
theorem line_reverse (start finish : Basic.Canonical) (time : Fraction.Rational) :
    line finish (start - finish) time = line start (finish - start) (1 - time) := by
  apply Basic.ext
  · change finish.re + (time * (start.re - finish.re) - 0 * (start.im - finish.im)) =
      start.re + ((1 - time) * (finish.re - start.re) - 0 * (finish.im - start.im))
    ring1
  · change finish.im + (time * (start.im - finish.im) + 0 * (start.re - finish.re)) =
      start.im + ((1 - time) * (finish.im - start.im) + 0 * (finish.re - start.re))
    ring1

/-- Interpolating two actual points of the same original affine line gives its same interpolated scalar parameter.

The origin and direction remain supplied original values. All three
parameters may have either sign; no order, path normalization or new
point selection is needed.
-/
theorem line_interpolate (origin direction : Basic.Canonical) (first last time : Fraction.Rational) :
    line (line origin direction first) (line origin direction last - line origin direction first) time =
      line origin direction (first + time * (last - first)) := by
  apply Basic.ext
  all_goals
    simp only [line, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
      ofCoordinate_re, ofCoordinate_im]
    ring1

/-- The squared norm on the original segment is its weighted endpoint norm minus its nonnegative chord correction. -/
theorem normSq_line_interpolation (start finish : Basic.Canonical) (parameter : Fraction.Rational) :
    Norm.Basic.normSq (line start (finish - start) parameter) =
      (1 - parameter) * Norm.Basic.normSq start + parameter * Norm.Basic.normSq finish -
        parameter * (1 - parameter) * Norm.Basic.normSq (finish - start) := by
  simp only [line, Norm.Basic.normSq, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
    Basic.mul_re, Basic.mul_im, Data.Gaussian.Cast.ofCoordinate_re, Data.Gaussian.Cast.ofCoordinate_im]
  ring1

/-- Every point of an original closed affine segment retains a common endpoint squared-norm ceiling.

The rational parameter lies between zero and one. Its nonnegative weights
preserve the two original endpoint bounds, and the original chord correction
can only decrease the same segment point's squared norm. -/
theorem normSq_line_le {start finish : Basic.Canonical} {ceiling parameter : Fraction.Rational}
    (startBound : Norm.Basic.normSq start ≤ ceiling) (finishBound : Norm.Basic.normSq finish ≤ ceiling)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Norm.Basic.normSq (line start (finish - start) parameter) ≤ ceiling := by
  have oneSubNonnegative : 0 ≤ 1 - parameter := Arithmetic.sub_nonneg_direct upper
  have correctionNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct lower oneSubNonnegative) (Norm.Basic.normSq_nonneg (finish - start))
  rw [normSq_line_interpolation]
  calc
    _ ≤ (1 - parameter) * Norm.Basic.normSq start + parameter * Norm.Basic.normSq finish := by
      have remove := Arithmetic.sub_le_sub_left_direct correctionNonnegative
        ((1 - parameter) * Norm.Basic.normSq start + parameter * Norm.Basic.normSq finish)
      have subtractZero : ((1 - parameter) * Norm.Basic.normSq start + parameter * Norm.Basic.normSq finish) - 0 =
          (1 - parameter) * Norm.Basic.normSq start + parameter * Norm.Basic.normSq finish := by ring1
      rw [subtractZero] at remove
      exact remove
    _ ≤ (1 - parameter) * ceiling + parameter * ceiling :=
      Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct startBound oneSubNonnegative)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct finishBound lower)
    _ = ceiling := by ring1

end Purelib.Geometry.Rational.Affine
