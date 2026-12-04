module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Exact product differences on the original rational circle

The original three circle points retain their positive stereographic
denominators. Their product comparison clears only these denominators, so
it remains valid when a restoring chart would have a pole.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order

/-- Three actual unit-circle points have a pole-free, denominator-cleared squared product difference.

Only the original positive circle denominators occur. In particular, the
identity requires no nonzero hypothesis on one minus the two factors'
parameter product.
-/
theorem product_difference_normSq (coarse first second : Rational) :
    ((circle 1).point coarse - (circle 1).point first * (circle 1).point second).normSq *
      ((coarse ^ 2 + 1) * (first ^ 2 + 1) * (second ^ 2 + 1)) =
        4 * (coarse * (1 - first * second) - (first + second)) ^ 2 := by
  let denominator := (coarse ^ 2 + 1) * (first ^ 2 + 1) * (second ^ 2 + 1)
  let numerator : Canonical :=
    ⟨(1 - coarse ^ 2) * (first ^ 2 + 1) * (second ^ 2 + 1) -
        (coarse ^ 2 + 1) * ((1 - first ^ 2) * (1 - second ^ 2) - (2 * first) * (2 * second)),
      (2 * coarse) * (first ^ 2 + 1) * (second ^ 2 + 1) -
        (coarse ^ 2 + 1) * ((1 - first ^ 2) * (2 * second) + (2 * first) * (1 - second ^ 2))⟩
  have cleared :
      ((circle 1).point coarse - (circle 1).point first * (circle 1).point second) *
        (⟨denominator, 0⟩ : Canonical) = numerator := by
    apply Gaussian.Basic.ext
    · change (_ - (_ * _ - _ * _)) * denominator - _ * 0 = _
      calc
        _ = (((circle 1).point coarse).re * (coarse ^ 2 + 1)) *
              (first ^ 2 + 1) * (second ^ 2 + 1) -
            (coarse ^ 2 + 1) *
              ((((circle 1).point first).re * (first ^ 2 + 1)) *
                  (((circle 1).point second).re * (second ^ 2 + 1)) -
                (((circle 1).point first).im * (first ^ 2 + 1)) *
                  (((circle 1).point second).im * (second ^ 2 + 1))) := by
          dsimp only [denominator]
          ring1
        _ = _ := by
          rewrite [(point_coordinates coarse).1, (point_coordinates first).1,
            (point_coordinates second).1, (point_coordinates first).2, (point_coordinates second).2]
          rfl
    · change _ * 0 + (_ - (_ * _ + _ * _)) * denominator = _
      calc
        _ = (((circle 1).point coarse).im * (coarse ^ 2 + 1)) *
              (first ^ 2 + 1) * (second ^ 2 + 1) -
            (coarse ^ 2 + 1) *
              ((((circle 1).point first).re * (first ^ 2 + 1)) *
                  (((circle 1).point second).im * (second ^ 2 + 1)) +
                (((circle 1).point first).im * (first ^ 2 + 1)) *
                  (((circle 1).point second).re * (second ^ 2 + 1))) := by
          dsimp only [denominator]
          ring1
        _ = _ := by
          rewrite [(point_coordinates coarse).2, (point_coordinates first).1,
            (point_coordinates second).2, (point_coordinates first).2, (point_coordinates second).1]
          rfl
  have positive (time : Rational) : 0 < time ^ 2 + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.sq_nonneg_direct _) (by decide)
  have denominatorPositive : 0 < denominator :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (positive coarse) (positive first)) (positive second)
  have norm := congrArg Canonical.normSq cleared
  rewrite [Canonical.normSq_mul] at norm
  change _ * (denominator * denominator + 0 * 0) = numerator.normSq at norm
  have numeratorNorm : numerator.normSq =
      4 * (coarse * (1 - first * second) - (first + second)) ^ 2 * denominator := by
    dsimp only [numerator, denominator, Canonical.normSq]
    ring1
  apply Fraction.Field.mul_right_cancel_of_ne denominatorPositive.ne'
  calc
    _ = numerator.normSq := (show _ = _ * (denominator * denominator + 0 * 0) by ring1).trans norm
    _ = _ := numeratorNorm

/-- The original three-point product difference is bounded by its genuine cleared parameter error. -/
theorem product_difference_normSq_le (coarse first second : Rational) :
    ((circle 1).point coarse - (circle 1).point first * (circle 1).point second).normSq ≤
      4 * (coarse * (1 - first * second) - (first + second)) ^ 2 := by
  have lower (time : Rational) : 1 ≤ time ^ 2 + 1 := by
    exact Arithmetic.add_le_add_direct
      (Arithmetic.sq_nonneg_direct _) (Fraction.Order.Basic.le_refl 1)
  have firstProduct : 1 ≤ (coarse ^ 2 + 1) * (first ^ 2 + 1) := by
    have bound := Arithmetic.mul_le_mul_direct (lower coarse) (lower first)
      (show (0 : Rational) ≤ 1 by decide) ((show (0 : Rational) ≤ 1 by decide).trans (lower coarse))
    exact (show (1 : Rational) = 1 * 1 by ring1).trans_le bound
  have product : 1 ≤ (coarse ^ 2 + 1) * (first ^ 2 + 1) * (second ^ 2 + 1) := by
    have bound := Arithmetic.mul_le_mul_direct firstProduct (lower second)
      (show (0 : Rational) ≤ 1 by decide) ((show (0 : Rational) ≤ 1 by decide).trans firstProduct)
    exact (show (1 : Rational) = 1 * 1 by ring1).trans_le bound
  calc
    _ = _ * 1 := (Fraction.Field.mul_one_direct _).symm
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct product (Canonical.normSq_nonneg _)
    _ = _ := product_difference_normSq _ _ _

end Purelib.RationalFunctions.Curve.Canonical.Circle
