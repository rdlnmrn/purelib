module

public import Purelib.Data.Gaussian.Norm.Reciprocal
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Mixed difference of an affine reciprocal -/

public section

namespace Purelib.Data.Gaussian.Norm.Reciprocal

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_neg normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic

/-- Swapping the two affine displacements cancels the linear reciprocal terms.

The three original denominator values share a positive squared-norm
floor. Each weighted remainder retains the actual displacement to its own
corner. Their sum is of third order in simultaneous scaling of the two
displacements, including the cases where either displacement vanishes.
-/
theorem affine_mixed_normSq_le (base slope first last : Canonical) {floor : Rational}
    (positive : 0 < floor) (baseLower : floor ≤ normSq base)
    (firstLower : floor ≤ normSq (base + slope * first))
    (lastLower : floor ≤ normSq (base + slope * last)) :
    normSq (last * ((base + slope * first)⁻¹ - base⁻¹) -
      first * ((base + slope * last)⁻¹ - base⁻¹)) ≤
      2 * (normSq slope ^ 2 * floor⁻¹ ^ 3) * normSq first * normSq last * (normSq first + normSq last) := by
  let firstRemainder := (base + slope * first)⁻¹ - base⁻¹ + slope * first * base⁻¹ ^ 2
  let lastRemainder := (base + slope * last)⁻¹ - base⁻¹ + slope * last * base⁻¹ ^ 2
  have firstBound : normSq firstRemainder ≤ floor⁻¹ ^ 3 * (normSq slope * normSq first) ^ 2 := by
    have bound := quadratic_remainder_normSq_le positive baseLower firstLower
    rewrite [show base + slope * first - base = slope * first by ring1, normSq_mul] at bound
    exact bound
  have lastBound : normSq lastRemainder ≤ floor⁻¹ ^ 3 * (normSq slope * normSq last) ^ 2 := by
    have bound := quadratic_remainder_normSq_le positive baseLower lastLower
    rewrite [show base + slope * last - base = slope * last by ring1, normSq_mul] at bound
    exact bound
  have cancelled : last * ((base + slope * first)⁻¹ - base⁻¹) -
      first * ((base + slope * last)⁻¹ - base⁻¹) =
        last * firstRemainder + -(first * lastRemainder) := by
    dsimp only [firstRemainder, lastRemainder]
    ring1
  rw [cancelled]
  have estimate := Bounds.normSq_add_le_two (last * firstRemainder) (-(first * lastRemainder))
  rewrite [normSq_neg, normSq_mul, normSq_mul] at estimate
  exact estimate.trans ((mul_le_mul_of_nonneg_left_direct
    (add_le_add_direct (mul_le_mul_of_nonneg_left_direct firstBound (normSq_nonneg _))
      (mul_le_mul_of_nonneg_left_direct lastBound (normSq_nonneg _)))
      (by decide +kernel)).trans_eq (by ring1))

end Purelib.Data.Gaussian.Norm.Reciprocal

end
