module

public import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.Semiring.Normalization
import Purelib.Tactic.Ring

/-!
# Residual payment from a retained reciprocal-power anchor

The same nonzero Gaussian anchor supplies one reciprocal. Its actual
power residual and a polynomial variation bound pay the original finite
inverse-power model on a smaller rational square.
-/

public section

namespace Purelib.Riemann.Normalization.InverseRootPolynomial.Power

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Norm.Basic (normSq)

/-- A retained reciprocal anchor converts its power residual and radicand variation to an inverse-power residual.

The positive lower quadrance belongs to the same actual anchor. The
reciprocal is a supplied value with its original inverse identity, so the
bound neither chooses a root branch nor constructs another reciprocal.
-/
theorem inverse_seed_residual_le (power : Nat) (anchor inverse value center : Gaussian)
    (inverse_eq : inverse = anchor⁻¹) (lower residual variation : Coordinate)
    (lowerPositive : 0 < lower) (anchorLower : lower ≤ normSq anchor)
    (residualBound : normSq (anchor ^ power - center) ≤ residual)
    (variationBound : normSq (value - center) ≤ variation) :
    normSq (1 - value * inverse ^ power) ≤ 2 * (residual + variation) / lower ^ power := by
  have anchorPositive : 0 < normSq anchor := lowerPositive.trans_le anchorLower
  have anchorNonzero : anchor ≠ 0 := by
    intro zero
    have impossible := anchorPositive.trans_eq ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero)
    exact (lt_irrefl 0 impossible).elim
  have inverseIdentity : inverse * anchor = 1 := inverse_eq ▸
    Gaussian.Basic.Canonical.inv_mul_cancel anchor anchorNonzero
  have cleared : (1 - value * inverse ^ power) * anchor ^ power = anchor ^ power - value := by
    calc
      _ = anchor ^ power - value * (inverse * anchor) ^ power := by
        rw [Algebra.Semiring.Normalization.product_pow]
        ring1
      _ = _ := by rw [inverseIdentity, _root_.one_pow]; ring1
  have difference : anchor ^ power - value = (anchor ^ power - center) - (value - center) := by ring1
  have upper : normSq (anchor ^ power - value) ≤ 2 * (residual + variation) := by
    rw [difference]
    exact (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct residualBound variationBound) (by decide))
  have denominator : lower ^ power ≤ normSq (anchor ^ power) := by
    rw [Gaussian.Power.normSq_pow]
    exact Arithmetic.pow_le_pow_direct lowerPositive.le anchorLower power
  apply (Field.le_div_iff_pos (Arithmetic.pow_pos_direct lowerPositive power)).mpr
  calc
    normSq (1 - value * inverse ^ power) * lower ^ power ≤
        normSq (1 - value * inverse ^ power) * normSq (anchor ^ power) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct denominator (Gaussian.Norm.Basic.normSq_nonneg _)
    _ = normSq (anchor ^ power - value) :=
      (Gaussian.Norm.Basic.normSq_mul _ _).symm.trans (congrArg normSq cleared)
    _ ≤ 2 * (residual + variation) := upper

/-- The original positive radius cap clipped by the two scalar spatial-error payments. -/
@[expose] def seedRadius (cap target slope : Coordinate) : Coordinate :=
  min cap (min 1 (target / (2 * (slope + 1))))

/-- Positive cap and target with a nonnegative slope give a positive seed radius. -/
theorem seedRadius_positive {cap target slope : Coordinate} (capPositive : 0 < cap)
    (targetPositive : 0 < target) (slopeNonnegative : 0 ≤ slope) : 0 < seedRadius cap target slope :=
  Basic.lt_min capPositive (Basic.lt_min (by decide) (Field.div_pos_direct targetPositive
    (Arithmetic.mul_pos_direct (by decide)
      (Arithmetic.add_pos_of_nonneg_of_pos_direct slopeNonnegative (by decide)))))

/-- The paid radius stays below the original cap and the unit half-width. -/
theorem seedRadius_bounds (cap target slope : Coordinate) :
    seedRadius cap target slope ≤ cap ∧ seedRadius cap target slope ≤ 1 :=
  ⟨Basic.min_le_left _ _, (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)⟩

/-- The seed radius pays the same slope times the full centered-square displacement bound. -/
theorem seedRadius_payment {cap target slope : Coordinate} (capPositive : 0 < cap)
    (targetPositive : 0 < target) (slopeNonnegative : 0 ≤ slope) :
    slope * (2 * seedRadius cap target slope ^ 2) ≤ target := by
  let radius := seedRadius cap target slope
  have positive : 0 < radius := seedRadius_positive capPositive targetPositive slopeNonnegative
  have unit : radius ≤ 1 := (seedRadius_bounds cap target slope).2
  have square : radius ^ 2 ≤ radius := by
    calc
      radius ^ 2 = radius * radius := by ring1
      _ ≤ radius * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct unit positive.le
      _ = radius := Fraction.Field.mul_one_direct _
  have slopeShift : slope ≤ slope + 1 := (show slope = slope + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide))
  have denominatorPositive : 0 < 2 * (slope + 1) := Arithmetic.mul_pos_direct (by decide)
    (Arithmetic.add_pos_of_nonneg_of_pos_direct slopeNonnegative (by decide))
  have safe : radius ≤ target / (2 * (slope + 1)) :=
    (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  calc
    slope * (2 * radius ^ 2) = (2 * slope) * radius ^ 2 := by ring1
    _ ≤ (2 * slope) * radius := Arithmetic.mul_le_mul_of_nonneg_left_direct square
      (Arithmetic.mul_nonneg_direct (by decide) slopeNonnegative)
    _ ≤ (2 * (slope + 1)) * radius := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct slopeShift (by decide)) positive.le
    _ ≤ (2 * (slope + 1)) * (target / (2 * (slope + 1))) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct safe denominatorPositive.le
    _ = target := (Fraction.Field.mul_comm _ _).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne')

/-- Increasing the cap and target preserves the original seed-radius lower bound. -/
theorem seedRadius_mono {firstCap lastCap firstTarget lastTarget slope : Coordinate}
    (capOrder : firstCap ≤ lastCap) (targetOrder : firstTarget ≤ lastTarget)
    (slopeNonnegative : 0 ≤ slope) :
    seedRadius firstCap firstTarget slope ≤ seedRadius lastCap lastTarget slope := by
  have positive : 0 < 2 * (slope + 1) := Arithmetic.mul_pos_direct (by decide)
    (Arithmetic.add_pos_of_nonneg_of_pos_direct slopeNonnegative (by decide))
  exact Basic.min_le_min capOrder
    (Basic.min_le_min (Basic.le_refl _) (Field.divide_mono targetOrder positive))

/-- The retained seed radius satisfies its original scalar spatial-ratio bound. -/
theorem seedRadius_le_target (cap target slope : Coordinate) :
    seedRadius cap target slope ≤ target / (2 * (slope + 1)) :=
  (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)

end Purelib.Riemann.Normalization.InverseRootPolynomial.Power
