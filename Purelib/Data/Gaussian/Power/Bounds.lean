module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast
public import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

open Purelib.Data.Rat.Fraction.Order

@[expose] public section

/-!
# Constructive finite variation bounds for powers and quotients

These core estimates use only displayed Gaussian rationals and finite induction on
the exponent.  They are the quantitative kernel for constant local models of
`x^k/y` on a prepared hyperelliptic continuation cell.
-/

namespace Purelib.Data.Gaussian.Power.Bounds.ApproximationQuotientVariation

open Purelib.Data.Rat in
/-- Compute the recursive squared-distance coefficient for a Gaussian natural power on a bounded disk.

Start at zero. At a successor exponent, double the sum of the preceding slope times the radius and the corresponding
radius power; the same recurrence controls squared displacement of natural powers. -/
def powerSlope (radiusSq : Fraction.Rational) :
  Nat -> Fraction.Rational
  | 0 => 0
  | exponent + 1 =>
      2 * (powerSlope radiusSq exponent * radiusSq +
        radiusSq ^ exponent)

open Purelib.Data.Gaussian
open Purelib.Data.Rat
/-- A nonnegative disk norm bound makes every recursive power slope nonnegative. -/
theorem powerSlope_nonnegative {radiusSq :
  Fraction.Rational}
    (radiusNonnegative : 0 <= radiusSq) : forall exponent,
    0 <= powerSlope radiusSq exponent
  | 0 => le_rfl
  | exponent + 1 =>
      Arithmetic.mul_nonneg_direct (by decide)
        (add_nonneg
          (Arithmetic.mul_nonneg_direct
            (powerSlope_nonnegative radiusNonnegative
              exponent)
            radiusNonnegative)
          (Arithmetic.pow_nonneg_direct radiusNonnegative
            exponent))

/-- Endpoint squared norms bounded by a nonnegative radius give the retained power-slope bound on displacement of their
powers. -/
theorem normSq_pow_sub_pow_le {radiusSq :
  Fraction.Rational}
    (radiusNonnegative : 0 <= radiusSq) : forall (exponent : Nat)
    {left right : Basic.Canonical}, Norm.Basic.normSq left <= radiusSq ->
    Norm.Basic.normSq right <= radiusSq ->
    Norm.Basic.normSq (left ^ exponent - right ^ exponent) <=
      powerSlope radiusSq exponent * Norm.Basic.normSq (left -
        right)
  | 0, left, right, leftBound, rightBound => by
      rw [pow_zero, pow_zero, _root_.sub_self, Norm.Basic.normSq_zero]
      exact Arithmetic.mul_nonneg_direct
        (powerSlope_nonnegative radiusNonnegative 0)
        (Norm.Basic.normSq_nonneg (left - right))
  | exponent + 1, left, right, leftBound, rightBound => by
      have previous := normSq_pow_sub_pow_le
        radiusNonnegative exponent
        leftBound rightBound
      have rightPowerBound : Norm.Basic.normSq (right ^ exponent) <=
          radiusSq ^ exponent := by
        rw [normSq_pow]
        exact Arithmetic.pow_le_pow_direct
          (Norm.Basic.normSq_nonneg right) rightBound exponent
      have identity :
          left ^ (exponent + 1) - right ^ (exponent + 1) =
            (left ^ exponent - right ^ exponent) * left +
              right ^ exponent * (left - right) := by
        rw [pow_succ, pow_succ]
        apply Basic.ext <;>
          simp only [Basic.sub_re, Basic.sub_im, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im] <;>
          ring1
      rw [identity]
      calc
        Norm.Basic.normSq ((left ^ exponent - right ^ exponent) * left +
            right ^ exponent * (left - right)) <=
            2 *
              (Norm.Basic.normSq ((left ^ exponent - right ^ exponent) * left) +
                Norm.Basic.normSq (right ^ exponent * (left - right))) :=
          Norm.Bounds.normSq_add_le_two _ _
        _ = 2 *
              (Norm.Basic.normSq (left ^ exponent - right ^ exponent) * Norm.Basic.normSq
                left +
                Norm.Basic.normSq (right ^ exponent) * Norm.Basic.normSq (left - right)) :=
                  by
          rw [Norm.Basic.normSq_mul, Norm.Basic.normSq_mul]
        _ <= 2 *
              ((powerSlope radiusSq exponent *
                Norm.Basic.normSq
                (left - right)) *
                  radiusSq +
                radiusSq ^ exponent * Norm.Basic.normSq (left - right)) := by
          apply Arithmetic.mul_le_mul_of_nonneg_left_direct
          · exact add_le_add
              (Arithmetic.mul_le_mul_direct previous leftBound
                (Norm.Basic.normSq_nonneg left)
                (Arithmetic.mul_nonneg_direct
                  (powerSlope_nonnegative radiusNonnegative exponent)
                  (Norm.Basic.normSq_nonneg (left - right))))
              (Arithmetic.mul_le_mul_of_nonneg_right_direct
                rightPowerBound (Norm.Basic.normSq_nonneg (left - right)))
          · decide
        _ = powerSlope radiusSq (exponent + 1) *
          Norm.Basic.normSq
          (left - right) := by
          simp only [powerSlope]
          ring1
end Purelib.Data.Gaussian.Power.Bounds.ApproximationQuotientVariation

end

@[expose] public section

/-!
# Riemann compatibility facade for finite quotient variation

The constructive Gaussian-rational estimates now live in the arithmetic core,
where progressive division can use them without importing the Riemann layer.
These declarations preserve the established Riemann names for downstream
modules without duplicating their proof bodies.
-/

namespace Purelib.Data.Gaussian.Power.Bounds.IntegrationQuotientVariation

open Purelib.Data.Rat in
/-- Compute the recursive squared-distance coefficient for a Gaussian natural power on a bounded disk.

Start at zero. At a successor exponent, double the sum of the preceding slope times the radius and the corresponding
radius power; the same recurrence controls squared displacement of natural powers. -/
abbrev powerSlope (radiusSq : Fraction.Rational)
  (exponent : Nat) : Fraction.Rational :=
  ApproximationQuotientVariation.powerSlope radiusSq exponent

open Purelib.Data.Gaussian
open Purelib.Data.Rat
/-- A nonnegative disk norm bound makes every recursive power slope nonnegative. -/
theorem powerSlope_nonnegative {radiusSq :
  Fraction.Rational}
    (radiusNonnegative : 0 <= radiusSq) (exponent : Nat) :
    0 <= powerSlope radiusSq exponent :=
  ApproximationQuotientVariation.powerSlope_nonnegative
    radiusNonnegative exponent

/-- Endpoint squared norms bounded by a nonnegative radius give the retained power-slope bound on displacement of their
powers. -/
theorem normSq_pow_sub_pow_le {radiusSq :
  Fraction.Rational}
    (radiusNonnegative : 0 <= radiusSq) (exponent : Nat)
    {left right : Basic.Canonical} (leftBound : Norm.Basic.normSq left <= radiusSq)
    (rightBound : Norm.Basic.normSq right <= radiusSq) :
    Norm.Basic.normSq (left ^ exponent - right ^ exponent) <=
      powerSlope radiusSq exponent * Norm.Basic.normSq (left -
        right)
        :=
  ApproximationQuotientVariation.normSq_pow_sub_pow_le
    radiusNonnegative exponent leftBound rightBound
end Purelib.Data.Gaussian.Power.Bounds.IntegrationQuotientVariation

end

public section

namespace Purelib.Data.Gaussian.Power.Bounds

open Purelib
open Purelib.Data
open Purelib.Data.Rat

/-- The squared-distance coefficient for reciprocal powers on a bounded disk with a positive quadrance floor.

The original finite power slope controls denominator movement. Its twice
value is divided by the square of the retained lower power quadrance,
without choosing roots or replacing either original denominator.
-/
@[expose] def inverseSlope (radiusSq lowerSq : Fraction.Rational) (exponent : Nat) : Fraction.Rational :=
  2 * ApproximationQuotientVariation.powerSlope radiusSq exponent / (lowerSq ^ exponent * lowerSq ^ exponent)

/-- A nonnegative disk bound and positive lower quadrance give a nonnegative reciprocal-power slope. -/
theorem inverseSlope_nonnegative {radiusSq lowerSq : Fraction.Rational}
    (radiusNonnegative : 0 ≤ radiusSq) (lowerPositive : 0 < lowerSq) (exponent : Nat) :
    0 ≤ inverseSlope radiusSq lowerSq exponent :=
  Fraction.Order.Field.div_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct (by decide)
      (ApproximationQuotientVariation.powerSlope_nonnegative radiusNonnegative exponent))
    (Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.pow_nonneg_direct lowerPositive.le exponent)
      (Order.Arithmetic.pow_nonneg_direct lowerPositive.le exponent))

/-- Original reciprocal powers obey the retained disk slope when both inputs meet the same positive quadrance floor.

The actual powers supply both quotient denominators. Finite power movement
and the original lower quadrances pay the same quotient variation bound,
including exponent zero. The resulting coefficient keeps the displayed
disk bound, lower floor and exponent.
-/
theorem normSq_inv_sub_inv_le {radiusSq lowerSq : Fraction.Rational}
    (radiusNonnegative : 0 ≤ radiusSq) (lowerPositive : 0 < lowerSq) (exponent : Nat)
    {left right : Gaussian.Basic.Canonical}
    (leftBound : Gaussian.Norm.Basic.normSq left ≤ radiusSq)
    (rightBound : Gaussian.Norm.Basic.normSq right ≤ radiusSq)
    (leftLower : lowerSq ≤ Gaussian.Norm.Basic.normSq left)
    (rightLower : lowerSq ≤ Gaussian.Norm.Basic.normSq right) :
    Gaussian.Norm.Basic.normSq ((left ^ exponent)⁻¹ - (right ^ exponent)⁻¹) ≤
      inverseSlope radiusSq lowerSq exponent * Gaussian.Norm.Basic.normSq (left - right) := by
  have powerLower : 0 < lowerSq ^ exponent := Order.Arithmetic.pow_pos_direct lowerPositive exponent
  have firstLower : lowerSq ^ exponent ≤ Gaussian.Norm.Basic.normSq (left ^ exponent) := by
    rw [Gaussian.Power.normSq_pow]
    exact Order.Arithmetic.pow_le_pow_direct lowerPositive.le leftLower exponent
  have secondLower : lowerSq ^ exponent ≤ Gaussian.Norm.Basic.normSq (right ^ exponent) := by
    rw [Gaussian.Power.normSq_pow]
    exact Order.Arithmetic.pow_le_pow_direct lowerPositive.le rightLower exponent
  have leftPowNonzero : left ^ exponent ≠ 0 := fun zero => by
    have zeroNorm : Gaussian.Norm.Basic.normSq (left ^ exponent) = 0 := by
      rw [zero, Gaussian.Norm.Basic.normSq_zero]
    exact (powerLower.trans_le firstLower).ne' zeroNorm
  have rightPowNonzero : right ^ exponent ≠ 0 := fun zero => by
    have zeroNorm : Gaussian.Norm.Basic.normSq (right ^ exponent) = 0 := by
      rw [zero, Gaussian.Norm.Basic.normSq_zero]
    exact (powerLower.trans_le secondLower).ne' zeroNorm
  have powers := ApproximationQuotientVariation.normSq_pow_sub_pow_le
    radiusNonnegative exponent rightBound leftBound
  rw [Gaussian.Norm.Bounds.normSq_sub_symm right left] at powers
  have diffEq : (left ^ exponent)⁻¹ - (right ^ exponent)⁻¹ =
      (left ^ exponent)⁻¹ * (right ^ exponent - left ^ exponent) * (right ^ exponent)⁻¹ := by
    simpa only [Gaussian.Field.inv_eq] using
      Gaussian.Field.inverse_sub_inverse_direct leftPowNonzero rightPowNonzero
  have denomLower : lowerSq ^ exponent * lowerSq ^ exponent ≤
      Gaussian.Norm.Basic.normSq (left ^ exponent) * Gaussian.Norm.Basic.normSq (right ^ exponent) :=
    Order.Arithmetic.mul_le_mul_direct firstLower secondLower powerLower.le (powerLower.le.trans firstLower)
  have denomPos : 0 < lowerSq ^ exponent * lowerSq ^ exponent :=
    Order.Arithmetic.mul_pos_direct powerLower powerLower
  have normEq : Gaussian.Norm.Basic.normSq ((left ^ exponent)⁻¹ - (right ^ exponent)⁻¹) =
      Gaussian.Norm.Basic.normSq (right ^ exponent - left ^ exponent) /
        (Gaussian.Norm.Basic.normSq (left ^ exponent) * Gaussian.Norm.Basic.normSq (right ^ exponent)) := by
    rw [diffEq, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul,
      Gaussian.Field.inv_eq, Gaussian.Field.inv_eq,
      Gaussian.Field.normSq_inv (left ^ exponent) leftPowNonzero,
      Gaussian.Field.normSq_inv (right ^ exponent) rightPowNonzero,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    ring1
  have divLe : Gaussian.Norm.Basic.normSq (right ^ exponent - left ^ exponent) /
      (Gaussian.Norm.Basic.normSq (left ^ exponent) * Gaussian.Norm.Basic.normSq (right ^ exponent)) ≤
      (ApproximationQuotientVariation.powerSlope radiusSq exponent * Gaussian.Norm.Basic.normSq (left - right)) /
        (lowerSq ^ exponent * lowerSq ^ exponent) := by
    have step1 : Gaussian.Norm.Basic.normSq (right ^ exponent - left ^ exponent) /
        (Gaussian.Norm.Basic.normSq (left ^ exponent) * Gaussian.Norm.Basic.normSq (right ^ exponent)) ≤
        Gaussian.Norm.Basic.normSq (right ^ exponent - left ^ exponent) /
          (lowerSq ^ exponent * lowerSq ^ exponent) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      exact Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Fraction.Order.Field.inv_le_inv_of_pos_direct denomPos denomLower)
        (Gaussian.Norm.Basic.normSq_nonneg _)
    have step2 : Gaussian.Norm.Basic.normSq (right ^ exponent - left ^ exponent) /
        (lowerSq ^ exponent * lowerSq ^ exponent) ≤
        (ApproximationQuotientVariation.powerSlope radiusSq exponent * Gaussian.Norm.Basic.normSq (left - right)) /
          (lowerSq ^ exponent * lowerSq ^ exponent) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      exact Order.Arithmetic.mul_le_mul_of_nonneg_right_direct powers
        (Fraction.Order.Field.inv_pos_direct denomPos).le
    exact step1.trans step2
  have factorNonneg :
      0 ≤ (ApproximationQuotientVariation.powerSlope radiusSq exponent * Gaussian.Norm.Basic.normSq (left - right)) /
        (lowerSq ^ exponent * lowerSq ^ exponent) :=
    Fraction.Order.Field.div_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct
        (ApproximationQuotientVariation.powerSlope_nonnegative radiusNonnegative exponent)
        (Gaussian.Norm.Basic.normSq_nonneg _)) denomPos.le
  have doubleLe :
      (ApproximationQuotientVariation.powerSlope radiusSq exponent * Gaussian.Norm.Basic.normSq (left - right)) /
        (lowerSq ^ exponent * lowerSq ^ exponent) ≤
      inverseSlope radiusSq lowerSq exponent * Gaussian.Norm.Basic.normSq (left - right) := by
    have eq2 : inverseSlope radiusSq lowerSq exponent * Gaussian.Norm.Basic.normSq (left - right) =
        2 * ((ApproximationQuotientVariation.powerSlope radiusSq exponent * Gaussian.Norm.Basic.normSq (left - right)) /
          (lowerSq ^ exponent * lowerSq ^ exponent)) := by
      unfold inverseSlope
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [eq2]
    exact (show _ = 1 * ((ApproximationQuotientVariation.powerSlope radiusSq exponent *
        Gaussian.Norm.Basic.normSq (left - right)) / (lowerSq ^ exponent * lowerSq ^ exponent)) by ring1).trans_le
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Fraction.Rational) ≤ 2) factorNonneg)
  exact normEq.trans_le (divLe.trans doubleLe)

end Purelib.Data.Gaussian.Power.Bounds

public section

namespace Purelib.Data.Gaussian.Power.Bounds

open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Fraction.Order

/-- The imaginary square of a natural power is controlled by the original imaginary square.

The existing power-displacement coefficient compares the point with its
actual real-axis projection in the same disk. The real projection's power
has zero imaginary coordinate; no angle or exact root is introduced.
-/
theorem imaginary_pow_sq_le {point : Basic.Canonical} {radiusSq : Fraction.Rational}
    (radiusNonnegative : 0 ≤ radiusSq) (exponent : Nat)
    (bounded : Norm.Basic.normSq point ≤ radiusSq) :
    (point ^ exponent).im ^ 2 ≤
      ApproximationQuotientVariation.powerSlope radiusSq exponent * point.im ^ 2 := by
  let real : Basic.Canonical := ⟨point.re, 0⟩
  have realBound : Norm.Basic.normSq real ≤ radiusSq := by
    calc
      Norm.Basic.normSq real = point.re ^ 2 := by
        change point.re ^ 2 + (0 : Fraction.Rational) ^ 2 = point.re ^ 2
        ring1
      _ = point.re ^ 2 + 0 := by ring1
      _ ≤ point.re ^ 2 + point.im ^ 2 :=
        Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) (Arithmetic.sq_nonneg_direct _)
      _ = Norm.Basic.normSq point := rfl
      _ ≤ radiusSq := bounded
  have realPower : (real ^ exponent).im = 0 :=
    congrArg Basic.im (Power.realAxis_pow point.re exponent)
  have imaginaryDifference : ((point ^ exponent).im - (real ^ exponent).im) ^ 2 = (point ^ exponent).im ^ 2 :=
    (congrArg (fun value : Fraction.Rational => ((point ^ exponent).im - value) ^ 2) realPower).trans (by ring1)
  have coordinate := imaginaryDifference.symm.trans_le
    (Norm.Coordinates.im_sub_sq_le_basic_normSq (point ^ exponent) (real ^ exponent))
  have difference : Norm.Basic.normSq (point - real) = point.im ^ 2 := by
    change (point.re - point.re) ^ 2 + (point.im - 0) ^ 2 = point.im ^ 2
    ring1
  exact coordinate.trans ((ApproximationQuotientVariation.normSq_pow_sub_pow_le
    radiusNonnegative exponent bounded realBound).trans_eq
      (congrArg (fun value : Fraction.Rational =>
        ApproximationQuotientVariation.powerSlope radiusSq exponent * value) difference))

/-- Perpendicular unit power targets force a quantitative imaginary product at the actual observations.

Both displayed observations have squared power residual at most one over
32. Their retained unit targets have product with imaginary square one.
The result concerns those same finite observations, not ideal roots.
-/
theorem imaginary_mul_conj_pow_lower {first last firstTarget lastTarget : Basic.Canonical}
    (exponent : Nat) (firstUnit : Norm.Basic.normSq firstTarget = 1)
    (lastUnit : Norm.Basic.normSq lastTarget = 1)
    (perpendicular : (firstTarget * Basic.conj lastTarget).im ^ 2 = 1)
    (firstResidual : Norm.Basic.normSq (first ^ exponent - firstTarget) ≤ (1 / 32 : Fraction.Rational))
    (lastResidual : Norm.Basic.normSq (last ^ exponent - lastTarget) ≤ (1 / 32 : Fraction.Rational)) :
    (1 / 4 : Fraction.Rational) ≤ ((first * Basic.conj last) ^ exponent).im ^ 2 := by
  let product := (first * Basic.conj last) ^ exponent
  let target := firstTarget * Basic.conj lastTarget
  have productPower : product = first ^ exponent * Basic.conj (last ^ exponent) := by
    dsimp only [product]
    rw [mul_pow, Power.conj_pow]
  have lastPower : Norm.Basic.normSq (last ^ exponent) ≤ 3 := by
    have identity : last ^ exponent = (last ^ exponent - lastTarget) + lastTarget := by
      apply Basic.ext <;> simp only [Basic.sub_re, Basic.sub_im, Basic.add_re, Basic.add_im] <;> ring1
    calc
      Norm.Basic.normSq (last ^ exponent) = Norm.Basic.normSq ((last ^ exponent - lastTarget) + lastTarget) :=
        congrArg Norm.Basic.normSq identity
      _ ≤ 2 * (Norm.Basic.normSq (last ^ exponent - lastTarget) + Norm.Basic.normSq lastTarget) :=
        Norm.Bounds.normSq_add_le_two _ _
      _ ≤ 2 * ((1 / 32 : Fraction.Rational) + 1) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct lastResidual lastUnit.le) (by decide)
      _ ≤ 3 := by
        change (2 : Fraction.Rational) * (1 / ((32 : Nat) : Fraction.Rational) + 1) ≤ 3
        rewrite [Fraction.Cast.natCast_eq_fromInt 32]
        decide
  have difference : product - target =
      (first ^ exponent - firstTarget) * Basic.conj (last ^ exponent) +
        firstTarget * Basic.conj (last ^ exponent - lastTarget) := by
    rw [productPower]
    dsimp only [target]
    apply Basic.ext <;>
      simp only [Basic.conj, Basic.mul_re, Basic.mul_im, Basic.add_re, Basic.add_im,
        Basic.sub_re, Basic.sub_im] <;> ring1
  have residual : Norm.Basic.normSq (product - target) ≤ (1 / 4 : Fraction.Rational) := by
    rw [difference]
    calc
      _ ≤ 2 *
          (Norm.Basic.normSq ((first ^ exponent - firstTarget) * Basic.conj (last ^ exponent)) +
            Norm.Basic.normSq (firstTarget * Basic.conj (last ^ exponent - lastTarget))) :=
        Norm.Bounds.normSq_add_le_two _ _
      _ = 2 * (Norm.Basic.normSq (first ^ exponent - firstTarget) * Norm.Basic.normSq (last ^ exponent) +
          Norm.Basic.normSq firstTarget * Norm.Basic.normSq (last ^ exponent - lastTarget)) := by
        rw [Norm.Basic.normSq_mul, Norm.Basic.normSq_mul, Norm.Basic.normSq_conj, Norm.Basic.normSq_conj]
      _ ≤ 2 * ((1 / 32 : Fraction.Rational) * 3 + 1 * (1 / 32 : Fraction.Rational)) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct
            ((Arithmetic.mul_le_mul_of_nonneg_right_direct firstResidual
              (Norm.Basic.normSq_nonneg _)).trans
                (Arithmetic.mul_le_mul_of_nonneg_left_direct lastPower
                  (by
                    change (0 : Fraction.Rational) ≤ 1 / ((32 : Nat) : Fraction.Rational)
                    rewrite [Fraction.Cast.natCast_eq_fromInt 32]
                    decide)))
            ((Arithmetic.mul_le_mul_of_nonneg_left_direct lastResidual
              (Norm.Basic.normSq_nonneg _)).trans_eq
                (congrArg (fun value : Fraction.Rational => value * (1 / 32)) firstUnit))) (by decide)
      _ = 1 / 4 := by
        change (2 : Fraction.Rational) *
          (1 / ((32 : Nat) : Fraction.Rational) * 3 + 1 * (1 / ((32 : Nat) : Fraction.Rational))) = 1 / 4
        rewrite [Fraction.Cast.natCast_eq_fromInt 32]
        decide
  have coordinate := Norm.Bounds.projection_sq_le_normSq_mul (⟨0, 1⟩ : Basic.Canonical) (product - target)
  have error : (product.im - target.im) ^ 2 ≤ (1 / 4 : Fraction.Rational) := by
    change (0 * (product - target).re + 1 * (product - target).im) ^ 2 ≤
      (0 * 0 + 1 * 1) * Norm.Basic.normSq (product - target) at coordinate
    have clean : (product.im - target.im) ^ 2 ≤ Norm.Basic.normSq (product - target) := by
      simpa only [zero_mul, one_mul, zero_add, Basic.sub_im] using coordinate
    exact clean.trans residual
  have triangle : target.im ^ 2 ≤ 2 * (product.im ^ 2 + (product.im - target.im) ^ 2) := by
    apply Arithmetic.le_of_sub_nonneg_direct
    calc
      0 ≤ (product.im + (product.im - target.im)) ^ 2 := Arithmetic.sq_nonneg_direct _
      _ = 2 * (product.im ^ 2 + (product.im - target.im) ^ 2) - target.im ^ 2 := by ring1
  have total : (1 : Fraction.Rational) ≤ 2 * (product.im ^ 2 + (1 / 4 : Fraction.Rational)) :=
    (Eq.mp (congrArg (fun value : Fraction.Rational =>
      value ≤ 2 * (product.im ^ 2 + (product.im - target.im) ^ 2)) perpendicular) triangle).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) error) (by decide))
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := (2 : Fraction.Rational)) _ (by decide)
  calc
    (1 / 4 : Fraction.Rational) * 2 = 1 - 2 * (1 / 4 : Fraction.Rational) := by decide
    _ ≤ 2 * (product.im ^ 2 + (1 / 4 : Fraction.Rational)) - 2 * (1 / 4 : Fraction.Rational) :=
      Arithmetic.sub_le_sub_right_direct total _
    _ = product.im ^ 2 * 2 := by ring1

end Purelib.Data.Gaussian.Power.Bounds

end
