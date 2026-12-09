module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Enclosure.Ball.Apart
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Process.Basic
public import Purelib.Approximation.Gaussian.Process.Gamma.Inverse
public import Purelib.Approximation.Gaussian.Process.Normalization.Basic
public import Purelib.Data.CCL.Encoding.Padding.Residual
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.Constants.Inverse
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Power
public import Purelib.Data.Gaussian.Power.Gamma
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Process.Based
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Field.Inverse
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Gaussian.Basic (Canonical)

open Purelib

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Enclosure

open Purelib.Approximation.Gaussian.Process.Apart

open Purelib.Approximation.Gaussian

open Purelib.Approximation.Gaussian.Process.Gamma

open Purelib.Approximation.Gaussian.Process.Normalization.Basic

open Purelib.Data.CCL.Encoding.Padding

open Purelib.Data.Gaussian

open Purelib.Data.Gaussian.Constants

open Purelib.Data.Gaussian.Power

open Purelib.Data.Rat

open Purelib.Data.Rat.Fraction

section
@[expose] public section

/-! Affine inverse readings and loop bounds on a separated gamma-normalized residual. -/

namespace Purelib.Approximation.Gaussian.Process.Gamma.Inverse.Scale

/-- Divide the inverse tail by the unary scale already emitted. -/
def normalizedInverseProcess
    (residual : Process) (base : residual.State)
    (certificate : Ball.Apart
      (residual.ball base)) (count : Nat) : Process :=
  (normalizedChart residual base certificate count).inverseAffine

/-- Start the affine inverse on the very residual state whose ball was separated. -/
def normalizedInverseInitial (residual : Process) (base : residual.State)
    (certificate : Ball.Apart (residual.ball base)) (count : Nat) :
    (normalizedInverseProcess residual base certificate count).State :=
  Process.Based.BasedState.initial residual base

/-- Every candidate of the normalized inverse chart is an exact scaled post-sector inverse of one nonzero residual
admitted at the retained base. The scale records precisely the unary padding already emitted. -/
theorem normalizedInverse_candidate_semantics
    (residual : Process) (base : residual.State)
    (certificate : Ball.Apart
      (residual.ball base)) (count : Nat)
    {state : (normalizedInverseProcess residual base certificate
      count).State}
    {value : Canonical}
    (possible : (normalizedInverseProcess residual base certificate
      count).Possible
      state value) :
    ∃ residualValue : Canonical,
      residual.Possible base residualValue ∧
      residualValue ≠ 0 ∧
      value = (Power.natPow Canonical.gamma count)⁻¹ * (Canonical.gamma *
        residualValue)⁻¹ := by
  obtain ⟨z, possible, image⟩ := possible
  have atBase := state.persists possible
  have positive := certificate.positive.trans_le (certificate.lower (residual.possible_inside atBase))
  have nonzero : z ≠ 0 := fun zero => positive.ne' (zero ▸ Norm.Basic.normSq_zero)
  refine ⟨z, atBase, nonzero, ?_⟩
  rw [image, Homography.DenominatorFloor.invert_value, Power.natPow_succ, Data.Gaussian.Basic.mul_assoc]
  exact Algebra.Field.Inverse.inverse_product (Power.natPow_ne_zero_direct _ Inverse.gamma_ne _)
    (Field.mul_ne_zero_direct Inverse.gamma_ne nonzero)

/-- A residual upper quadrance gives a positive floor for every normalized inverse candidate.

The floor is `1 / (2^(count + 1) * upper)`. -/
def normalizedInversePossibleApart
    (residual : Process) (base : residual.State)
    (certificate : Ball.Apart
      (residual.ball base)) (count : Nat) (upper : Rational)
    (upperBound : ∀ {value : Canonical}, residual.Possible base value →
      Norm.Basic.normSq value ≤ upper) :
    Possible.PossibleApart (normalizedInverseProcess residual base
      certificate count) := by
  let power : Rational := (2 : Rational) ^ (count + 1)
  let lowerSq : Rational := (power * upper)⁻¹
  rcases residual.witness base with ⟨displayed, displayedPossible⟩
  have displayedLower := certificate.lower
    (residual.possible_inside displayedPossible)
  have upperPositive : 0 < upper :=
    certificate.positive.trans_le
      (displayedLower.trans (upperBound displayedPossible))
  have powerPositive : 0 < power :=
    Arithmetic.pow_pos_direct (by decide) (count + 1)
  have denominatorPositive : 0 < power * upper :=
    Arithmetic.mul_pos_direct powerPositive upperPositive
  exact
    { lowerSq := lowerSq
      positive := Field.inv_pos_direct denominatorPositive
      lower := by
        intro state value possible
        obtain ⟨z, possible, image⟩ := possible
        have atBase := state.persists possible
        have positive := certificate.positive.trans_le (certificate.lower (residual.possible_inside atBase))
        have nonzero : z ≠ 0 := fun zero => positive.ne' (zero ▸ Norm.Basic.normSq_zero)
        have scaleNonzero := Power.natPow_ne_zero_direct _ Inverse.gamma_ne (count + 1)
        rw [image, Homography.DenominatorFloor.invert_value, Data.Gaussian.Field.inv_eq,
          Data.Gaussian.Field.normSq_inv _ (Field.mul_ne_zero_direct scaleNonzero nonzero), Norm.Basic.normSq_mul,
          Power.normSq_natPow, normSq_gamma]
        exact Field.inv_le_inv_of_pos_direct (Arithmetic.mul_pos_direct powerPositive positive)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (upperBound atBase) powerPositive.le) }

/-- Certify the normalized inverse loop domain from retained residual apartness and a strict upper quadrance below the
emitted padding target.

The lower squared norm uses the exact displayed padding count and the original residual candidate bound. -/
def normalizedInverseLoopDomain
    (residual : Process) (base : residual.State)
    (certificate : Ball.Apart
      (residual.ball base)) (count : Nat) (upper : Rational)
    (upperBound : ∀ {value : Canonical}, residual.Possible base value →
      Norm.Basic.normSq value ≤ upper)
    (upperStrict : upper <
      Residual.paddingTarget count) :
    LoopDomain
      (normalizedInverseProcess residual base certificate count) :=
  let apart := normalizedInversePossibleApart residual base
    certificate count
    upper upperBound
  LoopDomain.ofLower apart (by
    dsimp only [apart]
    let power : Rational := (2 : Rational) ^ (count + 1)
    rcases residual.witness base with ⟨displayed, displayedPossible⟩
    have displayedLower := certificate.lower
      (residual.possible_inside displayedPossible)
    have upperPositive : 0 < upper := certificate.positive.trans_le
      (displayedLower.trans (upperBound displayedPossible))
    have powerPositive : 0 < power :=
      Arithmetic.pow_pos_direct (by decide) (count + 1)
    have denominatorPositive : 0 < power * upper :=
      Arithmetic.mul_pos_direct powerPositive upperPositive
    have denominatorLtOne : power * upper < 1 := by
      have scaled := (Field.lt_div_iff_pos powerPositive).1
        upperStrict
      calc
        power * upper = upper * power :=
          Field.mul_comm _ _
        _ < 1 := scaled
    apply Arithmetic.lt_of_mul_lt_mul_right_direct
      (c := power * upper) _ denominatorPositive
    calc
      1 * (power * upper) = power * upper := by ring1
      _ < 1 := denominatorLtOne
      _ = (power * upper)⁻¹ * (power * upper) :=
        (Field.inv_mul_cancel _
          denominatorPositive.ne').symm)
end Purelib.Approximation.Gaussian.Process.Gamma.Inverse.Scale

end
