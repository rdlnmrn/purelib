module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Power
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Power.Order

import Mathlib.Order.Basic
import Purelib.Tactic.Ring

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.Data.Gaussian.Power.Residual.Bounds

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
/-- A positive power exponent, unit parameter and quarter-bounded residual bound the point squared norm by five halves.
-/
theorem normSq_le_five_halves_of_power_residual
    {parameter point : Basic.Canonical} {exponent : Nat}
    (exponentPositive : 0 < exponent)
    (parameterUnit : Norm.Basic.normSq parameter = 1)
    (residualSmall : Norm.Basic.normSq (point ^ exponent - parameter) ≤
      (1 / 4 : Fraction.Rational)) :
    Norm.Basic.normSq point ≤ 5 / 2 := by
  let residual := point ^ exponent - parameter
  have sumIdentity : point ^ exponent = residual + parameter := by
    apply Basic.ext <;>
      simp only [residual, Basic.sub_re, Basic.sub_im, Basic.add_re, Basic.add_im] <;>
      ring1
  have powerUpper : Norm.Basic.normSq point ^ exponent ≤ (5 / 2 : Fraction.Rational) := by
    calc
      Norm.Basic.normSq point ^ exponent = Norm.Basic.normSq (point ^ exponent) :=
        (Power.normSq_pow point exponent).symm
      _ = Norm.Basic.normSq (residual + parameter) := by rw [sumIdentity]
      _ ≤ 2 * (Norm.Basic.normSq residual + Norm.Basic.normSq parameter) :=
        Norm.Bounds.normSq_add_le_two _ _
      _ ≤ 2 * ((1 / 4 : Fraction.Rational) + 1) :=
        Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (add_le_add residualSmall parameterUnit.le) (by decide)
      _ = 5 / 2 := by decide
  exact Fraction.Power.Order.value_le_five_halves_of_power_le exponentPositive
    (Norm.Basic.normSq_nonneg point) powerUpper
end Purelib.Data.Gaussian.Power.Residual.Bounds

end

public section

namespace Purelib.Data.Gaussian.Power.Residual.Bounds

open Purelib.Data.Rat

/-- A quarter-quadrance power residual bounds the same power's quadrance below by a quarter of the radicand.

The finite squared triangle inequality compares the displayed power,
radicand and residual. No root construction or restriction on the exponent
is needed for this estimate.
-/
theorem normSq_power_lower_of_residual {parameter point : Basic.Canonical} {exponent : Nat}
    (residual : Norm.Basic.normSq (point ^ exponent - parameter) ≤ Norm.Basic.normSq parameter / 4) :
    Norm.Basic.normSq parameter / 4 ≤ Norm.Basic.normSq point ^ exponent := by
  let parameterNorm := Norm.Basic.normSq parameter
  let pointNorm := Norm.Basic.normSq point
  have identity : point ^ exponent - (point ^ exponent - parameter) = parameter := by
    apply Basic.ext <;> simp only [Basic.sub_re, Basic.sub_im] <;> ring1
  have triangle := Norm.Bounds.normSq_sub_le_two (point ^ exponent) (point ^ exponent - parameter)
  rw [identity, Power.normSq_pow] at triangle
  change parameterNorm / 4 ≤ pointNorm ^ exponent
  have upper : parameterNorm ≤ 2 * (pointNorm ^ exponent + parameterNorm / 4) :=
    triangle.trans (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) residual) (by decide))
  have halfLe : parameterNorm / 2 ≤ pointNorm ^ exponent + parameterNorm / 4 :=
    (Fraction.Order.Field.div_le_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
      (upper.trans_eq (Fraction.Field.mul_comm _ _))
  calc
    parameterNorm / 4 = parameterNorm / 2 - parameterNorm / 4 := by
      change parameterNorm * (4 : Fraction.Rational)⁻¹ =
        parameterNorm * (2 : Fraction.Rational)⁻¹ - parameterNorm * (4 : Fraction.Rational)⁻¹
      rw [show (4 : Fraction.Rational)⁻¹ = 1 / 4 by decide,
        show (2 : Fraction.Rational)⁻¹ = 1 / 4 + 1 / 4 by decide]
      ring1
    _ ≤ (pointNorm ^ exponent + parameterNorm / 4) - parameterNorm / 4 :=
      Fraction.Order.Arithmetic.sub_le_sub_right_direct halfLe _
    _ = pointNorm ^ exponent := by ring1

/-- A quarter-quadrance power residual gives a uniform lower bound on the original point's quadrance.

Every positive exponent satisfies the bound. The clipped radicand
quadrance supplies an explicit positive floor when the radicand is nonzero. -/
theorem normSq_lower_of_power_residual {parameter point : Basic.Canonical} {exponent : Nat}
    (positive : 0 < exponent)
    (residual : Norm.Basic.normSq (point ^ exponent - parameter) ≤ Norm.Basic.normSq parameter / 4) :
    min 1 (Norm.Basic.normSq parameter / 4) ≤ Norm.Basic.normSq point := by
  let pointNorm := Norm.Basic.normSq point
  have powerLower := normSq_power_lower_of_residual residual
  by_cases atMostOne : pointNorm ≤ 1
  · exact (Fraction.Order.Basic.min_le_right _ _).trans
      (powerLower.trans (Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
        (Norm.Basic.normSq_nonneg point) atMostOne positive))
  · exact (Fraction.Order.Basic.min_le_left _ _).trans
      (Fraction.Order.Arithmetic.lt_of_not_ge_direct atMostOne).le

end Purelib.Data.Gaussian.Power.Residual.Bounds

end

section
@[expose] public section

namespace Purelib.Data.Gaussian.Power.Residual.Bounds

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
/-- A quarter-bounded residual from a unit parameter forces the powered point norm to be at least one quarter. -/
public theorem one_fourth_le_normSq_power_of_residual_le_quarter
    {parameter point : Basic.Canonical} {exponent : Nat}
    (parameterUnit : Norm.Basic.normSq parameter = 1)
    (residualSmall : Norm.Basic.normSq (point ^ exponent - parameter) ≤
      (1 / 4 : Fraction.Rational)) :
    (1 / 4 : Fraction.Rational) ≤ Norm.Basic.normSq point ^ exponent := by
  have residual : Norm.Basic.normSq (point ^ exponent - parameter) ≤ Norm.Basic.normSq parameter / 4 := by
    rewrite [parameterUnit]
    exact residualSmall
  have lower := normSq_power_lower_of_residual residual
  rewrite [parameterUnit] at lower
  exact lower
end Purelib.Data.Gaussian.Power.Residual.Bounds

end
