module

public import Purelib.Polynomial.Power.Gaussian.Jet
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
public import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Coordinates
import Purelib.Calculus.Secant.Gaussian.Arithmetic
import Purelib.Data.Gaussian.Inverse.Subtraction
import Purelib.Data.Gaussian.Norm.OneAdd
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Calculus.Jet.Quadratic.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Reciprocal leading-root target and product-parameter coefficients

The retained linear coefficient table determines the rational target,
its first-order displacement and its finite product-parameter slope.
Quarter-disk bounds and the actual power residual pay a positive uniform
coefficient margin, including the zero parameter.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Roots.Linear.RootData

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Calculus
open Purelib.Calculus.Jet.Quadratic.Basic

variable {polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}

/-- The finite chain-rule coefficient of the same rational inverse-unit target.

The original two coefficients and displayed base point determine the power
slope and the two equal denominator inverses. This is a scalar coefficient;
its accompanying remainder laws retain the actual target displacement.
-/
def inverseUnitSlope (data : RootData polynomial) (exponent : Nat)
    (point : Canonical) : Canonical :=
  data.leading * data.trailing * ((exponent : Canonical) * point ^ (exponent - 1)) *
    ((1 - data.trailing * point ^ exponent)⁻¹ * (1 - data.trailing * point ^ exponent)⁻¹)

/-- Both actual inverse-unit denominator inverses retain the quarter-disk quadrance bound. -/
private theorem inverse_denominator_bound (data : RootData polynomial) (exponent : Nat)
    (point : Canonical)
    (small : Norm.Basic.normSq (data.trailing * point ^ exponent) ≤ 1 / 4) :
    Norm.Basic.normSq ((1 - data.trailing * point ^ exponent)⁻¹) ≤ 4 := by
  rewrite [Gaussian.Basic.sub_eq_add_neg]
  exact Norm.OneAdd.one_add_inverse_normSq_le_four
    ((Norm.Basic.normSq_neg _).trans_le small)

/-- The same rational target displacement is controlled by the original power displacement.

Each original denominator is paid by its own quarter-disk bound. The
estimate uses the same retained leading and trailing coefficients and
both actual inverses; no target or root is replaced by a linear model.
-/
theorem inverseUnitTarget_difference_le (data : RootData polynomial) (exponent : Nat)
    (first last : Canonical)
    (firstSmall : Norm.Basic.normSq (data.trailing * first ^ exponent) ≤ 1 / 4)
    (lastSmall : Norm.Basic.normSq (data.trailing * last ^ exponent) ≤ 1 / 4) :
    Norm.Basic.normSq (data.inverseUnitTarget exponent first - data.inverseUnitTarget exponent last) ≤
      16 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing *
        Norm.Basic.normSq (first ^ exponent - last ^ exponent) := by
  let firstDenominator := 1 - data.trailing * first ^ exponent
  let lastDenominator := 1 - data.trailing * last ^ exponent
  let firstInverse := firstDenominator⁻¹
  let lastInverse := lastDenominator⁻¹
  have inverseDifference := Gaussian.Inverse.Subtraction.inverse_sub_inverse
    (data.inverseUnitDenominator_ne_zero exponent first firstSmall)
    (data.inverseUnitDenominator_ne_zero exponent last lastSmall)
  have denominatorDifference : firstDenominator - lastDenominator =
      -(data.trailing * (first ^ exponent - last ^ exponent)) := by ring1
  have difference : data.inverseUnitTarget exponent first - data.inverseUnitTarget exponent last =
      data.leading * (firstInverse - lastInverse) := by
    unfold inverseUnitTarget
    ring1
  have reading : Norm.Basic.normSq
      (data.inverseUnitTarget exponent first - data.inverseUnitTarget exponent last) =
      (Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing *
        Norm.Basic.normSq (first ^ exponent - last ^ exponent)) *
          (Norm.Basic.normSq firstInverse * Norm.Basic.normSq lastInverse) := by
    rewrite [difference, inverseDifference, denominatorDifference]
    simp only [-eq_self, -iff_self, Norm.Basic.normSq_mul, Norm.Basic.normSq_neg]
    ring1
  have inverses := Order.Arithmetic.mul_le_mul_direct
    (inverse_denominator_bound data exponent first firstSmall)
    (inverse_denominator_bound data exponent last lastSmall)
    (Norm.Basic.normSq_nonneg lastInverse)
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 4) (by decide))
  have coefficientNonnegative := Order.Arithmetic.mul_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct
      (Norm.Basic.normSq_nonneg data.leading) (Norm.Basic.normSq_nonneg data.trailing))
    (Norm.Basic.normSq_nonneg (first ^ exponent - last ^ exponent))
  have paid := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inverses coefficientNonnegative
  exact reading.trans_le (paid.trans_eq (by ring1))

/-- The rational target's actual first-order error splits into the power error and a quadratic power displacement.

Both inverses are the original denominator readings. The identity retains
the true polynomial power slope at the last point and is valid at zero
without requiring a reciprocal of either parameter point.
-/
private theorem inverseUnitTarget_remainder (data : RootData polynomial) (exponent : Nat)
    (first last : Canonical)
    (firstSmall : Norm.Basic.normSq (data.trailing * first ^ exponent) ≤ 1 / 4)
    (lastSmall : Norm.Basic.normSq (data.trailing * last ^ exponent) ≤ 1 / 4) :
    data.inverseUnitTarget exponent first - data.inverseUnitTarget exponent last -
      (first - last) * data.inverseUnitSlope exponent last =
      data.leading * data.trailing *
        (first ^ exponent - last ^ exponent -
          (first - last) * ((exponent : Canonical) * last ^ (exponent - 1))) *
        ((1 - data.trailing * last ^ exponent)⁻¹ * (1 - data.trailing * last ^ exponent)⁻¹) +
      data.leading * (data.trailing * data.trailing) *
        ((first ^ exponent - last ^ exponent) * (first ^ exponent - last ^ exponent)) *
        (1 - data.trailing * first ^ exponent)⁻¹ *
        ((1 - data.trailing * last ^ exponent)⁻¹ * (1 - data.trailing * last ^ exponent)⁻¹) := by
  let firstDenominator := 1 - data.trailing * first ^ exponent
  let lastDenominator := 1 - data.trailing * last ^ exponent
  let firstInverse := firstDenominator⁻¹
  let lastInverse := lastDenominator⁻¹
  let powerDifference := first ^ exponent - last ^ exponent
  let powerSlope := (exponent : Canonical) * last ^ (exponent - 1)
  have reciprocal := Secant.Gaussian.Arithmetic.reciprocal_remainder
    firstDenominator lastDenominator
    (data.inverseUnitDenominator_ne_zero exponent first firstSmall)
    (data.inverseUnitDenominator_ne_zero exponent last lastSmall)
  have denominatorDifference : firstDenominator - lastDenominator = -(data.trailing * powerDifference) := by
    ring1
  calc
    _ = data.leading * (firstInverse - lastInverse +
        (firstDenominator - lastDenominator) * (lastInverse * lastInverse)) +
        data.leading * data.trailing * (powerDifference - (first - last) * powerSlope) *
          (lastInverse * lastInverse) := by
      unfold inverseUnitTarget inverseUnitSlope
      rewrite [denominatorDifference]
      ring1
    _ = _ := by
      rewrite [reciprocal, denominatorDifference]
      ring1

/-- The rational first-order error has a uniform quarter-disk estimate in its two polynomial error channels.

The power's exact Taylor error is kept separately from its squared
value displacement. Original box Taylor and power-slope bounds may pay
those two terms using the same displayed parameter points.
-/
theorem inverseUnitTarget_remainder_le (data : RootData polynomial) (exponent : Nat)
    (first last : Canonical)
    (firstSmall : Norm.Basic.normSq (data.trailing * first ^ exponent) ≤ 1 / 4)
    (lastSmall : Norm.Basic.normSq (data.trailing * last ^ exponent) ≤ 1 / 4) :
    Norm.Basic.normSq (data.inverseUnitTarget exponent first - data.inverseUnitTarget exponent last -
      (first - last) * data.inverseUnitSlope exponent last) ≤
      32 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing *
        Norm.Basic.normSq (first ^ exponent - last ^ exponent -
          (first - last) * ((exponent : Canonical) * last ^ (exponent - 1))) +
      128 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing ^ 2 *
        Norm.Basic.normSq (first ^ exponent - last ^ exponent) ^ 2 := by
  let firstInverse := (1 - data.trailing * first ^ exponent)⁻¹
  let lastInverse := (1 - data.trailing * last ^ exponent)⁻¹
  let difference := first ^ exponent - last ^ exponent
  let remainder := difference - (first - last) *
    ((exponent : Canonical) * last ^ (exponent - 1))
  have firstInverseBound := inverse_denominator_bound data exponent first firstSmall
  have lastInverseBound := inverse_denominator_bound data exponent last lastSmall
  have inverseSquare := Order.Arithmetic.mul_le_mul_direct lastInverseBound lastInverseBound
    (Norm.Basic.normSq_nonneg lastInverse)
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 4) (by decide))
  have inverseSquareBound : Norm.Basic.normSq (lastInverse * lastInverse) ≤ 16 :=
    (Norm.Basic.normSq_mul _ _).trans_le (inverseSquare.trans_eq (by ring1))
  have firstTerm := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inverseSquareBound
    (Norm.Basic.normSq_nonneg (data.leading * data.trailing * remainder))
  have firstTermBound : Norm.Basic.normSq
      (data.leading * data.trailing * remainder * (lastInverse * lastInverse)) ≤
      16 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing *
        Norm.Basic.normSq remainder := by
    simp only [-eq_self, -iff_self, Norm.Basic.normSq_mul] at firstTerm ⊢
    exact firstTerm.trans_eq (by ring1)
  have inverseProduct := Order.Arithmetic.mul_le_mul_direct firstInverseBound inverseSquareBound
    (Norm.Basic.normSq_nonneg (lastInverse * lastInverse))
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 4) (by decide))
  have inverseProductBound : Norm.Basic.normSq (firstInverse * (lastInverse * lastInverse)) ≤ 64 :=
    (Norm.Basic.normSq_mul _ _).trans_le (inverseProduct.trans_eq (by ring1))
  have secondTerm := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inverseProductBound
    (Norm.Basic.normSq_nonneg (data.leading * (data.trailing * data.trailing) * (difference * difference)))
  have secondTermBound : Norm.Basic.normSq
      (data.leading * (data.trailing * data.trailing) * (difference * difference) * firstInverse *
        (lastInverse * lastInverse)) ≤
      64 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing ^ 2 *
        Norm.Basic.normSq difference ^ 2 := by
    have reading : Norm.Basic.normSq
        (data.leading * (data.trailing * data.trailing) * (difference * difference) * firstInverse *
          (lastInverse * lastInverse)) =
        Norm.Basic.normSq (data.leading * (data.trailing * data.trailing) * (difference * difference)) *
          Norm.Basic.normSq (firstInverse * (lastInverse * lastInverse)) := by
      simp only [-eq_self, -iff_self, Norm.Basic.normSq_mul]
      ring1
    exact reading.trans_le (secondTerm.trans_eq (by
      simp only [-eq_self, -iff_self, Norm.Basic.normSq_mul]
      ring1))
  have triangle := Norm.Bounds.normSq_add_le_two
    (data.leading * data.trailing * remainder * (lastInverse * lastInverse))
    (data.leading * (data.trailing * data.trailing) * (difference * difference) * firstInverse *
      (lastInverse * lastInverse))
  have upper := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct firstTermBound secondTermBound)
    (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 2) (by decide))
  exact (congrArg Norm.Basic.normSq
    (inverseUnitTarget_remainder data exponent first last firstSmall lastSmall)).trans_le
      (triangle.trans (upper.trans_eq (by ring1)))

/-- The original product parameter's finite chain-rule coefficient at an actual inverse-unit reading.

The unit value and parameter point remain arguments. The reciprocal source
derivative is the same power derivative used by the original inverse
remainder estimate; finite residual terms are retained in the product law.
-/
def inverseParameterSlope (data : RootData polynomial) (exponent : Nat)
    (point unit : Canonical) : Canonical :=
  unit + point * (data.inverseUnitSlope exponent point /
    ((exponent : Canonical) * unit ^ (exponent - 1)))

/-- The finite product coefficient retains the same actual unit, parameter and rational-target coefficient. -/
theorem inverseParameterSlope_eq (data : RootData polynomial) (exponent : Nat)
    (point unit : Canonical) : data.inverseParameterSlope exponent point unit =
      unit + point * (data.inverseUnitSlope exponent point /
        ((exponent : Canonical) * unit ^ (exponent - 1))) := by rfl

/-- At the zero parameter the same finite product coefficient is exactly its supplied original unit reading. -/
theorem inverseParameterSlope_zero (data : RootData polynomial) (exponent : Nat)
    (unit : Canonical) : data.inverseParameterSlope exponent 0 unit = unit := by
  change unit + (0 : Canonical) * _ = unit
  rewrite [Gaussian.Basic.zero_mul, Gaussian.Basic.add_zero]
  rfl

/-- The actual finite product coefficient times its unit-and-denominator factor retains the source residual.

The nonzero power derivative is the original inverse margin's condition.
The source residual is not set to zero: its complete denominator-square
multiple remains in the coefficient numerator, including at parameter zero.
-/
private theorem inverseParameterSlope_scaled (data : RootData polynomial) (exponent : Nat)
    (point unit : Canonical) (positive : 0 < exponent)
    (derivativeNonzero : (exponent : Canonical) * unit ^ (exponent - 1) ≠ 0)
    (small : Norm.Basic.normSq (data.trailing * point ^ exponent) ≤ 1 / 4) :
    data.inverseParameterSlope exponent point unit *
      (unit ^ (exponent - 1) *
        ((1 - data.trailing * point ^ exponent) * (1 - data.trailing * point ^ exponent))) =
      data.leading + (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) *
        ((1 - data.trailing * point ^ exponent) * (1 - data.trailing * point ^ exponent)) := by
  let count := (exponent : Canonical)
  let unitPower := unit ^ (exponent - 1)
  let pointPower := point ^ (exponent - 1)
  let denominator := 1 - data.trailing * point ^ exponent
  let derivative := count * unitPower
  have countNonzero : count ≠ 0 := by
    intro zero
    exact derivativeNonzero ((congrArg (fun value : Canonical => value * unitPower) zero).trans
      (Gaussian.Basic.zero_mul unitPower))
  have nonzero := data.inverseUnitDenominator_ne_zero exponent point small
  have inverseCancel : denominator⁻¹ * denominator = 1 :=
    (Gaussian.Basic.mul_comm _ _).trans (ExplicitField.mul_inv_cancel denominator nonzero)
  have inverseSquare : (denominator⁻¹ * denominator⁻¹) * (denominator * denominator) = 1 := by
    calc
      _ = (denominator⁻¹ * denominator) * (denominator⁻¹ * denominator) := by ring1
      _ = 1 := by rewrite [inverseCancel, Gaussian.Basic.one_mul]; rfl
  have inverseScaled : denominator⁻¹ * (denominator * denominator) = denominator :=
    (Gaussian.Basic.mul_assoc _ _ _).symm.trans
      ((congrArg (fun value : Canonical => value * denominator) inverseCancel).trans
        (Gaussian.Basic.one_mul denominator))
  have exponentRead : exponent - 1 + 1 = exponent := Nat.sub_add_cancel (Nat.succ_le_of_lt positive)
  have unitPowerRead : unit * unitPower = unit ^ exponent :=
    (Gaussian.Basic.mul_comm _ _).trans
      ((pow_succ unit (exponent - 1)).symm.trans (congrArg (fun power : Nat => unit ^ power) exponentRead))
  have pointPowerRead : point * pointPower = point ^ exponent :=
    (Gaussian.Basic.mul_comm _ _).trans
      ((pow_succ point (exponent - 1)).symm.trans (congrArg (fun power : Nat => point ^ power) exponentRead))
  have slopeScaled : data.inverseUnitSlope exponent point * (denominator * denominator) =
      data.leading * data.trailing * (count * pointPower) := by
    change data.leading * data.trailing * (count * pointPower) *
      (denominator⁻¹ * denominator⁻¹) * (denominator * denominator) = _
    calc
      _ = (data.leading * data.trailing * (count * pointPower)) *
          ((denominator⁻¹ * denominator⁻¹) * (denominator * denominator)) := by ring1
      _ = _ := by rewrite [inverseSquare, Gaussian.Basic.mul_one]; rfl
  have numerator : data.leading + (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) *
      (denominator * denominator) =
      unit ^ exponent * (denominator * denominator) + data.leading * data.trailing * point ^ exponent := by
    unfold inverseUnitTarget
    calc
      _ = unit ^ exponent * (denominator * denominator) + data.leading -
          data.leading * (denominator⁻¹ * (denominator * denominator)) := by ring1
      _ = unit ^ exponent * (denominator * denominator) + data.leading - data.leading * denominator :=
        congrArg (fun value : Canonical =>
          unit ^ exponent * (denominator * denominator) + data.leading - data.leading * value) inverseScaled
      _ = _ := by dsimp only [denominator]; ring1
  have division := ExplicitField.div_mul_cancel
    (data.inverseUnitSlope exponent point) (b := derivative) derivativeNonzero
  apply Gaussian.Field.mul_right_cancel_of_ne (factor := count) countNonzero
  calc
    _ = (unit * derivative + point * data.inverseUnitSlope exponent point) *
        (denominator * denominator) := by
      change (unit + point * (data.inverseUnitSlope exponent point / derivative)) *
        (unitPower * (denominator * denominator)) * count = _
      calc
        _ = unit * derivative * (denominator * denominator) +
            point * ((data.inverseUnitSlope exponent point / derivative) * derivative) *
              (denominator * denominator) := by dsimp only [derivative]; ring1
        _ = _ := by rewrite [division]; ring1
    _ = count * ((unit * unitPower) * (denominator * denominator) +
        data.leading * data.trailing * (point * pointPower)) := by
      calc
        _ = unit * derivative * (denominator * denominator) +
            point * (data.inverseUnitSlope exponent point * (denominator * denominator)) := by ring1
        _ = _ := by rewrite [slopeScaled]; dsimp only [derivative]; ring1
    _ = count * (unit ^ exponent * (denominator * denominator) +
        data.leading * data.trailing * point ^ exponent) := by rewrite [unitPowerRead, pointPowerRead]; rfl
    _ = _ := by rewrite [numerator]; ring1

/-- The cached source-box bound determines a positive candidate floor for the actual finite product coefficient.

The numerator uses half the original leading quadrance as its perturbation
allowance. A unit-sized padding of the same source bound keeps the
coefficient denominator bound positive without another geometric model.
-/
def inverseParameterMargin (data : RootData polynomial) (exponent : Nat)
    (sourceBound : Fraction.Rational) : Fraction.Rational :=
  let leading := Norm.Basic.normSq data.leading
  ((leading / 2) ^ 2 / (4 * leading)) / (16 * (sourceBound + 1) ^ (exponent - 1))

/-- A nonnegative original source bound gives a strictly positive displayed coefficient floor. -/
theorem inverseParameterMargin_positive (data : RootData polynomial) (exponent : Nat)
    (sourceBound : Fraction.Rational) (nonnegative : 0 ≤ sourceBound) :
    0 < data.inverseParameterMargin exponent sourceBound := by
  have leadingPositive := Norm.Basic.normSq_pos data.leadingNonzero
  have halfPositive := Order.Field.div_pos_direct leadingPositive
    (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide))
  have padded : 0 < sourceBound + 1 := by
    have shifted := Order.Arithmetic.add_lt_add_left_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 1) (by decide)) sourceBound
    have zeroRead : sourceBound + 0 = sourceBound :=
      (Fraction.add_comm sourceBound 0).trans (Fraction.zero_add sourceBound)
    rewrite [zeroRead] at shifted
    exact nonnegative.trans_lt shifted
  exact Order.Field.div_pos_direct
    (Order.Field.div_pos_direct (Order.Arithmetic.pow_pos_direct halfPositive 2)
      (Order.Arithmetic.mul_pos_direct
        (Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)) leadingPositive))
    (Order.Arithmetic.mul_pos_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide))
      (Order.Arithmetic.pow_pos_direct padded (exponent - 1)))

/-- Paying the actual source residual gives a quantitative coefficient floor throughout the original quarter disk.

The finite reading need not solve its power equation exactly. Its residual
pays the complete denominator-square perturbation in the numerator, while
the supplied source-box bound controls only the actual denominator factor.
-/
theorem inverseParameterSlope_lower (data : RootData polynomial) (exponent : Nat)
    (point unit : Canonical) (positive : 0 < exponent)
    (derivativeNonzero : (exponent : Canonical) * unit ^ (exponent - 1) ≠ 0)
    (sourceBound : Fraction.Rational) (boundNonnegative : 0 ≤ sourceBound)
    (unitBound : Norm.Basic.normSq unit ≤ sourceBound)
    (small : Norm.Basic.normSq (data.trailing * point ^ exponent) ≤ 1 / 4)
    (paid : 16 * Norm.Basic.normSq
      (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) ≤
        Norm.Basic.normSq data.leading / 2) :
    data.inverseParameterMargin exponent sourceBound ≤
      Norm.Basic.normSq (data.inverseParameterSlope exponent point unit) := by
  let leading := Norm.Basic.normSq data.leading
  let denominator := 1 - data.trailing * point ^ exponent
  let residual := unit ^ exponent - data.leading - data.inverseUnitTarget exponent point
  let denominatorUpper := 16 * (sourceBound + 1) ^ (exponent - 1)
  have leadingPositive : 0 < leading := Norm.Basic.normSq_pos data.leadingNonzero
  have halfPositive : 0 < leading / 2 := Order.Field.div_pos_direct leadingPositive
    (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide))
  have denominatorNorm : Norm.Basic.normSq denominator ≤ 4 := by
    have triangle := Norm.Bounds.normSq_sub_le_two (1 : Canonical)
      (data.trailing * point ^ exponent)
    rewrite [Norm.Basic.normSq_one] at triangle
    have upper := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl (1 : Fraction.Rational)) small)
      (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 2) (by decide))
    have coefficient : (2 : Fraction.Rational) * (1 + 1 / 4) ≤ 4 := by
      decide
    exact triangle.trans (upper.trans coefficient)
  have denominatorSquare : Norm.Basic.normSq (denominator * denominator) ≤ 16 :=
    (Norm.Basic.normSq_mul _ _).trans_le
      ((Order.Arithmetic.mul_le_mul_direct denominatorNorm denominatorNorm
        (Norm.Basic.normSq_nonneg denominator)
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 4) (by decide))).trans_eq (by ring1))
  have perturbation : Norm.Basic.normSq (residual * (denominator * denominator)) ≤ leading / 2 :=
    (Norm.Basic.normSq_mul _ _).trans_le
      (((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorSquare
        (Norm.Basic.normSq_nonneg residual)).trans_eq
          (Fraction.mul_comm (Norm.Basic.normSq residual) 16)).trans paid)
  have halfRead : leading - leading / 2 = leading / 2 := by
    have sum : leading / 2 + leading / 2 = leading :=
      (by ring1 : leading / 2 + leading / 2 = (leading / 2) * 2).trans
        (Fraction.Field.div_mul_cancel_of_ne leading 2
          (Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)).ne')
    exact (congrArg (fun value : Fraction.Rational => value - leading / 2) sum.symm).trans (by ring1)
  have gap : leading / 2 ≤ leading -
      Norm.Basic.normSq (residual * (denominator * denominator)) :=
    Eq.mp (congrArg (fun value : Fraction.Rational => value ≤ leading -
      Norm.Basic.normSq (residual * (denominator * denominator))) halfRead)
      (Order.Arithmetic.sub_le_sub_left_direct perturbation leading)
  have numerator := Norm.Bounds.normSq_add_lower_of_gap halfPositive gap
  have padded : 0 < sourceBound + 1 := by
    have shifted := Order.Arithmetic.add_lt_add_left_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 1) (by decide)) sourceBound
    have zeroRead : sourceBound + 0 = sourceBound :=
      (Fraction.add_comm sourceBound 0).trans (Fraction.zero_add sourceBound)
    rewrite [zeroRead] at shifted
    exact boundNonnegative.trans_lt shifted
  have paddedBound : Norm.Basic.normSq unit ≤ sourceBound + 1 :=
    unitBound.trans (((Fraction.add_comm sourceBound 0).trans (Fraction.zero_add sourceBound)).symm.trans_le
      (Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl sourceBound)
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 1) (by decide))))
  have powerBound := (Gaussian.Power.normSq_pow unit (exponent - 1)).trans_le
    (Order.Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg unit)
      paddedBound (exponent - 1))
  have denominatorBound : Norm.Basic.normSq (unit ^ (exponent - 1) *
      (denominator * denominator)) ≤ denominatorUpper :=
    (Norm.Basic.normSq_mul _ _).trans_le
      ((Order.Arithmetic.mul_le_mul_direct powerBound denominatorSquare
        (Norm.Basic.normSq_nonneg (denominator * denominator))
        (Order.Arithmetic.pow_nonneg_direct padded.le (exponent - 1))).trans_eq (Fraction.mul_comm _ _))
  have upperPositive : 0 < denominatorUpper := Order.Arithmetic.mul_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide))
    (Order.Arithmetic.pow_pos_direct padded (exponent - 1))
  have identity := inverseParameterSlope_scaled data exponent point unit positive derivativeNonzero small
  have productReading := (Norm.Basic.normSq_mul
    (data.inverseParameterSlope exponent point unit)
    (unit ^ (exponent - 1) * (denominator * denominator))).symm.trans
      (congrArg Norm.Basic.normSq identity)
  have upper := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorBound
    (Norm.Basic.normSq_nonneg (data.inverseParameterSlope exponent point unit))
  change ((leading / 2) ^ 2 / (4 * leading)) / denominatorUpper ≤
    Norm.Basic.normSq (data.inverseParameterSlope exponent point unit)
  apply (Order.Field.div_le_iff_pos upperPositive).mpr
  exact (numerator.trans_eq productReading.symm).trans upper

section BoxParameterBounds

open Purelib.Polynomial

/-- The original rational target coefficient has a uniform bound from its actual power-slope bound. -/
theorem inverseUnitSlope_normSq_le (data : RootData polynomial) (exponent : Nat)
    (point : Canonical) (small : Norm.Basic.normSq (data.trailing * point ^ exponent) ≤ 1 / 4)
    (bound : Fraction.Rational)
    (slopeBound : Norm.Basic.normSq ((exponent : Canonical) * point ^ (exponent - 1)) ≤ bound) :
    Norm.Basic.normSq (data.inverseUnitSlope exponent point) ≤
      16 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing * bound := by
  let inverse := (1 - data.trailing * point ^ exponent)⁻¹
  have paid := inverse_denominator_bound data exponent point small
  have square : Norm.Basic.normSq (inverse * inverse) ≤ 16 :=
    (Norm.Basic.normSq_mul _ _).trans_le
      ((Order.Arithmetic.mul_le_mul_direct paid paid (Norm.Basic.normSq_nonneg inverse)
        (show (0 : Fraction.Rational) ≤ 4 by decide)).trans_eq (by ring1))
  have leading := Order.Arithmetic.mul_nonneg_direct
    (Norm.Basic.normSq_nonneg data.leading) (Norm.Basic.normSq_nonneg data.trailing)
  have bounded := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct slopeBound leading
  have total := Order.Arithmetic.mul_le_mul_direct bounded square
    (Norm.Basic.normSq_nonneg (inverse * inverse))
    (Order.Arithmetic.mul_nonneg_direct leading ((Norm.Basic.normSq_nonneg _).trans slopeBound))
  calc
    Norm.Basic.normSq (data.inverseUnitSlope exponent point) =
        (Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing *
          Norm.Basic.normSq ((exponent : Canonical) * point ^ (exponent - 1))) *
            Norm.Basic.normSq (inverse * inverse) := by
      change Norm.Basic.normSq
        (data.leading * data.trailing * ((exponent : Canonical) * point ^ (exponent - 1)) *
          (inverse * inverse)) = _
      rewrite [Norm.Basic.normSq_mul, Norm.Basic.normSq_mul, Norm.Basic.normSq_mul]
      rfl
    _ ≤ (Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing * bound) * 16 := total
    _ = _ := by ring1

/-- The same original inverse-unit target has the retained monomial's uniform box Lipschitz multiplier. -/
theorem inverseUnitTarget_box_difference_le (data : RootData polynomial) (degree : Nat.Positive.RootDegree)
    (box : Geometry.Rational.Box) (lipschitz : Fraction.Rational)
    (lipschitzRead : lipschitz = Bounds.Box.denseLipschitzBound (Power.Gaussian.rootPolynomial 0 degree) box)
    (first last : Canonical) (firstInside : box.Contains first) (lastInside : box.Contains last)
    (firstSmall : Norm.Basic.normSq (data.trailing * first ^ degree.value) ≤ 1 / 4)
    (lastSmall : Norm.Basic.normSq (data.trailing * last ^ degree.value) ≤ 1 / 4) :
    Norm.Basic.normSq (data.inverseUnitTarget degree.value first - data.inverseUnitTarget degree.value last) ≤
      (16 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing * lipschitz) *
        Norm.Basic.normSq (first - last) := by
  have power := Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound
    (Power.Gaussian.rootPolynomial 0 degree) firstInside lastInside
  rewrite [Power.Gaussian.rootPolynomial_eval, Power.Gaussian.rootPolynomial_eval,
    Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero, ← lipschitzRead] at power
  have positive : 0 ≤ 16 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing :=
    Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct (by decide) (Norm.Basic.normSq_nonneg data.leading))
      (Norm.Basic.normSq_nonneg data.trailing)
  exact (data.inverseUnitTarget_difference_le degree.value first last firstSmall lastSmall).trans
    ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct power positive).trans_eq (by ring1))

/-- The actual rational-target remainder has a domain-only quadratic factor from the retained original box folds. -/
theorem inverseUnitTarget_box_remainder_le (data : RootData polynomial) (degree : Nat.Positive.RootDegree)
    (box : Geometry.Rational.Box) (lipschitz taylor : Fraction.Rational)
    (lipschitzRead : lipschitz = Bounds.Box.denseLipschitzBound (Power.Gaussian.rootPolynomial 0 degree) box)
    (taylorRead : taylor = Bounds.Box.Taylor.denseTaylorRemainderBound (Power.Gaussian.rootPolynomial 0 degree) box)
    (first last : Canonical) (firstInside : box.Contains first) (lastInside : box.Contains last)
    (firstSmall : Norm.Basic.normSq (data.trailing * first ^ degree.value) ≤ 1 / 4)
    (lastSmall : Norm.Basic.normSq (data.trailing * last ^ degree.value) ≤ 1 / 4) :
    (32 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing *
      Norm.Basic.normSq (first ^ degree.value - last ^ degree.value -
        (first - last) * ((degree.value : Canonical) * last ^ (degree.value - 1))) +
      128 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing ^ 2 *
        Norm.Basic.normSq (first ^ degree.value - last ^ degree.value) ^ 2 ≤
      (32 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing * taylor +
        128 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing ^ 2 * lipschitz ^ 2) *
          Norm.Basic.normSq (first - last) ^ 2) ∧
    Norm.Basic.normSq (data.inverseUnitTarget degree.value first - data.inverseUnitTarget degree.value last -
      (first - last) * data.inverseUnitSlope degree.value last) ≤
      (32 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing * taylor +
        128 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing ^ 2 * lipschitz ^ 2) *
          Norm.Basic.normSq (first - last) ^ 2 := by
  let jet := Power.Gaussian.quadraticJet degree box taylor taylorRead first last firstInside lastInside
  have remainder := jet.remainder_le
  rewrite [← Norm.Basic.normSq_eq_canonical jet.remainder,
    ← Norm.Basic.normSq_eq_canonical (first - last)] at remainder
  change Norm.Basic.normSq (first ^ degree.value - last ^ degree.value - (first - last) *
    (GCD.derivative (Power.Gaussian.rootPolynomial 0 degree)).eval last) ≤
      taylor * Norm.Basic.normSq (first - last) ^ 2 at remainder
  rewrite [Power.Gaussian.derivative_eval] at remainder
  have power := Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound
    (Power.Gaussian.rootPolynomial 0 degree) firstInside lastInside
  rewrite [Power.Gaussian.rootPolynomial_eval, Power.Gaussian.rootPolynomial_eval,
    Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero, ← lipschitzRead] at power
  have squared := Order.Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) power 2
  have firstCoefficient : 0 ≤ 32 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing :=
    Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 32) (by decide))
        (Norm.Basic.normSq_nonneg data.leading))
      (Norm.Basic.normSq_nonneg data.trailing)
  have lastCoefficient : 0 ≤ 128 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing ^ 2 :=
    Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct
        (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 128) (by decide))
        (Norm.Basic.normSq_nonneg data.leading))
      (Order.Arithmetic.sq_nonneg_direct (Norm.Basic.normSq data.trailing))
  have terms :
      32 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing *
        Norm.Basic.normSq (first ^ degree.value - last ^ degree.value -
          (first - last) * ((degree.value : Canonical) * last ^ (degree.value - 1))) +
        128 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing ^ 2 *
          Norm.Basic.normSq (first ^ degree.value - last ^ degree.value) ^ 2 ≤
      (32 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing * taylor +
        128 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing ^ 2 * lipschitz ^ 2) *
          Norm.Basic.normSq (first - last) ^ 2 :=
    (Order.Arithmetic.add_le_add_direct
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct remainder firstCoefficient)
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squared lastCoefficient)).trans_eq (by ring1)
  exact ⟨terms, (data.inverseUnitTarget_remainder_le degree.value first last firstSmall lastSmall).trans terms⟩

/-- The actual rational-target coefficient can reuse the retained target reading and original leading inverse.

The two retained coefficient values and the target value stay exact scalar
arguments. This identity avoids preparing another denominator reciprocal
when a client already retains the original target geometric program.
-/
theorem inverseUnitSlope_eq_target (data : RootData polynomial) (exponent : Nat) (point : Canonical)
    (factor : Canonical) (factorRead : factor = data.leading⁻¹) :
    data.inverseUnitSlope exponent point =
      (data.trailing * factor) * ((exponent : Canonical) * point ^ (exponent - 1)) *
        ((data.inverseUnitTarget exponent point + data.leading) *
          (data.inverseUnitTarget exponent point + data.leading)) := by
  let inverse := (1 - data.trailing * point ^ exponent)⁻¹
  have target : data.inverseUnitTarget exponent point + data.leading = data.leading * inverse := by
    change (data.leading * inverse - data.leading) + data.leading = _
    ring1
  have cancel := ExplicitField.mul_inv_cancel data.leading data.leadingNonzero
  rewrite [target, factorRead]
  change data.leading * data.trailing * ((exponent : Canonical) * point ^ (exponent - 1)) *
    (inverse * inverse) = _
  calc
    _ = (data.leading * data.trailing * ((exponent : Canonical) * point ^ (exponent - 1)) *
        (inverse * inverse)) * (data.leading * data.leading⁻¹) := by
      rewrite [cancel, Gaussian.Basic.mul_one]
      rfl
    _ = _ := by ring1

end BoxParameterBounds

end Purelib.Polynomial.Dense.Gaussian.Roots.Linear.RootData
