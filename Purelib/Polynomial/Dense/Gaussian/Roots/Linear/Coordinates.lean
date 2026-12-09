module

public import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
public import Purelib.Polynomial.Dense.Gaussian.Reciprocal
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.OneAdd
import Purelib.Algebra.Semiring.Normalization
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian

/-!
# Affine and reciprocal coordinates of a retained linear polynomial

The original two-coefficient root data determine both affine inverses and
reciprocal evaluations. These scalar laws retain the original polynomial,
coefficients and chosen exact source center.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Roots.Linear.RootData

open Purelib.Data
open Purelib.Polynomial.Dense
open Purelib.Algebra.Field

variable {polynomial : Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}

/-- The leading coefficient reads the same retained normalized coefficient. -/
theorem leadingCoeff_eq (data : RootData polynomial) : polynomial.leadingCoeff = data.leading := by
  change polynomial.normalize.coeffs.headD 0 = data.leading
  rw [data.normalizedCoeffs]
  rfl

/-- The retained affine inverse also recovers every original source value.

The original source center is an exact root. Its scalar evaluation and the
same retained nonzero leading coefficient prove the left inverse without
selecting another root or normalizing another coefficient table.
-/
theorem inverseAt_eval (data : RootData polynomial) (center : Data.Gaussian.Basic.Canonical)
    (centerRoot : polynomial.eval center = 0) (point : Data.Gaussian.Basic.Canonical) :
    data.inverseAt center (polynomial.eval point) = point := by
  have centerEquation : data.leading * center + data.trailing = 0 :=
    (data.eval_eq center).symm.trans centerRoot
  rw [data.eval_eq]
  change center + (data.leading * point + data.trailing) * data.leading⁻¹ = point
  have cancel := ExplicitField.mul_inv_cancel data.leading data.leadingNonzero
  calc
    center + (data.leading * point + data.trailing) * data.leading⁻¹ =
        center * (data.leading * data.leading⁻¹) +
          (data.leading * point + data.trailing) * data.leading⁻¹ := by
      rw [cancel, Gaussian.Basic.mul_one]
    _ =
        point * (data.leading * data.leading⁻¹) +
          (data.leading * center + data.trailing) * data.leading⁻¹ := by ring1
    _ = point := by
      rw [centerEquation, cancel,
        Gaussian.Basic.mul_one, Gaussian.Basic.zero_mul, Gaussian.Basic.add_zero]

/-- The reversed polynomial evaluates by the same two retained coefficients. -/
theorem reversed_eval (data : RootData polynomial) (point : Data.Gaussian.Basic.Canonical) :
    (Reciprocal.reversed polynomial).eval point = data.leading + data.trailing * point := by
  rw [Reciprocal.reversed_eval, data.normalizedCoeffs]
  change data.leading + point * (data.trailing + point * 0) = _
  ring1

/-- The displaced leading-root target for the inverse parameter relation. -/
@[expose] def inverseUnitTarget (data : RootData polynomial) (exponent : Nat)
    (point : Data.Gaussian.Basic.Canonical) : Data.Gaussian.Basic.Canonical :=
  data.leading * (1 - data.trailing * point ^ exponent)⁻¹ - data.leading

/-- A quarter-disk displacement makes the inverse-unit denominator nonzero. -/
theorem inverseUnitDenominator_ne_zero (data : RootData polynomial) (exponent : Nat)
    (point : Data.Gaussian.Basic.Canonical)
    (small : Norm.Basic.normSq (data.trailing * point ^ exponent) ≤ 1 / 4) :
    1 - data.trailing * point ^ exponent ≠ 0 := by
  rw [Data.Gaussian.Basic.sub_eq_add_neg]
  exact Data.Gaussian.Norm.OneAdd.one_add_ne_zero
    ((Norm.Basic.normSq_neg _).trans_le small)

/-- The inverse-unit target displacement has its actual denominator-cleared factor. -/
theorem inverseUnitTarget_eq (data : RootData polynomial) (exponent : Nat)
    (point : Data.Gaussian.Basic.Canonical)
    (nonzero : 1 - data.trailing * point ^ exponent ≠ 0) :
    data.inverseUnitTarget exponent point =
      data.leading * (data.trailing * point ^ exponent) * (1 - data.trailing * point ^ exponent)⁻¹ := by
  have cancel := ExplicitField.mul_inv_cancel (1 - data.trailing * point ^ exponent) nonzero
  change data.leading * (1 - data.trailing * point ^ exponent)⁻¹ - data.leading = _
  calc
    _ = data.leading * (1 - data.trailing * point ^ exponent)⁻¹ -
        data.leading * ((1 - data.trailing * point ^ exponent) *
          (1 - data.trailing * point ^ exponent)⁻¹) := by rw [cancel, Data.Gaussian.Basic.mul_one]
    _ = _ := by ring1

/-- The paid quarter disk bounds the actual displaced inverse-root target.

The bound concerns the same two coefficients and the same rational input.
It uses the actual denominator inverse, not a replacement linearized target.
-/
theorem inverseUnitTarget_normSq_le (data : RootData polynomial) (exponent : Nat)
    (point : Data.Gaussian.Basic.Canonical)
    (small : Norm.Basic.normSq (data.trailing * point ^ exponent) ≤ 1 / 4) :
    Norm.Basic.normSq (data.inverseUnitTarget exponent point) ≤
      4 * Norm.Basic.normSq data.leading * Norm.Basic.normSq data.trailing *
        Norm.Basic.normSq point ^ exponent := by
  have inverseBound : Norm.Basic.normSq ((1 - data.trailing * point ^ exponent)⁻¹) ≤ 4 := by
    rw [Data.Gaussian.Basic.sub_eq_add_neg]
    exact Data.Gaussian.Norm.OneAdd.one_add_inverse_normSq_le_four
      ((Norm.Basic.normSq_neg _).trans_le small)
  rw [data.inverseUnitTarget_eq exponent point (data.inverseUnitDenominator_ne_zero exponent point small),
    Norm.Basic.normSq_mul, Norm.Basic.normSq_mul,
    Norm.Basic.normSq_mul, Data.Gaussian.Power.normSq_pow]
  exact (Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inverseBound
    (Data.Rat.Fraction.Order.Arithmetic.mul_nonneg_direct (Norm.Basic.normSq_nonneg _)
      (Data.Rat.Fraction.Order.Arithmetic.mul_nonneg_direct (Norm.Basic.normSq_nonneg _)
        (Data.Rat.Fraction.Order.Arithmetic.pow_nonneg_direct
          (Norm.Basic.normSq_nonneg _) exponent)))).trans_eq (by ring1)

/-- The inverse parameter change preserves the full original unit residual.

The actual parameter is point times the same supplied unit. A nonzero
original denominator factors the complete inexact residual through its
original leading-root target; no exact unit equation is assumed.
-/
theorem inverseUnit_residual (data : RootData polynomial) (exponent : Nat)
    (point unit : Data.Gaussian.Basic.Canonical)
    (nonzero : 1 - data.trailing * point ^ exponent ≠ 0) :
    unit ^ exponent - (data.leading + data.trailing * (point * unit) ^ exponent) =
      (1 - data.trailing * point ^ exponent) *
        (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) := by
  have cancel := ExplicitField.mul_inv_cancel (1 - data.trailing * point ^ exponent) nonzero
  rw [Algebra.Semiring.Normalization.product_pow]
  change unit ^ exponent - (data.leading + data.trailing * (point ^ exponent * unit ^ exponent)) =
    (1 - data.trailing * point ^ exponent) *
      (unit ^ exponent - data.leading -
        (data.leading * (1 - data.trailing * point ^ exponent)⁻¹ - data.leading))
  calc
    _ = (1 - data.trailing * point ^ exponent) * unit ^ exponent - data.leading *
        ((1 - data.trailing * point ^ exponent) * (1 - data.trailing * point ^ exponent)⁻¹) := by
      rw [cancel]
      ring1
    _ = _ := by ring1

/-- The actual return-target difference is the same original source residual times its exact coefficient.

The denominator is nonzero, but the supplied unit need not solve its root
equation exactly. The complete inexact residual remains in the factorization.
-/
theorem inverseUnitTarget_sub_parameter (data : RootData polynomial) (exponent : Nat)
    (point unit : Data.Gaussian.Basic.Canonical)
    (nonzero : 1 - data.trailing * point ^ exponent ≠ 0) :
    data.inverseUnitTarget exponent point - data.trailing * (point * unit) ^ exponent =
      -(data.trailing * point ^ exponent) *
        (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) := by
  have residual := data.inverseUnit_residual exponent point unit nonzero
  calc
    _ = (unit ^ exponent - (data.leading + data.trailing * (point * unit) ^ exponent)) -
        (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) := by ring1
    _ = (1 - data.trailing * point ^ exponent) *
        (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) -
          (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) :=
      congrArg (fun value => value - (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point)) residual
    _ = _ := by ring1

/-- Reciprocal affine coordinates retain the complete original inverse-unit residual.

Both the original point and product parameter are nonzero. Their finite
power cancellations clear the affine evaluation without assuming an exact
unit equation or identifying independently computed quotient readings.
-/
theorem inverseBase_residual (data : RootData polynomial) (exponent : Nat)
    (point unit : Data.Gaussian.Basic.Canonical) (pointNonzero : point ≠ 0)
    (productNonzero : point * unit ≠ 0) (denominatorNonzero : 1 - data.trailing * point ^ exponent ≠ 0) :
    polynomial.eval (((point * unit) ^ exponent)⁻¹) - (point ^ exponent)⁻¹ =
      -(1 - data.trailing * point ^ exponent) *
        (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) *
          ((point * unit) ^ exponent)⁻¹ := by
  have pointPowerNonzero := Data.Gaussian.Power.pow_ne_zero_direct point pointNonzero exponent
  have productPowerNonzero := Data.Gaussian.Power.pow_ne_zero_direct (point * unit) productNonzero exponent
  have cancel := Data.Gaussian.Basic.Canonical.inv_mul_cancel _ productPowerNonzero
  have pointCancel := Data.Gaussian.Basic.Canonical.inv_mul_cancel _ pointPowerNonzero
  have ratio : (point ^ exponent)⁻¹ * (point * unit) ^ exponent = unit ^ exponent := by
    rw [Algebra.Semiring.Normalization.product_pow, ← Data.Gaussian.Basic.mul_assoc,
      pointCancel, Data.Gaussian.Basic.one_mul]
  apply Data.Gaussian.Field.mul_right_cancel_of_ne productPowerNonzero
  rw [data.eval_eq]
  calc
    (data.leading * ((point * unit) ^ exponent)⁻¹ + data.trailing - (point ^ exponent)⁻¹) *
        (point * unit) ^ exponent =
      data.leading * (((point * unit) ^ exponent)⁻¹ * (point * unit) ^ exponent) +
        data.trailing * (point * unit) ^ exponent - (point ^ exponent)⁻¹ * (point * unit) ^ exponent := by ring1
    _ = data.leading + data.trailing * (point * unit) ^ exponent - unit ^ exponent := by
      rw [cancel, ratio, Data.Gaussian.Basic.mul_one]
    _ = -(1 - data.trailing * point ^ exponent) *
        (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) := by
      calc
        _ = -(unit ^ exponent - (data.leading + data.trailing * (point * unit) ^ exponent)) := by ring1
        _ = -((1 - data.trailing * point ^ exponent) *
            (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point)) :=
          congrArg (fun value : Data.Gaussian.Basic.Canonical => -value)
            (data.inverseUnit_residual exponent point unit denominatorNonzero)
        _ = _ := by ring1
    _ = (-(1 - data.trailing * point ^ exponent) *
        (unit ^ exponent - data.leading - data.inverseUnitTarget exponent point) *
          ((point * unit) ^ exponent)⁻¹) * (point * unit) ^ exponent := by
      rw [Data.Gaussian.Basic.mul_assoc, cancel, Data.Gaussian.Basic.mul_one]

end Purelib.Polynomial.Dense.Gaussian.Roots.Linear.RootData
