module
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Quadratic.Bounds
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

section
@[expose] public section

/-!
# Bounded finite charts for CCL branch boundaries

Circle boundaries use the primary and reciprocal stereographic charts on the
fixed rational cell `[-1,1]`.  Coordinate-line boundaries use one symmetric
cell whose radius is computed from a coefficient majorant for the affine
numerator and an explicitly supplied positive lower bound for the affine
denominator.  Each chart is immediately sent through the finite cleared-gcd
and Sturm event classifier.
-/

namespace Purelib.Data.Gaussian.NormSq

open Purelib.Data.Gaussian
open Purelib.Data.Rat
/-- A positive lower margin for a Gaussian squared norm proves the Gaussian nonzero. -/
theorem denominator_ne_of_margin
    {denominatorMargin : Fraction.Rational} (marginPositive : 0 < denominatorMargin)
    {denominatorValue : Basic.Canonical}
    (lower : denominatorMargin ≤ Norm.Basic.normSq denominatorValue) :
    denominatorValue ≠ 0 := by
  intro zero
  have positive : 0 < Norm.Basic.normSq denominatorValue := marginPositive.trans_le lower
  rw [zero, Norm.Basic.normSq_zero] at positive
  exact (lt_irrefl 0 positive).elim

/-- A squared-norm bound places each Gaussian coordinate between the negative and positive values of bound plus one.

The radius used here is the supplied squared-norm bound plus one. No separately chosen square root or positive-radius
witness is required. -/
theorem coordinate_bounds_of_normSq_le
    (value : Basic.Canonical) {bound : Fraction.Rational} (normBound : Norm.Basic.normSq value ≤ bound) :
    - (bound + 1) ≤ value.re ∧ value.re ≤ bound + 1 ∧
      - (bound + 1) ≤ value.im ∧ value.im ≤ bound + 1 := by
  have realSquare : value.re ^ 2 ≤ Norm.Basic.normSq value := by
    have added := Arithmetic.add_le_add_right_direct
      (Arithmetic.sq_nonneg_direct value.im) (value.re ^ 2)
    calc
      value.re ^ 2 = 0 + value.re ^ 2 :=
        (Fraction.Field.zero_add _).symm
      _ ≤ value.im ^ 2 + value.re ^ 2 := added
      _ = Norm.Basic.normSq value := Fraction.Field.add_comm _ _
  have imaginarySquare : value.im ^ 2 ≤ Norm.Basic.normSq value := by
    have added := Arithmetic.add_le_add_right_direct
      (Arithmetic.sq_nonneg_direct value.re) (value.im ^ 2)
    calc
      value.im ^ 2 = 0 + value.im ^ 2 :=
        (Fraction.Field.zero_add _).symm
      _ ≤ value.re ^ 2 + value.im ^ 2 := added
      _ = Norm.Basic.normSq value := rfl
  have realSquareBound := realSquare.trans normBound
  have imaginarySquareBound := imaginarySquare.trans normBound
  have realUpper : value.re ≤ bound + 1 :=
    (Quadratic.coordinate_le_sq_add_one value.re).trans
      (Arithmetic.add_le_add_right_direct realSquareBound 1)
  have realNegUpper : -value.re ≤ bound + 1 :=
    (Quadratic.neg_coordinate_le_sq_add_one value.re).trans
      (Arithmetic.add_le_add_right_direct realSquareBound 1)
  have imaginaryUpper : value.im ≤ bound + 1 :=
    (Quadratic.coordinate_le_sq_add_one value.im).trans
      (Arithmetic.add_le_add_right_direct imaginarySquareBound 1)
  have imaginaryNegUpper : -value.im ≤ bound + 1 :=
    (Quadratic.neg_coordinate_le_sq_add_one value.im).trans
      (Arithmetic.add_le_add_right_direct imaginarySquareBound 1)
  exact ⟨by
      simpa only [_root_.neg_neg] using
        Arithmetic.neg_le_neg_direct realNegUpper,
    realUpper,
    by
      simpa only [_root_.neg_neg] using
        Arithmetic.neg_le_neg_direct imaginaryNegUpper,
    imaginaryUpper⟩
end Purelib.Data.Gaussian.NormSq

end

namespace Purelib.Data.Gaussian.NormSq

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat

/-- An actual outer quadrance payment bounds the same Gaussian reciprocal.

The radius is at least one, and its product with the positive target is
at least one. Any original point beyond the radius square then has the
same reciprocal quadrance at most that target.
-/
public theorem reciprocal_le_of_outer_payment {radius target : Fraction.Rational}
    (oneLe : 1 ≤ radius) (positive : 0 < target) (paid : 1 ≤ radius * target)
    {point : Canonical} (outside : radius ^ 2 ≤ Norm.Basic.normSq point) :
    point ≠ 0 ∧ Norm.Basic.normSq point⁻¹ ≤ target := by
  have radiusNonnegative : 0 ≤ radius := (by decide : (0 : Fraction.Rational) ≤ 1).trans oneLe
  have radiusSquare : radius ≤ radius ^ 2 := by
    calc
      radius = 1 * radius := by ring1
      _ ≤ radius * radius := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
        oneLe radiusNonnegative
      _ = radius ^ 2 := (pow_two radius).symm
  have radiusBound : radius ≤ Norm.Basic.normSq point := radiusSquare.trans outside
  have normPositive : 0 < Norm.Basic.normSq point :=
    (by decide : (0 : Fraction.Rational) < 1).trans_le (oneLe.trans radiusBound)
  have nonzero : point ≠ 0 := by
    intro zero
    exact normPositive.ne' (Norm.Basic.normSq_eq_zero.mpr zero)
  have finalPayment : 1 ≤ target * Norm.Basic.normSq point :=
    (paid.trans (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      radiusBound positive.le)).trans_eq (Fraction.mul_comm _ _)
  have inverseBound : (Norm.Basic.normSq point)⁻¹ ≤ target := by
    apply Fraction.Order.Arithmetic.le_of_mul_le_mul_right_direct
      (c := Norm.Basic.normSq point) _ normPositive
    exact (Fraction.Field.inv_mul_cancel _ normPositive.ne').trans_le finalPayment
  have inverseRead : Norm.Basic.normSq point⁻¹ = (Norm.Basic.normSq point)⁻¹ :=
    (congrArg Norm.Basic.normSq (Field.inv_eq point)).trans (Field.normSq_inv point nonzero)
  exact ⟨nonzero, inverseRead.trans_le inverseBound⟩

end Purelib.Data.Gaussian.NormSq
