module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.InversePower
public import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Uniform angle capacities of one inverse-power chart -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_eq_zero)
open Gaussian.Power.Bounds (inverseSlope)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (inversePowerRemainderBound)

/-- Return one common upper cap for the native join and Taylor terms of the same chart.

The same positive floor bounds the inverse-power norm at all observations.
The chart box supplies the fixed variation and Taylor coefficients.
-/
@[expose] public def inversePowerChartCapacity
    (degree : Nat.Positive.RootDegree) (box : Box) (lower : Rational) : Rational :=
  max (2 * (inverseSlope box.normSqBound lower degree.value + 1))
    ((lower ^ degree.value)⁻¹ * Rat.Fraction.abs (inversePowerRemainderBound degree box lower))

/-- The same chart cap pays the native join factor. -/
public theorem inversePowerChartCapacity_join_le
    (degree : Nat.Positive.RootDegree) (box : Box) (lower : Rational) :
    2 * (inverseSlope box.normSqBound lower degree.value + 1) ≤ inversePowerChartCapacity degree box lower :=
  Basic.le_max_left _ _

/-- The same chart cap bounds the Taylor factor at every retained starting observation. -/
public theorem inversePowerChartCapacity_remainder_le
    (degree : Nat.Positive.RootDegree) (box : Box)
    {lower : Rational} (positive : 0 < lower) {point : Canonical} (bounded : lower ≤ normSq point) :
    normSq ((point ^ degree.value)⁻¹) * inversePowerRemainderBound degree box lower ≤
      inversePowerChartCapacity degree box lower := by
  have nonzero : point ≠ 0 := fun zero => (positive.trans_le bounded).ne' (normSq_eq_zero.mpr zero)
  have upper : normSq ((point ^ degree.value)⁻¹) ≤ (lower ^ degree.value)⁻¹ := by
    rw [Gaussian.Field.inv_eq, Gaussian.Field.normSq_inv _ (Gaussian.Power.pow_ne_zero_direct point nonzero _),
      Gaussian.Power.normSq_pow]
    exact Field.inv_le_inv_of_pos_direct (Arithmetic.pow_pos_direct positive _)
      (Arithmetic.pow_le_pow_direct positive.le bounded _)
  let remainder := inversePowerRemainderBound degree box lower
  have less : remainder ≤ Rat.Fraction.abs remainder := Basic.le_max_left _ _
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct less (Gaussian.Norm.Basic.normSq_nonneg
    ((point ^ degree.value)⁻¹))
  have bound := Arithmetic.mul_le_mul_of_nonneg_right_direct upper (Arithmetic.abs_nonneg_direct remainder)
  exact scaled.trans (bound.trans (Basic.le_max_right _ _))

end Purelib.Integration.Energy.AffineTriangle
