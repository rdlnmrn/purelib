module

public import Purelib.Geometry.Surfaces.Implicit.Curvature
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Tactic.Ring

/-! # The cleared rational period integrand of an implicit surface -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The denominator after clearing the calibrated graph metric's normal partial. -/
public def periodDenominator (gradient : Vector3 Rational) (time : Rational) : Rational :=
  gradient.quadrance * (gradient.s ^ 2 * (1 - time) ^ 2 + gradient.quadrance * time ^ 2)

/-- The cleared denominator reads its original quadrance, normal square and quarter time. -/
public theorem periodDenominator_def (gradient : Vector3 Rational) (time : Rational) :
    periodDenominator gradient time =
      gradient.quadrance * (gradient.s ^ 2 * (1 - time) ^ 2 + gradient.quadrance * time ^ 2) :=
  (rfl)

/-- The cleared denominator factors as the same original quarter norm and two positive gradient factors. -/
public theorem periodDenominator_eq (gradient : Vector3 Rational) (time : Rational)
    (nonzero : gradient.s ≠ 0) :
    periodDenominator gradient time =
      gradient.quadrance * (gradient.s ^ 2 *
        QuarterPeriod.norm (Graph.gram (Graph.slope gradient)).determinant time) := by
  have scaled := gradient_quadrance_eq gradient nonzero
  unfold periodDenominator
  rw [show gradient.s ^ 2 * (1 - time) ^ 2 + gradient.quadrance * time ^ 2 =
      gradient.s ^ 2 * QuarterPeriod.norm (Graph.gram (Graph.slope gradient)).determinant time by
    rw [scaled]
    unfold QuarterPeriod.norm
    ring1]

/-- A positive square floor on the selected normal partial bounds the whole cleared denominator.

The induced Gram determinant is at least one, so the bound holds at
every rational time. The same actual normal partial supplies both square
factors in the floor.
-/
public theorem periodDenominator_floor (gradient : Vector3 Rational) (time floor : Rational)
    (positive : 0 < floor) (lower : floor ≤ gradient.s ^ 2) :
    floor ^ 2 / 2 ≤ periodDenominator gradient time := by
  have normalPositive := positive.trans_le lower
  have nonzero : gradient.s ≠ 0 := by
    intro zero
    rw [zero, show (0 : Rational) ^ 2 = 0 by decide +kernel] at normalPositive
    exact normalPositive.2 normalPositive.1
  let parameter := (Graph.gram (Graph.slope gradient)).determinant
  have metric : 1 ≤ parameter := Graph.gram_determinant_floor _
  have quadrance : floor ≤ gradient.quadrance := by
    rw [gradient_quadrance_eq gradient nonzero]
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct metric normalPositive.le
    rw [mul_one] at scaled
    exact lower.trans scaled
  have normFloor := QuarterPeriod.floor_le_norm (lower := 1) (by decide +kernel) le_rfl metric time
  have halfNonnegative := Field.div_nonneg_direct positive.le (show (0 : Rational) ≤ 2 by decide +kernel)
  have half : floor / 2 ≤ gradient.s ^ 2 * QuarterPeriod.norm parameter time := by
    have rise := Arithmetic.mul_le_mul_direct lower normFloor
      (show (0 : Rational) ≤ 1 / 2 by decide +kernel) normalPositive.le
    rw [Fraction.Field.div_eq_mul_inv_direct floor 2]
    rw [Fraction.Field.div_eq_mul_inv_direct 1 2, one_mul] at rise
    exact rise
  calc
    floor ^ 2 / 2 = floor * (floor / 2) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ ≤ gradient.quadrance * (gradient.s ^ 2 * QuarterPeriod.norm parameter time) :=
      Arithmetic.mul_le_mul_direct quadrance half halfNonnegative (positive.le.trans quadrance)
    _ = periodDenominator gradient time := (periodDenominator_eq gradient time nonzero).symm

/-- The original signed period slice is one rational cofactor quotient.

The numerator contracts the original Hessian adjugate with the original
gradient twice. The denominator uses its quadrance, its selected normal
partial, and the original auxiliary time.
-/
public theorem periodDensity_eq_quotient (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (time : Rational) (nonzero : gradient.s ≠ 0) :
    periodDensity gradient ambient time =
      Graph.pairing ambient.adjugate gradient gradient / periodDenominator gradient time := by
  let parameter := (Graph.gram (Graph.slope gradient)).determinant
  let norm := QuarterPeriod.norm parameter time
  let coefficient := Graph.pairing ambient.adjugate gradient gradient
  have parameterPositive := (show (0 : Rational) < 1 by decide +kernel).trans_le
    (Graph.gram_determinant_floor (Graph.slope gradient))
  have normPositive : 0 < norm := QuarterPeriod.norm_pos parameterPositive time
  have pivotPositive : 0 < gradient.s ^ 2 := Arithmetic.exact_rational_sq_pos nonzero
  have squarePos : 0 < gradient.quadrance := by
    rw [gradient_quadrance_eq gradient nonzero]
    exact Arithmetic.mul_pos_direct pivotPositive parameterPositive
  have denomPositive : 0 < periodDenominator gradient time := by
    rw [periodDenominator_eq gradient time nonzero]
    exact Arithmetic.mul_pos_direct squarePos (Arithmetic.mul_pos_direct pivotPositive normPositive)
  rw [periodDensity_eq, gaussian_eq_adjugate]
  change coefficient / gradient.quadrance ^ 2 * (parameter * norm⁻¹) =
    coefficient / periodDenominator gradient time
  rw [← Fraction.Field.div_eq_mul_inv_direct parameter norm, Fraction.Field.div_mul_div_direct]
  apply Fraction.Field.div_eq_div_of_cross_mul
    (Fraction.Field.mul_ne_zero_direct (Fraction.Field.pow_ne_zero_direct _ squarePos.ne' 2) normPositive.ne')
    denomPositive.ne'
  rw [periodDenominator_eq gradient time nonzero]
  calc
    coefficient * parameter * (gradient.quadrance * (gradient.s ^ 2 * norm)) =
      coefficient * ((gradient.s ^ 2 * parameter) * gradient.quadrance * norm) := by ring1
    _ = _ := by
      rw [← gradient_quadrance_eq gradient nonzero]
      ring1

/-- Evaluate the compact rational quotient directly on the original jet and auxiliary time. -/
public def periodQuotient (gradient : Vector3 Rational) (ambient : Matrix3 Rational) (time : Rational) :
    Rational :=
  Graph.pairing ambient.adjugate gradient gradient / periodDenominator gradient time

/-- The compact evaluator agrees with the original signed period density at every regular jet. -/
public theorem periodQuotient_eq_density (gradient : Vector3 Rational) (ambient : Matrix3 Rational) (time : Rational)
    (nonzero : gradient.s ≠ 0) : periodQuotient gradient ambient time = periodDensity gradient ambient time :=
  (periodDensity_eq_quotient gradient ambient time nonzero).symm

/-- Retain the cofactor and both gradient factors before reading several auxiliary times. -/
public def preparePeriodQuotient (gradient : Vector3 Rational) (ambient : Matrix3 Rational) :
    {read : Rational → Rational // ∀ time, read time = periodQuotient gradient ambient time} :=
  let cofactor := Graph.pairing ambient.adjugate gradient gradient
  let quadrance := gradient.quadrance
  let pivotSq := gradient.s ^ 2
  ⟨(fun time => cofactor / (quadrance * (pivotSq * (1 - time) ^ 2 + quadrance * time ^ 2))), fun _ => rfl⟩

end Purelib.Geometry.Surfaces.Implicit
