module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Data.Rat.Bounds.Abs
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Scaling the retained rational density under a positive determinant map -/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- A calibrated density's square differs from its determinant times the common reference square. -/
private theorem density_square_reference_error (grid : Quadrature)
    {parameter tolerance : Rational} (positive : 0 ≤ parameter)
    (paid : Fraction.abs (parameter * grid.read parameter ^ 2 - grid.read 1 ^ 2) ≤ tolerance) :
    Fraction.abs (grid.density parameter ^ 2 - parameter * grid.read 1 ^ 2) ≤ parameter * tolerance := by
  rw [show grid.density parameter ^ 2 - parameter * grid.read 1 ^ 2 =
      parameter * (parameter * grid.read parameter ^ 2 - grid.read 1 ^ 2) by
    unfold density
    ring1]
  rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative positive]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct paid positive

/-- A positive change of determinant scale transports the original finite density with a uniform error.

Both determinants and the Euclidean reference lie in the same positive
interval. The difference of the original density squares is controlled by
the two period payments. A lower bound from that interval cancels a common
positive factor and yields the displayed bound directly in rational arithmetic.
-/
public theorem density_scale_error (grid : Quadrature) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (containsOne : domain.Contains 1)
    {original shifted factor : Rational} (originalInside : domain.Contains original)
    (shiftedInside : domain.Contains shifted) (factorPositive : 0 < factor)
    (determinant : shifted = factor ^ 2 * original) :
    Fraction.abs (grid.density shifted - factor * grid.density original) ≤
      2 * (1 + domain.upper) * ((1 / 2 : Rational) ^ grid.depth * squareScale domain domain.lower) := by
  let error := (1 / 2 : Rational) ^ grid.depth * squareScale domain domain.lower
  let reference := grid.read 1
  let first := grid.density original
  let last := grid.density shifted
  let floor := shifted / (1 + domain.upper)
  have firstPositive := positive.trans_le originalInside.1
  have lastPositive := positive.trans_le shiftedInside.1
  have ceilingPositive : 0 < 1 + domain.upper :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
      (lastPositive.le.trans shiftedInside.2)
  have floorPositive : 0 < floor := Field.div_pos_direct lastPositive ceilingPositive
  have firstBound : Fraction.abs (first ^ 2 - original * reference ^ 2) ≤ original * error :=
    density_square_reference_error grid firstPositive.le
      (grid.parameter_square_to_one_error domain positive containsOne originalInside)
  have lastBound : Fraction.abs (last ^ 2 - shifted * reference ^ 2) ≤ shifted * error :=
    density_square_reference_error grid lastPositive.le
      (grid.parameter_square_to_one_error domain positive containsOne shiftedInside)
  have firstNonnegative : 0 ≤ first := (Field.div_pos_direct firstPositive ceilingPositive).le.trans
    (grid.density_lower firstPositive (Basic.le_refl _) originalInside.2)
  have floorLe : floor ≤ last := grid.density_lower lastPositive (Basic.le_refl _) shiftedInside.2
  have sumLe : floor ≤ last + factor * first :=
    (show floor = floor + 0 by ring1).le.trans
      (Arithmetic.add_le_add_direct floorLe (Arithmetic.mul_nonneg_direct factorPositive.le firstNonnegative))
  have split : last ^ 2 - (factor * first) ^ 2 =
      (last ^ 2 - shifted * reference ^ 2) +
        factor ^ 2 * -(first ^ 2 - original * reference ^ 2) := by
    rw [determinant]
    ring1
  have squareBound : Fraction.abs (last ^ 2 - (factor * first) ^ 2) ≤ 2 * shifted * error := by
    rw [split]
    refine (Bounds.Abs.abs_add_le_direct _ _).trans ?_
    rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_neg_direct,
      Bounds.Abs.abs_of_nonnegative (Arithmetic.sq_nonneg_direct factor)]
    calc
      _ ≤ shifted * error + factor ^ 2 * (original * error) := Arithmetic.add_le_add_direct lastBound
        (Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound (Arithmetic.sq_nonneg_direct factor))
      _ = 2 * shifted * error := by rw [determinant]; ring1
  have factored : last ^ 2 - (factor * first) ^ 2 = (last - factor * first) * (last + factor * first) := by
    ring1
  rw [factored, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative (floorPositive.le.trans sumLe)]
    at squareBound
  have cancel : 2 * (1 + domain.upper) * error * floor = 2 * shifted * error := by
    have scaled : floor * (1 + domain.upper) = shifted :=
      Fraction.Field.div_mul_cancel_of_ne _ _ ceilingPositive.ne'
    calc
      _ = 2 * (floor * (1 + domain.upper)) * error := by ring1
      _ = _ := by rw [scaled]
  have bound := (Arithmetic.mul_le_mul_of_nonneg_left_direct sumLe
    (Arithmetic.abs_nonneg_direct (last - factor * first))).trans squareBound
  change Fraction.abs (last - factor * first) ≤ 2 * (1 + domain.upper) * error
  exact Arithmetic.le_of_mul_le_mul_right_direct (bound.trans_eq cancel.symm) floorPositive

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
