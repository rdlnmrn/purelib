module

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean.Turning
public import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Original clock derivatives on the two upper-right corner sectors -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Point (environment environment_zero)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original affine rational coordinate with a retained starting value and velocity. -/
private def affine (start speed : Rational) : RationalFunction 2 :=
  .add (.constant start) (.mul (.constant speed) (.coordinate 0))

/-- Original affine expressions have a defined retained denominator at every tag. -/
private theorem affine_defined (start speed time : Rational) :
    (affine start speed).Defined (environment ⟨time, 0⟩) :=
  RationalFunction.defined_add _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (RationalFunction.defined_constant _ _)
      (RationalFunction.defined_ofPolynomial _ _))

/-- The affine expression evaluates the original starting value and speed at the actual tag. -/
private theorem affine_eval (start speed time : Rational) :
    (affine start speed).eval (environment ⟨time, 0⟩) = start + speed * time := by
  let env := environment (⟨time, 0⟩ : Purelib.Geometry.Plane.Point Rational)
  have coord : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
  have constant := RationalFunction.defined_constant env speed
  change (affine start speed).eval env = _
  unfold affine
  rw [RationalFunction.eval_add _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ constant coord), RationalFunction.eval_mul,
    RationalFunction.eval_constant, RationalFunction.eval_constant, RationalFunction.eval_coordinate]
  exact congrArg (fun value : Rational => start + speed * value) (environment_zero _)

/-- The exact derivative of the retained affine clock is its original speed. -/
private theorem affine_derivative (start speed time : Rational) :
    ((affine start speed).derivative 0).eval (environment ⟨time, 0⟩) = speed := by
  let env := environment (⟨time, 0⟩ : Purelib.Geometry.Plane.Point Rational)
  have coord : (RationalFunction.coordinate 0).Defined env := RationalFunction.defined_ofPolynomial _ _
  have constant := RationalFunction.defined_constant env speed
  change ((affine start speed).derivative 0).eval env = _
  unfold affine
  rw [RationalFunction.derivative_eval_add _ _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ constant coord),
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_mul _ _ _ _ constant coord,
    RationalFunction.derivative_eval_constant, RationalFunction.derivative_eval_coordinate, ite_eq_left rfl,
    RationalFunction.eval_constant]
  ring1

/-- Fractional affine motion preserves the actual finite exact quotient derivative. -/
private theorem fractional_derivative (a b c d time : Rational) (nonzero : c + d * time ≠ 0) :
    (((affine a b).div (affine c d)).derivative 0).eval (environment ⟨time, 0⟩) =
      (b * c - a * d) * ((c + d * time) ^ 2)⁻¹ := by
  apply ((RationalFunction.derivative_eval_div 0 _ _ _ (affine_defined a b time) (affine_defined c d time)
    (fun zero => nonzero ((affine_eval c d time).symm.trans zero))).trans ?_)
  rw [affine_derivative, affine_derivative, affine_eval, affine_eval, Fraction.Field.div_eq_mul_inv_direct]
  apply congrArg₂ (fun value scale : Rational => value * scale)
  · ring1
  · exact congrArg (fun value : Rational => value⁻¹) (by ring1)

/-- The actual quotient derivative supplying the upper-right corner's original first clock speed. -/
public def rightQuarterVelocity (time : Rational) : Rational :=
  (((affine 0 1).div (affine 1 2)).derivative 0).eval (environment ⟨time, 0⟩)

/-- The actual quotient derivative supplying the upper-right corner's original slope clock speed. -/
public def rightSlopeVelocity (slope : Rational) : Rational :=
  (((affine 1 0).div (affine 3 (-1))).derivative 0).eval (environment ⟨slope, 0⟩)

/-- The retained quarter clock and retained derivative come from the same exact quotient. -/
public theorem rightQuarterVelocity_eq {time : Rational} (inside : extent.Contains time) :
    rightQuarterVelocity time = ((1 + 2 * time) ^ 2)⁻¹ := by
  have positive : 0 < 1 + 2 * time := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
    (Arithmetic.mul_nonneg_direct (by decide +kernel) inside.1)
  unfold rightQuarterVelocity
  rw [fractional_derivative 0 1 1 2 time positive.ne', show (1 : Rational) * 1 - 0 * 2 = 1 by decide +kernel,
    Fraction.Field.one_mul]

/-- The retained slope clock and retained derivative come from the same exact quotient. -/
public theorem rightSlopeVelocity_eq {slope : Rational} (upper : slope ≤ 2) :
    rightSlopeVelocity slope = ((3 - slope) ^ 2)⁻¹ := by
  have change : (3 : Rational) + (-1) * slope = 3 - slope := by ring1
  have positive : 0 < 3 - slope := Arithmetic.sub_pos_direct (upper.trans_lt (by decide +kernel))
  unfold rightSlopeVelocity
  rw [fractional_derivative 1 0 3 (-1) slope ((change.trans_ne positive.ne')),
    show (0 : Rational) * 3 - 1 * -1 = 1 by decide +kernel, Fraction.Field.one_mul, change]

/-- The actual quarter clock is forward on the original unit parameter interval. -/
public theorem rightQuarterClock_mono {first last : Rational} (firstInside : extent.Contains first)
    (lastInside : extent.Contains last) (ordered : first ≤ last) :
    rightQuarterClock first ≤ rightQuarterClock last := by
  have firstPositive : 0 < 1 + 2 * first := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
    (Arithmetic.mul_nonneg_direct (by decide +kernel) firstInside.1)
  have lastPositive : 0 < 1 + 2 * last := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
    (Arithmetic.mul_nonneg_direct (by decide +kernel) lastInside.1)
  apply Field.div_le_div_of_cross firstPositive lastPositive
  calc
    first * (1 + 2 * last) = first + 2 * first * last := by ring1
    _ ≤ last + 2 * first * last := Arithmetic.add_le_add_direct ordered (Basic.le_refl _)
    _ = last * (1 + 2 * first) := by ring1

/-- The actual slope clock is forward on the original nonnegative slope interval ending at two. -/
public theorem rightSlopeClock_mono {first last : Rational} (lastUpper : last ≤ 2) (ordered : first ≤ last) :
    rightSlopeClock first ≤ rightSlopeClock last := by
  have lastPositive : 0 < 3 - last := Arithmetic.sub_pos_direct (lastUpper.trans_lt (by decide +kernel))
  have firstPositive : 0 < 3 - first :=
    Arithmetic.sub_pos_direct ((ordered.trans lastUpper).trans_lt (by decide +kernel))
  apply Field.div_le_div_of_cross firstPositive lastPositive
  rw [Fraction.Field.one_mul, Fraction.Field.one_mul]
  exact Arithmetic.sub_le_sub_left_direct ordered 3

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean
