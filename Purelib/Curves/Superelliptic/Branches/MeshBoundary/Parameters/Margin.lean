module

public import Purelib.Curves.Superelliptic.Branches.Grid
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The derivative margin of the original outer reciprocal transport -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius (one_le_denseLargeSquareRadius)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation (Budget margin)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

/-- The native reciprocal budget reads the exact inverse-radius-squared margin of the held square. -/
public theorem reciprocal_margin (bank : BranchGrid neighborhoods higher) {degree : RootDegree}
    {upper : Rational} (budget : Budget bank.ambient.normSqBound⁻¹ upper degree) :
    margin budget.lower = (1 / 8 : Rational) * (bank.radius ^ 2)⁻¹ := by
  let radius := bank.radius
  let inverse := (radius ^ 2)⁻¹
  have radiusOne : 1 ≤ radius := (one_le_denseLargeSquareRadius curve.polynomial).trans bank.radius_ge
  have squareOne : 1 ≤ radius ^ 2 := by
    have bounded := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) radiusOne 2
    exact (show (1 : Rational) = 1 ^ 2 by decide).trans_le bounded
  have inverseOne : inverse ≤ 1 :=
    (Field.inv_le_inv_of_pos_direct (by decide : (0 : Rational) < 1) squareOne).trans_eq (by decide)
  have squareRead : bank.ambient.normSqBound = 2 * radius ^ 2 :=
    (congrArg Box.normSqBound bank.ambient_eq).trans
      (Box.Square.Symmetric.Norm.symmetric_normSqBound radius bank.radius_positive.le)
  have lowerRead : budget.lower = (2 * radius ^ 2)⁻¹ :=
    budget.lower_eq.trans (congrArg Inv.inv squareRead)
  have scale : budget.lower / 4 = (1 / 8 : Rational) * inverse := by
    rw [lowerRead, Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct,
      Purelib.Data.Rat.Fraction.Field.inv_mul_direct]
    change (2 : Rational)⁻¹ * inverse * (4 : Rational)⁻¹ = (1 / 8 : Rational) * inverse
    have factor : (2 : Rational)⁻¹ * (4 : Rational)⁻¹ = (1 / 8 : Rational) := by decide
    exact (show (2 : Rational)⁻¹ * inverse * (4 : Rational)⁻¹ =
      ((2 : Rational)⁻¹ * (4 : Rational)⁻¹) * inverse by ring1).trans (congrArg (· * inverse) factor)
  have clipped : (1 / 8 : Rational) * inverse ≤ (1 / 8 : Rational) :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inverseOne (by decide : (0 : Rational) ≤ 1 / 8)).trans_eq
      (by ring1)
  unfold margin
  rw [scale, Basic.min_eq_right clipped]

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
