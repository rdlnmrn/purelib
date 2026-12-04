module

public import Purelib.RationalFunctions.Curve.Logarithm
import Purelib.RationalFunctions.Ascending.Rational.Bounds.Interval
import Purelib.Approximation.Rational.Segment.Increment
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Tactic.Ring

/-!
# Monotonicity of original rational parameterizations

Finite reduction and quotient remainder bounds establish forward order for the
original parameter map at every pair of rational unit-cell points.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Parameterization

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Ascending.Rational.Basic

/-- A parameterization's original real readings preserve the order of any two unit-cell points.

The original range bounds its quotient, whose own Euclidean reduction supplies
positive denominator clearance. The retained reduced derivative and finite
Taylor caches provide a quadratic local increment estimate; finite midpoint
subdivision removes its remainder. -/
theorem monotone {map : RationalPolynomial} {start stop : Rational}
    (p : Parameterization map start stop) {first last : Rational}
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1)
    (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) (ordered : first ≤ last) :
    (map.eval (Gaussian.Cast.Path.ofCoordinate first)).re ≤
      (map.eval (Gaussian.Cast.Path.ofCoordinate last)).re := by
  let interval : Rat.Interval := ⟨0, 1, by decide⟩
  let bounds : Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  let defined (time : Rational) (inside : bounds.Contains time) := p.defined time inside.1 inside.2
  let floor := map.reducedFloor bounds (max (start ^ 2) (stop ^ 2)) defined (by
    intro time inside
    exact Purelib.Geometry.Rational.Box.sq_le_endpoint_max
      (p.range time inside.1 inside.2).1 (p.range time inside.1 inside.2).2)
  let result := floor.result
  let numerator := result.pFactor
  let denominator := result.qFactor
  let values := Quotient.Values.ofPolynomials numerator denominator
    (Dense.Derivative.derivative numerator) (Dense.Derivative.derivative denominator) bounds
  let budget := Quotient.remainderBound values.numeratorBounds values.denominatorBounds
    values.numeratorDerivativeBounds values.denominatorDerivativeBounds
    values.numeratorTaylor values.denominatorTaylor floor.floor
  have budgetNonnegative : 0 ≤ budget := Quotient.Values.remainder_nonnegative values floor.floor floor.positive
  let coefficient := budget + 1
  have coefficientNonnegative : 0 ≤ coefficient :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct budgetNonnegative (by decide))
  have budgetSquare : budget ≤ coefficient ^ 2 := by
    have square := Arithmetic.sq_nonneg_direct budget
    have sum := Arithmetic.add_le_add_direct square budgetNonnegative
    have sum := Arithmetic.add_le_add_direct sum (by decide : (0 : Rational) ≤ 1)
    have identity : budget + (budget ^ 2 + budget + 1) = coefficient ^ 2 := by
      dsimp only [coefficient]; ring1
    have nonnegative : 0 ≤ budget ^ 2 + budget + 1 := by
      simpa only [Fraction.Field.zero_add] using sum
    have add := Arithmetic.add_le_add_direct (le_refl budget) nonnegative
    have zero : budget + 0 = budget := by ring1
    rw [zero, identity] at add
    exact add
  have numeratorFactor : Dense.Rational.Factorization (Dense.toDense map.numerator) result.gcd numerator := by
    apply Dense.Rational.Factorization.factorizationOfEvals
    exact result.pIdentity
  have denominatorFactor : Dense.Rational.Factorization (Dense.toDense map.denominator) result.gcd denominator := by
    apply Dense.Rational.Factorization.factorizationOfEvals
    exact result.qIdentity
  have localBound : ∀ {x y}, interval.Contains x → interval.Contains y → y ≤ x →
      0 * (x - y) - coefficient * (x - y) ^ 2 ≤
        (map.eval (Gaussian.Cast.Path.ofCoordinate x)).re -
          (map.eval (Gaussian.Cast.Path.ofCoordinate y)).re := by
    intro x y xInside yInside xy
    have xb : bounds.Contains x := xInside
    have yb : bounds.Contains y := yInside
    have remainder := Quotient.remainder_sq_le numerator denominator
      (Dense.Derivative.derivative numerator) (Dense.Derivative.derivative denominator) bounds rfl rfl
      values.numeratorBounds values.denominatorBounds
      values.numeratorDerivativeBounds values.denominatorDerivativeBounds
      values.numeratorBounds_original values.denominatorBounds_original
      values.numeratorDerivativeBounds_original values.denominatorDerivativeBounds_original
      values.numeratorTaylor values.denominatorTaylor values.numeratorTaylor_original values.denominatorTaylor_original
      floor.floor floor.positive floor.lower xb yb
    let derivative := ((Dense.Derivative.derivative numerator).eval y * denominator.eval y -
      numerator.eval y * (Dense.Derivative.derivative denominator).eval y) / denominator.eval y ^ 2
    have derivativeNonnegative : 0 ≤ derivative := by
      have transfer := map.dense_derivativeEval_factor _ _ rfl rfl result.gcd numerator denominator
        numeratorFactor denominatorFactor y (defined y yb)
      have forward := p.forward y yb.1 yb.2
      rw [transfer] at forward
      exact forward
    have readX := floor.readback x xb
    have readY := floor.readback y yb
    have widthNonnegative := Arithmetic.sub_nonneg_direct xy
    have tangentNonnegative := Arithmetic.mul_nonneg_direct derivativeNonnegative widthNonnegative
    have widthSquareNonnegative := Arithmetic.sq_nonneg_direct (x - y)
    have radiusNonnegative := Arithmetic.mul_nonneg_direct coefficientNonnegative widthSquareNonnegative
    have widthFourthNonnegative : 0 ≤ (x - y) ^ 4 := by
      have square := Arithmetic.sq_nonneg_direct ((x - y) ^ 2)
      have identity : ((x - y) ^ 2) ^ 2 = (x - y) ^ 4 := by ring1
      rw [identity] at square
      exact square
    have squared : (numerator.eval x / denominator.eval x - numerator.eval y / denominator.eval y -
        derivative * (x - y)) ^ 2 ≤ (coefficient * (x - y) ^ 2) ^ 2 := by
      calc
        _ ≤ budget * (x - y) ^ 4 := remainder
        _ ≤ coefficient ^ 2 * (x - y) ^ 4 :=
          Arithmetic.mul_le_mul_of_nonneg_right_direct budgetSquare widthFourthNonnegative
        _ = _ := by ring1
    have lower := Arithmetic.neg_le_of_sq_le_sq_direct radiusNonnegative squared
    rw [readX, readY]
    change 0 * (x - y) - coefficient * (x - y) ^ 2 ≤
      numerator.eval x / denominator.eval x - numerator.eval y / denominator.eval y
    have add := Arithmetic.add_le_add_direct lower tangentNonnegative
    have leftIdentity : -(coefficient * (x - y) ^ 2) + 0 =
        0 * (x - y) - coefficient * (x - y) ^ 2 := by ring1
    have rightIdentity : (numerator.eval x / denominator.eval x - numerator.eval y / denominator.eval y -
        derivative * (x - y)) + derivative * (x - y) =
        numerator.eval x / denominator.eval x - numerator.eval y / denominator.eval y := by ring1
    rw [leftIdentity, rightIdentity] at add
    exact add
  have conclusion := Approximation.Rational.Segment.Increment.remove_quadratic
    (fun t => (map.eval (Gaussian.Cast.Path.ofCoordinate t)).re) interval 0 coefficient coefficientNonnegative
    localBound ⟨lastLower, lastUpper⟩ ⟨firstLower, firstUpper⟩ ordered
  apply Arithmetic.le_of_sub_nonneg_direct
  simpa only [Fraction.Field.zero_mul_direct] using conclusion

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Parameterization

end
