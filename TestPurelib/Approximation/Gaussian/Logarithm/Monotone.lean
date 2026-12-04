module

import Purelib.RationalFunctions.Curve.Logarithm.Parameterization.Monotone
import Purelib.Data.Rat.Fraction.Square.Check
import Purelib.RationalFunctions.Ascending.Rational.Bounds.Coordinates
import Purelib.Tactic.Ring

/-!
# Original common-factor parameterization

The original map `t * (t² - 1/2) / (t² - 1/2)` is defined at every
rational point, including throughout the unit cell. Its original expression
and quotient-rule derivative supply the parameterization used by the general
monotonicity theorem.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.Monotone

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Ascending.Rational.Dense (toDense)
open Purelib.RationalFunctions.Ascending.Rational.Basic
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

/-- The original, unreduced common-factor expression. -/
private def map : RationalPolynomial := ⟨⟨[0, -(1 / 2), 0, 1]⟩, ⟨[-(1 / 2), 0, 1]⟩⟩

/-- The retained common factor in descending coefficient order. -/
private def factor : DensePolynomial Rational := ⟨[1, 0, -(1 / 2)]⟩

/-- The retained linear numerator factor. -/
private def numerator : DensePolynomial Rational := ⟨[1, 0]⟩

/-- The retained constant denominator factor. -/
private def denominator : DensePolynomial Rational := ⟨[1]⟩

/-- The original numerator is the product of its displayed factors. -/
private theorem numeratorFactor : Dense.Rational.Factorization (toDense map.numerator) factor numerator := by
  apply Dense.Rational.Factorization.factorizationOfEvals
  intro time
  rw [Ascending.Rational.Dense.eval]
  change 0 + time * (-(1 / 2) + time * (0 + time * (1 + time * 0))) =
    (((0 * time + 1) * time + 0) * time + -(1 / 2)) * ((0 * time + 1) * time + 0)
  ring1

/-- The original denominator is the product of its displayed factors. -/
private theorem denominatorFactor : Dense.Rational.Factorization (toDense map.denominator) factor denominator := by
  apply Dense.Rational.Factorization.factorizationOfEvals
  intro time
  rw [Ascending.Rational.Dense.eval]
  change -(1 / 2) + time * (0 + time * (1 + time * 0)) =
    (((0 * time + 1) * time + 0) * time + -(1 / 2)) * (0 * time + 1)
  ring1

/-- The original denominator has no rational zero. -/
private theorem scalarNonzero (time : Rational) :
    Ascending.Rational.Evaluation.scalarEval time map.denominator ≠ 0 := by
  intro zero
  have excluded := (Rat.Fraction.Square.inspect (1 / 2)).not_square_of_missing (by decide +kernel) time
  apply excluded
  change -(1 / 2) + time * (0 + time * (1 + time * 0)) = 0 at zero
  calc
    time * time = (-(1 / 2) + time * (0 + time * (1 + time * 0))) + 1 / 2 := by ring1
    _ = 1 / 2 := by rw [zero]; ring1

/-- The original expression is defined at every rational point. -/
private theorem defined (time : Rational) : map.Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  map.defined_scalar time (scalarNonzero time)

/-- At a rational point the original, unreduced quotient reads that point. -/
private theorem reading (time : Rational) :
    map.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate time := by
  change map.eval ⟨time, 0⟩ = ⟨time, 0⟩
  rw [map.eval_scalar time (scalarNonzero time)]
  apply Gaussian.Basic.ext <;> dsimp only [Gaussian.Cast.Path.ofCoordinate]
  · change (0 + time * (-(1 / 2) + time * (0 + time * (1 + time * 0)))) /
      (-(1 / 2) + time * (0 + time * (1 + time * 0))) = time
    have identity : 0 + time * (-(1 / 2) + time * (0 + time * (1 + time * 0))) =
        time * (-(1 / 2) + time * (0 + time * (1 + time * 0))) := by ring1
    rw [identity]
    have nonzero : -(1 / 2) + time * (0 + time * (1 + time * 0)) ≠ 0 := scalarNonzero time
    apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
    rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]

/-- The original quotient-rule derivative is one at every rational point. -/
private theorem derivative (time : Rational) :
    map.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = (1 : Canonical) := by
  have transfer := map.dense_derivativeEval_factor _ _ rfl rfl factor numerator denominator
    numeratorFactor denominatorFactor time (defined time)
  rw [transfer]
  change (⟨((0 * time + 1) * (0 * time + 1) - ((0 * time + 1) * time + 0) * 0) /
    (0 * time + 1) ^ 2, 0⟩ : Canonical) = 1
  have top : (0 * time + 1) * (0 * time + 1) - ((0 * time + 1) * time + 0) * 0 =
      (1 : Rational) := by ring1
  have bottom : (0 * time + 1) ^ 2 = (1 : Rational) := by ring1
  rw [top, bottom]
  decide

/-- The original map supplies the entire parameterization, including its own range and Jacobian. -/
private theorem parameterization : Parameterization map 0 1 := by
  refine ⟨by decide, ?_, ?_, reading 0, reading 1, ?_, ?_, ?_⟩
  · intro time _ _; exact defined time
  · intro time _ _; rw [reading]; rfl
  · intro time lower upper; rw [reading]; exact ⟨lower, upper⟩
  · intro time lower upper; exact ⟨time, lower, upper, reading time⟩
  · intro time _ _; rw [derivative]; decide

/-- Any two ordered unit-cell points retain the original map's order. -/
theorem original_monotone {first last : Rational}
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1)
    (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) (ordered : first ≤ last) :
    (map.eval (Gaussian.Cast.Path.ofCoordinate first)).re ≤
      (map.eval (Gaussian.Cast.Path.ofCoordinate last)).re :=
  parameterization.monotone firstLower firstUpper lastLower lastUpper ordered

/-- A second original map with no common factor: the identity rational expression. -/
private def identityMap : RationalPolynomial :=
  ⟨Ascending.Rational.Basic.linear 0 1, Ascending.Rational.Basic.constant 1⟩

/-- The original identity expression reads each rational parameter. -/
private theorem identity_reading (time : Rational) :
    identityMap.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate time := by
  change (0 + Gaussian.Cast.Path.ofCoordinate time * (Gaussian.Scale.scale 1 1 +
    Gaussian.Cast.Path.ofCoordinate time * 0)) / (Gaussian.Scale.scale 1 1 +
    Gaussian.Cast.Path.ofCoordinate time * 0) = _
  have scale : Gaussian.Scale.scale 1 (1 : Canonical) = 1 := by decide
  rw [scale, Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero, Gaussian.Basic.mul_one,
    Gaussian.Basic.zero_add, Purelib.Algebra.Field.ExplicitField.div_one]

/-- The original identity expression has unit quotient-rule derivative. -/
private theorem identity_derivative (time : Rational) :
    identityMap.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = 1 := by
  change ((Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0) *
    (Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0) -
    (0 + Gaussian.Cast.Path.ofCoordinate time * (Gaussian.Scale.scale 1 1 +
      Gaussian.Cast.Path.ofCoordinate time * 0)) * 0) /
      ((Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0) *
        (Gaussian.Scale.scale 1 1 + Gaussian.Cast.Path.ofCoordinate time * 0)) = _
  have scale : Gaussian.Scale.scale 1 (1 : Canonical) = 1 := by decide
  rw [scale, Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero, Gaussian.Basic.one_mul]
  rw [Gaussian.Basic.mul_zero, Gaussian.Basic.sub_zero, Purelib.Algebra.Field.ExplicitField.div_one]

/-- The original identity expression itself satisfies the whole parameterization contract. -/
private theorem identity_parameterization : Parameterization identityMap 0 1 := by
  refine ⟨by decide, ?_, ?_, identity_reading 0, identity_reading 1, ?_, ?_, ?_⟩
  · intro time _ _
    change Gaussian.Scale.scale 1 (1 : Canonical) + Gaussian.Cast.Path.ofCoordinate time * 0 ≠ 0
    rw [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
    decide
  · intro time _ _; rw [identity_reading]; rfl
  · intro time lower upper; rw [identity_reading]; exact ⟨lower, upper⟩
  · intro time lower upper; exact ⟨time, lower, upper, identity_reading time⟩
  · intro time _ _; rw [identity_derivative]; decide

/-- Monotonicity applies to the independent original identity expression. -/
theorem identity_monotone {first last : Rational}
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1)
    (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) (ordered : first ≤ last) :
    (identityMap.eval (Gaussian.Cast.Path.ofCoordinate first)).re ≤
      (identityMap.eval (Gaussian.Cast.Path.ofCoordinate last)).re :=
  identity_parameterization.monotone firstLower firstUpper lastLower lastUpper ordered

end TestPurelib.Approximation.Gaussian.Logarithm.Monotone
