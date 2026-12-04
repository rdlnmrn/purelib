module

import Purelib.RationalFunctions.Ascending.Rational.Bounds.Coordinates
import Purelib.Tactic.Ring

/-!
# Original rational derivative after common-factor cancellation

The original expression has a nonconstant common factor and is defined at
the tested point. The theorem does not extend the original map to removable
irrational roots or establish a denominator floor there.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.ReducedDerivative

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Ascending.Rational.Dense (toDense)
open Purelib.RationalFunctions.Ascending.Rational.Basic

/-- The original expression has numerator `(t - 1)(t + 1)` and denominator `(t - 1)(t + 2)`. -/
private def expression : RationalPolynomial := ⟨⟨[-1, 0, 1]⟩, ⟨[-2, 1, 1]⟩⟩

/-- The original dense numerator table. -/
private def numerator := toDense expression.numerator

/-- The original dense denominator table. -/
private def denominator := toDense expression.denominator

/-- The retained nonconstant common factor. -/
private def factor : DensePolynomial Rational := ⟨[1, -1]⟩

/-- The retained numerator cofactor. -/
private def reducedNumerator : DensePolynomial Rational := ⟨[1, 1]⟩

/-- The retained denominator cofactor. -/
private def reducedDenominator : DensePolynomial Rational := ⟨[1, 2]⟩

/-- The original numerator has the displayed finite factorization. -/
private theorem numeratorFactor : Dense.Rational.Factorization numerator factor reducedNumerator := by
  apply Dense.Rational.Factorization.factorizationOfEvals
  intro time
  change (toDense expression.numerator).eval time = _
  rw [Ascending.Rational.Dense.eval]
  change -1 + time * (0 + time * (1 + time * 0)) =
    ((0 * time + 1) * time + -1) * ((0 * time + 1) * time + 1)
  ring1

/-- The original denominator has the displayed finite factorization. -/
private theorem denominatorFactor : Dense.Rational.Factorization denominator factor reducedDenominator := by
  apply Dense.Rational.Factorization.factorizationOfEvals
  intro time
  change (toDense expression.denominator).eval time = _
  rw [Ascending.Rational.Dense.eval]
  change -2 + time * (1 + time * (1 + time * 0)) =
    ((0 * time + 1) * time + -1) * ((0 * time + 1) * time + 2)
  ring1

/-- The original denominator is nonzero at two. -/
private theorem defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate 2) := by decide

/-- The original derivative is the derivative of the retained reduced quotient at the defined point. -/
theorem derivative : expression.derivativeEval (Gaussian.Cast.Path.ofCoordinate 2) =
    (⟨1 / 16, 0⟩ : Canonical) := by
  have transport := RationalPolynomial.dense_derivativeEval_factor expression numerator denominator rfl rfl
    factor reducedNumerator reducedDenominator numeratorFactor denominatorFactor 2 defined
  have reading :
      (⟨((Dense.Derivative.derivative reducedNumerator).eval 2 * reducedDenominator.eval 2 -
        reducedNumerator.eval 2 * (Dense.Derivative.derivative reducedDenominator).eval 2) /
          reducedDenominator.eval 2 ^ 2, 0⟩ : Canonical) = ⟨1 / 16, 0⟩ := by decide
  exact transport.trans reading

end TestPurelib.Approximation.Gaussian.Logarithm.ReducedDerivative
