module

public import Purelib.Polynomial.Ascending.Rational.Dense
public import Purelib.Polynomial.Ascending.Rational.Secant
public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Scalar-interval bounds for the original polynomial secant

The retained dense value and derivative Horner objects bound the same original
ascending polynomial's finite secant kernel, including its diagonal.
-/

public section

namespace Purelib.Polynomial.Ascending.Rational.Secant

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

/-- Bound the original polynomial secant by the retained value and derivative Horner ceilings.

Off the diagonal the exact difference factorization and original Lipschitz bound permit positive-square
cancellation. On the diagonal the same finite kernel reads the original formal derivative.
-/
theorem normSq_le_of_horner (polynomial : Basic.CoefficientPolynomial)
    (dense derivative : DensePolynomial Rational) (denseOriginal : dense = Dense.toDense polynomial)
    (derivativeOriginal : derivative = Dense.Derivative.derivative dense) (interval : Rat.Interval.Bounds)
    (values derivatives : Purelib.Polynomial.Bounds.Horner)
    (valuesOriginal : values = Lipschitz.denseHornerSqBounds dense interval)
    (derivativesOriginal : derivatives = Lipschitz.denseHornerSqBounds derivative interval)
    (first second : Rational) (firstInside : interval.Contains first) (secondInside : interval.Contains second) :
    (polynomialKernel polynomial (Gaussian.Cast.Path.ofCoordinate first)
      (Gaussian.Cast.Path.ofCoordinate second)).normSq ≤ max values.slope derivatives.value := by
  have evalOriginal (time : Rational) : GaussianEvaluation.eval polynomial (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨dense.eval time, 0⟩ : Canonical) := by
    rewrite [denseOriginal, Dense.eval]
    exact GaussianEvaluation.eval_scalar time polynomial
  have derivativeOriginalAt (time : Rational) :
      GaussianEvaluation.eval (Derivative.derivative polynomial) (Gaussian.Cast.Path.ofCoordinate time) =
        (⟨derivative.eval time, 0⟩ : Canonical) := by
    rewrite [derivativeOriginal, denseOriginal, Dense.derivative_eval]
    exact GaussianEvaluation.eval_scalar time (Derivative.derivative polynomial)
  by_cases same : first = second
  · cases same
    rewrite [polynomialKernel_diagonal, derivativeOriginalAt]
    have bound := Lipschitz.eval_sq_le derivative interval firstInside
    have valueOriginal : derivatives.value = Lipschitz.denseEvalSqBound derivative interval := by
      rewrite [derivativesOriginal]
      rfl
    have realNorm : (⟨derivative.eval first, 0⟩ : Canonical).normSq = (derivative.eval first) ^ 2 := by
      dsimp only [Canonical.normSq]
      ring1
    rewrite [realNorm]
    rewrite [← valueOriginal] at bound
    exact bound.trans (Fraction.Order.Basic.le_max_right _ _)
  · have differenceNonzero : first - second ≠ 0 := by
      intro zero
      apply same
      calc
        first = (first - second) + second := by ring1
        _ = 0 + second := congrArg (fun value : Rational => value + second) zero
        _ = second := Fraction.Field.zero_add second
    have distancePositive : 0 < (first - second) ^ 2 :=
      Fraction.Order.Arithmetic.exact_rational_sq_pos differenceNonzero
    have factor := congrArg Canonical.normSq (eval_sub_factor polynomial
      (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second))
    rewrite [evalOriginal first, evalOriginal second, Canonical.normSq_mul] at factor
    have factorScalar : (dense.eval first - dense.eval second) ^ 2 =
        (first - second) ^ 2 * (polynomialKernel polynomial (Gaussian.Cast.Path.ofCoordinate first)
          (Gaussian.Cast.Path.ofCoordinate second)).normSq := by
      convert factor using 1 <;> dsimp only [Canonical.normSq, Gaussian.Cast.Path.ofCoordinate,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> ring1
    have lipschitz := Lipschitz.eval_sub_sq_le dense interval firstInside secondInside
    have slopeOriginal : values.slope = Lipschitz.denseEvalSqLipschitzBound dense interval := by
      rewrite [valuesOriginal]
      rfl
    rewrite [← slopeOriginal] at lipschitz
    have productBound : (polynomialKernel polynomial (Gaussian.Cast.Path.ofCoordinate first)
        (Gaussian.Cast.Path.ofCoordinate second)).normSq * (first - second) ^ 2 ≤
        values.slope * (first - second) ^ 2 := by
      calc
        _ = (first - second) ^ 2 * (polynomialKernel polynomial (Gaussian.Cast.Path.ofCoordinate first)
          (Gaussian.Cast.Path.ofCoordinate second)).normSq := Fraction.Field.mul_comm _ _
        _ = (dense.eval first - dense.eval second) ^ 2 := factorScalar.symm
        _ ≤ _ := lipschitz
    exact (Fraction.Order.Arithmetic.le_of_mul_le_mul_right_direct productBound distancePositive).trans
      (Fraction.Order.Basic.le_max_left _ _)

end Purelib.Polynomial.Ascending.Rational.Secant

end
