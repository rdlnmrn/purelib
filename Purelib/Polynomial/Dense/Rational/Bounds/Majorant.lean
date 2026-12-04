module

import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Rational.Bounds.Horner
import Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor
import Purelib.Polynomial.Dense.Rational.Bounds.Horner.Pair
public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Polynomial.Dense.Rational.Bounds.Taylor
public import Purelib.Polynomial.Ascending.Rational.Majorant

namespace Purelib.Polynomial.Dense.Rational.Bounds

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds.Square (twice_le_twice twice_nonneg)
open Purelib.Polynomial
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Ascending.Rational (CoefficientMajorant)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Taylor (HornerTaylorNormBounds)
open Purelib.Data.Gaussian.Cast.CoordinateTaylor (ofCoordinate)
open Purelib.Geometry.Rational.Box.Interval (intervalBox)

/-- Run the original Gaussian Taylor bound step for one real-axis coefficient. -/
private abbrev scalarStep (radius : Rational) (previous : HornerTaylorNormBounds) (coefficient : Rational) :
    HornerTaylorNormBounds :=
  previous.step radius (ofCoordinate coefficient)

/-- Read the same squared-value formula of the original Taylor step on the real axis. -/
private theorem step_value (radius : Rational) (previous : HornerTaylorNormBounds) (coefficient : Rational) :
    (scalarStep radius previous coefficient).value = 2 * (previous.value * radius + coefficient ^ 2) := by
  change 2 * (previous.value * radius + Data.Gaussian.Norm.Basic.normSq
    (ofCoordinate coefficient)) = _
  rewrite [Data.Gaussian.Norm.Basic.normSq_eq_canonical, Data.Gaussian.Cast.ofCoordinate_normSq]
  rfl

/-- Two paired scalar coefficient folds retain ordered Taylor budgets.

Each fold runs the original Gaussian Taylor step on the real axis.
The squared coefficient and nonnegative radius comparisons are enough
for all three retained component comparisons.
-/
private theorem fold_le {actual upper : List Rational} (paid : CoefficientMajorant actual upper)
    {radius outer : Rational} (radiusNonnegative : 0 ≤ radius) (radiusLe : radius ≤ outer)
    {first last : HornerTaylorNormBounds}
    (valueNonnegative : 0 ≤ first.value) (slopeNonnegative : 0 ≤ first.slope)
    (remainderNonnegative : 0 ≤ first.remainder)
    (valueLe : first.value ≤ last.value) (slopeLe : first.slope ≤ last.slope)
    (remainderLe : first.remainder ≤ last.remainder) :
    let lower := actual.foldl (scalarStep radius) first
    let upper := upper.foldl (scalarStep outer) last
    lower.value ≤ upper.value ∧ lower.slope ≤ upper.slope ∧ lower.remainder ≤ upper.remainder := by
  induction paid generalizing first last with
  | nil => exact ⟨valueLe, slopeLe, remainderLe⟩
  | cons comparison remainder previous =>
      rename_i coefficient ceiling actualTail upperTail
      have coefficientNonnegative := Arithmetic.abs_nonneg_direct coefficient
      have coefficientSq := Arithmetic.pow_le_pow_direct coefficientNonnegative comparison 2
      rewrite [Rat.Bounds.Abs.abs_sq_direct] at coefficientSq
      rewrite [List.foldl_cons, List.foldl_cons]
      apply previous
      · rewrite [step_value]
        exact twice_nonneg (add_nonneg (Arithmetic.mul_nonneg_direct valueNonnegative radiusNonnegative)
          (Arithmetic.sq_nonneg_direct coefficient))
      · exact twice_nonneg (add_nonneg (Arithmetic.mul_nonneg_direct slopeNonnegative radiusNonnegative)
          valueNonnegative)
      · exact twice_nonneg (add_nonneg slopeNonnegative
          (Arithmetic.mul_nonneg_direct radiusNonnegative remainderNonnegative))
      · rewrite [step_value, step_value]
        exact twice_le_twice (Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_direct valueLe radiusLe radiusNonnegative (valueNonnegative.trans valueLe))
          coefficientSq)
      · exact twice_le_twice (Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_direct slopeLe radiusLe radiusNonnegative (slopeNonnegative.trans slopeLe))
          valueLe)
      · exact twice_le_twice (Arithmetic.add_le_add_direct slopeLe
          (Arithmetic.mul_le_mul_direct radiusLe remainderLe remainderNonnegative (radiusNonnegative.trans radiusLe)))

/-- The original paired rational step equals the first two components of the original scalar Taylor step. -/
private theorem fold_pair_eq (coefficients : List Rational) (radius : Rational)
    (initial : HornerTaylorNormBounds) :
    let paired := coefficients.foldl (Horner.Pair.step radius) ⟨initial.value, initial.slope⟩
    let tripled := coefficients.foldl (scalarStep radius) initial
    paired = ⟨tripled.value, tripled.slope⟩ := by
  induction coefficients generalizing initial with
  | nil => rfl
  | cons coefficient remaining previous =>
      rewrite [List.foldl_cons, List.foldl_cons]
      have step : Horner.Pair.step radius ⟨initial.value, initial.slope⟩ coefficient =
          ⟨(scalarStep radius initial coefficient).value, (scalarStep radius initial coefficient).slope⟩ := by
        change (⟨Horner.evalSqBoundStep radius initial.value coefficient,
          2 * (initial.slope * radius + initial.value)⟩ : Horner) = _
        rewrite [Horner.evalSqBoundStep_eq, step_value]
        rfl
      rewrite [step]
      exact previous _

/-- Larger coefficient magnitudes and interval radius increase both actual paired Horner bounds. -/
public theorem horner_le_of_majorant {actual upper : Basic.CoordinatePolynomial}
    (paid : CoefficientMajorant actual.coeffs upper.coeffs) {interval outer : Rat.Interval.Bounds}
    (radiusLe : interval.squareBound ≤ outer.squareBound) :
    Lipschitz.denseEvalSqBound actual interval ≤ Lipschitz.denseEvalSqBound upper outer ∧
      Lipschitz.denseEvalSqLipschitzBound actual interval ≤ Lipschitz.denseEvalSqLipschitzBound upper outer := by
  have compared := fold_le paid interval.squareBound_nonneg radiusLe
    (first := ⟨0, 0, 0⟩) (last := ⟨0, 0, 0⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold Lipschitz.denseEvalSqBound Lipschitz.denseEvalSqLipschitzBound Lipschitz.denseHornerSqBounds
  rewrite [fold_pair_eq actual.coeffs interval.squareBound ⟨0, 0, 0⟩,
    fold_pair_eq upper.coeffs outer.squareBound ⟨0, 0, 0⟩]
  exact ⟨compared.1, compared.2.1⟩

/-- Mapping the coefficients to the real axis before the fold produces the same scalar Taylor path. -/
private theorem fold_taylor_eq (coefficients : List Rational) (radius : Rational)
    (initial : HornerTaylorNormBounds) :
    (coefficients.map ofCoordinate).foldl (HornerTaylorNormBounds.step radius) initial =
      coefficients.foldl (scalarStep radius) initial := by
  induction coefficients generalizing initial with
  | nil => rfl
  | cons coefficient remaining previous => exact previous _

/-- The same original Taylor bound is monotone in the coefficient magnitudes and interval-box radius. -/
public theorem taylor_le_of_majorant {actual upper : Basic.CoordinatePolynomial}
    (paid : CoefficientMajorant actual.coeffs upper.coeffs) {interval outer : Rat.Interval.Bounds}
    (radiusLe : (intervalBox interval).normSqBound ≤ (intervalBox outer).normSqBound) :
    Taylor.taylorRemainderBound actual interval ≤ Taylor.taylorRemainderBound upper outer := by
  have compared := fold_le paid (intervalBox interval).normSqBound_nonneg radiusLe
    (first := ⟨0, 0, 0⟩) (last := ⟨0, 0, 0⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold Taylor.taylorRemainderBound Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
    Gaussian.Bounds.Box.Taylor.denseEvalTaylorRemainderBound Gaussian.Bounds.Box.Taylor.denseHornerTaylorNormBounds
    Map.Gaussian.gaussianPolynomial
  rewrite [fold_taylor_eq, fold_taylor_eq]
  exact Fraction.Order.Basic.max_le (Fraction.Order.Basic.le_max_left _ _)
    (compared.2.2.trans (Fraction.Order.Basic.le_max_right _ _))

/-- Discarding leading zero coefficients preserves both original rational Horner bounds. -/
public theorem horner_normalize (source : Basic.CoordinatePolynomial) (interval : Rat.Interval.Bounds) :
    Lipschitz.denseHornerSqBounds source.normalize interval = Lipschitz.denseHornerSqBounds source interval := by
  unfold Lipschitz.denseHornerSqBounds
  change (source.coeffs.dropWhile fun coefficient => decide (coefficient = 0)).foldl
    (Horner.Pair.step interval.squareBound) ⟨0, 0⟩ =
      source.coeffs.foldl (Horner.Pair.step interval.squareBound) ⟨0, 0⟩
  induction source.coeffs with
  | nil => rfl
  | cons coefficient remaining previous =>
      by_cases zero : coefficient = 0
      · subst coefficient
        change (remaining.dropWhile (fun coefficient => decide (coefficient = 0))).foldl
          (Horner.Pair.step interval.squareBound) ⟨0, 0⟩ =
          (0 :: remaining).foldl (Horner.Pair.step interval.squareBound) ⟨0, 0⟩
        rewrite [List.foldl_cons]
        have zeroStep : Horner.Pair.step interval.squareBound ⟨0, 0⟩ 0 = ⟨0, 0⟩ := by
          change (⟨Horner.evalSqBoundStep interval.squareBound 0 0,
            2 * (0 * interval.squareBound + 0)⟩ : Horner) = _
          rewrite [Horner.evalSqBoundStep_eq, Fraction.Field.zero_mul_direct]
          rfl
        rewrite [zeroStep]
        exact previous
      · have dropNone : (coefficient :: remaining).dropWhile
            (fun coefficient => decide (coefficient = 0)) = coefficient :: remaining := by
          change (match decide (coefficient = 0) with
            | true => remaining.dropWhile (fun coefficient => decide (coefficient = 0))
            | false => coefficient :: remaining) = coefficient :: remaining
          rewrite [decide_eq_false zero]
          rfl
        exact congrArg (fun coefficients => coefficients.foldl
          (Horner.Pair.step interval.squareBound) ⟨0, 0⟩) dropNone

end Purelib.Polynomial.Dense.Rational.Bounds
