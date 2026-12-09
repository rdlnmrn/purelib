module

public import Purelib.Polynomial.Multivariate.Rational.Integral.Iteration
import Purelib.Polynomial.Ascending.Rational.Integral.Bounds
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Whole-box bounds for the original rectangle moments

The actual first-coordinate integral table is integrated in the original
second coordinate. Each original coefficient integral receives its own
whole-interval estimate. Their product pays the same original box area
squared, with no supplied rectangle-integral estimate.
-/

public section

namespace Purelib.Polynomial.Multivariate.Sparse

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Ascending.Rational

/-- A bound at every original box coordinate controls the actual rectangle moment with the same squared area. -/
theorem rectangleIntegral_sq_le (box : Box) (polynomial : Sparse Rational 2) (bound : Rational)
    (uniform : ∀ abscissa ordinate : Rational,
      box.xLower ≤ abscissa → abscissa ≤ box.xUpper → box.yLower ≤ ordinate → ordinate ≤ box.yUpper →
      (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate)) ^ 2 ≤ bound) :
    (rectangleIntegral box polynomial) ^ 2 ≤
      bound * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 := by
  have estimate := Integral.definiteIntegral_sq_le
    (integrateHorizontal box.xLower box.xUpper polynomial) box.yLower box.yUpper
    ((box.xUpper - box.xLower) ^ 2 * bound) box.y_valid (by
      intro ordinate lower upper
      have horizontalReading := integrateHorizontal_eval_integral box.xLower box.xUpper ordinate polynomial
      change GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar ordinate) = _ at horizontalReading
      rw [GaussianEvaluation.eval_scalar ordinate] at horizontalReading
      have reading := congrArg Canonical.re horizontalReading
      change Evaluation.scalarEval ordinate (integrateHorizontal box.xLower box.xUpper polynomial) =
        (Integral.definiteIntegral (horizontal ordinate polynomial) ⟨box.xLower, 0⟩ ⟨box.xUpper, 0⟩).re at reading
      rw [reading]
      apply Integral.definiteIntegral_sq_le _ _ _ bound box.x_valid
      intro abscissa left right
      have gaussianReading := horizontal_eval ordinate abscissa polynomial
      change GaussianEvaluation.eval _ (Gaussian.RationalEmbedding.ComplexLog.scalar abscissa) = _ at gaussianReading
      rw [GaussianEvaluation.eval_scalar abscissa] at gaussianReading
      have atPoint := congrArg Canonical.re gaussianReading
      change Evaluation.scalarEval abscissa (horizontal ordinate polynomial) =
        polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate) at atPoint
      rw [atPoint]
      exact uniform abscissa ordinate left right lower upper)
  rw [integrateHorizontal_integral] at estimate
  exact estimate.trans_eq (by ring1)

/-- A squared moment bound also pays four times the same allowance. -/
private theorem square_le_four_mul {moment bound area : Rational} (paid : moment ^ 2 ≤ bound * area ^ 2) :
    moment ^ 2 ≤ 4 * bound * area ^ 2 := by
  have nonnegative := (Arithmetic.sq_nonneg_direct moment).trans paid
  have relaxed := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 4) nonnegative
  calc
    moment ^ 2 ≤ bound * area ^ 2 := paid
    _ = 1 * (bound * area ^ 2) := by ring1
    _ ≤ 4 * (bound * area ^ 2) := relaxed
    _ = _ := by ring1

/-- Fourfold allowance for clients whose enclosing estimates use that normalization. -/
theorem rectangleIntegral_sq_le_four (box : Box) (polynomial : Sparse Rational 2) (bound : Rational)
    (uniform : ∀ abscissa ordinate : Rational,
      box.xLower ≤ abscissa → abscissa ≤ box.xUpper → box.yLower ≤ ordinate → ordinate ≤ box.yUpper →
      (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate)) ^ 2 ≤ bound) :
    (rectangleIntegral box polynomial) ^ 2 ≤
      4 * bound * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 :=
  square_le_four_mul (rectangleIntegral_sq_le box polynomial bound uniform)

/-- A pointwise square bound on the difference of two tables controls the difference of their rectangle moments. -/
theorem rectangleIntegral_sub_sq_le (box : Box) (first last : Sparse Rational 2) (bound : Rational)
    (uniform : ∀ abscissa ordinate : Rational,
      box.xLower ≤ abscissa → abscissa ≤ box.xUpper → box.yLower ≤ ordinate → ordinate ≤ box.yUpper →
      (first.eval (fun index => if index.val = 0 then abscissa else ordinate) -
        last.eval (fun index => if index.val = 0 then abscissa else ordinate)) ^ 2 ≤ bound) :
    (rectangleIntegral box first - rectangleIntegral box last) ^ 2 ≤
      bound * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 := by
  have estimate := rectangleIntegral_sq_le box (sub first last) bound (by
    intro abscissa ordinate left right lower upper
    rw [eval_sub]
    exact uniform abscissa ordinate left right lower upper)
  rwa [rectangleIntegral_sub] at estimate

/-- Equal readings throughout the original closed box give equal rectangle moments.

Apply the finite moment estimate to the difference of the supplied tables
at error zero. The result also covers boxes with a collapsed coordinate.
-/
theorem rectangleIntegral_eq_of_eval_eq (box : Box) (first last : Sparse Rational 2)
    (same : ∀ abscissa ordinate : Rational,
      box.xLower ≤ abscissa → abscissa ≤ box.xUpper → box.yLower ≤ ordinate → ordinate ≤ box.yUpper →
      first.eval (fun index => if index.val = 0 then abscissa else ordinate) =
        last.eval (fun index => if index.val = 0 then abscissa else ordinate)) :
    rectangleIntegral box first = rectangleIntegral box last := by
  have paid := rectangleIntegral_sub_sq_le box first last 0 (by
    intro abscissa ordinate left right lower upper
    rewrite [same abscissa ordinate left right lower upper]
    exact (show (_ - _) ^ 2 = (0 : Rational) by ring1).trans_le (Basic.le_refl 0))
  have nonpositive : (rectangleIntegral box first - rectangleIntegral box last) ^ 2 ≤ 0 :=
    paid.trans_eq (by ring1)
  have zero := (Arithmetic.sq_eq_zero_direct
    (rectangleIntegral box first - rectangleIntegral box last)).mp
    (Basic.le_antisymm _ _ nonpositive (Arithmetic.sq_nonneg_direct _))
  calc
    _ = (rectangleIntegral box first - rectangleIntegral box last) + rectangleIntegral box last := by ring1
    _ = _ := by rewrite [zero, Data.Rat.Fraction.zero_add]; rfl

/-- A genuine whole-cell discrepancy from a saved scalar bounds the actual signed rectangle moment.

The constant moment is evaluated by the original coefficient integral.
Both the polynomial and saved scalar remain the supplied objects; no
quadrature or integral interpretation is assumed.
-/
theorem rectangleIntegral_sub_constant_sq_le (box : Box) (polynomial : Sparse Rational 2)
    (saved bound : Rational)
    (uniform : ∀ abscissa ordinate : Rational,
      box.xLower ≤ abscissa → abscissa ≤ box.xUpper → box.yLower ≤ ordinate → ordinate ≤ box.yUpper →
      (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate) - saved) ^ 2 ≤ bound) :
    (rectangleIntegral box polynomial - saved * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower))) ^ 2 ≤
      4 * bound * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 := by
  have estimate := rectangleIntegral_sub_sq_le box polynomial (constant saved) bound (by
    intro abscissa ordinate left right lower upper
    rewrite [eval_constant]
    exact uniform abscissa ordinate left right lower upper)
  rewrite [rectangleIntegral_constant] at estimate
  exact square_le_four_mul estimate

end Purelib.Polynomial.Multivariate.Sparse
