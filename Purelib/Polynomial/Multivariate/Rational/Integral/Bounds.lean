module

public import Purelib.Polynomial.Multivariate.Rational.Integral.Iteration
import Purelib.Polynomial.Ascending.Rational.Integral.Bounds
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Multivariate.Rational.Integral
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
      4 * bound * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 := by
  have estimate := Integral.normSq_definiteIntegral_le
    (integrateHorizontal box.xLower box.xUpper polynomial) box.yLower box.yUpper box.y_valid
    (2 * ((box.xUpper - box.xLower) ^ 2 * bound)) (by
      intro ordinate lower upper
      rewrite [integrateHorizontal_eval_integral]
      apply Integral.normSq_definiteIntegral_le (horizontal ordinate polynomial)
        box.xLower box.xUpper box.x_valid bound
      intro abscissa left right
      rewrite [horizontal_eval]
      change (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate)) *
        (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate)) +
          (0 : Rational) * 0 ≤ bound
      calc
        _ = (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate)) ^ 2 := by ring1
        _ ≤ _ := uniform abscissa ordinate left right lower upper)
  rewrite [integrateHorizontal_integral] at estimate
  change (rectangleIntegral box polynomial) * (rectangleIntegral box polynomial) + (0 : Rational) * 0 ≤
    2 * ((box.yUpper - box.yLower) ^ 2 * (2 * ((box.xUpper - box.xLower) ^ 2 * bound))) at estimate
  calc
    _ = (rectangleIntegral box polynomial) * (rectangleIntegral box polynomial) + (0 : Rational) * 0 := by ring1
    _ ≤ _ := estimate
    _ = _ := by ring1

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
  have paid := rectangleIntegral_sq_le box (sub first last) 0 (by
    intro abscissa ordinate left right lower upper
    rewrite [eval_sub, same abscissa ordinate left right lower upper]
    exact (show (_ - _) ^ 2 = (0 : Rational) by ring1).trans_le (Basic.le_refl 0))
  rewrite [rectangleIntegral_sub] at paid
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
  have estimate := rectangleIntegral_sq_le box (sub polynomial (constant saved)) bound (by
    intro abscissa ordinate left right lower upper
    rewrite [eval_sub, eval_constant]
    exact uniform abscissa ordinate left right lower upper)
  rewrite [rectangleIntegral_sub, rectangleIntegral_constant] at estimate
  exact estimate

end Purelib.Polynomial.Multivariate.Sparse
