module

public import Purelib.Geometry.Plane.RationalForm
public import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
public import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Polynomial.Multivariate.Rational.Integral.Bounds
import Purelib.Polynomial.Ascending.Rational.Integral.Bounds
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Rational Green soundness from retained coefficient models

The original rational form, positive-denominator scalar banks and actual
reciprocal coefficient models supply the value and formal-partial error
bounds. Exact polynomial Green and finite interval moments compare any
actual curl model with four independent boundary polynomials. A finite
gap-selected geometric depth removes only the auxiliary model remainder.
No Stokes value, period, source balance or completed integral is assumed.
-/

public section

namespace Purelib.Geometry.Plane.RationalForm.Green

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Data.Rat.Geometric.QuarterRadius

/-- Four actual scalar discrepancies retain their original order under the finite squared-sum bound. -/
private theorem four_sq_le (a b c d : Rational) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have first := Bounds.Square.add_sq_le_two a b
  have last := Bounds.Square.add_sq_le_two c d
  have sum := Bounds.Square.add_sq_le_two (a + b) (c + d)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct first last) (by decide : (0 : Rational) ≤ 2)
  exact (show (a + b + c + d) ^ 2 = ((a + b) + (c + d)) ^ 2 by ring1).trans_le
    (sum.trans (paid.trans_eq (by ring1)))

/-- Actual coefficient residuals compare the same two original polynomial interval integrals. -/
private theorem side_error_le (coefficient : Rational → Rational) (model target : CoefficientPolynomial)
    (start finish modelError targetError : Rational) (ordered : start ≤ finish)
    (modelBound : ∀ time, start ≤ time → time ≤ finish →
      (coefficient time - Evaluation.scalarEval time model) ^ 2 ≤ modelError)
    (targetBound : ∀ time, start ≤ time → time ≤ finish →
      (coefficient time - Evaluation.scalarEval time target) ^ 2 ≤ targetError) :
    ((Integral.definiteIntegral model ⟨start, 0⟩ ⟨finish, 0⟩).re -
      (Integral.definiteIntegral target ⟨start, 0⟩ ⟨finish, 0⟩).re) ^ 2 ≤
        4 * (modelError + targetError) * (finish - start) ^ 2 := by
  have estimate := Integral.difference_definiteIntegral_sq_le model target start finish ordered
    (2 * (modelError + targetError)) (by
      intro time lower upper
      have sum := Bounds.Square.add_sq_le_two
        (coefficient time - Evaluation.scalarEval time target)
        (-(coefficient time - Evaluation.scalarEval time model))
      have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (targetBound time lower upper)
          ((show (-(coefficient time - Evaluation.scalarEval time model)) ^ 2 =
            (coefficient time - Evaluation.scalarEval time model) ^ 2 by ring1).trans_le
              (modelBound time lower upper))) (by decide : (0 : Rational) ≤ 2)
      exact (show (Evaluation.scalarEval time model - Evaluation.scalarEval time target) ^ 2 =
        ((coefficient time - Evaluation.scalarEval time target) +
          -(coefficient time - Evaluation.scalarEval time model)) ^ 2 by ring1).trans_le
            (sum.trans (paid.trans_eq (by ring1))))
  exact estimate.trans_eq (by ring1)

/-- Genuine rational coefficient models derive a curl-versus-four-boundary polynomial estimate on the original box.

Both rational coefficients, their saved formal partials, the positive-floor
scalar banks, reciprocal models and original polynomial boundary caches
remain inputs. The target polynomials follow bottom, right, descending top
and descending left. Only their true coefficient residuals and the true
curl residual are supplied. The final bound contains no reciprocal-model
remainder and assumes no Stokes, period, source or Euler relation.
-/
theorem polynomial_error_le
    (box : Box) (forms partials : VectorData (RationalFunction 2) 2)
    (firstPartial : partials.get 0 = (forms.get 0).derivative 1)
    (lastPartial : partials.get 1 = (forms.get 1).derivative 0)
    (data : VectorData (VectorData Rational 5) 2)
    (firstBounds : Reciprocal.CoefficientBounds box (forms.get 0) 1 (data.get 0))
    (lastBounds : Reciprocal.CoefficientBounds box (forms.get 1) 0 (data.get 1))
    (parameters numerators : VectorData (Sparse Rational 2) 2)
    (parameterOriginal : ∀ direction, parameters.get direction =
      Reciprocal.parameter (forms.get direction) ((data.get direction).get 1))
    (numeratorOriginal : ∀ direction, numerators.get direction =
      Reciprocal.scaledNumerator (forms.get direction) ((data.get direction).get 1))
    (horizontal vertical : Nat → Sparse Rational 2)
    (firstModel : Reciprocal.ModelReadback (forms.get 0) (data.get 0) (parameters.get 0) (parameterOriginal 0)
      (numerators.get 0) (numeratorOriginal 0) horizontal)
    (lastModel : Reciprocal.ModelReadback (forms.get 1) (data.get 1) (parameters.get 1) (parameterOriginal 1)
      (numerators.get 1) (numeratorOriginal 1) vertical)
    (boundaries : ∀ stage, PolynomialBoundary box (horizontal stage) (vertical stage))
    (polynomial : Sparse Rational 2) (targets : VectorData CoefficientPolynomial 4)
    (curlError : Rational) (errors : VectorData Rational 4)
    (curlResidual : ∀ x y, box.xLower ≤ x → x ≤ box.xUpper → box.yLower ≤ y → y ≤ box.yUpper →
      ((partials.get 1).eval (Point.environment ⟨x, y⟩) -
        (partials.get 0).eval (Point.environment ⟨x, y⟩) - polynomial.eval (Point.environment ⟨x, y⟩)) ^ 2 ≤ curlError)
    (bottomResidual : ∀ x, box.xLower ≤ x → x ≤ box.xUpper →
      ((forms.get 0).eval (Point.environment ⟨x, box.yLower⟩) -
        Evaluation.scalarEval x (targets.get 0)) ^ 2 ≤ errors.get 0)
    (rightResidual : ∀ y, box.yLower ≤ y → y ≤ box.yUpper →
      ((forms.get 1).eval (Point.environment ⟨box.xUpper, y⟩) -
        Evaluation.scalarEval y (targets.get 1)) ^ 2 ≤ errors.get 1)
    (topResidual : ∀ x, box.xLower ≤ x → x ≤ box.xUpper →
      ((forms.get 0).eval (Point.environment ⟨x, box.yUpper⟩) -
        Evaluation.scalarEval x (targets.get 2)) ^ 2 ≤ errors.get 2)
    (leftResidual : ∀ y, box.yLower ≤ y → y ≤ box.yUpper →
      ((forms.get 1).eval (Point.environment ⟨box.xLower, y⟩) -
        Evaluation.scalarEval y (targets.get 3)) ^ 2 ≤ errors.get 3) :
    (Sparse.rectangleIntegral box polynomial -
      (Integral.definiteIntegral (targets.get 0) ⟨box.xLower, 0⟩ ⟨box.xUpper, 0⟩ +
        Integral.definiteIntegral (targets.get 1) ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩ +
        Integral.definiteIntegral (targets.get 2) ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩ +
        Integral.definiteIntegral (targets.get 3) ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩).re) ^ 2 ≤
      16 * curlError * ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) ^ 2 +
        32 * (errors.get 0 * (box.xUpper - box.xLower) ^ 2 +
          errors.get 1 * (box.yUpper - box.yLower) ^ 2 +
          errors.get 2 * (box.xUpper - box.xLower) ^ 2 +
          errors.get 3 * (box.yUpper - box.yLower) ^ 2) := by
  let width := box.xUpper - box.xLower
  let height := box.yUpper - box.yLower
  let area := width * height
  let target :=
    Integral.definiteIntegral (targets.get 0) ⟨box.xLower, 0⟩ ⟨box.xUpper, 0⟩ +
      Integral.definiteIntegral (targets.get 1) ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩ +
      Integral.definiteIntegral (targets.get 2) ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩ +
      Integral.definiteIntegral (targets.get 3) ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩
  let sideBudget := errors.get 0 * width ^ 2 + errors.get 1 * height ^ 2 +
    errors.get 2 * width ^ 2 + errors.get 3 * height ^ 2
  let firstScale := Reciprocal.partialScale (data.get 0)
  let lastScale := Reciprocal.partialScale (data.get 1)
  let curlScale := 2 * (firstScale + lastScale)
  let horizontalScale := Reciprocal.valueScale (data.get 0)
  let verticalScale := Reciprocal.valueScale (data.get 1)
  let remainder := 16 * curlScale * area ^ 2 +
    64 * (horizontalScale * width ^ 2 + verticalScale * height ^ 2)
  have addNonnegative {a b : Rational} (first : 0 ≤ a) (last : 0 ≤ b) : 0 ≤ a + b :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct first last)
  have curlNonnegative : 0 ≤ curlScale := Arithmetic.mul_nonneg_direct (by decide)
    (addNonnegative (Reciprocal.partialScale_nonnegative firstBounds)
      (Reciprocal.partialScale_nonnegative lastBounds))
  have remainderNonnegative : 0 ≤ remainder := addNonnegative
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) curlNonnegative)
      (Arithmetic.sq_nonneg_direct area))
    (Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (by decide))
      (addNonnegative
        (Arithmetic.mul_nonneg_direct (Reciprocal.valueScale_nonnegative firstBounds)
          (Arithmetic.sq_nonneg_direct width))
        (Arithmetic.mul_nonneg_direct (Reciprocal.valueScale_nonnegative lastBounds)
          (Arithmetic.sq_nonneg_direct height))))
  apply le_of_le_add_quarterRadius _ _ remainder remainderNonnegative
  intro stage
  let modelCurl := Sparse.sub (Sparse.derivative 0 (vertical stage)) (Sparse.derivative 1 (horizontal stage))
  have curlBound (x y : Rational) (xLower : box.xLower ≤ x) (xUpper : x ≤ box.xUpper)
      (yLower : box.yLower ≤ y) (yUpper : y ≤ box.yUpper) :
      (polynomial.eval (Point.environment ⟨x, y⟩) - modelCurl.eval (Point.environment ⟨x, y⟩)) ^ 2 ≤
        2 * (curlError + quarterRadius curlScale stage) := by
    have inside : box.Contains (⟨x, y⟩ : Canonical) := ⟨xLower, xUpper, yLower, yUpper⟩
    have first := Reciprocal.box_partial_error_le firstBounds firstModel (partials.get 0) firstPartial
      stage ⟨x, y⟩ inside
    have last := Reciprocal.box_partial_error_le lastBounds lastModel (partials.get 1) lastPartial
      stage ⟨x, y⟩ inside
    let source := (partials.get 1).eval (Point.environment ⟨x, y⟩) -
      (partials.get 0).eval (Point.environment ⟨x, y⟩)
    have partialsBound : (source - modelCurl.eval (Point.environment ⟨x, y⟩)) ^ 2 ≤
        quarterRadius curlScale stage := by
      have sum := Bounds.Square.add_sq_le_two
        ((partials.get 1).eval (Point.environment ⟨x, y⟩) -
          (Sparse.derivative 0 (vertical stage)).eval (Point.environment ⟨x, y⟩))
        (-((partials.get 0).eval (Point.environment ⟨x, y⟩) -
          (Sparse.derivative 1 (horizontal stage)).eval (Point.environment ⟨x, y⟩)))
      have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct last
          ((show (-((partials.get 0).eval (Point.environment ⟨x, y⟩) -
              (Sparse.derivative 1 (horizontal stage)).eval (Point.environment ⟨x, y⟩))) ^ 2 =
            ((partials.get 0).eval (Point.environment ⟨x, y⟩) -
              (Sparse.derivative 1 (horizontal stage)).eval (Point.environment ⟨x, y⟩)) ^ 2 by ring1).trans_le first))
        (by decide : (0 : Rational) ≤ 2)
      have identity : source - modelCurl.eval (Point.environment ⟨x, y⟩) =
          ((partials.get 1).eval (Point.environment ⟨x, y⟩) -
            (Sparse.derivative 0 (vertical stage)).eval (Point.environment ⟨x, y⟩)) +
          -((partials.get 0).eval (Point.environment ⟨x, y⟩) -
            (Sparse.derivative 1 (horizontal stage)).eval (Point.environment ⟨x, y⟩)) := by
        dsimp only [source, modelCurl]
        rewrite [Sparse.eval_sub]
        ring1
      rewrite [identity]
      apply (sum.trans paid).trans_eq
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      have collect (a b rate : Rational) : 2 * (b * rate + a * rate) = (2 * (a + b)) * rate := by ring1
      exact collect firstScale lastScale _
    have pair := Bounds.Square.add_sq_le_two
      (source - modelCurl.eval (Point.environment ⟨x, y⟩)) (-(source - polynomial.eval (Point.environment ⟨x, y⟩)))
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct partialsBound
        ((show (-(source - polynomial.eval (Point.environment ⟨x, y⟩))) ^ 2 =
          (source - polynomial.eval (Point.environment ⟨x, y⟩)) ^ 2 by ring1).trans_le
          (curlResidual x y xLower xUpper yLower yUpper))) (by decide : (0 : Rational) ≤ 2)
    exact (show (polynomial.eval (Point.environment ⟨x, y⟩) - modelCurl.eval (Point.environment ⟨x, y⟩)) ^ 2 =
      ((source - modelCurl.eval (Point.environment ⟨x, y⟩)) +
        -(source - polynomial.eval (Point.environment ⟨x, y⟩))) ^ 2 by ring1).trans_le
      (pair.trans (paid.trans_eq (by ring1)))
  have interior := Sparse.rectangleIntegral_sq_le_four box (Sparse.sub polynomial modelCurl)
    (2 * (curlError + quarterRadius curlScale stage)) (by
      intro x y xLower xUpper yLower yUpper
      rewrite [Sparse.eval_sub]
      exact curlBound x y xLower xUpper yLower yUpper)
  rewrite [Sparse.rectangleIntegral_sub] at interior
  have moment : (Sparse.rectangleIntegral box polynomial - (boundaries stage).integral.re) ^ 2 ≤
      8 * (curlError + quarterRadius curlScale stage) * area ^ 2 := by
    rewrite [(boundaries stage).green]
    exact interior.trans_eq (by ring1)
  have firstValue (x y : Rational) (xLower : box.xLower ≤ x) (xUpper : x ≤ box.xUpper)
      (yLower : box.yLower ≤ y) (yUpper : y ≤ box.yUpper) :
      ((forms.get 0).eval (Point.environment ⟨x, y⟩) -
        (horizontal stage).eval (Point.environment ⟨x, y⟩)) ^ 2 ≤ quarterRadius horizontalScale stage :=
    Reciprocal.box_value_error_le firstBounds firstModel stage ⟨x, y⟩ ⟨xLower, xUpper, yLower, yUpper⟩
  have lastValue (x y : Rational) (xLower : box.xLower ≤ x) (xUpper : x ≤ box.xUpper)
      (yLower : box.yLower ≤ y) (yUpper : y ≤ box.yUpper) :
      ((forms.get 1).eval (Point.environment ⟨x, y⟩) -
        (vertical stage).eval (Point.environment ⟨x, y⟩)) ^ 2 ≤ quarterRadius verticalScale stage :=
    Reciprocal.box_value_error_le lastBounds lastModel stage ⟨x, y⟩ ⟨xLower, xUpper, yLower, yUpper⟩
  have bottom := side_error_le
    (fun x => (forms.get 0).eval (Point.environment ⟨x, box.yLower⟩))
    (boundaries stage).bottom (targets.get 0) box.xLower box.xUpper
    (quarterRadius horizontalScale stage) (errors.get 0) box.x_valid (by
      intro x lower upper
      have reading := congrArg Canonical.re ((boundaries stage).bottom_eval x)
      change (GaussianEvaluation.eval (boundaries stage).bottom
        (Purelib.Data.Gaussian.RationalEmbedding.ComplexLog.scalar x)).re = _ at reading
      rewrite [GaussianEvaluation.eval_scalar] at reading
      change Evaluation.scalarEval x (boundaries stage).bottom = _ at reading
      rewrite [reading]
      exact firstValue x box.yLower lower upper (Fraction.Order.Basic.le_refl _) box.y_valid)
    bottomResidual
  have right := side_error_le
    (fun y => (forms.get 1).eval (Point.environment ⟨box.xUpper, y⟩))
    (boundaries stage).right (targets.get 1) box.yLower box.yUpper
    (quarterRadius verticalScale stage) (errors.get 1) box.y_valid (by
      intro y lower upper
      have reading := congrArg Canonical.re ((boundaries stage).right_eval y)
      change (GaussianEvaluation.eval (boundaries stage).right
        (Purelib.Data.Gaussian.RationalEmbedding.ComplexLog.scalar y)).re = _ at reading
      rewrite [GaussianEvaluation.eval_scalar] at reading
      change Evaluation.scalarEval y (boundaries stage).right = _ at reading
      rewrite [reading]
      exact lastValue box.xUpper y box.x_valid (Fraction.Order.Basic.le_refl _) lower upper)
    rightResidual
  have top := side_error_le
    (fun x => (forms.get 0).eval (Point.environment ⟨x, box.yUpper⟩))
    (boundaries stage).top (targets.get 2) box.xLower box.xUpper
    (quarterRadius horizontalScale stage) (errors.get 2) box.x_valid (by
      intro x lower upper
      have reading := congrArg Canonical.re ((boundaries stage).top_eval x)
      change (GaussianEvaluation.eval (boundaries stage).top
        (Purelib.Data.Gaussian.RationalEmbedding.ComplexLog.scalar x)).re = _ at reading
      rewrite [GaussianEvaluation.eval_scalar] at reading
      change Evaluation.scalarEval x (boundaries stage).top = _ at reading
      rewrite [reading]
      exact firstValue x box.yUpper lower upper box.y_valid (Fraction.Order.Basic.le_refl _))
    topResidual
  have left := side_error_le
    (fun y => (forms.get 1).eval (Point.environment ⟨box.xLower, y⟩))
    (boundaries stage).left (targets.get 3) box.yLower box.yUpper
    (quarterRadius verticalScale stage) (errors.get 3) box.y_valid (by
      intro y lower upper
      have reading := congrArg Canonical.re ((boundaries stage).left_eval y)
      change (GaussianEvaluation.eval (boundaries stage).left
        (Purelib.Data.Gaussian.RationalEmbedding.ComplexLog.scalar y)).re = _ at reading
      rewrite [GaussianEvaluation.eval_scalar] at reading
      change Evaluation.scalarEval y (boundaries stage).left = _ at reading
      rewrite [reading]
      exact lastValue box.xLower y (Fraction.Order.Basic.le_refl _) box.x_valid lower upper)
    leftResidual
  have boundary : ((boundaries stage).integral.re - target.re) ^ 2 ≤
      16 * ((quarterRadius horizontalScale stage + errors.get 0) * width ^ 2 +
        (quarterRadius verticalScale stage + errors.get 1) * height ^ 2 +
        (quarterRadius horizontalScale stage + errors.get 2) * width ^ 2 +
        (quarterRadius verticalScale stage + errors.get 3) * height ^ 2) := by
    rewrite [Integral.definiteIntegral_reverse (boundaries stage).top ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩,
      Integral.definiteIntegral_reverse (targets.get 2) ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩] at top
    rewrite [Integral.definiteIntegral_reverse (boundaries stage).left ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩,
      Integral.definiteIntegral_reverse (targets.get 3) ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩] at left
    let d0 := (Integral.definiteIntegral (boundaries stage).bottom ⟨box.xLower, 0⟩ ⟨box.xUpper, 0⟩).re -
      (Integral.definiteIntegral (targets.get 0) ⟨box.xLower, 0⟩ ⟨box.xUpper, 0⟩).re
    let d1 := (Integral.definiteIntegral (boundaries stage).right ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩).re -
      (Integral.definiteIntegral (targets.get 1) ⟨box.yLower, 0⟩ ⟨box.yUpper, 0⟩).re
    let d2 := (Integral.definiteIntegral (boundaries stage).top ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩).re -
      (Integral.definiteIntegral (targets.get 2) ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩).re
    let d3 := (Integral.definiteIntegral (boundaries stage).left ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩).re -
      (Integral.definiteIntegral (targets.get 3) ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩).re
    have topBound : d2 ^ 2 ≤ 4 * (quarterRadius horizontalScale stage + errors.get 2) * width ^ 2 := by
      apply (show d2 ^ 2 = ((-(Integral.definiteIntegral (boundaries stage).top
          ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩)).re -
        (-(Integral.definiteIntegral (targets.get 2) ⟨box.xUpper, 0⟩ ⟨box.xLower, 0⟩)).re) ^ 2 by
          dsimp only [d2, Purelib.Data.Gaussian.Basic.neg_re]; ring1).trans_le
      exact top
    have leftBound : d3 ^ 2 ≤ 4 * (quarterRadius verticalScale stage + errors.get 3) * height ^ 2 := by
      apply (show d3 ^ 2 = ((-(Integral.definiteIntegral (boundaries stage).left
          ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩)).re -
        (-(Integral.definiteIntegral (targets.get 3) ⟨box.yUpper, 0⟩ ⟨box.yLower, 0⟩)).re) ^ 2 by
          dsimp only [d3, Purelib.Data.Gaussian.Basic.neg_re]; ring1).trans_le
      exact left
    have combined := (four_sq_le d0 d1 d2 d3).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct bottom right) topBound) leftBound) (by decide : (0 : Rational) ≤ 4))
    have identity : (boundaries stage).integral.re - target.re = d0 + d1 + d2 + d3 := by
      dsimp only [PolynomialBoundary.integral, target, d0, d1, d2, d3,
        Purelib.Data.Gaussian.Basic.add_re]
      ring1
    rewrite [identity]
    exact combined.trans_eq (by ring1)
  have pair := Bounds.Square.add_sq_le_two
    (Sparse.rectangleIntegral box polynomial - (boundaries stage).integral.re)
    ((boundaries stage).integral.re - target.re)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct moment boundary) (by decide : (0 : Rational) ≤ 2)
  have collect (curl first last rate : Rational) :
      2 * (8 * (curlError + curl * rate) * area ^ 2 +
        16 * ((first * rate + errors.get 0) * width ^ 2 +
          (last * rate + errors.get 1) * height ^ 2 +
          (first * rate + errors.get 2) * width ^ 2 +
          (last * rate + errors.get 3) * height ^ 2)) =
      16 * curlError * area ^ 2 + 32 * sideBudget +
        (16 * curl * area ^ 2 + 64 * (first * width ^ 2 + last * height ^ 2)) * rate := by
    dsimp only [sideBudget]
    ring1
  have modelEstimate := (show (Sparse.rectangleIntegral box polynomial - target.re) ^ 2 =
      ((Sparse.rectangleIntegral box polynomial - (boundaries stage).integral.re) +
        ((boundaries stage).integral.re - target.re)) ^ 2 by ring1).trans_le (pair.trans paid)
  rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow] at modelEstimate
  exact modelEstimate.trans_eq ((collect curlScale horizontalScale verticalScale _).trans (by
    rewrite [quarterRadius_eq_mul_pow]
    rfl))

end Purelib.Geometry.Plane.RationalForm.Green

end
