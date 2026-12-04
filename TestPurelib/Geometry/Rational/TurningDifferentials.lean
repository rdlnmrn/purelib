module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.RationalFunctions.Curve.Canonical.Circle.Path
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reparameterization
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.RationalFunctions.Curve.Turning.Substitution
import Purelib.RationalFunctions.Curve.Substitution
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Evaluation
import Purelib.Data.Gaussian.Field
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Actual rational-circle turning differentials

The two original opposite stereographic charts retain their actual derivative
polynomials and quotient tangents. Whole-parameter identities are checked
before the axis and semicircle endpoint computations.
-/

namespace TestPurelib.Geometry.Rational.TurningDifferentials

open Purelib.Data
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Data.Rat (Interval)

/-- The original right semicircle owns its actual Gaussian polynomial pair. -/
private def right := Circle.circle 1

/-- The original left semicircle owns the opposite original Gaussian base. -/
private def left := Circle.circle (-1)

/-- Retain the original right chart's derivative polynomials once. -/
private def rightDifferential := RationalCurve.Differential.ofCurve right

/-- Retain the original left chart's derivative polynomials once. -/
private def leftDifferential := RationalCurve.Differential.ofCurve left

/-- The actual original right numerator derivative cache contains its two exact coefficients. -/
theorem original_numerator_cache : rightDifferential.numeratorDerivative.coeffs = [⟨-2, 0⟩, ⟨0, 2⟩] := by decide

/-- The actual original right denominator derivative cache contains the original linear derivative. -/
theorem original_denominator_cache : rightDifferential.denominatorDerivative.coeffs = [⟨2, 0⟩, 0] := by decide

/-- Every original right-circle parameter has the checked actual turning pullback. -/
theorem original_right_pullback (parameter : Rational) :
    Differential.eta
      (⟨(right.point parameter).re, (right.point parameter).im⟩ : Pair Rational 1)
      ⟨(rightDifferential.tangent parameter).re, (rightDifferential.tangent parameter).im⟩ =
      2 / (1 + parameter ^ 2) :=
  Circle.unit_turning_pullback rightDifferential parameter

/-- Every original opposite-circle parameter has the same checked pullback, with the actual original negative base. -/
theorem original_left_pullback (parameter : Rational) :
    Differential.eta
      (⟨(left.point parameter).re, (left.point parameter).im⟩ : Pair Rational 1)
      ⟨(leftDifferential.tangent parameter).re, (leftDifferential.tangent parameter).im⟩ =
      2 / (1 + parameter ^ 2) :=
  Circle.turning_pullback (-1) (by decide) leftDifferential parameter

/-- The actual right-circle tangent at the positive real axis points upward with magnitude two. -/
theorem original_positive_axis : rightDifferential.tangent 0 = (⟨0, 2⟩ : Canonical) := by
  apply Gaussian.Basic.ext <;> decide

/-- The actual opposite-circle tangent at the negative real axis points downward with magnitude two. -/
theorem original_negative_axis : leftDifferential.tangent 0 = (⟨0, -2⟩ : Canonical) := by
  apply Gaussian.Basic.ext <;> decide

/-- The two actual original semicircle charts meet at the original upper axis point. -/
theorem original_upper_meeting : right.point 1 = left.point (-1) ∧ right.point 1 = (⟨0, 1⟩ : Canonical) := by
  change (Circle.circle 1).point 1 = (Circle.circle (-1)).point (-1) ∧
    (Circle.circle 1).point 1 = (⟨0, 1⟩ : Canonical)
  rw [Circle.circle_point_scale (-1), Circle.unit_point_neg 1, Circle.circle_point_one 1]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- The same two original semicircle charts close at the original lower axis point. -/
theorem original_lower_meeting : left.point 1 = right.point (-1) ∧ right.point (-1) = (⟨0, -1⟩ : Canonical) := by
  change (Circle.circle (-1)).point 1 = (Circle.circle 1).point (-1) ∧
    (Circle.circle 1).point (-1) = (⟨0, -1⟩ : Canonical)
  rw [Circle.circle_point_one (-1), Circle.unit_point_neg 1, Circle.circle_point_one 1]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- The original unit circle is nonzero throughout its parameter domain, including the real-axis cut. -/
theorem original_zero_exclusion (parameter : Rational) : right.point parameter ≠ 0 :=
  Circle.unit_point_nonzero parameter

/-- Conjugating actual original position and tangent reverses the same turning differential. -/
theorem original_orientation_reversal (position tangent : Pair Rational 3) :
    Differential.eta position.conjugate tangent.conjugate = -Differential.eta position tangent :=
  Differential.conjugate position tangent

/-- A nonconstant original positive normalization preserves the actual slope-chart differential in parameter three. -/
theorem original_variable_normalization (parameter : Rational) :
    Differential.eta
      (Pair.scale (parameter ^ 2 + 1) (⟨1, parameter⟩ : Pair Rational 3))
      (Pair.scale (parameter ^ 2 + 1) ⟨0, 1⟩ + Pair.scale (2 * parameter) ⟨1, parameter⟩) =
      1 / (1 + 3 * parameter ^ 2) := by
  rewrite [Differential.scale_radial (by decide) _ _
    (by intro zero; exact (show (1 : Rational) ≠ 0 by decide) (congrArg Pair.re zero))
    _ _ (Circle.denominator_real_nonzero parameter)]
  exact Differential.slope parameter 1

/-- Retain the original ascending rational parameter polynomial before its exact Gaussian coefficient translation. -/
private def parameterPolynomial : Ascending.Rational.Basic.CoefficientPolynomial := ⟨[0, 0, 1]⟩

/-- Translate the same original parameter table with the existing coefficient embedding and reversal constructors once.
-/
private def squareMap : DensePolynomial Canonical :=
  Dense.Evaluation.toDense
    (RationalEmbedding.Basic.ofRational parameterPolynomial)

/-- Compute the two actual original circle polynomials after the same nonlinear parameter substitution once. -/
private def squared := right.precompose squareMap

/-- Cache both formal derivatives of the actual composed original curve once. -/
private def squaredDifferential := RationalCurve.Differential.ofCurve squared

/-- The retained actual polynomial parameter map reads the same original squared rational parameter. -/
private theorem square_map_value (time : Rational) :
    squareMap.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate (time ^ 2) := by
  have original : squareMap.eval (Gaussian.Cast.Path.ofCoordinate time) =
      Ascending.Rational.GaussianEvaluation.eval parameterPolynomial (Gaussian.Cast.Path.ofCoordinate time) :=
    RationalEmbedding.Evaluation.toDense_eval parameterPolynomial (Gaussian.Cast.Path.ofCoordinate time)
  rewrite [original]
  change (0 : Canonical) + Gaussian.Cast.Path.ofCoordinate time *
    (0 + Gaussian.Cast.Path.ofCoordinate time * (1 + Gaussian.Cast.Path.ofCoordinate time * 0)) = _
  rewrite [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero, Gaussian.Basic.mul_one,
    Gaussian.Basic.zero_add, Gaussian.Basic.zero_add]
  apply Gaussian.Basic.ext
  · change time * time - 0 * 0 = time ^ 2
    ring1
  · change time * 0 + 0 * time = 0
    ring1

/-- The exact retained derivative table of the actual parameter map has slope twice its original parameter. -/
private theorem square_map_derivative (time : Rational) :
    (Gaussian.Derivative.derivative squareMap).eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.Cast.Path.ofCoordinate (2 * time) := by
  have original := RationalEmbedding.Derivative.toDense_derivative parameterPolynomial
    (Gaussian.Cast.Path.ofCoordinate time)
  change (Gaussian.Derivative.derivative squareMap).eval (Gaussian.Cast.Path.ofCoordinate time) =
    Ascending.Rational.GaussianEvaluation.eval (Ascending.Rational.Derivative.derivative parameterPolynomial)
      (Gaussian.Cast.Path.ofCoordinate time) at original
  rewrite [original]
  have table : Ascending.Rational.Derivative.derivative parameterPolynomial =
      (⟨[0, 2]⟩ : Ascending.Rational.Basic.CoefficientPolynomial) := by decide
  rewrite [table]
  change (0 : Canonical) + Gaussian.Cast.Path.ofCoordinate time *
    (2 + Gaussian.Cast.Path.ofCoordinate time * 0) = _
  rewrite [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero, Gaussian.Basic.zero_add]
  apply Gaussian.Basic.ext
  · change time * 2 - 0 * 0 = 2 * time
    ring1
  · change time * 0 + 0 * 2 = 0
    ring1

/-- The actual composed original curve reads the original circle point at its actual squared parameter. -/
theorem original_non_affine_point (time : Rational) : squared.point time = right.point (time ^ 2) :=
  right.point_precompose squareMap time (time ^ 2) (square_map_value time)

/-- The actual non-affine composed curve adopts the original mapped denominator domain and nonzero original point. -/
theorem original_non_affine_domains (time : Rational) :
    squared.denominatorAt time ≠ 0 ∧ squared.point time ≠ 0 := by
  constructor
  · exact right.denominatorAt_precompose_ne squareMap time (time ^ 2) (square_map_value time)
      (Circle.circle_denominator_ne 1 (time ^ 2))
  · rewrite [original_non_affine_point]
    exact Circle.unit_point_nonzero (time ^ 2)

/-- The actual cached nonlinear quotient tangent is the original mapped tangent times the actual parameter derivative.
-/
theorem original_non_affine_tangent (time : Rational) :
    squaredDifferential.tangent time = rightDifferential.tangent (time ^ 2) *
      Gaussian.Cast.Path.ofCoordinate (2 * time) := by
  have actual := rightDifferential.tangent_precompose squareMap squaredDifferential time (time ^ 2)
    (square_map_value time) (Circle.circle_denominator_ne 1 (time ^ 2))
  rewrite [square_map_derivative] at actual
  exact actual

/-- The actual non-injective curve substitution derives its turning differential, including its zero and negative
slope. -/
theorem original_non_affine_pullback (time : Rational) :
    Differential.eta (⟨(squared.point time).re, (squared.point time).im⟩ : Pair Rational 1)
      ⟨(squaredDifferential.tangent time).re, (squaredDifferential.tangent time).im⟩ =
      4 * time / (1 + time ^ 4) := by
  have tangent : (⟨(squaredDifferential.tangent time).re, (squaredDifferential.tangent time).im⟩ : Pair Rational 1) =
      Pair.scale (2 * time) ⟨(rightDifferential.tangent (time ^ 2)).re,
        (rightDifferential.tangent (time ^ 2)).im⟩ := by
    rewrite [original_non_affine_tangent]
    apply Pair.ext
    · change (rightDifferential.tangent (time ^ 2)).re * (2 * time) -
        (rightDifferential.tangent (time ^ 2)).im * 0 = (2 * time) * (rightDifferential.tangent (time ^ 2)).re
      ring1
    · change (rightDifferential.tangent (time ^ 2)).re * 0 +
        (rightDifferential.tangent (time ^ 2)).im * (2 * time) = (2 * time) *
          (rightDifferential.tangent (time ^ 2)).im
      ring1
  rewrite [original_non_affine_point, tangent,
    Differential.tangent_scale, original_right_pullback]
  have powers : (time ^ 2) ^ 2 = time ^ 4 := by ring1
  rewrite [powers, Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual composed differential vanishes at the stationary parameter, with its original point still nonzero. -/
theorem original_non_affine_stationary : squaredDifferential.tangent 0 = 0 ∧ squared.point 0 ≠ 0 := by
  constructor
  · rewrite [original_non_affine_tangent]
    change rightDifferential.tangent (0 ^ 2) * 0 = 0
    exact Gaussian.Basic.mul_zero _
  · exact (original_non_affine_domains 0).2

/-- Preparation adopts the same original source derivative cache before computing its original polynomial edge. -/
private def sourcePreparation := RationalCurve.Turning.Prepared.ofDifferential rightDifferential (-1) 1

/-- Target preparation adopts the same retained derivative cache of the actual nonlinear composed curve. -/
private def targetPreparation := RationalCurve.Turning.Prepared.ofDifferential squaredDifferential (-1) 1

/-- Retain the source domain of the original scalar polynomial parameter map. -/
private def sourceBounds : Interval.Bounds := ⟨0, 1, by decide⟩

/-- Retain the actual target domain of the original non-injective polynomial substitution. -/
private def targetBounds : Interval.Bounds := ⟨-1, 1, by decide⟩

/-- The scalar polynomial and its actual Gaussian map read the same squared parameter from the same original table. -/
private theorem square_parameter (time : Rational) :
    Ascending.Rational.Evaluation.scalarEval time parameterPolynomial = time ^ 2 := by
  have original := RationalEmbedding.Evaluation.toDense_eval_scalar parameterPolynomial time
  have actual := square_map_value time
  have real := congrArg Gaussian.Basic.re (original.symm.trans actual)
  exact real

/-- The actual original scalar parameter map sends every retained target parameter into its original source domain. -/
private theorem square_contains (time : Rational) (inside : targetBounds.Contains time) :
    sourceBounds.Contains (Ascending.Rational.Evaluation.scalarEval time parameterPolynomial) := by
  change -1 ≤ time ∧ time ≤ 1 at inside
  change 0 ≤ Ascending.Rational.Evaluation.scalarEval time parameterPolynomial ∧
    Ascending.Rational.Evaluation.scalarEval time parameterPolynomial ≤ 1
  rewrite [square_parameter]
  have left : 0 ≤ time + 1 := by
    have nonnegative := Order.Arithmetic.sub_nonneg_direct inside.1
    have same : time - (-1) = time + 1 := by ring1
    rewrite [same] at nonnegative
    exact nonnegative
  have right := Order.Arithmetic.sub_nonneg_direct inside.2
  have product := Order.Arithmetic.mul_nonneg_direct left right
  have same : (time + 1) * (1 - time) = 1 - time ^ 2 := by ring1
  rewrite [same] at product
  exact ⟨Order.Arithmetic.sq_nonneg_direct time,
    Order.Arithmetic.le_of_sub_nonneg_direct product⟩

/-- Admit the actual original scalar parameter polynomial once with its original unit denominator. -/
private def parameterExpression := RationalPolynomial.ofPolynomial parameterPolynomial

/-- Compute the original rational turning-expression substitution once from the same retained parameter owner. -/
private def substitutedExpression := RationalPolynomial.pullback Circle.kernel parameterExpression

/-- Adopt the original circle differential pullback on the same source domain and original preparation. -/
private theorem sourcePullback :
    RationalCurve.Turning.Pullback sourcePreparation Circle.kernel (1 : Rational) sourceBounds :=
  Circle.pullback 1 (by decide) sourcePreparation sourceBounds

/-- Derive the actual cached rational expression's pullback along the same original polynomial-composed curve. -/
private theorem substitutedPullback : RationalCurve.Turning.Pullback targetPreparation substitutedExpression
    (1 : Rational) targetBounds :=
  RationalCurve.Turning.Pullback.precomposePolynomial (polynomial := parameterPolynomial)
    (source := sourcePreparation) (target := targetPreparation) sourcePullback targetBounds square_contains

/-- Both production preparations adopt their exact existing original derivative caches. -/
theorem original_substitution_cache_adoption : sourcePreparation.differential = rightDifferential ∧
    targetPreparation.differential = squaredDifferential := ⟨rfl, rfl⟩

/-- The actual original substituted rational integrand retains its checked denominator domain everywhere requested. -/
theorem original_substituted_expression_domain (time : Rational) (inside : targetBounds.Contains time) :
    substitutedExpression.Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  substitutedPullback.expressionDefined time inside

/-- The actual original rational expression and actual cached nonlinear curve tangent give the same derived
differential. -/
theorem original_substituted_expression (time : Rational) (inside : targetBounds.Contains time) :
    substitutedExpression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate (4 * time / (1 + time ^ 4)) := by
  have actual := substitutedPullback.identity time inside
  have differential := original_non_affine_pullback time
  change substitutedExpression.eval (Gaussian.Cast.Path.ofCoordinate time) =
    Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
      (Differential.eta (⟨(squared.point time).re, (squared.point time).im⟩ : Pair Rational 1)
        ⟨(squaredDifferential.tangent time).re, (squaredDifferential.tangent time).im⟩) at actual
  rewrite [differential] at actual
  exact actual

/-- The actual cleared substituted edge reads the original cleared circle edge at the squared parameter. -/
private theorem squared_edge_value (time : Rational) :
    Path.value targetPreparation.edge 1 time = Path.value sourcePreparation.edge 1 (time ^ 2) := by
  rewrite [targetPreparation.value_eq 1 time (original_non_affine_domains time).1,
    sourcePreparation.value_eq 1 (time ^ 2) (Circle.circle_denominator_ne 1 (time ^ 2))]
  have denominator := right.denominatorAt_precompose squareMap time (time ^ 2) (square_map_value time)
  change squared.denominatorAt time = right.denominatorAt (time ^ 2) at denominator
  rewrite [denominator]
  have point : targetPreparation.position 1 time = sourcePreparation.position 1 (time ^ 2) := by
    change (⟨(squared.point time).re, (squared.point time).im⟩ : Pair Rational 1) =
      ⟨(right.point (time ^ 2)).re, (right.point (time ^ 2)).im⟩
    rewrite [original_non_affine_point]
    rfl
  rewrite [point]
  rfl

/-- Uniform clearance of the actual substituted edge follows from the original unit-circle clearance. -/
private def squaredClearance (interval : Interval.Bounds) :
    Purelib.Polynomial.Clearance.Pair.Basic.Certificate
      targetPreparation.edge.realPart targetPreparation.edge.imagPart interval :=
  ⟨1, by decide, by
    intro time _
    have original := (Circle.unitClearance (by decide : (1 : Canonical).normSq = 1)
      sourcePreparation ⟨time ^ 2, time ^ 2, Rat.Fraction.Order.Basic.le_refl _⟩).lower
      (time ^ 2) ⟨Rat.Fraction.Order.Basic.le_refl _, Rat.Fraction.Order.Basic.le_refl _⟩
    have realRead (edge : Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge)
        (x : Rational) : (Path.value edge 1 x).re = edge.realPart.eval x := rfl
    have imaginaryRead (edge : Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge)
        (x : Rational) : (Path.value edge 1 x).im = edge.imagPart.eval x := rfl
    have value := squared_edge_value time
    have real := (realRead targetPreparation.edge time).symm.trans
      ((congrArg (fun pair : Pair Rational 1 => pair.re) value).trans
        (realRead sourcePreparation.edge (time ^ 2)))
    have imaginary := (imaginaryRead targetPreparation.edge time).symm.trans
      ((congrArg (fun pair : Pair Rational 1 => pair.im) value).trans
        (imaginaryRead sourcePreparation.edge (time ^ 2)))
    rewrite [real, imaginary]
    exact original⟩

/-- Independently scan the actual whole substituted edge from its retained clearance. -/
private def squaredComparison : Path.Winding.Comparison targetPreparation.edge 1 :=
  Path.Winding.Comparison.scan targetPreparation.edge (by decide) (by decide)
    (squaredClearance targetBounds)

/-- The left restriction retains the actual original polynomial pair and endpoints minus one and zero. -/
private def squaredLeft := targetPreparation.edge.restrict (-1) 0

/-- The right restriction retains the actual original polynomial pair and endpoints zero and one. -/
private def squaredRight := targetPreparation.edge.restrict 0 1

/-- Scan the original left half independently from its own retained interval. -/
private def squaredLeftComparison : Path.Winding.Comparison squaredLeft 1 :=
  Path.Winding.Comparison.scan squaredLeft (by decide) (by decide)
    (squaredClearance ⟨-1, 0, by decide⟩)

/-- Scan the original right half independently from its own retained interval. -/
private def squaredRightComparison : Path.Winding.Comparison squaredRight 1 :=
  Path.Winding.Comparison.scan squaredRight (by decide) (by decide)
    (squaredClearance ⟨0, 1, by decide⟩)

/-- Adopt the actual whole comparison and the previously proved substituted pullback. -/
private def squaredReduction := RationalCurve.Turning.Reduction.ofComparison squaredComparison substitutedPullback

/-- Reflecting time preserves the actual cleared substituted pair. -/
private theorem squared_reflection (time : Rational) :
    Path.value squaredRight 1 time = Pair.scale 1 (Path.value squaredLeft 1 (0 - time)) := by
  rewrite [Pair.scale_one]
  change Path.value targetPreparation.edge 1 time = Path.value targetPreparation.edge 1 (0 - time)
  rewrite [squared_edge_value, squared_edge_value]
  have powers : (0 - time) ^ 2 = time ^ 2 := by ring1
  rewrite [powers]
  rfl

/-- The independently computed right and left half scans have opposite actual crossing counts. -/
theorem original_non_affine_reflected_crossings :
    squaredRightComparison.traversal.crossings = -squaredLeftComparison.traversal.crossings :=
  squaredLeftComparison.crossings_eq_neg_of_reflected_scale squaredRightComparison 0 (fun _ => 1)
    (by decide) (by decide) (by intro _ _; decide) (by intro time _; exact squared_reflection time)

/-- Reflection reverses the independently computed half scans' full lifted turns. -/
theorem original_non_affine_reflected_turn :
    squaredRightComparison.traversal.turn = squaredLeftComparison.traversal.turn.inverse :=
  squaredLeftComparison.turn_eq_inverse_of_reflected_scale squaredRightComparison 0 (fun _ => 1)
    (by decide) (by decide) (by intro _ _; decide) (by intro time _; exact squared_reflection time)

/-- The actual half-edge raw indices reverse with their original endpoint phases. -/
theorem original_non_affine_reflected_raw : squaredRight.doubledWinding = -squaredLeft.doubledWinding :=
  squaredLeftComparison.raw_eq_neg_of_reflected_scale squaredRightComparison 0 (fun _ => 1)
    (by decide) (by decide) (by intro _ _; decide) (by intro time _; exact squared_reflection time)

/-- The original whole scan has zero crossings, derived from its independently scanned reflected halves. -/
theorem original_non_affine_crossings : squaredComparison.traversal.crossings = 0 := by
  have total := squaredComparison.crossings_restrict_add 0 squaredLeftComparison squaredRightComparison
  rewrite [original_non_affine_reflected_crossings] at total
  have cancel (count : Int) : count + -count = 0 :=
    (Purelib.Data.Int.Arithmetic.add_comm count (-count)).trans
      (Purelib.Data.Int.Arithmetic.neg_add_cancel count)
  exact total.symm.trans (cancel squaredLeftComparison.traversal.crossings)

/-- The original nonlinear curve closes at its actual equal squared endpoint parameters. -/
private theorem squared_closed : squared.point 1 = squared.point (-1) := by
  rewrite [original_non_affine_point, original_non_affine_point]
  have powers : ((-1 : Rational) ^ 2) = 1 ^ 2 := by decide
  rewrite [powers]
  rfl

/-- The genuine retraced substituted curve has zero complete lifted turning. -/
theorem original_non_affine_zero_turn : squaredReduction.turn = Lifted.zero (by decide) := by
  rewrite [squaredReduction.turn_of_closed squared_closed]
  change Lifted.integerTurns squaredComparison.traversal.positive squaredComparison.traversal.crossings = _
  rewrite [original_non_affine_crossings]
  rfl

/-- The retained endpoint directions coincide because the original quotient curve closes. -/
theorem original_non_affine_endpoint_directions :
    squaredComparison.traversal.terminal.direction = squaredComparison.traversal.initial.direction :=
  squaredReduction.endpoint_direction_of_closed squared_closed

/-- The original whole raw index retains its actual terminal and initial endpoint phases. -/
theorem original_non_affine_raw_terms : targetPreparation.edge.doubledWinding =
    Path.Winding.quarterPhase targetPreparation.edge targetPreparation.edge.stop -
      Path.Winding.quarterPhase targetPreparation.edge targetPreparation.edge.start +
        4 * squaredComparison.traversal.crossings := squaredReduction.raw_eq

/-- The original raw winding reading vanishes with its retained endpoint terms. -/
theorem original_non_affine_zero_raw : targetPreparation.edge.doubledWinding = 0 := by
  have actual := squaredReduction.closed_raw_eq_four_mul squared_closed
  rewrite [original_non_affine_zero_turn] at actual
  exact actual

namespace ConstantQuotient

/-- The actual numerator and denominator are the same original nonconstant positive linear polynomial. -/
private def curve : RationalCurve := ⟨⟨[1, 2]⟩, ⟨[1, 2]⟩⟩

/-- Retain the actual derivative cache before constructing the original denominator-cleared polynomial path. -/
private def originalDifferential := RationalCurve.Differential.ofCurve curve

/-- Adopt that same actual quotient differential into the original path preparation once. -/
private def prepared := RationalCurve.Turning.Prepared.ofDifferential originalDifferential (-1) 1

/-- Retain the original positive-denominator curve domain. -/
private def bounds : Interval.Bounds := ⟨-1, 1, by decide⟩

/-- The actual original denominator reads the positive coordinate time plus two. -/
private theorem denominator (time : Rational) :
    curve.denominatorAt time = Gaussian.Cast.Path.ofCoordinate (time + 2) := by
  apply Gaussian.Basic.ext
  · change ((0 * time - 0 * 0 + 1) * time - (0 * 0 + 0 * time + 0) * 0 + 2) = time + 2
    ring1
  · change ((0 * time - 0 * 0 + 1) * 0 + (0 * 0 + 0 * time + 0) * time + 0) = 0
    ring1

/-- The original domain makes the same actual real denominator at least one everywhere requested. -/
private theorem denominator_lower (time : Rational) (inside : bounds.Contains time) : 1 ≤ time + 2 := by
  have translated := Order.Arithmetic.add_le_add_right_direct inside.1 (2 : Rational)
  have lower : (-1 : Rational) + 2 = 1 := by decide
  change -1 + 2 ≤ time + 2 at translated
  rewrite [lower] at translated
  exact translated

/-- The actual original denominator is nonzero throughout the retained domain. -/
private theorem defined (time : Rational) (inside : bounds.Contains time) : curve.denominatorAt time ≠ 0 := by
  intro zero
  have actual := congrArg Gaussian.Basic.re (denominator time |>.symm.trans zero)
  change time + 2 = 0 at actual
  have lower := denominator_lower time inside
  rewrite [actual] at lower
  exact (show ¬(1 : Rational) ≤ 0 by decide) lower

/-- The actual quotient point is one everywhere in its original domain despite its varying original denominator. -/
private theorem point (time : Rational) (inside : bounds.Contains time) : curve.point time = 1 := by
  change curve.denominatorAt time * (curve.denominatorAt time)⁻¹ = 1
  exact Gaussian.Basic.Canonical.mul_inv_cancel _ (defined time inside)

/-- The same two retained equal derivative caches make the original quotient tangent zero. -/
private theorem tangent (time : Rational) : originalDifferential.tangent time = 0 := by
  have equalCaches : originalDifferential.numeratorDerivative = originalDifferential.denominatorDerivative := rfl
  dsimp only [RationalCurve.Differential.tangent]
  rewrite [equalCaches]
  change ((originalDifferential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)) *
      curve.denominatorAt time - curve.denominatorAt time *
      originalDifferential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)) / _ = 0
  rewrite [Gaussian.Basic.mul_comm _ (curve.denominatorAt time), Gaussian.Basic.sub_self,
    Purelib.Algebra.Field.ExplicitField.zero_div]
  rfl

/-- The original prepared pair reads its actual varying denominator scale and the constant quotient position. -/
private theorem path_value (time : Rational) (inside : bounds.Contains time) :
    Path.value prepared.edge 3 time = (⟨(time + 2) ^ 2, 0⟩ : Pair Rational 3) := by
  rewrite [prepared.value_eq 3 time (defined time inside), denominator time]
  have actual : prepared.position 3 time = 1 := by
    change (⟨(curve.point time).re, (curve.point time).im⟩ : Pair Rational 3) = 1
    rewrite [point time inside]
    rfl
  rewrite [actual]
  apply Pair.ext
  · change ((time + 2) * (time + 2) + 0 * 0) * 1 = (time + 2) ^ 2
    ring1
  · change ((time + 2) * (time + 2) + 0 * 0) * 0 = 0
    ring1

/-- Retain a positive original coordinate clearance using the same actual whole-domain denominator lower bound. -/
private def clearance : Purelib.Polynomial.Clearance.Pair.Basic.Certificate
    prepared.edge.realPart prepared.edge.imagPart bounds :=
  ⟨1, by decide, by
    intro time inside
    have actual := path_value time inside
    have real := congrArg Pair.re actual
    have imaginary := congrArg Pair.im actual
    change prepared.edge.realPart.eval time = (time + 2) ^ 2 at real
    change prepared.edge.imagPart.eval time = 0 at imaginary
    rewrite [real, imaginary]
    have lower := Order.Arithmetic.pow_le_pow_direct (by decide : 0 ≤ (1 : Rational))
      (denominator_lower time inside) 4
    have power : (1 : Rational) ^ 4 = 1 := by decide
    rewrite [power] at lower
    exact lower.trans_eq (by ring1)⟩

/-- Construct the original independent geometric comparison from the same whole-domain positive clearance. -/
private def comparison : Path.Winding.Comparison prepared.edge (3 : Rational) :=
  Path.Winding.Comparison.ofClearance prepared.edge (by decide) (by decide) clearance

/-- Retain the actual zero rational expression with its original unit denominator. -/
private def expression := RationalPolynomial.ofPolynomial Ascending.Rational.Basic.zero

/-- Check the actual original expression against the same quotient tangent and its retained domains. -/
private theorem pullback : RationalCurve.Turning.Pullback prepared expression (3 : Rational) comparison.interval := by
  refine ⟨by decide, defined, ?_, ?_, ?_⟩
  · intro time inside zero
    have actual : prepared.position 3 time = 1 := by
      change (⟨(curve.point time).re, (curve.point time).im⟩ : Pair Rational 3) = 1
      rewrite [point time inside]
      rfl
    exact (show (1 : Pair Rational 3) ≠ 0 by decide) (actual.symm.trans zero)
  · intro time _
    exact RationalPolynomial.ofPolynomial_defined _ _
  · intro time _
    dsimp only [expression]
    rewrite [RationalPolynomial.ofPolynomial_eval]
    have actual : prepared.tangent 3 time = 0 := by
      change (⟨(originalDifferential.tangent time).re, (originalDifferential.tangent time).im⟩ : Pair Rational 3) = 0
      rewrite [tangent time]
      rfl
    rewrite [actual]
    change (0 : Canonical) = Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
      (((prepared.position 3 time).re * 0 - (prepared.position 3 time).im * 0) /
        (prepared.position 3 time).norm)
    have zero : (prepared.position 3 time).re * 0 - (prepared.position 3 time).im * 0 = 0 := by ring1
    rewrite [zero, Rat.Fraction.Field.zero_div_direct]
    rfl

/-- Adopt the original comparison and checked same-domain differential identity unchanged. -/
private def reduction := RationalCurve.Turning.Reduction.ofComparison comparison pullback

/-- The actual quotient curve closes while the original denominator-cleared polynomial endpoint pairs are unequal. -/
theorem original_closed_unequal_pairs : curve.point 1 = curve.point (-1) ∧
    Path.value prepared.edge 3 1 ≠ Path.value prepared.edge 3 (-1) := by
  constructor
  · exact (point 1 (by decide)).trans (point (-1) (by decide)).symm
  · rewrite [path_value 1 (by decide), path_value (-1) (by decide)]
    decide

/-- Actual quotient closure identifies the same retained normalization directions without equating the original
polynomial pairs. -/
theorem original_closed_directions :
    comparison.traversal.terminal.direction = comparison.traversal.initial.direction :=
  reduction.endpoint_direction_of_closed original_closed_unequal_pairs.1

/-- The actual curve closure gives the original independent integer-period readback on the same retained comparison. -/
theorem original_closed_integer_turn :
    reduction.turn = Lifted.integerTurns (by decide) comparison.traversal.crossings :=
  reduction.turn_of_closed original_closed_unequal_pairs.1

/-- The original numerator and denominator give zero actual imaginary polynomial coordinate at every parameter. -/
private theorem imaginary (time : Rational) : prepared.edge.imagPart.eval time = 0 := by
  rewrite [prepared.edge_eq]
  change (Purelib.RationalFunctions.Path.Polynomial.quotientPathImag
    curve.numerator curve.denominator 0 1).eval time = 0
  rewrite [Purelib.RationalFunctions.Path.Polynomial.eval_quotientPathImag]
  change (curve.denominator.eval _).im * (curve.denominator.eval _).re -
    (curve.denominator.eval _).re * (curve.denominator.eval _).im = 0
  ring1

/-- Every actual retained half-plane cell of the constant quotient curve has zero geometric cut crossings. -/
private theorem cover_crossings {interval : Interval.Bounds} (cover : Path.Cover prepared.edge interval) :
    cover.crossings = 0 := by
  induction cover with
  | @cell interval halfPlane =>
      cases halfPlane with
      | imaginary certificate =>
          exact (certificate.eval_ne_zero ⟨Rat.Fraction.Order.Basic.le_refl _, interval.valid⟩
            (imaginary interval.lower)).elim
      | imaginaryBound bound =>
          exact (bound.eval_ne_zero ⟨Rat.Fraction.Order.Basic.le_refl _, interval.valid⟩
            (imaginary interval.lower)).elim
      | real _ =>
          dsimp only [Path.Cover.crossings, Path.HalfPlane.crossings]
          rewrite [imaginary, imaginary]
          cases Sign.ofCoordinate (prepared.edge.realPart.eval interval.lower) <;> rfl
      | realBound _ =>
          dsimp only [Path.Cover.crossings, Path.HalfPlane.crossings]
          rewrite [imaginary, imaginary]
          cases Sign.ofCoordinate (prepared.edge.realPart.eval interval.lower) <;> rfl
  | split _ _ _ _ _ first second =>
      dsimp only [Path.Cover.crossings]
      rewrite [first, second]
      rfl

/-- The original computed comparison has zero crossings, derived from its retained geometric cells alone. -/
theorem original_geometric_crossings : comparison.traversal.crossings = 0 :=
  comparison.traversal.crossings_eq.trans (cover_crossings comparison.traversal.cover)

/-- The actual closed original quotient curve has zero signed period through its same independently computed cover. -/
theorem original_zero_period : reduction.turn = Lifted.zero (by decide) := by
  rewrite [original_closed_integer_turn, original_geometric_crossings]
  rfl

/-- The same actual quotient closure cancels the original phases and preserves raw normalization four. -/
theorem original_closed_raw : prepared.edge.doubledWinding = 4 * reduction.turn.winding :=
  reduction.closed_raw_eq_four_mul original_closed_unequal_pairs.1

/-- The original closed curve raw reading is zero after cancellation of the retained actual endpoint phases. -/
theorem original_zero_raw : prepared.edge.doubledWinding = 0 := by
  have actual := original_closed_raw
  rewrite [original_zero_period] at actual
  exact actual

end ConstantQuotient

namespace ParabolaSource

open Purelib
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (scale)
open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- The actual noncircular polynomial quotient retains its original numerator and unit denominator. -/
private def curve : RationalCurve := ⟨⟨[⟨0, 1⟩, 0, 1]⟩, ⟨[1]⟩⟩

/-- One preparation retains the genuine original quotient differential and cleared path. -/
private def prepared := Prepared.ofCurve curve 0 1

/-- The genuine original cleared-coordinate derivatives are computed once before all interval readers. -/
private def partials := prepared.edge.derivatives

/-- The actual original cleared coordinate tables retain the nonconstant quadratic path. -/
private theorem coordinate_tables : prepared.edge.realPart = (⟨[1]⟩ : DensePolynomial Rational) ∧
    prepared.edge.imagPart = (⟨[1, 0, 0]⟩ : DensePolynomial Rational) := by decide

/-- The same original computed derivative bank retains zero and twice the physical parameter. -/
private theorem derivative_tables : partials.get 0 = (⟨[]⟩ : DensePolynomial Rational) ∧
    partials.get 1 = (⟨[2, 0]⟩ : DensePolynomial Rational) := by decide

/-- One actual raw expression serves the forward, descending and zero-width original preparations. -/
private def raw := prepared.turningExpression partials 1

/-- The original physical curve has its true unit denominator throughout every signed interval. -/
private theorem denominator (time : Rational) : curve.denominatorAt time ≠ 0 := by
  change (0 : Canonical) * Gaussian.Cast.Path.ofCoordinate time + 1 ≠ 0
  rewrite [Data.Gaussian.Basic.zero_mul, Data.Gaussian.Basic.zero_add]
  exact Data.Gaussian.BoundaryCanonical.one_ne_zero

/-- The same retained cleared norm reads one plus the fourth power of the original parameter. -/
private theorem norm_value (time : Rational) :
    (Path.value prepared.edge 1 time).norm = 1 + time ^ 4 := by
  change prepared.edge.realPart.eval time * prepared.edge.realPart.eval time +
    1 * prepared.edge.imagPart.eval time * prepared.edge.imagPart.eval time = _
  rewrite [coordinate_tables.1, coordinate_tables.2]
  change (0 * time + 1) * (0 * time + 1) +
    1 * (((0 * time + 1) * time + 0) * time + 0) * (((0 * time + 1) * time + 0) * time + 0) = _
  ring1

/-- The actual retained determinant tables read twice the physical parameter. -/
private theorem determinant_value (time : Rational) :
    prepared.edge.realPart.eval time * (partials.get 1).eval time -
      prepared.edge.imagPart.eval time * (partials.get 0).eval time = 2 * time := by
  rewrite [coordinate_tables.1, coordinate_tables.2, derivative_tables.1, derivative_tables.2]
  change (0 * time + 1) * ((0 * time + 2) * time + 0) -
    (((0 * time + 1) * time + 0) * time + 0) * 0 = _
  ring1

/-- Actual original unit-range and signed-width evidence bounds the same finite expression tables.

Every interval uses the retained original coordinate and derivative
caches. The fourth-power denominator lies between one and two; the
squared signed numerator is bounded by four, including zero width.
-/
private theorem bounds (first last : Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ first + (last - first) * time ∧ first + (last - first) * time ≤ 1)
    (width : (last - first) ^ 2 ≤ 1) :
    RefinementProgram.RationalBounds (raw.pullback (RationalPolynomial.affine first (last - first))) 1 2 4 := by
  apply (prepared.restrict first last).turningExpression_bounds partials 1 raw _
    (prepared.turningExpression_restrict partials 1 first last).symm rfl 1 2 4 (by decide) (by decide)
  · intro time lower upper
    have range := inside time lower upper
    have fourth := Arithmetic.pow_le_pow_direct range.1 range.2 4
    rewrite [one_pow] at fourth
    change 1 ≤ (Path.value prepared.edge 1 (first + (last - first) * time)).norm ∧
      (Path.value prepared.edge 1 (first + (last - first) * time)).norm ≤ 2
    rewrite [norm_value]
    constructor
    · exact (show (1 : Rational) = 1 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.pow_nonneg_direct range.1 4))
    · exact (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) fourth).trans_eq (by decide)
  · intro time lower upper
    have range := inside time lower upper
    have square := Arithmetic.pow_le_pow_direct range.1 range.2 2
    rewrite [one_pow] at square
    change ((last - first) * (prepared.edge.realPart.eval (first + (last - first) * time) *
      (partials.get 1).eval (first + (last - first) * time) -
        prepared.edge.imagPart.eval (first + (last - first) * time) *
          (partials.get 0).eval (first + (last - first) * time))) ^ 2 ≤ 4
    rewrite [determinant_value]
    exact (show ((last - first) * (2 * (first + (last - first) * time))) ^ 2 =
      4 * ((last - first) ^ 2 * (first + (last - first) * time) ^ 2) by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_direct width square (Arithmetic.sq_nonneg_direct _) (by decide))
          (by decide : (0 : Rational) ≤ 4)).trans_eq (by decide))

/-- The same original preparation is retained with its actual descending endpoints. -/
private def descending := prepared.restrict 1 0

/-- The same original preparation is retained at an actual zero-width interval. -/
private def stationary := prepared.restrict (1 / 2) (1 / 2)

/-- The actual forward affine map is computed once. -/
private def forwardMap := RationalPolynomial.affine 0 1

/-- The actual descending affine map retains its negative formal Jacobian. -/
private def descendingMap := RationalPolynomial.affine 1 (-1)

/-- The actual stationary affine map retains its zero formal Jacobian. -/
private def stationaryMap := RationalPolynomial.affine (1 / 2) 0

/-- The original raw expression is pulled back once by the actual forward map. -/
private def forwardExpression := raw.pullback forwardMap

/-- The same original raw expression is pulled back once by the actual negative-slope map. -/
private def descendingExpression := raw.pullback descendingMap

/-- The same original raw expression is pulled back once by the actual constant map. -/
private def stationaryExpression := raw.pullback stationaryMap

/-- Actual unit-range and signed-width inequalities certify the forward expression. -/
private theorem forward_bounds : RefinementProgram.RationalBounds forwardExpression 1 2 4 := by
  apply bounds 0 1
  · intro time lower upper
    have value : (0 : Rational) + (1 - 0) * time = time := by ring1
    rewrite [value]
    exact ⟨lower, upper⟩
  · decide

/-- Actual complementary-parameter evidence certifies the descending expression. -/
private theorem descending_bounds : RefinementProgram.RationalBounds descendingExpression 1 2 4 := by
  apply bounds 1 0
  · intro time lower upper
    have value : (1 : Rational) + (0 - 1) * time = 1 - time := by ring1
    rewrite [value]
    refine ⟨Arithmetic.sub_nonneg_direct upper, ?_⟩
    apply Arithmetic.le_of_sub_nonneg_direct
    exact lower.trans_eq (by ring1)
  · decide

/-- The genuine constant map certifies the zero-width expression on the complete unit cell. -/
private theorem stationary_bounds : RefinementProgram.RationalBounds stationaryExpression 1 2 4 := by
  apply bounds (1 / 2) (1 / 2)
  · intro time _ _
    have value : (1 / 2 : Rational) + (1 / 2 - 1 / 2) * time = 1 / 2 := by ring1
    rewrite [value]
    exact ⟨by decide, by decide⟩
  · decide

/-- The common genuine upper bound supplies one retained inverse for all three original programs. -/
private def reciprocal : Rational := (2 : Rational)⁻¹

/-- The same actual finite contraction schedule is computed once outside the three program factories. -/
private def block := Purelib.Data.Rat.Geometric.Contraction.block 1 2

/-- Each actual expression retains its original scaled numerator once. -/
private def forwardNumerator := scale reciprocal forwardExpression.numerator

/-- The original descending expression retains its own signed scaled numerator once. -/
private def descendingNumerator := scale reciprocal descendingExpression.numerator

/-- The original zero-width expression retains its own zero scaled numerator once. -/
private def stationaryNumerator := scale reciprocal stationaryExpression.numerator

/-- The original forward denominator supplies its retained reciprocal residual once. -/
private def forwardResidual := Reciprocal.residual forwardExpression.denominator reciprocal

/-- The actual descending denominator supplies its own retained reciprocal residual once. -/
private def descendingResidual := Reciprocal.residual descendingExpression.denominator reciprocal

/-- The actual stationary denominator supplies its own retained reciprocal residual once. -/
private def stationaryResidual := Reciprocal.residual stationaryExpression.denominator reciprocal

/-- The genuine forward source adopts the same original finite expression and reciprocal caches. -/
private def forwardProgram := RefinementProgram.ofRationalCaches forwardExpression 1 2 4 reciprocal forward_bounds rfl
  forwardNumerator forwardResidual rfl rfl block rfl

/-- The genuine descending source adopts its own signed tables and the retained shared inverse and schedule. -/
private def descendingProgram := RefinementProgram.ofRationalCaches descendingExpression 1 2 4 reciprocal
  descending_bounds rfl descendingNumerator descendingResidual rfl rfl block rfl

/-- The genuine stationary source adopts its own actual tables and those same shared finite caches. -/
private def stationaryProgram := RefinementProgram.ofRationalCaches stationaryExpression 1 2 4 reciprocal
  stationary_bounds rfl stationaryNumerator stationaryResidual rfl rfl block rfl

/-- The forward program genuinely admits the original noncircular curve and supplied derivative bank. -/
private theorem forward_admitted : forwardProgram.Admits (prepared.turningCoefficient 1) := by
  apply prepared.turningExpression_admitted partials rfl 1 (by decide) raw forwardExpression rfl rfl
    1 2 4 reciprocal forward_bounds rfl forwardNumerator forwardResidual rfl rfl block rfl forwardProgram rfl
  intro time _ _
  exact denominator _

/-- The actual negative source admits the same curve with its original descending endpoints. -/
private theorem descending_admitted : descendingProgram.Admits (descending.turningCoefficient 1) := by
  apply descending.turningExpression_admitted partials rfl 1 (by decide) raw descendingExpression
    (prepared.turningExpression_restrict partials 1 1 0).symm rfl 1 2 4 reciprocal descending_bounds rfl
      descendingNumerator descendingResidual rfl rfl block rfl descendingProgram rfl
  intro time _ _
  exact denominator _

/-- The independently retained zero-width source admits the original constant-parameter coefficient. -/
private theorem stationary_admitted : stationaryProgram.Admits (stationary.turningCoefficient 1) := by
  apply stationary.turningExpression_admitted partials rfl 1 (by decide) raw stationaryExpression
    (prepared.turningExpression_restrict partials 1 (1 / 2) (1 / 2)).symm rfl 1 2 4 reciprocal stationary_bounds rfl
      stationaryNumerator stationaryResidual rfl rfl block rfl stationaryProgram rfl
  intro time _ _
  exact denominator _

/-- The two actual source coefficients satisfy true complementary-parameter reversal. -/
private theorem reversed (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
    descending.turningCoefficient 1 time = -prepared.turningCoefficient 1 (1 - time) := by
  change (⟨(0 - 1) * Differential.eta (prepared.position 1 (1 + (0 - 1) * time))
    (prepared.tangent 1 (1 + (0 - 1) * time)), 0⟩ : Canonical) =
      -(⟨(1 - 0) * Differential.eta (prepared.position 1 (0 + (1 - 0) * (1 - time)))
        (prepared.tangent 1 (0 + (1 - 0) * (1 - time))), 0⟩ : Canonical)
  have value : (1 : Rational) + (0 - 1) * time = 0 + (1 - 0) * (1 - time) := by ring1
  rewrite [value]
  apply Data.Gaussian.Basic.ext
  · change (0 - 1) * _ = -((1 - 0) * _)
    ring1
  · change (0 : Rational) = -0
    ring1

/-- The actual zero-width coefficient is zero before any source observation is compared. -/
private theorem stationary_zero (time : Rational) : stationary.turningCoefficient 1 time = 0 := by
  apply Data.Gaussian.Basic.ext
  · change (1 / 2 - 1 / 2 : Rational) * _ = 0
    ring1
  · rfl

/-- The original forward program's completed output is retained once. -/
private def forwardOutput := forwardProgram.output

/-- The original descending program's distinct completed output is retained once. -/
private def descendingOutput := descendingProgram.output

/-- The original stationary program's distinct completed output is retained once. -/
private def stationaryOutput := stationaryProgram.output

/-- Genuine source admissions derive cancellation of the two actual retained signed outputs. -/
private def reversalMeaning := forward_admitted.reverse_output_zero_ofOutputs descending_admitted reversed
  forwardOutput descendingOutput rfl rfl

/-- The actual stationary output has exact zero meaning from its genuine original source admission. -/
private def stationaryMeaning :=
  (stationary_admitted.congr (fun time _ _ => stationary_zero time)).output_equivalent_exact_ofOutput 0
    stationaryOutput rfl

end ParabolaSource

end TestPurelib.Geometry.Rational.TurningDifferentials
