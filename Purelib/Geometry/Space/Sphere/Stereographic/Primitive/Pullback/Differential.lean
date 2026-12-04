module

public import Purelib.RationalFunctions.Multivariate.Reciprocal.Box
public import Purelib.Geometry.Rational.Box.Polynomial.Green
import Purelib.Geometry.Plane.RationalForm.Green

public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Pullback
public import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual exterior of the retained rational primitive pullback

The genuine rational chain and product rules differentiate the original
pulled coefficient bank. Both mixed terms consume the original retained
map second bank. Their cancellation identifies the actual exterior with
the original sphere density times the same signed Jacobian, including
singular parameter boundaries of any original rational map.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Pullback

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)

variable {map : RationalMap}

/-- The exact rational exterior consumes the supplied original pair of coefficient occurrences. -/
@[expose] def exterior (original : VectorData (RationalFunction 2) 2) : RationalFunction 2 :=
  RationalFunction.sub ((original 1).derivative 0) ((original 0).derivative 1)

/-- The genuine exterior preserves both original coefficient denominator domains. -/
theorem exterior_defined (original : VectorData (RationalFunction 2) 2) (point : Point Rational)
    (defined : ∀ component, (original component).Defined (Point.environment point)) :
    (exterior original).Defined (Point.environment point) :=
  RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_derivative _ _ _ (defined 1))
    (RationalFunction.defined_derivative _ _ _ (defined 0))

/-- Original sphere coefficient domains are preserved at the actual map coordinate reading. -/
private theorem image_defined (point : Point Rational) (component : Fin 2) :
    (Primitive.coefficients component).Defined
      (fun coordinate => (Point.environment map coordinate).eval (Point.environment point)) :=
  RationalFunction.defined_congr _ _ _ (map.coordinate_eval point)
    (Primitive.coefficients_defined (map.eval point) component)

/-- Both genuine source partials of each composition consume the same retained first-map entries. -/
private theorem composition_partial (expressions : RationalMap.Expressions map) (point : Point Rational)
    (defined : map.Defined point) (component direction : Fin 2) :
    (((Primitive.coefficients component).compose (Point.environment map)).derivative direction).eval
        (Point.environment point) =
      (Primitive.partials 0 component).eval (Point.environment (map.eval point)) *
          ((expressions.first.get direction).get 0).eval (Point.environment point) +
        (Primitive.partials 1 component).eval (Point.environment (map.eval point)) *
          ((expressions.first.get direction).get 1).eval (Point.environment point) := by
  rewrite [RationalFunction.derivative_eval_compose _ _ _
    (map.coordinate_defined point defined) (image_defined point component) direction]
  have first := RationalFunction.eval_congr ((Primitive.coefficients component).derivative 0) _ _
    (fun coordinate => (map.coordinate_eval point coordinate).symm)
  have second := RationalFunction.eval_congr ((Primitive.coefficients component).derivative 1) _ _
    (fun coordinate => (map.coordinate_eval point coordinate).symm)
  rewrite [first, second, Primitive.partials_readback, Primitive.partials_readback,
    expressions.first_eq, expressions.first_eq]
  rfl

/-- Each actual pulled coefficient partial contracts genuine source partials and the same retained second entries. -/
private theorem coefficient_partial (expressions : RationalMap.Expressions map) (point : Point Rational)
    (defined : map.Defined point) (outer inner : Fin 2) :
    ((coefficients expressions inner).derivative outer).eval (Point.environment point) =
      ((Primitive.partials 0 0).eval (Point.environment (map.eval point)) *
            ((expressions.first.get outer).get 0).eval (Point.environment point) +
          (Primitive.partials 1 0).eval (Point.environment (map.eval point)) *
            ((expressions.first.get outer).get 1).eval (Point.environment point)) *
        ((expressions.first.get inner).get 0).eval (Point.environment point) +
      (Primitive.coefficients 0).eval (Point.environment (map.eval point)) *
        (((expressions.second.get outer).get inner).get 0).eval (Point.environment point) +
      (((Primitive.partials 0 1).eval (Point.environment (map.eval point)) *
              ((expressions.first.get outer).get 0).eval (Point.environment point) +
            (Primitive.partials 1 1).eval (Point.environment (map.eval point)) *
              ((expressions.first.get outer).get 1).eval (Point.environment point)) *
          ((expressions.first.get inner).get 1).eval (Point.environment point) +
        (Primitive.coefficients 1).eval (Point.environment (map.eval point)) *
          (((expressions.second.get outer).get inner).get 1).eval (Point.environment point)) := by
  rewrite [coefficients_get, RationalFunction.derivative_eval_add _ _ _ _
    (RationalFunction.defined_mul _ _ _ (composed_defined point defined 0)
      (expressions.first_defined point defined inner 0))
    (RationalFunction.defined_mul _ _ _ (composed_defined point defined 1)
      (expressions.first_defined point defined inner 1)),
    RationalFunction.derivative_eval_mul _ _ _ _ (composed_defined point defined 0)
      (expressions.first_defined point defined inner 0),
    RationalFunction.derivative_eval_mul _ _ _ _ (composed_defined point defined 1)
      (expressions.first_defined point defined inner 1),
    composition_partial expressions point defined, composition_partial expressions point defined,
    composed_eval point defined 0, composed_eval point defined 1,
    expressions.second_eq, expressions.second_eq]
  rfl

/-- The true differentiated rational pullback reads original sphere density times the same retained signed Jacobian.

The supplied coefficient bank is adopted through its original construction
equality. Genuine rational partial laws and original mixed-partial caches
establish the identity without an invertibility or integration premise.
-/
theorem exterior_eval (expressions : RationalMap.Expressions map)
    (original : VectorData (RationalFunction 2) 2) (same : original = coefficients expressions)
    (point : Point Rational) (defined : map.Defined point) :
    (exterior original).eval (Point.environment point) =
      expressions.determinant.eval (Point.environment point) * density.eval (Point.environment (map.eval point)) := by
  cases same
  dsimp only [exterior]
  rewrite [RationalFunction.eval_sub _ _ _
    (RationalFunction.defined_derivative _ _ _ (coefficients_defined expressions point defined 1))
    (RationalFunction.defined_derivative _ _ _ (coefficients_defined expressions point defined 0)),
    coefficient_partial expressions point defined 0 1, coefficient_partial expressions point defined 1 0,
    expressions.second_commute point 0 1 0, expressions.second_commute point 0 1 1,
    ← Primitive.exterior_eval (map.eval point), Primitive.exterior,
    RationalFunction.eval_sub _ _ _ (Primitive.partials_defined (map.eval point) 0 1)
      (Primitive.partials_defined (map.eval point) 1 0),
    expressions.determinant_eval point defined, expressions.jacobian_eq]
  change _ =
    (((expressions.first.get 0).get 0).eval (Point.environment point) *
        ((expressions.first.get 1).get 1).eval (Point.environment point) -
      ((expressions.first.get 1).get 0).eval (Point.environment point) *
        ((expressions.first.get 0).get 1).eval (Point.environment point)) *
      ((Primitive.partials 0 1).eval (Point.environment (map.eval point)) -
        (Primitive.partials 1 0).eval (Point.environment (map.eval point)))
  ring1

open Purelib.Data.Rat
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)

/-- The same exact primitive pullback has the genuine scaled sphere curvature as its exterior coefficient.

The supplied original map, first/second/Jacobian bank and retained
coefficient vector keep their own identities. The original metric,
connection and numeric curvature chain at the actual image derives the
curvature reading; no programme, numerical observation, inverse Jacobian
or integral premise is required, including at collapsed map boundaries.
-/
theorem curvature_exterior_eval
    {metricPartials : Field.Expressions Stereographic.metric}
    {connectionExpressions : Connection.Expressions Stereographic.metric metricPartials}
    {curvatureExpressions : Curvature.Expressions connectionExpressions}
    (scaled : Connection.Scaled curvatureExpressions densityFactor.factorization)
    {map : RationalMap} (expressions : RationalMap.Expressions map)
    (original : VectorData (RationalFunction 2) 2) (same : original = coefficients expressions)
    (point : Point Rational) (defined : map.Defined point)
    {admitted : Stereographic.metric.Admitted (map.eval point)}
    {data : Field.Differential Stereographic.metric (map.eval point) admitted}
    {retained : data.expressions = metricPartials} {connection : Connection data}
    {differential : Connection.Differential connectionExpressions data retained connection}
    (curvature : Curvature differential) :
    (exterior original).eval (Point.environment point) =
      scaled.curvatureCoefficient.eval (Point.environment (map.eval point)) *
        expressions.determinant.eval (Point.environment point) := by
  rewrite [scaled_curvature_density scaled curvature]
  exact (exterior_eval expressions original same point defined).trans (Fraction.Field.mul_comm _ _)

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.RationalFunctions.Multivariate.RationalFunction

/-- The original sphere pullback obeys pure Green comparison for its actual signed density and saved coefficient models.

The same map, first and second derivative banks identify the exterior with
true density times signed Jacobian, including collapsed boundaries. Only
actual polynomial residuals are supplied, with no Stokes or period premise.
-/
theorem polynomial_boundary_error_le
    (expressions : RationalMap.Expressions map)
    (box : Box) (forms partials : VectorData (RationalFunction 2) 2)
    (original : forms = coefficients expressions)
    (defined : ∀ point : Point Rational, box.Contains ⟨point.x, point.y⟩ → map.Defined point)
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
      (expressions.determinant.eval (Point.environment ⟨x, y⟩) *
        density.eval (Point.environment (map.eval ⟨x, y⟩)) -
          polynomial.eval (Point.environment ⟨x, y⟩)) ^ 2 ≤ curlError)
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
  apply Plane.RationalForm.Green.polynomial_error_le box forms partials firstPartial lastPartial data
    firstBounds lastBounds parameters numerators parameterOriginal numeratorOriginal horizontal vertical
    firstModel lastModel boundaries polynomial targets curlError errors _
    bottomResidual rightResidual topResidual leftResidual
  intro x y xLower xUpper yLower yUpper
  let point : Point Rational := ⟨x, y⟩
  have image := defined point ⟨xLower, xUpper, yLower, yUpper⟩
  have coefficientDomain (component : Fin 2) :
      (forms.get component).Defined (Point.environment point) := by
    rewrite [original]
    exact coefficients_defined expressions point image component
  have source := exterior_eval expressions forms original point image
  dsimp only [exterior] at source
  rewrite [RationalFunction.eval_sub _ _ _
    (RationalFunction.defined_derivative _ _ _ (coefficientDomain 1))
    (RationalFunction.defined_derivative _ _ _ (coefficientDomain 0))] at source
  rewrite [firstPartial, lastPartial, source]
  exact curlResidual x y xLower xUpper yLower yUpper

end Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Pullback

end
