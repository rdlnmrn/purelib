module

import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.RationalFunctions.Multivariate.Composition
public import Purelib.RationalFunctions.Multivariate.Composition.Realization
import Purelib.RationalFunctions.Multivariate.Differential
public import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.RationalFunctions.Multivariate.Restriction
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Rational one-form pullback through original map banks

The two form coefficients retain their original vector owner. Composition
is cached separately from contraction with the supplied original Jacobian
bank. Actual quotient chain and product rules, followed by commutation of
the retained map second partials, give the signed exterior identity.
-/

public section

namespace Purelib.Geometry.Plane.Point

namespace RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Both actual original form coefficients are composed once with the original map coordinates. -/
@[expose] def composeForm (map : RationalMap) (forms : VectorData (RationalFunction 2) 2) :
    VectorData (RationalFunction 2) 2 :=
  vectorOfFn (fun component => (forms.get component).compose (Point.environment map))

/-- The supplied coefficient bank retains each actual original rational composition. -/
abbrev ComposedForm (map : RationalMap) (forms composed : VectorData (RationalFunction 2) 2) : Prop :=
  ∀ component, composed.get component = (forms.get component).compose (Point.environment map)

/-- The named composition operation satisfies its original per-entry cache contract. -/
theorem composeForm_original (map : RationalMap) (forms : VectorData (RationalFunction 2) 2) :
    ComposedForm map forms (composeForm map forms) :=
  fun component => vectorOfFn_apply _ component

/-- Contract the supplied composed form bank with the same retained first partial occurrences. -/
@[expose] def pullbackForm {map : RationalMap} (expressions : Expressions map)
    (composed : VectorData (RationalFunction 2) 2) : VectorData (RationalFunction 2) 2 :=
  vectorOfFn (fun direction => RationalFunction.add
    (RationalFunction.mul (composed.get 0) ((expressions.first.get direction).get 0))
    (RationalFunction.mul (composed.get 1) ((expressions.first.get direction).get 1)))

variable {map : RationalMap} {forms composed : VectorData (RationalFunction 2) 2}

/-- Original map and image coefficient domains define every retained composed coefficient. -/
theorem composedForm_defined (original : ComposedForm map forms composed)
    (point : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (component : Fin 2) : (composed.get component).Defined (Point.environment point) := by
  rewrite [original component]
  exact defined_compose _ _ _ (map.coordinate_defined point mapDefined)
    (defined_congr _ _ _ (map.coordinate_eval point) (formDefined component))

/-- Each supplied composed coefficient reads the same original form at the actual map image. -/
theorem composedForm_eval (original : ComposedForm map forms composed)
    (point : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (component : Fin 2) : (composed.get component).eval (Point.environment point) =
      (forms.get component).eval (Point.environment (map.eval point)) := by
  rewrite [original component, eval_compose _ _ _ (map.coordinate_defined point mapDefined)
    (defined_congr _ _ _ (map.coordinate_eval point) (formDefined component))]
  exact eval_congr _ _ _ (fun index => (map.coordinate_eval point index).symm)

/-- Both actual contracted source coefficients keep the original map and target-form domains. -/
theorem pullbackForm_defined (expressions : Expressions map) (original : ComposedForm map forms composed)
    (point : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (direction : Fin 2) : ((pullbackForm expressions composed).get direction).Defined (Point.environment point) := by
  dsimp only [pullbackForm]
  rewrite [vectorOfFn_apply]
  exact defined_add _ _ _
    (defined_mul _ _ _ (composedForm_defined original point mapDefined formDefined 0)
      (expressions.first_defined point mapDefined direction 0))
    (defined_mul _ _ _ (composedForm_defined original point mapDefined formDefined 1)
      (expressions.first_defined point mapDefined direction 1))

/-- The actual pulled coefficient contracts original image form readings with the supplied Jacobian column. -/
theorem pullbackForm_eval (expressions : Expressions map) (original : ComposedForm map forms composed)
    (point : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (direction : Fin 2) : ((pullbackForm expressions composed).get direction).eval (Point.environment point) =
      (forms.get 0).eval (Point.environment (map.eval point)) *
        ((expressions.first.get direction).get 0).eval (Point.environment point) +
      (forms.get 1).eval (Point.environment (map.eval point)) *
        ((expressions.first.get direction).get 1).eval (Point.environment point) := by
  have first := defined_mul _ _ _ (composedForm_defined original point mapDefined formDefined 0)
    (expressions.first_defined point mapDefined direction 0)
  have second := defined_mul _ _ _ (composedForm_defined original point mapDefined formDefined 1)
    (expressions.first_defined point mapDefined direction 1)
  dsimp only [pullbackForm]
  rewrite [vectorOfFn_apply, eval_add _ _ _ first second, eval_mul, eval_mul,
    composedForm_eval original point mapDefined formDefined 0,
    composedForm_eval original point mapDefined formDefined 1]
  rfl

/-- A supplied composed coefficient has the genuine chain partial in the same retained first-bank readings. -/
theorem composedForm_derivative_eval (expressions : Expressions map) (original : ComposedForm map forms composed)
    (point : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (component direction : Fin 2) :
    ((composed.get component).derivative direction).eval (Point.environment point) =
      ((forms.get component).derivative 0).eval (Point.environment (map.eval point)) *
        ((expressions.first.get direction).get 0).eval (Point.environment point) +
      ((forms.get component).derivative 1).eval (Point.environment (map.eval point)) *
        ((expressions.first.get direction).get 1).eval (Point.environment point) := by
  have first := eval_congr ((forms.get component).derivative 0) _ _
    (fun index => (map.coordinate_eval point index).symm)
  have second := eval_congr ((forms.get component).derivative 1) _ _
    (fun index => (map.coordinate_eval point index).symm)
  rewrite [original component, derivative_eval_compose _ _ _ (map.coordinate_defined point mapDefined)
    (defined_congr _ _ _ (map.coordinate_eval point) (formDefined component)) direction,
    first, second, ← expressions.first_eq direction 0, ← expressions.first_eq direction 1]
  rfl

/-- Each contracted coefficient has the genuine derivative from the original form and map second partials. -/
theorem pullbackForm_derivative_eval (expressions : Expressions map) (original : ComposedForm map forms composed)
    (point : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (outer inner : Fin 2) :
    (((pullbackForm expressions composed).get inner).derivative outer).eval (Point.environment point) =
      ((((forms.get 0).derivative 0).eval (Point.environment (map.eval point)) *
          ((expressions.first.get outer).get 0).eval (Point.environment point) +
        ((forms.get 0).derivative 1).eval (Point.environment (map.eval point)) *
          ((expressions.first.get outer).get 1).eval (Point.environment point)) *
          ((expressions.first.get inner).get 0).eval (Point.environment point) +
        (forms.get 0).eval (Point.environment (map.eval point)) *
          (((expressions.second.get outer).get inner).get 0).eval (Point.environment point)) +
      ((((forms.get 1).derivative 0).eval (Point.environment (map.eval point)) *
          ((expressions.first.get outer).get 0).eval (Point.environment point) +
        ((forms.get 1).derivative 1).eval (Point.environment (map.eval point)) *
          ((expressions.first.get outer).get 1).eval (Point.environment point)) *
          ((expressions.first.get inner).get 1).eval (Point.environment point) +
        (forms.get 1).eval (Point.environment (map.eval point)) *
          (((expressions.second.get outer).get inner).get 1).eval (Point.environment point)) := by
  have c0 := composedForm_defined original point mapDefined formDefined 0
  have c1 := composedForm_defined original point mapDefined formDefined 1
  have m0 := expressions.first_defined point mapDefined inner 0
  have m1 := expressions.first_defined point mapDefined inner 1
  dsimp only [pullbackForm]
  rewrite [vectorOfFn_apply, derivative_eval_add _ _ _ _
    (defined_mul _ _ _ c0 m0) (defined_mul _ _ _ c1 m1),
    derivative_eval_mul _ _ _ _ c0 m0, derivative_eval_mul _ _ _ _ c1 m1,
    composedForm_derivative_eval expressions original point mapDefined formDefined 0 outer,
    composedForm_derivative_eval expressions original point mapDefined formDefined 1 outer,
    composedForm_eval original point mapDefined formDefined 0,
    composedForm_eval original point mapDefined formDefined 1,
    ← expressions.second_eq outer inner 0, ← expressions.second_eq outer inner 1]
  rfl

/-- Actual rational one-form pullback commutes with the exterior derivative, including the signed Jacobian.

Both original target form partials and all original map first and second
partial occurrences remain explicit. The mixed map contributions cancel by
the actual retained mixed-partial theorem, without an orientation assumption.
-/
theorem pullbackForm_exterior_eval (expressions : Expressions map) (original : ComposedForm map forms composed)
    (point : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (targetPartials : FirstDerivatives)
    (targetOriginal : ∀ direction component, (targetPartials.get direction).get component =
      (forms.get component).derivative direction) :
    (((pullbackForm expressions composed).get 1).derivative 0).eval (Point.environment point) -
      (((pullbackForm expressions composed).get 0).derivative 1).eval (Point.environment point) =
      (((targetPartials.get 0).get 1).eval (Point.environment (map.eval point)) -
        ((targetPartials.get 1).get 0).eval (Point.environment (map.eval point))) *
          expressions.determinant.eval (Point.environment point) := by
  have first := expressions.second_commute point 0 1 0
  have second := expressions.second_commute point 0 1 1
  rewrite [pullbackForm_derivative_eval expressions original point mapDefined formDefined 0 1,
    pullbackForm_derivative_eval expressions original point mapDefined formDefined 1 0,
    first, second, targetOriginal 0 1, targetOriginal 1 0,
    expressions.determinant_eval point mapDefined, expressions.jacobian_eq]
  dsimp only [Matrix.RationalFunctions.eval, Matrix.map, Matrix.determinant]
  ring1

/-- Supplied original curl-expression caches read the same signed exterior pullback.

The source cross partials differentiate the retained contracted coefficient
bank; the target curl uses the retained target partial bank. All expression
equalities are provenance for those same original rational-function records.
-/
theorem pullbackForm_curl_eval (expressions : Expressions map) (original : ComposedForm map forms composed)
    (point : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (targetPartials : FirstDerivatives)
    (targetOriginal : ∀ direction component, (targetPartials.get direction).get component =
      (forms.get component).derivative direction)
    (sourcePartials : VectorData (RationalFunction 2) 2)
    (sourceFirst : sourcePartials.get 0 = ((pullbackForm expressions composed).get 0).derivative 1)
    (sourceSecond : sourcePartials.get 1 = ((pullbackForm expressions composed).get 1).derivative 0)
    (sourceCurl targetCurl : RationalFunction 2)
    (sourceCurl_eq : sourceCurl = RationalFunction.sub (sourcePartials.get 1) (sourcePartials.get 0))
    (targetCurl_eq : targetCurl = RationalFunction.sub
      ((targetPartials.get 0).get 1) ((targetPartials.get 1).get 0)) :
    sourceCurl.eval (Point.environment point) =
      targetCurl.eval (Point.environment (map.eval point)) *
        expressions.determinant.eval (Point.environment point) := by
  have source0 := defined_derivative 1 _ _ (pullbackForm_defined expressions original
    point mapDefined formDefined 0)
  have source1 := defined_derivative 0 _ _ (pullbackForm_defined expressions original
    point mapDefined formDefined 1)
  have target0 := defined_derivative 1 _ _ (formDefined 0)
  have target1 := defined_derivative 0 _ _ (formDefined 1)
  rewrite [targetCurl_eq, targetOriginal 0 1, targetOriginal 1 0, eval_sub _ _ _ target1 target0,
    sourceCurl_eq, sourceFirst, sourceSecond, eval_sub _ _ _ source1 source0]
  have actual := pullbackForm_exterior_eval expressions original point mapDefined formDefined
    targetPartials targetOriginal
  rewrite [targetOriginal 0 1, targetOriginal 1 0] at actual
  exact actual

/-- The genuine retained one-form pullback preserves contraction with the actual chart Jacobian.

The original composed coefficient bank and first-partial cache remain the
owners of every evaluated term. Both original map and image-form domains
justify the quotient readbacks; no invertibility, orientation, integral or
source-output relation is assumed.
-/
theorem pullbackForm_value (expressions : Expressions map) (original : ComposedForm map forms composed)
    (point velocity : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point))) :
    RationalForm.value (pullbackForm expressions composed) point velocity =
      RationalForm.value forms (map.eval point)
        (Point.Vector.transform (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian)
          velocity) := by
  dsimp only [RationalForm.value]
  rewrite [pullbackForm_eval expressions original point mapDefined formDefined 0,
    pullbackForm_eval expressions original point mapDefined formDefined 1, expressions.jacobian_eq]
  dsimp only [Point.Vector.transform, Matrix.RationalFunctions.eval, Matrix.map]
  ring1

/-- A retained physical curve coefficient is the genuine source-form contraction through its original chart.

The independent quotient curve and its actual formal differential retain
their full owners. True whole-curve position and Jacobian-velocity readings
supply the transport at the original parameter; no coefficient, admission,
output or boundary balance is supplied as a premise.
-/
theorem pullbackForm_curveCoefficient (expressions : Expressions map) (original : ComposedForm map forms composed)
    {curve : RationalCurve} (differential : curve.Differential) (time : Rational)
    (point velocity : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (position : curve.point time = (⟨(map.eval point).x, (map.eval point).y⟩ : Canonical))
    (tangent : differential.tangent time =
      (⟨(Point.Vector.transform
        (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity).x,
        (Point.Vector.transform
          (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity).y⟩ : Canonical)) :
    RationalForm.coefficient forms curve differential time =
      (⟨RationalForm.value (pullbackForm expressions composed) point velocity, 0⟩ : Canonical) := by
  dsimp only [RationalForm.coefficient]
  rewrite [position, tangent]
  apply Purelib.Data.Gaussian.Basic.ext
  · exact (pullbackForm_value expressions original point velocity mapDefined formDefined).symm
  · rfl

/-- A genuine signed chart tangent transports one original curve coefficient through the retained one-form pullback.

The original target curve and supplied differential retain their actual
parameter and denominator owner. The point and scaled tangent witnesses
come from the chart and parameter jets; the speed may be negative or zero.
The same composed form and chart partial caches determine the source
contraction, without constructing a replacement curve or programme.
-/
theorem pullbackForm_curveCoefficient_scaled
    (expressions : Expressions map) (original : ComposedForm map forms composed)
    {curve : RationalCurve} (differential : curve.Differential) (time speed : Rational)
    (point velocity : Point Rational) (mapDefined : map.Defined point)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (map.eval point)))
    (position : map.eval point = (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational))
    (tangent : Point.Vector.transform
      (Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian) velocity =
        Point.Vector.scale speed (⟨(differential.tangent time).re, (differential.tangent time).im⟩ : Point Rational)) :
    (⟨RationalForm.value (pullbackForm expressions composed) point velocity, 0⟩ : Canonical) =
      RationalForm.coefficient forms curve differential time * (⟨speed, 0⟩ : Canonical) := by
  rewrite [pullbackForm_value expressions original point velocity mapDefined formDefined, position, tangent]
  apply Data.Gaussian.Basic.ext
  · dsimp only [RationalForm.value, RationalForm.coefficient, Point.Vector.scale]
    simp only [Data.Gaussian.Basic.mul_re]
    ring1
  · change (0 : Rational) = _ * 0 + 0 * speed
    ring1

section PreparedCurve

open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition renaming Realization → ScalarComposition

variable {curve : RationalCurve} {start stop : Rational}
  (prepared : Prepared curve start stop) {map : RationalMap}
  (mapOriginal : map = prepared.rationalMap 0) (partials : FirstDerivatives)
  (partialsOriginal : FirstDerivatives.Equations map partials)
  (clearing : Source (Point.environment map))
  (forms composed : VectorData (RationalFunction 2) 2)
  (composedOriginal : ∀ component, ScalarComposition (forms.get component) clearing (composed.get component))
  (integrand : RationalFunction 2)
  (integrandOriginal : integrand = RationalFunction.add
    (RationalFunction.mul ((partials.get 0).get 0) (composed.get 0))
    (RationalFunction.mul ((partials.get 0).get 1) (composed.get 1)))
  (expression : RationalPolynomial) (expressionOriginal : expression = integrand.horizontal 0)

include mapOriginal partialsOriginal composedOriginal integrandOriginal

/-- Original curve and form domains define the retained scalar contraction before restriction. -/
private theorem curveIntegrand_defined (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (prepared.chartPoint time))) :
    integrand.Defined (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  cases mapOriginal
  have mapDefined := prepared.rationalMap_defined 0 (⟨time, 0⟩ : Point Rational) defined
  have image := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) defined
  have sourceDefined : clearing.Defined (Point.environment (⟨time, 0⟩ : Point Rational)) := mapDefined
  have inputDefined (component : Fin 2) : (forms.get component).Defined
      (fun axis => (Point.environment (prepared.rationalMap 0) axis).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))) := by
    apply RationalFunction.defined_congr _ _ _ ((prepared.rationalMap 0).coordinate_eval ⟨time, 0⟩)
    rewrite [image]
    exact formDefined component
  have composedDefined (component : Fin 2) :=
    (composedOriginal component).defined _ sourceDefined (inputDefined component)
  rewrite [integrandOriginal]
  exact RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ (partials.defined partialsOriginal _ mapDefined 0 0) (composedDefined 0))
    (RationalFunction.defined_mul _ _ _ (partials.defined partialsOriginal _ mapDefined 0 1) (composedDefined 1))

include expressionOriginal

/-- Original curve and form domains define the retained scalar coefficient restriction.

The actual first-partial bank, shared clearing, literal or guarded form
compositions, contraction and horizontal expression are supplied caches.
No map or derivative factory is repeated and no invertible Jacobian or
source admission is required.
-/
theorem curveExpression_defined (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (prepared.chartPoint time))) :
    expression.Defined ⟨time, 0⟩ := by
  rewrite [expressionOriginal]
  exact (integrand.horizontal_defined 0 time).mpr
    (curveIntegrand_defined prepared mapOriginal partials partialsOriginal clearing forms composed
      composedOriginal integrand integrandOriginal time defined formDefined)

/-- The retained scalar restriction reads the actual one-form coefficient on the same quotient curve.

The original first partials give the supplied quotient tangent. Both literal
and guarded original form-composition banks then give the scalar coefficient
without differentiating a pointwise equality or assuming source admission.
-/
theorem curveExpression_value (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (formDefined : ∀ component, (forms.get component).Defined (Point.environment (prepared.chartPoint time))) :
    expression.eval ⟨time, 0⟩ = RationalForm.coefficient forms curve prepared.differential time := by
  cases mapOriginal
  have mapDefined := prepared.rationalMap_defined 0 (⟨time, 0⟩ : Point Rational) defined
  have image := prepared.rationalMap_eval 0 (⟨time, 0⟩ : Point Rational) defined
  have sourceDefined : clearing.Defined (Point.environment (⟨time, 0⟩ : Point Rational)) := mapDefined
  have inputDefined (component : Fin 2) : (forms.get component).Defined
      (fun axis => (Point.environment (prepared.rationalMap 0) axis).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))) := by
    apply RationalFunction.defined_congr _ _ _ ((prepared.rationalMap 0).coordinate_eval ⟨time, 0⟩)
    rewrite [image]
    exact formDefined component
  have composedDefined (component : Fin 2) :=
    (composedOriginal component).defined _ sourceDefined (inputDefined component)
  have composedValue (component : Fin 2) :
      (composed.get component).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
        (forms.get component).eval (Point.environment (prepared.chartPoint time)) := by
    have value := (composedOriginal component).eval _ sourceDefined (inputDefined component)
    have actual := RationalFunction.eval_congr (forms.get component) _ _
      ((prepared.rationalMap 0).coordinate_eval (⟨time, 0⟩ : Point Rational))
    rewrite [image] at actual
    exact value.trans actual.symm
  have first := prepared.rationalMap_first_of_partials 0 partials partialsOriginal 0
    (⟨time, 0⟩ : Point Rational) defined
  change (⟨((partials.get 0).get 0).eval (Point.environment (⟨time, 0⟩ : Point Rational)),
      ((partials.get 0).get 1).eval (Point.environment (⟨time, 0⟩ : Point Rational))⟩ : Point Rational) =
    prepared.chartTangent time at first
  have x := congrArg Point.x first
  have y := congrArg Point.y first
  change ((partials.get 0).get 0).eval
    (Point.environment (⟨time, 0⟩ : Point Rational)) = (prepared.chartTangent time).x at x
  change ((partials.get 0).get 1).eval
    (Point.environment (⟨time, 0⟩ : Point Rational)) = (prepared.chartTangent time).y at y
  have integrandDefined := curveIntegrand_defined prepared rfl partials partialsOriginal clearing forms composed
    composedOriginal integrand integrandOriginal time defined formDefined
  rewrite [expressionOriginal, integrand.horizontal_eval 0 time integrandDefined]
  change (⟨integrand.eval (Point.environment (⟨time, 0⟩ : Point Rational)), 0⟩ : Canonical) = _
  rewrite [integrandOriginal, RationalFunction.eval_add _ _ _
    (RationalFunction.defined_mul _ _ _ (partials.defined partialsOriginal _ mapDefined 0 0) (composedDefined 0))
    (RationalFunction.defined_mul _ _ _ (partials.defined partialsOriginal _ mapDefined 0 1) (composedDefined 1)),
    RationalFunction.eval_mul, RationalFunction.eval_mul, composedValue 0, composedValue 1, x, y]
  rfl

end PreparedCurve

end RationalMap

end Purelib.Geometry.Plane.Point

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data renaming Vector → VectorData
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn

/-- Genuine angular quotient forms contract with the supplied image position and its actual first-jet tangent.

The original coordinate, partial, norm and form banks remain supplied caches.
Their formal equations and local denominator domains derive the contraction
for every actual signed velocity. The image operands may be retained polynomial
edge values and tangents; no image preparation, source or winding is required.
-/
theorem angularForm_value (coordinates : RationalMap) (partials : FirstDerivatives)
    (equations : FirstDerivatives.Equations coordinates partials)
    (norm : RationalFunction 2) (forms : VectorData (RationalFunction 2) 2)
    (formsOriginal : ∀ direction, forms.get direction = RationalFunction.div
      (RationalFunction.sub (RationalFunction.mul coordinates.x ((partials.get direction).get 1))
        (RationalFunction.mul coordinates.y ((partials.get direction).get 0))) norm)
    (parameter : Rational) (point velocity : Point Rational)
    (defined : coordinates.Defined point) (normDefined : norm.Defined (environment point))
    (normNonzero : norm.eval (environment point) ≠ 0)
    (normValue : norm.eval (environment point) =
      (⟨(coordinates.eval point).x, (coordinates.eval point).y⟩ : Pair Rational parameter).norm)
    (position tangent : Pair Rational parameter)
    (positionOriginal : position = ⟨(coordinates.eval point).x, (coordinates.eval point).y⟩)
    (tangentOriginal : tangent =
      ⟨velocity.x * ((partials.get 0).get 0).eval (environment point) +
          velocity.y * ((partials.get 1).get 0).eval (environment point),
        velocity.x * ((partials.get 0).get 1).eval (environment point) +
          velocity.y * ((partials.get 1).get 1).eval (environment point)⟩) :
    RationalForm.value forms point velocity = Differential.eta position tangent := by
  have component (direction : Fin 2) : (forms.get direction).eval (environment point) =
      ((coordinates.eval point).x * ((partials.get direction).get 1).eval (environment point) -
        (coordinates.eval point).y * ((partials.get direction).get 0).eval (environment point)) /
          norm.eval (environment point) := by
    have first := partials.defined equations point defined direction 0
    have last := partials.defined equations point defined direction 1
    rewrite [formsOriginal direction]
    dsimp only [RationalMap.eval]
    rewrite [RationalFunction.eval_div _ _ _ normDefined normNonzero,
      RationalFunction.eval_sub _ _ _ (RationalFunction.defined_mul _ _ _ defined.1 last)
        (RationalFunction.defined_mul _ _ _ defined.2 first),
      RationalFunction.eval_mul, RationalFunction.eval_mul]
    rfl
  dsimp only [RationalForm.value]
  rewrite [component 0, component 1, normValue, positionOriginal, tangentOriginal]
  dsimp only [Differential.eta]
  simp only [Field.div_eq_mul_inv_direct]
  ring1

end Purelib.Geometry.Plane.Point.RationalMap

end

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

section Contraction

variable {map : RationalMap} (partials : FirstDerivatives)
  (partialsOriginal : FirstDerivatives.Equations map partials)
  (composed : VectorData (RationalFunction 2) 2) (direction : Fin 2)
  (integrand : RationalFunction 2)
  (integrandOriginal : integrand = RationalFunction.add
    (RationalFunction.mul ((partials.get direction).get 0) (composed.get 0))
    (RationalFunction.mul ((partials.get direction).get 1) (composed.get 1)))

include partialsOriginal integrandOriginal

/-- Original map and composed-form domains define their retained directional contraction.

The actual first-partial and composed coefficient tables remain operands.
No composition, map or derivative factory is evaluated by the readback.
-/
theorem contractedForm_defined (point : Point Rational) (mapDefined : map.Defined point)
    (composedDefined : ∀ component, (composed.get component).Defined (Point.environment point)) :
    integrand.Defined (Point.environment point) := by
  rewrite [integrandOriginal]
  exact defined_add _ _ _
    (defined_mul _ _ _ (partials.defined partialsOriginal point mapDefined direction 0) (composedDefined 0))
    (defined_mul _ _ _ (partials.defined partialsOriginal point mapDefined direction 1) (composedDefined 1))

/-- A retained contraction reads the actual form on a supplied original curve and first jet.

The composed coefficient readings, actual map point and genuine tangent
identify the same scalar expression. No equality of coefficient tables,
source programmes or output meanings is inferred from point equality.
-/
theorem contractedForm_value (forms : VectorData (RationalFunction 2) 2)
    (point : Point Rational) (mapDefined : map.Defined point)
    (composedDefined : ∀ component, (composed.get component).Defined (Point.environment point))
    (composedValue : ∀ component, (composed.get component).eval (Point.environment point) =
      (forms.get component).eval (Point.environment (map.eval point)))
    {curve : RationalCurve} (differential : curve.Differential) (time : Rational)
    (position : curve.point time = (⟨(map.eval point).x, (map.eval point).y⟩ : Canonical))
    (tangent : differential.tangent time =
      (⟨((partials.get direction).get 0).eval (Point.environment point),
        ((partials.get direction).get 1).eval (Point.environment point)⟩ : Canonical)) :
    (⟨integrand.eval (Point.environment point), 0⟩ : Canonical) =
      RationalForm.coefficient forms curve differential time := by
  rewrite [integrandOriginal, eval_add _ _ _
    (defined_mul _ _ _ (partials.defined partialsOriginal point mapDefined direction 0) (composedDefined 0))
    (defined_mul _ _ _ (partials.defined partialsOriginal point mapDefined direction 1) (composedDefined 1)),
    eval_mul, eval_mul, composedValue 0, composedValue 1]
  dsimp only [RationalForm.coefficient]
  rewrite [position, tangent]
  rfl

end Contraction

namespace Horizontal

variable {map : RationalMap} {ordinate : Rational} (horizontal : Horizontal map ordinate)
  (partials : FirstDerivatives) (partialsOriginal : FirstDerivatives.Equations map partials)
  (composed : VectorData (RationalFunction 2) 2) (integrand : RationalFunction 2)
  (integrandOriginal : integrand = RationalFunction.add
    (RationalFunction.mul ((partials.get 0).get 0) (composed.get 0))
    (RationalFunction.mul ((partials.get 0).get 1) (composed.get 1)))
  (expression : RationalPolynomial) (expressionOriginal : expression = integrand.horizontal ordinate)

include partialsOriginal integrandOriginal expressionOriginal

/-- The original horizontal coefficient restriction is defined on the retained map and form domains.

The quotient curve's own denominator exclusion supplies the map domain
through the original product-denominator law. The restriction table and
both composed coefficients retain their original owners.
-/
theorem formExpression_defined (time : Rational) (defined : horizontal.curve.denominatorAt time ≠ 0)
    (composedDefined : ∀ component, (composed.get component).Defined
      (Point.environment (⟨time, ordinate⟩ : Point Rational))) : expression.Defined ⟨time, 0⟩ := by
  rewrite [expressionOriginal]
  exact (integrand.horizontal_defined ordinate time).mpr
    (contractedForm_defined partials partialsOriginal composed 0 integrand integrandOriginal
      (⟨time, ordinate⟩ : Point Rational) ((horizontal.defined_iff time).mp defined) composedDefined)

/-- The same retained horizontal restriction reads the genuine coefficient on its original quotient curve.

The original point and formal-derivative readbacks supply the first jet.
Only the supplied contraction and restriction tables are evaluated; no
prepared-map identity, new derivative bank or source observation is needed.
-/
theorem formExpression_value (forms : VectorData (RationalFunction 2) 2)
    (differential : horizontal.curve.Differential) (time : Rational)
    (defined : horizontal.curve.denominatorAt time ≠ 0)
    (composedDefined : ∀ component, (composed.get component).Defined
      (Point.environment (⟨time, ordinate⟩ : Point Rational)))
    (composedValue : ∀ component, (composed.get component).eval
      (Point.environment (⟨time, ordinate⟩ : Point Rational)) =
        (forms.get component).eval (Point.environment (map.eval (⟨time, ordinate⟩ : Point Rational)))) :
    expression.eval ⟨time, 0⟩ = RationalForm.coefficient forms horizontal.curve differential time := by
  have mapDefined := (horizontal.defined_iff time).mp defined
  have integrandDefined := contractedForm_defined partials partialsOriginal composed 0 integrand integrandOriginal
    (⟨time, ordinate⟩ : Point Rational) mapDefined composedDefined
  rewrite [expressionOriginal, integrand.horizontal_eval ordinate time integrandDefined]
  exact contractedForm_value partials partialsOriginal composed 0 integrand integrandOriginal forms
    (⟨time, ordinate⟩ : Point Rational) mapDefined composedDefined composedValue differential time
    (horizontal.point time mapDefined)
    (horizontal.tangent_of_partials differential partials partialsOriginal time mapDefined)

end Horizontal

end Purelib.Geometry.Plane.Point.RationalMap

end

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Horizontal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- A retained finite rational identity reads the physical form coefficient on the same guarded quotient curve.

The saved scalar expression keeps its own original denominator domain.
The original map first jets and composed-form guards separately define the
literal contraction; finite cross-product identity then identifies only
their readings. No curve, derivative bank, composition, restriction table,
programme or observer is reconstructed, and neither domain is inferred
from equality of rational expressions.
-/
theorem formExpression_value_of_identity
    {map : RationalMap} {ordinate : Rational} (horizontal : Horizontal map ordinate)
    (partials : FirstDerivatives) (partialsOriginal : FirstDerivatives.Equations map partials)
    (forms composed : VectorData (RationalFunction 2) 2)
    (literal : RationalFunction 2)
    (literalOriginal : literal = RationalFunction.add
      (RationalFunction.mul ((partials.get 0).get 0) (composed.get 0))
      (RationalFunction.mul ((partials.get 0).get 1) (composed.get 1)))
    (saved : RationalFunction 2) (identity : saved.Identity literal)
    (expression : RationalPolynomial) (expressionOriginal : expression = saved.horizontal ordinate)
    (differential : horizontal.curve.Differential) (time : Rational)
    (defined : horizontal.curve.denominatorAt time ≠ 0)
    (expressionDefined : expression.Defined ⟨time, 0⟩)
    (composedDefined : ∀ component, (composed.get component).Defined
      (Point.environment (⟨time, ordinate⟩ : Point Rational)))
    (composedValue : ∀ component, (composed.get component).eval
      (Point.environment (⟨time, ordinate⟩ : Point Rational)) =
        (forms.get component).eval (Point.environment (map.eval (⟨time, ordinate⟩ : Point Rational)))) :
    expression.eval ⟨time, 0⟩ = RationalForm.coefficient forms horizontal.curve differential time := by
  have mapDefined := (horizontal.defined_iff time).mp defined
  have originalDefined : saved.Defined (Point.environment (⟨time, ordinate⟩ : Point Rational)) :=
    (saved.horizontal_defined ordinate time).mp (expressionOriginal ▸ expressionDefined)
  have literalDefined := contractedForm_defined partials partialsOriginal composed 0 literal literalOriginal
    (⟨time, ordinate⟩ : Point Rational) mapDefined composedDefined
  have same := identity.eval (Point.environment (⟨time, ordinate⟩ : Point Rational)) originalDefined literalDefined
  have restricted := saved.horizontal_eval ordinate time originalDefined
  rewrite [← expressionOriginal] at restricted
  exact restricted.trans ((congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) same).trans
    (contractedForm_value partials partialsOriginal composed 0 literal literalOriginal forms
      (⟨time, ordinate⟩ : Point Rational) mapDefined composedDefined composedValue differential time
      (horizontal.point time mapDefined)
      (horizontal.tangent_of_partials differential partials partialsOriginal time mapDefined)))

end Purelib.Geometry.Plane.Point.RationalMap.Horizontal

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- An actual retained prepared composition reads its original one-form pullback coefficient.

The source preparation, guarded target map, Horizontal and Differential
remain the supplied cache owners. Their actual denominator domains and
first banks derive both point and jet witnesses. The same retained form
composition gives the coefficient equality without a supplied curve
correspondence, admission or source balance. No invertibility is required.
-/
theorem pullbackForm_compositionCoefficient
    {curve : RationalCurve} {start stop : Rational} {prepared : Prepared curve start stop} {map : RationalMap}
    (value : prepared.Composition map) (expressions : Expressions map)
    (sourceFirst : FirstDerivatives) (sourceEquations : FirstDerivatives.Equations value.coordinates.val sourceFirst)
    (targetFirst : FirstDerivatives) (targetEquations : FirstDerivatives.Equations value.actual.1 targetFirst)
    (forms composed : VectorData (RationalFunction 2) 2) (original : ComposedForm map forms composed)
    (time : Rational) (sourceDefined : curve.denominatorAt time ≠ 0)
    (mapDefined : map.Defined (prepared.chartPoint time))
    (formsDefined : ∀ component,
      (forms.get component).Defined (Point.environment (map.eval (prepared.chartPoint time)))) :
    RationalForm.coefficient forms value.target.curve value.differential time =
      RationalForm.coefficient (pullbackForm expressions composed) curve prepared.differential time := by
  have point := value.target.point time (value.result_defined time sourceDefined mapDefined)
  rewrite [value.result_eval time sourceDefined mapDefined] at point
  have jet := value.tangent expressions.first expressions.first_eq sourceFirst sourceEquations
    targetFirst targetEquations time sourceDefined mapDefined
  have tangent : value.differential.tangent time =
      (⟨(Point.Vector.transform
          (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time)) expressions.jacobian)
          (prepared.chartTangent time)).x,
        (Point.Vector.transform
          (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time)) expressions.jacobian)
          (prepared.chartTangent time)).y⟩ : Canonical) := by
    rewrite [expressions.jacobian_eq]
    exact Canonical.ext (congrArg Point.x jet) (congrArg Point.y jet)
  exact pullbackForm_curveCoefficient expressions original value.differential time
    (prepared.chartPoint time) (prepared.chartTangent time) mapDefined formsDefined point tangent

end Purelib.Geometry.Plane.Point.RationalMap

end
