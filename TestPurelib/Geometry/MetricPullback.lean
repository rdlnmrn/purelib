module

import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field.Pullback.Compatibility
meta import Purelib.Geometry.Plane.Metric.Field.Pullback.Compatibility
meta import Purelib.Geometry.Plane.Metric.Field.Constant
meta import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Geometry.Plane.Metric.Connection.Pullback
import Purelib.Geometry.Plane.Metric.Connection
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Curvature
import Purelib.Geometry.Plane.Metric.Curvature.Pullback
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Geometry.Surfaces.Atlas
import Purelib.Geometry.Space.Sphere.Stereographic.Coverage
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.LinearAlgebra.Coordinates3.Vector.Rational

/-!
# Varying metric pullback along an actual rational non-affine map

The original map `u=x²`, `v=y/x` retains its actual coordinate denominator.
The original target metric has coefficients `1+u²`, `v`, `2+v²`.
At `(2,3)`, the source metric reads the same original transposed-Jacobian
product and its determinant retains the square of the signed Jacobian factor.
-/

namespace TestPurelib.Geometry.MetricPullback

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The original non-affine map retains its actual polynomial and quotient coordinate owners. -/
private def map : RationalMap :=
  ⟨RationalFunction.ofPolynomial (Sparse.pow (Sparse.atom 0) 2), ⟨Sparse.atom 1, Sparse.atom 0⟩⟩

/-- The original source point. -/
private def point : Point Rational := ⟨2, 3⟩

/-- Both original map coordinate denominator witnesses hold at the same source point. -/
private theorem map_defined : map.Defined point := by decide

/-- The same original map image has its actual rational coordinates. -/
private theorem image_value : map.eval point = ⟨4, 3 / 2⟩ := by decide

/-- The original map expression bank retains all actual partial and Jacobian caches. -/
private def expressions := RationalMap.Expressions.ofMap map

/-- The actual Jacobian is read from that same original coordinate partial bank. -/
private theorem jacobian_value : Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian =
    ⟨4, 0, -3 / 4, 1 / 2⟩ := by
  rewrite [expressions.jacobian_eq]
  apply Matrix.ext
  · change ((expressions.first.get 0).get 0).eval (Point.environment point) = _
    rewrite [expressions.first_eq, Point.environment_zero]
    decide
  · change ((expressions.first.get 1).get 0).eval (Point.environment point) = _
    rewrite [expressions.first_eq, Point.environment_zero]
    decide
  · change ((expressions.first.get 0).get 1).eval (Point.environment point) = _
    rewrite [expressions.first_eq, Point.environment_one]
    decide
  · change ((expressions.first.get 1).get 1).eval (Point.environment point) = _
    rewrite [expressions.first_eq, Point.environment_one]
    decide

/-- The original coordinate domains and actual signed Jacobian determinant admit this source point. -/
private theorem map_admitted : expressions.Admitted point := by
  constructor
  · exact map_defined
  · rewrite [expressions.determinant_eval point map_defined, jacobian_value]
    decide

/-- The original point data retains the same image, Jacobian, inverse and actual Jacobian partials. -/
private def data := RationalMap.Differential.ofPoint expressions point map_admitted

/-- The original varying target metric retains its own coefficient numerator and denominator owners. -/
private def metric : Field :=
  ⟨RationalFunction.ofPolynomial (Sparse.add (Sparse.constant 1) (Sparse.pow (Sparse.atom 0) 2)),
    RationalFunction.ofPolynomial (Sparse.atom 1),
    RationalFunction.ofPolynomial (Sparse.add (Sparse.constant 2) (Sparse.pow (Sparse.atom 1) 2))⟩

/-- The original target metric domains and positivity hold at the same actual original map image. -/
private theorem metric_admitted : metric.Admitted data.image := by
  rewrite [data.image_eq, image_value]
  decide

/-- The actual varying source metric retains both original owners and the same original Jacobian bank. -/
private def pullback := Field.Pullback.ofMap metric expressions

/-- Original target admission and original map invertibility construct the actual source metric admission. -/
example : pullback.source.Admitted point := pullback.source_admitted data metric_admitted

/-- The actual varying source Gram matrix reads the same original transposed-Jacobian product. -/
private theorem source_matrix : (pullback.source.formAt point).matrix =
    ⟨Fraction.Cast.fromInt 16985 / Fraction.Cast.fromInt 64,
      Fraction.Cast.fromInt 45 / Fraction.Cast.fromInt 32,
      Fraction.Cast.fromInt 45 / Fraction.Cast.fromInt 32,
      Fraction.Cast.fromInt 17 / Fraction.Cast.fromInt 16⟩ := by
  have target : metric.Defined (map.eval point) := (data.image_eq ▸ metric_admitted).1
  rewrite [pullback.source_form point map_defined target, jacobian_value, image_value]
  decide

/-- The same source determinant cache retains the actual square of its original signed Jacobian factor. -/
example : (pullback.source.formAt point).determinant = Fraction.Cast.fromInt 280 := by
  have target : metric.Defined (map.eval point) := (data.image_eq ▸ metric_admitted).1
  rewrite [pullback.source_determinant point map_defined target,
    expressions.determinant_eval point map_defined, jacobian_value, image_value]
  decide

/-- The original map second partial bank gives the actual first Jacobian variation. -/
private theorem jacobian_variation :
    Matrix.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 0) =
      ⟨2, 0, 3 / 4, -1 / 4⟩ := by
  rewrite [expressions.jacobianDerivatives_eq]
  apply Matrix.ext
  · change (((expressions.second.get 0).get 0).get 0).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_zero]
    decide
  · change (((expressions.second.get 0).get 1).get 0).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_zero]
    decide
  · change (((expressions.second.get 0).get 0).get 1).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_one]
    decide
  · change (((expressions.second.get 0).get 1).get 1).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_one]
    decide

/-- The same original target coefficient variation is read at the actual map image. -/
private theorem target_first : metric.derivative (map.eval point) 0 = ⟨8, 0, 0, 0⟩ := by
  rewrite [image_value]
  decide

/-- The other original target coefficient variation is read at that same map image. -/
private theorem target_second : metric.derivative (map.eval point) 1 = ⟨0, 1, 1, 3⟩ := by
  rewrite [image_value]
  decide

/-- The original admitted source metric has its retained actual first and second partial bank. -/
private def sourceData := Field.Differential.ofPoint (Field.Expressions.ofMetric pullback.source) point
  (pullback.source_admitted data metric_admitted)

/-- The actual original source partial reads the derived Jacobian and target product variation. -/
example : sourceData.first.get 0 =
    ⟨Fraction.Cast.fromInt 50365 / Fraction.Cast.fromInt 64,
      Fraction.Cast.fromInt 111 / Fraction.Cast.fromInt 64,
      Fraction.Cast.fromInt 111 / Fraction.Cast.fromInt 64, -13 / 8⟩ := by
  have target : metric.Defined (map.eval point) := (data.image_eq ▸ metric_admitted).1
  have first := congrArg Matrix.a jacobian_value
  have second := congrArg Matrix.c jacobian_value
  rewrite [expressions.jacobian_eq] at first second
  change ((expressions.first.get 0).get 0).eval (Point.environment point) = 4 at first
  change ((expressions.first.get 0).get 1).eval (Point.environment point) = -3 / 4 at second
  have imageMetric : (metric.formAt (map.eval point)).matrix = ⟨17, 3 / 2, 3 / 2, 17 / 4⟩ := by
    rewrite [image_value]
    decide
  rewrite [sourceData.first_original, pullback.source_derivative point map_defined target,
    pullback.composed_derivative point map_defined target, target_first, target_second,
    first, second, jacobian_variation, jacobian_value, pullback.composed_eq,
    metric.compose_matrix map point map_defined target, imageMetric]
  decide

/-- The optional actual third map expression refinement retains the same original Jacobian partial bank. -/
private def third := RationalMap.ThirdDerivatives.ofExpressions expressions

/-- The optional original third point cache retains this same original admitted map differential. -/
private def thirdData := RationalMap.ThirdDerivatives.Values.ofPoint third data

/-- The actual original map third partials give the repeated first-coordinate Jacobian variation. -/
private theorem jacobian_secondVariation :
    Matrix.RationalFunctions.eval (Point.environment point) ((third.partials.get 0).get 0) =
      ⟨0, 0, -9 / 8, 1 / 4⟩ := by
  rewrite [third.partials_eq, expressions.jacobianDerivatives_eq]
  apply Matrix.ext
  · change ((((expressions.second.get 0).get 0).get 0).derivative 0).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_zero]
    decide
  · change ((((expressions.second.get 0).get 1).get 0).derivative 0).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_zero]
    decide
  · change ((((expressions.second.get 0).get 0).get 1).derivative 0).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_one]
    decide
  · change ((((expressions.second.get 0).get 1).get 1).derivative 0).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_one]
    decide

/-- The same original third point cache reads its exact retained symbolic bank at its original point. -/
example : (thirdData.partials.get 0).get 0 = ⟨0, 0, -9 / 8, 1 / 4⟩ :=
  (thirdData.partials_eq 0 0).trans jacobian_secondVariation

/-- The original composed target metric first variation reads its same original target and map banks. -/
private theorem composed_first : pullback.composed.derivative point 0 = ⟨32, -3 / 4, -3 / 4, -9 / 4⟩ := by
  have target : metric.Defined (map.eval point) := (data.image_eq ▸ metric_admitted).1
  have first := congrArg Matrix.a jacobian_value
  have second := congrArg Matrix.c jacobian_value
  rewrite [expressions.jacobian_eq] at first second
  change ((expressions.first.get 0).get 0).eval (Point.environment point) = 4 at first
  change ((expressions.first.get 0).get 1).eval (Point.environment point) = -3 / 4 at second
  rewrite [pullback.composed_derivative point map_defined target 0, target_first, target_second, first, second]
  decide

/-- The original composed target metric second variation reads the actual Hessian and retained map second bank. -/
private theorem composed_second : pullback.composed.secondDerivative point 0 0 =
    ⟨Fraction.Cast.fromInt 48, 3 / 4, 3 / 4, 27 / 8⟩ := by
  have target : metric.Defined (map.eval point) := (data.image_eq ▸ metric_admitted).1
  have first := congrArg Matrix.a jacobian_value
  have second := congrArg Matrix.c jacobian_value
  rewrite [expressions.jacobian_eq] at first second
  change ((expressions.first.get 0).get 0).eval (Point.environment point) = 4 at first
  change ((expressions.first.get 0).get 1).eval (Point.environment point) = -3 / 4 at second
  have mixedFirst := congrArg Matrix.a jacobian_variation
  have mixedSecond := congrArg Matrix.c jacobian_variation
  rewrite [expressions.jacobianDerivatives_eq] at mixedFirst mixedSecond
  change (((expressions.second.get 0).get 0).get 0).eval (Point.environment point) = 2 at mixedFirst
  change (((expressions.second.get 0).get 0).get 1).eval (Point.environment point) = 3 / 4 at mixedSecond
  have xx : metric.secondDerivative (map.eval point) 0 0 = ⟨2, 0, 0, 0⟩ := by
    rewrite [image_value]
    decide
  have yx : metric.secondDerivative (map.eval point) 1 0 = ⟨0, 0, 0, 0⟩ := by
    rewrite [image_value]
    decide
  have xy : metric.secondDerivative (map.eval point) 0 1 = ⟨0, 0, 0, 0⟩ := by
    rewrite [image_value]
    decide
  have yy : metric.secondDerivative (map.eval point) 1 1 = ⟨0, 0, 0, 2⟩ := by
    rewrite [image_value]
    decide
  rewrite [pullback.composed_secondDerivative, metric.compose_secondDerivative expressions point map_defined target,
    first, second, mixedFirst, mixedSecond, target_first, target_second, xx, yx, xy, yy]
  apply Matrix.ext <;> decide

/-- The actual retained source second bank reads the full original non-affine Gram product variation. -/
example : (sourceData.second.get 0).get 0 =
    ⟨Fraction.Cast.fromInt 247477 / Fraction.Cast.fromInt 128,
      Fraction.Cast.fromInt (-453) / Fraction.Cast.fromInt 64,
      Fraction.Cast.fromInt (-453) / Fraction.Cast.fromInt 64, 57 / 16⟩ := by
  have target : metric.Defined (map.eval point) := (data.image_eq ▸ metric_admitted).1
  have imageMetric : (metric.formAt (map.eval point)).matrix = ⟨17, 3 / 2, 3 / 2, 17 / 4⟩ := by
    rewrite [image_value]
    decide
  rewrite [sourceData.second_original, pullback.source_secondDerivative third point map_defined target,
    jacobian_value, jacobian_variation, jacobian_secondVariation, composed_first, composed_second]
  dsimp only [Gram.pullbackSecondVariation]
  have composedMatrix : (pullback.composed.formAt point).matrix = ⟨17, 3 / 2, 3 / 2, 17 / 4⟩ := by
    change pullback.composed.coefficientMatrix point = _
    rewrite [pullback.composed_eq, metric.compose_matrix map point map_defined target, imageMetric]
    rfl
  rewrite [composedMatrix]
  apply Matrix.ext <;> decide +kernel

/-- The original target metric differential retains its actual admitted map image and original partial bank. -/
private def targetData := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) data.image metric_admitted

/-- Every original source second cache consumes these same original admitted map, target and third point banks. -/
example (outer inner : Fin 2) : (sourceData.second.get outer).get inner =
    targetData.form.pullbackSecondVariation data.jacobian (data.derivatives.get outer)
      (data.derivatives.get inner) ((thirdData.partials.get outer).get inner)
      (targetData.firstVariation (data.coordinateDerivative outer))
      (targetData.firstVariation (data.coordinateDerivative inner))
      (targetData.secondVariation (data.coordinateDerivative outer) (data.coordinateDerivative inner)
        (data.coordinateSecondDerivative outer inner)) :=
  pullback.source_second data third thirdData targetData sourceData outer inner

/-- The actual original target Levi–Civita coefficients consume that same retained target differential. -/
private def targetConnection := Connection.ofDifferential targetData

/-- The actual original source Levi–Civita coefficients consume the same retained source differential. -/
private def sourceConnection := Connection.ofDifferential sourceData

/-- Both actual source coordinate forms read the derived transformation of the same original target connection. -/
example :
    Connection.formMatrix (sourceConnection.coefficients.get 0) (sourceConnection.coefficients.get 1) 0 =
        Connection.pullbackForm data targetConnection 0 ∧
      Connection.formMatrix (sourceConnection.coefficients.get 0) (sourceConnection.coefficients.get 1) 1 =
        Connection.pullbackForm data targetConnection 1 :=
  Connection.pullback_forms pullback data targetConnection sourceConnection

/-- The same original target Gram cache has its exact actual map-image matrix. -/
private theorem target_matrix : targetData.form.matrix = ⟨17, 3 / 2, 3 / 2, 17 / 4⟩ := by
  rewrite [targetData.form_eq, data.image_eq, image_value]
  decide

/-- The actual retained target inverse consumes that same original Gram determinant and matrix. -/
private theorem target_inverse : targetData.inverse =
    ⟨Fraction.Cast.fromInt 17 / Fraction.Cast.fromInt 280,
      Fraction.Cast.fromInt (-3) / Fraction.Cast.fromInt 140,
      Fraction.Cast.fromInt (-3) / Fraction.Cast.fromInt 140,
      Fraction.Cast.fromInt 17 / Fraction.Cast.fromInt 70⟩ := by
  rewrite [targetData.inverse_eq]
  dsimp only [Gram.inverse]
  rewrite [targetData.form.determinant_eq, target_matrix]
  decide

/-- The original target first coordinate cache reads its same original coefficient partial at the retained image. -/
private theorem target_first_cache : targetData.first.get 0 = ⟨8, 0, 0, 0⟩ :=
  (targetData.first_original 0).trans
    ((congrArg (fun image => metric.derivative image 0) data.image_eq).trans target_first)

/-- The original target second coordinate cache reads its same original coefficient partial at that retained image. -/
private theorem target_second_cache : targetData.first.get 1 = ⟨0, 1, 1, 3⟩ :=
  (targetData.first_original 1).trans
    ((congrArg (fun image => metric.derivative image 1) data.image_eq).trans target_second)

/-- The original target first raised coefficient matrix reads its actual inverse and Koszul caches. -/
private theorem target_coefficients_first : targetConnection.coefficients.get 0 =
    ⟨Fraction.Cast.fromInt 17 / Fraction.Cast.fromInt 70, 0, 0,
      Fraction.Cast.fromInt 1 / Fraction.Cast.fromInt 35⟩ := by
  rewrite [targetConnection.coefficients_eq]
  change Matrix.add (Matrix.scalarScale targetData.inverse.a (targetConnection.lowered.get 0))
    (Matrix.scalarScale targetData.inverse.b (targetConnection.lowered.get 1)) = _
  rewrite [targetConnection.lowered_eq 0, targetConnection.lowered_eq 1]
  dsimp only [Connection.firstKind]
  rewrite [target_first_cache, target_second_cache, target_inverse]
  decide

/-- The second original target raised coefficient matrix reads those same retained inverse and Koszul caches. -/
private theorem target_coefficients_second : targetConnection.coefficients.get 1 =
    ⟨Fraction.Cast.fromInt (-3) / Fraction.Cast.fromInt 35, 0, 0,
      Fraction.Cast.fromInt 12 / Fraction.Cast.fromInt 35⟩ := by
  rewrite [targetConnection.coefficients_eq]
  change Matrix.add (Matrix.scalarScale targetData.inverse.c (targetConnection.lowered.get 0))
    (Matrix.scalarScale targetData.inverse.d (targetConnection.lowered.get 1)) = _
  rewrite [targetConnection.lowered_eq 0, targetConnection.lowered_eq 1]
  dsimp only [Connection.firstKind]
  rewrite [target_first_cache, target_second_cache, target_inverse]
  decide

/-- The actual non-affine source Levi–Civita form has its exact transformed original-cache coefficients. -/
example : Connection.formMatrix (sourceConnection.coefficients.get 0) (sourceConnection.coefficients.get 1) 0 =
    ⟨Fraction.Cast.fromInt 661 / Fraction.Cast.fromInt 448,
      Fraction.Cast.fromInt (-3) / Fraction.Cast.fromInt 1120,
      Fraction.Cast.fromInt 1215 / Fraction.Cast.fromInt 896,
      Fraction.Cast.fromInt (-341) / Fraction.Cast.fromInt 448⟩ := by
  rewrite [(Connection.pullback_forms pullback data targetConnection sourceConnection).1]
  dsimp only [Connection.pullbackForm, Connection.covariantJacobian, Connection.composedForm,
    RationalMap.Differential.coordinateDerivative, Connection.formMatrix]
  rewrite [target_coefficients_first, target_coefficients_second,
    data.inverse_eq, data.factor_eq, data.derivatives_eq 0,
    data.jacobian_eq, jacobian_value, jacobian_variation]
  decide

/-- The original target connection expression bank consumes the same retained target metric partials. -/
private def targetExpressions := Connection.Expressions.ofPartials targetData.expressions

/-- The actual target connection derivative cache retains that same original expression and point bank. -/
private def targetDifferential := Connection.Differential.ofConnection targetExpressions targetData rfl targetConnection

/-- The same original target second cache reads its repeated first partial at its actual retained image. -/
private theorem target_xx_cache : (targetData.second.get 0).get 0 = ⟨2, 0, 0, 0⟩ := by
  have value : metric.secondDerivative (map.eval point) 0 0 = ⟨2, 0, 0, 0⟩ := by
    rewrite [image_value]
    decide
  exact (targetData.second_original 0 0).trans
    ((congrArg (fun image => metric.secondDerivative image 0 0) data.image_eq).trans value)

/-- The same original target second cache reads its mixed partial at its actual retained image. -/
private theorem target_xy_cache : (targetData.second.get 0).get 1 = ⟨0, 0, 0, 0⟩ := by
  have value : metric.secondDerivative (map.eval point) 0 1 = ⟨0, 0, 0, 0⟩ := by
    rewrite [image_value]
    decide
  exact (targetData.second_original 0 1).trans
    ((congrArg (fun image => metric.secondDerivative image 0 1) data.image_eq).trans value)

/-- The actual target connection form derivatives are determined by the same original second metric bank.

The explicit candidate matrices have torsion and the actual differentiated
metric contractions. Uniqueness through the original target inverse cache
identifies them with the retained rational coefficient derivative bank.
-/
private theorem target_derivatives_first : targetDifferential.formDerivative 0 0 =
    ⟨Fraction.Cast.fromInt (-561) / Fraction.Cast.fromInt 9800, 0,
      Fraction.Cast.fromInt 99 / Fraction.Cast.fromInt 4900, 0⟩ ∧
    targetDifferential.formDerivative 0 1 =
    ⟨0, Fraction.Cast.fromInt (-17) / Fraction.Cast.fromInt 1225,
      0, Fraction.Cast.fromInt 6 / Fraction.Cast.fromInt 1225⟩ := by
  let first : Matrix Rational :=
    ⟨Fraction.Cast.fromInt (-561) / Fraction.Cast.fromInt 9800, 0,
      Fraction.Cast.fromInt 99 / Fraction.Cast.fromInt 4900, 0⟩
  let second : Matrix Rational :=
    ⟨0, Fraction.Cast.fromInt (-17) / Fraction.Cast.fromInt 1225,
      0, Fraction.Cast.fromInt 6 / Fraction.Cast.fromInt 1225⟩
  apply targetDifferential.formDerivatives_eq_of_compatible 0 first second rfl rfl
  · rewrite [target_xx_cache, targetDifferential.forms_eq 0, target_coefficients_first,
      target_coefficients_second, target_matrix, target_first_cache]
    decide
  · rewrite [target_xy_cache, targetDifferential.forms_eq 1, target_coefficients_first,
      target_coefficients_second, target_matrix, target_first_cache]
    decide

/-- The same original target second cache reads its repeated second partial at its retained image. -/
private theorem target_yy_cache : (targetData.second.get 1).get 1 = ⟨0, 0, 0, 2⟩ := by
  have value : metric.secondDerivative (map.eval point) 1 1 = ⟨0, 0, 0, 2⟩ := by
    rewrite [image_value]
    decide
  exact (targetData.second_original 1 1).trans
    ((congrArg (fun image => metric.secondDerivative image 1 1) data.image_eq).trans value)

/-- The other actual target form derivatives consume the same original second metric and connection banks. -/
private theorem target_derivatives_second : targetDifferential.formDerivative 1 0 =
    ⟨Fraction.Cast.fromInt 6 / Fraction.Cast.fromInt 1225, 0,
      Fraction.Cast.fromInt 2 / Fraction.Cast.fromInt 1225, 0⟩ ∧
    targetDifferential.formDerivative 1 1 =
    ⟨0, Fraction.Cast.fromInt (-24) / Fraction.Cast.fromInt 1225,
      0, Fraction.Cast.fromInt (-8) / Fraction.Cast.fromInt 1225⟩ := by
  let first : Matrix Rational :=
    ⟨Fraction.Cast.fromInt 6 / Fraction.Cast.fromInt 1225, 0,
      Fraction.Cast.fromInt 2 / Fraction.Cast.fromInt 1225, 0⟩
  let second : Matrix Rational :=
    ⟨0, Fraction.Cast.fromInt (-24) / Fraction.Cast.fromInt 1225,
      0, Fraction.Cast.fromInt (-8) / Fraction.Cast.fromInt 1225⟩
  apply targetDifferential.formDerivatives_eq_of_compatible 1 first second rfl rfl
  · have value : (targetData.second.get 1).get 0 = ⟨0, 0, 0, 0⟩ := by
      have original : metric.secondDerivative (map.eval point) 1 0 = ⟨0, 0, 0, 0⟩ := by
        rewrite [image_value]
        decide
      exact (targetData.second_original 1 0).trans
        ((congrArg (fun image => metric.secondDerivative image 1 0) data.image_eq).trans original)
    rewrite [value, targetDifferential.forms_eq 0, target_coefficients_first,
      target_coefficients_second, target_matrix, target_second_cache]
    decide
  · rewrite [target_yy_cache, targetDifferential.forms_eq 1, target_coefficients_first,
      target_coefficients_second, target_matrix, target_second_cache]
    decide

/-- The original source connection expression bank consumes the same retained actual source metric partials. -/
private def sourceExpressions := Connection.Expressions.ofPartials sourceData.expressions

/-- The actual source derivative cache retains that same original expression, point and constructed connection. -/
private def sourceDifferential := Connection.Differential.ofConnection sourceExpressions sourceData rfl sourceConnection

/-- Both actual non-affine source form derivatives consume the original target, map and third point banks. -/
example (outer : Fin 2) :
    sourceDifferential.formDerivative outer 0 =
        Connection.pullbackFormDerivative data third thirdData targetDifferential outer 0 ∧
      sourceDifferential.formDerivative outer 1 =
        Connection.pullbackFormDerivative data third thirdData targetDifferential outer 1 :=
  Connection.pullback_form_derivatives data pullback third thirdData targetDifferential sourceDifferential outer

/-- The original target curvature consumes its actual retained differentiated connection. -/
private def targetCurvature := Curvature.ofDifferential targetDifferential

/-- The original source curvature consumes its actual retained differentiated connection. -/
private def sourceCurvature := Curvature.ofDifferential sourceDifferential

/-- The actual varying target curvature matrix is read from the same original connection and partial banks. -/
private theorem target_curvature_matrix : targetCurvature.matrix =
    ⟨Fraction.Cast.fromInt (-3) / Fraction.Cast.fromInt 1225,
      Fraction.Cast.fromInt (-17) / Fraction.Cast.fromInt 2450,
      Fraction.Cast.fromInt 34 / Fraction.Cast.fromInt 1225,
      Fraction.Cast.fromInt 3 / Fraction.Cast.fromInt 1225⟩ := by
  rewrite [targetCurvature.matrix_eq]
  dsimp only [Curvature.matrixFormula]
  rewrite [target_derivatives_first.2, target_derivatives_second.1,
    targetDifferential.forms_eq 0, targetDifferential.forms_eq 1,
    target_coefficients_first, target_coefficients_second]
  decide

/-- The genuine target Gaussian curvature is nonzero at the actual image of the original source point. -/
private theorem target_gaussian : targetCurvature.gaussian =
    Fraction.Cast.fromInt (-2) / Fraction.Cast.fromInt 1225 := by
  rewrite [targetCurvature.gaussian_eq]
  dsimp only [Curvature.gaussianFormula]
  rewrite [target_curvature_matrix, targetData.form.determinant_eq, target_matrix]
  decide

/-- The actual source curvature matrix uses the same original Jacobian inverse and signed target factor. -/
example : sourceCurvature.matrix = Matrix.mul data.inverse
    (Matrix.mul (Matrix.scalarScale data.factor targetCurvature.matrix) data.jacobian) :=
  Curvature.matrix_conjugate data pullback third thirdData targetDifferential sourceDifferential
    sourceCurvature targetCurvature

/-- The actual nonflat source curvature equals the target curvature through the genuine non-affine chart law. -/
example : sourceCurvature.gaussian = Fraction.Cast.fromInt (-2) / Fraction.Cast.fromInt 1225 :=
  (Curvature.gaussian_pullback data pullback third thirdData targetDifferential sourceDifferential
    sourceCurvature targetCurvature).trans target_gaussian

/-- The original target rational curvature expression consumes the same original connection expression bank. -/
private def targetCurvatureExpressions := Curvature.Expressions.ofConnection targetExpressions

/-- The original source rational curvature expression consumes the same original source connection bank. -/
private def sourceCurvatureExpressions := Curvature.Expressions.ofConnection sourceExpressions

/-- Both actual rational Gaussian coefficient owners read the same curvature under the admitted non-affine map. -/
example : sourceCurvatureExpressions.gaussian.eval (Point.environment point) =
    targetCurvatureExpressions.gaussian.eval (Point.environment data.image) :=
  (sourceCurvatureExpressions.gaussian_eval sourceCurvature).trans
    ((Curvature.gaussian_pullback data pullback third thirdData targetDifferential sourceDifferential
      sourceCurvature targetCurvature).trans
        (targetCurvatureExpressions.gaussian_eval targetCurvature).symm)

/-- The original map coordinate pole is excluded independently of target metric positivity. -/
example : ¬ map.Defined (⟨0, 1⟩ : Point Rational) := by decide

namespace ChartDomains

open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Rational (Box)
open Purelib.Data renaming Vector → VectorData
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The original hemisphere overlap keeps denominator evidence, target domain, physical image and inverse recovery. -/
example (point : Point Rational) (inside : Stereographic.InDisk point)
    (overlap : (Stereographic.position point).quadrance = 1 ∧ 0 ≤ (Stereographic.position point).s) :
    Stereographic.Transition.map.Defined point ∧
      Stereographic.InDisk (Stereographic.Transition.map.eval point) ∧
      Stereographic.Opposite.position (Stereographic.Transition.map.eval point) = Stereographic.position point ∧
      Stereographic.Transition.map.eval (Stereographic.Transition.map.eval point) = point :=
  ⟨Stereographic.chart_transition.defined point inside overlap,
    Stereographic.chart_transition.target_mem Stereographic.Opposite.chart point inside overlap,
    Stereographic.chart_transition.position Stereographic.Opposite.chart point inside overlap,
    Stereographic.chart_transition.inverse Stereographic.Opposite.chart_transition
      Stereographic.chart Stereographic.Opposite.chart point inside overlap⟩

/-- The shared chart inverse identifies two actual admitted primary coordinates with the same original image. -/
example {first last : Point Rational} (firstInside : Stereographic.InDisk first)
    (lastInside : Stereographic.InDisk last) (same : Stereographic.position first = Stereographic.position last) :
    first = last := Stereographic.chart.coordinates_unique firstInside lastInside same

/-- The shared forward law identifies original lower-hemisphere points with equal retained inverse coordinates. -/
example {first last : Vector3 Rational}
    (firstInside : first.quadrance = 1 ∧ first.s ≤ 0) (lastInside : last.quadrance = 1 ∧ last.s ≤ 0)
    (same : Stereographic.inverse first = Stereographic.inverse last) : first = last :=
  Stereographic.chart.position_unique firstInside lastInside same

/-- Hemisphere chart admission does not extend the original overlap map to its coordinate pole. -/
example : ¬ Stereographic.Transition.map.Defined (⟨0, 0⟩ : Point Rational) := by decide


end ChartDomains

section CoefficientTables

/-- The original affine coordinate change sends the two unit vectors to a unit vector and their sum. -/
private def shear : RationalMap := RationalMap.Affine.ofMatrix ⟨1, 1, 0, 1⟩ ⟨0, 0⟩

/-- The target chart uses its original constant Euclidean Gram form. -/
private def shearTarget : Field := Field.constant (Gram.ofCoefficients 1 0 1)

/-- The original source Gram coefficients of the same affine coordinate change. -/
private def shearSource : Field := Field.constant (Gram.ofCoefficients 1 1 2)

#guard match (Field.Pullback.prepareCompatibility shearSource shearTarget
    (RationalMap.Expressions.ofMap shear)).2 with
  | .certified _ => true
  | .inconclusive _ _ => false

#guard match (Field.Pullback.prepareCompatibility shearTarget shearTarget
    (RationalMap.Expressions.ofMap shear)).2 with
  | .certified _ => False
  | .inconclusive checks _ => checks.unmatched.map Sigma.fst = ([1, 2] : List (Fin 3))

end CoefficientTables

end TestPurelib.Geometry.MetricPullback
