module

public import Purelib.Geometry.Plane.Metric.Field
public import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Plane.Metric.Pullback
public import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Tactic.Ring
import Purelib.Polynomial.Multivariate.Sparse.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original varying rational metric pullbacks

The original target coefficient owners are composed with the original rational
map. Its same retained Jacobian then constructs the actual transposed matrix
product. Pointwise readback identifies that cache with the original Gram
pullback, including signed determinant factors and positive metric admission.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Field

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Compose each original target metric coefficient with the same original rational map coordinates. -/
@[expose] def compose (metric : Field) (map : RationalMap) : Field :=
  let coordinates := environment map
  ⟨metric.xx.compose coordinates, metric.xy.compose coordinates, metric.yy.compose coordinates⟩

/-- The actual composed target coefficients retain the original map and target image denominator domains. -/
theorem compose_defined (metric : Field) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) :
    (metric.compose map).Defined point :=
  ⟨RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined)
      (RationalFunction.defined_congr metric.xx _ _ (map.coordinate_eval point) metricDefined.1),
    RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined)
      (RationalFunction.defined_congr metric.xy _ _ (map.coordinate_eval point) metricDefined.2.1),
    RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined)
      (RationalFunction.defined_congr metric.yy _ _ (map.coordinate_eval point) metricDefined.2.2)⟩

/-- The original composed rational coefficient reads its same target coefficient at the actual original map image. -/
private theorem coefficient_compose (coefficient : RationalFunction 2) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (defined : coefficient.Defined (environment (map.eval point))) :
    (coefficient.compose (environment map)).eval (environment point) =
      coefficient.eval (environment (map.eval point)) :=
  (RationalFunction.eval_compose _ _ _ (map.coordinate_defined point mapDefined)
    (RationalFunction.defined_congr coefficient _ _ (map.coordinate_eval point) defined)).trans
      (RationalFunction.eval_congr coefficient _ _ (fun index => (map.coordinate_eval point index).symm))

/-- The same original composed coefficient matrix reads the original target metric at the actual map image. -/
theorem compose_matrix (metric : Field) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) :
    (metric.compose map).coefficientMatrix point = (metric.formAt (map.eval point)).matrix :=
  Matrix.ext (coefficient_compose _ _ _ mapDefined metricDefined.1)
    (coefficient_compose _ _ _ mapDefined metricDefined.2.1)
    (coefficient_compose _ _ _ mapDefined metricDefined.2.1)
    (coefficient_compose _ _ _ mapDefined metricDefined.2.2)

/-- The same actual composed metric form equals the original target Gram owner at its actual map image. -/
theorem compose_form (metric : Field) (map : RationalMap) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) :
    (metric.compose map).formAt point = metric.formAt (map.eval point) :=
  Gram.eq_of_matrix_eq _ _ (metric.compose_matrix map point mapDefined metricDefined)

/-- The actual composed coefficient partial contracts the original target partials with the original map variation. -/
private theorem coefficient_derivative_compose (coefficient : RationalFunction 2) (map : RationalMap)
    (point : Point Rational) (mapDefined : map.Defined point)
    (defined : coefficient.Defined (environment (map.eval point))) (direction : Fin 2) :
    ((coefficient.compose (environment map)).derivative direction).eval (environment point) =
      (map.x.derivative direction).eval (environment point) *
        (coefficient.derivative 0).eval (environment (map.eval point)) +
      (map.y.derivative direction).eval (environment point) *
        (coefficient.derivative 1).eval (environment (map.eval point)) := by
  rewrite [RationalFunction.derivative_eval_compose _ _ _ (map.coordinate_defined point mapDefined)
    (RationalFunction.defined_congr coefficient _ _ (map.coordinate_eval point) defined) direction,
    Point.environment_zero, Point.environment_one]
  have first := RationalFunction.eval_congr (coefficient.derivative 0) _ _
    (fun index => (map.coordinate_eval point index).symm)
  have second := RationalFunction.eval_congr (coefficient.derivative 1) _ _
    (fun index => (map.coordinate_eval point index).symm)
  calc
    _ = (coefficient.derivative 0).eval (environment (map.eval point)) *
          (map.x.derivative direction).eval (environment point) +
        (coefficient.derivative 1).eval (environment (map.eval point)) *
          (map.y.derivative direction).eval (environment point) :=
      congrArg₂ (fun left right : Rational =>
        left * (map.x.derivative direction).eval (environment point) +
          right * (map.y.derivative direction).eval (environment point)) first second
    _ = _ := by ring1

/-- The same composed metric partial is the original target derivative bank contracted with the actual map variation. -/
theorem compose_derivative (metric : Field) {map : RationalMap} (expressions : RationalMap.Expressions map)
    (point : Point Rational) (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point))
    (direction : Fin 2) :
    (metric.compose map).derivative point direction = Matrix.add
      (Matrix.scalarScale (((expressions.first.get direction).get 0).eval (environment point))
        (metric.derivative (map.eval point) 0))
      (Matrix.scalarScale (((expressions.first.get direction).get 1).eval (environment point))
        (metric.derivative (map.eval point) 1)) := by
  rewrite [expressions.first_eq direction 0, expressions.first_eq direction 1,
    Point.environment_zero, Point.environment_one]
  apply Matrix.ext
  · exact coefficient_derivative_compose _ _ _ mapDefined metricDefined.1 direction
  · exact coefficient_derivative_compose _ _ _ mapDefined metricDefined.2.1 direction
  · exact coefficient_derivative_compose _ _ _ mapDefined metricDefined.2.1 direction
  · exact coefficient_derivative_compose _ _ _ mapDefined metricDefined.2.2 direction

/-- The actual composed coefficient second partial contracts its original Hessian and map second variations. -/
private theorem coefficient_secondDerivative_compose (coefficient : RationalFunction 2) (map : RationalMap)
    (point : Point Rational) (mapDefined : map.Defined point)
    (defined : coefficient.Defined (environment (map.eval point))) (outer inner : Fin 2) :
    (((coefficient.compose (environment map)).derivative inner).derivative outer).eval (environment point) =
      ((map.x.derivative outer).eval (environment point) * (map.x.derivative inner).eval (environment point) *
        ((coefficient.derivative 0).derivative 0).eval (environment (map.eval point)) +
      (map.y.derivative outer).eval (environment point) * (map.x.derivative inner).eval (environment point) *
        ((coefficient.derivative 0).derivative 1).eval (environment (map.eval point))) +
      (((map.x.derivative outer).eval (environment point) * (map.y.derivative inner).eval (environment point) *
          ((coefficient.derivative 1).derivative 0).eval (environment (map.eval point)) +
        (map.y.derivative outer).eval (environment point) * (map.y.derivative inner).eval (environment point) *
          ((coefficient.derivative 1).derivative 1).eval (environment (map.eval point))) +
      (((map.x.derivative inner).derivative outer).eval (environment point) *
          (coefficient.derivative 0).eval (environment (map.eval point)) +
        ((map.y.derivative inner).derivative outer).eval (environment point) *
          (coefficient.derivative 1).eval (environment (map.eval point)))) := by
  rewrite [RationalFunction.derivative_eval_second_compose _ _ _ (map.coordinate_defined point mapDefined)
    (RationalFunction.defined_congr coefficient _ _ (map.coordinate_eval point) defined) outer inner,
    Point.environment_zero, Point.environment_one]
  have target (input : RationalFunction 2) :
      input.eval (fun index => (environment map index).eval (environment point)) =
        input.eval (environment (map.eval point)) :=
    RationalFunction.eval_congr input _ _ (fun index => (map.coordinate_eval point index).symm)
  rewrite [target ((coefficient.derivative 0).derivative 0),
    target ((coefficient.derivative 0).derivative 1), target ((coefficient.derivative 1).derivative 0),
    target ((coefficient.derivative 1).derivative 1), target (coefficient.derivative 0),
    target (coefficient.derivative 1)]
  ring1

/-- The actual composed metric second partial reads the original target Hessian and retained map partial banks.

All four ordered target second variations are contracted with the same
original map first bank. The two original map second variations multiply
the original target first derivatives at the same actual image.
-/
theorem compose_secondDerivative (metric : Field) {map : RationalMap} (expressions : RationalMap.Expressions map)
    (point : Point Rational) (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point))
    (outer inner : Fin 2) :
    (metric.compose map).secondDerivative point outer inner =
      let xOuter := ((expressions.first.get outer).get 0).eval (environment point)
      let yOuter := ((expressions.first.get outer).get 1).eval (environment point)
      let xInner := ((expressions.first.get inner).get 0).eval (environment point)
      let yInner := ((expressions.first.get inner).get 1).eval (environment point)
      let xMixed := (((expressions.second.get outer).get inner).get 0).eval (environment point)
      let yMixed := (((expressions.second.get outer).get inner).get 1).eval (environment point)
      Matrix.add
        (Matrix.add (Matrix.scalarScale (xOuter * xInner) (metric.secondDerivative (map.eval point) 0 0))
          (Matrix.scalarScale (yOuter * xInner) (metric.secondDerivative (map.eval point) 1 0)))
        (Matrix.add
          (Matrix.add (Matrix.scalarScale (xOuter * yInner) (metric.secondDerivative (map.eval point) 0 1))
            (Matrix.scalarScale (yOuter * yInner) (metric.secondDerivative (map.eval point) 1 1)))
          (Matrix.add (Matrix.scalarScale xMixed (metric.derivative (map.eval point) 0))
            (Matrix.scalarScale yMixed (metric.derivative (map.eval point) 1)))) := by
  rewrite [expressions.first_eq outer 0, expressions.first_eq outer 1,
    expressions.first_eq inner 0, expressions.first_eq inner 1,
    expressions.second_original outer inner 0, expressions.second_original outer inner 1,
    Point.environment_zero, Point.environment_one]
  apply Matrix.ext
  · exact coefficient_secondDerivative_compose _ _ _ mapDefined metricDefined.1 outer inner
  · exact coefficient_secondDerivative_compose _ _ _ mapDefined metricDefined.2.1 outer inner
  · exact coefficient_secondDerivative_compose _ _ _ mapDefined metricDefined.2.1 outer inner
  · exact coefficient_secondDerivative_compose _ _ _ mapDefined metricDefined.2.2 outer inner

set_option genInjectivity false in
/-- A rational metric pullback retains the original target metric and original map expression bank as indices.

The composed target coefficients are cached once. The transposed Jacobian
product consumes that same cache and original Jacobian. The source metric
retains its actual three symmetric coefficient occurrences from that product.
-/
structure Pullback (metric : Field) {map : RationalMap} (expressions : RationalMap.Expressions map) where
  /-- The original target coefficients composed with the same original map. -/
  composed : Field
  /-- The composed cache has its original coefficient construction. -/
  composed_eq : composed = metric.compose map
  /-- The retained original transposed-Jacobian matrix product. -/
  product : Matrix (RationalFunction 2)
  /-- The product consumes the same cached target coefficients and original Jacobian. -/
  product_eq : product = Matrix.mul expressions.jacobian.transpose
    (Matrix.mul composed.matrixExpressions expressions.jacobian)
  /-- The original rational source metric coefficient owner constructed from that product. -/
  source : Field
  /-- Its three coefficients are the same original first, upper and last product occurrences. -/
  source_eq : source = ⟨product.a, product.b, product.d⟩

constructive_injectivity Pullback

namespace Pullback

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}

/-- Construct the actual varying source metric from the same original target coefficients and retained map Jacobian. -/
@[expose] def ofMap (metric : Field) (expressions : RationalMap.Expressions map) : Pullback metric expressions :=
  let composed := metric.compose map
  let product := Matrix.mul expressions.jacobian.transpose
    (Matrix.mul composed.matrixExpressions expressions.jacobian)
  let source := (⟨product.a, product.b, product.d⟩ : Field)
  ⟨composed, rfl, product, rfl, source, rfl⟩

/-- The actual composed coefficient cache retains its original map and target image denominator witnesses. -/
theorem composed_defined (pullback : Pullback metric expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) :
    pullback.composed.Defined point := by
  rewrite [pullback.composed_eq]
  exact metric.compose_defined map point mapDefined metricDefined

/-- The retained composed coefficient variation consumes the same original target and map partial occurrences. -/
theorem composed_derivative (pullback : Pullback metric expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) (direction : Fin 2) :
    pullback.composed.derivative point direction = Matrix.add
      (Matrix.scalarScale (((expressions.first.get direction).get 0).eval (environment point))
        (metric.derivative (map.eval point) 0))
      (Matrix.scalarScale (((expressions.first.get direction).get 1).eval (environment point))
        (metric.derivative (map.eval point) 1)) := by
  rewrite [pullback.composed_eq]
  exact metric.compose_derivative expressions point mapDefined metricDefined direction

/-- The retained original matrix product is defined on those same original map and target image domains. -/
theorem product_defined (pullback : Pullback metric expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) :
    Matrix.RationalFunctions.Defined pullback.product (environment point) := by
  rewrite [pullback.product_eq]
  have jacobian := expressions.jacobian_defined point mapDefined
  exact Matrix.RationalFunctions.defined_mul _ _ _
    (Matrix.RationalFunctions.defined_transpose _ _ jacobian)
    (Matrix.RationalFunctions.defined_mul _ _ _
      (pullback.composed.matrixExpressions_defined point (pullback.composed_defined point mapDefined metricDefined))
      jacobian)

/-- The original source metric coefficient domains follow from the same retained product domain. -/
theorem source_defined (pullback : Pullback metric expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) :
    pullback.source.Defined point := by
  rewrite [pullback.source_eq]
  have product := pullback.product_defined point mapDefined metricDefined
  exact ⟨product.1, product.2.1, product.2.2.2⟩

/-- The actual original rational product cache reads the genuine original target Gram pullback. -/
theorem product_eval (pullback : Pullback metric expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) :
    Matrix.RationalFunctions.eval (environment point) pullback.product =
      ((metric.formAt (map.eval point)).pullback
        (Matrix.RationalFunctions.eval (environment point) expressions.jacobian)).matrix := by
  have jacobian := expressions.jacobian_defined point mapDefined
  have composed := pullback.composed.matrixExpressions_defined point
    (pullback.composed_defined point mapDefined metricDefined)
  rewrite [pullback.product_eq, Matrix.RationalFunctions.eval_mul _ _ _
    (Matrix.RationalFunctions.defined_transpose _ _ jacobian)
    (Matrix.RationalFunctions.defined_mul _ _ _ composed jacobian),
    Matrix.RationalFunctions.eval_transpose, Matrix.RationalFunctions.eval_mul _ _ _ composed jacobian,
    matrixExpressions_eval, pullback.composed_eq, metric.compose_matrix map point mapDefined metricDefined]
  rfl

/-- The actual partial of the retained transposed-Jacobian product reads the original matrix product variation.

Every derivative here differentiates its actual original rational expression.
The target variation is the same composed coefficient partial, and both
Jacobian variations consume the original retained second map partial bank.
-/
theorem product_derivative (pullback : Pullback metric expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) (direction : Fin 2) :
    Matrix.RationalFunctions.eval (environment point)
      (Matrix.map (RationalFunction.derivative direction) pullback.product) =
    let jacobian := Matrix.RationalFunctions.eval (environment point) expressions.jacobian
    let variation := Matrix.RationalFunctions.eval (environment point) (expressions.jacobianDerivatives.get direction)
    let target := pullback.composed.coefficientMatrix point
    Matrix.add (Matrix.mul variation.transpose (Matrix.mul target jacobian))
      (Matrix.mul jacobian.transpose (Matrix.add
        (Matrix.mul (pullback.composed.derivative point direction) jacobian)
        (Matrix.mul target variation))) := by
  have jacobian := expressions.jacobian_defined point mapDefined
  have composed := pullback.composed.matrixExpressions_defined point
    (pullback.composed_defined point mapDefined metricDefined)
  rewrite [pullback.product_eq, Matrix.RationalFunctions.derivative_eval_mul _ _ _ _
    (Matrix.RationalFunctions.defined_transpose _ _ jacobian)
    (Matrix.RationalFunctions.defined_mul _ _ _ composed jacobian),
    Matrix.RationalFunctions.derivative_eval_transpose, Matrix.RationalFunctions.eval_transpose,
    Matrix.RationalFunctions.eval_mul _ _ _ composed jacobian,
    Matrix.RationalFunctions.derivative_eval_mul _ _ _ _ composed jacobian,
    matrixExpressions_eval, matrixExpressions_derivative,
    ← expressions.jacobian_derivative_original direction]
  rfl

/-- The same retained composed coefficient second variation reads the original target Hessian and map banks. -/
theorem composed_secondDerivative (pullback : Pullback metric expressions) (point : Point Rational)
    (outer inner : Fin 2) :
    pullback.composed.secondDerivative point outer inner = (metric.compose map).secondDerivative point outer inner :=
  congrArg (fun field : Field => field.secondDerivative point outer inner) pullback.composed_eq

/-- The actual ordered second partial of the retained transposed-Jacobian product reads its same Gram variation.

Both Jacobian first variations consume the original second map bank. The
mixed Jacobian variation consumes the optional refinement's actual third
map bank. The original composed coefficient first and second partials give
all nine genuine product occurrences on their same retained domains.
-/
theorem product_secondDerivative (pullback : Pullback metric expressions)
    (third : RationalMap.ThirdDerivatives expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) (outer inner : Fin 2) :
    Matrix.RationalFunctions.eval (environment point)
      (Matrix.map (RationalFunction.derivative outer)
        (Matrix.map (RationalFunction.derivative inner) pullback.product)) =
      (pullback.composed.formAt point).pullbackSecondVariation
        (Matrix.RationalFunctions.eval (environment point) expressions.jacobian)
        (Matrix.RationalFunctions.eval (environment point) (expressions.jacobianDerivatives.get outer))
        (Matrix.RationalFunctions.eval (environment point) (expressions.jacobianDerivatives.get inner))
        (Matrix.RationalFunctions.eval (environment point) ((third.partials.get outer).get inner))
        (pullback.composed.derivative point outer) (pullback.composed.derivative point inner)
        (pullback.composed.secondDerivative point outer inner) := by
  have jacobian := expressions.jacobian_defined point mapDefined
  have composed := pullback.composed.matrixExpressions_defined point
    (pullback.composed_defined point mapDefined metricDefined)
  rewrite [pullback.product_eq, Matrix.RationalFunctions.derivative_eval_second_mul _ _ _ _ _
    (Matrix.RationalFunctions.defined_transpose _ _ jacobian)
    (Matrix.RationalFunctions.defined_mul _ _ _ composed jacobian),
    Matrix.RationalFunctions.derivative_eval_second_transpose, Matrix.RationalFunctions.derivative_eval_transpose,
    Matrix.RationalFunctions.derivative_eval_transpose, Matrix.RationalFunctions.eval_transpose,
    Matrix.RationalFunctions.eval_mul _ _ _ composed jacobian,
    Matrix.RationalFunctions.derivative_eval_mul _ _ _ _ composed jacobian,
    Matrix.RationalFunctions.derivative_eval_mul _ _ _ _ composed jacobian,
    Matrix.RationalFunctions.derivative_eval_second_mul _ _ _ _ _ composed jacobian,
    matrixExpressions_eval, matrixExpressions_derivative, matrixExpressions_secondDerivative,
    ← expressions.jacobian_derivative_original outer, ← expressions.jacobian_derivative_original inner,
    ← third.partials_eq outer inner]
  rfl

/-- The original source metric's actual second partial is the same retained Gram pullback variation. -/
theorem source_secondDerivative (pullback : Pullback metric expressions)
    (third : RationalMap.ThirdDerivatives expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) (outer inner : Fin 2) :
    pullback.source.secondDerivative point outer inner =
      (pullback.composed.formAt point).pullbackSecondVariation
        (Matrix.RationalFunctions.eval (environment point) expressions.jacobian)
        (Matrix.RationalFunctions.eval (environment point) (expressions.jacobianDerivatives.get outer))
        (Matrix.RationalFunctions.eval (environment point) (expressions.jacobianDerivatives.get inner))
        (Matrix.RationalFunctions.eval (environment point) ((third.partials.get outer).get inner))
        (pullback.composed.derivative point outer) (pullback.composed.derivative point inner)
        (pullback.composed.secondDerivative point outer inner) := by
  have product := pullback.product_secondDerivative third point mapDefined metricDefined outer inner
  have symmetric := (pullback.composed.formAt point).pullbackSecondVariation_symmetric
    (Matrix.RationalFunctions.eval (environment point) expressions.jacobian)
    (Matrix.RationalFunctions.eval (environment point) (expressions.jacobianDerivatives.get outer))
    (Matrix.RationalFunctions.eval (environment point) (expressions.jacobianDerivatives.get inner))
    (Matrix.RationalFunctions.eval (environment point) ((third.partials.get outer).get inner))
    (pullback.composed.derivative point outer) (pullback.composed.derivative point inner)
    (pullback.composed.secondDerivative point outer inner)
    (pullback.composed.derivative_symmetric point outer) (pullback.composed.derivative_symmetric point inner)
    (pullback.composed.secondDerivative_symmetric point outer inner)
  have first := congrArg Matrix.a product
  have upper := congrArg Matrix.b product
  have last := congrArg Matrix.d product
  rewrite [pullback.source_eq]
  apply Matrix.ext
  · exact first
  · exact upper
  · exact upper.trans symmetric.symm
  · exact last

/-- The original constructed source metric partial equals the same actual transposed-Jacobian product variation. -/
theorem source_derivative (pullback : Pullback metric expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) (direction : Fin 2) :
    pullback.source.derivative point direction =
    let jacobian := Matrix.RationalFunctions.eval (environment point) expressions.jacobian
    let variation := Matrix.RationalFunctions.eval (environment point) (expressions.jacobianDerivatives.get direction)
    let target := pullback.composed.coefficientMatrix point
    Matrix.add (Matrix.mul variation.transpose (Matrix.mul target jacobian))
      (Matrix.mul jacobian.transpose (Matrix.add
        (Matrix.mul (pullback.composed.derivative point direction) jacobian)
        (Matrix.mul target variation))) := by
  have product := pullback.product_derivative point mapDefined metricDefined direction
  have symmetric : (Matrix.RationalFunctions.eval (environment point)
      (Matrix.map (RationalFunction.derivative direction) pullback.product)).c =
      (Matrix.RationalFunctions.eval (environment point)
        (Matrix.map (RationalFunction.derivative direction) pullback.product)).b := by
    rewrite [product]
    dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
    have targetSymmetric : (pullback.composed.coefficientMatrix point).c =
        (pullback.composed.coefficientMatrix point).b := rfl
    rewrite [pullback.composed.derivative_symmetric point direction, targetSymmetric]
    ring1
  have first := congrArg Matrix.a product
  have upper := congrArg Matrix.b product
  have lower := congrArg Matrix.c product
  have last := congrArg Matrix.d product
  rewrite [pullback.source_eq]
  change (⟨(pullback.product.a.derivative direction).eval (environment point),
    (pullback.product.b.derivative direction).eval (environment point),
    (pullback.product.b.derivative direction).eval (environment point),
    (pullback.product.d.derivative direction).eval (environment point)⟩ : Matrix Rational) = _
  apply Matrix.ext
  · exact first
  · exact upper
  · exact symmetric.symm.trans lower
  · exact last

/-- The constructed source Gram form equals the original target Gram pullback, retaining its same determinant cache. -/
theorem source_form (pullback : Pullback metric expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) :
    pullback.source.formAt point = (metric.formAt (map.eval point)).pullback
      (Matrix.RationalFunctions.eval (environment point) expressions.jacobian) := by
  apply Gram.eq_of_matrix_eq
  have product := pullback.product_eval point mapDefined metricDefined
  have first := congrArg Matrix.a product
  have upper := congrArg Matrix.b product
  have last := congrArg Matrix.d product
  rewrite [pullback.source_eq]
  apply Matrix.ext
  · exact first
  · exact upper
  · exact upper.trans ((metric.formAt (map.eval point)).pullback _).symmetric.symm
  · exact last

/-- The actual source metric determinant retains the square of the same original signed Jacobian factor. -/
theorem source_determinant (pullback : Pullback metric expressions) (point : Point Rational)
    (mapDefined : map.Defined point) (metricDefined : metric.Defined (map.eval point)) :
    (pullback.source.formAt point).determinant =
      expressions.determinant.eval (environment point) * expressions.determinant.eval (environment point) *
        (metric.formAt (map.eval point)).determinant := by
  rewrite [pullback.source_form point mapDefined metricDefined, Gram.pullback_determinant,
    expressions.determinant_eval point mapDefined]
  rfl

/-- The same original target metric admission and invertible map cache admit the actual varying source metric. -/
theorem source_admitted (pullback : Pullback metric expressions) {point : Point Rational}
    {admitted : expressions.Admitted point} (data : RationalMap.Differential expressions point admitted)
    (metricAdmitted : metric.Admitted data.image) : pullback.source.Admitted point := by
  have target : metric.Admitted (map.eval point) := data.image_eq ▸ metricAdmitted
  constructor
  · exact pullback.source_defined point admitted.1 target.1
  · rewrite [pullback.source_form point admitted.1 target.1, ← data.jacobian_eq]
    exact Gram.pullback_positive _ target.2 data.invertible

/-- The original source first-partial cache reads the actual product variation of the same map and target caches.

All three differential owners retain their original points and admissions.
The source partial law contracts the original target first bank with the
coordinate variation read directly from the same numeric Jacobian cache.
-/
theorem source_first (pullback : Pullback metric expressions) {point : Point Rational}
    {mapAdmitted : expressions.Admitted point} (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) (direction : Fin 2) :
    sourceData.first.get direction =
    let coordinate := mapData.coordinateDerivative direction
    let targetVariation := Matrix.add (Matrix.scalarScale coordinate.x (targetData.first.get 0))
      (Matrix.scalarScale coordinate.y (targetData.first.get 1))
    let variation := mapData.derivatives.get direction
    Matrix.add (Matrix.mul variation.transpose (Matrix.mul targetData.form.matrix mapData.jacobian))
      (Matrix.mul mapData.jacobian.transpose (Matrix.add
        (Matrix.mul targetVariation mapData.jacobian) (Matrix.mul targetData.form.matrix variation))) := by
  have targetDefined : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  rewrite [sourceData.first_original, pullback.source_derivative point mapAdmitted.1 targetDefined,
    pullback.composed_derivative point mapAdmitted.1 targetDefined,
    pullback.composed_eq, metric.compose_matrix map point mapAdmitted.1 targetDefined,
    mapData.coordinateDerivative_eq, targetData.first_original 0, targetData.first_original 1,
    targetData.form_eq, mapData.image_eq, mapData.derivatives_eq direction, mapData.jacobian_eq]
  rfl

/-- The original source second cache reads the same admitted map, target and third-partial caches.

The original target metric differential supplies its actual first and
ordered second banks. Both coordinate variations read the same retained
Jacobian, and the mixed coordinate variation reads its original partial
bank. The optional original third refinement supplies the same retained
mixed Jacobian reading without copying any of the original owners.
-/
theorem source_second (pullback : Pullback metric expressions) {point : Point Rational}
    {mapAdmitted : expressions.Admitted point} (mapData : RationalMap.Differential expressions point mapAdmitted)
    (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) (outer inner : Fin 2) :
    (sourceData.second.get outer).get inner =
      targetData.form.pullbackSecondVariation mapData.jacobian (mapData.derivatives.get outer)
        (mapData.derivatives.get inner) ((thirdData.partials.get outer).get inner)
        (targetData.firstVariation (mapData.coordinateDerivative outer))
        (targetData.firstVariation (mapData.coordinateDerivative inner))
        (targetData.secondVariation (mapData.coordinateDerivative outer) (mapData.coordinateDerivative inner)
          (mapData.coordinateSecondDerivative outer inner)) := by
  have targetDefined : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  rewrite [sourceData.second_original, pullback.source_secondDerivative third point mapAdmitted.1 targetDefined,
    pullback.composed_eq, metric.compose_form map point mapAdmitted.1 targetDefined,
    metric.compose_derivative expressions point mapAdmitted.1 targetDefined outer,
    metric.compose_derivative expressions point mapAdmitted.1 targetDefined inner,
    metric.compose_secondDerivative expressions point mapAdmitted.1 targetDefined outer inner]
  dsimp only [Differential.firstVariation, Differential.secondVariation]
  rewrite [targetData.first_original 0, targetData.first_original 1,
    targetData.second_original 0 0, targetData.second_original 1 0,
    targetData.second_original 0 1, targetData.second_original 1 1,
    mapData.coordinateDerivative_eq outer, mapData.coordinateDerivative_eq inner,
    mapData.coordinateSecondDerivative_eq outer inner, targetData.form_eq, mapData.image_eq,
    mapData.jacobian_eq, mapData.derivatives_eq outer, mapData.derivatives_eq inner, thirdData.partials_eq outer inner]
  rfl

/-- The retained composed metric form reads the original target Gram cache at the same original map image. -/
theorem composed_cache (pullback : Pullback metric expressions) {point : Point Rational}
    {mapAdmitted : expressions.Admitted point} (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted) :
    pullback.composed.formAt point = targetData.form := by
  have target : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  rewrite [pullback.composed_eq, metric.compose_form map point mapAdmitted.1 target,
    ← mapData.image_eq, ← targetData.form_eq]
  rfl

/-- The actual composed metric partial consumes the same original target first bank and cached map variation. -/
theorem composed_first (pullback : Pullback metric expressions) {point : Point Rational}
    {mapAdmitted : expressions.Admitted point} (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted) (direction : Fin 2) :
    pullback.composed.derivative point direction =
      targetData.firstVariation (mapData.coordinateDerivative direction) := by
  have target : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  rewrite [pullback.composed_derivative point mapAdmitted.1 target direction]
  dsimp only [Differential.firstVariation]
  rewrite [mapData.coordinateDerivative_eq, targetData.first_original 0, targetData.first_original 1,
    mapData.image_eq]
  rfl

/-- The original source Gram cache is the pullback of the original target Gram by the same retained Jacobian. -/
theorem source_cache (pullback : Pullback metric expressions) {point : Point Rational}
    {mapAdmitted : expressions.Admitted point} (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) :
    sourceData.form = targetData.form.pullback mapData.jacobian := by
  have target : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  rewrite [sourceData.form_eq, pullback.source_form point mapAdmitted.1 target,
    targetData.form_eq, mapData.image_eq, mapData.jacobian_eq]
  rfl

/-- Independent original metric coefficients give the same pullback reading at the admitted chart point.

The supplied finite rational identities compare each source coefficient with
the actual pullback coefficient on their own domains. The two retained
metric datums and Jacobian give the resulting Gram equality without
rebuilding either metric cache.
-/
theorem source_cache_of_identities (pullback : Pullback metric expressions) {point : Point Rational}
    {mapAdmitted : expressions.Admitted point} (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted)
    {source : Field} {sourceAdmitted : source.Admitted point}
    (sourceData : Field.Differential source point sourceAdmitted)
    (identities : source.xx.Identity pullback.source.xx ∧ source.xy.Identity pullback.source.xy ∧
      source.yy.Identity pullback.source.yy) :
    sourceData.form = targetData.form.pullback mapData.jacobian := by
  have targetDefined : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  have pulledDefined := pullback.source_defined point mapAdmitted.1 targetDefined
  have first := identities.1.eval (Point.environment point) sourceAdmitted.1.1 pulledDefined.1
  have mixed := identities.2.1.eval (Point.environment point) sourceAdmitted.1.2.1 pulledDefined.2.1
  have last := identities.2.2.eval (Point.environment point) sourceAdmitted.1.2.2 pulledDefined.2.2
  have sameMatrix : source.coefficientMatrix point = pullback.source.coefficientMatrix point :=
    Matrix.ext first mixed mixed last
  have sourceForm := Gram.eq_of_matrix_eq (source.formAt point) (pullback.source.formAt point) sameMatrix
  have targetForm : metric.formAt (map.eval point) = targetData.form :=
    (congrArg metric.formAt mapData.image_eq.symm).trans targetData.form_eq.symm
  exact sourceData.form_eq.trans (sourceForm.trans
    ((pullback.source_form point mapAdmitted.1 targetDefined).trans
      (congrArg₂ Gram.pullback targetForm mapData.jacobian_eq.symm)))

/-- Certify the original oriented Jacobian as an isometry using the retained metric forms.

The source differential supplies the already retained pulled-back form.
The isometry adopts that exact form and the original Jacobian determinant
without evaluating the determinant or metric pullback again.
-/
def isometryOfCaches (pullback : Pullback metric expressions) {point : Point Rational}
    {mapAdmitted : expressions.Admitted point} (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) (oriented : 0 < mapData.factor) :
    Gram.Isometry sourceData.form targetData.form mapData.invertible :=
  Gram.Isometry.ofPullback mapData.factor mapData.factor_eq oriented sourceData.form
    (pullback.source_cache mapData targetData sourceData) rfl

/-- The certified isometry retains the original differential's determinant factor. -/
theorem isometryOfCaches_factor (pullback : Pullback metric expressions) {point : Point Rational}
    {mapAdmitted : expressions.Admitted point} (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) (oriented : 0 < mapData.factor) :
    (pullback.isometryOfCaches mapData targetData sourceData oriented).factor = mapData.factor := (rfl)

/-- The original source determinant partial reads the genuine square-Jacobian product rule on the same metric caches.

The actual map differential supplies its signed determinant, coordinate
variation and retained Jacobian partial. The target and source metric
Differentials retain their first banks. Their original pullback laws and
finite determinant product rule derive this partial; no jet equality or
source/curvature comparison is assumed.
-/
theorem source_determinant_derivative (pullback : Pullback metric expressions) {point : Point Rational}
    {mapAdmitted : expressions.Admitted point} (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) (direction : Fin 2) :
    (pullback.source.determinant.derivative direction).eval (environment point) =
      2 * mapData.factor * (expressions.determinant.derivative direction).eval (environment point) *
          targetData.form.determinant +
        mapData.factor ^ 2 *
          ((mapData.coordinateDerivative direction).x * targetData.determinantDerivative 0 +
            (mapData.coordinateDerivative direction).y * targetData.determinantDerivative 1) := by
  let coordinate := mapData.coordinateDerivative direction
  let targetVariation := targetData.firstVariation coordinate
  have symmetric : targetVariation.c = targetVariation.b := by
    dsimp only [targetVariation, Differential.firstVariation, Matrix.add, Matrix.scalarScale]
    rewrite [targetData.first_symmetric 0, targetData.first_symmetric 1]
    rfl
  have variation := targetData.form.pullbackVariation_determinant mapData.jacobian
    (mapData.derivatives.get direction) targetVariation symmetric
  have first := pullback.source_first mapData targetData sourceData direction
  change sourceData.first.get direction = targetData.form.pullbackVariation mapData.jacobian
    (mapData.derivatives.get direction) targetVariation at first
  have sourceRead := sourceData.determinant_derivative direction
  dsimp only [Differential.determinantDerivative] at sourceRead
  rewrite [first, pullback.source_cache mapData targetData sourceData] at sourceRead
  have result := sourceRead.trans variation
  have mapRead := Matrix.RationalFunctions.derivative_eval_determinant direction (environment point)
    expressions.jacobian (expressions.jacobian_defined point mapAdmitted.1)
  rewrite [← expressions.determinant_eq, ← mapData.jacobian_eq, ← mapData.derivative_original direction] at mapRead
  have targetRead : targetVariation.a * targetData.form.matrix.d + targetData.form.matrix.a * targetVariation.d -
      2 * targetData.form.matrix.b * targetVariation.b =
      coordinate.x * targetData.determinantDerivative 0 + coordinate.y * targetData.determinantDerivative 1 := by
    dsimp only [targetVariation, Differential.firstVariation, Differential.determinantDerivative,
      Matrix.add, Matrix.scalarScale]
    ring1
  rewrite [← mapData.factor_eq, ← mapRead, targetRead] at result
  exact result

section Composition

variable {targetMetric : Field} {outer inner composite : RationalMap}
variable {outerExpressions : RationalMap.Expressions outer}
variable {innerExpressions : RationalMap.Expressions inner}
variable {compositeExpressions : RationalMap.Expressions composite}

/-- The original direct and successive metric pullbacks agree at each genuine composite-chart point.

The three supplied pullbacks retain their original maps, metric fields and
Jacobian expression caches. Actual point and Jacobian composition readings,
with the original coordinate-domain witnesses, derive the finite Gram
equality. No inverse Jacobian, source positivity or equality of metric
functions is required, including at a singular chart boundary.
-/
theorem source_form_compose
    (outerPullback : Pullback targetMetric outerExpressions)
    (innerPullback : Pullback outerPullback.source innerExpressions)
    (directPullback : Pullback targetMetric compositeExpressions)
    (point : Point Rational) (innerDefined : inner.Defined point)
    (outerDefined : outer.Defined (inner.eval point))
    (directDefined : composite.Defined point)
    (metricDefined : targetMetric.Defined (outer.eval (inner.eval point)))
    (image : composite.eval point = outer.eval (inner.eval point))
    (jacobian : Matrix.RationalFunctions.eval (environment point) compositeExpressions.jacobian =
      Matrix.mul (Matrix.RationalFunctions.eval (environment (inner.eval point)) outerExpressions.jacobian)
        (Matrix.RationalFunctions.eval (environment point) innerExpressions.jacobian)) :
    innerPullback.source.formAt point = directPullback.source.formAt point := by
  have directMetricDefined : targetMetric.Defined (composite.eval point) := image.symm ▸ metricDefined
  have intermediateDefined : outerPullback.source.Defined (inner.eval point) :=
    outerPullback.source_defined (inner.eval point) outerDefined metricDefined
  rewrite [innerPullback.source_form point innerDefined intermediateDefined,
    outerPullback.source_form (inner.eval point) outerDefined metricDefined,
    directPullback.source_form point directDefined directMetricDefined, image, jacobian]
  exact Gram.pullback_mul _ _ _

/-- Actual successive pullbacks agree with the direct chart pullback while retaining an independent intermediate metric.

The original intermediate metric is identified with the outer pullback
only at the genuine inner image. Its own denominator domain remains
separate. Actual coordinate and Jacobian composition readbacks then derive
the same source Gram form, including singular maps; no global rational
identity, inverse or positivity assumption is required.
-/
theorem source_form_compose_of_metric {nativeMetric : Field}
    (outerPullback : Pullback targetMetric outerExpressions)
    (innerPullback : Pullback nativeMetric innerExpressions)
    (directPullback : Pullback targetMetric compositeExpressions)
    (point : Point Rational) (innerDefined : inner.Defined point)
    (outerDefined : outer.Defined (inner.eval point))
    (directDefined : composite.Defined point)
    (nativeDefined : nativeMetric.Defined (inner.eval point))
    (metricDefined : targetMetric.Defined (outer.eval (inner.eval point)))
    (nativeForm : nativeMetric.formAt (inner.eval point) = outerPullback.source.formAt (inner.eval point))
    (image : composite.eval point = outer.eval (inner.eval point))
    (jacobian : Matrix.RationalFunctions.eval (environment point) compositeExpressions.jacobian =
      Matrix.mul (Matrix.RationalFunctions.eval (environment (inner.eval point)) outerExpressions.jacobian)
        (Matrix.RationalFunctions.eval (environment point) innerExpressions.jacobian)) :
    innerPullback.source.formAt point = directPullback.source.formAt point := by
  have directMetricDefined : targetMetric.Defined (composite.eval point) := image.symm ▸ metricDefined
  rewrite [innerPullback.source_form point innerDefined nativeDefined, nativeForm,
    outerPullback.source_form (inner.eval point) outerDefined metricDefined,
    directPullback.source_form point directDefined directMetricDefined, image, jacobian]
  exact Gram.pullback_mul _ _ _

end Composition

section DerivativeComposition

variable {targetMetric : Field} {outer inner composite : RationalMap}
variable {outerExpressions : RationalMap.Expressions outer}
variable {innerExpressions : RationalMap.Expressions inner}
variable {compositeExpressions : RationalMap.Expressions composite}

/-- Contract the original source metric's two coordinate partials with the same two scalar components. -/
private theorem source_derivative_along (pullback : Pullback targetMetric outerExpressions)
    (point : Point Rational) (mapDefined : outer.Defined point)
    (metricDefined : targetMetric.Defined (outer.eval point)) (x y : Rational) :
    Matrix.add (Matrix.scalarScale x (pullback.source.derivative point 0))
      (Matrix.scalarScale y (pullback.source.derivative point 1)) =
    (pullback.composed.formAt point).pullbackVariation
      (Matrix.RationalFunctions.eval (environment point) outerExpressions.jacobian)
      (Matrix.add
        (Matrix.scalarScale x (Matrix.RationalFunctions.eval (environment point)
          (outerExpressions.jacobianDerivatives.get 0)))
        (Matrix.scalarScale y (Matrix.RationalFunctions.eval (environment point)
          (outerExpressions.jacobianDerivatives.get 1))))
      (Matrix.add (Matrix.scalarScale x (pullback.composed.derivative point 0))
        (Matrix.scalarScale y (pullback.composed.derivative point 1))) := by
  rewrite [pullback.source_derivative point mapDefined metricDefined 0,
    pullback.source_derivative point mapDefined metricDefined 1]
  have same : (pullback.composed.formAt point).matrix = pullback.composed.coefficientMatrix point := rfl
  apply Matrix.ext <;>
    dsimp only [Gram.pullbackVariation] <;> rewrite [same] <;>
    dsimp only [Matrix.add, Matrix.scalarScale, Matrix.mul, Matrix.transpose] <;> ring1

/-- Read the actual coordinate-variation column of an original Jacobian composition equation. -/
private theorem first_of_jacobian_mul (point : Point Rational) (direction : Fin 2)
    (jacobian : Matrix.RationalFunctions.eval (environment point) compositeExpressions.jacobian =
      Matrix.mul (Matrix.RationalFunctions.eval (environment (inner.eval point)) outerExpressions.jacobian)
        (Matrix.RationalFunctions.eval (environment point) innerExpressions.jacobian)) :
    ((compositeExpressions.first.get direction).get 0).eval (environment point) =
      ((outerExpressions.first.get 0).get 0).eval (environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 0).eval (environment point) +
      ((outerExpressions.first.get 1).get 0).eval (environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 1).eval (environment point) ∧
    ((compositeExpressions.first.get direction).get 1).eval (environment point) =
      ((outerExpressions.first.get 0).get 1).eval (environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 0).eval (environment point) +
      ((outerExpressions.first.get 1).get 1).eval (environment (inner.eval point)) *
        ((innerExpressions.first.get direction).get 1).eval (environment point) := by
  rewrite [compositeExpressions.jacobian_eq, outerExpressions.jacobian_eq, innerExpressions.jacobian_eq] at jacobian
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases direction with rfl | rfl
  · exact ⟨congrArg Matrix.a jacobian, congrArg Matrix.c jacobian⟩
  · exact ⟨congrArg Matrix.b jacobian, congrArg Matrix.d jacobian⟩

/-- Actual formal map variations identify the first metric banks of direct and successive pullbacks.

All three pullbacks, their metric coefficient owners and the supplied
first and second map-partial banks remain independent retained inputs.
The actual Jacobian product and its genuine formal variation derive the
coordinate metric-partial comparison by the finite product rule. Domains
are explicit at the intermediate and final points; no inverse Jacobian,
positive source metric or derivative of a pointwise equality is assumed.
-/
theorem source_derivative_compose
    (outerPullback : Pullback targetMetric outerExpressions)
    (innerPullback : Pullback outerPullback.source innerExpressions)
    (directPullback : Pullback targetMetric compositeExpressions)
    (point : Point Rational) (direction : Fin 2) (innerDefined : inner.Defined point)
    (outerDefined : outer.Defined (inner.eval point)) (directDefined : composite.Defined point)
    (metricDefined : targetMetric.Defined (outer.eval (inner.eval point)))
    (image : composite.eval point = outer.eval (inner.eval point))
    (jacobian : Matrix.RationalFunctions.eval (environment point) compositeExpressions.jacobian =
      Matrix.mul (Matrix.RationalFunctions.eval (environment (inner.eval point)) outerExpressions.jacobian)
        (Matrix.RationalFunctions.eval (environment point) innerExpressions.jacobian))
    (variation : Matrix.RationalFunctions.eval (environment point)
        (compositeExpressions.jacobianDerivatives.get direction) =
      Matrix.add
        (Matrix.mul
          (Matrix.add
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 0).eval (environment point))
              (Matrix.RationalFunctions.eval (environment (inner.eval point))
                (outerExpressions.jacobianDerivatives.get 0)))
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 1).eval (environment point))
              (Matrix.RationalFunctions.eval (environment (inner.eval point))
                (outerExpressions.jacobianDerivatives.get 1))))
          (Matrix.RationalFunctions.eval (environment point) innerExpressions.jacobian))
        (Matrix.mul (Matrix.RationalFunctions.eval (environment (inner.eval point)) outerExpressions.jacobian)
          (Matrix.RationalFunctions.eval (environment point) (innerExpressions.jacobianDerivatives.get direction)))) :
    innerPullback.source.derivative point direction = directPullback.source.derivative point direction := by
  let x := ((innerExpressions.first.get direction).get 0).eval (environment point)
  let y := ((innerExpressions.first.get direction).get 1).eval (environment point)
  let target := targetMetric.formAt (outer.eval (inner.eval point))
  let first := Matrix.RationalFunctions.eval (environment (inner.eval point)) outerExpressions.jacobian
  let second := Matrix.RationalFunctions.eval (environment point) innerExpressions.jacobian
  let firstVariation := Matrix.add
    (Matrix.scalarScale x (Matrix.RationalFunctions.eval (environment (inner.eval point))
      (outerExpressions.jacobianDerivatives.get 0)))
    (Matrix.scalarScale y (Matrix.RationalFunctions.eval (environment (inner.eval point))
      (outerExpressions.jacobianDerivatives.get 1)))
  let secondVariation := Matrix.RationalFunctions.eval (environment point)
    (innerExpressions.jacobianDerivatives.get direction)
  let targetVariation := Matrix.add
    (Matrix.scalarScale (((compositeExpressions.first.get direction).get 0).eval (environment point))
      (targetMetric.derivative (outer.eval (inner.eval point)) 0))
    (Matrix.scalarScale (((compositeExpressions.first.get direction).get 1).eval (environment point))
      (targetMetric.derivative (outer.eval (inner.eval point)) 1))
  have directMetricDefined : targetMetric.Defined (composite.eval point) := image.symm ▸ metricDefined
  have intermediateDefined := outerPullback.source_defined (inner.eval point) outerDefined metricDefined
  have column := first_of_jacobian_mul point direction jacobian
  have along := source_derivative_along outerPullback (inner.eval point) outerDefined metricDefined x y
  rewrite [outerPullback.composed_eq, targetMetric.compose_form outer _ outerDefined metricDefined,
    targetMetric.compose_derivative outerExpressions _ outerDefined metricDefined 0,
    targetMetric.compose_derivative outerExpressions _ outerDefined metricDefined 1] at along
  have combined :
      Matrix.add (Matrix.scalarScale x (outerPullback.source.derivative (inner.eval point) 0))
        (Matrix.scalarScale y (outerPullback.source.derivative (inner.eval point) 1)) =
      target.pullbackVariation first firstVariation targetVariation := by
    dsimp only [targetVariation]
    rewrite [column.1, column.2]
    apply along.trans
    apply Matrix.ext <;>
      dsimp only [Gram.pullbackVariation, targetVariation, target, first, firstVariation, x, y, Matrix.add,
      Matrix.scalarScale, Matrix.mul, Matrix.transpose] <;> ring1
  have left : innerPullback.source.derivative point direction =
      (outerPullback.source.formAt (inner.eval point)).pullbackVariation second secondVariation
        (Matrix.add (Matrix.scalarScale x (outerPullback.source.derivative (inner.eval point) 0))
          (Matrix.scalarScale y (outerPullback.source.derivative (inner.eval point) 1))) := by
    have actual := innerPullback.source_derivative point innerDefined intermediateDefined direction
    rewrite [innerPullback.composed_eq,
      outerPullback.source.compose_matrix inner point innerDefined intermediateDefined,
      outerPullback.source.compose_derivative innerExpressions point innerDefined intermediateDefined direction]
      at actual
    exact actual
  have right : directPullback.source.derivative point direction =
      target.pullbackVariation
        (Matrix.RationalFunctions.eval (environment point) compositeExpressions.jacobian)
        (Matrix.RationalFunctions.eval (environment point) (compositeExpressions.jacobianDerivatives.get direction))
        targetVariation := by
    have actual := directPullback.source_derivative point directDefined directMetricDefined direction
    rewrite [directPullback.composed_eq, targetMetric.compose_matrix composite point directDefined directMetricDefined,
      targetMetric.compose_derivative compositeExpressions point directDefined directMetricDefined direction,
      image] at actual
    exact actual
  rewrite [left, outerPullback.source_form (inner.eval point) outerDefined metricDefined, combined,
    Gram.pullbackVariation_mul]
  exact (congrArg₂ (fun map derivative : Matrix Rational => target.pullbackVariation map derivative targetVariation)
    jacobian.symm variation.symm).trans right.symm

/-- Independent intermediate metric jets preserve the direct composite pullback derivative.

The original intermediate field retains its own coordinate domain.
Its actual value and two first derivatives agree with the outer
pullback at the same inner image. The supplied coordinate, Jacobian
and variation composition laws then identify the source derivatives,
including at singular chart points.
-/
theorem source_derivative_compose_of_metric {nativeMetric : Field}
    (outerPullback : Pullback targetMetric outerExpressions)
    (innerPullback : Pullback nativeMetric innerExpressions)
    (directPullback : Pullback targetMetric compositeExpressions)
    (point : Point Rational) (direction : Fin 2) (innerDefined : inner.Defined point)
    (outerDefined : outer.Defined (inner.eval point)) (directDefined : composite.Defined point)
    (nativeDefined : nativeMetric.Defined (inner.eval point))
    (nativeForm : nativeMetric.formAt (inner.eval point) = outerPullback.source.formAt (inner.eval point))
    (nativeFirst : ∀ direction, nativeMetric.derivative (inner.eval point) direction =
      outerPullback.source.derivative (inner.eval point) direction)
    (metricDefined : targetMetric.Defined (outer.eval (inner.eval point)))
    (image : composite.eval point = outer.eval (inner.eval point))
    (jacobian : Matrix.RationalFunctions.eval (environment point) compositeExpressions.jacobian =
      Matrix.mul (Matrix.RationalFunctions.eval (environment (inner.eval point)) outerExpressions.jacobian)
        (Matrix.RationalFunctions.eval (environment point) innerExpressions.jacobian))
    (variation : Matrix.RationalFunctions.eval (environment point)
        (compositeExpressions.jacobianDerivatives.get direction) =
      Matrix.add
        (Matrix.mul
          (Matrix.add
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 0).eval (environment point))
              (Matrix.RationalFunctions.eval (environment (inner.eval point))
                (outerExpressions.jacobianDerivatives.get 0)))
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 1).eval (environment point))
              (Matrix.RationalFunctions.eval (environment (inner.eval point))
                (outerExpressions.jacobianDerivatives.get 1))))
          (Matrix.RationalFunctions.eval (environment point) innerExpressions.jacobian))
        (Matrix.mul (Matrix.RationalFunctions.eval (environment (inner.eval point)) outerExpressions.jacobian)
          (Matrix.RationalFunctions.eval (environment point) (innerExpressions.jacobianDerivatives.get direction)))) :
    innerPullback.source.derivative point direction = directPullback.source.derivative point direction := by
  let x := ((innerExpressions.first.get direction).get 0).eval (environment point)
  let y := ((innerExpressions.first.get direction).get 1).eval (environment point)
  let target := targetMetric.formAt (outer.eval (inner.eval point))
  let first := Matrix.RationalFunctions.eval (environment (inner.eval point)) outerExpressions.jacobian
  let second := Matrix.RationalFunctions.eval (environment point) innerExpressions.jacobian
  let firstVariation := Matrix.add
    (Matrix.scalarScale x (Matrix.RationalFunctions.eval (environment (inner.eval point))
      (outerExpressions.jacobianDerivatives.get 0)))
    (Matrix.scalarScale y (Matrix.RationalFunctions.eval (environment (inner.eval point))
      (outerExpressions.jacobianDerivatives.get 1)))
  let secondVariation := Matrix.RationalFunctions.eval (environment point)
    (innerExpressions.jacobianDerivatives.get direction)
  let targetVariation := Matrix.add
    (Matrix.scalarScale (((compositeExpressions.first.get direction).get 0).eval (environment point))
      (targetMetric.derivative (outer.eval (inner.eval point)) 0))
    (Matrix.scalarScale (((compositeExpressions.first.get direction).get 1).eval (environment point))
      (targetMetric.derivative (outer.eval (inner.eval point)) 1))
  have directMetricDefined : targetMetric.Defined (composite.eval point) := image.symm ▸ metricDefined
  have intermediateDefined := nativeDefined
  have column := first_of_jacobian_mul point direction jacobian
  have along := source_derivative_along outerPullback (inner.eval point) outerDefined metricDefined x y
  rewrite [outerPullback.composed_eq, targetMetric.compose_form outer _ outerDefined metricDefined,
    targetMetric.compose_derivative outerExpressions _ outerDefined metricDefined 0,
    targetMetric.compose_derivative outerExpressions _ outerDefined metricDefined 1] at along
  have combined :
      Matrix.add (Matrix.scalarScale x (outerPullback.source.derivative (inner.eval point) 0))
        (Matrix.scalarScale y (outerPullback.source.derivative (inner.eval point) 1)) =
      target.pullbackVariation first firstVariation targetVariation := by
    dsimp only [targetVariation]
    rewrite [column.1, column.2]
    apply along.trans
    apply Matrix.ext <;>
      dsimp only [Gram.pullbackVariation, targetVariation, target, first, firstVariation, x, y, Matrix.add,
      Matrix.scalarScale, Matrix.mul, Matrix.transpose] <;> ring1
  have left : innerPullback.source.derivative point direction =
      (outerPullback.source.formAt (inner.eval point)).pullbackVariation second secondVariation
        (Matrix.add (Matrix.scalarScale x (outerPullback.source.derivative (inner.eval point) 0))
          (Matrix.scalarScale y (outerPullback.source.derivative (inner.eval point) 1))) := by
    have actual := innerPullback.source_derivative point innerDefined intermediateDefined direction
    rewrite [innerPullback.composed_eq,
      nativeMetric.compose_matrix inner point innerDefined intermediateDefined,
      nativeMetric.compose_derivative innerExpressions point innerDefined intermediateDefined direction,
      nativeForm, nativeFirst 0, nativeFirst 1]
      at actual
    exact actual
  have right : directPullback.source.derivative point direction =
      target.pullbackVariation
        (Matrix.RationalFunctions.eval (environment point) compositeExpressions.jacobian)
        (Matrix.RationalFunctions.eval (environment point) (compositeExpressions.jacobianDerivatives.get direction))
        targetVariation := by
    have actual := directPullback.source_derivative point directDefined directMetricDefined direction
    rewrite [directPullback.composed_eq, targetMetric.compose_matrix composite point directDefined directMetricDefined,
      targetMetric.compose_derivative compositeExpressions point directDefined directMetricDefined direction,
      image] at actual
    exact actual
  rewrite [left, outerPullback.source_form (inner.eval point) outerDefined metricDefined, combined,
    Gram.pullbackVariation_mul]
  exact (congrArg₂ (fun map derivative : Matrix Rational => target.pullbackVariation map derivative targetVariation)
    jacobian.symm variation.symm).trans right.symm

end DerivativeComposition

/-- Unit Jacobian denominators read the complete original determinant quotient with its exact common padding.

The original source metric and composed target caches remain unchanged.
Both original numerator and denominator are compared as finite polynomial
tables, including possible zeros. The common factor is retained explicitly,
so this law cancels no denominator or rational-expression identity.
-/
theorem source_determinant_of_unit_jacobian (pullback : Pullback metric expressions)
    (unit : expressions.jacobian.a.denominator = Sparse.constant 1 ∧
      expressions.jacobian.b.denominator = Sparse.constant 1 ∧
      expressions.jacobian.c.denominator = Sparse.constant 1 ∧
      expressions.jacobian.d.denominator = Sparse.constant 1) :
    let common := pullback.composed.determinant.denominator
    let padding := Sparse.mul common (Sparse.mul common common)
    pullback.source.determinant =
      ⟨Sparse.mul (Sparse.mul (Sparse.mul expressions.determinant.numerator expressions.determinant.numerator)
        pullback.composed.determinant.numerator) padding,
        Sparse.mul pullback.composed.determinant.denominator padding⟩ := by
  dsimp only
  rewrite [pullback.source_eq, pullback.product_eq, expressions.determinant_eq]
  dsimp only [Field.determinant, Field.matrixExpressions, Matrix.mul, Matrix.transpose, Matrix.determinant,
    RationalFunction.sub, RationalFunction.add, RationalFunction.neg, RationalFunction.mul,
    HAdd.hAdd, HSub.hSub, HMul.hMul, Add.add, Sub.sub, Mul.mul, Neg.neg,
    RationalFunction.instAdd, RationalFunction.instSub, RationalFunction.instMul, RationalFunction.instNeg]
  rewrite [unit.1, unit.2.1, unit.2.2.1, unit.2.2.2]
  apply congrArg₂ (fun numerator denominator => (⟨numerator, denominator⟩ : RationalFunction 2))
  all_goals
    have mul_spec (left right : Sparse Rational 2) : left.mul right = left * right := rfl
    have add_spec (left right : Sparse Rational 2) : left.add right = left + right := rfl
    have neg_spec (value : Sparse Rational 2) : value.neg = -value := rfl
    simp only [mul_spec, add_spec, neg_spec, Sparse.constant_one]
    ring1

/-- The same original rational pullback retains its signed-Jacobian-square determinant coefficient identity.

The actual composed metric, supplied Jacobian and original matrix-product
caches determine both cross-products. Finite sparse-ring algebra proves
their equality with every displayed denominator retained; no unit-coordinate
assumption, denominator cancellation or pointwise reconstruction is used.
-/
theorem source_determinant_identity (pullback : Pullback metric expressions) :
    pullback.source.determinant.Identity
      (RationalFunction.mul (RationalFunction.mul expressions.determinant expressions.determinant)
        pullback.composed.determinant) := by
  rewrite [pullback.source_eq, pullback.product_eq, expressions.determinant_eq]
  apply congrArg Sparse.terms
  dsimp only [Field.determinant, Field.matrixExpressions, Matrix.mul, Matrix.transpose, Matrix.determinant,
    RationalFunction.sub, RationalFunction.add, RationalFunction.neg, RationalFunction.mul,
    HAdd.hAdd, HSub.hSub, HMul.hMul, Add.add, Sub.sub, Mul.mul, Neg.neg,
    RationalFunction.instAdd, RationalFunction.instSub, RationalFunction.instMul, RationalFunction.instNeg]
  have multiply (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
  have add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl
  have negate (value : Sparse Rational 2) : Sparse.neg value = -value := rfl
  simp only [multiply, add, negate]
  ring1

end Pullback

end Purelib.Geometry.Plane.Metric.Field
