module

public import Purelib.Geometry.Plane.PolynomialForm
public import Purelib.Geometry.Plane.Point.RationalMap.Polynomial
public import Purelib.Polynomial.Multivariate.Composition
import Purelib.Polynomial.Multivariate.Rational.Composition
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual polynomial model pullbacks through retained map banks

Both original model coefficients are composed once with the original map
numerator tables. Each pulled coefficient consumes the same supplied map
first bank. Literal unit-denominator evidence identifies those actual caches
with the original coordinate and quotient derivatives. The same retained
second bank proves the genuine mixed-partial cancellation.
-/

public section

namespace Purelib.Geometry.Plane.PolynomialForm.Pullback

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)

variable {map : RationalMap}

/-- Compose both source polynomials once and contract them with the same original stored first-partial bank. -/
@[expose] def coefficients (expressions : RationalMap.Expressions map)
    (original : VectorData (Sparse Rational 2) 2) : VectorData (Sparse Rational 2) 2 :=
  let coordinates := fun component => (Point.environment map component).numerator
  let horizontal := (original 0).compose coordinates
  let vertical := (original 1).compose coordinates
  vectorOfFn (fun direction => Sparse.add
    (Sparse.mul horizontal ((expressions.first.get direction).get 0).numerator)
    (Sparse.mul vertical ((expressions.first.get direction).get 1).numerator))

/-- Each bounded pullback coefficient retains both same compositions and same stored first-partial entries. -/
theorem coefficients_get (expressions : RationalMap.Expressions map) (original : VectorData (Sparse Rational 2) 2)
    (direction : Fin 2) :
    coefficients expressions original direction = Sparse.add
      (Sparse.mul ((original 0).compose (fun component => (Point.environment map component).numerator))
        ((expressions.first.get direction).get 0).numerator)
      (Sparse.mul ((original 1).compose (fun component => (Point.environment map component).numerator))
        ((expressions.first.get direction).get 1).numerator) := by
  dsimp only [coefficients]
  rewrite [vectorOfFn_apply]
  rfl

/-- The actual coefficient composition reads the same source polynomial at the original map image. -/
private theorem composed_eval (unit : map.UnitDenominators) (input : Sparse Rational 2) (point : Point Rational) :
    (input.compose (fun component => (Point.environment map component).numerator)).eval (Point.environment point) =
      input.eval (Point.environment (map.eval point)) := by
  rewrite [Sparse.eval_compose]
  exact Sparse.eval_congr input _ _ (unit.coordinate_eval point)

/-- Genuine sparse partials of the actual composition read the same retained first-bank numerator variations. -/
private theorem composed_partial (unit : map.UnitDenominators) (expressions : RationalMap.Expressions map)
    (input : Sparse Rational 2) (point : Point Rational) (direction : Fin 2) :
    (Sparse.derivative direction (input.compose (fun component => (Point.environment map component).numerator))).eval
        (Point.environment point) =
      (Sparse.derivative 0 input).eval (Point.environment (map.eval point)) *
          ((expressions.first.get direction).get 0).numerator.eval (Point.environment point) +
        (Sparse.derivative 1 input).eval (Point.environment (map.eval point)) *
          ((expressions.first.get direction).get 1).numerator.eval (Point.environment point) := by
  rewrite [Sparse.eval_partial_compose]
  have first := Sparse.eval_congr (Sparse.derivative 0 input) _ _ (unit.coordinate_eval point)
  have second := Sparse.eval_congr (Sparse.derivative 1 input) _ _ (unit.coordinate_eval point)
  rewrite [first, second, unit.coordinate_partial expressions point direction 0,
    unit.coordinate_partial expressions point direction 1]
  rfl

/-- The original pulled coefficient reads the same source model contracted with its same stored actual map variation. -/
theorem coefficients_eval (unit : map.UnitDenominators) (expressions : RationalMap.Expressions map)
    (original : VectorData (Sparse Rational 2) 2) (point : Point Rational) (direction : Fin 2) :
    (coefficients expressions original direction).eval (Point.environment point) =
      (original 0).eval (Point.environment (map.eval point)) *
          ((expressions.first.get direction).get 0).eval (Point.environment point) +
        (original 1).eval (Point.environment (map.eval point)) *
          ((expressions.first.get direction).get 1).eval (Point.environment point) := by
  rewrite [coefficients_get, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul,
    composed_eval unit, composed_eval unit, unit.first_eval expressions point direction 0,
    unit.first_eval expressions point direction 1]
  rfl

/-- Differentiation of the actual pulled coefficient consumes source partials and stored map variations. -/
private theorem coefficient_partial (unit : map.UnitDenominators) (expressions : RationalMap.Expressions map)
    (original : VectorData (Sparse Rational 2) 2) (point : Point Rational) (outer inner : Fin 2) :
    (Sparse.derivative outer (coefficients expressions original inner)).eval (Point.environment point) =
      ((Sparse.derivative 0 (original 0)).eval (Point.environment (map.eval point)) *
            ((expressions.first.get outer).get 0).numerator.eval (Point.environment point) +
          (Sparse.derivative 1 (original 0)).eval (Point.environment (map.eval point)) *
            ((expressions.first.get outer).get 1).numerator.eval (Point.environment point)) *
        ((expressions.first.get inner).get 0).numerator.eval (Point.environment point) +
      (original 0).eval (Point.environment (map.eval point)) *
        (Sparse.derivative outer ((expressions.first.get inner).get 0).numerator).eval (Point.environment point) +
      (((Sparse.derivative 0 (original 1)).eval (Point.environment (map.eval point)) *
              ((expressions.first.get outer).get 0).numerator.eval (Point.environment point) +
            (Sparse.derivative 1 (original 1)).eval (Point.environment (map.eval point)) *
              ((expressions.first.get outer).get 1).numerator.eval (Point.environment point)) *
          ((expressions.first.get inner).get 1).numerator.eval (Point.environment point) +
        (original 1).eval (Point.environment (map.eval point)) *
          (Sparse.derivative outer ((expressions.first.get inner).get 1).numerator).eval
            (Point.environment point)) := by
  rewrite [coefficients_get, Sparse.eval_partial_add, Sparse.eval_partial_mul, Sparse.eval_partial_mul,
    composed_partial unit expressions, composed_partial unit expressions, composed_eval unit, composed_eval unit]
  rfl

/-- Pull a polynomial two-form back through the original polynomial coordinates.

Both signed Jacobian products consume the same retained first-derivative
bank. The target coefficient is composed with the original coordinate
numerators. The polynomial readback requires literal unit denominators.
-/
def density {map : RationalMap} (expressions : RationalMap.Expressions map) (target : Sparse Rational 2) :
    Sparse Rational 2 :=
  let horizontal := expressions.first.get 0
  let vertical := expressions.first.get 1
  let determinant := Sparse.sub (Sparse.mul (horizontal.get 0).numerator (vertical.get 1).numerator)
    (Sparse.mul (vertical.get 0).numerator (horizontal.get 1).numerator)
  Sparse.mul determinant (target.compose (fun index => (Point.environment map index).numerator))

/-- The pulled polynomial reads the original image density times the signed Jacobian. -/
theorem density_eval {map : RationalMap} (unit : map.UnitDenominators)
    (expressions : RationalMap.Expressions map) (target : Sparse Rational 2) (point : Point Rational) :
    (density expressions target).eval (Point.environment point) =
      expressions.determinant.eval (Point.environment point) * target.eval (Point.environment (map.eval point)) := by
  dsimp only [density]
  rewrite [Sparse.eval_mul, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_mul, composed_eval unit,
    unit.first_eval expressions point 0 0, unit.first_eval expressions point 1 1,
    unit.first_eval expressions point 1 0, unit.first_eval expressions point 0 1,
    expressions.determinant_eval point (unit.defined point), expressions.jacobian_eq]
  rfl

/-- The actual original polynomial exterior pulls back by the determinant of the same retained map Jacobian.

Genuine coefficient chain and product rules differentiate the actual pulled
tables. The supplied original second bank cancels both ordered mixed terms.
The same retained determinant expression supplies the signed Jacobian factor;
no nonsingularity or region integration premise is required.
-/
theorem exterior_eval (unit : map.UnitDenominators) (expressions : RationalMap.Expressions map)
    (original : VectorData (Sparse Rational 2) 2) (point : Point Rational) :
    (PolynomialForm.exterior (coefficients expressions original)).eval (Point.environment point) =
      expressions.determinant.eval (Point.environment point) *
        (PolynomialForm.exterior original).eval (Point.environment (map.eval point)) := by
  dsimp only [PolynomialForm.exterior]
  rewrite [Sparse.eval_sub, coefficient_partial unit expressions original point 0 1,
    coefficient_partial unit expressions original point 1 0,
    unit.mixed_partials expressions point 0, unit.mixed_partials expressions point 1,
    expressions.determinant_eval point (unit.defined point), expressions.jacobian_eq, Sparse.eval_sub]
  simp only [-eq_self, -iff_self, unit.first_eval expressions point 0 0, unit.first_eval expressions point 0 1,
    unit.first_eval expressions point 1 0, unit.first_eval expressions point 1 1]
  change _ =
    (((expressions.first.get 0).get 0).eval (Point.environment point) *
        ((expressions.first.get 1).get 1).eval (Point.environment point) -
      ((expressions.first.get 1).get 0).eval (Point.environment point) *
        ((expressions.first.get 0).get 1).eval (Point.environment point)) *
      ((Sparse.derivative 0 (original 1)).eval (Point.environment (map.eval point)) -
        (Sparse.derivative 1 (original 0)).eval (Point.environment (map.eval point)))
  ring1

end Purelib.Geometry.Plane.PolynomialForm.Pullback
