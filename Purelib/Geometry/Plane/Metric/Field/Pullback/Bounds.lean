module

public import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.RationalFunctions.Multivariate.Bounds
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Polynomial.Multivariate.Evaluation

/-!
# Actual denominator floors in retained metric pullbacks

Original coordinate and target denominator floors propagate through their
literal quotient composition, Jacobian, matrix product and actual source
coefficient derivatives. The retained metric, map and derivative banks are
unchanged. No normalized coefficient, replacement domain or desired bound
on the resulting source expressions is an input.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Field.Pullback

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The four actual entries of one retained matrix have literal denominator floors at the same environment. -/
private abbrev MatrixFloors (matrix : Matrix (RationalFunction 2)) (point : Point Rational) : Prop :=
  1 ≤ matrix.a.denominator.eval (environment point) ∧
    1 ≤ matrix.b.denominator.eval (environment point) ∧
      1 ≤ matrix.c.denominator.eval (environment point) ∧
        1 ≤ matrix.d.denominator.eval (environment point)

/-- The original matrix dot product propagates its four actual quotient denominator floors. -/
private theorem dot_floor (a b c d : RationalFunction 2) (point : Point Rational)
    (first : 1 ≤ a.denominator.eval (environment point))
    (second : 1 ≤ b.denominator.eval (environment point))
    (third : 1 ≤ c.denominator.eval (environment point))
    (last : 1 ≤ d.denominator.eval (environment point)) :
    1 ≤ (RationalFunction.add (RationalFunction.mul a c)
      (RationalFunction.mul b d)).denominator.eval (environment point) :=
  RationalFunction.add_denominator_one_le _ _ _
    (RationalFunction.mul_denominator_one_le _ _ _ first third)
    (RationalFunction.mul_denominator_one_le _ _ _ second last)

/-- The original matrix product retains all four true denominator floors from its supplied two matrix caches. -/
private theorem product_floors (first last : Matrix (RationalFunction 2)) (point : Point Rational)
    (firstFloors : MatrixFloors first point) (lastFloors : MatrixFloors last point) :
    MatrixFloors (Matrix.mul first last) point :=
  ⟨dot_floor _ _ _ _ point firstFloors.1 firstFloors.2.1 lastFloors.1 lastFloors.2.2.1,
    dot_floor _ _ _ _ point firstFloors.1 firstFloors.2.1 lastFloors.2.1 lastFloors.2.2.2,
    dot_floor _ _ _ _ point firstFloors.2.2.1 firstFloors.2.2.2 lastFloors.1 lastFloors.2.2.1,
    dot_floor _ _ _ _ point firstFloors.2.2.1 firstFloors.2.2.2 lastFloors.2.1 lastFloors.2.2.2⟩

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}

/-- Original coordinate and target floors derive the literal source-metric denominator floors.

The original composed coefficient cache and both retained Jacobian product
occurrences supply the actual denominator factors. Every map first partial
uses its original quotient-rule square. The source coefficients are read
through the supplied pullback's constructor equations, without rebuilding
its metric, composition, Jacobian or product.
-/
theorem source_denominators_one_le (pullback : Pullback metric expressions) (point : Point Rational)
    (coordinateFloors : 1 ≤ map.x.denominator.eval (environment point) ∧
      1 ≤ map.y.denominator.eval (environment point))
    (targetFloors : 1 ≤ metric.xx.denominator.eval (environment (map.eval point)) ∧
      1 ≤ metric.xy.denominator.eval (environment (map.eval point)) ∧
        1 ≤ metric.yy.denominator.eval (environment (map.eval point))) :
    1 ≤ pullback.source.xx.denominator.eval (environment point) ∧
      1 ≤ pullback.source.xy.denominator.eval (environment point) ∧
        1 ≤ pullback.source.yy.denominator.eval (environment point) := by
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  have coordinates (index : Fin 2) :
      1 ≤ (environment map index).denominator.eval (environment point) := by
    rcases positions index with rfl | rfl
    · exact coordinateFloors.1
    · exact coordinateFloors.2
  have composed (input : RationalFunction 2)
      (floor : 1 ≤ input.denominator.eval (environment (map.eval point))) :
      1 ≤ (input.compose (environment map)).denominator.eval (environment point) := by
    have reading := Sparse.eval_congr input.denominator _ _ (map.coordinate_eval point)
    have original : 1 ≤ input.denominator.eval
        (fun index => (environment map index).eval (environment point)) := floor.trans_eq reading
    exact original.trans (input.compose_denominator_lower (environment map) (environment point)
      coordinates ((by decide : (0 : Rational) ≤ 1).trans original))
  have first (direction component : Fin 2) :
      1 ≤ ((expressions.first.get direction).get component).denominator.eval (environment point) := by
    rewrite [expressions.first_eq direction component]
    exact RationalFunction.derivative_denominator_one_le _ _ _ (coordinates component)
  have jacobian : MatrixFloors expressions.jacobian point := by
    rewrite [expressions.jacobian_eq]
    exact ⟨first 0 0, first 1 0, first 0 1, first 1 1⟩
  have transpose : MatrixFloors expressions.jacobian.transpose point :=
    ⟨jacobian.1, jacobian.2.2.1, jacobian.2.1, jacobian.2.2.2⟩
  have metricFloors : MatrixFloors pullback.composed.matrixExpressions point := by
    rewrite [pullback.composed_eq]
    exact ⟨composed metric.xx targetFloors.1, composed metric.xy targetFloors.2.1,
      composed metric.xy targetFloors.2.1, composed metric.yy targetFloors.2.2⟩
  have product : MatrixFloors pullback.product point := by
    rewrite [pullback.product_eq]
    exact product_floors _ _ point transpose (product_floors _ _ point metricFloors jacobian)
  rewrite [pullback.source_eq]
  exact ⟨product.1, product.2.1, product.2.2.2⟩

/-- The same retained source determinant has its true literal denominator floor from the original pullback data. -/
theorem determinant_denominator_one_le (pullback : Pullback metric expressions) (point : Point Rational)
    (coordinateFloors : 1 ≤ map.x.denominator.eval (environment point) ∧
      1 ≤ map.y.denominator.eval (environment point))
    (targetFloors : 1 ≤ metric.xx.denominator.eval (environment (map.eval point)) ∧
      1 ≤ metric.xy.denominator.eval (environment (map.eval point)) ∧
        1 ≤ metric.yy.denominator.eval (environment (map.eval point))) :
    1 ≤ pullback.source.determinant.denominator.eval (environment point) := by
  have floors := pullback.source_denominators_one_le point coordinateFloors targetFloors
  exact RationalFunction.add_denominator_one_le _ _ _
    (RationalFunction.mul_denominator_one_le _ _ _ floors.1 floors.2.2)
    (RationalFunction.mul_denominator_one_le _ _ _ floors.2.1 floors.2.1)

/-- The supplied original source first-jet bank inherits actual floors without recomputing any derivative cache. -/
theorem first_denominators_one_le (pullback : Pullback metric expressions)
    (partials : Field.Expressions pullback.source) (point : Point Rational)
    (coordinateFloors : 1 ≤ map.x.denominator.eval (environment point) ∧
      1 ≤ map.y.denominator.eval (environment point))
    (targetFloors : 1 ≤ metric.xx.denominator.eval (environment (map.eval point)) ∧
      1 ≤ metric.xy.denominator.eval (environment (map.eval point)) ∧
        1 ≤ metric.yy.denominator.eval (environment (map.eval point))) (direction : Fin 2) :
    1 ≤ (partials.first.get direction).xx.denominator.eval (environment point) ∧
      1 ≤ (partials.first.get direction).xy.denominator.eval (environment point) ∧
        1 ≤ (partials.first.get direction).yy.denominator.eval (environment point) := by
  have floors := pullback.source_denominators_one_le point coordinateFloors targetFloors
  rewrite [partials.first_eq direction]
  exact ⟨RationalFunction.derivative_denominator_one_le _ _ _ floors.1,
    RationalFunction.derivative_denominator_one_le _ _ _ floors.2.1,
    RationalFunction.derivative_denominator_one_le _ _ _ floors.2.2⟩

end Purelib.Geometry.Plane.Metric.Field.Pullback
