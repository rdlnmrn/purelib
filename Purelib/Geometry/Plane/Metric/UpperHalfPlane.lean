module

public import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Conformal
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Tactic.Ring

/-! The rational upper half-plane metric and its constant Gaussian curvature. -/

namespace Purelib.Geometry.Plane.Metric.UpperHalfPlane

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction (coordinate)
open Point (environment)

/-- The reciprocal of the height coordinate as a displayed rational function. -/
private def reciprocal : RationalFunction 2 := RationalFunction.inv (coordinate 1)

/-- The coefficient of both diagonal entries of the upper half-plane metric. -/
private def coefficient : RationalFunction 2 := RationalFunction.mul reciprocal reciprocal

/-- The conformal metric with coefficient one over the squared height on the upper half-plane. -/
public def metric : Field := Field.conformal coefficient

/-- Evaluating the displayed vertical coordinate gives the original height. -/
private theorem height_eval (point : Point Rational) : (coordinate 1).eval (environment point) = point.y :=
  (RationalFunction.eval_coordinate _ _).trans (Point.environment_one point)

/-- The reciprocal height is defined wherever the original height is nonzero. -/
private theorem reciprocal_defined (point : Point Rational) (nonzero : point.y ≠ 0) :
    reciprocal.Defined (environment point) :=
  RationalFunction.defined_inv _ _ ((height_eval point).symm ▸ nonzero)

/-- The displayed reciprocal reads the scalar reciprocal of the original height. -/
private theorem reciprocal_eval (point : Point Rational) (nonzero : point.y ≠ 0) :
    reciprocal.eval (environment point) = point.y⁻¹ := by
  rewrite [reciprocal, RationalFunction.eval_inv (environment point) (coordinate 1)
    (RationalFunction.defined_ofPolynomial _ _)
    ((height_eval point).symm ▸ nonzero), height_eval]
  rfl

/-- The conformal coefficient reads the square of the reciprocal height. -/
private theorem coefficient_eval (point : Point Rational) (nonzero : point.y ≠ 0) :
    coefficient.eval (environment point) = (point.y⁻¹) ^ 2 := by
  rewrite [coefficient, RationalFunction.eval_mul, reciprocal_eval point nonzero, pow_two]
  rfl

/-- At nonzero height both diagonal entries equal the squared reciprocal height. -/
public theorem formAt (point : Point Rational) (nonzero : point.y ≠ 0) :
    metric.formAt point = Gram.ofCoefficients ((point.y⁻¹) ^ 2) 0 ((point.y⁻¹) ^ 2) := by
  rewrite [metric, Field.Conformal.formAt, coefficient_eval point nonzero]
  rfl

/-- Nonzero height gives a defined, positive metric. -/
public theorem admitted (point : Point Rational) (nonzero : point.y ≠ 0) : metric.Admitted point := by
  have reciprocalDefined := reciprocal_defined point nonzero
  apply Field.Conformal.admitted coefficient point
    (RationalFunction.defined_mul _ _ _ reciprocalDefined reciprocalDefined)
  rewrite [coefficient_eval point nonzero]
  exact Fraction.Order.Arithmetic.exact_rational_sq_pos (Fraction.Field.inv_ne_zero_direct nonzero)

/-- The reciprocal height's first partial is zero horizontally and minus its square vertically. -/
private theorem reciprocal_first (point : Point Rational) (nonzero : point.y ≠ 0) (direction : Fin 2) :
    (reciprocal.derivative direction).eval (environment point) =
      -(if (1 : Fin 2) = direction then 1 else 0) * (point.y⁻¹) ^ 2 := by
  rewrite [reciprocal, RationalFunction.derivative_eval_inv direction (environment point) (coordinate 1)
    (RationalFunction.defined_ofPolynomial _ _) ((height_eval point).symm ▸ nonzero),
    RationalFunction.derivative_eval_coordinate, height_eval, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.inv_mul_direct, pow_two]
  rfl

/-- The reciprocal height's repeated partial reads twice its cube in the vertical direction. -/
private theorem reciprocal_second (point : Point Rational) (nonzero : point.y ≠ 0) (direction : Fin 2) :
    ((reciprocal.derivative direction).derivative direction).eval (environment point) =
      2 * (if (1 : Fin 2) = direction then (1 : Rational) else 0) ^ 2 * (point.y⁻¹) ^ 3 := by
  rewrite [reciprocal, RationalFunction.derivative_eval_second_inv direction direction (environment point)
    (coordinate 1)
    (RationalFunction.defined_ofPolynomial _ _) ((height_eval point).symm ▸ nonzero),
    RationalFunction.derivative_eval_second_coordinate, RationalFunction.derivative_eval_coordinate, height_eval,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]
  ring1

/-- The diagonal coefficient's first partial reads minus twice the cube of the reciprocal height vertically. -/
private theorem coefficient_first (point : Point Rational) (nonzero : point.y ≠ 0) (direction : Fin 2) :
    (coefficient.derivative direction).eval (environment point) =
      (-2) * (if (1 : Fin 2) = direction then 1 else 0) * (point.y⁻¹) ^ 3 := by
  have defined := reciprocal_defined point nonzero
  rewrite [coefficient, RationalFunction.derivative_eval_mul _ _ _ _ defined defined,
    reciprocal_first point nonzero, reciprocal_eval point nonzero]
  ring1

/-- The diagonal coefficient's repeated partial reads six times the fourth power of reciprocal height vertically. -/
private theorem coefficient_second (point : Point Rational) (nonzero : point.y ≠ 0) (direction : Fin 2) :
    ((coefficient.derivative direction).derivative direction).eval (environment point) =
      6 * (if (1 : Fin 2) = direction then (1 : Rational) else 0) ^ 2 * (point.y⁻¹) ^ 4 := by
  have defined := reciprocal_defined point nonzero
  rewrite [coefficient, RationalFunction.derivative_eval_second_mul _ _ _ _ _ defined defined,
    reciprocal_second point nonzero, reciprocal_first point nonzero, reciprocal_eval point nonzero]
  ring1

/-- The metric has Gaussian curvature minus one at every rational point of nonzero height. -/
public theorem gaussian (point : Point Rational) (nonzero : point.y ≠ 0) :
    (Curvature.Expressions.ofConnection (.ofPartials (.ofMetric metric))).gaussian.eval
      (environment point) = -1 := by
  let connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
  let values := Curvature.Values.ofExpressions connection point (admitted point nonzero)
  rewrite [Curvature.Expressions.gaussian_eval _ values.curvature]
  have actual := Connection.Conformal.gaussian_mul_cube (coefficient := coefficient) values.curvature
  have reciprocalNonzero := Fraction.Field.inv_ne_zero_direct nonzero
  have squareNonzero : (point.y⁻¹) ^ 2 ≠ 0 := by
    rewrite [pow_two]
    exact Fraction.Field.mul_ne_zero_direct reciprocalNonzero reciprocalNonzero
  apply Fraction.Field.mul_right_cancel_of_ne
    (Fraction.Field.mul_ne_zero_direct (Fraction.Field.mul_ne_zero_direct squareNonzero squareNonzero) squareNonzero)
  rewrite [coefficient_eval point nonzero, coefficient_first point nonzero,
    coefficient_first point nonzero, coefficient_second point nonzero,
    coefficient_second point nonzero, ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0), ite_eq_left rfl,
    Fraction.Field.div_eq_mul_inv_direct] at actual
  refine actual.trans ?_
  calc
    _ = -(2 * (2 : Rational)⁻¹) * (point.y⁻¹) ^ 6 := by ring1
    _ = (-1) * ((point.y⁻¹) ^ 2 * (point.y⁻¹) ^ 2 * (point.y⁻¹) ^ 2) := by
      rewrite [show (2 : Rational) * (2 : Rational)⁻¹ = 1 by decide +kernel]
      ring1

end Purelib.Geometry.Plane.Metric.UpperHalfPlane
