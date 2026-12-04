module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Genuine second partials of the stereographic overlap

The original reflected reciprocal-radius map supplies both ordered second
coordinate partials. Every readback differentiates the original rational
coordinates and retains the original denominator domain. The same original
map differential reads its stored second bank on the actual unit equator.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The actual ordered second partials of the original overlap coordinates follow their genuine quotient rule. -/
theorem second_eval (point : Point Rational) (overlap : Overlap point) (outer inner : Fin 2) :
    (⟨(((expressions.second.get outer).get inner).get 0).eval (Point.environment point),
      (((expressions.second.get outer).get inner).get 1).eval (Point.environment point)⟩ : Point Rational) =
      let radius := radiusSquared.eval (Point.environment point)
      let u := Point.environment point outer
      let v := Point.environment point inner
      let variation := (8 * u * v - 2 * radius * (if inner = outer then 1 else 0)) /
        (radius * radius * radius)
      ⟨-2 * ((if (0 : Fin 2) = inner then 1 else 0) * u +
          (if (0 : Fin 2) = outer then 1 else 0) * v) / (radius * radius) + point.x * variation,
        2 * ((if (1 : Fin 2) = inner then 1 else 0) * u +
          (if (1 : Fin 2) = outer then 1 else 0) * v) / (radius * radius) - point.y * variation⟩ := by
  rewrite [expressions.second_original, expressions.second_original,
    Point.environment_zero, Point.environment_one]
  dsimp only [map]
  rewrite [RationalFunction.derivative_eval_second_neg,
    RationalFunction.derivative_eval_second_div outer inner _ (RationalFunction.coordinate 0) radiusSquared
      (RationalFunction.defined_ofPolynomial _ _) (radiusSquared_defined point) overlap.ne',
    RationalFunction.derivative_eval_second_div outer inner _ (RationalFunction.coordinate 1) radiusSquared
      (RationalFunction.defined_ofPolynomial _ _) (radiusSquared_defined point) overlap.ne',
    RationalFunction.derivative_eval_second_coordinate, RationalFunction.derivative_eval_second_coordinate,
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate,
    RationalFunction.derivative_eval_coordinate, RationalFunction.derivative_eval_coordinate,
    RationalFunction.eval_coordinate, RationalFunction.eval_coordinate,
    radiusSquared_derivative, radiusSquared_derivative, radiusSquared_second,
    Point.environment_zero, Point.environment_one]
  apply Point.ext <;> dsimp only <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The same retained original second bank gives the equatorial first-column Jacobian variation.

The actual stored quotient derivatives are read directly, including their
radial terms. Unit radius simplifies only their original scalar denominators;
no differential identity is inferred from a restricted value formula.
-/
theorem first_column_variation_on_circle {point : Point Rational}
    {admission : expressions.Admitted point} (data : RationalMap.Differential expressions point admission)
    (unit : radiusSquared.eval (Point.environment point) = 1) (direction : Fin 2) :
    (⟨(data.derivatives.get direction).a, (data.derivatives.get direction).c⟩ : Point Rational) =
      let u := Point.environment point direction
      ⟨-2 * (u + (if (0 : Fin 2) = direction then 1 else 0) * point.x) +
          point.x * (8 * u * point.x - 2 * (if (0 : Fin 2) = direction then 1 else 0)),
        2 * (if (1 : Fin 2) = direction then 1 else 0) * point.x -
          point.y * (8 * u * point.x - 2 * (if (0 : Fin 2) = direction then 1 else 0))⟩ := by
  have overlap : Overlap point := by change 0 < radiusSquared.eval (Point.environment point); rewrite [unit]; decide
  have original := (data.coordinateSecondDerivative_eq direction 0).trans (second_eval point overlap direction 0)
  change (⟨(data.derivatives.get direction).a, (data.derivatives.get direction).c⟩ : Point Rational) = _ at original
  rewrite [unit, Point.environment_zero] at original
  apply original.trans
  apply Point.ext <;> dsimp only <;>
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
      show (1 : Rational) * 1 = 1 from by decide,
      show (1 : Rational)⁻¹ = 1 from by decide,
      Fraction.Field.div_eq_mul_inv_direct] <;> ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Transition
