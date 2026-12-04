module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame
public import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Polynomial.Multivariate.Evaluation

/-!
# Actual stereographic frame-coordinate denominators on the equator

The original overlap has unit coordinate denominators at a unit-radius
point. Its actual coefficient substitutions therefore retain their original
outer denominator readings. The original frame-coordinate formulas have
denominator four; no expanded coefficient table is assumed.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original sphere density's actual denominator reads four at each original unit-radius point. -/
theorem density_denominator_on_circle (point : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1) :
    density.denominator.eval (Point.environment point) = 4 := by
  have numerator := denominator.numerator_eval (Point.environment point) (denominator_defined point)
  have constant : denominator.denominator = Sparse.constant 1 := rfl
  have value : denominator.eval (Point.environment point) = 2 := by
    change (RationalFunction.add (RationalFunction.constant 1) radiusSquared).eval _ = 2
    rewrite [RationalFunction.eval_add _ _ _ (RationalFunction.defined_constant _ _) (radiusSquared_defined point),
      RationalFunction.eval_constant, unit]
    decide
  rewrite [value, constant, Sparse.eval_constant, Fraction.Field.mul_one_direct] at numerator
  change (Sparse.mul (Sparse.constant 1) (Sparse.mul denominator.numerator denominator.numerator)).eval _ = 4
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul, numerator]
  decide

namespace Transition

/-- Every original overlap-coordinate denominator reads one on the original equator. -/
theorem map_denominator_on_circle (point : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1) (axis : Fin 2) :
    (Point.environment map axis).denominator.eval (Point.environment point) = 1 := by
  have numerator := radiusSquared.numerator_eval (Point.environment point) (radiusSquared_defined point)
  have constant : radiusSquared.denominator = Sparse.constant 1 := rfl
  rewrite [unit, constant, Sparse.eval_constant, Fraction.Field.mul_one_direct] at numerator
  have cases : ∀ value : Fin 2, value = 0 ∨ value = 1 := by decide
  rcases cases axis with rfl | rfl
  all_goals
    change (Sparse.mul (Sparse.constant 1) radiusSquared.numerator).eval (Point.environment point) = 1
    rewrite [Sparse.eval_mul, Sparse.eval_constant, numerator]
    decide

/-- The original actual overlap sends a unit-radius point to another unit-radius point. -/
private theorem image_on_circle (point : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1) :
    radiusSquared.eval (Point.environment (map.eval point)) = 1 := by
  have overlap : Overlap point := by change 0 < radiusSquared.eval (Point.environment point); rewrite [unit]; decide
  have value := image_radius point overlap
  rewrite [unit] at value
  exact value.trans (by decide)

/-- The actual original density substitution has denominator four throughout the original equator. -/
theorem composed_density_denominator_on_circle (point : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1) :
    (density.compose (Point.environment map)).denominator.eval (Point.environment point) = 4 := by
  rewrite [RationalFunction.compose_denominator_of_unit_coordinates _ _ _
    (map_denominator_on_circle point unit)]
  exact density_denominator_on_circle (map.eval point) (image_on_circle point unit)

variable {metricPartials : Field.Expressions metric}
variable {connectionExpressions : Connection.Expressions metric metricPartials}
variable {curvatureExpressions : Curvature.Expressions connectionExpressions}
variable {scaled : Connection.Scaled curvatureExpressions densityFactor.factorization}

/-- Both actual original frame-coordinate denominators read four at every original unit-radius point.

The same original frame change remains supplied. Its original density,
composed metric and cached Jacobian equations derive these denominator
readings without substituting a reduced coordinate owner.
-/
theorem coordinates_denominator_on_circle (change : Connection.Scaled.FrameChange scaled pullback)
    (point : Point Rational) (unit : radiusSquared.eval (Point.environment point) = 1) :
    change.coordinates.x.denominator.eval (Point.environment point) = 4 ∧
      change.coordinates.y.denominator.eval (Point.environment point) = 4 := by
  have xx : pullback.composed.xx.denominator.eval (Point.environment point) = 4 := by
    rewrite [pullback.composed_eq]
    exact composed_density_denominator_on_circle point unit
  have xy : pullback.composed.xy.denominator.eval (Point.environment point) = 1 := by
    rewrite [pullback.composed_eq]
    change ((RationalFunction.constant 0).compose (Point.environment map)).denominator.eval _ = 1
    rewrite [RationalFunction.compose_denominator_of_unit_coordinates _ _ _
      (map_denominator_on_circle point unit)]
    exact Sparse.eval_constant _ 1
  have derivative (direction component : Fin 2) :
      ((Point.environment map component).derivative direction).denominator.eval (Point.environment point) = 1 := by
    change (Sparse.mul (Point.environment map component).denominator
      (Point.environment map component).denominator).eval (Point.environment point) = 1
    rewrite [Sparse.eval_mul, map_denominator_on_circle point unit component]
    decide
  have first : expressions.jacobian.a.denominator.eval (Point.environment point) = 1 := by
    rewrite [expressions.jacobian_eq]
    change ((expressions.first.get 0).get 0).denominator.eval _ = 1
    rewrite [expressions.first_eq]
    exact derivative 0 0
  have second : expressions.jacobian.c.denominator.eval (Point.environment point) = 1 := by
    rewrite [expressions.jacobian_eq]
    change ((expressions.first.get 0).get 1).denominator.eval _ = 1
    rewrite [expressions.first_eq]
    exact derivative 0 1
  have densityValue : change.density.denominator.eval (Point.environment point) = 4 := by
    rewrite [change.density_eq]
    exact composed_density_denominator_on_circle point unit
  rewrite [change.coordinates_eq]
  constructor
  · change (Sparse.mul (Sparse.mul pullback.composed.xx.denominator expressions.jacobian.a.denominator)
      (Sparse.mul pullback.composed.xy.denominator expressions.jacobian.c.denominator)).eval _ = 4
    rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul, xx, xy, first, second]
    decide
  · change (Sparse.mul change.density.denominator expressions.jacobian.c.denominator).eval _ = 4
    rewrite [Sparse.eval_mul, densityValue, second]
    decide

end Transition

end Purelib.Geometry.Space.Sphere.Stereographic

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original sphere density denominator reads the square of one plus the same squared radius.

The numerator readback of the original denominator expression supplies the
identity. It concerns the actual retained coefficient table, with no
rational reduction or unit-radius assumption.
-/
theorem density_denominator_value (point : Point Rational) :
    density.denominator.eval (Point.environment point) =
      (1 + radiusSquared.eval (Point.environment point)) ^ 2 := by
  have numerator := denominator.numerator_eval (Point.environment point) (denominator_defined point)
  have constant : denominator.denominator = Sparse.constant 1 := rfl
  have value : denominator.eval (Point.environment point) =
      1 + radiusSquared.eval (Point.environment point) := by
    change (RationalFunction.add (RationalFunction.constant 1) radiusSquared).eval _ = _
    rewrite [RationalFunction.eval_add _ _ _ (RationalFunction.defined_constant _ _)
      (radiusSquared_defined point), RationalFunction.eval_constant]
    rfl
  rewrite [value, constant, Sparse.eval_constant, Fraction.Field.mul_one_direct] at numerator
  change (Sparse.mul (Sparse.constant 1) (Sparse.mul denominator.numerator denominator.numerator)).eval _ = _
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul, numerator, Fraction.Field.one_mul,
    pow_two]
  rfl

namespace Transition

/-- Multiplication by the same radius square retains the exact original power and coefficient. -/
private theorem mul_radius_squared (radius value : Rational) (power : Nat) :
    (radius ^ power * value) * (radius * radius) = radius ^ (power + 2) * value := by
  calc
    _ = radius ^ power * (value * (radius * radius)) := Fraction.Field.mul_assoc _ _ _
    _ = radius ^ power * ((radius * radius) * value) :=
      congrArg (fun factor : Rational => radius ^ power * factor) (Fraction.Field.mul_comm _ _)
    _ = ((radius ^ power * radius) * radius) * value :=
      (Fraction.Field.mul_assoc _ _ _).symm.trans
        (congrArg (fun factor : Rational => factor * value) (Fraction.Field.mul_assoc _ _ _).symm)
    _ = radius ^ (power + 2) * value := by
      rewrite [← pow_succ radius power, ← pow_succ radius (power + 1)]
      rfl

variable {metricPartials : Field.Expressions metric}
variable {connectionExpressions : Connection.Expressions metric metricPartials}
variable {curvatureExpressions : Curvature.Expressions connectionExpressions}
variable {scaled : Connection.Scaled curvatureExpressions densityFactor.factorization}

/-- Both original frame-coordinate denominators retain their actual radius and density-denominator factors.

The supplied frame change keeps its original composed metric, density and
Jacobian cache equations. The literal density substitution contributes its
six monomial factors; the original quotient partials contribute the actual
squared overlap denominators. Subunit radii and their old poles are not
normalized away.
-/
theorem coordinates_denominator (change : Connection.Scaled.FrameChange scaled pullback)
    (point : Point Rational) (overlap : Overlap point) :
    change.coordinates.x.denominator.eval (Point.environment point) =
      radiusSquared.eval (Point.environment point) ^ 20 *
        density.denominator.eval (Point.environment (map.eval point)) ∧
      change.coordinates.y.denominator.eval (Point.environment point) =
        radiusSquared.eval (Point.environment point) ^ 18 *
          density.denominator.eval (Point.environment (map.eval point)) := by
  let radius := radiusSquared.eval (Point.environment point)
  let outer := density.denominator.eval (Point.environment (map.eval point))
  have xx : pullback.composed.xx.denominator.eval (Point.environment point) = radius ^ 16 * outer := by
    rewrite [pullback.composed_eq]
    change (density.compose (Point.environment map)).denominator.eval _ = _
    rewrite [← composedDensity_original]
    exact composedDensity_denominator point overlap
  have xy : pullback.composed.xy.denominator.eval (Point.environment point) = 1 := by
    rewrite [pullback.composed_eq]
    change (Sparse.constant 1).eval (Point.environment point) = 1
    exact Sparse.eval_constant _ 1
  have derivative (direction component : Fin 2) :
      ((Point.environment map component).derivative direction).denominator.eval (Point.environment point) =
        radius * radius := by
    change (Sparse.mul (Point.environment map component).denominator
      (Point.environment map component).denominator).eval (Point.environment point) = _
    rewrite [Sparse.eval_mul, map_denominator point component]
    rfl
  have first : expressions.jacobian.a.denominator.eval (Point.environment point) = radius * radius := by
    rewrite [expressions.jacobian_eq]
    change ((expressions.first.get 0).get 0).denominator.eval _ = _
    rewrite [expressions.first_eq]
    exact derivative 0 0
  have second : expressions.jacobian.c.denominator.eval (Point.environment point) = radius * radius := by
    rewrite [expressions.jacobian_eq]
    change ((expressions.first.get 0).get 1).denominator.eval _ = _
    rewrite [expressions.first_eq]
    exact derivative 0 1
  have densityValue : change.density.denominator.eval (Point.environment point) = radius ^ 16 * outer := by
    rewrite [change.density_eq, ← composedDensity_original]
    exact composedDensity_denominator point overlap
  rewrite [change.coordinates_eq]
  constructor
  · change (Sparse.mul (Sparse.mul pullback.composed.xx.denominator expressions.jacobian.a.denominator)
      (Sparse.mul pullback.composed.xy.denominator expressions.jacobian.c.denominator)).eval
        (Point.environment point) = radius ^ 20 * outer
    rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul, xx, xy, first, second,
      Fraction.Field.one_mul, mul_radius_squared radius outer 16, mul_radius_squared radius outer 18]
    rfl
  · change (Sparse.mul change.density.denominator expressions.jacobian.c.denominator).eval
      (Point.environment point) = radius ^ 18 * outer
    rewrite [Sparse.eval_mul, densityValue, second, mul_radius_squared radius outer 16]
    rfl

end Transition

end Purelib.Geometry.Space.Sphere.Stereographic
