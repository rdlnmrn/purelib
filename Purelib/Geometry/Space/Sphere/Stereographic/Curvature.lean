module

public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive

public import Purelib.Geometry.Space.Sphere.Stereographic
public import Purelib.Geometry.Plane.Metric.Connection.Scaled
public import Purelib.Geometry.Plane.Metric.Connection.Conformal
public import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original round-sphere connection and curvature

The original positive induced metric supplies its retained Levi–Civita and
curvature expression banks. Actual scalar first and second partials identify
its genuine conformal connection and curvature, preserving the original
denominator domains and retained banks.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original positive conformal density factors its same induced metric determinant with parameter one. -/
theorem densityFactor : Field.DeterminantFactor metric 1 density :=
  Field.DeterminantFactor.ofIdentity (by decide) (fun point _ => density_defined point)
    (fun point _ => density_positive point) (by rfl)

/-- The original induced sphere field is the same conformal coefficient construction. -/
theorem metric_conformal : metric = Field.conformal density := rfl

/-- Each original linear coordinate preserves its polynomial denominator domain. -/
private theorem coordinate_domain (point : Point Rational) (index : Fin 2) :
    (RationalFunction.coordinate index).Defined (Point.environment point) :=
  RationalFunction.defined_ofPolynomial _ _

/-- The actual second radius partial reads twice the matching-coordinate indicator. -/
theorem radiusSquared_second (point : Point Rational) (outer inner : Fin 2) :
    ((radiusSquared.derivative inner).derivative outer).eval (Point.environment point) =
      2 * (if inner = outer then 1 else 0) := by
  dsimp only [radiusSquared]
  rewrite [RationalFunction.derivative_eval_second_add _ _ _ _ _
    (RationalFunction.defined_mul _ _ _ (coordinate_domain point 0) (coordinate_domain point 0))
    (RationalFunction.defined_mul _ _ _ (coordinate_domain point 1) (coordinate_domain point 1)),
    RationalFunction.derivative_eval_second_mul _ _ _ _ _ (coordinate_domain point 0) (coordinate_domain point 0),
    RationalFunction.derivative_eval_second_mul _ _ _ _ _ (coordinate_domain point 1) (coordinate_domain point 1)]
  simp only [-eq_self, -iff_self, RationalFunction.derivative_eval_second_coordinate,
    RationalFunction.derivative_eval_coordinate, RationalFunction.eval_coordinate]
  have positions : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases positions outer with rfl | rfl <;> rcases positions inner with rfl | rfl
  all_goals
    simp only [-eq_self, -iff_self,
      ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_eq_left (show (1 : Fin 2) = 1 from rfl),
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1

/-- The same original denominator has the matching-coordinate second partial two. -/
theorem denominator_second (point : Point Rational) (outer inner : Fin 2) :
    ((denominator.derivative inner).derivative outer).eval (Point.environment point) =
      2 * (if inner = outer then 1 else 0) := by
  dsimp only [denominator]
  rewrite [RationalFunction.derivative_eval_second_add _ _ _ _ _
    (RationalFunction.defined_constant _ _) (radiusSquared_defined point),
    RationalFunction.derivative_eval_second_constant, radiusSquared_second]
  ring1

/-- The original squared denominator's actual scalar reading consumes its same two factors. -/
private theorem square_eval (point : Point Rational) :
    (RationalFunction.mul denominator denominator).eval (Point.environment point) =
      denominator.eval (Point.environment point) * denominator.eval (Point.environment point) :=
  RationalFunction.eval_mul _ _ _

/-- The original squared denominator's actual first partial reads its original coordinate factor. -/
private theorem square_first (point : Point Rational) (direction : Fin 2) :
    ((RationalFunction.mul denominator denominator).derivative direction).eval (Point.environment point) =
      4 * denominator.eval (Point.environment point) * Point.environment point direction := by
  rewrite [RationalFunction.derivative_eval_mul _ _ _ _ (denominator_defined point) (denominator_defined point),
    denominator_derivative]
  ring1

/-- The same original squared denominator has the genuine ordered second product partial. -/
private theorem square_second (point : Point Rational) (outer inner : Fin 2) :
    (((RationalFunction.mul denominator denominator).derivative inner).derivative outer).eval
      (Point.environment point) = 8 * Point.environment point inner * Point.environment point outer +
        4 * denominator.eval (Point.environment point) * (if inner = outer then 1 else 0) := by
  rewrite [RationalFunction.derivative_eval_second_mul _ _ _ _ _
    (denominator_defined point) (denominator_defined point)]
  simp only [-eq_self, -iff_self, denominator_second, denominator_derivative]
  ring1

/-- The original density's actual first partial has the retained stereographic denominator cube. -/
theorem density_derivative (point : Point Rational) (direction : Fin 2) :
    (density.derivative direction).eval (Point.environment point) =
      -16 * Point.environment point direction * (denominator.eval (Point.environment point))⁻¹ *
        (denominator.eval (Point.environment point))⁻¹ * (denominator.eval (Point.environment point))⁻¹ := by
  have cancel := Fraction.Field.mul_inv_cancel _ (denominator_positive point).ne'
  have nonzero := Fraction.Field.mul_ne_zero_direct (denominator_positive point).ne' (denominator_positive point).ne'
  dsimp only [density]
  rewrite [RationalFunction.derivative_eval_div _ _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (denominator_defined point) (denominator_defined point))
    (square_eval point ▸ nonzero), RationalFunction.derivative_eval_constant,
    RationalFunction.eval_constant, square_eval, square_first]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  calc
    _ = (-16 * Point.environment point direction * (denominator.eval (Point.environment point))⁻¹ *
        (denominator.eval (Point.environment point))⁻¹ * (denominator.eval (Point.environment point))⁻¹) *
        (denominator.eval (Point.environment point) * (denominator.eval (Point.environment point))⁻¹) := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The original chart denominator reads two at every original unit-radius point. -/
private theorem denominator_on_circle (point : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1) :
    denominator.eval (Point.environment point) = 2 := by
  have radius := (radiusSquared_eval point).symm.trans unit
  calc
    _ = 1 + (point.x * point.x + point.y * point.y) := (denominator_eval point).trans (by ring1)
    _ = 2 := by rewrite [radius]; decide

/-- The actual original conformal connection slope is the negative coordinate on the unit circle.

The same original unit-radius equation fixes the chart denominator and
density. Their genuine scalar partial readbacks determine the slope.
-/
theorem connection_slope_on_circle (point : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1) (direction : Fin 2) :
    Connection.Conformal.slope density point direction = -Point.environment point direction := by
  have denominatorValue := denominator_on_circle point unit
  have densityValue : density.eval (Point.environment point) = 1 := by
    rewrite [density_eval, ← denominator_eval, denominatorValue]
    decide
  have scalar : -16 * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ *
      (1 : Rational)⁻¹ / 2 = -1 := by decide
  dsimp only [Connection.Conformal.slope]
  rewrite [density_derivative, denominatorValue, densityValue]
  calc
    _ = (-16 * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ * (1 : Rational)⁻¹ / 2) *
        Point.environment point direction := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rewrite [scalar]; ring1

/-- The actual retained sphere connection gives its unit-circle covariant derivative.

The caller's original differential and raised coefficient caches supply the
connection action. The formula is derived from their genuine conformal
readbacks at the same original point.
-/
theorem covariantDerivative_on_circle (point : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1)
    {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
    (connection : Connection data) (velocity value derivative : Point Rational) :
    connection.covariantDerivative velocity value derivative =
      ⟨derivative.x - (point.x * velocity.x + point.y * velocity.y) * value.x -
        (point.x * value.x + point.y * value.y) * velocity.x +
        (velocity.x * value.x + velocity.y * value.y) * point.x,
       derivative.y - (point.x * velocity.x + point.y * velocity.y) * value.y -
        (point.x * value.x + point.y * value.y) * velocity.y +
        (velocity.x * value.x + velocity.y * value.y) * point.y⟩ := by
  dsimp only [Connection.covariantDerivative, Connection.along]
  rewrite [Connection.Conformal.coefficients (coefficient := density) connection 0,
    Connection.Conformal.coefficients (coefficient := density) connection 1,
    connection_slope_on_circle point unit 0, connection_slope_on_circle point unit 1]
  simp only [-eq_self, -iff_self, Point.environment_zero, Point.environment_one,
    ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
  apply Point.ext <;>
    dsimp only [Connection.formMatrix, Matrix.add, Matrix.scalarScale] <;>
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 from rfl),
      ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)] <;> ring1

/-- The original density's genuine ordered second partial has the stereographic reciprocal-power reading. -/
theorem density_second (point : Point Rational) (outer inner : Fin 2) :
    ((density.derivative inner).derivative outer).eval (Point.environment point) =
      96 * Point.environment point inner * Point.environment point outer *
        (denominator.eval (Point.environment point))⁻¹ * (denominator.eval (Point.environment point))⁻¹ *
        (denominator.eval (Point.environment point))⁻¹ * (denominator.eval (Point.environment point))⁻¹ -
      16 * (if inner = outer then 1 else 0) * (denominator.eval (Point.environment point))⁻¹ *
        (denominator.eval (Point.environment point))⁻¹ * (denominator.eval (Point.environment point))⁻¹ := by
  have cancel := Fraction.Field.mul_inv_cancel _ (denominator_positive point).ne'
  have nonzero := Fraction.Field.mul_ne_zero_direct (denominator_positive point).ne' (denominator_positive point).ne'
  have squareCancel : denominator.eval (Point.environment point) * denominator.eval (Point.environment point) *
      ((denominator.eval (Point.environment point))⁻¹ ^ 6) = (denominator.eval (Point.environment point))⁻¹ ^ 4 := by
    calc
      _ = (denominator.eval (Point.environment point) * (denominator.eval (Point.environment point))⁻¹) *
          (denominator.eval (Point.environment point) * (denominator.eval (Point.environment point))⁻¹) *
          (denominator.eval (Point.environment point))⁻¹ ^ 4 := by ring1
      _ = _ := by rewrite [cancel]; ring1
  have cubeCancel : denominator.eval (Point.environment point) * denominator.eval (Point.environment point) *
      denominator.eval (Point.environment point) * ((denominator.eval (Point.environment point))⁻¹ ^ 6) =
        (denominator.eval (Point.environment point))⁻¹ ^ 3 := by
    calc
      _ = (denominator.eval (Point.environment point) * (denominator.eval (Point.environment point))⁻¹) *
          (denominator.eval (Point.environment point) * (denominator.eval (Point.environment point))⁻¹) *
          (denominator.eval (Point.environment point) * (denominator.eval (Point.environment point))⁻¹) *
          (denominator.eval (Point.environment point))⁻¹ ^ 3 := by ring1
      _ = _ := by rewrite [cancel]; ring1
  dsimp only [density]
  rewrite [RationalFunction.derivative_eval_second_div _ _ _ _ _ (RationalFunction.defined_constant _ _)
    (RationalFunction.defined_mul _ _ _ (denominator_defined point) (denominator_defined point))
    (square_eval point ▸ nonzero), RationalFunction.derivative_eval_second_constant]
  simp only [-eq_self, -iff_self, RationalFunction.derivative_eval_constant, RationalFunction.eval_constant,
    square_eval, square_first, square_second, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  calc
    _ = 96 * Point.environment point inner * Point.environment point outer *
        (denominator.eval (Point.environment point) * denominator.eval (Point.environment point) *
          ((denominator.eval (Point.environment point))⁻¹ ^ 6)) -
      16 * (if inner = outer then 1 else 0) *
        (denominator.eval (Point.environment point) * denominator.eval (Point.environment point) *
          denominator.eval (Point.environment point) * ((denominator.eval (Point.environment point))⁻¹ ^ 6)) := by ring1
    _ = _ := by rewrite [squareCancel, cubeCancel]; ring1

/-- The original density reads four over the square of its same retained denominator. -/
private theorem density_denominator (point : Point Rational) : density.eval (Point.environment point) =
    4 / (denominator.eval (Point.environment point) * denominator.eval (Point.environment point)) := by
  rewrite [density_eval, denominator_eval]
  rfl

/-- The original sphere density's actual conformal curvature numerator is twice its own cube. -/
theorem density_curvature_numerator (point : Point Rational) :
    (density.derivative 0).eval (Point.environment point) * (density.derivative 0).eval (Point.environment point) +
      (density.derivative 1).eval (Point.environment point) * (density.derivative 1).eval (Point.environment point) -
      density.eval (Point.environment point) *
        (((density.derivative 0).derivative 0).eval (Point.environment point) +
          ((density.derivative 1).derivative 1).eval (Point.environment point)) =
      2 * (density.eval (Point.environment point) * density.eval (Point.environment point) *
        density.eval (Point.environment point)) := by
  have cancel := Fraction.Field.mul_inv_cancel _ (denominator_positive point).ne'
  rewrite [density_derivative point 0, density_derivative point 1, density_second point 0 0, density_second point 1 1]
  simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
    ite_eq_left (show (1 : Fin 2) = 1 from rfl), Point.environment_zero, Point.environment_one,
    density_denominator, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  calc
    _ = 128 * (denominator.eval (Point.environment point))⁻¹ ^ 6 +
        128 * (denominator.eval (Point.environment point))⁻¹ ^ 5 *
          (1 - denominator.eval (Point.environment point) * (denominator.eval (Point.environment point))⁻¹) := by
      rewrite [denominator_eval]
      ring1
    _ = 128 * (denominator.eval (Point.environment point))⁻¹ ^ 6 := by
      rewrite [cancel]
      ring1
    _ = _ := by ring1

variable {point : Point Rational} {admitted : metric.Admitted point}
variable {partials : Field.Expressions metric} {expressions : Connection.Expressions metric partials}
variable {data : Field.Differential metric point admitted} {retained : data.expressions = partials}
variable {connection : Connection data} {differential : Connection.Differential expressions data retained connection}

/-- The actual retained Gaussian curvature of the original stereographic metric is one.

The proof consumes the caller's original metric, connection and differentiated
curvature caches. Their genuine conformal curvature law and the original
density's actual partials derive the scalar value; it is not assigned as a
curvature definition or supplied as a metric premise.
-/
theorem gaussian_one (curvature : Curvature differential) : curvature.gaussian = 1 := by
  have actual := Connection.Conformal.gaussian_mul_cube (coefficient := density) curvature
  have numerator := density_curvature_numerator point
  have nonzero := (density_positive point).ne'
  have cubeNonzero := Fraction.Field.mul_ne_zero_direct (Fraction.Field.mul_ne_zero_direct nonzero nonzero) nonzero
  have cancel := Fraction.Field.mul_inv_cancel 2 (by decide : (2 : Rational) ≠ 0)
  apply Fraction.Field.mul_right_cancel_of_ne cubeNonzero
  calc
    _ = _ := actual
    _ = (2 * (density.eval (Point.environment point) * density.eval (Point.environment point) *
          density.eval (Point.environment point))) / 2 := congrArg (fun value : Rational => value / 2) numerator
    _ = (density.eval (Point.environment point) * density.eval (Point.environment point) *
          density.eval (Point.environment point)) * (2 * (2 : Rational)⁻¹) := by
      rewrite [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The actual retained rational Gaussian expression of the same original connection reads one. -/
theorem gaussian_expression_one (curvatureExpressions : Curvature.Expressions expressions)
    (curvature : Curvature differential) : curvatureExpressions.gaussian.eval (Point.environment point) = 1 :=
  (curvatureExpressions.gaussian_eval curvature).trans (gaussian_one curvature)

/-- The genuine sphere density partial gives the original conformal connection slope at every chart point.

Only the actual positive sphere density and nonsingular stereographic
denominator are canceled. The coordinate and retained partial owners remain
unchanged; the statement has no unit-radius restriction.
-/
theorem connection_slope (point : Point Rational) (direction : Fin 2) :
    Connection.Conformal.slope density point direction =
      -2 * Point.environment point direction / denominator.eval (Point.environment point) := by
  have densityNonzero := (density_positive point).ne'
  have cancelDensity := Fraction.Field.mul_inv_cancel _ densityNonzero
  have cancelTwo := Fraction.Field.mul_inv_cancel 2 (by decide : (2 : Rational) ≠ 0)
  apply Fraction.Field.mul_right_cancel_of_ne
    (Fraction.Field.mul_ne_zero_direct densityNonzero (by decide : (2 : Rational) ≠ 0))
  calc
    _ = (density.derivative direction).eval (Point.environment point) *
        (density.eval (Point.environment point) * (density.eval (Point.environment point))⁻¹) *
        (2 * (2 : Rational)⁻¹) := by
      dsimp only [Connection.Conformal.slope]
      rewrite [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = (density.derivative direction).eval (Point.environment point) := by
      rewrite [cancelDensity, cancelTwo]
      ring1
    _ = _ := by
      rewrite [density_derivative, density_eval, ← denominator_eval]
      simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
      ring1

/-- Read the first metric coefficient from the same retained differential data. -/
private theorem firstFormEntry {field : Field} {point : Point Rational} {admitted : field.Admitted point}
    (data : Field.Differential field point admitted) :
    data.form.matrix.a = (field.formAt point).matrix.a :=
  congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq

/-- The same original sphere scaled connection is the negative nonsingular curvature primitive at every point.

The supplied metric, connection and derivative caches determine both actual
form entries. Their genuine conformal readbacks and positive density ratio
derive the contraction on the supplied physical velocity, including zero
velocity at a collapsed parametrization edge.
-/
theorem scaled_primitive_value {curvatureExpressions : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvatureExpressions densityFactor.factorization)
    (differential : Connection.Differential expressions data retained connection)
    (velocity : Point Rational) :
    RationalForm.value scaled.forms point velocity = -Primitive.value point velocity := by
  have metricCoefficient : (metric.formAt point).matrix.a = density.eval (Point.environment point) := rfl
  have coefficient := (firstFormEntry data).trans metricCoefficient
  have ratio : density.eval (Point.environment point) / data.form.matrix.a = 1 := by
    rewrite [coefficient, Fraction.Field.div_eq_mul_inv_direct]
    exact Fraction.Field.mul_inv_cancel _ (density_positive point).ne'
  dsimp only [RationalForm.value]
  rewrite [scaled.forms_eval (differential := differential) 0,
    scaled.forms_eval (differential := differential) 1, ratio,
    Connection.Conformal.forms (coefficient := density) differential 0,
    Connection.Conformal.forms (coefficient := density) differential 1,
    connection_slope point 0, connection_slope point 1, Primitive.value_readback,
    Point.environment_zero, Point.environment_one, denominator_eval]
  change velocity.x * (1 * -(-2 * point.y / (1 + point.x * point.x + point.y * point.y))) +
    velocity.y * (1 * (-2 * point.x / (1 + point.x * point.x + point.y * point.y))) = _
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The actual original scaled connection contracts to the negative angular form on the unit circle.

The retained metric cache identifies the density ratio as one. The genuine
original conformal connection and scalar density partials give both form
entries, which are contracted with the supplied physical velocity.
-/
theorem scaled_value_on_circle {curvatureExpressions : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvatureExpressions densityFactor.factorization)
    (differential : Connection.Differential expressions data retained connection)
    (unit : radiusSquared.eval (Point.environment point) = 1) (velocity : Point Rational) :
    RationalForm.value scaled.forms point velocity = point.y * velocity.x - point.x * velocity.y := by
  rewrite [scaled_primitive_value scaled differential velocity]
  have pointUnit := (radiusSquared_eval point).symm.trans unit
  rewrite [Primitive.value_unit point velocity pointUnit]
  ring1

/-- The same original scaled curvature expression reads precisely its retained positive sphere density. -/
theorem scaled_curvature_density {curvatureExpressions : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvatureExpressions densityFactor.factorization) (curvature : Curvature differential) :
    scaled.curvatureCoefficient.eval (Point.environment point) = density.eval (Point.environment point) := by
  rewrite [scaled.curvature_eval curvature, gaussian_one curvature]
  ring1

/-- The original scaled connection's actual exterior coefficient reads minus that same sphere density. -/
theorem scaled_exterior_density {curvatureExpressions : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvatureExpressions densityFactor.factorization) (curvature : Curvature differential) :
    scaled.exteriorCoefficient.eval (Point.environment point) = -density.eval (Point.environment point) :=
  (scaled.exterior_eval (densityFactor.density_defined point admitted) curvature).trans
    (congrArg (fun value : Rational => -value) (scaled_curvature_density scaled curvature))

end Purelib.Geometry.Space.Sphere.Stereographic
