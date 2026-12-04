module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Differential
import Purelib.Geometry.Plane.Metric.Connection.Conformal
import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original frame-coordinate partials on the sphere equator

The actual overlap map's second partials and original metric first bank
differentiate the retained frame-coordinate expressions. Unit-radius
readbacks simplify these genuine derivatives and their turning form while
preserving the supplied map, frame, metric, connection and partial caches.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {point : Point Rational} {admission : expressions.Admitted point}
variable (mapData : RationalMap.Differential expressions point admission)

/-- The original equatorial source point supplies its same positive overlap domain. -/
private theorem overlap_on_circle (unit : radiusSquared.eval (Point.environment point) = 1) : Overlap point := by
  change 0 < radiusSquared.eval (Point.environment point)
  rewrite [unit]
  decide

/-- The actual retained overlap image reads the reflected original equatorial coordinates. -/
theorem image_on_circle (unit : radiusSquared.eval (Point.environment point) = 1) :
    mapData.image = (⟨point.x, -point.y⟩ : Point Rational) := by
  have radius := (radiusSquared_eval point).symm.trans unit
  rewrite [mapData.image_eq, map_eval point (overlap_on_circle unit), radius]
  apply Point.ext <;> dsimp only <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 from by decide] <;> ring1

/-- The same original overlap image retains actual unit radius. -/
theorem image_unit (unit : radiusSquared.eval (Point.environment point) = 1) :
    radiusSquared.eval (Point.environment mapData.image) = 1 := by
  rewrite [mapData.image_eq, image_radius point (overlap_on_circle unit), unit]
  decide

/-- The original retained Jacobian column reads its actual equatorial quotient derivative. -/
private theorem column_on_circle (unit : radiusSquared.eval (Point.environment point) = 1) (direction : Fin 2) :
    mapData.coordinateDerivative direction =
      if direction.val = 0 then (⟨point.y * point.y - point.x * point.x, 2 * point.x * point.y⟩ : Point Rational)
      else ⟨-2 * point.x * point.y, point.y * point.y - point.x * point.x⟩ := by
  have radius := (radiusSquared_eval point).symm.trans unit
  dsimp only [RationalMap.Differential.coordinateDerivative]
  rewrite [jacobian_cached mapData (overlap_on_circle unit), radius]
  dsimp only
  have scalar (value : Rational) : value / (1 * 1) = value := by
    rewrite [show (1 : Rational) * 1 = 1 from by decide,
      Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 from by decide]
    ring1
  rewrite [scalar, scalar, scalar]
  rfl

/-- The actual original mapped column has negative original radial pairing on the equator. -/
private theorem radial_pairing (unit : radiusSquared.eval (Point.environment point) = 1) (direction : Fin 2) :
    mapData.image.x * (mapData.coordinateDerivative direction).x +
      mapData.image.y * (mapData.coordinateDerivative direction).y = -Point.environment point direction := by
  rewrite [image_on_circle mapData unit, column_on_circle mapData unit]
  have radius := (radiusSquared_eval point).symm.trans unit
  have directions : ∀ direction : Fin 2, direction = 0 ∨ direction = 1 := by decide
  rcases directions direction with rfl | rfl
  · change point.x * (point.y * point.y - point.x * point.x) +
        -point.y * (2 * point.x * point.y) = -point.x
    calc
      _ = -point.x * (point.x * point.x + point.y * point.y) := by ring1
      _ = _ := by rewrite [radius]; ring1
  · change point.x * (-2 * point.x * point.y) +
        -point.y * (point.y * point.y - point.x * point.x) = -point.y
    calc
      _ = -point.y * (point.x * point.x + point.y * point.y) := by ring1
      _ = _ := by rewrite [radius]; ring1

/-- The genuine original density partial on the equator is minus twice its original coordinate. -/
private theorem density_partial_unit (original : Point Rational)
    (unit : radiusSquared.eval (Point.environment original) = 1) (direction : Fin 2) :
    (density.derivative direction).eval (Point.environment original) = -2 * Point.environment original direction := by
  have radius := (radiusSquared_eval original).symm.trans unit
  have denominatorValue : denominator.eval (Point.environment original) = 2 := by
    rewrite [denominator_eval]
    calc
      _ = 1 + (original.x * original.x + original.y * original.y) := by ring1
      _ = 2 := by rewrite [radius]; decide
  rewrite [density_derivative, denominatorValue]
  have scalar : -16 * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = -2 := by decide
  calc
    _ = (-16 * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ * (2 : Rational)⁻¹) *
        Point.environment original direction := by ring1
    _ = _ := by rewrite [scalar]; ring1

variable {targetAdmitted : metric.Admitted mapData.image}
variable {data : Field.Differential metric mapData.image targetAdmitted}
variable (frame : Gram.Frame data.form (densityFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
variable (connection : Connection data)

/-- The original retained target metric first bank has the actual scalar mapped variation. -/
private theorem first_variation_unit (unit : radiusSquared.eval (Point.environment point) = 1) (direction : Fin 2) :
    data.firstVariation (mapData.coordinateDerivative direction) =
      let u := Point.environment point direction
      ⟨2 * u, 0, 0, 2 * u⟩ := by
  have first := (data.first_original 0).trans (Field.Conformal.derivative density mapData.image 0)
  have second := (data.first_original 1).trans (Field.Conformal.derivative density mapData.image 1)
  rewrite [density_partial_unit mapData.image (image_unit mapData unit) 0] at first
  rewrite [density_partial_unit mapData.image (image_unit mapData unit) 1] at second
  dsimp only [Field.Differential.firstVariation]
  rewrite [first, second, Point.environment_zero, Point.environment_one]
  have pairing := radial_pairing mapData unit direction
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale]
  · calc
      _ = -2 * (mapData.image.x * (mapData.coordinateDerivative direction).x +
          mapData.image.y * (mapData.coordinateDerivative direction).y) := by ring1
      _ = _ := by rewrite [pairing]; ring1
  · ring1
  · ring1
  · calc
      _ = -2 * (mapData.image.x * (mapData.coordinateDerivative direction).x +
          mapData.image.y * (mapData.coordinateDerivative direction).y) := by ring1
      _ = _ := by rewrite [pairing]; ring1

/-- The same original target connection caches give the actual scalar composed trace. -/
private theorem trace_unit (unit : radiusSquared.eval (Point.environment point) = 1) (direction : Fin 2) :
    (Connection.composedForm mapData connection direction).trace = 2 * Point.environment point direction := by
  dsimp only [Connection.composedForm]
  rewrite [Connection.Conformal.coefficients (coefficient := density) connection 0,
    Connection.Conformal.coefficients (coefficient := density) connection 1,
    connection_slope_on_circle mapData.image (image_unit mapData unit) 0,
    connection_slope_on_circle mapData.image (image_unit mapData unit) 1,
    Point.environment_zero, Point.environment_one]
  have pairing := radial_pairing mapData unit direction
  calc
    _ = -2 * (mapData.image.x * (mapData.coordinateDerivative direction).x +
        mapData.image.y * (mapData.coordinateDerivative direction).y) := by
      dsimp only [Connection.formMatrix, Matrix.trace, Matrix.add, Matrix.scalarScale]
      simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2).val = 0 from rfl),
        ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
      ring1
    _ = _ := by rewrite [pairing]; ring1

/-- The supplied original target frame is its actual retained unit matrix at the same mapped equatorial point. -/
private theorem frame_matrix_unit (unit : radiusSquared.eval (Point.environment point) = 1) :
    frame.map.matrix = Matrix.identity := by
  have form := data.form_eq.trans (Field.Conformal.formAt density mapData.image)
  rewrite [density_on_circle mapData.image (image_unit mapData unit)] at form
  have first := congrArg (fun value : Gram Rational => value.matrix.a) form
  have mixed := congrArg (fun value : Gram Rational => value.matrix.b) form
  change data.form.matrix.a = 1 at first
  change data.form.matrix.b = 0 at mixed
  rewrite [densityFactor.frame_matrix data frame, first, mixed]
  change (⟨1, 0, 0, density.eval (Point.environment mapData.image)⟩ : Matrix Rational) = Matrix.identity
  rewrite [density_on_circle mapData.image (image_unit mapData unit)]
  rfl

/-- The genuine original frame variation is its actual scalar matrix on the equator. -/
private theorem frame_variation_unit (unit : radiusSquared.eval (Point.environment point) = 1) (direction : Fin 2) :
    Connection.Scaled.FrameChange.frameVariation mapData frame connection direction =
      let u := Point.environment point direction
      ⟨2 * u, 0, 0, 2 * u⟩ := by
  dsimp only [Connection.Scaled.FrameChange.frameVariation]
  rewrite [first_variation_unit mapData unit, trace_unit mapData connection unit,
    frame_matrix_unit mapData frame unit]
  dsimp only [Matrix.identity]
  apply Matrix.ext <;> ring1

variable {metricPartials : Field.Expressions metric}
variable {connectionExpressions : Connection.Expressions metric metricPartials}
variable {curvatureExpressions : Curvature.Expressions connectionExpressions}
variable {scaled : Connection.Scaled curvatureExpressions densityFactor.factorization}

include mapData frame connection

/-- The same original frame-coordinate partial bank has its genuine equatorial density and phase variations.

The original coordinate derivative theorem consumes the retained metric
first bank, frame, Jacobian and actual second bank. Their unit-radius
readbacks leave the actual radial density derivative and quadratic phase
derivative, with both original coefficient partials retained.
-/
theorem frame_partials_on_circle (change : Connection.Scaled.FrameChange scaled pullback)
    (unit : radiusSquared.eval (Point.environment point) = 1) (direction : Fin 2) :
    (⟨((change.partials.first.get direction).get 0).eval (Point.environment point),
      ((change.partials.first.get direction).get 1).eval (Point.environment point)⟩ : Point Rational) =
      let u := Point.environment point direction
      let dx : Rational := if (0 : Fin 2) = direction then 1 else 0
      let dy : Rational := if (1 : Fin 2) = direction then 1 else 0
      ⟨-2 * u * (point.y * point.y - point.x * point.x) + 2 * point.y * dy - 2 * point.x * dx,
        -2 * u * (2 * point.x * point.y) + 2 * (dx * point.y + point.x * dy)⟩ := by
  rewrite [change.coordinates_derivative_eval mapData frame connection]
  dsimp only [Connection.Scaled.FrameChange.coordinateDerivativeFormula]
  rewrite [frame_variation_unit mapData frame connection unit, frame_matrix_unit mapData frame unit,
    first_column_variation_on_circle mapData unit,
    jacobian_cached mapData (overlap_on_circle unit)]
  have radius := (radiusSquared_eval point).symm.trans unit
  rewrite [radius]
  have coordinate : Point.environment point direction =
      (if (0 : Fin 2) = direction then 1 else 0) * point.x +
      (if (1 : Fin 2) = direction then 1 else 0) * point.y := by
    have directions : ∀ direction : Fin 2, direction = 0 ∨ direction = 1 := by decide
    rcases directions direction with rfl | rfl
    · change point.x = 1 * point.x + 0 * point.y; ring1
    · change point.y = 0 * point.x + 1 * point.y; ring1
  apply Point.ext <;> dsimp only [Point.Vector.transform, Matrix.identity] <;>
    simp only [show (1 : Rational) * 1 = 1 from by decide,
      Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 from by decide]
  · calc
      _ = (-2 * Point.environment point direction * (point.y * point.y - point.x * point.x) +
          2 * point.y * (if (1 : Fin 2) = direction then 1 else 0) -
          2 * point.x * (if (0 : Fin 2) = direction then 1 else 0)) +
        4 * Point.environment point direction * (point.x * point.x + point.y * point.y - 1) +
        2 * (Point.environment point direction -
          ((if (0 : Fin 2) = direction then 1 else 0) * point.x +
            (if (1 : Fin 2) = direction then 1 else 0) * point.y)) := by ring1
      _ = _ := by rewrite [radius, coordinate]; ring1
  · ring1

/-- The same original frame turning form has its actual signed equatorial coordinate coefficient.

The form consumes its own retained norm and actual partial bank. The radial
density derivative cancels in that original alternating numerator, leaving
the genuine quadratic phase correction rather than an assumed frame law.
-/
theorem frame_forms_on_circle (change : Connection.Scaled.FrameChange scaled pullback)
    (unit : radiusSquared.eval (Point.environment point) = 1) (direction : Fin 2) :
    (change.forms.get direction).eval (Point.environment point) =
      2 * (point.y * (if (0 : Fin 2) = direction then 1 else 0) -
        point.x * (if (1 : Fin 2) = direction then 1 else 0)) := by
  have partials := frame_partials_on_circle mapData frame connection change unit direction
  have first := congrArg Point.x partials
  have second := congrArg Point.y partials
  change ((change.partials.first.get direction).get 0).eval (Point.environment point) = _ at first
  change ((change.partials.first.get direction).get 1).eval (Point.environment point) = _ at second
  rewrite [change.forms_eval mapData frame, frame_coordinates_unit mapData frame change unit,
    frame_norm_unit mapData frame change unit, first, second,
    Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 from by decide]
  have radius := (radiusSquared_eval point).symm.trans unit
  calc
    _ = 2 * (point.y * (if (0 : Fin 2) = direction then 1 else 0) -
        point.x * (if (1 : Fin 2) = direction then 1 else 0)) *
      (point.x * point.x + point.y * point.y) := by ring1
    _ = _ := by rewrite [radius]; ring1

/-- Contracting the same retained frame-turning form with an actual original tangent gives its derived phase rate. -/
theorem frame_forms_along_circle (change : Connection.Scaled.FrameChange scaled pullback)
    (unit : radiusSquared.eval (Point.environment point) = 1) (velocity : Point Rational) :
    velocity.x * (change.forms.get 0).eval (Point.environment point) +
      velocity.y * (change.forms.get 1).eval (Point.environment point) =
      -2 * (point.x * velocity.y - point.y * velocity.x) := by
  rewrite [frame_forms_on_circle mapData frame connection change unit 0,
    frame_forms_on_circle mapData frame connection change unit 1]
  change velocity.x * (2 * (point.y * 1 - point.x * 0)) +
    velocity.y * (2 * (point.y * 0 - point.x * 1)) = _
  ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Transition
