module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition
public import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Retained tangent-frame coordinates on the stereographic overlap

The original overlap Jacobian and opposite metric frame determine the actual
retained frame-coordinate bank. Its scalar reading is a positive original
density times the negative conjugate square of the original source point.
The same bank gives the actual norm and the unit-circle specialization.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Algebra.Quadratic (Pair)

/-- The original sphere density reads one on its actual unit-circle equator. -/
theorem density_on_circle (point : Point Rational) (unit : radiusSquared.eval (Point.environment point) = 1) :
    density.eval (Point.environment point) = 1 := by
  have radius : point.x * point.x + point.y * point.y = 1 := (radiusSquared_eval point).symm.trans unit
  have denominator : 1 + point.x * point.x + point.y * point.y = (2 : Rational) := by
    calc
      _ = 1 + (point.x * point.x + point.y * point.y) := by ring1
      _ = 2 := by rewrite [radius]; decide
  rewrite [density_eval, denominator]
  decide

namespace Transition

/-- Cancel the same retained nonzero denominator after its original scalar product. -/
private theorem cancelQuotient (coefficient numerator denominator : Rational) (nonzero : denominator ≠ 0) :
    (coefficient * denominator) * (numerator / denominator) = coefficient * numerator := by
  rewrite [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (coefficient * numerator) * (denominator * denominator⁻¹) := by ring1
    _ = _ := by rewrite [Fraction.Field.mul_inv_cancel _ nonzero]; ring1

variable {point : Point Rational} {admission : expressions.Admitted point}
variable (mapData : RationalMap.Differential expressions point admission)
variable {targetAdmitted : metric.Admitted mapData.image}
variable {data : Field.Differential metric mapData.image targetAdmitted}
variable (frame : Gram.Frame data.form (densityFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
variable {metricPartials : Field.Expressions metric}
variable {connectionExpressions : Connection.Expressions metric metricPartials}
variable {curvatureExpressions : Curvature.Expressions connectionExpressions}
variable {scaled : Connection.Scaled curvatureExpressions densityFactor.factorization}

include mapData frame

/-- The original mapped frame coordinates read the positive sphere density times the actual overlap phase.

The supplied original map differential, opposite metric differential and
frame remain inputs. Their retained Jacobian and frame matrix identify the
same original frame-change coordinate bank; no second frame is constructed.
-/
theorem frame_coordinates (change : Connection.Scaled.FrameChange scaled pullback) (overlap : Overlap point) :
    change.coordinates.eval point =
      let coefficient := density.eval (Point.environment point)
      ⟨coefficient * (point.y * point.y - point.x * point.x), coefficient * (2 * point.x * point.y)⟩ := by
  have cached := change.coordinates_eval mapData frame
  have form : data.form = Gram.ofCoefficients (density.eval (Point.environment mapData.image)) 0
      (density.eval (Point.environment mapData.image)) :=
    data.form_eq.trans (Field.Conformal.formAt density mapData.image)
  have first := congrArg (fun value : Gram Rational => value.matrix.a) form
  have mixed := congrArg (fun value : Gram Rational => value.matrix.b) form
  change data.form.matrix.a = density.eval (Point.environment mapData.image) at first
  change data.form.matrix.b = 0 at mixed
  rewrite [densityFactor.frame_matrix data frame] at cached
  dsimp only [Field.DeterminantFactor.parameterMap] at cached
  rewrite [first, mixed, jacobian_cached mapData overlap] at cached
  have transported := (congrArg (fun image => density.eval (Point.environment image)) mapData.image_eq).trans
    (density_transport point overlap)
  rewrite [radiusSquared_eval] at transported
  have nonzero := overlap.ne'
  rewrite [radiusSquared_eval] at nonzero
  have squareNonzero := Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have addZero (value : Rational) : value + 0 = value :=
    (Fraction.Field.add_comm value 0).trans (Fraction.Field.zero_add value)
  apply cached.trans
  apply Point.ext
  all_goals
    dsimp only [Point.Vector.transform, Gram.ofCoefficients, Gram.ofMatrix,
      Field.DeterminantFactor.parameterMap]
    rewrite [transported]
    simp only [Fraction.zero_mul, Fraction.Field.zero_add, addZero]
    exact cancelQuotient _ _ _ squareNonzero

/-- The same retained overlap frame-coordinate norm has its original density and squared-radius factors. -/
theorem frame_norm (change : Connection.Scaled.FrameChange scaled pullback) (overlap : Overlap point) :
    change.norm.eval (Point.environment point) =
      density.eval (Point.environment point) * density.eval (Point.environment point) *
        radiusSquared.eval (Point.environment point) * radiusSquared.eval (Point.environment point) := by
  rewrite [change.norm_value (factor := densityFactor) mapData (targetAdmitted := targetAdmitted),
    frame_coordinates mapData frame change overlap, radiusSquared_eval]
  ring1

/-- The actual original overlap phase is the negative square of the conjugate source pair, with its retained density. -/
theorem frame_conjugate_square (change : Connection.Scaled.FrameChange scaled pullback) (overlap : Overlap point) :
    (⟨(change.coordinates.eval point).x, (change.coordinates.eval point).y⟩ : Pair Rational 1) =
      Pair.scale (density.eval (Point.environment point))
        (-(Pair.multiply (⟨point.x, point.y⟩ : Pair Rational 1).conjugate
          (⟨point.x, point.y⟩ : Pair Rational 1).conjugate)) := by
  rewrite [frame_coordinates mapData frame change overlap]
  apply Pair.ext
  all_goals
    dsimp only [Pair.scale]
    simp only [Pair.neg_re, Pair.neg_im]
    dsimp only [Pair.multiply, Pair.conjugate]
    ring1

/-- On the original equator the same actual frame coordinates read the unscaled negative conjugate-square phase. -/
theorem frame_coordinates_unit (change : Connection.Scaled.FrameChange scaled pullback)
    (unit : radiusSquared.eval (Point.environment point) = 1) :
    change.coordinates.eval point = ⟨point.y * point.y - point.x * point.x, 2 * point.x * point.y⟩ := by
  have overlap : Overlap point := by
    change 0 < radiusSquared.eval (Point.environment point)
    rewrite [unit]
    decide
  rewrite [frame_coordinates mapData frame change overlap, density_on_circle point unit]
  apply Point.ext <;> ring1

/-- The actual retained norm of that same equatorial tangent-frame coordinate bank reads one. -/
theorem frame_norm_unit (change : Connection.Scaled.FrameChange scaled pullback)
    (unit : radiusSquared.eval (Point.environment point) = 1) :
    change.norm.eval (Point.environment point) = 1 := by
  have overlap : Overlap point := by
    change 0 < radiusSquared.eval (Point.environment point)
    rewrite [unit]
    decide
  rewrite [frame_norm mapData frame change overlap, density_on_circle point unit, unit]
  decide

end Transition

end Purelib.Geometry.Space.Sphere.Stereographic
