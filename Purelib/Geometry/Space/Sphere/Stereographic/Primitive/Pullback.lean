module

public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Vector.Basic

/-!
# Exact original sphere primitive pullbacks through rational maps

Both original rational primitive coefficients are composed once with the
original map. The resulting coefficient bank consumes the supplied
original first-partial entries and preserves the original map domains.
No invertibility premise is needed at collapsed parameter boundaries.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Pullback

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)

variable {map : RationalMap}

/-- Compose the original sphere primitive once and contract it with the same retained map partials. -/
@[expose] def coefficients (expressions : RationalMap.Expressions map) : VectorData (RationalFunction 2) 2 :=
  let coordinates := Point.environment map
  let horizontal := (Primitive.coefficients 0).compose coordinates
  let vertical := (Primitive.coefficients 1).compose coordinates
  vectorOfFn (fun direction => RationalFunction.add
    (RationalFunction.mul horizontal ((expressions.first.get direction).get 0))
    (RationalFunction.mul vertical ((expressions.first.get direction).get 1)))

/-- Every retained coefficient uses the two same original compositions and the supplied first-bank entries. -/
theorem coefficients_get (expressions : RationalMap.Expressions map) (direction : Fin 2) :
    coefficients expressions direction = RationalFunction.add
      (RationalFunction.mul ((Primitive.coefficients 0).compose (Point.environment map))
        ((expressions.first.get direction).get 0))
      (RationalFunction.mul ((Primitive.coefficients 1).compose (Point.environment map))
        ((expressions.first.get direction).get 1)) := by
  dsimp only [coefficients]
  rewrite [vectorOfFn_apply]
  rfl

/-- Original map coordinate domains define every actual composition of the sphere primitive. -/
theorem composed_defined (point : Point Rational) (defined : map.Defined point) (component : Fin 2) :
    ((Primitive.coefficients component).compose (Point.environment map)).Defined (Point.environment point) :=
  RationalFunction.defined_compose _ _ _ (map.coordinate_defined point defined)
    (RationalFunction.defined_congr _ _ _ (map.coordinate_eval point)
      (Primitive.coefficients_defined (map.eval point) component))

/-- The actual compositions evaluate the original sphere primitive at the same original map image. -/
theorem composed_eval (point : Point Rational) (defined : map.Defined point) (component : Fin 2) :
    ((Primitive.coefficients component).compose (Point.environment map)).eval (Point.environment point) =
      (Primitive.coefficients component).eval (Point.environment (map.eval point)) :=
  (RationalFunction.eval_compose _ _ _ (map.coordinate_defined point defined)
    (RationalFunction.defined_congr _ _ _ (map.coordinate_eval point)
      (Primitive.coefficients_defined (map.eval point) component))).trans
    (RationalFunction.eval_congr _ _ _ (fun coordinate => (map.coordinate_eval point coordinate).symm))

/-- The pulled coefficient bank preserves the same original map domains without requiring an invertible Jacobian. -/
theorem coefficients_defined (expressions : RationalMap.Expressions map) (point : Point Rational)
    (defined : map.Defined point) (direction : Fin 2) :
    (coefficients expressions direction).Defined (Point.environment point) := by
  rewrite [coefficients_get]
  exact RationalFunction.defined_add _ _ _
    (RationalFunction.defined_mul _ _ _ (composed_defined point defined 0)
      (expressions.first_defined point defined direction 0))
    (RationalFunction.defined_mul _ _ _ (composed_defined point defined 1)
      (expressions.first_defined point defined direction 1))

/-- Each exact pulled coefficient contracts the original sphere primitive with its same actual map variation. -/
theorem coefficients_eval (expressions : RationalMap.Expressions map) (point : Point Rational)
    (defined : map.Defined point) (direction : Fin 2) :
    (coefficients expressions direction).eval (Point.environment point) =
      Primitive.value (map.eval point)
        ⟨((expressions.first.get direction).get 0).eval (Point.environment point),
          ((expressions.first.get direction).get 1).eval (Point.environment point)⟩ := by
  rewrite [coefficients_get, RationalFunction.eval_add _ _ _
    (RationalFunction.defined_mul _ _ _ (composed_defined point defined 0)
      (expressions.first_defined point defined direction 0))
    (RationalFunction.defined_mul _ _ _ (composed_defined point defined 1)
      (expressions.first_defined point defined direction 1)),
    RationalFunction.eval_mul, RationalFunction.eval_mul,
    composed_eval point defined 0, composed_eval point defined 1]
  rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Pullback
