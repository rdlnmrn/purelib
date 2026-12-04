module

public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Vector.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained third derivatives of original rational maps

This refinement consumes the original map expression bank. It caches the
actual derivatives of its retained Jacobian partials, without copying the map,
Jacobian or inverse owners. Its point readings retain the same original map
differential and admission as indices. Existing first and second derivative
builders retain their original cache boundary.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

set_option genInjectivity false in
/-- A third derivative refinement retains the original map expression bank and its Jacobian partials as its parent.

The original bank already stores map first and second partials. This distinct
cache stores the ordered second Jacobian partials, hence actual map third
partials. Each entry differentiates its same retained parent partial matrix.
-/
structure ThirdDerivatives {map : RationalMap} (expressions : Expressions map) where
  /-- The actual ordered second partial bank of the original retained Jacobian. -/
  partials : Data.Vector (Data.Vector (Matrix (RationalFunction 2)) 2) 2
  /-- Every entry differentiates the same original retained Jacobian partial. -/
  partials_eq : ∀ outer inner, (partials.get outer).get inner =
    Matrix.map (RationalFunction.derivative outer) (expressions.jacobianDerivatives.get inner)

constructive_injectivity ThirdDerivatives

namespace ThirdDerivatives

variable {map : RationalMap} {expressions : Expressions map}

/-- Construct the actual ordered third derivative expressions once from the same original Jacobian partial bank. -/
@[expose] def ofExpressions (expressions : Expressions map) : ThirdDerivatives expressions :=
  let partials := vectorOfFn (fun outer => vectorOfFn (fun inner =>
    Matrix.map (RationalFunction.derivative outer) (expressions.jacobianDerivatives.get inner)))
  ⟨partials, fun outer inner => by
    change (vectorOfFn (fun outer => vectorOfFn (fun inner =>
      Matrix.map (RationalFunction.derivative outer) (expressions.jacobianDerivatives.get inner))) outer).get inner = _
    rewrite [vectorOfFn_apply]
    exact vectorOfFn_apply _ inner⟩

/-- Every original third derivative cache entry is the actual ordered second partial of its original Jacobian owner. -/
theorem ordered_original (third : ThirdDerivatives expressions) (outer inner : Fin 2) :
    (third.partials.get outer).get inner = Matrix.map (RationalFunction.derivative outer)
      (Matrix.map (RationalFunction.derivative inner) expressions.jacobian) :=
  (third.partials_eq outer inner).trans
    (congrArg (Matrix.map (RationalFunction.derivative outer)) (expressions.jacobian_derivative_original inner))

/-- Every actual third derivative expression preserves the same original map coordinate denominator domains. -/
theorem defined (third : ThirdDerivatives expressions) (point : Point Rational) (mapDefined : map.Defined point)
    (outer inner : Fin 2) : Matrix.RationalFunctions.Defined ((third.partials.get outer).get inner)
      (Point.environment point) := by
  rewrite [third.partials_eq]
  have parent := expressions.jacobian_derivatives_defined point mapDefined inner
  exact ⟨RationalFunction.defined_derivative _ _ _ parent.1,
    RationalFunction.defined_derivative _ _ _ parent.2.1,
    RationalFunction.defined_derivative _ _ _ parent.2.2.1,
    RationalFunction.defined_derivative _ _ _ parent.2.2.2⟩

/-- Both original coordinate orders of the same retained Jacobian second partial have identical actual readings. -/
theorem outer_commute (third : ThirdDerivatives expressions) (point : Point Rational) (outer inner : Fin 2) :
    Matrix.RationalFunctions.eval (Point.environment point) ((third.partials.get outer).get inner) =
      Matrix.RationalFunctions.eval (Point.environment point) ((third.partials.get inner).get outer) := by
  rewrite [third.ordered_original, third.ordered_original]
  apply Matrix.ext
  · exact RationalFunction.derivative_eval_commute outer inner _ _
  · exact RationalFunction.derivative_eval_commute outer inner _ _
  · exact RationalFunction.derivative_eval_commute outer inner _ _
  · exact RationalFunction.derivative_eval_commute outer inner _ _

/-- The original third partial's cross-direction Jacobian columns agree after the same actual outer derivative.

The retained parent second partials identify the actual three ordered
coordinate derivatives of each original map component. The genuine third
rational mixed-partial law then gives both column equalities.
-/
theorem inner_commute (third : ThirdDerivatives expressions) (point : Point Rational) (outer : Fin 2) :
    (Matrix.RationalFunctions.eval (Point.environment point) ((third.partials.get outer).get 0)).b =
      (Matrix.RationalFunctions.eval (Point.environment point) ((third.partials.get outer).get 1)).a ∧
    (Matrix.RationalFunctions.eval (Point.environment point) ((third.partials.get outer).get 0)).d =
      (Matrix.RationalFunctions.eval (Point.environment point) ((third.partials.get outer).get 1)).c := by
  rewrite [third.partials_eq outer 0, third.partials_eq outer 1,
    expressions.jacobianDerivatives_eq 0, expressions.jacobianDerivatives_eq 1]
  constructor
  · change ((((expressions.second.get 0).get 1).get 0).derivative outer).eval (Point.environment point) =
      ((((expressions.second.get 1).get 0).get 0).derivative outer).eval (Point.environment point)
    rewrite [expressions.second_original, expressions.second_original, Point.environment_zero]
    exact RationalFunction.derivative_eval_commute_after outer 0 1 _ _
  · change ((((expressions.second.get 0).get 1).get 1).derivative outer).eval (Point.environment point) =
      ((((expressions.second.get 1).get 0).get 1).derivative outer).eval (Point.environment point)
    rewrite [expressions.second_original, expressions.second_original, Point.environment_one]
    exact RationalFunction.derivative_eval_commute_after outer 0 1 _ _

set_option genInjectivity false in
/-- Actual third partial readings retain the same original symbolic refinement and admitted map differential as indices.

The original differential stores the image, Jacobian, inverse and first
Jacobian partials. This distinct point cache reads only its parent's actual
second Jacobian partial bank, at that same original source point.
-/
structure Values (third : ThirdDerivatives expressions) {point : Point Rational}
    {admitted : expressions.Admitted point} (data : Differential expressions point admitted) where
  /-- The actual ordered point readings of the original third derivative expressions. -/
  partials : Data.Vector (Data.Vector (Matrix Rational) 2) 2
  /-- Each reading consumes the same original symbolic cache at the same original source point. -/
  partials_eq : ∀ outer inner, (partials.get outer).get inner =
    Matrix.RationalFunctions.eval (Point.environment point) ((third.partials.get outer).get inner)

constructive_injectivity Values

namespace Values

variable {third : ThirdDerivatives expressions} {point : Point Rational}
variable {admitted : expressions.Admitted point} {data : Differential expressions point admitted}

/-- Read the original third derivative bank once at the same admitted original map differential's source point. -/
@[expose] def ofPoint (third : ThirdDerivatives expressions) (data : Differential expressions point admitted) :
    Values third data :=
  let partials := vectorOfFn (fun outer => vectorOfFn (fun inner =>
    Matrix.RationalFunctions.eval (Point.environment point) ((third.partials.get outer).get inner)))
  ⟨partials, fun outer inner => by
    change (vectorOfFn (fun outer => vectorOfFn (fun inner =>
      Matrix.RationalFunctions.eval (Point.environment point)
        ((third.partials.get outer).get inner))) outer).get inner = _
    rewrite [vectorOfFn_apply]
    exact vectorOfFn_apply _ inner⟩

/-- The same original point cache reads the actual ordered second partial of its retained Jacobian expression owner. -/
theorem ordered_original (values : Values third data) (outer inner : Fin 2) :
    (values.partials.get outer).get inner = Matrix.RationalFunctions.eval (Point.environment point)
      (Matrix.map (RationalFunction.derivative outer)
        (Matrix.map (RationalFunction.derivative inner) expressions.jacobian)) :=
  (values.partials_eq outer inner).trans
    (congrArg (Matrix.RationalFunctions.eval (Point.environment point)) (third.ordered_original outer inner))

/-- Both outer coordinate orders agree in the same original retained third partial point bank. -/
theorem outer_commute (values : Values third data) (outer inner : Fin 2) :
    (values.partials.get outer).get inner = (values.partials.get inner).get outer :=
  (values.partials_eq outer inner).trans ((third.outer_commute point outer inner).trans
    (values.partials_eq inner outer).symm)

/-- The original retained third partial point bank preserves both actual cross-direction column equalities. -/
theorem inner_commute (values : Values third data) (outer : Fin 2) :
    ((values.partials.get outer).get 0).b = ((values.partials.get outer).get 1).a ∧
      ((values.partials.get outer).get 0).d = ((values.partials.get outer).get 1).c := by
  rewrite [values.partials_eq outer 0, values.partials_eq outer 1]
  exact third.inner_commute point outer

end Values

end ThirdDerivatives

end Purelib.Geometry.Plane.Point.RationalMap
