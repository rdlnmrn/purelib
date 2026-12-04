module

import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.RationalMap.BoxDisplacement
import Purelib.Geometry.Rational.Box.Polynomial.Clearance
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Surfaces.Atlas.BoxImage.Reading
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Integration.Energy.AffineTriangle
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.Geometry.Plane.Point.Basic
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Rat.Fraction.Cast
meta import Purelib.Geometry.Plane.Point.RationalMap.BoxDisplacement
meta import Purelib.Geometry.Rational.Box.Square.Centered
meta import Purelib.Polynomial.Multivariate.Monomial
meta import Purelib.Polynomial.Multivariate.Sparse

/-!
# Actual non-affine map images, Jacobians and retained inverses

The original rational map is `u=1/x`, `v=y/(1+x²)`. Its actual partial bank
provides the Jacobian and inverse at the original point `(2,3)`. Composing the
same original map twice consumes the genuine Jacobian chain rule, retaining
both source and image readings and their signed determinant factors.
-/

namespace TestPurelib.Geometry.RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The original non-affine map retains its actual numerator and denominator owners. -/
private def map : RationalMap :=
  ⟨⟨Sparse.constant 1, Sparse.atom 0⟩,
    ⟨Sparse.atom 1, Sparse.add (Sparse.constant 1) (Sparse.pow (Sparse.atom 0) 2)⟩⟩

/-- The original source point. -/
private def point : Point Rational := ⟨2, 3⟩

/-- The same original coordinate denominators are nonzero at the retained source point. -/
private theorem defined : map.Defined point := by decide

/-- The actual retained first and second map partials, Jacobian and inverse expression banks. -/
private def expressions := RationalMap.Expressions.ofMap map

/-- The actual original map image has its exact rational coordinates. -/
private theorem image_value : map.eval point = ⟨1 / 2, 3 / 5⟩ := by decide

/-- The original rational coordinate partial bank has its exact nonconstant Jacobian reading. -/
private theorem jacobian_value : Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian =
    ⟨-1 / 4, 0, -12 / 25, 1 / 5⟩ := by
  rewrite [expressions.jacobian_eq]
  apply Matrix.ext
  · change ((expressions.first.get 0).get 0).eval (Point.environment point) = _
    rewrite [expressions.first_eq, Point.environment_zero]
    decide
  · change ((expressions.first.get 1).get 0).eval (Point.environment point) = _
    rewrite [expressions.first_eq, Point.environment_zero]
    decide
  · change ((expressions.first.get 0).get 1).eval (Point.environment point) = _
    rewrite [expressions.first_eq, Point.environment_one]
    decide
  · change ((expressions.first.get 1).get 1).eval (Point.environment point) = _
    rewrite [expressions.first_eq, Point.environment_one]
    decide

/-- The original map domains and its actual retained signed determinant are admitted at the source point. -/
private theorem admitted : expressions.Admitted point := by
  constructor
  · exact defined
  · rewrite [expressions.determinant_eval point defined, jacobian_value]
    decide

/-- The original map point data retains the actual image, Jacobian, factor, inverse and coordinate partials. -/
private def data := RationalMap.Differential.ofPoint expressions point admitted

/-- The original signed Jacobian factor is negative one twentieth. -/
private theorem factor_value : data.factor = -1 / 20 := by
  rewrite [data.factor_eq, data.jacobian_eq, jacobian_value]
  decide

/-- The original rational inverse expression reads that same actual retained inverse cache. -/
example : Matrix.RationalFunctions.eval (Point.environment point) expressions.inverse =
    ⟨-4, 0, Fraction.Cast.fromInt (-48) / Fraction.Cast.fromInt 5, 5⟩ := by
  rewrite [data.inverse_eval, data.inverse_eq, data.factor_eq, data.jacobian_eq, jacobian_value]
  decide

/-- The same original Jacobian and its actual retained inverse satisfy the complete inverse law. -/
example : Matrix.mul data.jacobian data.inverse = Matrix.identity := data.mul_inverse

/-- The actual original map image retains the next original coordinate domain. -/
private theorem image_defined : map.Defined (map.eval point) := by
  rewrite [image_value]
  decide

/-- The same actual original map Jacobian at its own retained image point. -/
private theorem image_jacobian_value :
    Matrix.RationalFunctions.eval (Point.environment (map.eval point)) expressions.jacobian =
      ⟨-4, 0, Fraction.Cast.fromInt (-48) / Fraction.Cast.fromInt 125, 4 / 5⟩ := by
  rewrite [image_value, expressions.jacobian_eq]
  apply Matrix.ext
  · change ((expressions.first.get 0).get 0).eval (Point.environment ⟨1 / 2, 3 / 5⟩) = _
    rewrite [expressions.first_eq, Point.environment_zero]
    decide
  · change ((expressions.first.get 1).get 0).eval (Point.environment ⟨1 / 2, 3 / 5⟩) = _
    rewrite [expressions.first_eq, Point.environment_zero]
    decide
  · change ((expressions.first.get 0).get 1).eval (Point.environment ⟨1 / 2, 3 / 5⟩) = _
    rewrite [expressions.first_eq, Point.environment_one]
    decide
  · change ((expressions.first.get 1).get 1).eval (Point.environment ⟨1 / 2, 3 / 5⟩) = _
    rewrite [expressions.first_eq, Point.environment_one]
    decide

/-- The actual composed map partial bank retains the same two original map inputs. -/
private def compositeExpressions := RationalMap.Expressions.ofMap (map.compose map)

/-- The actual composite Jacobian is obtained from the two original non-affine Jacobian caches. -/
example : Matrix.RationalFunctions.eval (Point.environment point) compositeExpressions.jacobian =
    ⟨1, 0, Fraction.Cast.fromInt (-36) / Fraction.Cast.fromInt 125, 4 / 25⟩ := by
  rewrite [RationalMap.Expressions.jacobian_compose expressions expressions compositeExpressions
    point defined image_defined, jacobian_value, image_jacobian_value]
  decide

/-- The original reciprocal-coordinate pole remains an actual violation of the same map domain. -/
example : ¬ map.Defined ⟨0, 0⟩ := by decide

/-- The complete second chain law retains nonzero outer Hessian and inner second-derivative contributions. -/
example : (((compositeExpressions.second.get 0).get 0).get 1).eval point.environment =
    Fraction.Cast.fromInt 102 / Fraction.Cast.fromInt 625 := by
  rewrite [RationalMap.Expressions.second_compose expressions expressions compositeExpressions
    point defined image_defined 0 0 1]
  repeat rewrite [expressions.second_original]
  repeat rewrite [expressions.first_eq]
  repeat rewrite [image_value]
  repeat rewrite [Point.environment_zero]
  repeat rewrite [Point.environment_one]
  decide

/-- The original mixed composite partial has its exact nonzero value from those same retained banks. -/
example : (((compositeExpressions.second.get 0).get 1).get 1).eval point.environment =
    Fraction.Cast.fromInt (-12) / Fraction.Cast.fromInt 125 := by
  rewrite [RationalMap.Expressions.second_compose expressions expressions compositeExpressions
    point defined image_defined 0 1 1]
  repeat rewrite [expressions.second_original]
  repeat rewrite [expressions.first_eq]
  repeat rewrite [image_value]
  repeat rewrite [Point.environment_zero]
  repeat rewrite [Point.environment_one]
  decide

/-- The actual third map expression bank refines the same original map expression cache. -/
private def third := RationalMap.ThirdDerivatives.ofExpressions expressions

/-- The actual original third bank readings retain the same admitted original map differential. -/
private def thirdValues := RationalMap.ThirdDerivatives.Values.ofPoint third data

/-- Both actual cross-direction column laws hold in the retained original third map point bank. -/
example (outer : Fin 2) :
    ((thirdValues.partials.get outer).get 0).b = ((thirdValues.partials.get outer).get 1).a ∧
      ((thirdValues.partials.get outer).get 0).d = ((thirdValues.partials.get outer).get 1).c :=
  thirdValues.inner_commute outer

/-- Both original outer orders agree in the same actual third map point bank. -/
example (outer inner : Fin 2) : (thirdValues.partials.get outer).get inner =
    (thirdValues.partials.get inner).get outer := thirdValues.outer_commute outer inner

/-- The original third bank retains its same actual map coordinate denominator domain. -/
example : Matrix.RationalFunctions.Defined ((third.partials.get 0).get 0) (Point.environment point) :=
  third.defined point defined 0 0

/-- The actual non-affine original map third partials have their exact retained first ordered matrix reading. -/
example : (thirdValues.partials.get 0).get 0 =
    ⟨-3 / 8, 0, Fraction.Cast.fromInt (-432) / Fraction.Cast.fromInt 625,
      Fraction.Cast.fromInt 22 / Fraction.Cast.fromInt 125⟩ := by
  rewrite [thirdValues.partials_eq, third.partials_eq, expressions.jacobianDerivatives_eq]
  apply Matrix.ext
  · change ((((expressions.second.get 0).get 0).get 0).derivative 0).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_zero]
    decide
  · change ((((expressions.second.get 0).get 1).get 0).derivative 0).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_zero]
    decide
  · change ((((expressions.second.get 0).get 0).get 1).derivative 0).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_one]
    decide
  · change ((((expressions.second.get 0).get 1).get 1).derivative 0).eval (Point.environment point) = _
    rewrite [expressions.second_original, Point.environment_one]
    decide


end TestPurelib.Geometry.RationalMap
