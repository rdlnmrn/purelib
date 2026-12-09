module

public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Vector.Basic

/-! # Pointwise differential of a retained rational map composition -/

namespace Purelib.Geometry.Plane.Point.RationalMap.Differential

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Construct the complete original composite differential from its two retained local datums.

The symbolic composite bank remains the index. Its image, Jacobian, and
ordered Jacobian partials follow the two original domain and chain laws.
The numerical construction consumes the inner and outer datums directly.
-/
public def ofCompose {innerMap outerMap : RationalMap}
    {innerExpressions : Expressions innerMap} {outerExpressions : Expressions outerMap}
    {compositeExpressions : Expressions (outerMap.compose innerMap)}
    {point : Point Rational} {innerAdmitted : innerExpressions.Admitted point}
    (inner : Differential innerExpressions point innerAdmitted)
    {outerAdmitted : outerExpressions.Admitted inner.image}
    (outer : Differential outerExpressions inner.image outerAdmitted)
    {admitted : compositeExpressions.Admitted point} : Differential compositeExpressions point admitted := by
  have outerDomain : outerMap.Defined (innerMap.eval point) :=
    Eq.mp (congrArg outerMap.Defined inner.image_eq) outerAdmitted.1
  have outerJacobian := outer.jacobian_eq.trans
    (congrArg (fun position => Matrix.RationalFunctions.eval (Point.environment position) outerExpressions.jacobian)
      inner.image_eq)
  have outerPartial (direction : Fin 2) := (outer.derivatives_eq direction).trans
    (congrArg (fun position => Matrix.RationalFunctions.eval (Point.environment position)
      (outerExpressions.jacobianDerivatives.get direction)) inner.image_eq)
  let jacobian := Matrix.mul outer.jacobian inner.jacobian
  let factor := jacobian.determinant
  let readPartial (direction : Fin 2) :=
    Matrix.add
      (Matrix.mul (outer.jacobianVariation (inner.coordinateDerivative direction)) inner.jacobian)
      (Matrix.mul outer.jacobian (inner.derivatives.get direction))
  refine ⟨outer.image, jacobian, factor, Matrix.scalarScale factor⁻¹ jacobian.adjugate,
    vectorOfFn readPartial, ⟨?_, ?_, rfl, rfl, ?_⟩⟩
  · exact (outer.image_eq.trans (congrArg outerMap.eval inner.image_eq)).trans
      (RationalMap.compose_eval outerMap innerMap point innerAdmitted.1 outerDomain).symm
  · dsimp only [jacobian]
    rewrite [outerJacobian, inner.jacobian_eq]
    exact (Expressions.jacobian_compose outerExpressions innerExpressions compositeExpressions point
      innerAdmitted.1 outerDomain).symm
  · intro direction
    have coordinate := inner.coordinateDerivative_eq direction
    have first := congrArg Point.x coordinate
    have last := congrArg Point.y coordinate
    rewrite [vectorOfFn_apply]
    dsimp only [readPartial, jacobianVariation]
    rewrite [outerJacobian, inner.jacobian_eq, inner.derivatives_eq, outerPartial 0, outerPartial 1]
    change Matrix.add (Matrix.mul (Matrix.add
      (Matrix.scalarScale (inner.coordinateDerivative direction).x _)
      (Matrix.scalarScale (inner.coordinateDerivative direction).y _)) _)
      (Matrix.mul _ _) = _
    rewrite [first, last]
    exact (Expressions.jacobianDerivative_compose outerExpressions innerExpressions compositeExpressions point
      innerAdmitted.1 outerDomain direction).symm

/-- The retained value equations identify the complete numeric differential of the same original bank. -/
public theorem unique {map : RationalMap} {expressions : Expressions map} {point : Point Rational}
    {admitted : expressions.Admitted point} (first last : Differential expressions point admitted) :
    first = last := by
  have image := first.image_eq.trans last.image_eq.symm
  have jacobian := first.jacobian_eq.trans last.jacobian_eq.symm
  have factor := first.factor_eq.trans ((congrArg Matrix.determinant jacobian).trans last.factor_eq.symm)
  have inverse := first.inverse_eq.trans ((congrArg₂
    (fun scale (matrix : Matrix Rational) => Matrix.scalarScale scale⁻¹ matrix.adjugate) factor jacobian).trans
      last.inverse_eq.symm)
  have derivatives : first.derivatives = last.derivatives := by
    apply vector_ext
    intro direction
    exact (first.derivatives_eq direction).trans (last.derivatives_eq direction).symm
  rcases first with ⟨firstImage, _, firstJacobian, _, firstFactor, _, firstInverse, _, firstDerivatives, _⟩
  rcases last with ⟨lastImage, _, lastJacobian, _, lastFactor, _, lastInverse, _, lastDerivatives, _⟩
  cases image
  cases jacobian
  cases factor
  cases inverse
  cases derivatives
  rfl

end Purelib.Geometry.Plane.Point.RationalMap.Differential
