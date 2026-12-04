module

public import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Frame
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Tactic.Ring

/-!
# Compact conformal pullback frame action

The first Jacobian column and the composed conformal coefficient give a
compact expression for the original pullback frame followed by the inverse
Jacobian. Its domains and pointwise algebra retain those original inputs.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Field.Pullback

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The conformal frame action built from the original coefficient and first Jacobian column.

The same coefficient and first-column entries are reused in all four
positions; no inverse or expanded pulled-back metric is computed here.
-/
@[expose] def conformalFrameAction {map : RationalMap} (expressions : RationalMap.Expressions map)
    (coefficient : RationalFunction 2) : Matrix (RationalFunction 2) :=
  let first := RationalFunction.mul coefficient expressions.jacobian.a
  let second := RationalFunction.mul coefficient expressions.jacobian.c
  ⟨first, second, RationalFunction.neg second, first⟩

/-- The compact action is defined on the original coefficient and map domains. -/
theorem conformalFrameAction_defined {map : RationalMap} (expressions : RationalMap.Expressions map)
    (coefficient : RationalFunction 2) (point : Point Rational) (mapDefined : map.Defined point)
    (coefficientDefined : coefficient.Defined (Point.environment point)) :
    Matrix.RationalFunctions.Defined (conformalFrameAction expressions coefficient) (Point.environment point) := by
  have jacobian := expressions.jacobian_defined point mapDefined
  have first := RationalFunction.defined_mul _ _ _ coefficientDefined jacobian.1
  have second := RationalFunction.defined_mul _ _ _ coefficientDefined jacobian.2.2.1
  exact ⟨first, second, RationalFunction.defined_neg _ _ second, first⟩

/-- The compact action reads the original coefficient and the original numeric Jacobian column. -/
theorem conformalFrameAction_eval {map : RationalMap} {expressions : RationalMap.Expressions map}
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted) (coefficient : RationalFunction 2) :
    Matrix.RationalFunctions.eval (Point.environment point) (conformalFrameAction expressions coefficient) =
      Matrix.scalarScale (coefficient.eval (Point.environment point))
        ⟨data.jacobian.a, data.jacobian.c, -data.jacobian.c, data.jacobian.a⟩ := by
  rewrite [data.jacobian_eq]
  apply Matrix.ext <;> dsimp only [conformalFrameAction, Matrix.RationalFunctions.eval, Matrix.map, Matrix.scalarScale]
  · exact RationalFunction.eval_mul _ _ _
  · exact RationalFunction.eval_mul _ _ _
  · rewrite [RationalFunction.eval_neg, RationalFunction.eval_mul]
    ring1
  · exact RationalFunction.eval_mul _ _ _

/-- The compact conformal action equals the actual frame followed by the retained inverse.

The source matrix is the original pullback of the conformal target matrix,
the frame uses its first row and the signed Jacobian density, and the
supplied inverse is the actual right inverse of the same Jacobian.
-/
theorem conformalFrameAction_matrix (source frame jacobian inverse : Matrix Rational)
    (coefficient factor : Rational)
    (sourceOriginal : source = Matrix.mul jacobian.transpose
      (Matrix.mul (Matrix.scalarScale coefficient Matrix.identity) jacobian))
    (frameOriginal : frame = ⟨source.a, source.b, 0, factor * coefficient⟩)
    (factorOriginal : factor = jacobian.determinant)
    (rightInverse : Matrix.mul jacobian inverse = Matrix.identity) :
    Matrix.mul frame inverse = Matrix.scalarScale coefficient
      ⟨jacobian.a, jacobian.c, -jacobian.c, jacobian.a⟩ := by
  let compact : Matrix Rational := Matrix.scalarScale coefficient
    ⟨jacobian.a, jacobian.c, -jacobian.c, jacobian.a⟩
  have forward : Matrix.mul compact jacobian = frame := by
    rewrite [frameOriginal, sourceOriginal, factorOriginal]
    apply Matrix.ext <;> dsimp only [compact, Matrix.mul, Matrix.transpose, Matrix.scalarScale,
      Matrix.identity, Matrix.determinant] <;> ring1
  calc
    Matrix.mul frame inverse = Matrix.mul (Matrix.mul compact jacobian) inverse := by
      rewrite [forward]
      rfl
    _ = Matrix.mul compact (Matrix.mul jacobian inverse) := Matrix.mul_assoc _ _ _
    _ = compact := by
      rewrite [rightInverse, Matrix.mul_identity]
      rfl

/-- The compact action reads the original pullback frame and inverse differential.

The supplied conformal and signed-density identities concern the same
retained target and source data. The original pullback law and the map's
actual right inverse establish the action without a symbolic matrix product.
-/
theorem conformalFrameAction_frame {metric : Field} {map : RationalMap}
    {expressions : RationalMap.Expressions map} (pullback : Pullback metric expressions)
    {point : Point Rational} {mapAdmitted : expressions.Admitted point}
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    (targetData : Field.Differential metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted)
    {parameter : Rational} {change : Pair.ParameterMap Rational sourceData.form.determinant parameter}
    (frame : Gram.Frame sourceData.form change (⟨1, 0⟩ : Point Rational))
    (coefficient : RationalFunction 2)
    (conformal : targetData.form.matrix = Matrix.scalarScale (coefficient.eval (Point.environment point))
      Matrix.identity)
    (signedDensity : change.factor = mapData.factor * coefficient.eval (Point.environment point)) :
    Matrix.RationalFunctions.eval (Point.environment point) (conformalFrameAction expressions coefficient) =
      Matrix.mul frame.map.matrix mapData.inverse := by
  have source := congrArg Gram.matrix (pullback.source_cache mapData targetData sourceData)
  change sourceData.form.matrix = Matrix.mul mapData.jacobian.transpose
    (Matrix.mul targetData.form.matrix mapData.jacobian) at source
  rewrite [conformal] at source
  have frameValue := frame.first_axis_matrix
  rewrite [signedDensity] at frameValue
  have actual := conformalFrameAction_matrix sourceData.form.matrix frame.map.matrix mapData.jacobian
    mapData.inverse (coefficient.eval (Point.environment point)) mapData.factor source frameValue
    mapData.factor_eq mapData.mul_inverse
  exact (conformalFrameAction_eval mapData coefficient).trans actual.symm

end Purelib.Geometry.Plane.Metric.Field.Pullback
