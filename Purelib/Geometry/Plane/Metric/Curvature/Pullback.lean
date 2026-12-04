module

public import Purelib.Geometry.Plane.Metric.Curvature
public import Purelib.Geometry.Plane.Metric.Connection.Pullback
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual curvature transforms of original rational metric pullbacks

The genuine source connection derivative transformation and the original
connection caches supply the curvature transform. The same signed Jacobian
factor and original inverse retain the source and target metric owners.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Curvature

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {point : Point Rational} {mapAdmitted : expressions.Admitted point}
variable (mapData : RationalMap.Differential expressions point mapAdmitted)
variable {targetAdmitted : metric.Admitted mapData.image}
variable {targetData : Field.Differential metric mapData.image targetAdmitted}
variable {targetPartials : Field.Expressions metric} {targetExpressions : Connection.Expressions metric targetPartials}
variable {targetRetained : targetData.expressions = targetPartials} {targetConnection : Connection targetData}

/-- The constructed composed target curvature reads the same original curvature and signed Jacobian factor.

The actual coordinate second partials commute, cancelling the composed
form's mixed map terms. The original target derivative bank and connection
cache then give the actual exterior derivative and commutator with the
same retained signed coordinate area factor.
-/
theorem composed_matrix
    (differential : Connection.Differential targetExpressions targetData targetRetained targetConnection) :
    Matrix.add
      (Matrix.sub (Connection.composedFormDerivative mapData differential 0 1)
        (Connection.composedFormDerivative mapData differential 1 0))
      (Matrix.sub (Matrix.mul (Connection.composedForm mapData targetConnection 0)
          (Connection.composedForm mapData targetConnection 1))
        (Matrix.mul (Connection.composedForm mapData targetConnection 1)
          (Connection.composedForm mapData targetConnection 0))) =
      Matrix.scalarScale mapData.factor (matrixFormula differential) := by
  have mixed := mapData.mixed_derivatives
  dsimp only [Connection.composedFormDerivative, Connection.composedForm, matrixFormula]
  rewrite [differential.forms_eq 0, differential.forms_eq 1, mapData.factor_eq]
  dsimp only [RationalMap.Differential.coordinateDerivative, RationalMap.Differential.coordinateSecondDerivative,
    Connection.formMatrix, Matrix.add, Matrix.sub, Matrix.mul, Matrix.scalarScale, Matrix.determinant]
  simp only [ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
    ite_eq_right (show (1 : Fin 2).val ≠ 0 by decide), -eq_self, -iff_self]
  rewrite [mixed.1, mixed.2]
  apply Matrix.ext <;> ring1

/-- Finite base and differentiated intertwining identities give the original mixed curvature identity. -/
private theorem curvatureIntertwines
    (map mapOuter mapInner mapMixed first second derivativeFirst derivativeSecond
      targetFirst targetSecond targetDerivativeFirst targetDerivativeSecond : Matrix Rational)
    (baseFirst : Matrix.mul map first = Matrix.add (Matrix.mul targetFirst map) mapOuter)
    (baseSecond : Matrix.mul map second = Matrix.add (Matrix.mul targetSecond map) mapInner)
    (partialFirst : Matrix.add (Matrix.mul map derivativeFirst) (Matrix.mul mapOuter second) =
      Matrix.add (Matrix.add (Matrix.mul targetDerivativeFirst map) (Matrix.mul targetSecond mapOuter)) mapMixed)
    (partialSecond : Matrix.add (Matrix.mul map derivativeSecond) (Matrix.mul mapInner first) =
      Matrix.add (Matrix.add (Matrix.mul targetDerivativeSecond map) (Matrix.mul targetFirst mapInner)) mapMixed) :
    Matrix.mul map (Matrix.add (Matrix.sub derivativeFirst derivativeSecond)
      (Matrix.sub (Matrix.mul first second) (Matrix.mul second first))) =
    Matrix.mul (Matrix.add (Matrix.sub targetDerivativeFirst targetDerivativeSecond)
      (Matrix.sub (Matrix.mul targetFirst targetSecond) (Matrix.mul targetSecond targetFirst))) map := by
  have removeFirst : Matrix.sub (Matrix.mul map first) mapOuter = Matrix.mul targetFirst map := by
    rewrite [baseFirst]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.sub] <;> ring1
  have removeSecond : Matrix.sub (Matrix.mul map second) mapInner = Matrix.mul targetSecond map := by
    rewrite [baseSecond]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.sub] <;> ring1
  have algebra :
      Matrix.mul map (Matrix.add (Matrix.sub derivativeFirst derivativeSecond)
        (Matrix.sub (Matrix.mul first second) (Matrix.mul second first))) =
      Matrix.add
        (Matrix.sub (Matrix.add (Matrix.mul map derivativeFirst) (Matrix.mul mapOuter second))
          (Matrix.add (Matrix.mul map derivativeSecond) (Matrix.mul mapInner first)))
        (Matrix.sub (Matrix.mul (Matrix.sub (Matrix.mul map first) mapOuter) second)
          (Matrix.mul (Matrix.sub (Matrix.mul map second) mapInner) first)) := by
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.sub, Matrix.mul] <;> ring1
  rewrite [removeFirst, removeSecond, Matrix.mul_assoc targetFirst map second,
    Matrix.mul_assoc targetSecond map first, baseSecond, baseFirst, partialFirst, partialSecond] at algebra
  apply algebra.trans
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.sub, Matrix.mul] <;> ring1

/-- The original map inverse cancels the metric pullback in the same lowered curvature product. -/
private theorem pullbackLowered (form : Gram Rational) (map inverse curvature : Matrix Rational) (factor : Rational)
    (cancels : Matrix.mul map inverse = Matrix.identity) :
    Matrix.mul (form.pullback map).matrix
      (Matrix.mul inverse (Matrix.mul (Matrix.scalarScale factor curvature) map)) =
    Matrix.scalarScale factor (Matrix.mul map.transpose (Matrix.mul (Matrix.mul form.matrix curvature) map)) := by
  have grouped :
      Matrix.mul (form.pullback map).matrix
        (Matrix.mul inverse (Matrix.mul (Matrix.scalarScale factor curvature) map)) =
      Matrix.mul map.transpose (Matrix.mul form.matrix
        (Matrix.mul (Matrix.mul map inverse) (Matrix.mul (Matrix.scalarScale factor curvature) map))) := by
    apply Matrix.ext <;> dsimp only [Gram.pullback, Gram.ofMatrix, Matrix.mul, Matrix.transpose] <;> ring1
  rewrite [grouped, cancels, Matrix.identity_mul]
  apply Matrix.ext <;> dsimp only [Matrix.mul, Matrix.transpose, Matrix.scalarScale] <;> ring1

section

variable (pullback : Field.Pullback metric expressions)
variable (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
variable (differential : Connection.Differential targetExpressions targetData targetRetained targetConnection)
variable {sourceAdmitted : pullback.source.Admitted point}
variable {sourceData : Field.Differential pullback.source point sourceAdmitted}
variable {sourcePartials : Field.Expressions pullback.source}
variable {sourceExpressions : Connection.Expressions pullback.source sourcePartials}
variable {sourceRetained : sourceData.expressions = sourcePartials} {sourceConnection : Connection sourceData}
variable (sourceDifferential : Connection.Differential sourceExpressions sourceData sourceRetained sourceConnection)

include third thirdData

/-- The original cached Jacobian intertwines the two actual retained mixed-coordinate curvature matrices.

The actual source form and derivative banks have their constructed chart
transforms. The original map third partials commute, cancelling both mixed
Jacobian variations. Finite connection intertwining then gives the same
signed coordinate factor multiplying the original target curvature.
-/
theorem matrix_intertwines (sourceCurvature : Curvature sourceDifferential) (targetCurvature : Curvature differential) :
    Matrix.mul mapData.jacobian sourceCurvature.matrix =
      Matrix.mul (Matrix.scalarScale mapData.factor targetCurvature.matrix) mapData.jacobian := by
  have derivativesFirst := Connection.pullback_form_derivatives mapData pullback third thirdData
    differential sourceDifferential 0
  have derivativesSecond := Connection.pullback_form_derivatives mapData pullback third thirdData
    differential sourceDifferential 1
  have forms := Connection.pullback_forms pullback mapData targetConnection sourceConnection
  have firstForm := (sourceDifferential.forms_eq 0).trans forms.1
  have secondForm := (sourceDifferential.forms_eq 1).trans forms.2
  have firstPartial := Connection.pullback_derivative_intertwines mapData third thirdData differential 0 1
  have secondPartial := Connection.pullback_derivative_intertwines mapData third thirdData differential 1 0
  dsimp only [Connection.covariantJacobianDerivative] at firstPartial secondPartial
  rewrite [← thirdData.outer_commute 0 1] at secondPartial
  have result := curvatureIntertwines mapData.jacobian (mapData.derivatives.get 0) (mapData.derivatives.get 1)
    ((thirdData.partials.get 0).get 1)
    (Connection.pullbackForm mapData targetConnection 0) (Connection.pullbackForm mapData targetConnection 1)
    (Connection.pullbackFormDerivative mapData third thirdData differential 0 1)
    (Connection.pullbackFormDerivative mapData third thirdData differential 1 0)
    (Connection.composedForm mapData targetConnection 0) (Connection.composedForm mapData targetConnection 1)
    (Connection.composedFormDerivative mapData differential 0 1)
    (Connection.composedFormDerivative mapData differential 1 0)
    (Connection.pullback_intertwines mapData targetConnection 0)
    (Connection.pullback_intertwines mapData targetConnection 1) firstPartial secondPartial
  have target := composed_matrix mapData differential
  rewrite [← targetCurvature.matrix_eq] at target
  rewrite [target] at result
  rewrite [sourceCurvature.matrix_eq]
  dsimp only [matrixFormula]
  rewrite [derivativesFirst.2, derivativesSecond.1, firstForm, secondForm]
  exact result

/-- The actual source curvature is the signed target curvature conjugated by the original Jacobian inverse.

The original map, both metrics, both actual connection derivative banks and
curvature caches remain inputs. Cancellation consumes the original retained
Jacobian inverse and preserves the same signed determinant factor.
-/
theorem matrix_conjugate (sourceCurvature : Curvature sourceDifferential)
    (targetCurvature : Curvature differential) :
    sourceCurvature.matrix = Matrix.mul mapData.inverse
      (Matrix.mul (Matrix.scalarScale mapData.factor targetCurvature.matrix) mapData.jacobian) := by
  have result := congrArg (Matrix.mul mapData.inverse)
    (matrix_intertwines mapData pullback third thirdData differential sourceDifferential
      sourceCurvature targetCurvature)
  rewrite [← Matrix.mul_assoc, mapData.inverse_mul, Matrix.identity_mul] at result
  exact result

/-- The original Gaussian curvature is unchanged by the actual rational metric pullback at its same admitted points.

The actual curvature matrix transform lowers through the same original
source and target Gram caches. The signed Jacobian factor occurs twice,
and the original source determinant has that same square factor. Cancelling
the original admitted source determinant gives the same retained scalar.
-/
theorem gaussian_pullback (sourceCurvature : Curvature sourceDifferential) (targetCurvature : Curvature differential) :
    sourceCurvature.gaussian = targetCurvature.gaussian := by
  have form := pullback.source_cache mapData targetData sourceData
  have lowered : Matrix.mul sourceData.form.matrix sourceCurvature.matrix =
      Matrix.scalarScale mapData.factor (Matrix.mul mapData.jacobian.transpose
        (Matrix.mul (Matrix.mul targetData.form.matrix targetCurvature.matrix) mapData.jacobian)) := by
    rewrite [form, matrix_conjugate mapData pullback third thirdData differential
      sourceDifferential sourceCurvature targetCurvature]
    exact pullbackLowered _ _ _ _ _ mapData.mul_inverse
  have upper := congrArg Matrix.b lowered
  rewrite [targetCurvature.lowered_eq] at upper
  dsimp only [Matrix.mul, Matrix.transpose, Matrix.scalarScale] at upper
  have determinant : sourceData.form.determinant =
      mapData.factor * mapData.factor * targetData.form.determinant := by
    rewrite [form, targetData.form.pullback_determinant, ← mapData.factor_eq]
    rfl
  apply Fraction.Field.mul_right_cancel_of_ne sourceData.determinant_ne_zero
  calc
    _ = sourceData.form.matrix.a * sourceCurvature.matrix.b +
        sourceData.form.matrix.b * sourceCurvature.matrix.d := sourceCurvature.gaussian_mul_determinant
    _ = _ := upper
    _ = targetCurvature.gaussian * (mapData.factor * mapData.factor * targetData.form.determinant) := by
      rewrite [mapData.factor_eq]
      dsimp only [Matrix.determinant]
      ring1
    _ = _ := congrArg (fun value : Rational => targetCurvature.gaussian * value) determinant.symm

end

end Purelib.Geometry.Plane.Metric.Curvature
