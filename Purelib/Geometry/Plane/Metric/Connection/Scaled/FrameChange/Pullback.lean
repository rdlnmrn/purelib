module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.Pullback
public import Purelib.Geometry.Plane.RationalForm
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Connection.Pullback
import Purelib.Geometry.Plane.Metric.Connection.Frame
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Actual supplied scaled connection pullback with retained frame correction

The original source and target scaled connection banks and their shared
parameter witnesses remain inputs. The original retained frame's actual
coordinate variation supplies its turning correction; the genuine metric
and connection pullback laws supply the original source coefficients.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {point : Point Rational} {mapAdmitted : expressions.Admitted point}
variable (mapData : RationalMap.Differential expressions point mapAdmitted)
variable (pullback : Field.Pullback metric expressions)
variable {targetAdmitted : metric.Admitted mapData.image}
variable {targetData : Field.Differential metric mapData.image targetAdmitted}
variable {targetPartials : Field.Expressions metric} {targetExpressions : Expressions metric targetPartials}
variable {targetRetained : targetData.expressions = targetPartials} {targetConnection : Connection targetData}
variable (targetDifferential : Differential targetExpressions targetData targetRetained targetConnection)
variable {sourceAdmitted : pullback.source.Admitted point}
variable {sourceData : Field.Differential pullback.source point sourceAdmitted}
variable {sourcePartials : Field.Expressions pullback.source}
variable {sourceExpressions : Expressions pullback.source sourcePartials}
variable {sourceRetained : sourceData.expressions = sourcePartials} {sourceConnection : Connection sourceData}
variable (sourceDifferential : Differential sourceExpressions sourceData sourceRetained sourceConnection)
variable {targetCurvatureExpressions : Curvature.Expressions targetExpressions}
variable {sourceCurvatureExpressions : Curvature.Expressions sourceExpressions}
variable {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
variable {targetFactor : Field.DeterminantFactor metric parameter targetDensity}
variable {sourceFactor : Field.DeterminantFactor pullback.source parameter sourceDensity}

/-- The actual retained metric frame splits any nonzero field's turning into its covariant and connection terms.

The supplied field and its coordinate derivative keep their original values.
The same metric first bank, frame matrix and composed connection determine
the frame variation along the actual map coordinate. Metric compatibility
derives the identity in the original quadratic parameter, including axis
fields; no curve, source, winding or desired angular relation is assumed.
-/
theorem frame_turning (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational))
    (direction : Fin 2) (value derivative : Point Rational) (nonzero : value ≠ ⟨0, 0⟩) :
    let position := Point.Vector.transform frame.map.matrix value
    let variation := Point.Vector.transform (frameVariation mapData frame targetConnection direction) value
    let tangent := Point.Vector.transform frame.map.matrix derivative
    Turn.Differential.eta (⟨position.x, position.y⟩ : Pair Rational parameter)
      ⟨variation.x + tangent.x, variation.y + tangent.y⟩ =
      (frame.map.matrix.d / targetData.form.quadrance value) *
        Point.Determinant.positionDeterminant value
          (targetConnection.covariantDerivative (mapData.coordinateDerivative direction) value derivative) -
      (frame.map.matrix.d / targetData.form.matrix.a) *
        (Connection.composedForm mapData targetConnection direction).c := by
  exact Connection.Frame.turning targetConnection parameterMap frame
    (mapData.coordinateDerivative direction) value derivative nonzero

section

variable {targetFactorization : Field.DeterminantFactor.Factorization metric parameter targetDensity}
    {sourceFactorization : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity}
variable (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = targetDensity.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational))
    (targetScaled : Scaled targetCurvatureExpressions targetFactorization)
    (sourceScaled : Scaled sourceCurvatureExpressions sourceFactorization)
    (change : FrameChange targetScaled pullback)
    (targetDefined : targetDensity.Defined (Point.environment mapData.image))
    (sourceDefined : sourceDensity.Defined (Point.environment point))
    (targetPositive : 0 < targetDensity.eval (Point.environment mapData.image))
    (sourcePositive : 0 < sourceDensity.eval (Point.environment point))

include targetDefined mapFactor

/-- The same supplied local image frame gives its actual covariant-column turning correction. -/
private theorem turning_eval_of_map (direction : Fin 2) :
    (change.forms.get direction).eval (Point.environment point) =
      (frame.map.matrix.d / sourceData.form.matrix.a) *
        (mapData.jacobian.a * (Connection.covariantJacobian mapData targetConnection direction).c -
          mapData.jacobian.c * (Connection.covariantJacobian mapData targetConnection direction).a) -
      (frame.map.matrix.d / targetData.form.matrix.a) *
        (Connection.composedForm mapData targetConnection direction).c := by
  let column : Point Rational := ⟨mapData.jacobian.a, mapData.jacobian.c⟩
  let columnDerivative : Point Rational :=
    ⟨(mapData.derivatives.get direction).a, (mapData.derivatives.get direction).c⟩
  have source := pullback.source_cache mapData targetData sourceData
  have sourceFirst : sourceData.form.matrix.a = targetData.form.quadrance column := by
    rewrite [source]
    dsimp only [Gram.pullback, Gram.ofMatrix, Matrix.mul, Matrix.transpose, Gram.quadrance, Gram.pairing, column]
    ring1
  have nonzero : column ≠ ⟨0, 0⟩ := by
    intro zero
    apply sourceData.positive.1.ne'
    apply sourceFirst.trans
    rewrite [zero]
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  have coordinates := change.coordinates_eval_of_map mapData targetDefined parameterMap mapFactor frame
  have derivative := change.coordinates_derivative_eval_of_map mapData targetDefined
    parameterMap mapFactor frame targetConnection direction
  have firstDerivative := congrArg Point.x derivative
  have secondDerivative := congrArg Point.y derivative
  dsimp only at firstDerivative secondDerivative
  have norm : change.norm.eval (Point.environment point) =
      (⟨(Point.Vector.transform frame.map.matrix column).x,
        (Point.Vector.transform frame.map.matrix column).y⟩ : Pair Rational parameter).norm :=
    (change.norm_eval_of_map mapData targetDefined parameterMap mapFactor frame).trans
      (frame.pairing column column).symm
  have before : (change.forms.get direction).eval (Point.environment point) =
      Turn.Differential.eta
        (⟨(Point.Vector.transform frame.map.matrix column).x,
          (Point.Vector.transform frame.map.matrix column).y⟩ : Pair Rational parameter)
        ⟨(coordinateDerivativeFormula mapData frame targetConnection direction).x,
          (coordinateDerivativeFormula mapData frame targetConnection direction).y⟩ := by
    dsimp only [Turn.Differential.eta]
    rewrite [← norm]
    have original := change.forms_eval_of_map mapData targetDefined parameterMap mapFactor frame direction
    rewrite [coordinates, firstDerivative, secondDerivative] at original
    exact original
  have calculation := frame_turning (targetConnection := targetConnection)
    mapData parameterMap frame direction column columnDerivative nonzero
  have after := before.trans calculation
  rewrite [← sourceFirst] at after
  apply after.trans
  dsimp only [Point.Determinant.positionDeterminant, Connection.covariantDerivative, column,
    columnDerivative, Connection.covariantJacobian, Connection.along, Connection.composedForm,
    Matrix.add, Matrix.mul]
  ring1

include targetDifferential sourceDifferential frame sourceDefined targetPositive sourcePositive

/-- Actual positive source/image density readings identify the same local signed scaled form correction. -/
private theorem form_correction_of_map (direction : Fin 2)
    (source_eq : sourceDifferential.forms.get direction = Connection.pullbackForm mapData targetConnection direction)
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) :
    (sourceScaled.forms.get direction).eval (Point.environment point) = orientation *
      ((mapData.coordinateDerivative direction).x *
          (targetScaled.forms.get 0).eval (Point.environment mapData.image) +
        (mapData.coordinateDerivative direction).y *
          (targetScaled.forms.get 1).eval (Point.environment mapData.image) +
        (change.forms.get direction).eval (Point.environment point)) := by
  have lambda : frame.map.matrix.d = targetDensity.eval (Point.environment mapData.image) := by
    have value := congrArg Matrix.d frame.first_axis_matrix
    exact value.trans mapFactor
  have target : (mapData.coordinateDerivative direction).x *
        (targetScaled.forms.get 0).eval (Point.environment mapData.image) +
      (mapData.coordinateDerivative direction).y *
        (targetScaled.forms.get 1).eval (Point.environment mapData.image) =
      (frame.map.matrix.d / targetData.form.matrix.a) *
        (Connection.composedForm mapData targetConnection direction).c := by
    rewrite [targetScaled.forms_eval (differential := targetDifferential) 0,
      targetScaled.forms_eval (differential := targetDifferential) 1,
      targetDifferential.forms_eq 0, targetDifferential.forms_eq 1, lambda]
    dsimp only [Connection.composedForm, Matrix.add, Matrix.scalarScale]
    ring1
  have intertwines := Connection.pullback_intertwines mapData targetConnection direction
  have column := congrArg (fun value : Matrix Rational =>
    mapData.jacobian.a * value.c - mapData.jacobian.c * value.a) intertwines
  dsimp only [Matrix.add, Matrix.mul] at column
  have determinant : mapData.factor * (Connection.pullbackForm mapData targetConnection direction).c =
      mapData.jacobian.a * (Connection.covariantJacobian mapData targetConnection direction).c -
      mapData.jacobian.c * (Connection.covariantJacobian mapData targetConnection direction).a := by
    calc
      _ = mapData.jacobian.a *
          (mapData.jacobian.c * (Connection.pullbackForm mapData targetConnection direction).a +
            mapData.jacobian.d * (Connection.pullbackForm mapData targetConnection direction).c) -
        mapData.jacobian.c *
          (mapData.jacobian.a * (Connection.pullbackForm mapData targetConnection direction).a +
            mapData.jacobian.b * (Connection.pullbackForm mapData targetConnection direction).c) := by
        rewrite [mapData.factor_eq]
        dsimp only [Matrix.determinant]
        ring1
      _ = _ := column
  have turning := turning_eval_of_map mapData pullback parameterMap mapFactor frame targetScaled change targetDefined
    (sourceData := sourceData) (targetConnection := targetConnection) direction
  rewrite [sourceScaled.forms_eval (differential := sourceDifferential), source_eq,
    Field.DeterminantFactor.density_pullback_of_positive mapData pullback targetFactorization sourceFactorization
      targetAdmitted sourceAdmitted targetDefined sourceDefined targetPositive sourcePositive
      orientation orientationSquare orientationPositive, ← lambda]
  calc
    _ = orientation * (frame.map.matrix.d / sourceData.form.matrix.a) *
        (mapData.factor * (Connection.pullbackForm mapData targetConnection direction).c) := by
      apply Fraction.Field.mul_right_cancel_of_ne sourceData.positive.1.ne'
      calc
        _ = ((orientation * mapData.factor * frame.map.matrix.d) / sourceData.form.matrix.a) *
            sourceData.form.matrix.a * (Connection.pullbackForm mapData targetConnection direction).c := by ring1
        _ = (orientation * mapData.factor * frame.map.matrix.d) *
            (Connection.pullbackForm mapData targetConnection direction).c :=
          congrArg (fun value : Rational => value * (Connection.pullbackForm mapData targetConnection direction).c)
            (Fraction.Field.div_mul_cancel_of_ne _ _ sourceData.positive.1.ne')
        _ = orientation * ((frame.map.matrix.d / sourceData.form.matrix.a) * sourceData.form.matrix.a) *
            (mapData.factor * (Connection.pullbackForm mapData targetConnection direction).c) := by
          rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ sourceData.positive.1.ne']
          ring1
        _ = _ := by ring1
    _ = orientation * (frame.map.matrix.d / sourceData.form.matrix.a) *
        (mapData.jacobian.a * (Connection.covariantJacobian mapData targetConnection direction).c -
          mapData.jacobian.c * (Connection.covariantJacobian mapData targetConnection direction).a) :=
      congrArg (fun value : Rational =>
        orientation * (frame.map.matrix.d / sourceData.form.matrix.a) * value) determinant
    _ = _ := by
      rewrite [target, turning]
      ring1

/-- The original metric pullback derives scaled form transport on the actual admitted local density components.

Original coefficient factorizations and genuine point domains/positivity
replace global density extensions. The actual supplied parameter map and
frame consume the same image metric/connection and original derivative banks.
No form, source, output or integral balance is a hypothesis. -/
theorem forms_pullback_of_maps (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) (direction : Fin 2) :
    (sourceScaled.forms.get direction).eval (Point.environment point) = orientation *
      ((mapData.coordinateDerivative direction).x *
          (targetScaled.forms.get 0).eval (Point.environment mapData.image) +
        (mapData.coordinateDerivative direction).y *
          (targetScaled.forms.get 1).eval (Point.environment mapData.image) +
        (change.forms.get direction).eval (Point.environment point)) := by
  have forms := Connection.pullback_forms pullback mapData targetConnection sourceConnection
  have source : sourceDifferential.forms.get direction =
      Connection.pullbackForm mapData targetConnection direction := by
    rewrite [sourceDifferential.forms_eq]
    by_cases zero : direction.val = 0
    · have value : direction = 0 := Fin.ext zero
      rewrite [value]
      exact forms.1
    · have one : direction.val = 1 := by
        have bound := direction.isLt
        omega0
      have value : direction = 1 := Fin.ext one
      rewrite [value]
      exact forms.2
  exact form_correction_of_map (mapData := mapData) (pullback := pullback)
    (targetDifferential := targetDifferential) (sourceDifferential := sourceDifferential)
    (parameterMap := parameterMap) (mapFactor := mapFactor) (frame := frame)
    (targetScaled := targetScaled) (sourceScaled := sourceScaled) (change := change)
    (targetDefined := targetDefined) (sourceDefined := sourceDefined)
    (targetPositive := targetPositive) (sourcePositive := sourcePositive)
    direction source orientation orientationSquare orientationPositive

/-- The same local density/frame admissions contract actual physical velocity through the retained Jacobian. -/
theorem forms_pullback_value_of_maps (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) (velocity : Point Rational) :
    RationalForm.value sourceScaled.forms point velocity = orientation *
      (RationalForm.value targetScaled.forms mapData.image (Point.Vector.transform mapData.jacobian velocity) +
        RationalForm.value change.forms point velocity) := by
  dsimp only [RationalForm.value]
  rewrite [forms_pullback_of_maps (mapData := mapData) (pullback := pullback)
      (targetDifferential := targetDifferential) (sourceDifferential := sourceDifferential)
      (parameterMap := parameterMap) (mapFactor := mapFactor) (frame := frame)
      (targetScaled := targetScaled) (sourceScaled := sourceScaled) (change := change)
      (targetDefined := targetDefined) (sourceDefined := sourceDefined)
      (targetPositive := targetPositive) (sourcePositive := sourcePositive)
      orientation orientationSquare orientationPositive 0,
    forms_pullback_of_maps (mapData := mapData) (pullback := pullback)
      (targetDifferential := targetDifferential) (sourceDifferential := sourceDifferential)
      (parameterMap := parameterMap) (mapFactor := mapFactor) (frame := frame)
      (targetScaled := targetScaled) (sourceScaled := sourceScaled) (change := change)
      (targetDefined := targetDefined) (sourceDefined := sourceDefined)
      (targetPositive := targetPositive) (sourcePositive := sourcePositive)
      orientation orientationSquare orientationPositive 1]
  dsimp only [RationalMap.Differential.coordinateDerivative, Point.Vector.transform]
  simp only [ite_eq_left (show (0 : Fin 2).val = 0 from rfl), ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
  ring1

end

variable (frame : Gram.Frame targetData.form (targetFactor.parameterMap targetData) (⟨1, 0⟩ : Point Rational))
variable (targetScaled : Scaled targetCurvatureExpressions targetFactor.factorization)
variable (sourceScaled : Scaled sourceCurvatureExpressions sourceFactor.factorization)
variable (change : FrameChange targetScaled pullback)

section

include targetDifferential frame

include sourceDifferential

/-- The actual original source scaled connection equals the oriented target pullback plus the same retained frame turn.

Both original scaled connection and derivative owners, original admitted
metrics, map caches and supplied determinant factors remain inputs. The
constructed original connection pullback identifies the source form, and
the actual frame-coordinate derivative readbacks give its turning quotient.
The unit-square orientation makes the same signed Jacobian density factor
positive; no frame-correction identity or replacement owner is assumed.
-/
theorem forms_pullback (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) (direction : Fin 2) :
    (sourceScaled.forms.get direction).eval (Point.environment point) = orientation *
      ((mapData.coordinateDerivative direction).x *
          (targetScaled.forms.get 0).eval (Point.environment mapData.image) +
        (mapData.coordinateDerivative direction).y *
          (targetScaled.forms.get 1).eval (Point.environment mapData.image) +
        (change.forms.get direction).eval (Point.environment point)) :=
  forms_pullback_of_maps (mapData := mapData) (pullback := pullback)
    (parameterMap := targetFactor.parameterMap targetData) (mapFactor := rfl) (frame := frame)
    (targetScaled := targetScaled) (change := change)
    (targetDefined := targetFactor.density_defined mapData.image targetAdmitted)
    (targetDifferential := targetDifferential) (sourceDifferential := sourceDifferential)
    (sourceScaled := sourceScaled)
    (sourceDefined := sourceFactor.density_defined point sourceAdmitted)
    (targetPositive := targetFactor.density_positive mapData.image targetAdmitted)
    (sourcePositive := sourceFactor.density_positive point sourceAdmitted)
    orientation orientationSquare orientationPositive direction

/-- Contracting the actual chart identity gives the signed target pullback and same original frame correction.

The genuine retained Jacobian pushes the supplied physical velocity to
the original image. Both scaled form banks and the frame correction keep
their original metric, connection and determinant-factor owners.
-/
theorem forms_pullback_value (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) (velocity : Point Rational) :
    RationalForm.value sourceScaled.forms point velocity = orientation *
      (RationalForm.value targetScaled.forms mapData.image (Point.Vector.transform mapData.jacobian velocity) +
        RationalForm.value change.forms point velocity) :=
  forms_pullback_value_of_maps (mapData := mapData) (pullback := pullback)
    (parameterMap := targetFactor.parameterMap targetData) (mapFactor := rfl) (frame := frame)
    (targetScaled := targetScaled) (change := change)
    (targetDefined := targetFactor.density_defined mapData.image targetAdmitted)
    (targetDifferential := targetDifferential) (sourceDifferential := sourceDifferential)
    (sourceScaled := sourceScaled)
    (sourceDefined := sourceFactor.density_defined point sourceAdmitted)
    (targetPositive := targetFactor.density_positive mapData.image targetAdmitted)
    (sourcePositive := sourceFactor.density_positive point sourceAdmitted)
    orientation orientationSquare orientationPositive velocity

end

section SourceIdentity

variable {nominalMetric : Field} {nominalAdmission : nominalMetric.Admitted point}
variable {nominalData : Field.Differential nominalMetric point nominalAdmission}
variable {nominalPartials : Field.Expressions nominalMetric}
variable {nominalExpressions : Expressions nominalMetric nominalPartials}
variable {nominalRetained : nominalData.expressions = nominalPartials}
variable {nominalConnection : Connection nominalData}
variable (nominalDifferential : Differential nominalExpressions nominalData nominalRetained nominalConnection)
variable {nominalCurvature : Curvature.Expressions nominalExpressions}
variable {nominalDensity : RationalFunction 2}
variable {targetFactorization : Field.DeterminantFactor.Factorization metric parameter targetDensity}
variable {sourceFactorization : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity}
variable {nominalFactorization : Field.DeterminantFactor.Factorization nominalMetric parameter nominalDensity}

include targetDifferential sourceDifferential nominalDifferential

/-- Original metric identities derive the nominal chart source with its actual signed frame correction.

The nominal, constructed pullback and target scaled banks remain separate
owners. Three finite coefficient identities determine the nominal metric's
first jet, and both positive density factorizations determine its actual
scale. The original chart law then gives the target Jacobian contraction
and the same retained gauge form, without a form or output balance premise.
-/
theorem forms_pullback_value_of_source_identities
    (parameterMap : Pair.ParameterMap Rational targetData.form.determinant parameter)
    (mapFactor : parameterMap.factor = targetDensity.eval (Point.environment mapData.image))
    (frame : Gram.Frame targetData.form parameterMap (⟨1, 0⟩ : Point Rational))
    (targetScaled : Scaled targetCurvatureExpressions targetFactorization)
    (sourceScaled : Scaled sourceCurvatureExpressions sourceFactorization)
    (nominalScaled : Scaled nominalCurvature nominalFactorization)
    (change : FrameChange targetScaled pullback)
    (xx : nominalMetric.xx.Identity pullback.source.xx)
    (xy : nominalMetric.xy.Identity pullback.source.xy)
    (yy : nominalMetric.yy.Identity pullback.source.yy)
    (targetDefined : targetDensity.Defined (Point.environment mapData.image))
    (sourceDefined : sourceDensity.Defined (Point.environment point))
    (nominalDefined : nominalDensity.Defined (Point.environment point))
    (targetPositive : 0 < targetDensity.eval (Point.environment mapData.image))
    (sourcePositive : 0 < sourceDensity.eval (Point.environment point))
    (nominalPositive : 0 < nominalDensity.eval (Point.environment point))
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : 0 < orientation * mapData.factor) (velocity : Point Rational) :
    RationalForm.value nominalScaled.forms point velocity = orientation *
      (RationalForm.value targetScaled.forms mapData.image (Point.Vector.transform mapData.jacobian velocity) +
        RationalForm.value change.forms point velocity) := by
  have nominal := Scaled.value_eq_of_identities nominalDifferential sourceDifferential
    nominalScaled sourceScaled xx xy yy nominalDefined sourceDefined nominalPositive sourcePositive velocity
  exact nominal.trans (forms_pullback_value_of_maps mapData pullback
    targetDifferential sourceDifferential parameterMap mapFactor frame targetScaled sourceScaled change
    targetDefined sourceDefined targetPositive sourcePositive orientation orientationSquare
    orientationPositive velocity)

end SourceIdentity

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

section Composition

/-- Three actual signed pullback identities determine their correction with the outer orientation. -/
private theorem correction_compose (firstSign lastSign source middle target first last direct : Rational)
    (firstSquare : firstSign * firstSign = 1) (lastSquare : lastSign * lastSign = 1)
    (inner : source = firstSign * (middle + first))
    (outer : middle = lastSign * (target + last))
    (composite : source = (firstSign * lastSign) * (target + direct)) :
    direct = last + lastSign * first := by
  have unit : (firstSign * lastSign) * (firstSign * lastSign) = 1 := by
    calc
      _ = (firstSign * firstSign) * (lastSign * lastSign) := by ring1
      _ = _ := by rewrite [firstSquare, lastSquare]; decide
  have nonzero : firstSign * lastSign ≠ 0 := by
    intro zero
    rewrite [zero, Fraction.Field.zero_mul_direct] at unit
    exact Fraction.Field.zero_ne_one unit
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    direct * (firstSign * lastSign) =
        (firstSign * lastSign) * (target + direct) - (firstSign * lastSign) * target := by ring1
    _ = source - (firstSign * lastSign) * target :=
      congrArg (fun value : Rational => value - (firstSign * lastSign) * target) composite.symm
    _ = firstSign * (lastSign * (target + last) + first) - (firstSign * lastSign) * target := by
      rewrite [inner, outer]
      rfl
    _ = firstSign * lastSign * last + firstSign * first := by ring1
    _ = (last + lastSign * first) * (firstSign * lastSign) := by
      have original : (last + lastSign * first) * (firstSign * lastSign) =
          firstSign * lastSign * last + firstSign * (lastSign * lastSign) * first := by ring1
      rewrite [lastSquare, Fraction.Field.mul_one_direct] at original
      exact original.symm

/-- Four signed frame pullbacks give the correction difference around the same chart seam.

All four identities are contractions in the same forward clock and
determinant units. The two routes agree in orientation. The second
original side is read with the native transition orientation and its
opposite traversal sign.
-/
theorem sewn_correction_value
    (leftSign rightSign nativeSign physicalSign : Rational)
    (nativeLeft nativeRight physicalLeft physicalRight : Rational)
    (leftGauge rightGauge nativeGauge physicalGauge : Rational)
    (orientation : leftSign * physicalSign = nativeSign * rightSign)
    (left : nativeLeft = leftSign * (physicalLeft + leftGauge))
    (right : nativeRight = rightSign * (physicalRight + rightGauge))
    (native : nativeLeft = nativeSign * (nativeRight + nativeGauge))
    (physical : physicalLeft = physicalSign * (physicalRight + physicalGauge)) :
    -leftSign * leftGauge + nativeSign * rightSign * rightGauge =
      leftSign * physicalSign * physicalGauge - nativeSign * nativeGauge := by
  calc
    _ = (leftSign * physicalLeft - nativeLeft) -
        nativeSign * (rightSign * physicalRight - nativeRight) := by
          rewrite [left, right]
          ring1
    _ = leftSign * physicalSign * physicalGauge - nativeSign * nativeGauge := by
      rewrite [native, physical]
      calc
        _ = (leftSign * physicalSign) * physicalRight -
            (nativeSign * rightSign) * physicalRight +
            leftSign * physicalSign * physicalGauge - nativeSign * nativeGauge := by ring1
        _ = _ := by rewrite [orientation]; ring1

variable {targetMetric : Field} {outer inner composite : RationalMap}
    {outerExpressions : RationalMap.Expressions outer} {innerExpressions : RationalMap.Expressions inner}
    {compositeExpressions : RationalMap.Expressions composite}
variable (outerPullback : Field.Pullback targetMetric outerExpressions)
    (innerPullback : Field.Pullback outerPullback.source innerExpressions)
    (directPullback : Field.Pullback targetMetric compositeExpressions)
variable {compositionPoint : Point Rational}
    {innerAdmission : innerExpressions.Admitted compositionPoint}
    (innerData : RationalMap.Differential innerExpressions compositionPoint innerAdmission)
    {outerAdmission : outerExpressions.Admitted innerData.image}
    (outerData : RationalMap.Differential outerExpressions innerData.image outerAdmission)
    {directAdmission : compositeExpressions.Admitted compositionPoint}
    (directData : RationalMap.Differential compositeExpressions compositionPoint directAdmission)
variable {targetPartials : Field.Expressions targetMetric}
    {targetExpressions : Expressions targetMetric targetPartials}
    {targetCurvature : Curvature.Expressions targetExpressions}
    {middlePartials : Field.Expressions outerPullback.source}
    {middleExpressions : Expressions outerPullback.source middlePartials}
    {middleCurvature : Curvature.Expressions middleExpressions}
    {successivePartials : Field.Expressions innerPullback.source}
    {successiveExpressions : Expressions innerPullback.source successivePartials}
    {successiveCurvature : Curvature.Expressions successiveExpressions}
    {directPartials : Field.Expressions directPullback.source}
    {directExpressions : Expressions directPullback.source directPartials}
    {directCurvature : Curvature.Expressions directExpressions}
variable {targetAdmission : targetMetric.Admitted outerData.image}
    {targetData : Field.Differential targetMetric outerData.image targetAdmission}
    {targetRetained : targetData.expressions = targetPartials} {targetConnection : Connection targetData}
    (targetDifferential : Differential targetExpressions targetData targetRetained targetConnection)
    {directTargetAdmission : targetMetric.Admitted directData.image}
    {directTargetData : Field.Differential targetMetric directData.image directTargetAdmission}
    {directTargetRetained : directTargetData.expressions = targetPartials}
    {directTargetConnection : Connection directTargetData}
    (directTargetDifferential : Differential targetExpressions directTargetData
      directTargetRetained directTargetConnection)
    {middleAdmission : outerPullback.source.Admitted innerData.image}
    {middleData : Field.Differential outerPullback.source innerData.image middleAdmission}
    {middleRetained : middleData.expressions = middlePartials} {middleConnection : Connection middleData}
    (middleDifferential : Differential middleExpressions middleData middleRetained middleConnection)
    {successiveAdmission : innerPullback.source.Admitted compositionPoint}
    {successiveData : Field.Differential innerPullback.source compositionPoint successiveAdmission}
    {successiveRetained : successiveData.expressions = successivePartials}
    {successiveConnection : Connection successiveData}
    (successiveDifferential : Differential successiveExpressions successiveData
      successiveRetained successiveConnection)
    {directSourceAdmission : directPullback.source.Admitted compositionPoint}
    {directSourceData : Field.Differential directPullback.source compositionPoint directSourceAdmission}
    {directRetained : directSourceData.expressions = directPartials}
    {directConnection : Connection directSourceData}
    (directDifferential : Differential directExpressions directSourceData directRetained directConnection)
variable {commonParameter : Rational}
    {targetDensity middleDensity successiveDensity directDensity : RationalFunction 2}
    {targetFactorization : Field.DeterminantFactor.Factorization targetMetric commonParameter targetDensity}
    {middleFactorization : Field.DeterminantFactor.Factorization outerPullback.source commonParameter middleDensity}
    {successiveFactorization : Field.DeterminantFactor.Factorization
      innerPullback.source commonParameter successiveDensity}
    {directFactorization : Field.DeterminantFactor.Factorization directPullback.source commonParameter directDensity}
variable (targetScaled : Scaled targetCurvature targetFactorization)
    (middleScaled : Scaled middleCurvature middleFactorization)
    (successiveScaled : Scaled successiveCurvature successiveFactorization)
    (directScaled : Scaled directCurvature directFactorization)
    (outerChange : FrameChange targetScaled outerPullback)
    (innerChange : FrameChange middleScaled innerPullback)
    (directChange : FrameChange targetScaled directPullback)
variable (targetMap : Pair.ParameterMap Rational targetData.form.determinant commonParameter)
    (targetMapFactor : targetMap.factor = targetDensity.eval (Point.environment outerData.image))
    (targetFrame : Gram.Frame targetData.form targetMap (⟨1, 0⟩ : Point Rational))
    (directTargetMap : Pair.ParameterMap Rational directTargetData.form.determinant commonParameter)
    (directTargetMapFactor : directTargetMap.factor = targetDensity.eval (Point.environment directData.image))
    (directTargetFrame : Gram.Frame directTargetData.form directTargetMap (⟨1, 0⟩ : Point Rational))
    (middleMap : Pair.ParameterMap Rational middleData.form.determinant commonParameter)
    (middleMapFactor : middleMap.factor = middleDensity.eval (Point.environment innerData.image))
    (middleFrame : Gram.Frame middleData.form middleMap (⟨1, 0⟩ : Point Rational))
variable (targetDefined : targetDensity.Defined (Point.environment outerData.image))
    (middleDefined : middleDensity.Defined (Point.environment innerData.image))
    (successiveDefined : successiveDensity.Defined (Point.environment compositionPoint))
    (directDefined : directDensity.Defined (Point.environment compositionPoint))
    (targetPositive : 0 < targetDensity.eval (Point.environment outerData.image))
    (middlePositive : 0 < middleDensity.eval (Point.environment innerData.image))
    (successivePositive : 0 < successiveDensity.eval (Point.environment compositionPoint))
    (directPositive : 0 < directDensity.eval (Point.environment compositionPoint))

include targetDifferential directTargetDifferential middleDifferential successiveDifferential directDifferential
  successiveScaled directScaled targetMapFactor targetFrame directTargetMapFactor directTargetFrame
  middleMapFactor middleFrame targetDefined middleDefined successiveDefined directDefined
  targetPositive middlePositive successivePositive directPositive in
/-- Genuine composite chart jets determine the same retained signed frame-correction cocycle.

The original direct and successive pullbacks, metric/connection caches,
local positive determinant densities and frames remain separate operands.
True image, Jacobian and formal variation equations derive source metric
compatibility internally. The correction of the outer chart pulls back
through the inner Jacobian; its orientation multiplies the inner correction.
All terms retain their common quadratic parameter and period units.
-/
theorem forms_compose_value_of_maps
    (image : composite.eval compositionPoint = outer.eval (inner.eval compositionPoint))
    (jacobian : Matrix.RationalFunctions.eval (Point.environment compositionPoint) compositeExpressions.jacobian =
      Matrix.mul (Matrix.RationalFunctions.eval (Point.environment (inner.eval compositionPoint))
        outerExpressions.jacobian)
        (Matrix.RationalFunctions.eval (Point.environment compositionPoint) innerExpressions.jacobian))
    (variation : ∀ direction : Fin 2,
      Matrix.RationalFunctions.eval (Point.environment compositionPoint)
        (compositeExpressions.jacobianDerivatives.get direction) =
      Matrix.add
        (Matrix.mul
          (Matrix.add
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 0).eval
                (Point.environment compositionPoint))
              (Matrix.RationalFunctions.eval (Point.environment (inner.eval compositionPoint))
                (outerExpressions.jacobianDerivatives.get 0)))
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 1).eval
                (Point.environment compositionPoint))
              (Matrix.RationalFunctions.eval (Point.environment (inner.eval compositionPoint))
                (outerExpressions.jacobianDerivatives.get 1))))
          (Matrix.RationalFunctions.eval (Point.environment compositionPoint) innerExpressions.jacobian))
        (Matrix.mul
          (Matrix.RationalFunctions.eval (Point.environment (inner.eval compositionPoint)) outerExpressions.jacobian)
          (Matrix.RationalFunctions.eval (Point.environment compositionPoint)
            (innerExpressions.jacobianDerivatives.get direction))))
    (innerSign outerSign : Rational)
    (innerSquare : innerSign * innerSign = 1) (outerSquare : outerSign * outerSign = 1)
    (innerPositive : 0 < innerSign * innerData.factor) (outerPositive : 0 < outerSign * outerData.factor)
    (velocity : Point Rational) :
    RationalForm.value directChange.forms compositionPoint velocity =
      RationalForm.value outerChange.forms innerData.image (Point.Vector.transform innerData.jacobian velocity) +
        outerSign * RationalForm.value innerChange.forms compositionPoint velocity := by
  have actualImages : directData.image = outerData.image :=
    directData.image_eq.trans (image.trans
      ((congrArg outer.eval innerData.image_eq.symm).trans outerData.image_eq.symm))
  have actualJacobian : directData.jacobian = Matrix.mul outerData.jacobian innerData.jacobian := by
    rewrite [directData.jacobian_eq, outerData.jacobian_eq, innerData.jacobian_eq, innerData.image_eq]
    exact jacobian
  have factor : directData.factor = outerData.factor * innerData.factor := by
    rewrite [directData.factor_eq, actualJacobian, Matrix.determinant_mul,
      ← outerData.factor_eq, ← innerData.factor_eq]
    rfl
  have compositeSquare : (innerSign * outerSign) * (innerSign * outerSign) = 1 := by
    calc
      _ = (innerSign * innerSign) * (outerSign * outerSign) := by ring1
      _ = _ := by rewrite [innerSquare, outerSquare]; decide
  have compositePositive : 0 < (innerSign * outerSign) * directData.factor :=
    (Fraction.Order.Arithmetic.mul_pos_direct innerPositive outerPositive).trans_eq
      (by rewrite [factor]; ring1)
  have outerDefined : outer.Defined (inner.eval compositionPoint) := innerData.image_eq ▸ outerAdmission.1
  have metricDefined : targetMetric.Defined (outer.eval (inner.eval compositionPoint)) :=
    (outerData.image_eq.trans (congrArg outer.eval innerData.image_eq)) ▸ targetAdmission.1
  have sourceForm : successiveData.form = directSourceData.form :=
    successiveData.form_eq.trans
      ((Field.Pullback.source_form_compose outerPullback innerPullback directPullback compositionPoint
        innerAdmission.1 outerDefined directAdmission.1 metricDefined image jacobian).trans
          directSourceData.form_eq.symm)
  have sourceFirst (direction : Fin 2) : successiveData.first.get direction =
      directSourceData.first.get direction :=
    (successiveData.first_original direction).trans
      ((Field.Pullback.source_derivative_compose outerPullback innerPullback directPullback compositionPoint
        direction innerAdmission.1 outerDefined directAdmission.1 metricDefined image jacobian
        (variation direction)).trans (directSourceData.first_original direction).symm)
  have targetDefinedDirect : targetDensity.Defined (Point.environment directData.image) :=
    actualImages.symm ▸ targetDefined
  have targetPositiveDirect : 0 < targetDensity.eval (Point.environment directData.image) :=
    actualImages.symm ▸ targetPositive
  have firstDensity := Field.DeterminantFactor.density_pullback_of_positive innerData innerPullback
    middleFactorization successiveFactorization middleAdmission successiveAdmission
    middleDefined successiveDefined middlePositive successivePositive innerSign innerSquare innerPositive
  have lastDensity := Field.DeterminantFactor.density_pullback_of_positive outerData outerPullback
    targetFactorization middleFactorization targetAdmission middleAdmission
    targetDefined middleDefined targetPositive middlePositive outerSign outerSquare outerPositive
  have compositeDensity := Field.DeterminantFactor.density_pullback_of_positive directData directPullback
    targetFactorization directFactorization directTargetAdmission directSourceAdmission
    targetDefinedDirect directDefined targetPositiveDirect directPositive
    (innerSign * outerSign) compositeSquare compositePositive
  have sourceDensity : successiveDensity.eval (Point.environment compositionPoint) =
      directDensity.eval (Point.environment compositionPoint) := by
    rewrite [firstDensity, lastDensity, compositeDensity, actualImages, factor]
    ring1
  have sourceValue := Scaled.value_eq_of_first successiveDifferential directDifferential
    successiveScaled directScaled sourceForm sourceFirst sourceDensity velocity
  have first := forms_pullback_value_of_maps (mapData := innerData) (pullback := innerPullback)
    (targetDifferential := middleDifferential) (sourceDifferential := successiveDifferential)
    (parameterMap := middleMap) (mapFactor := middleMapFactor) (frame := middleFrame)
    (targetScaled := middleScaled) (sourceScaled := successiveScaled) (change := innerChange)
    (targetDefined := middleDefined) (sourceDefined := successiveDefined)
    (targetPositive := middlePositive) (sourcePositive := successivePositive)
    innerSign innerSquare innerPositive velocity
  have last := forms_pullback_value_of_maps (mapData := outerData) (pullback := outerPullback)
    (targetDifferential := targetDifferential) (sourceDifferential := middleDifferential)
    (parameterMap := targetMap) (mapFactor := targetMapFactor) (frame := targetFrame)
    (targetScaled := targetScaled) (sourceScaled := middleScaled) (change := outerChange)
    (targetDefined := targetDefined) (sourceDefined := middleDefined)
    (targetPositive := targetPositive) (sourcePositive := middlePositive)
    outerSign outerSquare outerPositive (Point.Vector.transform innerData.jacobian velocity)
  have direct := forms_pullback_value_of_maps (mapData := directData) (pullback := directPullback)
    (targetDifferential := directTargetDifferential) (sourceDifferential := directDifferential)
    (parameterMap := directTargetMap) (mapFactor := directTargetMapFactor) (frame := directTargetFrame)
    (targetScaled := targetScaled) (sourceScaled := directScaled) (change := directChange)
    (targetDefined := targetDefinedDirect) (sourceDefined := directDefined)
    (targetPositive := targetPositiveDirect) (sourcePositive := directPositive)
    (innerSign * outerSign) compositeSquare compositePositive velocity
  rewrite [actualImages, actualJacobian, Point.Vector.transform_mul] at direct
  exact correction_compose innerSign outerSign _ _ _ _ _ _ innerSquare outerSquare first last
    (sourceValue.trans direct)

end Composition

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
