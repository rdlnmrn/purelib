module

public import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Metric.Connection
public import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field

/-!
# Constructed Levi–Civita pullbacks along original rational maps

The original map Jacobian, inverse and second partial caches transform the
same original target connection forms. Actual mixed map partials and target
torsion give source torsion. The genuine metric product variation gives
source compatibility; uniqueness then identifies these constructed candidates
with the same actual source Levi–Civita coefficient cache.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {point : Point Rational} {mapAdmitted : expressions.Admitted point}

/-- Contract the original target connection forms with the coordinate variation from the same cached map Jacobian. -/
@[expose] def composedForm (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (connection : Connection targetData) (direction : Fin 2) : Matrix Rational :=
  let first := connection.coefficients.get 0
  let second := connection.coefficients.get 1
  let coordinate := mapData.coordinateDerivative direction
  Matrix.add (Matrix.scalarScale coordinate.x (formMatrix first second 0))
    (Matrix.scalarScale coordinate.y (formMatrix first second 1))

/-- The original target metric first-bank contraction is compatible with the same composed coordinate connection
form. -/
theorem composed_metric_compatibility (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (connection : Connection targetData) (direction : Fin 2) :
    Matrix.add (Matrix.scalarScale (mapData.coordinateDerivative direction).x (targetData.first.get 0))
      (Matrix.scalarScale (mapData.coordinateDerivative direction).y (targetData.first.get 1)) =
      Matrix.add (Matrix.mul (composedForm mapData connection direction).transpose targetData.form.matrix)
        (Matrix.mul targetData.form.matrix (composedForm mapData connection direction)) := by
  rewrite [connection.form_metric_compatibility 0, connection.form_metric_compatibility 1]
  dsimp only [composedForm]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose, Matrix.scalarScale] <;> ring1

/-- The original target connection differentiates the same cached Jacobian with its actual retained map second
partial. -/
@[expose] def covariantJacobian (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (connection : Connection targetData) (direction : Fin 2) : Matrix Rational :=
  Matrix.add (Matrix.mul (composedForm mapData connection direction) mapData.jacobian)
    (mapData.derivatives.get direction)

/-- The actual covariant Jacobian cross-direction columns agree by original target torsion and actual map mixed
partials. -/
theorem covariantJacobian_commute (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (connection : Connection targetData) :
    (covariantJacobian mapData connection 0).b = (covariantJacobian mapData connection 1).a ∧
      (covariantJacobian mapData connection 0).d = (covariantJacobian mapData connection 1).c := by
  have mixed := mapData.mixed_derivatives
  have first := connection.torsion_free 0
  have second := connection.torsion_free 1
  constructor <;>
    dsimp only [covariantJacobian, composedForm, RationalMap.Differential.coordinateDerivative, formMatrix,
      Matrix.add, Matrix.mul, Matrix.scalarScale] <;>
    simp only [ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
      ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide), -eq_self, -iff_self]
  · rewrite [first, mixed.1]
    ring1
  · rewrite [second, mixed.2]
    ring1

/-- Transform the actual target connection form with the same retained original Jacobian inverse and covariant
partial. -/
@[expose] def pullbackForm (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (connection : Connection targetData) (direction : Fin 2) : Matrix Rational :=
  Matrix.mul mapData.inverse (covariantJacobian mapData connection direction)

/-- The same original Jacobian intertwines its constructed source connection candidate with the actual covariant
partial. -/
theorem pullback_intertwines (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (connection : Connection targetData) (direction : Fin 2) :
    Matrix.mul mapData.jacobian (pullbackForm mapData connection direction) =
      Matrix.add (Matrix.mul (composedForm mapData connection direction) mapData.jacobian)
        (mapData.derivatives.get direction) := by
  dsimp only [pullbackForm]
  rewrite [← Matrix.mul_assoc, mapData.mul_inverse, Matrix.identity_mul]
  rfl

/-- Both actual transformed coordinate forms satisfy source torsion with the same retained original map inverse. -/
theorem pullback_torsion (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (connection : Connection targetData) :
    (pullbackForm mapData connection 0).b = (pullbackForm mapData connection 1).a ∧
      (pullbackForm mapData connection 0).d = (pullbackForm mapData connection 1).c := by
  have mixed := covariantJacobian_commute mapData connection
  constructor <;> dsimp only [pullbackForm, Matrix.mul] <;> rewrite [mixed.1, mixed.2] <;> rfl

/-- The actual original source first bank contracts its metric with the constructed transformed target
connection form. -/
theorem pullback_metric_compatibility (pullback : Field.Pullback metric expressions)
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (connection : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) (direction : Fin 2) :
    sourceData.first.get direction = Matrix.add
      (Matrix.mul (pullbackForm mapData connection direction).transpose sourceData.form.matrix)
      (Matrix.mul sourceData.form.matrix (pullbackForm mapData connection direction)) := by
  have targetDefined : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  have form : sourceData.form = targetData.form.pullback mapData.jacobian := by
    rewrite [sourceData.form_eq, pullback.source_form point mapAdmitted.1 targetDefined,
      targetData.form_eq, mapData.image_eq, mapData.jacobian_eq]
    rfl
  rewrite [pullback.source_first mapData targetData sourceData direction, form]
  exact targetData.form.pullback_compatible mapData.jacobian (mapData.derivatives.get direction)
    (composedForm mapData connection direction) (pullbackForm mapData connection direction) _
    (composed_metric_compatibility mapData connection direction) (pullback_intertwines mapData connection direction)

/-- The original constructed source Levi–Civita forms equal the actual transformed original target forms.

The original map, both metrics, both differential caches and admissions remain
inputs. The actual Jacobian inverse and mixed partials construct torsion, and
the derived metric product variation constructs compatibility. Uniqueness
identifies the candidate with the same retained source coefficient occurrences.
-/
theorem pullback_forms (pullback : Field.Pullback metric expressions)
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    (targetConnection : Connection targetData)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted} (sourceConnection : Connection sourceData) :
    formMatrix (sourceConnection.coefficients.get 0) (sourceConnection.coefficients.get 1) 0 =
        pullbackForm mapData targetConnection 0 ∧
      formMatrix (sourceConnection.coefficients.get 0) (sourceConnection.coefficients.get 1) 1 =
        pullbackForm mapData targetConnection 1 := by
  have torsion := pullback_torsion mapData targetConnection
  exact sourceConnection.forms_eq_of_compatible _ _ torsion.1 torsion.2
    (pullback_metric_compatibility pullback mapData targetConnection sourceData 0)
    (pullback_metric_compatibility pullback mapData targetConnection sourceData 1)

section

variable (mapData : RationalMap.Differential expressions point mapAdmitted)
variable {targetAdmitted : metric.Admitted mapData.image}
variable {targetData : Field.Differential metric mapData.image targetAdmitted}
variable {targetPartials : Field.Expressions metric} {targetExpressions : Expressions metric targetPartials}
variable {targetRetained : targetData.expressions = targetPartials} {targetConnection : Connection targetData}

/-- Construct the ordered variation of the composed target form from the same original derivative and map caches.

The four original target form partials contract with both coordinate
variations read from the cached Jacobian. The original target form cache
contracts with the coordinate second variation read from that same retained
Jacobian-partial bank.
-/
@[expose] def composedFormDerivative
    (differential : Differential targetExpressions targetData targetRetained targetConnection) (outer inner : Fin 2) :
    Matrix Rational :=
  let first := mapData.coordinateDerivative outer
  let second := mapData.coordinateDerivative inner
  let mixed := mapData.coordinateSecondDerivative outer inner
  Matrix.add
    (Matrix.add (Matrix.scalarScale (first.x * second.x) (differential.formDerivative 0 0))
      (Matrix.scalarScale (first.y * second.x) (differential.formDerivative 1 0)))
    (Matrix.add
      (Matrix.add (Matrix.scalarScale (first.x * second.y) (differential.formDerivative 0 1))
        (Matrix.scalarScale (first.y * second.y) (differential.formDerivative 1 1)))
      (Matrix.add (Matrix.scalarScale mixed.x (differential.forms.get 0))
        (Matrix.scalarScale mixed.y (differential.forms.get 1))))

/-- The constructed composed form variation has the actual differentiated target metric contraction.

The original target connection's genuine first and second metric laws
supply each contraction. The original map coordinate variations consume
its actual retained first and second banks, deriving the complete composed
metric second variation.
-/
theorem composed_metric_derivative
    (differential : Differential targetExpressions targetData targetRetained targetConnection) (outer inner : Fin 2) :
    targetData.secondVariation (mapData.coordinateDerivative outer) (mapData.coordinateDerivative inner)
        (mapData.coordinateSecondDerivative outer inner) =
      Matrix.add
        (Matrix.add
          (Matrix.mul (composedFormDerivative mapData differential outer inner).transpose targetData.form.matrix)
          (Matrix.mul (composedForm mapData targetConnection inner).transpose
            (targetData.firstVariation (mapData.coordinateDerivative outer))))
        (Matrix.add
          (Matrix.mul (targetData.firstVariation (mapData.coordinateDerivative outer))
            (composedForm mapData targetConnection inner))
          (Matrix.mul targetData.form.matrix (composedFormDerivative mapData differential outer inner))) := by
  dsimp only [Field.Differential.secondVariation, Field.Differential.firstVariation]
  rewrite [← differential.metric_derivative 0 0, ← differential.metric_derivative 1 0,
    ← differential.metric_derivative 0 1, ← differential.metric_derivative 1 1]
  dsimp only [Differential.metricDerivative, composedFormDerivative, composedForm]
  rewrite [differential.metric_compatibility 0, differential.metric_compatibility 1,
    differential.forms_eq 0, differential.forms_eq 1]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose, Matrix.scalarScale] <;> ring1

/-- Construct the actual covariant Jacobian variation from the original target derivative and third-map caches. -/
@[expose] def covariantJacobianDerivative
    (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
    (differential : Differential targetExpressions targetData targetRetained targetConnection) (outer inner : Fin 2) :
    Matrix Rational :=
  Matrix.add
    (Matrix.add (Matrix.mul (composedFormDerivative mapData differential outer inner) mapData.jacobian)
      (Matrix.mul (composedForm mapData targetConnection inner) (mapData.derivatives.get outer)))
    ((thirdData.partials.get outer).get inner)

/-- Construct the source form derivative candidate using the same original retained Jacobian inverse.

The actual composed target variation, original Jacobian partial and mixed
third-map reading give the covariant variation. The original transformed
source form contributes its retained product variation. Multiplication by
the same cached inverse solves the differentiated intertwining equation.
-/
@[expose] def pullbackFormDerivative
    (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
    (differential : Differential targetExpressions targetData targetRetained targetConnection) (outer inner : Fin 2) :
    Matrix Rational :=
  let variation := mapData.derivatives.get outer
  let covariant := covariantJacobianDerivative mapData third thirdData differential outer inner
  Matrix.mul mapData.inverse (Matrix.sub covariant
    (Matrix.mul variation (pullbackForm mapData targetConnection inner)))

/-- The original Jacobian and derivative candidate satisfy the constructed differentiated intertwining equation. -/
theorem pullback_derivative_intertwines
    (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
    (differential : Differential targetExpressions targetData targetRetained targetConnection) (outer inner : Fin 2) :
    Matrix.add
      (Matrix.mul mapData.jacobian (pullbackFormDerivative mapData third thirdData differential outer inner))
      (Matrix.mul (mapData.derivatives.get outer) (pullbackForm mapData targetConnection inner)) =
      covariantJacobianDerivative mapData third thirdData differential outer inner := by
  dsimp only [pullbackFormDerivative]
  rewrite [← Matrix.mul_assoc, mapData.mul_inverse, Matrix.identity_mul]
  apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.sub] <;> ring1

/-- Both constructed covariant Jacobian variations have equal cross-direction columns.

The original target connection and its actual derivative bank retain
torsion. The same original third map reading supplies the mixed column
law, so both constructed covariant variations have the required symmetry.
-/
theorem covariantJacobianDerivative_commute
    (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
    (differential : Differential targetExpressions targetData targetRetained targetConnection) (outer : Fin 2) :
    (covariantJacobianDerivative mapData third thirdData differential outer 0).b =
        (covariantJacobianDerivative mapData third thirdData differential outer 1).a ∧
      (covariantJacobianDerivative mapData third thirdData differential outer 0).d =
        (covariantJacobianDerivative mapData third thirdData differential outer 1).c := by
  have mixed := thirdData.inner_commute outer
  have firstDerivative := differential.formDerivative_torsion 0
  have secondDerivative := differential.formDerivative_torsion 1
  have first := targetConnection.torsion_free 0
  have second := targetConnection.torsion_free 1
  constructor <;>
    dsimp only [covariantJacobianDerivative, composedFormDerivative, composedForm] <;>
    rewrite [differential.forms_eq 0, differential.forms_eq 1] <;>
    dsimp only [RationalMap.Differential.coordinateDerivative, RationalMap.Differential.coordinateSecondDerivative,
      formMatrix, Matrix.add, Matrix.mul, Matrix.scalarScale] <;>
    simp only [ite_eq_left (show (0 : Fin 2).val = 0 by rfl),
      ite_eq_right (show (1 : Fin 2).val ≠ 0 by decide), -eq_self, -iff_self]
  · rewrite [firstDerivative.1, secondDerivative.1, first, mixed.1]
    ring1
  · rewrite [firstDerivative.2, secondDerivative.2, second, mixed.2]
    ring1

/-- The constructed source form derivative pair retains torsion using the same original cached Jacobian inverse. -/
theorem pullback_derivative_torsion
    (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
    (differential : Differential targetExpressions targetData targetRetained targetConnection) (outer : Fin 2) :
    (pullbackFormDerivative mapData third thirdData differential outer 0).b =
        (pullbackFormDerivative mapData third thirdData differential outer 1).a ∧
      (pullbackFormDerivative mapData third thirdData differential outer 0).d =
        (pullbackFormDerivative mapData third thirdData differential outer 1).c := by
  have mixed := covariantJacobianDerivative_commute mapData third thirdData differential outer
  have first := pullback_torsion mapData targetConnection
  constructor <;> dsimp only [pullbackFormDerivative, Matrix.mul, Matrix.sub] <;>
    rewrite [mixed.1, mixed.2, first.1, first.2] <;> rfl

/-- The constructed source form derivative has the same actual second metric contraction.

The original source second bank reads the derived Gram product variation.
The original target connection supplies its genuine first and second
metric contractions, and the same cached map inverse supplies both
intertwining laws. Their finite second Gram compatibility gives this
source contraction without assuming a differentiated chart identity.
-/
theorem pullback_derivative_metric_compatibility (pullback : Field.Pullback metric expressions)
    (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
    (differential : Differential targetExpressions targetData targetRetained targetConnection)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) (outer inner : Fin 2) :
    (sourceData.second.get outer).get inner = Matrix.add
      (Matrix.add
        (Matrix.mul (pullbackFormDerivative mapData third thirdData differential outer inner).transpose
          sourceData.form.matrix)
        (Matrix.mul (pullbackForm mapData targetConnection inner).transpose (sourceData.first.get outer)))
      (Matrix.add (Matrix.mul (sourceData.first.get outer) (pullbackForm mapData targetConnection inner))
        (Matrix.mul sourceData.form.matrix
          (pullbackFormDerivative mapData third thirdData differential outer inner))) := by
  have targetDefined : metric.Defined (map.eval point) := (mapData.image_eq ▸ targetAdmitted).1
  have form : sourceData.form = targetData.form.pullback mapData.jacobian := by
    rewrite [sourceData.form_eq, pullback.source_form point mapAdmitted.1 targetDefined,
      targetData.form_eq, mapData.image_eq, mapData.jacobian_eq]
    rfl
  rewrite [pullback.source_second mapData third thirdData targetData sourceData outer inner,
    pullback.source_first mapData targetData sourceData outer, form]
  exact targetData.form.pullbackSecondVariation_compatible
    mapData.jacobian (mapData.derivatives.get outer) (mapData.derivatives.get inner)
    ((thirdData.partials.get outer).get inner)
    (targetData.firstVariation (mapData.coordinateDerivative outer))
    (targetData.firstVariation (mapData.coordinateDerivative inner))
    (targetData.secondVariation (mapData.coordinateDerivative outer) (mapData.coordinateDerivative inner)
      (mapData.coordinateSecondDerivative outer inner))
    (composedForm mapData targetConnection inner) (composedFormDerivative mapData differential outer inner)
    (pullbackForm mapData targetConnection inner)
    (pullbackFormDerivative mapData third thirdData differential outer inner)
    (composed_metric_compatibility mapData targetConnection inner)
    (composed_metric_derivative mapData differential outer inner)
    (pullback_intertwines mapData targetConnection inner)
    (pullback_derivative_intertwines mapData third thirdData differential outer inner)

/-- The actual source connection form derivatives equal the constructed transformation of the original target bank.

Both original metrics, connection expression banks, point caches and
admissions remain inputs. Actual map third mixed partials give candidate
torsion. The derived second metric product contraction and the original
source inverse give uniqueness against the same retained rational source
coefficient derivative bank.
-/
theorem pullback_form_derivatives (pullback : Field.Pullback metric expressions)
    (third : RationalMap.ThirdDerivatives expressions) (thirdData : third.Values mapData)
    (differential : Differential targetExpressions targetData targetRetained targetConnection)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted}
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Expressions pullback.source sourcePartials}
    {sourceRetained : sourceData.expressions = sourcePartials} {sourceConnection : Connection sourceData}
    (sourceDifferential : Differential sourceExpressions sourceData sourceRetained sourceConnection) (outer : Fin 2) :
    sourceDifferential.formDerivative outer 0 =
        pullbackFormDerivative mapData third thirdData differential outer 0 ∧
      sourceDifferential.formDerivative outer 1 =
        pullbackFormDerivative mapData third thirdData differential outer 1 := by
  have forms := pullback_forms pullback mapData targetConnection sourceConnection
  have first : sourceDifferential.forms.get 0 = pullbackForm mapData targetConnection 0 :=
    (sourceDifferential.forms_eq 0).trans forms.1
  have second : sourceDifferential.forms.get 1 = pullbackForm mapData targetConnection 1 :=
    (sourceDifferential.forms_eq 1).trans forms.2
  have torsion := pullback_derivative_torsion mapData third thirdData differential outer
  apply sourceDifferential.formDerivatives_eq_of_compatible outer
    (pullbackFormDerivative mapData third thirdData differential outer 0)
    (pullbackFormDerivative mapData third thirdData differential outer 1) torsion.1 torsion.2
  · rewrite [first]
    exact pullback_derivative_metric_compatibility mapData pullback third thirdData differential sourceData outer 0
  · rewrite [second]
    exact pullback_derivative_metric_compatibility mapData pullback third thirdData differential sourceData outer 1

end

section Trace

open Purelib.Data.Rat

/-- The actual source connection trace retains the true Jacobian logarithmic derivative and target trace.

Original metric compatibility and the genuine determinant pullback first
bank derive this denominator-cleared identity. Both original differentiated
connection form caches remain explicit; no desired trace, density, form or
source balance is an input.
-/
theorem trace_pullback (mapData : RationalMap.Differential expressions point mapAdmitted)
    (pullback : Field.Pullback metric expressions)
    {targetAdmitted : metric.Admitted mapData.image}
    {targetData : Field.Differential metric mapData.image targetAdmitted}
    {targetPartials : Field.Expressions metric} {targetExpressions : Expressions metric targetPartials}
    {targetRetained : targetData.expressions = targetPartials} {targetConnection : Connection targetData}
    (targetDifferential : Differential targetExpressions targetData targetRetained targetConnection)
    {sourceAdmitted : pullback.source.Admitted point}
    {sourceData : Field.Differential pullback.source point sourceAdmitted}
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Expressions pullback.source sourcePartials}
    {sourceRetained : sourceData.expressions = sourcePartials} {sourceConnection : Connection sourceData}
    (sourceDifferential : Differential sourceExpressions sourceData sourceRetained sourceConnection)
    (direction : Fin 2) :
    mapData.factor * (sourceDifferential.forms.get direction).trace =
      (expressions.determinant.derivative direction).eval (Point.environment point) +
        mapData.factor *
          ((mapData.coordinateDerivative direction).x * (targetDifferential.forms.get 0).trace +
            (mapData.coordinateDerivative direction).y * (targetDifferential.forms.get 1).trace) := by
  have sourceTrace := (sourceData.determinant_derivative direction).trans
    (sourceConnection.determinant_derivative direction)
  rewrite [← sourceDifferential.forms_eq direction] at sourceTrace
  have firstTrace := targetConnection.determinant_derivative 0
  have lastTrace := targetConnection.determinant_derivative 1
  rewrite [← targetDifferential.forms_eq 0] at firstTrace
  rewrite [← targetDifferential.forms_eq 1] at lastTrace
  have determinant : sourceData.form.determinant =
      mapData.factor * mapData.factor * targetData.form.determinant := by
    rewrite [pullback.source_cache mapData targetData sourceData, targetData.form.pullback_determinant,
      ← mapData.factor_eq]
    ring1
  have cancel : 2 * mapData.factor * targetData.form.determinant ≠ 0 :=
    Fraction.Field.mul_ne_zero_direct
      (Fraction.Field.mul_ne_zero_direct (by decide : (2 : Rational) ≠ 0) mapData.factor_ne_zero)
      targetData.positive.2.ne'
  apply Fraction.Field.mul_right_cancel_of_ne cancel
  calc
    _ = 2 * sourceData.form.determinant * (sourceDifferential.forms.get direction).trace := by
      rewrite [determinant]
      ring1
    _ = (pullback.source.determinant.derivative direction).eval (Point.environment point) := sourceTrace.symm
    _ = _ := by
      rewrite [pullback.source_determinant_derivative mapData targetData sourceData direction,
        firstTrace, lastTrace]
      ring1

end Trace

end Purelib.Geometry.Plane.Metric.Connection
