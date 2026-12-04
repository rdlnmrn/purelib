module
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
public import Purelib.Geometry.Plane.Metric.Curvature.Values
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Integration.Program.Gaussian.Admission.Reversal
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.Geometry.Surfaces.Triangulation.Face.Program
public import Purelib.Geometry.Triangles.Radial
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Physical sources of an original scaled frame change

Both chart metrics, supplied determinant factors, differentiated connections
and the original Jacobian/frame remain indices. Whole-cell singleton
admissions concern the actual physical contractions of their retained forms.
The genuine signed chart identity derives operational source addition and
signed seam cancellation. No integral or output balance is an input.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RationalFunctions.Curve (RationalCurve)

namespace Source

section

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable (points velocities : Rational → Point Rational)
variable (mapAdmitted : ∀ time, expressions.Admitted (points time))
variable (mapData : ∀ time, RationalMap.Differential expressions (points time) (mapAdmitted time))
variable (pullback : Field.Pullback metric expressions)
variable {targetAdmitted : ∀ time, metric.Admitted (mapData time).image}
variable {targetData : ∀ time, Field.Differential metric (mapData time).image (targetAdmitted time)}
variable {targetPartials : Field.Expressions metric} {targetExpressions : Expressions metric targetPartials}
variable {targetRetained : ∀ time, (targetData time).expressions = targetPartials}
variable {targetConnection : ∀ time, Connection (targetData time)}
variable (targetDifferential : ∀ time,
  Differential targetExpressions (targetData time) (targetRetained time) (targetConnection time))
variable {sourceAdmitted : ∀ time, pullback.source.Admitted (points time)}
variable {sourceData : ∀ time, Field.Differential pullback.source (points time) (sourceAdmitted time)}
variable {sourcePartials : Field.Expressions pullback.source}
variable {sourceExpressions : Expressions pullback.source sourcePartials}
variable {sourceRetained : ∀ time, (sourceData time).expressions = sourcePartials}
variable {sourceConnection : ∀ time, Connection (sourceData time)}
variable (sourceDifferential : ∀ time,
  Differential sourceExpressions (sourceData time) (sourceRetained time) (sourceConnection time))
variable {targetCurvature : Curvature.Expressions targetExpressions}
variable {sourceCurvature : Curvature.Expressions sourceExpressions}
variable {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
variable {targetFactor : Field.DeterminantFactor metric parameter targetDensity}
variable {sourceFactor : Field.DeterminantFactor pullback.source parameter sourceDensity}
variable (frames : ∀ time,
  Gram.Frame (targetData time).form (targetFactor.parameterMap (targetData time)) (⟨1, 0⟩ : Point Rational))
variable (targetScaled : Scaled targetCurvature targetFactor.factorization)
variable (sourceScaled : Scaled sourceCurvature sourceFactor.factorization)
variable (change : FrameChange targetScaled pullback)
variable (orientation : Rational) (orientationSquare : orientation * orientation = 1)
variable (orientationPositive : ∀ time, 0 < orientation * (mapData time).factor)

include targetDifferential sourceDifferential frames orientationSquare orientationPositive

/-- The genuine chart identity supplies addition of the original signed physical source coefficients.

The point and velocity functions can retain an original restoring map and
its actual derivative. This law itself performs no reparameterization and
uses the supplied original numeric caches at exactly those points.
-/
theorem coefficients (time : Rational) :
    (⟨RationalForm.value sourceScaled.forms (points time) (velocities time), 0⟩ : Canonical) =
      (⟨orientation * RationalForm.value targetScaled.forms (mapData time).image
        (Point.Vector.transform (mapData time).jacobian (velocities time)), 0⟩ : Canonical) +
      (⟨orientation * RationalForm.value change.forms (points time) (velocities time), 0⟩ : Canonical) := by
  apply Gaussian.Basic.ext
  · change _ = _ + _
    rewrite [forms_pullback_value (sourceFactor := sourceFactor) (mapData time) pullback
      (targetDifferential time) (sourceDifferential time)
      (frames time) targetScaled sourceScaled change orientation orientationSquare (orientationPositive time)]
    ring1
  · change (0 : Rational) = 0 + 0
    decide

/-- Actual singleton programs for the three physical contractions realize the original chart source addition.

Both target and correction coefficients carry the same actual orientation
sign. Each whole-cell residual is paid by its own original allowance, and
the finite primitive comparison produces operational output equivalence.
-/
def output_equivalent (source target correction : RefinementProgram)
    (sourceAdmission : source.Admits (fun time =>
      ⟨RationalForm.value sourceScaled.forms (points time) (velocities time), 0⟩))
    (targetAdmission : target.Admits (fun time =>
      ⟨orientation * RationalForm.value targetScaled.forms (mapData time).image
        (Point.Vector.transform (mapData time).jacobian (velocities time)), 0⟩))
    (correctionAdmission : correction.Admits (fun time =>
      ⟨orientation * RationalForm.value change.forms (points time) (velocities time), 0⟩)) :
    Equivalence.NamedEquivalent source.output.name (CoherentNamed.add target.output correction.output).name :=
  sourceAdmission.add_output_equivalent targetAdmission correctionAdmission
    (fun time _ _ => coefficients (sourceFactor := sourceFactor)
      points velocities mapAdmitted mapData pullback targetDifferential
      sourceDifferential frames targetScaled sourceScaled change orientation orientationSquare orientationPositive time)

/-- The supplied signed opposite target occurrence leaves the same retained physical correction output.

The erased construction equation adopts actual minus-one integrand scaling;
it makes no assertion about geometric path reversal. No source, frame or
stage factory is run in this comparison.
-/
def sewn_output_equivalent (source target correction opposite : RefinementProgram)
    (opposite_eq : opposite = target.scale (-1))
    (sourceAdmission : source.Admits (fun time =>
      ⟨RationalForm.value sourceScaled.forms (points time) (velocities time), 0⟩))
    (targetAdmission : target.Admits (fun time =>
      ⟨orientation * RationalForm.value targetScaled.forms (mapData time).image
        (Point.Vector.transform (mapData time).jacobian (velocities time)), 0⟩))
    (correctionAdmission : correction.Admits (fun time =>
      ⟨orientation * RationalForm.value change.forms (points time) (velocities time), 0⟩)) :
    Equivalence.NamedEquivalent (CoherentNamed.add source.output opposite.output).name correction.output.name :=
  sourceAdmission.sewn_output_equivalent targetAdmission correctionAdmission
    (fun time _ _ => coefficients (sourceFactor := sourceFactor)
      points velocities mapAdmitted mapData pullback targetDifferential
      sourceDifferential frames targetScaled sourceScaled change orientation orientationSquare orientationPositive time)
    opposite opposite_eq

end

section

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {curve : RationalCurve}
variable (prepared : RationalCurve.Turning.Prepared curve 0 1)
variable (mapAdmitted : ∀ time, expressions.Admitted (prepared.chartPoint time))
variable (mapData : ∀ time, RationalMap.Differential expressions (prepared.chartPoint time) (mapAdmitted time))
variable (pullback : Field.Pullback metric expressions)
variable {targetAdmitted : ∀ time, metric.Admitted (mapData time).image}
variable {targetData : ∀ time, Field.Differential metric (mapData time).image (targetAdmitted time)}
variable {targetPartials : Field.Expressions metric} {targetExpressions : Expressions metric targetPartials}
variable {targetRetained : ∀ time, (targetData time).expressions = targetPartials}
variable {targetConnection : ∀ time, Connection (targetData time)}
variable (targetDifferential : ∀ time,
  Differential targetExpressions (targetData time) (targetRetained time) (targetConnection time))
variable {sourceAdmitted : ∀ time, pullback.source.Admitted (prepared.chartPoint time)}
variable {sourceData : ∀ time, Field.Differential pullback.source (prepared.chartPoint time) (sourceAdmitted time)}
variable {sourcePartials : Field.Expressions pullback.source}
variable {sourceExpressions : Expressions pullback.source sourcePartials}
variable {sourceRetained : ∀ time, (sourceData time).expressions = sourcePartials}
variable {sourceConnection : ∀ time, Connection (sourceData time)}
variable (sourceDifferential : ∀ time,
  Differential sourceExpressions (sourceData time) (sourceRetained time) (sourceConnection time))
variable {targetCurvature : Curvature.Expressions targetExpressions}
variable {sourceCurvature : Curvature.Expressions sourceExpressions}
variable {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
variable {targetFactor : Field.DeterminantFactor metric parameter targetDensity}
variable {sourceFactor : Field.DeterminantFactor pullback.source parameter sourceDensity}
variable (frames : ∀ time,
  Gram.Frame (targetData time).form (targetFactor.parameterMap (targetData time)) (⟨1, 0⟩ : Point Rational))
variable (targetScaled : Scaled targetCurvature targetFactor.factorization)
variable (sourceScaled : Scaled sourceCurvature sourceFactor.factorization)
variable (change : FrameChange targetScaled pullback)
variable (orientation : Rational) (orientationSquare : orientation * orientation = 1)
variable (orientationPositive : ∀ time, 0 < orientation * (mapData time).factor)

include targetDifferential sourceDifferential frames orientationSquare orientationPositive

/-- Adopt an original unit-interval prepared curve and its genuine quotient tangent in the signed source comparison.

The original curve denominator evidence covers the complete source interval.
The supplied preparation, both metric/connection families, original map and
frame banks and all four program occurrences remain the same retained inputs.
-/
def prepared_sewn_output_equivalent (_curveDefined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (source target correction opposite : RefinementProgram)
    (opposite_eq : opposite = target.scale (-1))
    (sourceAdmission : source.Admits (fun time =>
      ⟨RationalForm.value sourceScaled.forms (prepared.chartPoint time) (prepared.chartTangent time), 0⟩))
    (targetAdmission : target.Admits (fun time =>
      ⟨orientation * RationalForm.value targetScaled.forms (mapData time).image
        (Point.Vector.transform (mapData time).jacobian (prepared.chartTangent time)), 0⟩))
    (correctionAdmission : correction.Admits (fun time =>
      ⟨orientation * RationalForm.value change.forms (prepared.chartPoint time) (prepared.chartTangent time), 0⟩)) :
    Equivalence.NamedEquivalent (CoherentNamed.add source.output opposite.output).name correction.output.name :=
  sewn_output_equivalent (sourceFactor := sourceFactor)
    prepared.chartPoint prepared.chartTangent mapAdmitted mapData pullback
    targetDifferential sourceDifferential frames targetScaled sourceScaled change orientation orientationSquare
    orientationPositive source target correction opposite opposite_eq
    sourceAdmission targetAdmission correctionAdmission

/-- Actual opposite physical target traversal leaves the independently admitted original frame correction.

Both actual target curves retain their supplied derivative caches and full
unit domains. Their point reversal and tangent negation derive the opposite
coefficient; the original chart law derives source addition. Four supplied
output observations remain the observations used by the final comparison.
-/
def prepared_reverse_sewn_output_equivalent
    (_curveDefined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    {targetCurve oppositeCurve : RationalCurve}
    (targetCurveDifferential : targetCurve.Differential) (oppositeDifferential : oppositeCurve.Differential)
    (_targetDefined : ∀ time, 0 ≤ time → time ≤ 1 → targetCurve.denominatorAt time ≠ 0)
    (_oppositeDefined : ∀ time, 0 ≤ time → time ≤ 1 → oppositeCurve.denominatorAt time ≠ 0)
    (targetPoint : ∀ time, 0 ≤ time → time ≤ 1 →
      (⟨(targetCurve.point time).re, (targetCurve.point time).im⟩ : Point Rational) = (mapData time).image)
    (targetTangent : ∀ time, 0 ≤ time → time ≤ 1 →
      (⟨(targetCurveDifferential.tangent time).re, (targetCurveDifferential.tangent time).im⟩ : Point Rational) =
        Point.Vector.transform (mapData time).jacobian (prepared.chartTangent time))
    (oppositePoint : ∀ time, 0 ≤ time → time ≤ 1 → oppositeCurve.point time = targetCurve.point (1 - time))
    (oppositeTangent : ∀ time, 0 ≤ time → time ≤ 1 →
      oppositeDifferential.tangent time = -targetCurveDifferential.tangent (1 - time))
    (source target correction opposite : RefinementProgram)
    (sourceAdmission : source.Admits (fun time =>
      ⟨RationalForm.value sourceScaled.forms (prepared.chartPoint time) (prepared.chartTangent time), 0⟩))
    (targetAdmission : target.Admits (fun time =>
      ⟨orientation * RationalForm.value targetScaled.forms
        ⟨(targetCurve.point time).re, (targetCurve.point time).im⟩
        ⟨(targetCurveDifferential.tangent time).re, (targetCurveDifferential.tangent time).im⟩, 0⟩))
    (correctionAdmission : correction.Admits (fun time =>
      ⟨orientation * RationalForm.value change.forms (prepared.chartPoint time) (prepared.chartTangent time), 0⟩))
    (oppositeAdmission : opposite.Admits (fun time =>
      ⟨orientation * RationalForm.value targetScaled.forms
        ⟨(oppositeCurve.point time).re, (oppositeCurve.point time).im⟩
        ⟨(oppositeDifferential.tangent time).re, (oppositeDifferential.tangent time).im⟩, 0⟩))
    (sourceOutput targetOutput correctionOutput oppositeOutput : CoherentNamed)
    (source_eq : sourceOutput = source.output) (target_eq : targetOutput = target.output)
    (correction_eq : correctionOutput = correction.output) (opposite_eq : oppositeOutput = opposite.output) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceOutput oppositeOutput).name correctionOutput.name := by
  apply sourceAdmission.reverse_sewn_output_equivalent targetAdmission correctionAdmission oppositeAdmission
    _ _ sourceOutput targetOutput correctionOutput oppositeOutput source_eq target_eq correction_eq opposite_eq
  · intro time lower upper
    have law := coefficients (sourceFactor := sourceFactor)
      prepared.chartPoint prepared.chartTangent mapAdmitted mapData pullback
      targetDifferential sourceDifferential frames targetScaled sourceScaled change orientation
      orientationSquare orientationPositive time
    rewrite [← targetPoint time lower upper, ← targetTangent time lower upper] at law
    exact law
  · intro time lower upper
    have law := RationalForm.coefficient_reverse targetScaled.forms targetCurveDifferential oppositeDifferential
      time (oppositePoint time lower upper) (oppositeTangent time lower upper)
    have real := congrArg Gaussian.Basic.re law
    change RationalForm.value targetScaled.forms _ _ = -RationalForm.value targetScaled.forms _ _ at real
    apply Gaussian.Basic.ext
    · change orientation * _ = -(orientation * _)
      rewrite [real]
      ring1
    · change (0 : Rational) = -0
      decide

end

section Composition

open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {targetMetric : Field} {outer inner composite : RationalMap}
    {outerExpressions : RationalMap.Expressions outer} {innerExpressions : RationalMap.Expressions inner}
    {compositeExpressions : RationalMap.Expressions composite}
variable (outerPullback : Field.Pullback targetMetric outerExpressions)
    (innerPullback : Field.Pullback outerPullback.source innerExpressions)
    (directPullback : Field.Pullback targetMetric compositeExpressions)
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
variable {parameter : Rational} {targetDensity middleDensity successiveDensity directDensity : RationalFunction 2}
    {targetFactor : Field.DeterminantFactor.Factorization targetMetric parameter targetDensity}
    {middleFactor : Field.DeterminantFactor.Factorization outerPullback.source parameter middleDensity}
    {successiveFactor : Field.DeterminantFactor.Factorization innerPullback.source parameter successiveDensity}
    {directFactor : Field.DeterminantFactor.Factorization directPullback.source parameter directDensity}
variable (targetScaled : Scaled targetCurvature targetFactor) (middleScaled : Scaled middleCurvature middleFactor)
    (successiveScaled : Scaled successiveCurvature successiveFactor)
    (directScaled : Scaled directCurvature directFactor)
    (outerChange : FrameChange targetScaled outerPullback) (innerChange : FrameChange middleScaled innerPullback)
    (directChange : FrameChange targetScaled directPullback)

/-- Genuine three-chart jets compare the original supplied correction sources on their actual prepared curves.

The direct and successive map, metric, first-bank, density and frame owners
remain independent. True whole-interval image and tangent transport feeds
the derived correction cocycle in the same parameter units. Finite FTC
adopts the three supplied programme heads, with the outer orientation on
the actual inner programme coefficient. No balance or output relation is
an input, and no programme, observation or scanner is reconstructed.
-/
def composition_output_equivalent_of_maps {curve middleCurve : RationalCurve}
    (prepared : RationalCurve.Turning.Prepared curve 0 1)
    (middlePrepared : RationalCurve.Turning.Prepared middleCurve 0 1)
    (_defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (_middleDefined : ∀ time, 0 ≤ time → time ≤ 1 → middleCurve.denominatorAt time ≠ 0)
    (innerAdmission : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
      innerExpressions.Admitted (prepared.chartPoint u.1))
    (innerData : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       RationalMap.Differential innerExpressions (prepared.chartPoint u.1) (innerAdmission u))
    (outerAdmission : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       outerExpressions.Admitted (innerData u).image)
    (outerData : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       RationalMap.Differential outerExpressions (innerData u).image (outerAdmission u))
    (directAdmission : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
      compositeExpressions.Admitted (prepared.chartPoint u.1))
    (directData : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       RationalMap.Differential compositeExpressions (prepared.chartPoint u.1) (directAdmission u))
    (targetAdmission : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       targetMetric.Admitted (outerData u).image)
    (targetValues : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       Curvature.Values targetExpressions (outerData u).image (targetAdmission u))
    (directTargetAdmission : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       targetMetric.Admitted (directData u).image)
    (directTargetValues : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       Curvature.Values targetExpressions (directData u).image (directTargetAdmission u))
    (middleAdmission : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       outerPullback.source.Admitted (innerData u).image)
    (middleValues : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       Curvature.Values middleExpressions (innerData u).image (middleAdmission u))
    (successiveAdmission : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
      innerPullback.source.Admitted (prepared.chartPoint u.1))
    (successiveValues : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },

      Curvature.Values successiveExpressions (prepared.chartPoint u.1) (successiveAdmission u))
    (directSourceAdmission : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
      directPullback.source.Admitted (prepared.chartPoint u.1))
    (directValues : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       Curvature.Values directExpressions (prepared.chartPoint u.1) (directSourceAdmission u))
    (targetMaps : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       Pair.ParameterMap Rational (targetValues u).data.form.determinant parameter)
    (targetFactors : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       (targetMaps u).factor = targetDensity.eval (Point.environment (outerData u).image))
    (targetFrames : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       Gram.Frame (targetValues u).data.form (targetMaps u) (⟨1, 0⟩ : Point Rational))
    (directTargetMaps : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       Pair.ParameterMap Rational (directTargetValues u).data.form.determinant parameter)
    (directTargetFactors : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },

      (directTargetMaps u).factor = targetDensity.eval (Point.environment (directData u).image))
    (directTargetFrames : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },

      Gram.Frame (directTargetValues u).data.form (directTargetMaps u) (⟨1, 0⟩ : Point Rational))
    (middleMaps : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       Pair.ParameterMap Rational (middleValues u).data.form.determinant parameter)
    (middleFactors : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       (middleMaps u).factor = middleDensity.eval (Point.environment (innerData u).image))
    (middleFrames : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       Gram.Frame (middleValues u).data.form (middleMaps u) (⟨1, 0⟩ : Point Rational))
    (targetDefined : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       targetDensity.Defined (Point.environment (outerData u).image))
    (middleDefined : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       middleDensity.Defined (Point.environment (innerData u).image))
    (successiveDefined : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
      successiveDensity.Defined (Point.environment (prepared.chartPoint u.1)))
    (directDefined : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
      directDensity.Defined (Point.environment (prepared.chartPoint u.1)))
    (targetPositive : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       0 < targetDensity.eval (Point.environment (outerData u).image))
    (middlePositive : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       0 < middleDensity.eval (Point.environment (innerData u).image))
    (successivePositive : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
      0 < successiveDensity.eval (Point.environment (prepared.chartPoint u.1)))
    (directPositive : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
      0 < directDensity.eval (Point.environment (prepared.chartPoint u.1)))
    (image : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
      composite.eval (prepared.chartPoint u.1) = outer.eval (inner.eval (prepared.chartPoint u.1)))
    (jacobian : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
      Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint u.1)) compositeExpressions.jacobian =
        Matrix.mul (Matrix.RationalFunctions.eval (Point.environment (inner.eval (prepared.chartPoint u.1)))
          outerExpressions.jacobian)
          (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint u.1)) innerExpressions.jacobian))
    (variation : ∀ (u : { time : Rational // 0 ≤ time ∧ time ≤ 1 }) (direction : Fin 2),
      Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint u.1))
        (compositeExpressions.jacobianDerivatives.get direction) =
      Matrix.add
        (Matrix.mul
          (Matrix.add
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 0).eval
                (Point.environment (prepared.chartPoint u.1)))
              (Matrix.RationalFunctions.eval (Point.environment (inner.eval (prepared.chartPoint u.1)))
                (outerExpressions.jacobianDerivatives.get 0)))
            (Matrix.scalarScale (((innerExpressions.first.get direction).get 1).eval
                (Point.environment (prepared.chartPoint u.1)))
              (Matrix.RationalFunctions.eval (Point.environment (inner.eval (prepared.chartPoint u.1)))
                (outerExpressions.jacobianDerivatives.get 1))))
          (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint u.1)) innerExpressions.jacobian))
        (Matrix.mul
          (Matrix.RationalFunctions.eval (Point.environment (inner.eval (prepared.chartPoint u.1)))
            outerExpressions.jacobian)
          (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint u.1))
            (innerExpressions.jacobianDerivatives.get direction))))
    (innerSign outerSign : Rational) (innerSquare : innerSign * innerSign = 1)
    (outerSquare : outerSign * outerSign = 1)
    (innerPositive : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       0 < innerSign * (innerData u).factor)
    (outerPositive : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       0 < outerSign * (outerData u).factor)
    (middlePoint : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       middlePrepared.chartPoint u.1 = (innerData u).image)
    (middleTangent : ∀ u : { time : Rational // 0 ≤ time ∧ time ≤ 1 },
       middlePrepared.chartTangent u.1 =
      Point.Vector.transform (innerData u).jacobian (prepared.chartTangent u.1))
    (directProgram outerProgram innerProgram : RefinementProgram)
    (directAdmitted : directProgram.Admits (fun time =>
      ⟨RationalForm.value directChange.forms (prepared.chartPoint time) (prepared.chartTangent time), 0⟩))
    (outerAdmitted : outerProgram.Admits (fun time =>
      ⟨RationalForm.value outerChange.forms (middlePrepared.chartPoint time) (middlePrepared.chartTangent time), 0⟩))
    (innerAdmitted : innerProgram.Admits (fun time =>
      ⟨outerSign * RationalForm.value innerChange.forms
        (prepared.chartPoint time) (prepared.chartTangent time), 0⟩))
    (directHead outerHead innerHead : CoherentNamed)
    (directOriginal : directHead = directProgram.output) (outerOriginal : outerHead = outerProgram.output)
    (innerOriginal : innerHead = innerProgram.output) :
    Equivalence.NamedEquivalent directHead.name (CoherentNamed.add outerHead innerHead).name := by
  apply directAdmitted.add_output_equivalent_ofOutputs outerAdmitted innerAdmitted _
    directHead outerHead innerHead directOriginal outerOriginal innerOriginal
  intro time lower upper
  let u : { time : Rational // 0 ≤ time ∧ time ≤ 1 } := ⟨time, lower, upper⟩
  have actual := forms_compose_value_of_maps
    (outerPullback := outerPullback) (innerPullback := innerPullback) (directPullback := directPullback)
    (innerData := innerData u) (outerData := outerData u) (directData := directData u)
    (targetDifferential := (targetValues u).differential)
    (directTargetDifferential := (directTargetValues u).differential)
    (middleDifferential := (middleValues u).differential)
    (successiveDifferential := (successiveValues u).differential) (directDifferential := (directValues u).differential)
    (targetScaled := targetScaled) (middleScaled := middleScaled)
    (successiveScaled := successiveScaled) (directScaled := directScaled)
    (outerChange := outerChange) (innerChange := innerChange) (directChange := directChange)
    (targetMap := targetMaps u) (targetMapFactor := targetFactors u) (targetFrame := targetFrames u)
    (directTargetMap := directTargetMaps u) (directTargetMapFactor := directTargetFactors u)
    (directTargetFrame := directTargetFrames u)
    (middleMap := middleMaps u) (middleMapFactor := middleFactors u) (middleFrame := middleFrames u)
    (targetDefined := targetDefined u) (middleDefined := middleDefined u)
    (successiveDefined := successiveDefined u) (directDefined := directDefined u)
    (targetPositive := targetPositive u) (middlePositive := middlePositive u)
    (successivePositive := successivePositive u) (directPositive := directPositive u)
    (image u) (jacobian u) (variation u) innerSign outerSign innerSquare outerSquare
    (innerPositive u) (outerPositive u) (prepared.chartTangent time)
  rewrite [← middlePoint u, ← middleTangent u] at actual
  exact Purelib.Data.Gaussian.Basic.ext actual (by change (0 : Rational) = 0 + 0; decide)

end Composition

section Local

open Purelib.Algebra.Quadratic (Pair)

variable {metric : Field} {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {curve : RationalCurve} (prepared : RationalCurve.Turning.Prepared curve 0 1)
variable (pullbacks : Field.Pullback metric expressions)
variable {targetPartials : Field.Expressions metric} {targetExpressions : Expressions metric targetPartials}
variable {sourcePartials : Field.Expressions pullbacks.source}
variable {sourceExpressions : Expressions pullbacks.source sourcePartials}
variable {targetCurvature : Curvature.Expressions targetExpressions}
variable {sourceCurvature : Curvature.Expressions sourceExpressions}
variable {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
variable {targetFactorization : Field.DeterminantFactor.Factorization metric parameter targetDensity}
variable {sourceFactorization : Field.DeterminantFactor.Factorization pullbacks.source parameter sourceDensity}
variable (localTargetScaled : Scaled targetCurvature targetFactorization)
variable (localSourceScaled : Scaled sourceCurvature sourceFactorization)
variable (localChanges : FrameChange localTargetScaled pullbacks)
variable (orientation : Rational) (orientationSquare : orientation * orientation = 1)

/-- Actual local chart geometry derives the same three supplied whole-cell source observations.

Both original metric and derivative banks, local determinant factorizations
and supplied parameter map/frame stay retained. The target coefficient may
be an original restoring-map expression; its actual Jacobian-image equation
is required only on the unit parameter domain. No globally positive density,
new source observation or output balance is assumed.
-/
def prepared_output_equivalent_of_maps (_sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (unitMapAdmitted : ∀ (time : Rational), 0 ≤ time → time ≤ 1 →
      expressions.Admitted (prepared.chartPoint time))
    (unitMapData : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      RationalMap.Differential expressions
      (prepared.chartPoint time) (unitMapAdmitted time lower upper))
    (unitTargetAdmitted : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      metric.Admitted (unitMapData time lower upper).image)
    (unitTargetData : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential metric
      (unitMapData time lower upper).image (unitTargetAdmitted time lower upper))
    (unitTargetRetained : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitTargetData time lower upper).expressions = targetPartials)
    (unitTargetConnections : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitTargetData time lower upper))
    (unitTargetDifferentials : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential targetExpressions (unitTargetData time lower upper)
        (unitTargetRetained time lower upper) (unitTargetConnections time lower upper))
    (unitSourceAdmitted : ∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      pullbacks.source.Admitted (prepared.chartPoint time))
    (unitSourceData : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential pullbacks.source
      (prepared.chartPoint time) (unitSourceAdmitted time lower upper))
    (unitSourceRetained : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitSourceData time lower upper).expressions = sourcePartials)
    (unitSourceConnections : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitSourceData time lower upper))
    (unitSourceDifferentials : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential sourceExpressions (unitSourceData time lower upper)
        (unitSourceRetained time lower upper) (unitSourceConnections time lower upper))
    (unitParameterMaps : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Pair.ParameterMap Rational
        (unitTargetData time lower upper).form.determinant parameter)
    (unitMapFactors : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitParameterMaps time lower upper).factor =
        targetDensity.eval (Point.environment (unitMapData time lower upper).image))
    (unitFrames : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Gram.Frame (unitTargetData time lower upper).form
        (unitParameterMaps time lower upper) (⟨1, 0⟩ : Point Rational))
    (unitTargetDefined : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      targetDensity.Defined (Point.environment (unitMapData time lower upper).image))
    (unitSourceDefined : ∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    (unitTargetPositive : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      0 < targetDensity.eval (Point.environment (unitMapData time lower upper).image))
    (unitSourcePositive : ∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      0 < sourceDensity.eval (Point.environment (prepared.chartPoint time)))
    (unitOrientation : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      0 < orientation * (unitMapData time lower upper).factor)
    (targetCoefficient : Rational → Canonical)
    (targetCoefficientOriginal : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      targetCoefficient time =
        ⟨orientation * RationalForm.value localTargetScaled.forms
          (unitMapData time lower upper).image
          (Point.Vector.transform (unitMapData time lower upper).jacobian
            (prepared.chartTangent time)), 0⟩)
    (source target correction : RefinementProgram)
    (sourceAdmission : source.Admits (fun time =>
      ⟨RationalForm.value localSourceScaled.forms
        (prepared.chartPoint time) (prepared.chartTangent time), 0⟩))
    (targetAdmission : target.Admits (targetCoefficient))
    (correctionAdmission : correction.Admits (fun time =>
      ⟨orientation * RationalForm.value localChanges.forms
        (prepared.chartPoint time) (prepared.chartTangent time), 0⟩))
    (sourceObservations targetObservations correctionObservations : CoherentNamed)
    (sourceOriginal : sourceObservations = source.output)
    (targetOriginal : targetObservations = target.output)
    (correctionOriginal : correctionObservations = correction.output)
 :
    Equivalence.NamedEquivalent sourceObservations.name
      (CoherentNamed.add targetObservations correctionObservations).name := by
  apply sourceAdmission.add_output_equivalent_ofOutputs targetAdmission correctionAdmission
    _ (sourceObservations) (targetObservations) (correctionObservations)
    (sourceOriginal) (targetOriginal) (correctionOriginal)
  intro time lower upper
  have actual := forms_pullback_value_of_maps
    (mapData := unitMapData time lower upper) (pullback := pullbacks)
    (targetDifferential := unitTargetDifferentials time lower upper)
    (sourceDifferential := unitSourceDifferentials time lower upper)
    (parameterMap := unitParameterMaps time lower upper)
    (mapFactor := unitMapFactors time lower upper) (frame := unitFrames time lower upper)
    (targetScaled := localTargetScaled) (sourceScaled := localSourceScaled)
    (change := localChanges)
    (targetDefined := unitTargetDefined time lower upper)
    (sourceDefined := unitSourceDefined time lower upper)
    (targetPositive := unitTargetPositive time lower upper)
    (sourcePositive := unitSourcePositive time lower upper)
    (orientation) orientationSquare (unitOrientation time lower upper)
    (prepared.chartTangent time)
  rewrite [targetCoefficientOriginal time lower upper]
  apply Purelib.Data.Gaussian.Basic.ext
  · change _ = _ + _
    rewrite [actual]
    exact Fraction.Field.left_distrib _ _ _
  · change (0 : Rational) = 0 + 0
    decide

section Nominal

variable {nominalMetric : Field} {nominalPartials : Field.Expressions nominalMetric}
variable {nominalExpressions : Expressions nominalMetric nominalPartials}
variable {nominalCurvature : Curvature.Expressions nominalExpressions} {nominalDensity : RationalFunction 2}
variable {nominalFactorization : Field.DeterminantFactor.Factorization nominalMetric parameter nominalDensity}
variable (nominalScaled : Scaled nominalCurvature nominalFactorization)
variable (xx : nominalMetric.xx.Identity pullbacks.source.xx)
variable (xy : nominalMetric.xy.Identity pullbacks.source.xy)
variable (yy : nominalMetric.yy.Identity pullbacks.source.yy)

/-- Original metric identities and three retained admissions construct the nominal chart-source comparison.

The target, constructed pullback and nominal source metric/connection banks
remain separate owners. Their genuine first jets, positive density domains
and coefficient identities derive the nominal source law with its signed
frame correction. The same three programmes and observations retain every
request payment; no source balance, output value or period is supplied.
-/
def prepared_output_equivalent_of_source_identities
    (_sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (unitMapAdmitted : ∀ (time : Rational), 0 ≤ time → time ≤ 1 →
      expressions.Admitted (prepared.chartPoint time))
    (unitMapData : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      RationalMap.Differential expressions
      (prepared.chartPoint time) (unitMapAdmitted time lower upper))
    (unitTargetAdmitted : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      metric.Admitted (unitMapData time lower upper).image)
    (unitTargetData : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential metric
      (unitMapData time lower upper).image (unitTargetAdmitted time lower upper))
    (unitTargetRetained : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitTargetData time lower upper).expressions = targetPartials)
    (unitTargetConnections : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitTargetData time lower upper))
    (unitTargetDifferentials : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential targetExpressions (unitTargetData time lower upper)
        (unitTargetRetained time lower upper) (unitTargetConnections time lower upper))
    (unitSourceAdmitted : ∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      pullbacks.source.Admitted (prepared.chartPoint time))
    (unitSourceData : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential pullbacks.source
      (prepared.chartPoint time) (unitSourceAdmitted time lower upper))
    (unitSourceRetained : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitSourceData time lower upper).expressions = sourcePartials)
    (unitSourceConnections : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitSourceData time lower upper))
    (unitSourceDifferentials : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential sourceExpressions (unitSourceData time lower upper)
        (unitSourceRetained time lower upper) (unitSourceConnections time lower upper))
    (unitNominalAdmitted : ∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      nominalMetric.Admitted (prepared.chartPoint time))
    (unitNominalData : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Field.Differential nominalMetric (prepared.chartPoint time) (unitNominalAdmitted time lower upper))
    (unitNominalRetained : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitNominalData time lower upper).expressions = nominalPartials)
    (unitNominalConnections : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Connection (unitNominalData time lower upper))
    (unitNominalDifferentials : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Differential nominalExpressions (unitNominalData time lower upper)
        (unitNominalRetained time lower upper) (unitNominalConnections time lower upper))
    (unitParameterMaps : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Pair.ParameterMap Rational
        (unitTargetData time lower upper).form.determinant parameter)
    (unitMapFactors : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      (unitParameterMaps time lower upper).factor =
        targetDensity.eval (Point.environment (unitMapData time lower upper).image))
    (unitFrames : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      Gram.Frame (unitTargetData time lower upper).form
        (unitParameterMaps time lower upper) (⟨1, 0⟩ : Point Rational))
    (unitTargetDefined : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      targetDensity.Defined (Point.environment (unitMapData time lower upper).image))
    (unitSourceDefined : ∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    (unitNominalDefined : ∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      nominalDensity.Defined (Point.environment (prepared.chartPoint time)))
    (unitTargetPositive : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      0 < targetDensity.eval (Point.environment (unitMapData time lower upper).image))
    (unitSourcePositive : ∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      0 < sourceDensity.eval (Point.environment (prepared.chartPoint time)))
    (unitNominalPositive : ∀ (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1),
      0 < nominalDensity.eval (Point.environment (prepared.chartPoint time)))
    (unitOrientation : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      0 < orientation * (unitMapData time lower upper).factor)
    (targetCoefficient : Rational → Canonical)
    (targetCoefficientOriginal : ∀ (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1),
      targetCoefficient time =
        ⟨orientation * RationalForm.value localTargetScaled.forms
          (unitMapData time lower upper).image
          (Point.Vector.transform (unitMapData time lower upper).jacobian
            (prepared.chartTangent time)), 0⟩)
    (source target correction : RefinementProgram)
    (sourceAdmission : source.Admits (fun time =>
      ⟨RationalForm.value nominalScaled.forms
        (prepared.chartPoint time) (prepared.chartTangent time), 0⟩))
    (targetAdmission : target.Admits (targetCoefficient))
    (correctionAdmission : correction.Admits (fun time =>
      ⟨orientation * RationalForm.value localChanges.forms
        (prepared.chartPoint time) (prepared.chartTangent time), 0⟩))
    (sourceObservations targetObservations correctionObservations : CoherentNamed)
    (sourceOriginal : sourceObservations = source.output)
    (targetOriginal : targetObservations = target.output)
    (correctionOriginal : correctionObservations = correction.output)
 :
    Equivalence.NamedEquivalent sourceObservations.name
      (CoherentNamed.add targetObservations correctionObservations).name := by
  apply sourceAdmission.add_output_equivalent_ofOutputs targetAdmission correctionAdmission
    _ sourceObservations targetObservations correctionObservations sourceOriginal targetOriginal correctionOriginal
  intro time lower upper
  have actual := forms_pullback_value_of_source_identities
    (mapData := unitMapData time lower upper) (pullback := pullbacks)
    (targetDifferential := unitTargetDifferentials time lower upper)
    (sourceDifferential := unitSourceDifferentials time lower upper)
    (nominalDifferential := unitNominalDifferentials time lower upper)
    (unitParameterMaps time lower upper) (unitMapFactors time lower upper) (unitFrames time lower upper)
    localTargetScaled localSourceScaled nominalScaled localChanges xx xy yy
    (unitTargetDefined time lower upper) (unitSourceDefined time lower upper) (unitNominalDefined time lower upper)
    (unitTargetPositive time lower upper) (unitSourcePositive time lower upper) (unitNominalPositive time lower upper)
    orientation orientationSquare (unitOrientation time lower upper) (prepared.chartTangent time)
  rewrite [targetCoefficientOriginal time lower upper]
  apply Purelib.Data.Gaussian.Basic.ext
  · change _ = _ + _
    rewrite [actual]
    exact Fraction.Field.left_distrib _ _ _
  · change (0 : Rational) = 0 + 0
    decide

end Nominal

end Local

/-- The local source constructor retains the complete original additive comparison factory at all inputs.

The equation concerns the entire dependent function, including its original
coefficient proof, programmes and supplied head arguments. Its opaque proof
allows finite banks to retain that complete value without exposing the
constructor body or using function extensionality.
-/
theorem prepared_output_equivalent_of_maps_original :
    @prepared_output_equivalent_of_maps =
      (fun {metric} {map} {expressions} {curve} prepared pullbacks {targetPartials} {targetExpressions}
          {sourcePartials} {sourceExpressions} {targetCurvature} {sourceCurvature} {parameter} {targetDensity}
          {sourceDensity} {targetFactorization} {sourceFactorization} localTargetScaled localSourceScaled
          localChanges orientation orientationSquare _sourceDefined unitMapAdmitted unitMapData unitTargetAdmitted
          unitTargetData unitTargetRetained unitTargetConnections unitTargetDifferentials unitSourceAdmitted
          unitSourceData unitSourceRetained unitSourceConnections unitSourceDifferentials unitParameterMaps
          unitMapFactors unitFrames unitTargetDefined unitSourceDefined unitTargetPositive unitSourcePositive
          unitOrientation targetCoefficient targetCoefficientOriginal source target correction sourceAdmission
          targetAdmission correctionAdmission sourceObservations targetObservations correctionObservations
          sourceOriginal targetOriginal correctionOriginal => by
          apply sourceAdmission.add_output_equivalent_ofOutputs targetAdmission correctionAdmission
            _ (sourceObservations) (targetObservations) (correctionObservations)
            (sourceOriginal) (targetOriginal) (correctionOriginal)
          intro time lower upper
          have actual := forms_pullback_value_of_maps
            (mapData := unitMapData time lower upper) (pullback := pullbacks)
            (targetDifferential := unitTargetDifferentials time lower upper)
            (sourceDifferential := unitSourceDifferentials time lower upper)
            (parameterMap := unitParameterMaps time lower upper)
            (mapFactor := unitMapFactors time lower upper) (frame := unitFrames time lower upper)
            (targetScaled := localTargetScaled) (sourceScaled := localSourceScaled)
            (change := localChanges)
            (targetDefined := unitTargetDefined time lower upper)
            (sourceDefined := unitSourceDefined time lower upper)
            (targetPositive := unitTargetPositive time lower upper)
            (sourcePositive := unitSourcePositive time lower upper)
            (orientation) orientationSquare (unitOrientation time lower upper)
            (prepared.chartTangent time)
          rewrite [targetCoefficientOriginal time lower upper]
          apply Purelib.Data.Gaussian.Basic.ext
          · change _ = _ + _
            rewrite [actual]
            exact Fraction.Field.left_distrib _ _ _
          · change (0 : Rational) = 0 + 0
            decide) := by
  rfl

section RadialCornerSources

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Geometry.Surfaces.Triangulation (Face FaceData)
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration

/-- Genuine ordered columns determine the metric-turn position on their affine segment. -/
private theorem corner_column_position (form : Gram Rational)
    (matrix : Matrix Rational) (left right : Point Rational)
    (first : transform matrix ⟨1, 0⟩ = left)
    (last : transform matrix ⟨0, 1⟩ = right) (time : Rational) :
    form.turn left ⟨(1 - time) * left.x + time * right.x,
      (1 - time) * left.y + time * right.y⟩ =
      (⟨(form.pullback matrix).matrix.a * (1 - time) +
        (form.pullback matrix).matrix.b * time, matrix.determinant * time⟩ :
          Pair Rational form.determinant) := by
  rewrite [← first, ← last]
  apply Pair.ext
  · dsimp only [Gram.turn, Gram.pairing, Gram.pullback, Gram.ofMatrix,
      Matrix.mul, Matrix.transpose, transform]
    rewrite [form.symmetric]
    ring1
  · dsimp only [Gram.turn, Matrix.determinant, transform, Point.Determinant.positionDeterminant]
    ring1

/-- Genuine ordered columns determine the metric-turn derivative of the same affine segment. -/
private theorem corner_column_tangent (form : Gram Rational)
    (matrix : Matrix Rational) (left right : Point Rational)
    (first : transform matrix ⟨1, 0⟩ = left)
    (last : transform matrix ⟨0, 1⟩ = right) :
    form.turn left ⟨right.x - left.x, right.y - left.y⟩ =
      (⟨-(form.pullback matrix).matrix.a + (form.pullback matrix).matrix.b,
        matrix.determinant⟩ : Pair Rational form.determinant) := by
  rewrite [← first, ← last]
  apply Pair.ext
  · dsimp only [Gram.turn, Gram.pairing, Gram.pullback, Gram.ofMatrix,
      Matrix.mul, Matrix.transpose, transform]
    rewrite [form.symmetric]
    ring1
  · dsimp only [Gram.turn, Matrix.determinant, transform, Point.Determinant.positionDeterminant]
    ring1

/-- The supplied right-side preparation retains its genuine radial square position. -/
private theorem radial_right_position
    (prepared : Prepared (Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩) 0 1) (time : Rational) :
    prepared.chartPoint time = (⟨1, time⟩ : Point Rational) := by
  change (⟨((Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩).point time).re,
    ((Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩).point time).im⟩ : Point Rational) = _
  rewrite [Line.segment_point]
  apply Point.ext <;> dsimp only <;> ring1

/-- The supplied right-side derivative retains its genuine original radial square tangent. -/
private theorem radial_right_tangent
    (prepared : Prepared (Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩) 0 1) (time : Rational) :
    prepared.chartTangent time = (⟨0, 1⟩ : Point Rational) := by
  have actual := Line.segment_tangent (⟨1, 0⟩ : Canonical) ⟨1, 1⟩ prepared.differential time
  change (⟨(prepared.differential.tangent time).re,
    (prepared.differential.tangent time).im⟩ : Point Rational) = _
  rewrite [actual]
  rfl

section Face

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {index : Fin faceCount} {data : FaceData}
variable (face : Face owner index data) (position : Fin 3) (matrix : Matrix Rational)
    (first : transform matrix ⟨1, 0⟩ = face.triangle.edgeVectorAt position)
    (last : transform matrix ⟨0, 1⟩ = face.triangle.rightVectorAt position)

include first last

/-- Original metric-corner coordinates read the retained actual corner-column Gram pullback. -/
private theorem radial_corner_position
    (prepared : Prepared (face.cornerCurve position) 0 1) (time : Rational) :
    prepared.position data.form.determinant time =
      (⟨(data.form.pullback matrix).matrix.a * (1 - time) +
        (data.form.pullback matrix).matrix.b * time, matrix.determinant * time⟩ :
          Pair Rational data.form.determinant) := by
  dsimp only [Prepared.position, Face.cornerCurve, Line.metricSegment]
  rewrite [Line.segment_point]
  calc
    _ = data.form.turn (face.triangle.edgeVectorAt position)
        ⟨(1 - time) * (face.triangle.edgeVectorAt position).x +
            time * (face.triangle.rightVectorAt position).x,
          (1 - time) * (face.triangle.edgeVectorAt position).y +
            time * (face.triangle.rightVectorAt position).y⟩ := by
      apply Pair.ext <;> dsimp only [Line.metricPoint, Gram.turn, Gram.pairing,
        Point.Determinant.positionDeterminant] <;> ring1
    _ = _ := corner_column_position data.form matrix _ _ first last time

/-- The retained original corner derivative reads the same two actual corner columns. -/
private theorem radial_corner_tangent
    (prepared : Prepared (face.cornerCurve position) 0 1) (time : Rational) :
    prepared.tangent data.form.determinant time =
      (⟨-(data.form.pullback matrix).matrix.a + (data.form.pullback matrix).matrix.b,
        matrix.determinant⟩ : Pair Rational data.form.determinant) := by
  have actual := Line.segment_tangent
    (face.cornerImageStart position) (face.cornerImageFinish position) prepared.differential time
  change (⟨(prepared.differential.tangent time).re,
    (prepared.differential.tangent time).im⟩ : Pair Rational data.form.determinant) = _
  have projected := congrArg (fun value : Canonical =>
    (⟨value.re, value.im⟩ : Pair Rational data.form.determinant)) actual
  apply projected.trans
  calc
    _ = data.form.turn (face.triangle.edgeVectorAt position)
        ⟨(face.triangle.rightVectorAt position).x - (face.triangle.edgeVectorAt position).x,
          (face.triangle.rightVectorAt position).y - (face.triangle.edgeVectorAt position).y⟩ := by
      apply Pair.ext <;>
        simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;>
        dsimp only [Face.cornerImageStart, Face.cornerImageFinish,
        Line.metricPoint, Gram.turn, Gram.pairing, Point.Determinant.positionDeterminant] <;> ring1
    _ = _ := corner_column_tangent data.form matrix _ _ first last

end Face

section RadialCorner

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {index : Fin faceCount} {data : FaceData}
variable (face : Face owner index data) (position : Fin 3) (matrix : Matrix Rational)
    (first : transform matrix ⟨1, 0⟩ = face.triangle.edgeVectorAt position)
    (last : transform matrix ⟨0, 1⟩ = face.triangle.rightVectorAt position)
variable {metric : Field} {metricPartials : Field.Expressions metric}
    {connection : Connection.Expressions metric metricPartials} {curvature : Curvature.Expressions connection}
    {density : RationalFunction 2}
    {factorization : Field.DeterminantFactor.Factorization metric data.form.determinant density}
    {scaled : Scaled curvature factorization}
    {expressions : RationalMap.Expressions Triangles.Radial.map}
    {pullback : Field.Pullback metric expressions}
variable (change : FrameChange scaled pullback)
    (sourcePrepared : Prepared (Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩) 0 1)
    (trace : Trace change sourcePrepared)
    (cornerPrepared : Prepared (face.cornerCurve position) 0 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (targetDefined : metric.Defined (Triangles.Radial.map.eval ⟨1, time⟩))
    (composed : pullback.composed.coefficientMatrix ⟨1, time⟩ = (data.form.pullback matrix).matrix)
    (composedFirst : pullback.composed.derivative ⟨1, time⟩ 1 = (⟨0, 0, 0, 0⟩ : Matrix Rational))
    (densityDefined : change.density.Defined (Point.environment (⟨1, time⟩ : Point Rational)))
    (volume : change.density.eval (Point.environment (⟨1, time⟩ : Point Rational)) = matrix.determinant)
    (volumeFirst : (change.density.derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) = 0)

include targetDefined composed volume in
/-- Original composed Gram and radial Jacobian caches determine the same coordinate pair. -/
private theorem radial_frame_coordinates : change.coordinates.eval ⟨1, time⟩ =
    (⟨(data.form.pullback matrix).matrix.a * (1 - time) + (data.form.pullback matrix).matrix.b * time,
      matrix.determinant * time⟩ : Point Rational) := by
  have actual := change.coordinates_eval_of_domains (Triangles.Radial.defined ⟨1, time⟩) targetDefined
  rewrite [composed, Triangles.Radial.jacobian, volume] at actual
  exact actual

include targetDefined composed composedFirst densityDefined volume volumeFirst in
/-- Original formal Gram and density variations determine the same vertical coordinate derivative. -/
private theorem radial_frame_first :
    (⟨((change.partials.first.get 1).get 0).eval (Point.environment (⟨1, time⟩ : Point Rational)),
      ((change.partials.first.get 1).get 1).eval (Point.environment (⟨1, time⟩ : Point Rational))⟩ : Point Rational) =
        ⟨-(data.form.pullback matrix).matrix.a + (data.form.pullback matrix).matrix.b,
          matrix.determinant⟩ := by
  have actual := change.coordinates_first_eval_of_domains (Triangles.Radial.defined ⟨1, time⟩)
    targetDefined densityDefined 1
  rewrite [composed, composedFirst, Triangles.Radial.jacobian, Triangles.Radial.jacobianDerivative,
    volumeFirst, volume] at actual
  simp only [-eq_self, -iff_self, ite_eq_right (show ¬ (1 : Fin 2) = 0 by decide)] at actual
  apply actual.trans
  apply Point.ext <;> dsimp only <;> ring1

include first last targetDefined composed densityDefined volume in
/-- The supplied original trace and original corner preparation have the same actual position. -/
private theorem radial_frame_corner_position : trace.outputPrepared.position data.form.determinant time =
    cornerPrepared.position data.form.determinant time := by
  have point := radial_right_position sourcePrepared time
  have coordinates := change.coordinates_defined_of_domains (Triangles.Radial.defined ⟨1, time⟩)
    targetDefined densityDefined
  have original := trace.position time (Line.segment_defined _ _ time) (point.symm ▸ coordinates)
  rewrite [point] at original
  have reading := radial_frame_coordinates matrix change time targetDefined composed volume
  have pair :
      (⟨(change.coordinates.eval ⟨1, time⟩).x, (change.coordinates.eval ⟨1, time⟩).y⟩ :
        Pair Rational data.form.determinant) =
      ⟨(data.form.pullback matrix).matrix.a * (1 - time) + (data.form.pullback matrix).matrix.b * time,
        matrix.determinant * time⟩ := Pair.ext (congrArg Point.x reading) (congrArg Point.y reading)
  exact original.trans (pair.trans (radial_corner_position face position matrix first last cornerPrepared time).symm)

include first last targetDefined composed composedFirst densityDefined volume volumeFirst in
/-- The supplied original trace and original corner derivative have the same actual tangent. -/
private theorem radial_frame_corner_tangent : trace.outputPrepared.tangent data.form.determinant time =
    cornerPrepared.tangent data.form.determinant time := by
  have point := radial_right_position sourcePrepared time
  have coordinates := change.coordinates_defined_of_domains (Triangles.Radial.defined ⟨1, time⟩)
    targetDefined densityDefined
  have original := trace.tangent time (Line.segment_defined _ _ time) (point.symm ▸ coordinates)
  have projected := congrArg (fun value : Canonical =>
    (⟨value.re, value.im⟩ : Pair Rational data.form.determinant)) original
  change trace.outputPrepared.tangent data.form.determinant time = _ at projected
  rewrite [point, radial_right_tangent] at projected
  have reading := radial_frame_first matrix change time targetDefined composed composedFirst
    densityDefined volume volumeFirst
  have firstValue := congrArg Point.x reading
  have lastValue := congrArg Point.y reading
  change ((change.partials.first.get 1).get 0).eval (Point.environment (⟨1, time⟩ : Point Rational)) =
    -(data.form.pullback matrix).matrix.a + (data.form.pullback matrix).matrix.b at firstValue
  change ((change.partials.first.get 1).get 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) =
    matrix.determinant at lastValue
  have velocity :
      (⟨(change.coordinateTangent ⟨1, time⟩ ⟨0, 1⟩).x,
        (change.coordinateTangent ⟨1, time⟩ ⟨0, 1⟩).y⟩ : Pair Rational data.form.determinant) =
        ⟨-(data.form.pullback matrix).matrix.a + (data.form.pullback matrix).matrix.b,
          matrix.determinant⟩ := by
    dsimp only [FrameChange.coordinateTangent]
    rewrite [firstValue, lastValue]
    apply Pair.ext <;> ring1
  exact projected.trans (velocity.trans
    (radial_corner_tangent face position matrix first last cornerPrepared time).symm)

include first last targetDefined composed composedFirst densityDefined volume volumeFirst lower upper trace in
/-- Genuine radial map and first-jet geometry derive the original coordinate-form corner coefficient.

The original trace, metric face, actual corner columns and both supplied
preparations remain unchanged. Positive original segment bounds exclude
the coordinate norm. No source-metric inverse, coefficient identity,
scanner count or source-output equation is assumed.
-/
private theorem corner_coefficient_of_radial_maps_proof :
    (⟨change.alongCurve sourcePrepared time, 0⟩ : Canonical) =
      cornerPrepared.turningCoefficient data.form.determinant time := by
  have point := radial_right_position sourcePrepared time
  have coordinates := change.coordinates_defined_of_domains (Triangles.Radial.defined ⟨1, time⟩)
    targetDefined densityDefined
  have positionReading := radial_frame_corner_position face position matrix first last change sourcePrepared trace
    cornerPrepared time targetDefined composed densityDefined volume
  have tangentReading := radial_frame_corner_tangent face position matrix first last change sourcePrepared trace
    cornerPrepared time targetDefined composed composedFirst densityDefined volume volumeFirst
  have normPositive := (face.corner_norm_floor_pos position).trans_le
    (face.corner_norm_bounds position cornerPrepared time ⟨lower, upper⟩).1
  have normReading : change.norm.eval (Point.environment (⟨1, time⟩ : Point Rational)) =
      (cornerPrepared.position data.form.determinant time).norm := by
    rewrite [change.norm_value_of_coordinates coordinates]
    have reading := radial_frame_coordinates matrix change time targetDefined composed volume
    rewrite [reading, radial_corner_position face position matrix first last cornerPrepared time]
    rfl
  have excluded := normReading.trans_ne normPositive.ne'
  have actual := trace.eta_of_coordinates time (Line.segment_defined _ _ time)
    (point.symm ▸ coordinates) (point.symm ▸ excluded)
  rewrite [positionReading, tangentReading] at actual
  rewrite [cornerPrepared.turningCoefficient_unit]
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) actual

end RadialCorner

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {index : Fin faceCount} {data : FaceData}
variable {metric : Field} {metricPartials : Field.Expressions metric}
    {connection : Connection.Expressions metric metricPartials} {curvature : Curvature.Expressions connection}
    {density : RationalFunction 2}

/-- Actual radial map geometry identifies the same corner coefficient with its explicit original parameter witness.

The source change keeps its retained parameter and all original metric,
map and formal derivative caches. The scalar equality records the genuine
same-unit identification with the original face; equality elimination is
proof-only. Original positive segment bounds derive norm exclusion, with
no source-metric inverse or assumed coefficient/output/count relation.
-/
theorem corner_coefficient_of_radial_maps
    (face : Face owner index data) (position : Fin 3) (matrix : Matrix Rational)
    (first : transform matrix ⟨1, 0⟩ = face.triangle.edgeVectorAt position)
    (last : transform matrix ⟨0, 1⟩ = face.triangle.rightVectorAt position)
    {parameter : Rational} (parameterOriginal : parameter = data.form.determinant)
    {parameterFactorization : Field.DeterminantFactor.Factorization metric parameter density}
    {parameterScaled : Scaled curvature parameterFactorization}
    {expressions : RationalMap.Expressions Triangles.Radial.map}
    {pullback : Field.Pullback metric expressions}
    (localChange : FrameChange parameterScaled pullback)
    (sourcePrepared : Prepared (Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩) 0 1)
    (trace : Trace localChange sourcePrepared)
    (cornerPrepared : Prepared (face.cornerCurve position) 0 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (targetDefined : metric.Defined (Triangles.Radial.map.eval ⟨1, time⟩))
    (composed : pullback.composed.coefficientMatrix ⟨1, time⟩ = (data.form.pullback matrix).matrix)
    (composedFirst : pullback.composed.derivative ⟨1, time⟩ 1 = (⟨0, 0, 0, 0⟩ : Matrix Rational))
    (densityDefined : localChange.density.Defined (Point.environment (⟨1, time⟩ : Point Rational)))
    (volume : localChange.density.eval (Point.environment (⟨1, time⟩ : Point Rational)) = matrix.determinant)
    (volumeFirst : (localChange.density.derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) = 0) :
    (⟨localChange.alongCurve sourcePrepared time, 0⟩ : Canonical) =
      cornerPrepared.turningCoefficient data.form.determinant time := by
  cases parameterOriginal
  exact corner_coefficient_of_radial_maps_proof face position matrix first last localChange sourcePrepared trace
    cornerPrepared time lower upper targetDefined composed composedFirst densityDefined volume volumeFirst

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {index : Fin faceCount} {data : FaceData}
variable {metric : Field} {metricPartials : Field.Expressions metric}
    {connection : Connection.Expressions metric metricPartials} {curvature : Curvature.Expressions connection}
    {density : RationalFunction 2} {parameter : Rational}
    {factorization : Field.DeterminantFactor.Factorization metric parameter density}
    {scaled : Scaled curvature factorization}
    {expressions : RationalMap.Expressions Triangles.Radial.map}
    {pullback : Field.Pullback metric expressions}

/-- Genuine radial frame geometry derives the retained source head's original corner endpoint residual.

The original coordinate-form programme, head and geometric observation
remain supplied caches. Actual corner columns and the radial formal map
and first-jet banks derive its coefficient admission internally. Existing
exhaustive cell and canonical endpoint controllers then compare the same
head with both endpoint residuals in the original period. The independent
corner scan derives its cut count; no coefficient, output, count, winding
or Euler relation is supplied.
-/
def corner_output_equivalent_of_radial_maps
    (face : Face owner index data) (position : Fin 3) (matrix : Matrix Rational)
    (first : transform matrix ⟨1, 0⟩ = face.triangle.edgeVectorAt position)
    (last : transform matrix ⟨0, 1⟩ = face.triangle.rightVectorAt position)
    (parameterOriginal : parameter = data.form.determinant)
    (change : FrameChange scaled pullback)
    (sourcePrepared : Prepared (Line.segment (⟨1, 0⟩ : Canonical) ⟨1, 1⟩) 0 1)
    (trace : Trace change sourcePrepared)
    (whole : Prepared (face.cornerCurve position) 0 1)
    (scan : Path.Winding.Comparison whole.edge data.form.determinant)
    (targetDefined : ∀ time, 0 ≤ time → time ≤ 1 →
      metric.Defined (Triangles.Radial.map.eval ⟨1, time⟩))
    (composed : ∀ time, 0 ≤ time → time ≤ 1 →
      pullback.composed.coefficientMatrix ⟨1, time⟩ = (data.form.pullback matrix).matrix)
    (composedFirst : ∀ time, 0 ≤ time → time ≤ 1 →
      pullback.composed.derivative ⟨1, time⟩ 1 = (⟨0, 0, 0, 0⟩ : Matrix Rational))
    (densityDefined : ∀ time, 0 ≤ time → time ≤ 1 →
      change.density.Defined (Point.environment (⟨1, time⟩ : Point Rational)))
    (volume : ∀ time, 0 ≤ time → time ≤ 1 →
      change.density.eval (Point.environment (⟨1, time⟩ : Point Rational)) = matrix.determinant)
    (volumeFirst : ∀ time, 0 ≤ time → time ≤ 1 →
      (change.density.derivative 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) = 0)
    (source : RefinementProgram)
    (admitted : source.Admits (fun time => (⟨change.alongCurve sourcePrepared time, 0⟩ : Canonical)))
    {actual : face.CornerPartition position} (cells : face.CornerCellPrograms position actual)
    {canonical : Diamond.Source data.form.determinant} {originalWord : List RefinementProgram}
    {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
    {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
    {denominator : Division.Prepared comparison.first}
    (periodProgram : CertifiedProgram.Program Diamond.Source.periodOperations)
    (periodOriginal : periodProgram = canonical.periodProgram)
    (initial : canonical.TurnObservation (Lifted.zero canonical.positive) comparison outputs period denominator)
    (terminal : canonical.TurnObservation (face.cornerTurn position) comparison outputs period denominator)
    (word : List RefinementProgram)
    (wordOriginal : word = List.ofFn (face.cornerCellProgram position cells))
    (sourceOutput cellOutput : CoherentNamed) (sourceOriginal : sourceOutput = source.output)
    (cellOriginal : cellOutput = RefinementProgram.outputSum word)
    (sourceGeometric cellGeometric : GeometricApproximation)
    (sourceGeometricOriginal : sourceGeometric = source.geometric)
    (cellGeometricOriginal : cellGeometric = RefinementProgram.geometricSum word) :
    NamedEquivalent sourceOutput.name
      (CoherentNamed.add (Coherent.Additive.subtractName terminal.endpoint.1 initial.endpoint.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) period.1)).name := by
  have cornerAdmission : source.Admits (whole.turningCoefficient data.form.determinant) :=
    admitted.congr fun time lower upper =>
      corner_coefficient_of_radial_maps face position matrix first last parameterOriginal change
        sourcePrepared trace whole time lower upper (targetDefined time lower upper) (composed time lower upper)
        (composedFirst time lower upper) (densityDefined time lower upper) (volume time lower upper)
        (volumeFirst time lower upper)
  let before := face.cornerPartitionOutput position cells whole source cornerAdmission word wordOriginal
    sourceOutput cellOutput sourceOriginal cellOriginal sourceGeometric cellGeometric
    sourceGeometricOriginal cellGeometricOriginal
  let after := face.cornerRadialOutput position cells periodProgram periodOriginal initial terminal whole scan
    word wordOriginal cellOutput cellOriginal cellGeometric cellGeometricOriginal
  exact before.trans after

end RadialCornerSources

section MapAdmission

open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate.RationalFunction

/-- Original chart and parameter identities transport a supplied signed coefficient admission to the source curve.

Both preparations, all composition and first-derivative caches, the target
form and its retained composition remain operands. Whole-unit denominator
and form domains justify the actual point and signed tangent readbacks.
The same programme, singleton models and allowances admit the resulting
source-chart contraction; the parameter speed may be negative or zero.
-/
theorem admitted_of_map_identities
    {source target : RationalCurve} {sourceStart sourceStop targetStart targetStop : Rational}
    (sourcePrepared : RationalCurve.Turning.Prepared source sourceStart sourceStop)
    (targetPrepared : RationalCurve.Turning.Prepared target targetStart targetStop)
    (chart parameter sourceMap targetMap imageMap parameterizedMap : RationalMap)
    (sourceOriginal : sourceMap = sourcePrepared.rationalMap 0)
    (targetOriginal : targetMap = targetPrepared.rationalMap 0)
    (imageSource : Composition.Source (Point.environment sourceMap))
    (parameterSource : Composition.Source (Point.environment parameter))
    (imageOriginal : ∀ component, Composition.Realization (Point.environment chart component)
      imageSource (Point.environment imageMap component))
    (parameterizedOriginal : ∀ component, Composition.Realization (Point.environment targetMap component)
      parameterSource (Point.environment parameterizedMap component))
    (sourcePartials : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations sourceMap sourcePartials)
    (targetPartials : RationalMap.FirstDerivatives)
    (targetEquations : RationalMap.FirstDerivatives.Equations targetMap targetPartials)
    (chartExpressions : RationalMap.Expressions chart)
    (parameterPartials : RationalMap.FirstDerivatives)
    (parameterEquations : RationalMap.FirstDerivatives.Equations parameter parameterPartials)
    (imagePartials : RationalMap.FirstDerivatives)
    (imageEquations : RationalMap.FirstDerivatives.Equations imageMap imagePartials)
    (parameterizedPartials : RationalMap.FirstDerivatives)
    (parameterizedEquations : RationalMap.FirstDerivatives.Equations parameterizedMap parameterizedPartials)
    (identities : ∀ component, (Point.environment imageMap component).Identity
      (Point.environment parameterizedMap component))
    (forms composed : VectorData (RationalFunction 2) 2)
    (composedOriginal : RationalMap.ComposedForm chart forms composed)
    (mappedTime speed : Rational → Rational)
    (sourceDefined : ∀ time, 0 ≤ time → time ≤ 1 → source.denominatorAt time ≠ 0)
    (targetDefined : ∀ time, 0 ≤ time → time ≤ 1 → target.denominatorAt (mappedTime time) ≠ 0)
    (chartDefined : ∀ time, 0 ≤ time → time ≤ 1 → chart.Defined (sourcePrepared.chartPoint time))
    (parameterDefined : ∀ time, 0 ≤ time → time ≤ 1 → parameter.Defined (⟨time, 0⟩ : Point Rational))
    (parameterValue : ∀ time, 0 ≤ time → time ≤ 1 →
      (parameter.eval (⟨time, 0⟩ : Point Rational)).x = mappedTime time)
    (parameterJet : ∀ time, 0 ≤ time → time ≤ 1 → ((parameterPartials.get 0).get 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) = speed time)
    (formDefined : ∀ time, 0 ≤ time → time ≤ 1 → ∀ component,
      (forms.get component).Defined (Point.environment (chart.eval (sourcePrepared.chartPoint time))))
    (program : RefinementProgram)
    (admitted : program.Admits (fun time =>
      RationalForm.coefficient forms target targetPrepared.differential (mappedTime time) *
        (⟨speed time, 0⟩ : Canonical))) :
    program.Admits (fun time =>
      (⟨RationalForm.value (RationalMap.pullbackForm chartExpressions composed)
        (sourcePrepared.chartPoint time) (sourcePrepared.chartTangent time), 0⟩ : Canonical)) := by
  apply admitted.congr
  intro time lower upper
  have geometry := sourcePrepared.point_tangent_of_map_identities targetPrepared
    chart parameter sourceMap targetMap imageMap parameterizedMap sourceOriginal targetOriginal
    imageSource parameterSource imageOriginal parameterizedOriginal sourcePartials sourceEquations
    targetPartials targetEquations chartExpressions parameterPartials parameterEquations
    imagePartials imageEquations parameterizedPartials parameterizedEquations identities
    time (mappedTime time) (speed time) (sourceDefined time lower upper) (targetDefined time lower upper)
    (chartDefined time lower upper) (parameterDefined time lower upper)
    (parameterValue time lower upper) (parameterJet time lower upper)
  exact (RationalMap.pullbackForm_curveCoefficient_scaled chartExpressions composedOriginal
    targetPrepared.differential (mappedTime time) (speed time)
    (sourcePrepared.chartPoint time) (sourcePrepared.chartTangent time)
    (chartDefined time lower upper) (formDefined time lower upper) geometry.1 geometry.2).symm

end MapAdmission

end Source

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)

variable {metric : Field} {map : RationalMap} {mapExpressions : RationalMap.Expressions map}
variable {targetPartials : Field.Expressions metric} {targetExpressions : Expressions metric targetPartials}

/-- Actual unit-domain chart geometry admits the same retained sum programme as the source connection.

The metric and connection caches are supplied only where the original
curve parameter is admitted. Genuine source and target point/first-jet
readbacks derive the signed form addition. The original programmes,
singleton cells, sum models and exact source factory equation remain
unchanged; no output observation or comparison controller is constructed.
Curve velocities may vanish and the physical traversal may descend.
-/
theorem admitted_of_prepared_sum
    {pullback : Field.Pullback metric mapExpressions}
    {sourcePartials : Field.Expressions pullback.source}
    {sourceExpressions : Expressions pullback.source sourcePartials}
    {targetCurvature : Curvature.Expressions targetExpressions}
    {sourceCurvature : Curvature.Expressions sourceExpressions}
    {parameter : Rational} {targetDensity sourceDensity : RationalFunction 2}
    {targetFactor : Field.DeterminantFactor metric parameter targetDensity}
    {sourceFactor : Field.DeterminantFactor pullback.source parameter sourceDensity}
    (targetScaled : Scaled targetCurvature targetFactor.factorization)
    (sourceScaled : Scaled sourceCurvature sourceFactor.factorization)
    (change : FrameChange targetScaled pullback)
    {curve targetCurve : RationalCurve} {start stop : Rational}
    (prepared : Prepared curve start stop) (targetDifferential : targetCurve.Differential)
    (_curveDefined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (mapDomains : ∀ time : Rational, 0 ≤ time → time ≤ 1 → mapExpressions.Admitted (prepared.chartPoint time))
    (mapData : ∀ time lower upper, RationalMap.Differential mapExpressions _ (mapDomains time lower upper))
    (targetDomains : ∀ time lower upper, metric.Admitted (mapData time lower upper).image)
    (sourceDomains : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      pullback.source.Admitted (prepared.chartPoint time))
    (targets : ∀ time lower upper,
      Connection.Values targetExpressions _ (targetDomains time lower upper))
    (sources : ∀ time lower upper,
      Connection.Values sourceExpressions _ (sourceDomains time lower upper))
    (frames : ∀ time lower upper, Gram.Frame (targets time lower upper).data.form
      (targetFactor.parameterMap (targets time lower upper).data) (⟨1, 0⟩ : Point Rational))
    (orientation : Rational) (orientationSquare : orientation * orientation = 1)
    (orientationPositive : ∀ time lower upper, 0 < orientation * (mapData time lower upper).factor)
    (targetPoint : ∀ time lower upper, (mapData time lower upper).image =
      (⟨(targetCurve.point time).re, (targetCurve.point time).im⟩ : Point Rational))
    (targetVelocity : ∀ time lower upper,
      transform (mapData time lower upper).jacobian (prepared.chartTangent time) =
        (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational))
    (target correction source : RefinementProgram)
    (targetAdmission : target.Admits (fun time =>
      (⟨orientation, 0⟩ : Canonical) * RationalForm.coefficient targetScaled.forms targetCurve targetDifferential time))
    (correctionAdmission : correction.Admits (fun time =>
      (⟨orientation, 0⟩ : Canonical) * (⟨change.alongCurve prepared time, 0⟩ : Canonical)))
    (targetCells correctionCells : Nat → CellModel)
    (targetOriginal : ∀ stage, (target.model stage).cells = [targetCells stage])
    (correctionOriginal : ∀ stage, (correction.model stage).cells = [correctionCells stage])
    (models : RefinementProgram.SumModels target correction)
    (modelsOriginal : models = RefinementProgram.SumModels.ofCells target correction targetCells correctionCells
      targetOriginal correctionOriginal)
    (sourceOriginal : source = RefinementProgram.add target correction models) :
    source.Admits (RationalForm.coefficient sourceScaled.forms curve prepared.differential) := by
  rewrite [sourceOriginal, modelsOriginal]
  apply (targetAdmission.add correctionAdmission targetCells correctionCells targetOriginal correctionOriginal).congr
  intro time lower upper
  have actual := forms_pullback_value (sourceFactor := sourceFactor) (mapData time lower upper) pullback
    (targets time lower upper).differential (sources time lower upper).differential
    (frames time lower upper) targetScaled sourceScaled change orientation orientationSquare
    (orientationPositive time lower upper) (prepared.chartTangent time)
  rewrite [targetPoint time lower upper, targetVelocity time lower upper] at actual
  apply Canonical.ext
  · simp only [-eq_self, -iff_self, Basic.add_re, Basic.mul_re, RationalForm.coefficient]
    calc
      _ = orientation * (RationalForm.value targetScaled.forms
        (⟨(targetCurve.point time).re, (targetCurve.point time).im⟩ : Point Rational)
        (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational) +
          RationalForm.value change.forms (prepared.chartPoint time) (prepared.chartTangent time)) := by
        dsimp only [FrameChange.alongCurve, FrameChange.along, RationalForm.value,
          Prepared.chartPoint, Prepared.chartTangent]
        ring1
      _ = _ := actual.symm
  · simp only [-eq_self, -iff_self, Basic.add_im, Basic.mul_im, RationalForm.coefficient]
    ring1

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

section CurveSeam

variable (forms : VectorData (RationalFunction 2) 2) {first last : RationalCurve}
  (firstDifferential : first.Differential) (lastDifferential : last.Differential)
  (source target : RefinementProgram)
  (sourceAdmitted : source.Admits (RationalForm.coefficient forms first firstDifferential))
  (targetAdmitted : target.Admits (RationalForm.coefficient forms last lastDifferential))
  (map tangent : Rational → Rational)
  (initial : map 0 = 1) (terminal : map 1 = 0)
  (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1)
  (firstDefined : ∀ time, 0 ≤ time → time ≤ 1 → first.denominatorAt (map time) ≠ 0)
  (lastDefined : ∀ time, 0 ≤ time → time ≤ 1 → last.denominatorAt time ≠ 0)
  (formsDefined : ∀ time, 0 ≤ time → time ≤ 1 → ∀ component,
    (forms.get component).Defined
      (Point.environment (⟨(first.point (map time)).re, (first.point (map time)).im⟩ : Point Rational)))
  (point : ∀ time, 0 ≤ time → time ≤ 1 → last.point time = first.point (map time))
  (velocity : ∀ time, 0 ≤ time → time ≤ 1 →
    lastDifferential.tangent time = firstDifferential.tangent (map time) * (⟨tangent time, 0⟩ : Canonical))
  (tangentBound displacementBound remainderBound : Rational)
  (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
  (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
  (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
  (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
  (sourceObservation : source.Observation) (targetObservation : target.Observation)

/-- Genuine point and signed-jet correspondence cancels two original observed physical sources.

Both admitted curves, their independent Differentials and complete saved
observations retain their original owners. The descending parameter's
true endpoints, domains and finite displacement/remainder bounds feed
the existing polynomial-primitive comparison. The scalar coefficient
chain is derived from the actual point and velocity equations; no source
balance, zero frame correction or output equality is supplied.
-/
def reparameterized_output_zero
    (_firstDefined : ∀ time, 0 ≤ time → time ≤ 1 → first.denominatorAt (map time) ≠ 0)
    (_lastDefined : ∀ time, 0 ≤ time → time ≤ 1 → last.denominatorAt time ≠ 0)
    (_formsDefined : ∀ time, 0 ≤ time → time ≤ 1 → ∀ component,
      (forms.get component).Defined
        (Point.environment (⟨(first.point (map time)).re, (first.point (map time)).im⟩ : Point Rational))) :
    Equivalence.NamedEquivalent (CoherentNamed.add sourceObservation.output targetObservation.output).name
      (CoherentNamed.Coherence.exact 0).name :=
  sourceAdmitted.reversed_reparameterization_output_zero_ofObservations targetAdmitted map tangent
    initial terminal inside tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder (fun time lower upper =>
      RationalForm.coefficient_of_point_scaled_tangent forms firstDifferential lastDifferential
        (map time) time (tangent time) (point time lower upper) (velocity time lower upper))
    sourceObservation targetObservation

/-- The complete seam constructor retains the same two observations and original nonlinear comparison engine. -/
theorem reparameterized_output_zero_original :
    reparameterized_output_zero (forms := forms) (firstDifferential := firstDifferential)
      (lastDifferential := lastDifferential) (source := source) (target := target)
      (sourceAdmitted := sourceAdmitted) (targetAdmitted := targetAdmitted)
      (map := map) (tangent := tangent) (initial := initial) (terminal := terminal) (inside := inside)
      (_firstDefined := firstDefined) (_lastDefined := lastDefined) (_formsDefined := formsDefined)
      (point := point) (velocity := velocity) (tangentBound := tangentBound)
      (displacementBound := displacementBound) (remainderBound := remainderBound)
      (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
      (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
      (sourceObservation := sourceObservation) (targetObservation := targetObservation) =
    sourceAdmitted.reversed_reparameterization_output_zero_ofObservations targetAdmitted map tangent
      initial terminal inside tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
      tangent_le displacement remainder (fun time lower upper =>
        RationalForm.coefficient_of_point_scaled_tangent forms firstDifferential lastDifferential
          (map time) time (tangent time) (point time lower upper) (velocity time lower upper))
      sourceObservation targetObservation := by rfl

end CurveSeam

section TransportPhase

open Purelib.Data.Gaussian

open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Cancel the two original common-clock observations in a retained chart-frame addition.

The raw chart sources, pulled source and phase remain the supplied saved
heads. The chart addition and descending common-clock cancellation derive
the phase reading with the original sign and common comparison.
-/
def paired_phase_ofAddition (backward target pulled phase : CoherentNamed)
    (added : Equivalence.NamedEquivalent target.name (CoherentNamed.add pulled phase).name)
    (cancelled : Equivalence.NamedEquivalent (CoherentNamed.add backward pulled).name
      (CoherentNamed.Coherence.exact 0).name) :
    Equivalence.NamedEquivalent (CoherentNamed.add backward target).name phase.name :=
  let zero := CoherentNamed.Coherence.exact 0
  (Congruence.coherentAdd_respects backward backward target
    (CoherentNamed.add pulled phase) (Equivalence.NamedEquivalent.refl _) added).trans
    ((Arithmetic.Add.coherentAdd_assoc backward pulled phase).symm.trans
      ((Congruence.coherentAdd_respects (CoherentNamed.add backward pulled) zero phase phase
        cancelled (Equivalence.NamedEquivalent.refl _)).trans (Arithmetic.Add.coherentAdd_zero_left phase)))

/-- Compare the two original seam corrections with their admitted transition phase.

Both paid corrections and the phase observation retain their own programs.
The descending clock transports the right observation with its original
signed tangent and finite payment. The four contracted frame laws in
common determinant units identify the remaining coefficient with the
signed native and physical transitions.
-/
def sewn_corrections_ofObservations
    (leftSign rightSign nativeSign physicalSign : Rational)
    (nativeLeft nativeRight physicalLeft physicalRight : Rational → Rational)
    (leftGauge rightGauge nativeGauge physicalGauge : Rational → Rational)
    (orientation : leftSign * physicalSign = nativeSign * rightSign)
    (leftLaw : ∀ time, 0 ≤ time → time ≤ 1 →
      nativeLeft time = leftSign * (physicalLeft time + leftGauge time))
    (rightLaw : ∀ time, 0 ≤ time → time ≤ 1 →
      nativeRight time = rightSign * (physicalRight time + rightGauge time))
    (nativeLaw : ∀ time, 0 ≤ time → time ≤ 1 →
      nativeLeft time = nativeSign * (nativeRight time + nativeGauge time))
    (physicalLaw : ∀ time, 0 ≤ time → time ≤ 1 →
      physicalLeft time = physicalSign * (physicalRight time + physicalGauge time))
    {left right pulled phase : RefinementProgram} {rightCoefficient : Rational → Canonical}
    (leftAdmission : left.Admits (fun time => ⟨-leftSign * leftGauge time, 0⟩))
    (rightAdmission : right.Admits rightCoefficient)
    (pulledAdmission : pulled.Admits (fun time => ⟨-nativeSign * rightSign * rightGauge time, 0⟩))
    (phaseAdmission : phase.Admits (fun time =>
      ⟨leftSign * physicalSign * physicalGauge time - nativeSign * nativeGauge time, 0⟩))
    (clock speed : Rational → Rational)
    (initial : clock 0 = 1) (terminal : clock 1 = 0)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ clock time ∧ clock time ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → speed time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (clock x - clock y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (clock x - clock y - speed y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
    (clockJet : ∀ time, 0 ≤ time → time ≤ 1 →
      (⟨-nativeSign * rightSign * rightGauge time, 0⟩ : Canonical) =
        rightCoefficient (clock time) * (⟨speed time, 0⟩ : Canonical))
    (leftObserved : left.Observation) (rightObserved : right.Observation)
    (pulledObserved : pulled.Observation) (phaseObserved : phase.Observation) :
    Equivalence.NamedEquivalent (CoherentNamed.add leftObserved.output rightObserved.output).name
      phaseObserved.output.name := by
  let cancel := rightAdmission.reversed_reparameterization_output_zero_ofObservations pulledAdmission
    clock speed initial terminal inside tangentBound displacementBound remainderBound tangentNonnegative
    remainderNonnegative tangent_le displacement remainder clockJet rightObserved pulledObserved
  have coefficients (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (⟨-leftSign * leftGauge time, 0⟩ : Canonical) =
        ⟨-nativeSign * rightSign * rightGauge time, 0⟩ +
          ⟨leftSign * physicalSign * physicalGauge time - nativeSign * nativeGauge time, 0⟩ := by
    have actual := sewn_correction_value leftSign rightSign nativeSign physicalSign
      (nativeLeft time) (nativeRight time) (physicalLeft time) (physicalRight time)
      (leftGauge time) (rightGauge time) (nativeGauge time) (physicalGauge time) orientation
      (leftLaw time lower upper) (rightLaw time lower upper) (nativeLaw time lower upper)
      (physicalLaw time lower upper)
    apply Basic.ext
    · change _ = -nativeSign * rightSign * rightGauge time + _
      rewrite [← actual]
      ring1
    · change (0 : Rational) = 0 + 0
      decide
  let addition := leftAdmission.add_output_equivalent_ofOutputs pulledAdmission phaseAdmission coefficients
    leftObserved.output pulledObserved.output phaseObserved.output leftObserved.output_original
    pulledObserved.output_original phaseObserved.output_original
  exact (Arithmetic.Add.coherentAdd_comm leftObserved.output rightObserved.output).trans
    (paired_phase_ofAddition rightObserved.output leftObserved.output pulledObserved.output
      phaseObserved.output addition cancel)

/-- Read a genuine paired chart transition from the original field observations and its admitted phase.

The backward native field uses its own clock and the target field uses the
phase clock. The original exchanged endpoints, signed clock jet and finite
reparameterization payments cancel the backward and pulled observations.
Actual product jets then identify the remaining charge with the supplied
phase observation. Every original programme and observation is retained.
-/
def paired_transport_phase_ofObservations {parameter : Rational}
    {backwardCurve pulledCurve targetCurve phaseCurve : RationalCurve}
    (backward : Prepared backwardCurve 0 1) (pulled : Prepared pulledCurve 0 1)
    (target : Prepared targetCurve 0 1) (phase : Prepared phaseCurve 0 1)
    (positive : 0 < parameter)
    (clock speed clockClearing clockClearingRate productClearing productClearingRate : Rational → Rational)
    (initial : clock 0 = 1) (terminal : clock 1 = 0)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ clock time ∧ clock time ≤ 1)
    (clockNonzero : ∀ time, 0 ≤ time → time ≤ 1 → clockClearing time ≠ 0)
    (backwardNonzero : ∀ time, 0 ≤ time → time ≤ 1 → backward.position parameter (clock time) ≠ 0)
    (pulledPosition : ∀ time, 0 ≤ time → time ≤ 1 → pulled.position parameter time =
      Pair.scale (clockClearing time) (backward.position parameter (clock time)))
    (pulledTangent : ∀ time, 0 ≤ time → time ≤ 1 → pulled.tangent parameter time =
      Pair.scale (clockClearing time) (Pair.scale (speed time) (backward.tangent parameter (clock time))) +
      Pair.scale (clockClearingRate time) (backward.position parameter (clock time)))
    (productNonzero : ∀ time, 0 ≤ time → time ≤ 1 → productClearing time ≠ 0)
    (phaseNonzero : ∀ time, 0 ≤ time → time ≤ 1 → phase.position parameter time ≠ 0)
    (pulledNonzero : ∀ time, 0 ≤ time → time ≤ 1 → pulled.position parameter time ≠ 0)
    (targetPosition : ∀ time, 0 ≤ time → time ≤ 1 → target.position parameter time =
      Pair.scale (productClearing time) (phase.position parameter time * pulled.position parameter time))
    (targetTangent : ∀ time, 0 ≤ time → time ≤ 1 → target.tangent parameter time =
      Pair.scale (productClearing time) (phase.tangent parameter time * pulled.position parameter time +
        phase.position parameter time * pulled.tangent parameter time) +
      Pair.scale (productClearingRate time) (phase.position parameter time * pulled.position parameter time))
    (tangentBound displacementBound remainderBound : Rational)
    (tangentNonnegative : 0 ≤ tangentBound) (remainderNonnegative : 0 ≤ remainderBound)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → speed time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (clock x - clock y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (clock x - clock y - speed y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
    {backwardProgram pulledProgram targetProgram phaseProgram : RefinementProgram}
    (backwardAdmitted : backwardProgram.Admits (backward.turningCoefficient parameter))
    (pulledAdmitted : pulledProgram.Admits (pulled.turningCoefficient parameter))
    (targetAdmitted : targetProgram.Admits (target.turningCoefficient parameter))
    (phaseAdmitted : phaseProgram.Admits (phase.turningCoefficient parameter))
    (backwardObserved : backwardProgram.Observation) (pulledObserved : pulledProgram.Observation)
    (targetObserved : targetProgram.Observation) (phaseObserved : phaseProgram.Observation) :
    Equivalence.NamedEquivalent (CoherentNamed.add backwardObserved.output targetObserved.output).name
      phaseObserved.output.name := by
  let backwardHead := backwardObserved.output
  let pulledHead := pulledObserved.output
  let targetHead := targetObserved.output
  let phaseHead := phaseObserved.output
  let cancelled := backwardAdmitted.reversed_reparameterization_output_zero_ofObservations
    pulledAdmitted clock speed initial terminal inside tangentBound displacementBound remainderBound
    tangentNonnegative remainderNonnegative tangent_le displacement remainder
    (fun time lower upper => backward.turningCoefficient_clock_of_unitJets pulled positive time (clock time)
      (speed time) (clockClearing time) (clockClearingRate time) (clockNonzero time lower upper)
      (backwardNonzero time lower upper) (pulledPosition time lower upper) (pulledTangent time lower upper))
    backwardObserved pulledObserved
  let added := targetAdmitted.add_output_equivalent_ofOutputs pulledAdmitted phaseAdmitted (fun time lower upper =>
    (phase.turningCoefficient_product_of_unitJets pulled target positive time (productClearing time)
      (productClearingRate time) (productNonzero time lower upper) (phaseNonzero time lower upper)
      (pulledNonzero time lower upper) (targetPosition time lower upper) (targetTangent time lower upper)).trans
        (Purelib.Data.Gaussian.Basic.add_comm _ _))
    targetHead pulledHead phaseHead targetObserved.output_original pulledObserved.output_original
    phaseObserved.output_original
  exact paired_phase_ofAddition backwardHead targetHead pulledHead phaseHead added cancelled

end TransportPhase

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source

end
