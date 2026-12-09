module

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Plane.Metric.Connection.Frame
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.RationalForm.Curve

/-!
# Intrinsic geodesic coefficients along retained relative curves

For a locally framed positive metric with its retained quadratic parameter, the original physical
curve and its saved acceleration expressions determine the intrinsic
geodesic coefficient. Its relative frame preparation and the same scaled
connection give the pointwise decomposition and the corresponding identity
between independently admitted programme outputs.

All curves, charts, derivative banks and output observations remain the
supplied owners. The output identity follows from genuine differential and
whole-interval admission evidence.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Trace.Relative

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {metric : Field} {metricPartials : Field.Expressions metric}
variable {connectionExpressions : Expressions metric metricPartials}
variable {curvature : Curvature.Expressions connectionExpressions} {parameter : Rational}
variable {density : RationalFunction 2}
variable {factorization : Field.DeterminantFactor.Factorization metric parameter density}
variable {scaled : Scaled curvature factorization}
variable {map : RationalMap} {expressions : RationalMap.Expressions map}
variable {pullback : Field.Pullback metric expressions}
variable {curve : RationalCurve} {prepared : Turning.Prepared curve 0 1}
variable {change : FrameChange scaled pullback} {trace : Trace change prepared}
variable {sourceDensity : RationalFunction 2} {sourcePartials : Field.Expressions pullback.source}
variable {sourceExpressions : Expressions pullback.source sourcePartials}
variable {sourceCurvature : Curvature.Expressions sourceExpressions}

/-- Read intrinsic geodesic curvature from the original physical curve.

The velocity and acceleration come from the retained preparation and source
partial bank. The supplied coefficient factorization keeps the same quadratic parameter. The
actual local frame supplies positivity and its retained density readback;
no derivative bank or curve preparation is reconstructed.
-/
@[expose] def geodesicCoefficient (_value : Relative trace sourceDensity)
    (factor : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (expressions : Expressions pullback.source sourcePartials) (time : Rational) : Canonical :=
  let velocity := prepared.chartTangent time
  let acceleration : Point Rational :=
    ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩
  ⟨Geodesic.expressionValue factor expressions (prepared.chartPoint time) velocity velocity acceleration, 0⟩

/-- The retained frame and acceleration give the intrinsic geodesic quotient.

Metric compatibility and the actual relative tangent identify its scalar
value with frame turning plus the original scaled connection contraction.
-/
private theorem geodesic_value (value : Relative trace sourceDensity)
    (factor : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    {admitted : pullback.source.Admitted (prepared.chartPoint time)}
    (data : Field.Differential pullback.source (prepared.chartPoint time) admitted)
    (retained : data.expressions = sourcePartials) (connection : Connection data)
    (differential : Differential sourceExpressions data retained connection)
    (sourceScaled : Scaled sourceCurvature factor)
    {parameterMap : Pair.ParameterMap Rational data.form.determinant parameter}
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    (densityOriginal : parameterMap.factor = sourceDensity.eval (Point.environment (prepared.chartPoint time)))
    (nonzero : prepared.chartTangent time ≠ ⟨0, 0⟩) :
    let velocity := prepared.chartTangent time
    let acceleration : Point Rational :=
      ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩
    Geodesic.expressionValue factor sourceExpressions (prepared.chartPoint time) velocity velocity acceleration =
      Turn.Differential.eta (value.preparation.position parameter time) (value.preparation.tangent parameter time) +
        RationalForm.value sourceScaled.forms (prepared.chartPoint time) velocity := by
  let velocity := prepared.chartTangent time
  let acceleration : Point Rational :=
    ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩
  have original := (Geodesic.expressionValue_eq factor sourceExpressions retained connection
    velocity velocity acceleration).trans
      (Geodesic.frame_decomposition factor differential sourceScaled frame densityOriginal
        velocity velocity acceleration nonzero)
  have position := value.frame_position time defined data frame
    densityDefined densityOriginal
  have tangent := value.frame_tangent time defined data factor connection frame
    densityDefined densityOriginal
  have actual := original
  rewrite [← position, ← tangent] at actual
  exact actual

/-- Intrinsic geodesic curvature equals frame turning plus connection.

The metric differential, connection and frame are evaluated at the original
curve point. Its retained acceleration and genuine nonzero velocity derive
the equality of canonical coefficients without an assumed source identity.
-/
theorem geodesic_decomposition (value : Relative trace sourceDensity)
    (factor : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    {admitted : pullback.source.Admitted (prepared.chartPoint time)}
    (data : Field.Differential pullback.source (prepared.chartPoint time) admitted)
    (retained : data.expressions = sourcePartials) (connection : Connection data)
    (differential : Differential sourceExpressions data retained connection)
    (sourceScaled : Scaled sourceCurvature factor)
    {parameterMap : Pair.ParameterMap Rational data.form.determinant parameter}
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityDefined : sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    (densityOriginal : parameterMap.factor = sourceDensity.eval (Point.environment (prepared.chartPoint time)))
    (nonzero : prepared.chartTangent time ≠ ⟨0, 0⟩) :
    value.geodesicCoefficient factor sourceExpressions time =
      value.preparation.turningCoefficient parameter time +
        RationalForm.coefficient sourceScaled.forms curve prepared.differential time := by
  let velocity := prepared.chartTangent time
  let acceleration : Point Rational :=
    ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩
  have actual := geodesic_value value factor time defined data retained connection
    differential sourceScaled frame densityDefined densityOriginal nonzero
  have ordinary := value.preparation.turningCoefficient_unit parameter time
  have connectionOriginal : RationalForm.coefficient sourceScaled.forms curve prepared.differential time =
      (⟨RationalForm.value sourceScaled.forms (prepared.chartPoint time) velocity, 0⟩ : Canonical) := rfl
  have coefficientOriginal : value.geodesicCoefficient factor sourceExpressions time =
      (⟨Geodesic.expressionValue factor sourceExpressions (prepared.chartPoint time)
        velocity velocity acceleration, 0⟩ : Canonical) := rfl
  have sum (first last : Rational) : (⟨first + last, 0⟩ : Canonical) =
      (⟨first, 0⟩ : Canonical) + (⟨last, 0⟩ : Canonical) :=
    Canonical.ext rfl (by change (0 : Rational) = 0 + 0; decide)
  exact coefficientOriginal.trans ((congrArg (fun rate : Rational => (⟨rate, 0⟩ : Canonical)) actual).trans
    ((sum _ _).trans (congrArg₂ (fun first last : Canonical => first + last) ordinary.symm connectionOriginal.symm)))

/-- Intrinsic geodesic output equals independently admitted frame and connection outputs.

The same relative preparation and physical acceleration cache determine the
geodesic coefficient. Genuine metric and connection differentials derive
its whole-interval decomposition. Every supplied programme and complete
output observation remains unchanged; no output or source balance is input.
-/
def geodesic_addition (value : Relative trace sourceDensity)
    (factor : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (sourceScaled : Scaled sourceCurvature factor)
    (admitted : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      pullback.source.Admitted (prepared.chartPoint time))
    (data : ∀ time lower upper, Field.Differential pullback.source _ (admitted time lower upper))
    (retained : ∀ time lower upper, (data time lower upper).expressions = sourcePartials)
    (connections : ∀ time lower upper, Connection (data time lower upper))
    (differentials : ∀ time lower upper, Differential sourceExpressions (data time lower upper)
      (retained time lower upper) (connections time lower upper))
    (parameterMaps : ∀ time lower upper,
      Pair.ParameterMap Rational (data time lower upper).form.determinant parameter)
    (frames : ∀ time lower upper, Gram.Frame (data time lower upper).form
      (parameterMaps time lower upper) (⟨1, 0⟩ : Point Rational))
    (densityDefined : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    (densityOriginal : ∀ time lower upper, (parameterMaps time lower upper).factor =
      sourceDensity.eval (Point.environment (prepared.chartPoint time)))
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (nonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 → prepared.chartTangent time ≠ ⟨0, 0⟩)
    (geodesicProgram frameProgram connectionProgram : RefinementProgram)
    (geodesicAdmitted : geodesicProgram.Admits (value.geodesicCoefficient factor sourceExpressions))
    (frameAdmitted : frameProgram.Admits (value.preparation.turningCoefficient parameter))
    (connectionAdmitted : connectionProgram.Admits
      (RationalForm.coefficient sourceScaled.forms curve prepared.differential))
    (geodesicOutput frameOutput connectionOutput : CoherentNamed)
    (geodesicOriginal : geodesicOutput = geodesicProgram.output)
    (frameOriginal : frameOutput = frameProgram.output)
    (connectionOriginal : connectionOutput = connectionProgram.output) :
    Equivalence.NamedEquivalent geodesicOutput.name (CoherentNamed.add frameOutput connectionOutput).name :=
  geodesicAdmitted.add_output_equivalent_ofOutputs frameAdmitted connectionAdmitted
    (fun time lower upper => value.geodesic_decomposition factor time (defined time lower upper)
      (data time lower upper) (retained time lower upper) (connections time lower upper)
      (differentials time lower upper) sourceScaled (frames time lower upper) (densityDefined time lower upper)
      (densityOriginal time lower upper) (nonzero time lower upper))
    geodesicOutput frameOutput connectionOutput geodesicOriginal frameOriginal connectionOriginal

variable {value : Relative trace sourceDensity}

namespace Physical

open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Data.Rat

/-- The original composed density differentiates along the actual raw map domains. -/
private theorem density_first (point : Point Rational) (mapDefined : map.Defined point)
    (densityDefined : density.Defined (Point.environment (map.eval point))) (direction : Fin 2) :
    (change.density.derivative direction).eval (Point.environment point) =
      (density.derivative 0).eval (Point.environment (map.eval point)) *
        (map.x.derivative direction).eval (Point.environment point) +
      (density.derivative 1).eval (Point.environment (map.eval point)) *
        (map.y.derivative direction).eval (Point.environment point) := by
  have outer := RationalFunction.defined_congr density _ _ (map.coordinate_eval point) densityDefined
  rewrite [change.density_eq, RationalFunction.derivative_eval_compose _ _ _
    (map.coordinate_defined point mapDefined) outer direction, Point.environment_zero, Point.environment_one]
  exact congrArg₂ (fun left right : Rational =>
    left * (map.x.derivative direction).eval (Point.environment point) +
      right * (map.y.derivative direction).eval (Point.environment point))
    (RationalFunction.eval_congr (density.derivative 0) _ _ (fun index => (map.coordinate_eval point index).symm))
    (RationalFunction.eval_congr (density.derivative 1) _ _ (fun index => (map.coordinate_eval point index).symm))

/-- Composed metric and density jets give the same retained target frame variation, without a source inverse. -/
private theorem frame_variation (point : Point Rational) (velocity : Point Rational)
    (mapDefined : map.Defined point) (targetAdmitted : metric.Admitted (map.eval point))
    (data : Field.Differential metric (map.eval point) targetAdmitted) (connection : Connection data)
    {targetChange : Pair.ParameterMap Rational data.form.determinant parameter}
    (frame : Gram.Frame data.form targetChange (⟨1, 0⟩ : Point Rational))
    (densityDefined : density.Defined (Point.environment (map.eval point)))
    (densityOriginal : targetChange.factor = density.eval (Point.environment (map.eval point))) :
    let environment := Point.environment point
    let jacobian := Matrix.RationalFunctions.eval environment expressions.jacobian
    let formRate := Matrix.add (Matrix.scalarScale velocity.x (pullback.composed.derivative point 0))
      (Matrix.scalarScale velocity.y (pullback.composed.derivative point 1))
    let densityRate := (change.density.derivative 0).eval environment * velocity.x +
      (change.density.derivative 1).eval environment * velocity.y
    (⟨formRate.a, formRate.b, 0, densityRate⟩ : Matrix Rational) =
      Connection.Frame.variation connection frame (transform jacobian velocity) := by
  have first := pullback.composed_derivative point mapDefined targetAdmitted.1 0
  have second := pullback.composed_derivative point mapDefined targetAdmitted.1 1
  have volumeFirst := density_first (change := change) point mapDefined densityDefined 0
  have volumeSecond := density_first (change := change) point mapDefined densityDefined 1
  rewrite [Scaled.density_derivative factorization data connection densityDefined 0,
    Scaled.density_derivative factorization data connection densityDefined 1] at volumeFirst volumeSecond
  dsimp only
  rewrite [first, second]
  dsimp only [Connection.Frame.variation, Field.Differential.firstVariation]
  rewrite [data.first_original 0, data.first_original 1, frame.first_axis_matrix, densityOriginal]
  rewrite [volumeFirst, volumeSecond, expressions.jacobian_eq]
  simp only [expressions.first_eq, Point.environment_zero, Point.environment_one]
  apply Matrix.ext
  all_goals dsimp only [Matrix.RationalFunctions.eval, Matrix.add, Matrix.scalarScale, transform,
    Connection.along, Connection.formMatrix, Matrix.trace, Matrix.map]
  all_goals try simp only [ite_eq_left (show (0 : Fin 2).val = 0 from rfl),
    ite_eq_right (by decide : (1 : Fin 2).val ≠ 0)]
  all_goals ring1

/-- The retained physical preparation reads intrinsic mapped curvature and the original target connection.

The actual Jacobian and its formal variation push the original velocity
and acceleration. Target metric and density first jets identify the frame
variation, including a singular source Jacobian when its pushed velocity
and retained first clearing are nonzero. No source positivity, inverse,
programme identity, period or vanishing frame correction is assumed.
-/
theorem geodesic_decomposition_of_domains (physical : Physical value) (time : Rational)
    (sourceDefined : curve.denominatorAt time ≠ 0)
    (mapDefined : map.Defined (prepared.chartPoint time))
    (targetAdmitted : metric.Admitted (map.eval (prepared.chartPoint time)))
    (data : Field.Differential metric (map.eval (prepared.chartPoint time)) targetAdmitted)
    (retained : data.expressions = metricPartials) (connection : Connection data)
    (differential : Differential connectionExpressions data retained connection)
    {targetChange : Pair.ParameterMap Rational data.form.determinant parameter}
    (frame : Gram.Frame data.form targetChange (⟨1, 0⟩ : Point Rational))
    (densityDefined : density.Defined (Point.environment (map.eval (prepared.chartPoint time))))
    (densityOriginal : targetChange.factor = density.eval (Point.environment (map.eval (prepared.chartPoint time))))
    (sourceDensityOriginal : sourceDensity = RationalFunction.mul expressions.determinant change.density)
    (scaleNonzero : (pullback.source.formAt (prepared.chartPoint time)).matrix.a ≠ 0)
    (mappedNonzero : transform (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time))
      expressions.jacobian) (prepared.chartTangent time) ≠ ⟨0, 0⟩) :
    let point := prepared.chartPoint time
    let environment := Point.environment point
    let velocity := prepared.chartTangent time
    let acceleration : Point Rational :=
      ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational)),
        (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
          (Point.environment (⟨time, 0⟩ : Point Rational))⟩
    let jacobian := Matrix.RationalFunctions.eval environment expressions.jacobian
    let jacobianRate := Matrix.add
      (Matrix.scalarScale velocity.x
        (Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 0)))
      (Matrix.scalarScale velocity.y
        (Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 1)))
    let mapped := transform jacobian velocity
    let before := transform jacobianRate velocity
    let after := transform jacobian acceleration
    let mappedRate : Point Rational := ⟨before.x + after.x, before.y + after.y⟩
    (⟨Geodesic.expressionValue factorization connectionExpressions (map.eval point) mapped mapped mappedRate,
      0⟩ : Canonical) = physical.preparation.turningCoefficient parameter time +
        ⟨RationalForm.value scaled.forms (map.eval point) mapped, 0⟩ := by
  let point := prepared.chartPoint time
  let environment := Point.environment point
  let velocity := prepared.chartTangent time
  let acceleration : Point Rational :=
    ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational)),
      (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
        (Point.environment (⟨time, 0⟩ : Point Rational))⟩
  let jacobian := Matrix.RationalFunctions.eval environment expressions.jacobian
  let jacobianRate := Matrix.add
    (Matrix.scalarScale velocity.x
      (Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 0)))
    (Matrix.scalarScale velocity.y
      (Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 1)))
  let mapped := transform jacobian velocity
  let before := transform jacobianRate velocity
  let after := transform jacobian acceleration
  let mappedRate : Point Rational := ⟨before.x + after.x, before.y + after.y⟩
  let formRate := Matrix.add (Matrix.scalarScale velocity.x (pullback.composed.derivative point 0))
    (Matrix.scalarScale velocity.y (pullback.composed.derivative point 1))
  let densityRate := (change.density.derivative 0).eval environment * velocity.x +
    (change.density.derivative 1).eval environment * velocity.y
  let frameRate : Matrix Rational := ⟨formRate.a, formRate.b, 0, densityRate⟩
  let position := transform frame.map.matrix mapped
  let physicalBefore := transform frameRate mapped
  let physicalAfter := transform frame.map.matrix mappedRate
  let physicalRate : Point Rational :=
    ⟨physicalBefore.x + physicalAfter.x, physicalBefore.y + physicalAfter.y⟩
  change (⟨Geodesic.expressionValue factorization connectionExpressions (map.eval point) mapped mapped mappedRate,
    0⟩ : Canonical) = physical.preparation.turningCoefficient parameter time +
      ⟨RationalForm.value scaled.forms (map.eval point) mapped, 0⟩
  have outer := RationalFunction.defined_congr density _ _ (map.coordinate_eval point) densityDefined
  have composedDefined : change.density.Defined environment := by
    rewrite [change.density_eq]
    exact RationalFunction.defined_compose _ _ _ (map.coordinate_defined point mapDefined) outer
  have composedOriginal : change.density.eval environment = density.eval (Point.environment (map.eval point)) := by
    rewrite [change.density_eq, RationalFunction.eval_compose _ _ _
      (map.coordinate_defined point mapDefined) outer]
    exact RationalFunction.eval_congr density _ _ (fun axis => (map.coordinate_eval point axis).symm)
  have volumeDefined : sourceDensity.Defined environment := by
    rewrite [sourceDensityOriginal]
    exact RationalFunction.defined_mul _ _ _ (expressions.determinant_defined point mapDefined) composedDefined
  have volumeOriginal : sourceDensity.eval environment = targetChange.factor * jacobian.determinant := by
    rewrite [sourceDensityOriginal, RationalFunction.eval_mul, expressions.determinant_eval point mapDefined,
      composedOriginal, ← densityOriginal]
    exact Fraction.Field.mul_comm _ _
  have originalPosition := physical.position_of_domains time sourceDefined mapDefined targetAdmitted.1
    composedDefined volumeDefined frame data.form_eq (densityOriginal.trans composedOriginal.symm)
    volumeOriginal scaleNonzero
  have originalTangent := physical.tangent_of_domains time sourceDefined mapDefined targetAdmitted densityDefined
    frame data.form_eq (densityOriginal.trans composedOriginal.symm) sourceDensityOriginal scaleNonzero
  have originalVariation := frame_variation (change := change) point velocity mapDefined targetAdmitted
    data connection frame densityDefined densityOriginal
  change frameRate = Connection.Frame.variation connection frame mapped at originalVariation
  have rate : physical.preparation.tangent parameter time =
      (⟨(transform (Connection.Frame.variation connection frame mapped) mapped).x + physicalAfter.x,
        (transform (Connection.Frame.variation connection frame mapped) mapped).y + physicalAfter.y⟩ :
          Pair Rational parameter) := by
    apply originalTangent.trans
    exact congrArg (fun matrix : Matrix Rational =>
      (⟨(transform matrix mapped).x + physicalAfter.x,
        (transform matrix mapped).y + physicalAfter.y⟩ : Pair Rational parameter)) originalVariation
  have actual := (Geodesic.expressionValue_eq factorization connectionExpressions retained connection
    mapped mapped mappedRate).trans
      (Geodesic.frame_decomposition factorization differential scaled frame densityOriginal
        mapped mapped mappedRate mappedNonzero)
  have scalar : Geodesic.expressionValue factorization connectionExpressions (map.eval point)
      mapped mapped mappedRate =
        Turn.Differential.eta (physical.preparation.position parameter time)
          (physical.preparation.tangent parameter time) +
        RationalForm.value scaled.forms (map.eval point) mapped := by
    apply actual.trans
    exact congrArg (fun rate : Rational => rate + RationalForm.value scaled.forms (map.eval point) mapped)
      (congrArg₂ Turn.Differential.eta originalPosition.symm rate.symm)
  have ordinary := physical.preparation.turningCoefficient_unit parameter time
  have embed (first last : Rational) : (⟨first + last, 0⟩ : Canonical) =
      (⟨first, 0⟩ : Canonical) + (⟨last, 0⟩ : Canonical) :=
    Canonical.ext rfl (show (0 : Rational) = 0 + 0 by decide)
  exact (congrArg (fun coefficient : Rational => (⟨coefficient, 0⟩ : Canonical)) scalar).trans
    ((embed _ _).trans (congrArg (fun coefficient : Canonical => coefficient +
      (⟨RationalForm.value scaled.forms (map.eval point) mapped, 0⟩ : Canonical)) ordinary.symm))

/-- Genuine target-domain geometry derives addition of the three retained physical source observations.

The original Jacobian and acceleration banks determine the intrinsic
target coefficient. Actual target metric, connection and frame domains
derive its decomposition into physical turning and the target form.
All three independently admitted programmes and supplied output heads
remain unchanged, including singular source Jacobians with nonzero
mapped velocity. No source metric inverse or output balance is assumed.
-/
def geodesic_addition_of_domains (physical : Physical value)
    (sourceDefined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (mapDefined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → map.Defined (prepared.chartPoint time))
    (targetAdmitted : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      metric.Admitted (map.eval (prepared.chartPoint time)))
    (data : ∀ time lower upper, Field.Differential metric _ (targetAdmitted time lower upper))
    (retained : ∀ time lower upper, (data time lower upper).expressions = metricPartials)
    (connections : ∀ time lower upper, Connection (data time lower upper))
    (differentials : ∀ time lower upper, Differential connectionExpressions (data time lower upper)
      (retained time lower upper) (connections time lower upper))
    (targetChanges : ∀ time lower upper, Pair.ParameterMap Rational (data time lower upper).form.determinant parameter)
    (frames : ∀ time lower upper,
      Gram.Frame (data time lower upper).form (targetChanges time lower upper) (⟨1, 0⟩ : Point Rational))
    (densityDefined : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      density.Defined (Point.environment (map.eval (prepared.chartPoint time))))
    (densityOriginal : ∀ time lower upper, (targetChanges time lower upper).factor =
      density.eval (Point.environment (map.eval (prepared.chartPoint time))))
    (sourceDensityOriginal : sourceDensity = RationalFunction.mul expressions.determinant change.density)
    (scaleNonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      (pullback.source.formAt (prepared.chartPoint time)).matrix.a ≠ 0)
    (mappedNonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      transform (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time)) expressions.jacobian)
        (prepared.chartTangent time) ≠ ⟨0, 0⟩)
    (geodesicProgram frameProgram connectionProgram : RefinementProgram)
    (geodesicAdmitted : geodesicProgram.Admits (fun time =>
      let point := prepared.chartPoint time
      let environment := Point.environment point
      let velocity := prepared.chartTangent time
      let acceleration : Point Rational :=
        ⟨(((trace.coordinate.sourcePartials.get 0).get 0).derivative 0).eval
            (Point.environment (⟨time, 0⟩ : Point Rational)),
          (((trace.coordinate.sourcePartials.get 0).get 1).derivative 0).eval
            (Point.environment (⟨time, 0⟩ : Point Rational))⟩
      let jacobian := Matrix.RationalFunctions.eval environment expressions.jacobian
      let jacobianRate := Matrix.add
        (Matrix.scalarScale velocity.x
          (Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 0)))
        (Matrix.scalarScale velocity.y
          (Matrix.RationalFunctions.eval environment (expressions.jacobianDerivatives.get 1)))
      let mapped := transform jacobian velocity
      let before := transform jacobianRate velocity
      let after := transform jacobian acceleration
      let mappedRate : Point Rational := ⟨before.x + after.x, before.y + after.y⟩
      (⟨Geodesic.expressionValue factorization connectionExpressions (map.eval point) mapped mapped mappedRate,
        0⟩ : Canonical)))
    (frameAdmitted : frameProgram.Admits (physical.preparation.turningCoefficient parameter))
    (connectionAdmitted : connectionProgram.Admits (fun time =>
      (⟨RationalForm.value scaled.forms (map.eval (prepared.chartPoint time))
        (transform (Matrix.RationalFunctions.eval (Point.environment (prepared.chartPoint time)) expressions.jacobian)
          (prepared.chartTangent time)), 0⟩ : Canonical)))
    (geodesicOutput frameOutput connectionOutput : CoherentNamed)
    (geodesicOriginal : geodesicOutput = geodesicProgram.output)
    (frameOriginal : frameOutput = frameProgram.output)
    (connectionOriginal : connectionOutput = connectionProgram.output) :
    Equivalence.NamedEquivalent geodesicOutput.name (CoherentNamed.add frameOutput connectionOutput).name :=
  geodesicAdmitted.add_output_equivalent_ofOutputs frameAdmitted connectionAdmitted
    (fun time lower upper => physical.geodesic_decomposition_of_domains time (sourceDefined time lower upper)
      (mapDefined time lower upper) (targetAdmitted time lower upper) (data time lower upper)
      (retained time lower upper) (connections time lower upper) (differentials time lower upper)
      (frames time lower upper) (densityDefined time lower upper) (densityOriginal time lower upper)
      sourceDensityOriginal (scaleNonzero time lower upper) (mappedNonzero time lower upper))
    geodesicOutput frameOutput connectionOutput geodesicOriginal frameOriginal connectionOriginal

end Physical

/-- The original trace coefficient reads the same retained curve velocity and genuine acceleration.

Only the original determinant factorization is needed for this coefficient
readback. The source first bank, supplied second bank and proper interval
of genuine quotient domains identify the same cached acceleration; no
positive density extension outside the actual source domain is required.
-/
theorem geodesicCoefficient_curve (value : Relative trace sourceDensity)
    (factorization : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    {velocityCurve : RationalCurve} (velocity : velocityCurve.Differential)
    (velocityOriginal : velocityCurve = prepared.differential.tangentCurve)
    (seconds : RationalMap.SecondDerivatives)
    (secondEquations : ∀ direction previous component,
      ((seconds.get direction).get previous).get component =
        ((trace.coordinate.sourcePartials.get previous).get component).derivative direction)
    (domains : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    value.geodesicCoefficient factorization sourceExpressions time =
      (⟨Geodesic.expressionValue factorization sourceExpressions (prepared.chartPoint time)
        (prepared.chartTangent time) (prepared.chartTangent time)
        ⟨(velocity.tangent time).re, (velocity.tangent time).im⟩, 0⟩ : Canonical) := by
  have actual := trace.source_second velocity velocityOriginal seconds secondEquations
    0 1 (by decide) domains time defined
  exact congrArg (fun acceleration : Point Rational =>
    (⟨Geodesic.expressionValue factorization sourceExpressions (prepared.chartPoint time)
      (prepared.chartTangent time) (prepared.chartTangent time) acceleration, 0⟩ : Canonical)) actual

/-- Transport the same programme's genuine curve admission to its retained trace coefficient.

The source and velocity preparations, both derivative banks and all interval
domains are supplied unchanged. Only the admission proof is transported;
the programme, output heads and comparison controllers are retained.
-/
theorem geodesic_admitted_of_curve (value : Relative trace sourceDensity)
    (factor : Field.DeterminantFactor pullback.source parameter sourceDensity)
    {velocityCurve : RationalCurve} (velocity : Turning.Prepared velocityCurve 0 1)
    (velocityOriginal : velocityCurve = prepared.differential.tangentCurve)
    (seconds : RationalMap.SecondDerivatives)
    (secondEquations : ∀ direction previous component,
      ((seconds.get direction).get previous).get component =
        ((trace.coordinate.sourcePartials.get previous).get component).derivative direction)
    (domains : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (program : RefinementProgram)
    (admitted : program.Admits
      (Geodesic.curveCoefficient factor sourceExpressions prepared.differential velocity velocityOriginal)) :
    program.Admits (value.geodesicCoefficient factor.factorization sourceExpressions) :=
  admitted.congr fun time lower upper =>
    (value.geodesicCoefficient_curve factor.factorization velocity.differential
      velocityOriginal seconds secondEquations domains time
      (domains time lower upper)).symm

/-- Genuine geodesic decomposition compares three complete retained programme observations.

The original physical curve, acceleration bank and metric/frame domains
supply the whole-interval coefficient identity. Every supplied programme,
head, geometric stream and comparison controller remains the original
observation; no output or observation factory is evaluated here.
-/
def geodesic_addition_ofObservations (value : Relative trace sourceDensity)
    (factor : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (sourceScaled : Scaled sourceCurvature factor)
    (admitted : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      pullback.source.Admitted (prepared.chartPoint time))
    (data : ∀ time lower upper, Field.Differential pullback.source _ (admitted time lower upper))
    (retained : ∀ time lower upper, (data time lower upper).expressions = sourcePartials)
    (connections : ∀ time lower upper, Connection (data time lower upper))
    (differentials : ∀ time lower upper, Differential sourceExpressions (data time lower upper)
      (retained time lower upper) (connections time lower upper))
    (parameterMaps : ∀ time lower upper,
      Pair.ParameterMap Rational (data time lower upper).form.determinant parameter)
    (frames : ∀ time lower upper, Gram.Frame (data time lower upper).form
      (parameterMaps time lower upper) (⟨1, 0⟩ : Point Rational))
    (densityDefined : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    (densityOriginal : ∀ time lower upper, (parameterMaps time lower upper).factor =
      sourceDensity.eval (Point.environment (prepared.chartPoint time)))
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (nonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 → prepared.chartTangent time ≠ ⟨0, 0⟩)
    (geodesicProgram frameProgram connectionProgram : RefinementProgram)
    (geodesicAdmitted : geodesicProgram.Admits (value.geodesicCoefficient factor sourceExpressions))
    (frameAdmitted : frameProgram.Admits (value.preparation.turningCoefficient parameter))
    (connectionAdmitted : connectionProgram.Admits
      (RationalForm.coefficient sourceScaled.forms curve prepared.differential))
    (geodesicObservation : RefinementProgram.Observation geodesicProgram)
    (frameObservation : RefinementProgram.Observation frameProgram)
    (connectionObservation : RefinementProgram.Observation connectionProgram) :
    Equivalence.NamedEquivalent geodesicObservation.output.name
      (CoherentNamed.add frameObservation.output connectionObservation.output).name :=
  geodesicAdmitted.add_output_equivalent_ofObservations frameAdmitted connectionAdmitted
    (fun time lower upper => value.geodesic_decomposition factor time (defined time lower upper)
      (data time lower upper) (retained time lower upper) (connections time lower upper)
      (differentials time lower upper) sourceScaled (frames time lower upper) (densityDefined time lower upper)
      (densityOriginal time lower upper) (nonzero time lower upper))
    geodesicObservation frameObservation connectionObservation

/-- The complete geodesic comparison uses the supplied observations and original geometric decomposition. -/
theorem geodesic_addition_ofObservations_original (value : Relative trace sourceDensity)
    (factor : Field.DeterminantFactor.Factorization pullback.source parameter sourceDensity)
    (sourceScaled : Scaled sourceCurvature factor)
    (admitted : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      pullback.source.Admitted (prepared.chartPoint time))
    (data : ∀ time lower upper, Field.Differential pullback.source _ (admitted time lower upper))
    (retained : ∀ time lower upper, (data time lower upper).expressions = sourcePartials)
    (connections : ∀ time lower upper, Connection (data time lower upper))
    (differentials : ∀ time lower upper, Differential sourceExpressions (data time lower upper)
      (retained time lower upper) (connections time lower upper))
    (parameterMaps : ∀ time lower upper,
      Pair.ParameterMap Rational (data time lower upper).form.determinant parameter)
    (frames : ∀ time lower upper, Gram.Frame (data time lower upper).form
      (parameterMaps time lower upper) (⟨1, 0⟩ : Point Rational))
    (densityDefined : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      sourceDensity.Defined (Point.environment (prepared.chartPoint time)))
    (densityOriginal : ∀ time lower upper, (parameterMaps time lower upper).factor =
      sourceDensity.eval (Point.environment (prepared.chartPoint time)))
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (nonzero : ∀ time : Rational, 0 ≤ time → time ≤ 1 → prepared.chartTangent time ≠ ⟨0, 0⟩)
    (geodesicProgram frameProgram connectionProgram : RefinementProgram)
    (geodesicAdmitted : geodesicProgram.Admits (value.geodesicCoefficient factor sourceExpressions))
    (frameAdmitted : frameProgram.Admits (value.preparation.turningCoefficient parameter))
    (connectionAdmitted : connectionProgram.Admits
      (RationalForm.coefficient sourceScaled.forms curve prepared.differential))
    (geodesicObservation : RefinementProgram.Observation geodesicProgram)
    (frameObservation : RefinementProgram.Observation frameProgram)
    (connectionObservation : RefinementProgram.Observation connectionProgram) :
    geodesic_addition_ofObservations value factor sourceScaled admitted data retained connections differentials
      parameterMaps frames densityDefined densityOriginal defined nonzero
      geodesicProgram frameProgram connectionProgram geodesicAdmitted frameAdmitted connectionAdmitted
      geodesicObservation frameObservation connectionObservation =
  geodesicAdmitted.add_output_equivalent_ofObservations frameAdmitted connectionAdmitted
    (fun time lower upper => value.geodesic_decomposition factor time (defined time lower upper)
      (data time lower upper) (retained time lower upper) (connections time lower upper)
      (differentials time lower upper) sourceScaled (frames time lower upper) (densityDefined time lower upper)
      (densityOriginal time lower upper) (nonzero time lower upper))
    geodesicObservation frameObservation connectionObservation := by rfl

end Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Trace.Relative
