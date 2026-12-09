module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesPhysicalSource

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Curves

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.RationalFunctions.Curve.Differential

import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Gaussian.Cast
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.SourceAttachment

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The independently retained image curve reads the original numeric chart image at the same signed occurrence. -/
private theorem point (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((curves.get index).curve.point time).re, ((curves.get index).curve.point time).im⟩ : Point Rational) =
      (unitMapData (index.castLE (by decide)) time lower upper).image := by
  have actual := (curves.get index).point time
    (((curves.get index).defined_iff time).mp (PhysicalSource.curve_nonzero index time lower upper))
  rewrite [PhysicalSource.image_original index time lower upper] at actual
  have eq := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) actual
  exact eq.trans (by cases (unitMapData (index.castLE (by decide)) time lower upper).image; rfl)

/-- The same original quotient differential reads the chart's genuine Jacobian action on its saved source tangent.

The retained map realization and all three old first banks supply the
chain rule. The source, image curve and numeric chart cache remain distinct
owners; no derivative is inferred from a pointwise curve equality.
-/
private theorem tangent (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨((differentials.get index).tangent time).re,
      ((differentials.get index).tangent time).im⟩ : Point Rational) =
      Point.Vector.transform (unitMapData (index.castLE (by decide)) time lower upper).jacobian
        ((sourcePreparations.get (index.castLE (by decide))).chartTangent time) := by
  have defined : slopeMap.Defined ((parameterMaps.get (index.castLE (by decide))).eval
      (⟨time, 0⟩ : Point Rational)) := by
    rewrite [parameter_value]
    exact slope_defined ⟨((sourcePoints time).get (index.castLE (by decide))).x,
      ((sourcePoints time).get (index.castLE (by decide))).y⟩
  have actual := Horizontal.tangent_of_realization (positions.get index).2
    (sourceSides.get (index.castLE (by decide))) (curves.get index)
    (sourcePreparations.get (index.castLE (by decide))).differential (differentials.get index)
    slopeExpressions.first slopeExpressions.first_eq
    (sourceExpressions.get (index.castLE (by decide))).first
    (sourceExpressions.get (index.castLE (by decide))).first_eq
    (firsts.get index) (first_equations index) time
    (parameter_defined (index.castLE (by decide)) time) defined
  rewrite [parameter_value, ← source_point (index.castLE (by decide)) time] at actual
  rewrite [(unitMapData (index.castLE (by decide)) time lower upper).jacobian_eq, slopeExpressions.jacobian_eq]
  exact actual

/-- The original nominal source coefficient splits into the actual mapped physical coefficient and original frame form.

Both curve differentials, the same chart and locally positive density/frame
witnesses derive this identity. The frame correction remains at its actual
source-chart point; it is not relabelled as a form on the physical image.
-/
private theorem coefficients (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.coefficient sourceScaled.forms (sourceSides.get (index.castLE (by decide))).curve
      (sourcePreparations.get (index.castLE (by decide))).differential time =
      RationalForm.coefficient flatScaled.forms (curves.get index).curve (differentials.get index) time +
        (⟨physicalChange.alongCurve (sourcePreparations.get (index.castLE (by decide))) time, 0⟩ : Canonical) := by
  have actual := Scaled.FrameChange.forms_pullback_value_of_maps
    (mapData := unitMapData (index.castLE (by decide)) time lower upper) (pullback := physicalPullback)
    (targetDifferential := unitTargetDifferential (index.castLE (by decide)) time lower upper)
    (sourceDifferential := unitSourceDifferential (index.castLE (by decide)) time lower upper)
    (parameterMap := unitParameterMap (index.castLE (by decide)) time lower upper) (mapFactor := rfl)
    (frame := unitFrame (index.castLE (by decide)) time lower upper)
    (targetScaled := flatScaled) (sourceScaled := sourceScaled) (change := physicalChange)
    (targetDefined := flatFactor.density_defined _ (unitTargetAdmitted (index.castLE (by decide)) time lower upper))
    (sourceDefined := localFactor.density_defined _ (unitSourceAdmitted (index.castLE (by decide)) time lower upper)
      (source_domain (index.castLE (by decide)) time lower upper))
    (targetPositive := flatFactor.density_positive _ (unitTargetAdmitted (index.castLE (by decide)) time lower upper))
    (sourcePositive := localFactor.density_positive _ (unitSourceAdmitted (index.castLE (by decide)) time lower upper)
      (source_domain (index.castLE (by decide)) time lower upper))
    1 (by decide) (unit_orientation (index.castLE (by decide)) time lower upper)
    ((sourcePreparations.get (index.castLE (by decide))).chartTangent time)
  rewrite [← point index time lower upper, ← tangent index time lower upper] at actual
  apply Canonical.ext
  · change RationalForm.value sourceScaled.forms
        ((sourcePreparations.get (index.castLE (by decide))).chartPoint time)
        ((sourcePreparations.get (index.castLE (by decide))).chartTangent time) =
      RationalForm.value flatScaled.forms
        ⟨((curves.get index).curve.point time).re, ((curves.get index).curve.point time).im⟩
        ⟨((differentials.get index).tangent time).re, ((differentials.get index).tangent time).im⟩ +
      RationalForm.value physicalChange.forms
        ((sourcePreparations.get (index.castLE (by decide))).chartPoint time)
        ((sourcePreparations.get (index.castLE (by decide))).chartTangent time)
    rewrite [Purelib.Data.Rat.Fraction.one_mul] at actual
    exact actual
  · change (0 : Rational) = 0 + 0
    decide

/-- The same original programme admits its retained scalar Trace expression without preparing or observing again. -/
private theorem trace_expression_admitted (index : Fin 2) :
    (angularPrograms.get (index.castLE (by decide))).Admits
      (fun time => (Traces.retained.get (index.castLE (by decide))).integrand.expression.eval
        (⟨time, 0⟩ : Canonical)) := by
  apply (Traces.form_admitted (index.castLE (by decide))).congr
  intro time lower upper
  exact ((Traces.retained.get (index.castLE (by decide))).expression_eval time
    (source_defined (index.castLE (by decide)) time lower upper)
    (unitMapData (index.castLE (by decide)) time lower upper)
    (unitFrame (index.castLE (by decide)) time lower upper)).symm

/-- The actual source and image coefficients differ by the original retained Trace turning coefficient. -/
private theorem trace_coefficients (index : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    RationalForm.coefficient sourceScaled.forms (sourceSides.get (index.castLE (by decide))).curve
      (sourcePreparations.get (index.castLE (by decide))).differential time =
      RationalForm.coefficient flatScaled.forms (curves.get index).curve (differentials.get index) time +
        (Traces.retained.get (index.castLE (by decide))).output.outputPrepared.turningCoefficient 1 time := by
  have actual := (Traces.retained.get (index.castLE (by decide))).eta (factor := flatFactor)
    time (source_defined (index.castLE (by decide)) time lower upper)
    (unitMapData (index.castLE (by decide)) time lower upper)
    (unitFrame (index.castLE (by decide)) time lower upper)
  rewrite [(Traces.retained.get (index.castLE (by decide))).output.outputPrepared.turningCoefficient_unit, ← actual]
  exact coefficients index time lower upper

/-- Select the original complete four-occurrence paid source bank without rerunning any local factor or fold. -/
private def retained := localSourceBank

/-- The complete selected bank is the same original value, including all output and comparison controllers. -/
private theorem retained_original : retained = localSourceBank := by rfl

/-- The selected source fold retains the exact original angular programme word and head bank. -/
private theorem source_output : retained.val.first = angularOutput := local_source_output

/-- The selected target fold retains the independent physical zero programme word and heads. -/
private theorem target_output : retained.val.second = zeroOutput := local_target_output

/-- The selected correction fold retains the same original nonzero angular Trace word and controllers. -/
private theorem trace_output : retained.val.third = angularOutput := local_correction_output

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.SourceAttachment

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
