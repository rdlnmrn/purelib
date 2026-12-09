module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeGeodesic

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
import Purelib.RationalFunctions.Curve.Differential

import Purelib.RationalFunctions.Curve.Turning
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve.Geodesic
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Basic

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

namespace Jacobian.Boundary.PhysicalSources.Relative.Geodesic

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve (RationalCurve)

/-- The missing acceleration retains the same original source quotient differential's tangent-curve owner. -/
private def SourceAcceleration (side : Fin 4) : Type :=
  (sourcePreparations.get side).differential.tangentCurve.Differential

/-- Adopt supplied source accelerations before computing only the missing finite quotient derivatives.

Each entry is indexed by the original source preparation's differential.
No cleared velocity edge, frame image, source programme or observation is
constructed. The missing branch computes each same source acceleration once.
-/
private def prepareSourceAccelerations (saved : Option (DependentVector SourceAcceleration)) :
    DependentVector SourceAcceleration :=
  match saved with
  | some actual => actual
  | none => .ofFn fun side => RationalCurve.Differential.ofCurve
      (sourcePreparations.get side).differential.tangentCurve

/-- A supplied original acceleration column is returned before any quotient differentiation. -/
private theorem prepareSourceAccelerations_some (saved : DependentVector SourceAcceleration) :
    prepareSourceAccelerations (some saved) = saved := by rfl

/-- Retain the four genuinely missing same-source acceleration differentials once. -/
private def sourceAccelerations := prepareSourceAccelerations none

/-- The source acceleration column retains its exact once-computed existing constructor. -/
private theorem sourceAccelerations_original : sourceAccelerations = prepareSourceAccelerations none := by rfl

/-- Genuine source membership gives density positivity only at that same admitted local point. -/
private theorem source_density_positive (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < sourceDensity.eval (Point.environment ((sourcePreparations.get side).chartPoint time)) :=
  localFactor.density_positive _ (unitSourceAdmitted side time lower upper) (source_domain side time lower upper)

/-- The same original regular source velocity is nonzero before any frame or physical-image action. -/
private theorem source_velocity_nonzero (side : Fin 4) (time : Rational) :
    (sourcePreparations.get side).differential.tangent time ≠ 0 := by
  intro zero
  exact nonzero side time (Point.ext (congrArg Canonical.re zero) (congrArg Canonical.im zero))

/-- The retained trace coefficient reads the true same-source velocity and supplied quotient acceleration.

The original local factorization, first-partial tables and actual interval
quotient domains enter the public reader. Positivity is retained only on
the genuine original box; the original global-factor obstruction is not
bypassed and the source metric is not replaced by the flat image metric.
-/
private theorem source_coefficient (side : Fin 4) (acceleration : SourceAcceleration side)
    (time : Rational) (defined : (sourceSides.get side).curve.denominatorAt time ≠ 0) :
    coefficient side time =
      (⟨Connection.Geodesic.expressionValue localFactor.factorization sourceConnection
        ((sourcePreparations.get side).chartPoint time) ((sourcePreparations.get side).chartTangent time)
        ((sourcePreparations.get side).chartTangent time)
        ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩, 0⟩ : Canonical) := by
  let seconds : RationalMap.SecondDerivatives := vectorOfFn fun direction =>
    vectorOfFn fun previous => vectorOfFn fun component =>
      ((((Traces.retained.get side).coordinate.sourcePartials.get previous).get component).derivative direction)
  have equations (direction previous component : Fin 2) :
      ((seconds.get direction).get previous).get component =
        ((((Traces.retained.get side).coordinate.sourcePartials.get previous).get component).derivative direction) := by
    dsimp only [seconds]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
    rfl
  exact (retained.get side).geodesicCoefficient_curve localFactor.factorization acceleration rfl
    seconds equations (source_defined side) time defined

/-- The same original programme admits intrinsic curvature on its actual source curve and true second jet.

Only the original admission proof is transported through the genuine
coefficient readback. The programme, complete physical observation, saved
comparison bank and all original chronological controllers are unchanged.
-/
private theorem source_admitted (side : Fin 4) (acceleration : SourceAcceleration side) :
    (PhysicalSources.source false side).program.Admits (fun time =>
      (⟨Connection.Geodesic.expressionValue localFactor.factorization sourceConnection
        ((sourcePreparations.get side).chartPoint time) ((sourcePreparations.get side).chartTangent time)
        ((sourcePreparations.get side).chartTangent time)
        ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩, 0⟩ : Canonical)) :=
  (admitted side).congr fun time lower upper =>
    source_coefficient side acceleration time (source_defined side time lower upper)

/-- Every original source occurrence adopts its same retained acceleration for the actual intrinsic admission. -/
private theorem actual_source_admitted (side : Fin 4) :
    (PhysicalSources.source false side).program.Admits (fun time =>
      (⟨Connection.Geodesic.expressionValue localFactor.factorization sourceConnection
        ((sourcePreparations.get side).chartPoint time) ((sourcePreparations.get side).chartTangent time)
        ((sourcePreparations.get side).chartTangent time)
        ⟨((sourceAccelerations.get side).tangent time).re,
          ((sourceAccelerations.get side).tangent time).im⟩, 0⟩ : Canonical)) :=
  source_admitted side (sourceAccelerations.get side)

end Jacobian.Boundary.PhysicalSources.Relative.Geodesic

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
