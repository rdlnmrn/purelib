module

import Purelib.Examples.Geometry.GraphStrip.UnitSquare
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodReader
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodAttempt
import Purelib.Geometry.Plane.Metric.Field.Conformal
meta import Purelib.Examples.Geometry.GraphStrip.UnitSquare
meta import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodReader
meta import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodAttempt
meta import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Read the varying-determinant unit square at a fixed positive tolerance -/

namespace TestPurelib.Geometry.GraphStripUnitSquare

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Examples.Geometry.GraphStrip
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip (Slabs)

/-- The original square's finite request distinguishes both nonzero signed terms. -/
private def request : Observation.Request := Observation.Request.ofPositive (1 / 16) (by decide +kernel)

/-- Exercise the original metric, retained observations, exact corners and prepared Euler count. -/
private def accepted : Bool :=
  match Slabs.prepare UnitSquare.strip [] 0 with
  | .ready prepared =>
      let reading := UnitSquare.read prepared request
      decide (reading.quarter.depth = 4 ∧ reading.areaDepth = 4 ∧
        0 < reading.curvature ∧ reading.geodesic < 0 ∧ reading.corners = 1 ∧
        prepared.slabs.triangulation.eulerCharacteristic = 1 ∧
        (reading.curvature + reading.geodesic + reading.corners - 1) ^ 2 < request.targetSq)
  | _ => false

#guard accepted

/-- Exercise the exact Euclidean reading at the same request and original prepared square. -/
private def exactEuclidean : Bool :=
  match Slabs.prepare UnitSquare.strip [] 0 with
  | .ready prepared =>
      let reading := UnitSquare.Euclidean.read prepared request
      decide (reading.quarter.depth = 0 ∧ reading.curvature = 0 ∧ reading.geodesic = 0 ∧ reading.corners = 1 ∧
        prepared.slabs.triangulation.eulerCharacteristic = 1 ∧
        (reading.curvature + reading.geodesic + reading.corners - 1) ^ 2 < request.targetSq)
  | _ => false

#guard exactEuclidean

/-- The bounded reader retains a proved failed principal minor at an original square point. -/
private def invalid : Bool :=
  match Slabs.prepare UnitSquare.strip [] 0 with
  | .ready prepared =>
      let degenerate := Field.conformal (RationalFunction.constant 0)
      match prepared.tryReadPeriodEuler degenerate request 0 with
      | .invalid witness =>
          match witness.obligation with
          | .first => true
          | _ => false
      | _ => false
  | _ => false

/-- The depth-zero check retains unresolved original metric obligations on the valid varying square. -/
private def inconclusive : Bool :=
  match Slabs.prepare UnitSquare.strip [] 0 with
  | .ready prepared =>
      match prepared.tryReadPeriodEuler UnitSquare.metric request 0 with
      | .metricInconclusive attempt => decide (attempt.unresolved.length = 1)
      | _ => false
  | _ => false

#guard invalid
#guard inconclusive

/-- The bounded samples distinguish a coarse unresolved clock from a paid non-preset metric. -/
private def exactSampleOutcome : Bool :=
  match Slabs.prepare UnitSquare.strip [] 0 with
  | .ready prepared =>
      let metric : Field :=
        ⟨RationalFunction.constant 1, RationalFunction.constant 0, RationalFunction.constant 2⟩
      match prepared.prepareMetric metric 0 with
      | .certified admitted =>
          let early := prepared.tryPeriodEulerSamples metric admitted request ⟨0, 0, 0⟩
          let coarse := Observation.Request.ofPositive 4 (by decide +kernel)
          let paid := prepared.tryPeriodEulerSamples metric admitted coarse ⟨3, 1, 4⟩
          match early, paid with
          | .inconclusive _ _ _ _ (.isFalse _) _ _, .paid reading _ _ _ _ _ =>
              decide (reading.signed.curvatureTurns = 0 ∧ reading.signed.geodesicTurns = 0 ∧
                reading.residuals.physicalSq = 0 ∧ 0 < reading.signed.cornerTurns)
          | _, _ => false
      | _ => false
  | _ => false

#guard exactSampleOutcome

end TestPurelib.Geometry.GraphStripUnitSquare
