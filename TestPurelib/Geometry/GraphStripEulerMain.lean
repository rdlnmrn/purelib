module

import Purelib.Examples.Geometry.GraphStrip.UnitSquare
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodReader
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodAttempt
import Purelib.Geometry.Plane.Metric.Field.Conformal

/-! # Runtime regression for Route 3 period-normalized graph-strip Gauss–Bonnet -/

namespace TestPurelib.Geometry.GraphStripEulerMain

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Examples.Geometry.GraphStrip
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip (Slabs)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Check varying-metric, Euclidean, and invalid-metric readings on the prepared unit square. -/
public def run : IO Unit := do
  let request : Observation.Request := Observation.Request.ofPositive (1 / 16) (by decide +kernel)
  let .ready prepared := Slabs.prepare UnitSquare.strip [] 0
    | throw (IO.userError "Unit-square graph-strip preparation failed.")
  let varying := UnitSquare.read prepared request
  unless decide (varying.quarter.depth = 4 ∧ varying.areaDepth = 4 ∧
      0 < varying.curvature ∧ varying.geodesic < 0 ∧ varying.corners = 1 ∧
      prepared.slabs.triangulation.eulerCharacteristic = 1 ∧
      (varying.curvature + varying.geodesic + varying.corners - 1) ^ 2 < request.targetSq) do
    throw (IO.userError "Varying-metric unit-square Gauss–Bonnet reading failed.")
  let euclidean := UnitSquare.Euclidean.read prepared request
  unless decide (euclidean.quarter.depth = 0 ∧ euclidean.curvature = 0 ∧
      euclidean.geodesic = 0 ∧ euclidean.corners = 1 ∧
      (euclidean.curvature + euclidean.geodesic + euclidean.corners - 1) ^ 2 < request.targetSq) do
    throw (IO.userError "Euclidean unit-square Gauss–Bonnet reading failed.")
  let constantMetric : Field :=
    ⟨RationalFunction.constant 1, RationalFunction.constant 0, RationalFunction.constant 2⟩
  match prepared.prepareMetric constantMetric 0 with
  | .certified admitted =>
      let coarse := Observation.Request.ofPositive 4 (by decide +kernel)
      match prepared.tryPeriodEulerSamples constantMetric admitted coarse ⟨3, 1, 4⟩ with
      | .paid reading _ _ _ _ _ =>
          unless decide (reading.signed.curvatureTurns = 0 ∧ reading.signed.geodesicTurns = 0 ∧
              0 < reading.signed.cornerTurns ∧
              (reading.signed.curvatureTurns + reading.signed.geodesicTurns +
                reading.signed.cornerTurns - 1) ^ 2 < coarse.targetSq) do
            throw (IO.userError "Admitted constant-metric period samples did not pay Euler.")
      | _ => throw (IO.userError "Admitted constant-metric period samples did not certify.")
  | _ => throw (IO.userError "Constant positive metric was not admitted.")
  let degenerate := Field.conformal (RationalFunction.constant 0)
  match prepared.tryReadPeriodEuler degenerate request 0 with
  | .invalid witness =>
      match witness.obligation with
      | .first => pure ()
      | _ => throw (IO.userError "Degenerate metric reported unexpected obligation.")
  | _ => throw (IO.userError "Degenerate metric was not rejected.")

end TestPurelib.Geometry.GraphStripEulerMain

/-- Run the Route 3 graph-strip Gauss–Bonnet checks under the regression supervisor. -/
public def main : IO Unit := TestPurelib.Geometry.GraphStripEulerMain.run
