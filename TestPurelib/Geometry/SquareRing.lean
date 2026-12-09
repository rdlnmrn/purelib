module

import Purelib.Examples.Geometry.SquareRing.Comparison
import Purelib.Examples.Geometry.SquareRing.Period
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Metric
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Geometry
meta import Purelib.Examples.Geometry.SquareRing.Comparison
meta import Purelib.Examples.Geometry.SquareRing.Period
meta import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Metric
meta import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period
meta import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Geometry

/-! # Signed observations of both original square-ring boundary cycles -/

namespace TestPurelib.Geometry.SquareRing

open Purelib.Approximation.Gaussian
open Purelib.Examples.Geometry.SquareRing
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The fixed ring request pays the signed total in the shared period units. -/
private def request : Observation.Request := Observation.Request.ofPositive (1 / 64) (by decide +kernel)

/-- Exercise the actual outer and inner cycle contributions in the admitted Euclidean field. -/
private def flat : Bool :=
  let grid := QuarterPeriod.Quadrature.build 2
  let samples := Sewing.PeriodSamples.observe region Metric.euclidean Metric.euclideanAdmission grid grid 1
  match samples.check request with
  | .paid observed _ =>
    decide (observed.curvature = 0 ∧ observed.geodesic = 0 ∧
      List.ofFn observed.cornerComponent = [1, -1] ∧ observed.corners = 0)
  | .inconclusive .. => false

/-- Exercise curvature, smooth boundary, and both corner readings of the admitted varying field. -/
private def varying : Bool :=
  let grid := QuarterPeriod.Quadrature.build 3
  let clock := QuarterPeriod.Quadrature.build 5
  let samples := Sewing.PeriodSamples.observe region Metric.varying Metric.varyingAdmission grid clock 3
  match samples.check request with
  | .paid observed _ =>
    match List.ofFn observed.cornerComponent with
    | [outside, hole] => decide (0 < observed.curvature ∧ observed.geodesic < 0 ∧ 0 < outside ∧ hole < 0)
    | _ => false
  | .inconclusive .. => false

/-- The accuracy-driven reader selects feasible grids and retains the actual signed terms. -/
private def varyingFromRequest : Bool :=
  let reading := readVarying request
  let grid := reading.grid
  let observed := reading.samples
  match List.ofFn observed.cornerComponent with
  | [outside, hole] => decide (grid.depth ≤ 3 ∧ 0 < observed.curvature ∧
      observed.geodesic < 0 ∧ 0 < outside ∧ hole < 0)
  | _ => false

/-- Both admitted metrics pay a common comparison while retaining different curvature readings. -/
private def compareMetrics : Bool :=
  match region.prepareWinding 0 with
  | .ready charts paid native =>
    let comparison := Observation.Request.ofPositive (1 / 16) (by decide +kernel)
    let ⟨euclidean, varying⟩ := native.compareMetrics (charts.checked paid)
      Metric.euclidean Metric.euclideanAdmission Metric.varying Metric.varyingAdmission comparison
    decide (euclidean.samples.curvature = 0 ∧ 0 < varying.val.samples.curvature ∧
      (euclidean.total - varying.val.total) ^ 2 < comparison.targetSq)
  | _ => false

/-- The public reader retains the original topological counts and the paid flat metric terms. -/
private def originalWinding : Bool :=
  match region.tryReadPeriod 0 Metric.euclidean 0 request with
  | ⟨.ready _ _ native, ⟨_, .certified _, reading⟩⟩ =>
    let observed := reading.samples
    decide (native.componentCharges = [1, -1] ∧ observed.curvature = 0 ∧
      observed.geodesic = 0 ∧ observed.corners = 0)
  | _ => false

/-- Read both original component inventories on the four-bar and eight-square decompositions. -/
private def compareNativeWindings : Bool :=
  match Coarse.region.prepareWinding 0, region.prepareWinding 0 with
  | .ready _ _ coarse, .ready _ _ fine =>
    let coarseCharges := coarse.componentCharges
    let fineCharges := fine.componentCharges
    decide (coarseCharges = [1, -1] ∨ coarseCharges = [-1, 1]) &&
      decide (fineCharges = [1, -1] ∧ coarseCharges.foldl Int.add 0 = fineCharges.foldl Int.add 0)
  | _, _ => false

/-- Depth zero leaves a saved local obligation on every bank of the admitted varying field. -/
private def exhaustedMetric : Bool :=
  let checked := region.prepareMetric Metric.varying 0
  match checked.2 with
  | .inconclusive reports _ _ _ =>
    decide ((reports.map fun report => report.1) = List.ofFn (fun bank : Fin 8 => bank) ∧
      (reports.map fun report => report.2.unresolved.length) = List.replicate 8 1)
  | .certified _ => false
  | .invalid .. => false

/-- Execute the varying field on both actual chart layouts and the shared physical mask. -/
private def compareDecompositions : Bool :=
  let grid := QuarterPeriod.Quadrature.build 2
  let clock := QuarterPeriod.Quadrature.build 2
  let comparisonRequest := Observation.Request.ofPositive (1 / 1024) (by decide +kernel)
  match Coarse.compareVarying grid clock 1 2 2 comparisonRequest with
  | .paid comparison _ =>
    decide (0 < comparison.originalFirst.val.curvature ∧ comparison.originalLast.val.geodesic < 0 ∧
      comparison.smooth = 0 ∧ comparison.corners = 0)
  | .inconclusive .. => false

#guard flat
#guard varying
#guard varyingFromRequest
#guard compareMetrics
#guard originalWinding
#guard compareNativeWindings
#guard exhaustedMetric
#guard compareDecompositions

end TestPurelib.Geometry.SquareRing
