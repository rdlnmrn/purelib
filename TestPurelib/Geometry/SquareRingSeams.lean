module

import Purelib.Examples.Geometry.SquareRing
import Purelib.Examples.Geometry.SquareRing.Metric
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Connection
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Seams
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
meta import Purelib.Examples.Geometry.SquareRing
meta import Purelib.Examples.Geometry.SquareRing.Metric
meta import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Connection
meta import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Seams
meta import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
meta import Purelib.Data.Rat.Fraction

/-! # Original vertical seam observations of the varying square ring -/

namespace TestPurelib.Geometry.SquareRingSeams

open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Examples.Geometry.SquareRing
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- Select the vertical pairs from the original incidence word. -/
private def verticalPairs : List (Corner layout.triangulation × Corner layout.triangulation) :=
  layout.incidence.property.internalCornerPairs.filter fun pair =>
    let start := points pair.1.vertex
    let finish := points pair.1.next.vertex
    decide (start.x = finish.x ∧ start.y ≠ finish.y)

/-- The original rational connection consumes the ring's admitted varying metric. -/
private def connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric Metric.varying)

/-- Both oriented seam readings use the same original occurrence bank and clock. -/
private def verticalReadings {coefficient} {jets : EdgeJetBank layout} {clock}
    (samples : EdgeSamples jets coefficient clock) : Bool :=
  verticalPairs.length == 4 && verticalPairs.all fun pair =>
    let forward := samples.atCorner pair.1
    let reverse := samples.atCorner pair.2
    decide (forward ≠ 0 ∧ reverse ≠ 0 ∧ forward + reverse = 0)

/-- The original whole and exterior cycles retain both banks with their own exact endpoint correction. -/
private def compareWhole : Bool :=
  let grid := Quadrature.build 2
  let clock := Quadrature.build 2
  let jets := EdgeJetBank.ofLayout layout
  let smooth := GeodesicSamples.observe jets connection grid clock
  let firstAxis := ConnectionSamples.observe jets connection grid clock
  let boundary := jets.exterior preparation accepted
  let exterior := smooth.exteriorSamples firstAxis boundary rfl
  let smoothCycleTotal := (boundary.boundary.decomposition.components.map fun component =>
    (component.nodes.map exterior.smooth.get).sum).sum
  let connectionCycleTotal := (boundary.boundary.decomposition.components.map fun component =>
    (component.nodes.map exterior.connections.get).sum).sum
  let smoothCorrection := EdgeSamples.seamEndpointTotal jets (fun _ jet => jet.smoothCoefficient connection grid)
  let connectionCorrection :=
    EdgeSamples.seamEndpointTotal jets (fun _ jet => jet.connectionCoefficient connection grid)
  let width : Rational := (1 / 2) ^ clock.depth
  let pairChanged := layout.incidence.property.internalCornerPairs.any fun pair =>
    decide (EdgeSamples.seamEndpointDifference jets (fun _ jet => jet.smoothCoefficient connection grid) pair.1 ≠ 0)
  let diagonalCorrection := ConnectionSamples.diagonalEndpointTotal jets connection grid
  let allDiagonals := (List.ofFn fun bank => (List.ofFn fun cell : (layout.banks bank).Cell =>
    let first := layout.cellDiagonal bank cell false
    let last := layout.cellDiagonal bank cell true
    let endpoint := EdgeSamples.seamEndpointDifference jets (fun _ jet => jet.connectionCoefficient connection grid)
      first
    let paired := EdgeSamples.atCorner firstAxis first + EdgeSamples.atCorner firstAxis last
    (decide (paired ≠ 0), decide (paired = width * endpoint)))).flatten
  verticalReadings smooth && verticalReadings firstAxis && pairChanged &&
    allDiagonals.all Prod.snd && allDiagonals.any Prod.fst &&
    decide (smoothCycleTotal = EdgeSamples.exterior smooth ∧ connectionCycleTotal = EdgeSamples.exterior firstAxis ∧
      EdgeSamples.whole smooth - smoothCycleTotal = width * smoothCorrection ∧
      EdgeSamples.whole firstAxis - connectionCycleTotal = width * connectionCorrection ∧
      EdgeSamples.whole firstAxis = firstAxis.cellSides + width * diagonalCorrection ∧
      firstAxis.cellSides - connectionCycleTotal = width * (connectionCorrection - diagonalCorrection))

-- Each of the four original vertical seams has both nonzero opposite contributions.
-- The actual diagonals include a nonzero left-tag correction in each coefficient bank.
-- The original cell sides and exterior connection use exactly the retained seam and diagonal totals.
#guard compareWhole

/-- Different dyadic clocks on the varying ring pay the actual internal smooth residues. -/
private def independentClocks : Bool :=
  let grid := Quadrature.build 2
  let forward := Quadrature.build 2
  let opposite := Quadrature.build 3
  let request := Observation.Request.ofPositive (1 / 4) (by decide +kernel)
  let tight := Observation.Request.ofPositive ((1 / 2 : Rational) ^ 20)
    (Arithmetic.pow_pos_direct (by decide +kernel) 20)
  let samples := PeriodSamples.observe region Metric.varying Metric.varyingAdmission grid forward 2
  match samples.tryIndependentSeams opposite request with
  | .paid saved _ _ =>
    let changed := (List.ofFn fun index : Fin layout.triangulation.internalEdges.length => index).any fun index =>
      decide (saved.reverse.get index ≠ samples.occurrenceSamples.geodesic.atCorner
        (layout.incidence.property.internalCornerPair index).2)
    let common := PeriodSamples.IndependentSeams.observe samples forward
    let reused := match saved.check tight with
      | .inconclusive attempt _ _ _ => decide (attempt.seamAllowance = saved.seamAllowance)
      | .paid .. => false
    changed && reused && decide (forward.depth ≠ opposite.depth ∧ 0 < saved.seamAllowance ∧
      common.rawWholeGeodesic = samples.occurrenceSamples.geodesic.whole ∧ samples.residualSq < request.targetSq ∧
      saved.residualSq < request.targetSq)
  | .inconclusive .. => false

#guard independentClocks

end TestPurelib.Geometry.SquareRingSeams
