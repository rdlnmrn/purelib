module

import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Boundary
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Boundary
import Purelib.Geometry.Rational.Polygon.Vertical.Period
meta import Purelib.Geometry.Rational.Polygon.Vertical.Period
import Purelib.Geometry.Plane.Metric.Field.Constant
meta import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector

/-! # Actual original edge and vertex readings on a triangle with a generated boundary cut -/

namespace TestPurelib.Geometry.VerticalPolygon.Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The middle vertex abscissa cuts the nonincident source edge. -/
private def chart : Triangle := ⟨⟨0, 2⟩, ⟨3, 0⟩, ⟨5, 4⟩, by decide +kernel⟩

/-- An actual non-axis triangle retains one exactly zero split join and its three signed original vertices. -/
private def readbacks : Bool :=
  match Region.prepare chart.boundaryLoop with
  | .ready region =>
    let metric := Field.constant (Gram.ofCoefficients 1 0 2)
    match region.preparePeriod metric 0 with
    | .ready sources =>
      let observed := Region.PeriodObservation.observe sources 1 2
      let grouped := Triangle.readBoundary (triangle := chart) observed
      let matching := region.exteriorClockBijection
      let indices := List.ofFn fun index : Fin region.triangles.sourceTransitions.length => index
      let labels := fun index => (chart.sourceEdgePositions region index).val
      let slot := fun index => (region.surface.exteriorTransitions.get (matching.forward index)).1
      let splits := indices.filter fun index => decide ((labels index).1 = (labels index).2)
      let checkSplit := fun index =>
        if joined : (labels index).1 = (labels index).2 then
          have exactReading : observed.cornerAtInTurns (slot index) = 0 :=
            chart.cornerAtInTurns_eq_zero_of_samePosition region observed index joined
          let checked : {value : Rational // value = 0} := ⟨observed.cornerAtInTurns (slot index), exactReading⟩
          decide (checked.val = 0)
        else false
      let checkVertex := fun vertex =>
        let selected := indices.filter fun index => decide
          ((labels index).1 = Corner.previousPosition vertex ∧ (labels index).2 = vertex)
        match selected with
        | [index] =>
          let actual := chart.cornerAtVertex region observed vertex
          have readback : grouped.corner vertex = actual :=
            Triangle.readBoundary_corner (triangle := chart) observed vertex
          let checked : {value : Rational // value = actual} := ⟨grouped.corner vertex, readback⟩
          decide (index = (chart.sourceVertex region vertex).val ∧
            checked.val = actual ∧ actual = observed.cornerAtInTurns (slot index) ∧ 0 < checked.val)
        | _ => false
      decide (indices.length = 4 ∧ splits.length = 1 ∧ observed.areaInTurns = 0 ∧
        grouped.side 0 + grouped.side 1 + grouped.side 2 = observed.totals.smooth / observed.period ∧
        grouped.corner 0 + grouped.corner 1 + grouped.corner 2 = observed.totals.corners / observed.period) &&
        splits.all checkSplit && (List.ofFn fun vertex : Fin 3 => vertex).all checkVertex
    | _ => false
  | _ => false

#guard readbacks

end TestPurelib.Geometry.VerticalPolygon.Boundary
