module

import Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.Reading
import Purelib.Examples.Geometry.GraphStrip.LineParabola.Comparison
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Preparation
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Whole-region Gauss–Bonnet for the original varying conformal irrational crossing -/

namespace TestPurelib.Geometry.GraphStripLineParabolaEuler

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open UpperCrossing (Cut)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Examples.Geometry.GraphStrip
open Purelib.Examples.Geometry.GraphStrip.LineParabola
open Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler
open Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler
open Purelib.Approximation.Gaussian.Observation (Request)

/-- The actual physical fibres at the two original walls retain nonconstant curvature. -/
example : physicalFibre 0 = 3 / 4 ∧ physicalFibre 1 = 3 / 16 := by
  rw [physicalFibre_read 0 (by decide +kernel), physicalFibre_read 1 (by decide +kernel)]
  unfold FirstAxis.fibre
  rw [Topology.height_endpoints.1, Topology.height_endpoints.2]
  decide +kernel

/-- The original square-conformal reading pays the independently checked Euler characteristic of one. -/
example (request : Request) :
    ((Euler.requestReading request).reading.normalized - 1) ^ 2 < request.targetSq := by
  have paid := (Euler.requestReading request).paid
  rw [Topology.euler] at paid
  exact paid

/-- Exhausting the original bracket and clock at depth zero retains the numerical shortfall. -/
example : (Euler.attempt ⟨1 / 1024, by decide +kernel⟩ 0).Unresolved := by
  apply Euler.attempt_unresolved
  decide +kernel

/-- An actual retained original line tag reads the same directed exterior occurrence. -/
example (depth : Nat) (cell : Purelib.Integration.Partition.Interval) (member : cell ∈ (atDepth depth).leftClock) :
    let candidate := cut depth
    let time := (candidate.marker - cell.start) / candidate.marker
    extent.Contains time ∧ Topology.edge candidate ⟨3, 4⟩ time =
      ⟨cell.start, Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.ordinate line cell.start⟩ :=
  (atDepth depth).line_tag member

/-- An independently proposed narrower rational bracket of the actual same two original arcs. -/
private def proposed : Bounds := ⟨49 / 80, 5 / 8, by decide +kernel⟩

/-- Retain both original ordinate evaluations of the independent proposal. -/
private opaque inspection : UpperCrossing.Preparation extent line parabola proposed :=
  UpperCrossing.prepare extent line parabola proposed

/-- The placement and endpoint signs are computed on the same original rational expressions. -/
private theorem proposed_signs :
    proposed.Refines extent ∧ heightDifference line parabola proposed.lower < 0 ∧
      0 < heightDifference line parabola proposed.upper := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · rw [difference]
    decide +kernel
  · rw [difference]
    decide +kernel

/-- The exact endpoint comparison certifies the given proposal. -/
private theorem accepted : inspection.Accepted :=
  (UpperCrossing.Preparation.accepted_iff inspection).mpr proposed_signs

/-- A distinct original crossing owner keeps the second proposal as its initial bracket. -/
private def independent : UpperCrossing extent line parabola :=
  UpperCrossing.Preparation.crossing inspection accepted crossing.defined crossing.increasing

/-- The independently accepted proposal survives the preparation at its exact original endpoints. -/
private theorem independent_interval : (independent.bracket 0).interval = proposed := by
  rw [independent.bracket_zero]
  exact UpperCrossing.Preparation.crossing_interval inspection accepted crossing.defined crossing.increasing

/-- Read the second candidate at its own actual midpoint rather than a reused depth of the first source. -/
private def independentCut : Cut independent := Cut.atDepth independent 0

/-- The independently retained midpoint uses its own initial depth. -/
private theorem independentCut_depth : independentCut.depth = 0 :=
  Cut.atDepth_depth independent 0

/-- The fixed matched comparison keeps its real common physical and angle clocks. -/
private def compared : BracketComparison (cut 0) independentCut (extra := 1 / 4) (by decide +kernel) :=
  BracketComparison.observe (cut 0) independentCut 1 (Quadrature.build 1)
    (extra := 1 / 4) (by decide +kernel)

/-- The two retained bracket intervals have distinct widths and both carry the unique crossing. -/
example : (crossing.bracket (cut 0).depth).interval.width ≠
    (independent.bracket independentCut.depth).interval.width := by
  rw [cut_depth, bracket_width, independentCut_depth, independent_interval]
  decide +kernel

/-- The two original candidates use genuinely different rational markers. -/
example : (cut 0).marker ≠ independentCut.marker := by
  change (Cut.atDepth crossing 0).marker ≠ (Cut.atDepth independent 0).marker
  rw [Cut.atDepth_marker, Cut.atDepth_marker, crossing.bracket_zero, crossing_initial_interval, independent_interval]
  decide +kernel

/-- The independently prepared marker lies in the topological reference's strictly interior original interval. -/
private theorem independent_inside : (crossing.bracket 0).interval.Contains independentCut.marker := by
  have there := independentCut.inside
  rw [independentCut_depth, independent_interval] at there
  rw [crossing.bracket_zero, crossing_initial_interval]
  exact ⟨(by decide +kernel : initial.lower ≤ proposed.lower).trans there.1,
    there.2.trans (by decide +kernel : proposed.upper ≤ initial.upper)⟩

/-- The original first marker also lies in the actual topological reference interval. -/
private theorem first_inside : (crossing.bracket 0).interval.Contains (cut 0).marker := by
  have there := (cut 0).inside
  rw [cut_depth] at there
  exact there

/-- Both actual transported face families cover the same region and share the checked Euler count of one. -/
example (point : Canonical) :
    ((∃ face, Topology.InPhysicalFace (Topology.atMarker (cut 0) first_inside) face point) ↔
      ∃ face, Topology.InPhysicalFace (Topology.atMarker independentCut independent_inside) face point) ∧
      UpperEnvelope.triangulation.eulerCharacteristic = 1 :=
  ⟨Topology.atMarkers_cover (cut 0) independentCut first_inside independent_inside point, Topology.euler⟩

/-- The second prepared marker retains the original incoming parabola and outgoing line occurrence. -/
example :
    let original := Topology.atMarker independentCut independent_inside
    let point : Canonical := ⟨independentCut.marker, Topology.height independentCut.marker⟩
    Topology.edge original ⟨2, 3⟩ 1 = point ∧ Topology.edge original ⟨3, 4⟩ 0 = point :=
  Topology.atMarker_meeting independentCut independent_inside

/-- The quantitative comparison pays the combined squared discrepancy without materializing its adaptive mesh. -/
example :
    ((compared.area.first.total + compared.leftSmooth + compared.leftCorner) -
      (compared.area.last.total + compared.rightSmooth + compared.rightCorner)) ^ 2 < 1 := by
  let request : Request := ⟨1, by decide +kernel⟩
  apply compared.paid request
  have allowed := BracketComparison.observe_allowance_le (cut 0) independentCut 1 (Quadrature.build 1)
    (extra := 1 / 4) (by decide +kernel)
  change compared.allowance ≤ _ at allowed
  rw [cut_depth, bracket_width, independentCut_depth, independent_interval] at allowed
  have ceiling : compared.allowance ≤ 9 / 10 :=
    allowed.trans (by decide +kernel)
  exact (Arithmetic.pow_le_pow_direct compared.allowance_nonnegative ceiling 2).trans_lt (by decide +kernel)

end TestPurelib.Geometry.GraphStripLineParabolaEuler
