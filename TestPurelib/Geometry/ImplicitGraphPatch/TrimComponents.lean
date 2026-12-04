module

import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleComponents
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingComponents
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleComponents
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingComponents

/-! # Two disconnected original trim components on the same curved implicit graph -/

namespace TestPurelib.Geometry.ImplicitGraphPatch.TrimComponents

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Patch.Trim (ChartArc)
open Patch.Trim.Boundary (Reading ReadingRequest SolveDirection)
open Purelib.Integration.Partition renaming Interval → ClockCell

/-- Both actual curved graph branches have squared height equal to one plus the first coordinate over 128. -/
private def equation : Sparse Rational 3 :=
  let z : Sparse Rational 3 := Sparse.atom 2
  let x : Sparse Rational 3 := Sparse.atom 0
  (z.mul z).sub ((Sparse.constant 1).add ((Sparse.constant (1 / 128 : Rational)).mul x))

/-- The same original ambient cutter translates its circular footprint with the original height. -/
private def trim : Sparse Rational 3 :=
  let x : Sparse Rational 3 := Sparse.atom 0
  let y : Sparse Rational 3 := Sparse.atom 1
  let z : Sparse Rational 3 := Sparse.atom 2
  let yShift := y.sub ((Sparse.constant (1 / 2 : Rational)).mul z)
  ((x.mul x).add (yShift.mul yShift)).sub (Sparse.constant (1 / 8))

/-- The original height intervals isolate the two opposite signed graph branches. -/
private def height (index : Fin 16) : Bounds :=
  if index.val < 8 then ⟨-65 / 64, -63 / 64, by decide +kernel⟩
  else ⟨63 / 64, 65 / 64, by decide +kernel⟩

/-- The first lower side interval of each original footprint. -/
private def left : Bounds := ⟨-1 / 2, -1 / 8, by decide +kernel⟩

/-- The horizontal central interval of each original footprint. -/
private def across : Bounds := ⟨-1 / 8, 1 / 8, by decide +kernel⟩

/-- The first upper side interval of each original footprint. -/
private def right : Bounds := ⟨1 / 8, 1 / 2, by decide +kernel⟩

/-- The second lower side interval relative to each component's original center. -/
private def below : Bounds := ⟨-1 / 2, -1 / 32, by decide +kernel⟩

/-- The vertical central interval relative to each component's original center. -/
private def middle : Bounds := ⟨-1 / 32, 1 / 32, by decide +kernel⟩

/-- The second upper side interval relative to each component's original center. -/
private def above : Bounds := ⟨1 / 32, 1 / 2, by decide +kernel⟩

/-- Keep the exact original eight surrounding boxes in each of the two disjoint bands. -/
private def rectangle (index : Fin 16) : Bounds × Bounds :=
  match index.val % 8 with
  | 0 => (left, below)
  | 1 => (across, below)
  | 2 => (right, below)
  | 3 => (right, middle)
  | 4 => (right, above)
  | 5 => (across, above)
  | 6 => (left, above)
  | _ => (left, middle)

/-- Translate only the original second-coordinate footprint, keeping the common graph height. -/
private def chartBox (index : Fin 16) : Box :=
  let spans := rectangle index
  let center : Rational := if index.val < 8 then -1 / 2 else 1 / 2
  ⟨fun coordinate =>
    if coordinate = 0 then spans.1
    else if coordinate = 1 then
      ⟨spans.2.lower + center, spans.2.upper + center,
        Arithmetic.add_le_add_direct spans.2.valid le_rfl⟩
    else height index⟩

/-- Horizontal sweeps solve the second coordinate and vertical sweeps solve the first. -/
private def pivot (index : Fin 16) : Fin 3 :=
  if index.val % 8 = 1 ∨ index.val % 8 = 5 then 1 else 0

/-- The selected original trim pivot is transverse to the height. -/
private theorem pivot_ne_height (index : Fin 16) : pivot index ≠ 2 := by
  unfold pivot
  split <;> decide +kernel

/-- The four opposite-wall charts read the same original varying face brackets. -/
private def sideChart {index : Fin 16} (patch : Patch equation (chartBox index) 2) :
    Option (ChartArc equation trim) := do
  let tests := Patch.TrimCell.Tests.ofHeights patch trim (pivot index) (pivot_ne_height index)
    (fun _ => height index) (fun _ => by change (height index).Refines (height index); exact ⟨le_rfl, le_rfl⟩)
  let .crossed crossing := tests.check | none
  let .ready arc := crossing.inspectArc 4 | none
  let .finished lowerSpan _ lower := (arc.ports false).2.refine 4 3 | none
  let .finished upperSpan _ upper := (arc.ports true).2.refine 4 3 | none
  return ChartArc.ofCrossing ((arc.setPort false ⟨lowerSpan, lower⟩).setPort true ⟨upperSpan, upper⟩)

/-- The four corner charts retain both original adjacent wall crossings and their direction. -/
private def cornerChart {index : Fin 16} (patch : Patch equation (chartBox index) 2) :
    Option (ChartArc equation trim) := do
  let .observed _ _ walls := (Patch.Trim.Boundary.inspect patch trim 4).2 | none
  let .crossed crossing := walls.inspectAdjacent | none
  let .finished _ _ first := crossing.first.bracket.refine 4 4 | none
  let .finished _ _ last := crossing.last.bracket.refine 4 4 | none
  let .oriented directed := crossing.inspectDirection first last | none
  return ChartArc.ofAdjacent directed

/-- Admit each original occurrence in its actual two-oval footprint. -/
private def inspectChart (index : Fin 16) : Option (ChartArc equation trim) := do
  let .certified patch _ := Patch.inspect equation (chartBox index) 2 | none
  if index.val % 2 = 0 then cornerChart patch else sideChart patch

/-- Read the first failed refinement's actual original clock tag and remaining steps. -/
private def stoppedAt {box : Box} {normal : Fin 3} {patch : Patch equation box normal}
    {firstClock : Bool} {direction : SolveDirection patch trim firstClock}
    {request : ReadingRequest patch trim} {solve : Bounds} {cells : List ClockCell} :
    Reading direction request solve cells → Option (Rational × Nat)
  | .done => none
  | .next _ rest => stoppedAt rest
  | .stopped (cell := cell) (.refinement (remaining := remaining) ..) => some (cell.start, remaining)
  | .stopped (.endpoints ..) => none

/-- Both actual contours use all sixteen original rows and one independent common-projection polygon region. -/
private def checkedComponents : Bool := Id.run do
  let rows := DependentVector.ofFn inspectChart
  let .valid admitted := Check.check (fun index : Fin 16 => (rows.get index).isSome = true) | return false
  let bank (index : Fin 16) := (rows.get index).get (admitted index)
  let attempts := ChartArc.inspectFaces bank
  let .ready closed := ChartArc.checkClosedFromFaces attempts | return false
  let period := Quadrature.build 2
  let ⟨blockedRows, refinement⟩ := closed.inspectBoundaryBank period 1 4 3
  let .unresolved blocked _ := refinement | return false
  let ⟨observed, outcome⟩ := closed.inspectBoundaryBank period 1 4 1
  let .ready total := outcome | return false
  let [first, last] := observed.decomposition.components | return false
  let before := total.orbitTotal first.orbit
  let after := total.orbitTotal last.orbit
  have _angular := total.angular_components
  have _connection := total.connection_components
  have _geodesic := total.geodesic_components
  have _terminal := total.terminalGeodesic_components
  have _terminalConnection := total.terminalConnection_components
  let .prepared _ _ (.ready region) := closed.preparePolygons observed.decomposition | return false
  let ⟨_, .ready tangents⟩ := closed.inspectTangentBank observed.decomposition region 4 | return false
  have _winding := tangents.winding.exteriorWinding tangents.accepted
  have _exactOriginal := tangents.euler_eq
  return decide (blocked.val = 2 ∧ stoppedAt (blockedRows.rows.get blocked).reading = some (59 / 256, 2) ∧
    first.orbit.length = 8 ∧ last.orbit.length = 8 ∧
    first.orbit.nodes.map Fin.val = [0, 7, 6, 5, 4, 3, 2, 1] ∧
    last.orbit.nodes.map Fin.val = [8, 9, 10, 11, 12, 13, 14, 15] ∧
    region.triangles.mesh.triangulation.eulerCharacteristic = 2 ∧ tangents.turn.winding = 2 ∧
    tangents.turn.direction.value.re = 1 ∧ tangents.turn.direction.value.im = 0 ∧
    0 < before.terms.geodesic ∧ 0 < after.terms.geodesic ∧
    total.terms.angular = before.terms.angular + after.terms.angular ∧
    total.terms.geodesic = before.terms.geodesic + after.terms.geodesic ∧
    total.terms.connection = 0 ∧ total.terminalConnection = 0 ∧
    total.terminalGeodesic = before.terminalGeodesic + after.terminalGeodesic)

#guard checkedComponents

end TestPurelib.Geometry.ImplicitGraphPatch.TrimComponents
