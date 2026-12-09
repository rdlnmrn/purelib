module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period
public import Purelib.Geometry.Rational.Polygon.Vertical.Period.SourceBoundary.Clock
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # Original directed triangle edges and their retained normalized polygon readings -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_ite_eq sumFin_bijection)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodObservation PeriodSources)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Integration.Partition renaming Interval → Cell

variable {triangle : Triangle} {region : Region triangle.boundaryLoop}
  {metric : Field} {metricDepth periodDepth nativeDepth : Nat}
  {sources : PeriodSources region metric metricDepth}

/-- Read the original bounded triangle position from an input edge occurrence. -/
private def edgePosition (triangle : Triangle) (edge : Edge)
    (original : edge ∈ edges triangle.boundaryLoop 0) :
    {position : Fin 3 // edge = triangle.boundaryEdge position} := by
  have retained : edge = triangle.boundaryEdge 0 ∨ edge = triangle.boundaryEdge 1 ∨
      edge = triangle.boundaryEdge 2 := by
    rw [triangle.boundaryLoop_edges] at original
    rcases Membership.mem_cons.mp original with head | tail
    · exact .inl head
    rcases Membership.mem_cons.mp tail with head | tail
    · exact .inr (.inl head)
    rcases Membership.mem_cons.mp tail with head | empty
    · exact .inr (.inr head)
    · cases empty
  have within : edge.position < 3 := by
    rcases retained with first | second | third
    · rw [first]; exact Nat.zero_lt_succ _
    · rw [second]; exact (by decide +kernel : 1 < 3)
    · rw [third]; exact (by decide +kernel : 2 < 3)
  refine ⟨⟨edge.position, within⟩, ?_⟩
  rcases retained with first | second | third
  · subst edge; rfl
  · subst edge; rfl
  · subst edge; rfl

/-- The two original directed edges of a retained source-clock transition.

The executable bounded positions are the original input edge labels. Their
readback preserves the entire directed occurrence, including both vertices.
-/
public def sourceEdgePositions (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (index : Fin region.triangles.sourceTransitions.length) :
    let pair := region.triangles.sourceTransitions.get index
    {positions : Fin 3 × Fin 3 //
      pair.1.edge = triangle.boundaryEdge positions.1 ∧ pair.2.edge = triangle.boundaryEdge positions.2} := by
  dsimp only
  have old := region.triangles.sourceTransition_edges index
  rw [region.sweep.edges_eq] at old
  let pair := region.triangles.sourceTransitions.get index
  let first := triangle.edgePosition pair.1.edge old.1
  let last := triangle.edgePosition pair.2.edge old.2
  exact ⟨(first.val, last.val), first.property, last.property⟩

/-- A same-edge source-clock transition has zero original observed turn at its actual matched slot. -/
public theorem cornerAtInTurns_eq_zero_of_samePosition (triangle : Triangle)
    (region : Region triangle.boundaryLoop) {sources : PeriodSources region metric metricDepth}
    (observed : PeriodObservation sources periodDepth nativeDepth)
    (index : Fin region.triangles.sourceTransitions.length)
    (same : (triangle.sourceEdgePositions region index).val.1 = (triangle.sourceEdgePositions region index).val.2) :
    observed.cornerAtInTurns
      (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1 = 0 := by
  let positions := triangle.sourceEdgePositions region index
  exact observed.cornerAtInTurns_eq_zero_of_sameEdge index
    (positions.property.1.trans ((congrArg triangle.boundaryEdge same).trans positions.property.2.symm))

/-- The original vertex selects the actual exterior slot of its directed input-edge transition. -/
@[expose] public def vertexCornerSlot (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (vertex : Fin 3) : Fin region.triangles.mesh.triangulation.boundary.length :=
  let source := triangle.sourceVertex region vertex
  (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward source.val)).1

/-- Read the actual normalized turn at the original vertex's directed edge transition.

The positive source blocks select the incoming and outgoing original
edges. The checked exterior matching supplies their actual original
observation slot and excludes inserted same-edge joins.
-/
public def cornerAtVertex (triangle : Triangle) (region : Region triangle.boundaryLoop)
    {sources : PeriodSources region metric metricDepth} (observed : PeriodObservation sources periodDepth nativeDepth)
    (vertex : Fin 3) : Rational :=
  observed.cornerAtInTurns (triangle.vertexCornerSlot region vertex)

/-- The normalized original vertex turn uses the same selected exterior slot. -/
public theorem cornerAtVertex_readback (triangle : Triangle) (region : Region triangle.boundaryLoop)
    {sources : PeriodSources region metric metricDepth} (observed : PeriodObservation sources periodDepth nativeDepth)
    (vertex : Fin 3) :
    triangle.cornerAtVertex region observed vertex =
      observed.cornerAtInTurns (triangle.vertexCornerSlot region vertex) := by
  unfold cornerAtVertex
  rfl

set_option genInjectivity false in
/-- One actual generated boundary slot's normalized values with original source labels. -/
private structure SlotReading where
  /-- The original outgoing triangle edge that contains the incoming slot. -/
  edge : Fin 3
  /-- The original vertex following the containing triangle edge. -/
  vertex : Fin 3
  /-- The exact normalized smooth contribution of the actual slot. -/
  smooth : Rational
  /-- The exact normalized corner after that same actual slot. -/
  corner : Rational

/-- Read each actual slot once, retaining its original source edge and following vertex labels. -/
private def slotReadings (triangle : Triangle) (region : Region triangle.boundaryLoop)
    {sources : PeriodSources region metric metricDepth} (observed : PeriodObservation sources periodDepth nativeDepth) :
    List SlotReading :=
  let matching := region.exteriorClockBijection
  List.ofFn fun index : Fin region.surface.exteriorTransitions.length =>
    let slot := (region.surface.exteriorTransitions.get index).1
    let edge := (triangle.sourceEdgePositions region (matching.backward index)).val.1
    ⟨edge, Corner.nextPosition edge, observed.smoothAtInTurns slot, observed.cornerAtInTurns slot⟩

/-- Sum just the displayed rows at one original bounded triangle position. -/
private def grouped {Row : Type} (label : Row → Fin 3) (value : Row → Rational)
    (rows : List Row) (position : Fin 3) : Rational :=
  (rows.map fun row => if label row = position then value row else 0).sum

/-- The three exact original position groups partition the whole displayed sum. -/
private theorem grouped_sum {Row : Type} (label : Row → Fin 3) (value : Row → Rational)
    (rows : List Row) :
    grouped label value rows 0 + grouped label value rows 1 + grouped label value rows 2 = (rows.map value).sum := by
  induction rows with
  | nil => rfl
  | cons head tail previous =>
    let contribution (position : Fin 3) := if label head = position then value head else 0
    have selected : contribution 0 + contribution 1 + contribution 2 = value head := by
      dsimp only [contribution]
      rcases Purelib.Data.Fin.Cases.three (label head) with first | second | third
      · rw [first, ite_eq_left rfl, ite_eq_right (by decide +kernel : (0 : Fin 3) ≠ 1),
          ite_eq_right (by decide +kernel : (0 : Fin 3) ≠ 2)]
        ring1
      · rw [second, ite_eq_left rfl, ite_eq_right (by decide +kernel : (1 : Fin 3) ≠ 0),
          ite_eq_right (by decide +kernel : (1 : Fin 3) ≠ 2)]
        ring1
      · rw [third, ite_eq_left rfl, ite_eq_right (by decide +kernel : (2 : Fin 3) ≠ 0),
          ite_eq_right (by decide +kernel : (2 : Fin 3) ≠ 1)]
        ring1
    change (contribution 0 + grouped label value tail 0) + (contribution 1 + grouped label value tail 1) +
      (contribution 2 + grouped label value tail 2) = value head + (tail.map value).sum
    calc
      _ = (contribution 0 + contribution 1 + contribution 2) +
           (grouped label value tail 0 + grouped label value tail 1 + grouped label value tail 2) := by ring1
      _ = _ := by rw [selected, previous]

set_option genInjectivity false in
/-- Observed smooth sides and original vertex turns on the three directed chart edges.

The original observation fixes the area, metric, grids and period. These
readings partition its actual original boundary slots by their certified
input clock labels. Same-edge subdivision corners vanish exactly.
-/
public structure BoundaryReading (observed : PeriodObservation sources periodDepth nativeDepth) where
  /-- Smooth sums of all observed slots on each original outgoing edge. -/
  side : Fin 3 → Rational
  /-- Original signed corner contributions grouped at the corresponding original vertex. -/
  corner : Fin 3 → Rational
  /-- All three original edge groups reproduce the original normalized smooth term. -/
  side_sum : side 0 + side 1 + side 2 = observed.totals.smooth / observed.period
  /-- All three original vertex groups reproduce the original normalized corner term. -/
  corner_sum : corner 0 + corner 1 + corner 2 = observed.totals.corners / observed.period

/-- Group the cached original normalized slot and turn observations by the three input positions. -/
public def readBoundary (observed : PeriodObservation sources periodDepth nativeDepth) :
    BoundaryReading observed := by
  let rows := triangle.slotReadings region observed
  let smooth := grouped SlotReading.edge SlotReading.smooth rows
  let corner := grouped SlotReading.vertex SlotReading.corner rows
  have smoothReadback :
      rows.map SlotReading.smooth =
        (region.surface.exteriorTransitions.map Prod.fst).map observed.smoothAtInTurns := by
    dsimp only [rows, slotReadings]
    rw [OfFn.Basic.map_ofFn, Map.map_map]
    exact OfFn.Basic.ofFn_map_cast region.surface.exteriorTransitions rfl
      (fun pair => observed.smoothAtInTurns pair.1)
  have cornerReadback :
      rows.map SlotReading.corner =
        (region.surface.exteriorTransitions.map Prod.fst).map observed.cornerAtInTurns := by
    dsimp only [rows, slotReadings]
    rw [OfFn.Basic.map_ofFn, Map.map_map]
    exact OfFn.Basic.ofFn_map_cast region.surface.exteriorTransitions rfl
      (fun pair => observed.cornerAtInTurns pair.1)
  refine ⟨smooth, corner, ?_, ?_⟩
  · change grouped _ _ rows 0 + grouped _ _ rows 1 + grouped _ _ rows 2 = _
    rw [grouped_sum, smoothReadback, region.surface.exteriorTransitions_first]
    exact observed.smoothAtInTurns_sum
  · change grouped _ _ rows 0 + grouped _ _ rows 1 + grouped _ _ rows 2 = _
    rw [grouped_sum, cornerReadback, region.surface.exteriorTransitions_first]
    exact observed.cornerAtInTurns_sum

/-- Both finite folds use the same original indexed occurrences and rational addition. -/
private theorem finiteSum {count : Nat} (values : Fin count → Rational) :
    (List.ofFn values).sum = sumFin values := by
  induction count with
  | zero => rfl
  | succ count tail =>
    rw [OfFn.Basic.ofFn_succ, sumFin_succ]
    exact congrArg (fun rest => values 0 + rest) (tail (fun index => values index.succ))

/-- Reindex an original directed side's observed smooth sum by its retained source segment occurrences.

The exterior bijection selects the actual half-side observations in the
original input order. Every source occurrence remains at its actual bounded
index, and only the exact matching original edge position contributes.
-/
public theorem readBoundary_side_source (observed : PeriodObservation sources periodDepth nativeDepth)
    (position : Fin 3) :
    (readBoundary (triangle := triangle) observed).side position =
      (List.ofFn fun index : Fin region.triangles.sourceTransitions.length =>
        if (triangle.sourceEdgePositions region index).val.1 = position then
          observed.smoothAtInTurns
            (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
        else 0).sum := by
  let matching := region.exteriorClockBijection
  let actual (index : Fin region.surface.exteriorTransitions.length) :=
    if (triangle.sourceEdgePositions region (matching.backward index)).val.1 = position then
      observed.smoothAtInTurns (region.surface.exteriorTransitions.get index).1
    else 0
  let original (index : Fin region.triangles.sourceTransitions.length) :=
    if (triangle.sourceEdgePositions region index).val.1 = position then
      observed.smoothAtInTurns (region.surface.exteriorTransitions.get (matching.forward index)).1
    else 0
  change grouped SlotReading.edge SlotReading.smooth (triangle.slotReadings region observed) position =
    (List.ofFn original).sum
  unfold grouped slotReadings
  rw [OfFn.Basic.map_ofFn]
  change (List.ofFn actual).sum = (List.ofFn original).sum
  rw [finiteSum, finiteSum]
  refine (sumFin_bijection matching actual).symm.trans (sumFin_congr fun index => ?_)
  dsimp only [actual, original]
  rw [matching.backward_forward]

/-- Retain both original half-side clock banks from every source piece on the same forward triangle side. -/
@[expose] public def mappedSideCells (observed : PeriodObservation sources periodDepth nativeDepth)
    (position : Fin 3) : List Cell :=
  (triangle.boundaryEdge position).mappedCells region.sweep.axis.coordinates region.triangles.events observed.clock

/-- The original side's actual mapped cells cover its complete directed unit clock in order. -/
public theorem mappedSideCells_chain (observed : PeriodObservation sources periodDepth nativeDepth)
    (position : Fin 3) : Cell.Chain 0 1 (mappedSideCells (triangle := triangle) observed position) :=
  (triangle.boundaryEdge position).mappedCells_chain
    region.sweep.axis.coordinates region.triangles.events observed.clock

/-- The retained original directed mesh has only forward cells with width at most the observed native mesh step. -/
public theorem mappedSideCells_width (observed : PeriodObservation sources periodDepth nativeDepth)
    (position : Fin 3) {cell : Cell} (member : cell ∈ mappedSideCells (triangle := triangle) observed position) :
    cell.start ≤ cell.finish ∧ cell.signedLength ≤ (1 / 2 : Rational) ^ nativeDepth := by
  have bound := (triangle.boundaryEdge position).mappedCells_width
    region.sweep.axis.coordinates region.triangles.events observed.clock member
  rw [observed.nativeDepth_eq] at bound
  exact bound

/-- The grouped original vertex value is its one retained actual corner observation.

Every other actual occurrence in the same vertex group is a same-edge
clock subdivision. Its original observed turn is exactly zero.
-/
public theorem readBoundary_corner (observed : PeriodObservation sources periodDepth nativeDepth)
    (vertex : Fin 3) :
    (readBoundary (triangle := triangle) observed).corner vertex = triangle.cornerAtVertex region observed vertex := by
  let matching := region.exteriorClockBijection
  let original := triangle.sourceVertex region vertex
  let chosen := matching.forward original.val
  let label (index : Fin region.surface.exteriorTransitions.length) :=
    Corner.nextPosition (triangle.sourceEdgePositions region (matching.backward index)).val.1
  let value (index : Fin region.surface.exteriorTransitions.length) :=
    observed.cornerAtInTurns (region.surface.exteriorTransitions.get index).1
  let term (index : Fin region.surface.exteriorTransitions.length) :=
    if label index = vertex then value index else 0
  have incomingLabel (index : Fin region.triangles.sourceTransitions.length) :
      (triangle.sourceEdgePositions region index).val.1.val =
        (region.triangles.sourceTransitions.get index).1.edge.position :=
    (congrArg Edge.position (triangle.sourceEdgePositions region index).property.1).symm
  have labelAt (index : Fin region.triangles.sourceTransitions.length) (atVertex : Fin 3)
      (incoming : (region.triangles.sourceTransitions.get index).1.edge.position =
        (Corner.previousPosition atVertex).val) :
      Corner.nextPosition (triangle.sourceEdgePositions region index).val.1 = atVertex :=
    (congrArg Corner.nextPosition (Fin.ext ((incomingLabel index).trans incoming))).trans
      (Corner.next_previous_position atVertex)
  have chosenLabel : label chosen = vertex := by
    dsimp only [label, chosen]
    rw [matching.backward_forward]
    exact labelAt original.val vertex original.property.1.1
  have comparison (index : Fin region.surface.exteriorTransitions.length) :
      term index = if index = chosen then value index else 0 := by
    by_cases selected : index = chosen
    · subst index
      dsimp only [term]
      rw [ite_eq_left chosenLabel, ite_eq_left rfl]
    · by_cases belongs : label index = vertex
      · let source := matching.backward index
        have classification := triangle.sourceTransition_same_or_vertex region source
        rcases classification with sameEdge | ⟨other, incoming, outgoing⟩
        · have zero := observed.cornerAtInTurns_eq_zero_of_sameEdge source sameEdge
          change observed.cornerAtInTurns (region.surface.exteriorTransitions.get (matching.forward source)).1 =
            0 at zero
          dsimp only [source] at zero
          rw [matching.forward_backward] at zero
          dsimp only [term, value]
          rw [ite_eq_left belongs, ite_eq_right selected]
          exact zero
        · have sameVertex : other = vertex := (labelAt source other incoming).symm.trans belongs
          subst other
          have originalIndex := original.property.2 source ⟨incoming, outgoing⟩
          have same := congrArg matching.forward originalIndex
          change matching.forward (matching.backward index) = chosen at same
          rw [matching.forward_backward] at same
          exact False.elim (selected same)
      · dsimp only [term]
        rw [ite_eq_right belongs, ite_eq_right selected]
  change grouped SlotReading.vertex SlotReading.corner (triangle.slotReadings region observed) vertex = value chosen
  unfold grouped slotReadings
  rw [OfFn.Basic.map_ofFn]
  change (List.ofFn term).sum = value chosen
  rw [finiteSum]
  exact (sumFin_congr comparison).trans (sumFin_ite_eq chosen value)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
