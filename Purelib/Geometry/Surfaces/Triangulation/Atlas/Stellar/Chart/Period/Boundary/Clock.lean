module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period.Boundary
public import Purelib.Geometry.Rational.Polygon.Vertical.Period.SourceBoundary.Clock.Reading
-- Use the exact body of the original side's mapped chain.
-- Reduce the original observation to its exact normalized native smooth reading.
import Purelib.Geometry.Rational.Polygon.Vertical.Period
-- Reduce the original triangle loop and its retained directed edge labels.
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Period
import Purelib.Integration.Partition.Length
import Purelib.Data.List.Append
import Purelib.Data.List.Filter
import Purelib.Data.List.Fold
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Paid affine-clock readback of an original chart triangle edge -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Rational.Polygon.Vertical.Region (PeriodObservation PeriodSources)
open Purelib.Integration.Partition renaming Interval → Cell

variable {triangle : Triangle} {region : Region triangle.boundaryLoop}
  {metric : Field} {metricDepth periodDepth nativeDepth : Nat}
  {sources : PeriodSources region metric metricDepth}

/-- The original cut pieces of the selected directed triangle edge. -/
private def sidePieces (triangle : Triangle) (region : Region triangle.boundaryLoop) (position : Fin 3) :
    List SourceSegment :=
  (triangle.boundaryEdge position).segments region.sweep.axis.coordinates region.triangles.events

/-- The original labelled source-occurrence sum is the sum on its original directed axis block. -/
private theorem sumSidePieces (triangle : Triangle) (region : Region triangle.boundaryLoop)
    (position : Fin 3) (read : SourceSegment → Rational) :
    (List.ofFn fun index : Fin region.triangles.sourceTransitions.length =>
      if (triangle.sourceEdgePositions region index).val.1 = position then
        read (region.triangles.sourceTransitions.get index).1 else 0).sum =
      ((triangle.sidePieces region position).map read).sum := by
  let transitions := region.triangles.sourceTransitions
  let pieces (side : Fin 3) := triangle.sidePieces region side
  let selected (segment : SourceSegment) := if segment.edge.position = position.val then read segment else 0
  have label (index : Fin transitions.length) :
      (triangle.sourceEdgePositions region index).val.1.val = (transitions.get index).1.edge.position :=
    (congrArg Edge.position (triangle.sourceEdgePositions region index).property.1).symm
  have entries : (List.ofFn fun index : Fin transitions.length =>
      if (triangle.sourceEdgePositions region index).val.1 = position then read (transitions.get index).1 else 0) =
      (transitions.map Prod.fst).map selected := by
    rw [Map.map_map]
    change _ = transitions.map (fun pair => selected pair.1)
    rw [← OfFn.Basic.ofFn_map_cast transitions rfl (fun pair => selected pair.1)]
    apply OfFn.Basic.ofFn_congr
    intro index
    change (if (triangle.sourceEdgePositions region index).val.1 = position then
      read (transitions.get index).1 else 0) = selected (transitions.get index).1
    unfold selected
    rw [← label]
    by_cases same : (triangle.sourceEdgePositions region index).val.1 = position
    · rw [ite_eq_left same, ite_eq_left (congrArg Fin.val same)]
    · rw [ite_eq_right same, ite_eq_right (fun equal => same (Fin.ext equal))]
  have blocks : transitions.map Prod.fst = pieces 0 ++ (pieces 1 ++ pieces 2) := by
    let inComponent (edge : Edge) := decide (edge.component = 0)
    let split (edge : Edge) := edge.segments region.sweep.axis.coordinates region.triangles.events
    have edges := region.sweep.edges_eq.trans triangle.boundaryLoop_edges
    have original := (region.triangles.sourceTransitions_single (show triangle.boundaryLoop.length = 1 from rfl)).trans
      (congrArg (fun directed : List Edge => (directed.filter inComponent).flatMap split) edges)
    have component (side : Fin 3) : inComponent (triangle.boundaryEdge side) = true :=
      decide_eq_true (show (triangle.boundaryEdge side).component = 0 from rfl)
    rw [Filter.filter_cons_of_pos (predicate := inComponent) (component 0),
      Filter.filter_cons_of_pos (predicate := inComponent) (component 1),
      Filter.filter_cons_of_pos (predicate := inComponent) (component 2)] at original
    change transitions.map Prod.fst = pieces 0 ++ (pieces 1 ++ (pieces 2 ++ [])) at original
    rw [Append.append_nil] at original
    exact original
  have block (side : Fin 3) :
      ((pieces side).map selected).sum = if side = position then ((pieces side).map read).sum else 0 := by
    have retains (segment : SourceSegment) (found : segment ∈ pieces side) :
        segment.edge.position = side.val :=
      congrArg Edge.position ((triangle.boundaryEdge side).segments_edge
        region.sweep.axis.coordinates region.triangles.events segment found)
    have each : (pieces side).map selected =
        (pieces side).map (fun segment => if side = position then read segment else 0) := by
      apply Map.map_congr_left
      intro segment found
      unfold selected
      rw [retains segment found]
      by_cases same : side = position
      · rw [ite_eq_left same, ite_eq_left (congrArg Fin.val same)]
      · rw [ite_eq_right same, ite_eq_right (fun equal => same (Fin.ext equal))]
    rw [each]
    by_cases same : side = position
    · rw [ite_eq_left same]
      exact congrArg List.sum (Map.map_congr_left (fun _ _ => ite_eq_left same))
    · rw [ite_eq_right same]
      exact (congrArg List.sum (Map.map_congr_left (fun _ _ => ite_eq_right same))).trans (Rat.Linear.sum_zero _)
  rw [entries, blocks, Map.map_append, Map.map_append,
    Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
    Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, block 0, block 1, block 2]
  rcases Purelib.Data.Fin.Cases.three position with first | second | third
  · rw [first, ite_eq_left rfl, ite_eq_right (by decide +kernel : (1 : Fin 3) ≠ 0),
      ite_eq_right (by decide +kernel : (2 : Fin 3) ≠ 0)]
    ring1
  · rw [second, ite_eq_right (by decide +kernel : (0 : Fin 3) ≠ 1), ite_eq_left rfl,
      ite_eq_right (by decide +kernel : (2 : Fin 3) ≠ 1)]
    ring1
  · rw [third, ite_eq_right (by decide +kernel : (0 : Fin 3) ≠ 2),
      ite_eq_right (by decide +kernel : (1 : Fin 3) ≠ 2), ite_eq_left rfl]
    ring1

/-- Concatenating the original mapped cell blocks adds their exact tagged readings. -/
private theorem taggedBlocks {Item : Type} (cells : Item → List Cell) (read : Rational → Rational) :
    ∀ items : List Item, Cell.taggedReading (items.flatMap cells) read =
      (items.map (fun item => Cell.taggedReading (cells item) read)).sum := by
  intro items
  induction items with
  | nil => rfl
  | cons item rest ih =>
    rw [Flatten.flatMap_cons]
    unfold Cell.taggedReading at ih ⊢
    rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, ih]
    rfl

/-- The original source segment widths are exactly the signed mass of their retained interval chain. -/
private theorem sumWidths : ∀ pieces : List SourceSegment,
    (pieces.map (fun piece => piece.clock.upper - piece.clock.lower)).sum =
      Cell.lengthSum (pieces.map SourceSegment.sourceInterval) := by
  intro pieces
  induction pieces with
  | nil => rfl
  | cons piece rest ih =>
    change piece.clock.upper - piece.clock.lower + (rest.map _).sum =
      piece.clock.upper - piece.clock.lower + Cell.lengthSum (rest.map SourceSegment.sourceInterval)
    rw [ih]

/-- Sum the actual unnormalized smooth observations of the selected original directed side.

The exact exterior bijection reindexes the observed native half-side
banks in original source occurrence order. The edge label selects its
original contiguous source block.
-/
public def nativeSideReading (observed : PeriodObservation sources periodDepth nativeDepth) (position : Fin 3) :
    Rational :=
  (List.ofFn fun index : Fin region.triangles.sourceTransitions.length =>
    if (triangle.sourceEdgePositions region index).val.1 = position then
      sources.jets.smoothAt sources.connection observed.grid observed.clock
        (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
    else 0).sum

/-- The grouped original side value is the exact native sum divided by its retained full-turn denominator. -/
public theorem readBoundary_side_raw (observed : PeriodObservation sources periodDepth nativeDepth)
    (position : Fin 3) :
    (readBoundary (triangle := triangle) observed).side position =
      nativeSideReading (triangle := triangle) observed position / observed.period := by
  let transitions := region.triangles.sourceTransitions
  let tag (index : Fin transitions.length) := (triangle.sourceEdgePositions region index).val.1
  let slot (index : Fin transitions.length) :=
    (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
  let original (index : Fin transitions.length) := if tag index = position then
    sources.jets.smoothAt sources.connection observed.grid observed.clock (slot index) else 0
  rw [readBoundary_side_source]
  change (List.ofFn fun index => if tag index = position then observed.smoothAtInTurns (slot index) else 0).sum =
    (List.ofFn original).sum / observed.period
  have row (index : Fin transitions.length) :
      (if tag index = position then observed.smoothAtInTurns (slot index) else 0) =
        original index / observed.period := by
    unfold original
    by_cases same : tag index = position
    · rw [ite_eq_left same, ite_eq_left same]
      exact observed.smoothAtInTurns_eq (slot index)
    · rw [ite_eq_right same, ite_eq_right same, Fraction.Field.zero_div_direct]
  have fold := Rat.Linear.sum_mul_right original observed.period⁻¹
    (List.ofFn fun i : Fin transitions.length => i)
  simp only [OfFn.Basic.map_ofFn] at fold
  change (List.ofFn (fun index => original index * observed.period⁻¹)).sum =
    (List.ofFn original).sum * observed.period⁻¹ at fold
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact (congrArg List.sum (OfFn.Basic.ofFn_congr fun index => (row index).trans
    (Fraction.Field.div_eq_mul_inv_direct _ _))).trans fold

/-- The raw native side pays the difference to the same affine integrand on its forward mapped chain.

The left tags agree exactly in the original directed triangle clock.
The finite error pays the native derivative weights against the mapped
actual cell widths. The original subsegment widths sum to one.
-/
public theorem nativeSideReading_mapped_error (observed : PeriodObservation sources periodDepth nativeDepth)
    (position : Fin 3) (magnitude : Rational)
    (bounded : ∀ time, 0 ≤ time → time ≤ 1 →
      Fraction.abs (sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge position) time) ≤ magnitude) :
    Fraction.abs (nativeSideReading (triangle := triangle) observed position -
      Cell.taggedReading (mappedSideCells (triangle := triangle) observed position)
        (sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge position))) ≤
      2 * (1 / 2 : Rational) ^ nativeDepth * magnitude := by
  let edge := triangle.boundaryEdge position
  let transitions := region.triangles.sourceTransitions
  let tag (index : Fin transitions.length) := (triangle.sourceEdgePositions region index).val.1
  let segment (index : Fin transitions.length) := (transitions.get index).1
  let slot (index : Fin transitions.length) :=
    (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
  let original (index : Fin transitions.length) := if tag index = position then
    sources.jets.smoothAt sources.connection observed.grid observed.clock (slot index) else 0
  let target := sources.edgeTurningCoefficient observed.grid edge
  let mapped (piece : SourceSegment) := Cell.taggedReading (piece.mappedCells observed.clock) target
  let width (piece : SourceSegment) := piece.clock.upper - piece.clock.lower
  let step := (1 / 2 : Rational) ^ observed.clock.depth
  let cost (piece : SourceSegment) := 2 * step * width piece * magnitude
  let approx (index : Fin transitions.length) := if tag index = position then mapped (segment index) else 0
  let error (index : Fin transitions.length) := if tag index = position then cost (segment index) else 0
  have payment (index : Fin transitions.length) : Fraction.abs (original index - approx index) ≤ error index := by
    dsimp only [original, approx, error]
    by_cases belongs : tag index = position
    · rw [ite_eq_left belongs, ite_eq_left belongs, ite_eq_left belongs]
      have sourceEdge : (segment index).edge = edge :=
        (triangle.sourceEdgePositions region index).property.1.trans (congrArg triangle.boundaryEdge belongs)
      have covered (last : Bool) (time : Rational)
          (inside : Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.span.Contains time) :
          Fraction.abs (sources.edgeTurningCoefficient observed.grid (segment index).edge
            ((segment index).halfParameter last time)) ≤ magnitude := by
        rw [sourceEdge]
        have possible := (segment index).halfParameter_inUnit last inside.1 inside.2
        exact bounded _ possible.1 possible.2
      have paid := sources.sourceSegmentReading_error observed.grid observed.clock index magnitude covered
      change Fraction.abs (sources.jets.smoothAt sources.connection observed.grid observed.clock (slot index) -
        Cell.taggedReading ((segment index).mappedCells observed.clock)
          (sources.edgeTurningCoefficient observed.grid (segment index).edge)) ≤ _ at paid
      rw [sourceEdge] at paid
      exact paid
    · rw [ite_eq_right belongs, ite_eq_right belongs, ite_eq_right belongs]
      decide +kernel
  have paid := Rat.sum_sub_le original approx error (List.ofFn fun index : Fin transitions.length => index)
    (fun index _ => payment index)
  simp only [OfFn.Basic.map_ofFn] at paid
  change Fraction.abs ((List.ofFn original).sum - (List.ofFn approx).sum) ≤ (List.ofFn error).sum at paid
  have mappedRead : (List.ofFn approx).sum =
      Cell.taggedReading (mappedSideCells (triangle := triangle) observed position) target := by
    unfold mappedSideCells Edge.mappedCells
    change (List.ofFn approx).sum = Cell.taggedReading
      ((triangle.sidePieces region position).flatMap (fun piece => piece.mappedCells observed.clock)) target
    exact (sumSidePieces triangle region position mapped).trans
      ((taggedBlocks (fun piece => piece.mappedCells observed.clock) target (triangle.sidePieces region position)).symm)
  have mass : ((triangle.sidePieces region position).map width).sum = 1 :=
    (sumWidths _).trans (((edge.segments_chain region.sweep.axis.coordinates region.triangles.events).lengthSum).trans
      (by decide +kernel : (1 : Rational) - 0 = 1))
  have amount : (List.ofFn error).sum = 2 * (1 / 2 : Rational) ^ nativeDepth * magnitude := by
    rw [sumSidePieces triangle region position cost]
    have pull : ((triangle.sidePieces region position).map cost).sum =
        ((triangle.sidePieces region position).map width).sum * (2 * step * magnitude) := by
      calc
        _ = ((triangle.sidePieces region position).map (fun piece => width piece * (2 * step * magnitude))).sum := by
          exact congrArg List.sum (Map.map_congr_left (fun piece _ => by unfold cost; ring1))
        _ = _ := Rat.Linear.sum_mul_right width (2 * step * magnitude) _
    rw [pull, mass, Fraction.Field.one_mul]
    unfold step
    rw [observed.nativeDepth_eq]
  rw [mappedRead, amount] at paid
  exact paid

/-- A forward exact interval chain bounds each original occurrence by its own retained endpoints. -/
private theorem forwardInside {first final : Rational} {cells : List Cell}
    (chain : Cell.Chain first final cells) (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish) :
    first ≤ final ∧ ∀ cell ∈ cells, first ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ final := by
  induction chain with
  | nil point => exact ⟨le_rfl, fun _ member => nomatch member⟩
  | @cons first middle final tail remaining ih =>
    let head : Cell := ⟨first, middle⟩
    have firstOrdered : first ≤ middle := ordered head List.mem_cons_self
    have rest := ih (fun cell member => ordered cell (List.mem_cons_of_mem head member))
    refine ⟨firstOrdered.trans rest.1, ?_⟩
    intro cell member
    rcases Membership.mem_cons.mp member with immediate | later
    · cases immediate
      exact ⟨le_rfl, firstOrdered, rest.1⟩
    · have actual := rest.2 cell later
      exact ⟨firstOrdered.trans actual.1, actual.2⟩

/-- The raw original directed side reading is within the native-step error of its full affine reference reading.

The same original metric integrand supplies the mapped and direct affine
tags. A magnitude pays the native derivative weights. A slope bound pays
the displacement between original tags with positive overlap.
-/
public theorem nativeSideReading_affine_error (observed : PeriodObservation sources periodDepth nativeDepth)
    (position : Fin 3) (magnitude slope : Rational) (slopeNonnegative : 0 ≤ slope)
    (bounded : ∀ time, 0 ≤ time → time ≤ 1 →
      Fraction.abs (sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge position) time) ≤ magnitude)
    (variation : ∀ first final, 0 ≤ first → first ≤ 1 → 0 ≤ final → final ≤ 1 →
      Fraction.abs (sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge position) first -
        sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge position) final) ≤
        slope * Fraction.abs (first - final)) :
    Fraction.abs (nativeSideReading (triangle := triangle) observed position -
      Cell.taggedReading observed.clock.cells
        (sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge position))) ≤
      2 * (1 / 2 : Rational) ^ nativeDepth * (magnitude + slope) := by
  let cells := mappedSideCells (triangle := triangle) observed position
  let target := sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge position)
  let step := (1 / 2 : Rational) ^ nativeDepth
  have mappedChain : Cell.Chain 0 1 cells := mappedSideCells_chain observed position
  have mappedWidth (cell : Cell) (found : cell ∈ cells) :
      cell.start ≤ cell.finish ∧ cell.signedLength ≤ step := mappedSideCells_width observed position found
  have mappedInside := (forwardInside mappedChain (fun cell found => (mappedWidth cell found).1)).2
  have nativeInside := (forwardInside observed.clock.chain observed.clock.ordered).2
  have originalWidth (cell : Cell) (found : cell ∈ observed.clock.cells) : cell.signedLength ≤ step := by
    rw [observed.clock.signedLength found, observed.nativeDepth_eq]
  have retag :=
    Cell.Chain.taggedReading_sub_le (region := ⟨0, 1⟩) mappedChain observed.clock.chain
      (by decide +kernel) mappedInside nativeInside target (error := slope * (step + step))
      (fun first inFirst final inFinal overlap => by
        have left := mappedInside first inFirst
        have right := nativeInside final inFinal
        have tags := variation first.start final.start left.1 (left.2.1.trans left.2.2)
          right.1 (right.2.1.trans right.2.2)
        have distance := Cell.abs_sub_start_le left.2.1 right.2.1 overlap
        exact tags.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (distance.trans (Arithmetic.add_le_add_direct (mappedWidth first inFirst).2 (originalWidth final inFinal)))
          slopeNonnegative))
  have weight := nativeSideReading_mapped_error observed position magnitude bounded
  change Fraction.abs (nativeSideReading (triangle := triangle) observed position -
    Cell.taggedReading observed.clock.cells target) ≤ _
  rw [show nativeSideReading (triangle := triangle) observed position - Cell.taggedReading observed.clock.cells target =
    (nativeSideReading (triangle := triangle) observed position - Cell.taggedReading cells target) +
      (Cell.taggedReading cells target - Cell.taggedReading observed.clock.cells target) by ring1]
  refine (Bounds.Abs.abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct weight retag).trans_eq ?_)
  change 2 * step * magnitude + (1 - 0) * (slope * (step + step)) = 2 * step * (magnitude + slope)
  ring1

/-- The normalized observed side pays the same exact mapped reading in its retained full-turn units. -/
public theorem readBoundary_side_mapped_error (observed : PeriodObservation sources periodDepth nativeDepth)
    (position : Fin 3) (magnitude : Rational)
    (bounded : ∀ time, 0 ≤ time → time ≤ 1 →
      Fraction.abs (sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge position) time) ≤ magnitude) :
    Fraction.abs ((readBoundary (triangle := triangle) observed).side position -
      Cell.taggedReading (mappedSideCells (triangle := triangle) observed position)
        (fun time => sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge position) time /
          observed.period)) ≤ (2 * (1 / 2 : Rational) ^ nativeDepth * magnitude) / observed.period := by
  let target := sources.edgeTurningCoefficient observed.grid (triangle.boundaryEdge position)
  let original := nativeSideReading (triangle := triangle) observed position
  have paid := nativeSideReading_mapped_error observed position magnitude bounded
  have positive : 0 < observed.period := by
    rw [observed.period_eq]
    exact (show (0 : Rational) < 4 by decide +kernel).trans_le observed.grid.four_le_fullTurnDenominator
  rw [readBoundary_side_raw, Cell.taggedReading_div]
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  rw [show original * observed.period⁻¹ -
    Cell.taggedReading (mappedSideCells (triangle := triangle) observed position) target * observed.period⁻¹ =
    (original - Cell.taggedReading (mappedSideCells (triangle := triangle) observed position) target) *
      observed.period⁻¹ by ring1, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct positive).le]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Field.inv_pos_direct positive).le

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
