module
import Purelib.Data.List.Nodup

public import Purelib.Topology.Surface.Triangulation.Height
-- Read the exact original finite indicator folds.
import Purelib.Topology.Surface.Triangulation.Height
import Purelib.Data.List.Bijection
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Filter
import Purelib.Data.List.Append
import Purelib.Tactic.QuotientFreeOmega

/-! # The lower link of one original closed height star -/

namespace Purelib.Topology.Surface.Triangulation.VertexLink

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement (cellEdge)
open Purelib.Topology.Polygon.Stokes.Triangulation (highestEdgeVertex highestEdgeVertex_eq_iff
  highestFaceCorner_eq_iff highestFaceVertex_eq_iff_lowerLink)
open Purelib.Data.List
open Purelib.Data.List.Bijection (ListBijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing}
  {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- A filtered bounded table counts the same integer indicators. -/
private theorem countIndicators {Entry : Type} (test : Entry → Prop) [DecidablePred test] :
    ∀ {n : Nat} (entry : Fin n → Entry),
      (sumFin fun index => if test (entry index) then (1 : Int) else 0) =
        (((List.ofFn entry).filter fun item => decide (test item)).length : Int)
  | 0, _ => rfl
  | n + 1, entry => by
    rw [sumFin_succ, OfFn.Basic.ofFn_succ, countIndicators test (fun index : Fin n => entry index.succ)]
    by_cases selected : test (entry 0)
    · rw [ite_eq_left selected,
        Filter.filter_cons_of_pos (predicate := fun item => decide (test item)) (decide_eq_true selected),
        List.length_cons]
      omega0
    · rw [ite_eq_right selected, Filter.filter_cons_of_neg (predicate := fun item => decide (test item))
        (fun actual => selected (of_decide_eq_true actual))]
      exact Int.zero_add _

/-- The exactly retained boundary and internal edge-cell occurrences. -/
private def edgeCells (owner : Stokes.Triangulation vertexCount faceCount) : List (EdgeCell owner) :=
  List.ofFn EdgeCell.boundary ++ List.ofFn EdgeCell.interior

/-- The occurrence word includes every cell in its original bank. -/
private theorem mem_edgeCells (cell : EdgeCell owner) : cell ∈ edgeCells owner := by
  cases cell with
  | boundary index => exact Membership.mem_append.mpr (Or.inl (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩))
  | interior index => exact Membership.mem_append.mpr (Or.inr (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩))

/-- The two original cell banks have distinct occurrence identities. -/
private theorem edgeCells_unique (owner : Stokes.Triangulation vertexCount faceCount) :
    (edgeCells owner).Nodup := by
  apply Nodup.nodup_append (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => EdgeCell.boundary.inj same))
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => EdgeCell.interior.inj same))
  intro first firstMem last lastMem same
  obtain ⟨first, rfl⟩ := OfFn.Basic.mem_ofFn.mp firstMem
  obtain ⟨last, rfl⟩ := OfFn.Basic.mem_ofFn.mp lastMem
  cases same

/-- Use the original internal slot pointing from its highest end to its other end. -/
private def highSlot (height : Fin vertexCount → Rational) (cell : EdgeCell owner) : Slot owner :=
  match cell with
  | .boundary index => .boundary index
  | .interior index =>
    let edge := cellEdge (.interior index : EdgeCell owner)
    .interior index (decide (height edge.start < height edge.finish))

/-- The selected slot never changes its original edge-cell occurrence. -/
private theorem highSlot_cell (height : Fin vertexCount → Rational) (cell : EdgeCell owner) :
    (highSlot height cell).cell = cell := by
  cases cell <;> rfl

/-- Original slot endpoints and orientations are read from the same bank. -/
private theorem slot_edge_cases (slot : Slot owner) :
    slot.edge = cellEdge slot.cell ∨ slot.edge = (cellEdge slot.cell).reverse := by
  cases slot with
  | boundary _ => exact Or.inl rfl
  | interior _ reversed =>
    cases reversed
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- A slot's original edge-cell representative has distinct endpoints in a checked triangulation. -/
private theorem cellEnds_ne (checked : Incidence gluing) (cell : EdgeCell owner) :
    (cellEdge cell).start ≠ (cellEdge cell).finish := by
  let slot : Slot owner := match cell with
    | .boundary index => .boundary index
    | .interior index => .interior index false
  have same : (checked.corner slot).edge = cellEdge cell := by
    rw [checked.corner_edge]
    cases cell <;> rfl
  intro loop
  apply Corner.edge_nonloop checked.distinctFaces (checked.corner slot)
  change (checked.corner slot).edge.start = (checked.corner slot).edge.finish
  rw [same]
  exact loop

/-- No endpoint of a boundary edge belongs to the same closed checked link. -/
private theorem boundary_nonincident (link : VertexLink checked vertex order) (closed : order.closed = true)
    (index : Fin owner.boundary.length) :
    (cellEdge (.boundary index : EdgeCell owner)).start ≠ vertex ∧
      (cellEdge (.boundary index : EdgeCell owner)).finish ≠ vertex := by
  let slot : Slot owner := .boundary index
  let corner := checked.corner slot
  have edge : corner.edge = cellEdge (.boundary index : EdgeCell owner) := checked.corner_edge slot
  have absent := checked.mate_of_boundary corner index (checked.slot_corner slot)
  constructor
  · intro located
    have incident := (congrArg Stokes.OrientedEdge.start edge).trans located
    have none : checked.successor corner = none := by
      change (checked.mate corner).map Corner.next = none
      rw [absent]
      rfl
    have openLink := link.path_of_successor_none corner incident none
    rw [closed] at openLink
    cases openLink
  · intro located
    have incident := (congrArg Stokes.OrientedEdge.finish edge).trans located
    have none : checked.predecessor corner.next = none := by
      change checked.mate corner.next.previous = none
      rw [Corner.previous_next, absent]
    have openLink := link.path_of_predecessor_none corner.next incident none
    rw [closed] at openLink
    cases openLink

/-- A lower incident corner is oriented along the selected high-to-low internal slot. -/
private theorem highSlot_of_lower (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (corner : Corner owner) (incident : corner.vertex = vertex)
    (lower : height corner.next.vertex < height vertex) :
    highSlot height (checked.slot corner).cell = checked.slot corner := by
  have edge := checked.slot_edge corner
  cases located : checked.slot corner with
  | boundary index =>
    rw [located] at edge
    have anchored := (congrArg Stokes.OrientedEdge.start edge).trans incident
    exact False.elim ((boundary_nonincident link closed index).1 anchored)
  | interior index reversed =>
    rw [located] at edge
    let cell : EdgeCell owner := .interior index
    let first := (cellEdge cell).start
    let last := (cellEdge cell).finish
    cases reversed
    · change ⟨first, last⟩ = corner.edge at edge
      have atFirst := (congrArg Stokes.OrientedEdge.start edge).trans incident
      have atLast := congrArg Stokes.OrientedEdge.finish edge
      change first = vertex at atFirst
      change last = corner.next.vertex at atLast
      have strict : height last < height first := atFirst.symm ▸ (atLast.symm ▸ lower)
      change Slot.interior index (decide (height first < height last)) = .interior index false
      rw [decide_eq_false (fun reverse => strict.2 reverse.le)]
    · change ⟨last, first⟩ = corner.edge at edge
      have atLast := (congrArg Stokes.OrientedEdge.start edge).trans incident
      have atFirst := congrArg Stokes.OrientedEdge.finish edge
      change last = vertex at atLast
      change first = corner.next.vertex at atFirst
      have strict : height first < height last := atLast.symm ▸ (atFirst.symm ▸ lower)
      change Slot.interior index (decide (height first < height last)) = .interior index true
      rw [decide_eq_true strict]

/-- At a closed vertex an assigned cell supplies its same outgoing lower corner. -/
private theorem highSlot_of_assigned (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height) (cell : EdgeCell owner)
    (assigned : highestEdgeVertex height cell = vertex) :
    (highSlot height cell).edge.start = vertex ∧ height (highSlot height cell).edge.finish < height vertex := by
  have different := fun equal => cellEnds_ne checked cell (strict equal)
  have matchEnd := (highestEdgeVertex_eq_iff height cell vertex different).mp assigned
  cases cell with
  | boundary index =>
    rcases matchEnd with ⟨start, _⟩ | ⟨finish, _⟩
    · exact False.elim ((boundary_nonincident link closed index).1 start)
    · exact False.elim ((boundary_nonincident link closed index).2 finish)
  | interior index =>
    rcases matchEnd with ⟨start, lower⟩ | ⟨finish, lower⟩
    · have ordered := start.symm ▸ lower
      have reverse : ¬ height (cellEdge (.interior index : EdgeCell owner)).start <
          height (cellEdge (.interior index : EdgeCell owner)).finish := fun greater => ordered.2 greater.le
      dsimp only [highSlot]
      rw [decide_eq_false reverse]
      exact ⟨start, lower⟩
    · have ordered := finish.symm ▸ lower
      dsimp only [highSlot]
      rw [decide_eq_true ordered]
      exact ⟨finish, lower⟩

/-- The lower link vertices are retained by their original outgoing corners. -/
@[expose] public def lowerVertices (order : LinkOrder owner) (height : Fin vertexCount → Rational)
    (vertex : Fin vertexCount) : List (Corner owner) :=
  order.corners.filter fun corner => decide (height corner.next.vertex < height vertex)

/-- The lower link edges are the original corners with both incident link vertices lower. -/
@[expose] public def lowerEdges (order : LinkOrder owner) (height : Fin vertexCount → Rational)
    (vertex : Fin vertexCount) : List (Corner owner) :=
  (lowerVertices order height vertex).filter fun corner => decide (height corner.previous.vertex < height vertex)

/-- The assigned edge cells and actual lower link vertices have the same count. -/
public theorem heightEdges_eq_lowerVertices (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height) :
    owner.heightEdges height vertex = ((lowerVertices order height vertex).length : Int) := by
  let test (cell : EdgeCell owner) : Prop := vertex = highestEdgeVertex height cell
  let : DecidablePred test := fun cell => inferInstanceAs (Decidable (vertex = highestEdgeVertex height cell))
  let cells := (edgeCells owner).filter fun cell => decide (test cell)
  let outgoing (corner : Corner owner) := (checked.slot corner).cell
  let incoming (cell : EdgeCell owner) := checked.corner (highSlot height cell)
  have testCells : owner.heightEdges height vertex = (cells.length : Int) := by
    change (sumFin fun index : Fin owner.boundary.length => if test (.boundary index) then (1 : Int) else 0) +
      (sumFin fun index : Fin owner.internalEdges.length => if test (.interior index) then (1 : Int) else 0) = _
    rw [countIndicators test EdgeCell.boundary, countIndicators test EdgeCell.interior]
    dsimp only [cells, edgeCells]
    rw [Filter.filter_append, Append.length_append]
    omega0
  have toCell (corner : Corner owner) (member : corner ∈ lowerVertices order height vertex) :
      highestEdgeVertex height (outgoing corner) = vertex := by
    have reads := Filter.mem_filter.mp member
    have incident := link.member_vertex corner reads.1
    have lower : height corner.next.vertex < height vertex := of_decide_eq_true reads.2
    have diff := fun equal => cellEnds_ne checked (outgoing corner) (strict equal)
    have endpoints := checked.slot_edge corner
    apply (highestEdgeVertex_eq_iff height (outgoing corner) vertex diff).mpr
    rcases slot_edge_cases (checked.slot corner) with direct | reversed
    · have edge := direct.symm.trans endpoints
      have start := (congrArg Stokes.OrientedEdge.start edge).trans incident
      have finish := congrArg Stokes.OrientedEdge.finish edge
      exact Or.inl ⟨start, finish.symm ▸ lower⟩
    · have edge := reversed.symm.trans endpoints
      have start := (congrArg Stokes.OrientedEdge.start edge).trans incident
      have finish := congrArg Stokes.OrientedEdge.finish edge
      change (cellEdge (outgoing corner)).start = corner.next.vertex at finish
      exact Or.inr ⟨start, finish.symm ▸ lower⟩
  let paired : ListBijection (lowerVertices order height vertex) cells := {
    forward := outgoing
    backward := incoming
    forward_mem corner member :=
      Filter.mem_filter.mpr ⟨mem_edgeCells _, decide_eq_true (toCell corner member).symm⟩
    backward_mem cell member := by
      have assigned := (of_decide_eq_true (Filter.mem_filter.mp member).2).symm
      have ends := highSlot_of_assigned link closed height strict cell assigned
      have edge := checked.corner_edge (highSlot height cell)
      have incident := (congrArg Stokes.OrientedEdge.start edge).trans ends.1
      have lower := (congrArg Stokes.OrientedEdge.finish edge).symm ▸ ends.2
      exact Filter.mem_filter.mpr ⟨link.member_of_vertex _ incident, decide_eq_true lower⟩
    backward_forward corner member := by
      have reads := Filter.mem_filter.mp member
      change checked.corner (highSlot height (checked.slot corner).cell) = corner
      rw [highSlot_of_lower link closed height corner (link.member_vertex corner reads.1)
        (of_decide_eq_true reads.2), checked.corner_slot]
    forward_backward cell _ := by
      change (checked.slot (checked.corner (highSlot height cell))).cell = cell
      rw [checked.slot_corner, highSlot_cell] }
  have length := paired.length_eq (Nodup.filter _ link.unique) (Nodup.filter _ (edgeCells_unique owner))
  exact testCells.trans (congrArg Int.ofNat length.symm)

/-- The assigned triangles and actual lower link edges have the same count. -/
public theorem heightFaces_eq_lowerEdges (link : VertexLink checked vertex order)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height) :
    owner.heightFaces height vertex = ((lowerEdges order height vertex).length : Int) := by
  let test (face : Fin faceCount) : Prop := vertex = (owner.highestFaceCorner height face).vertex
  let : DecidablePred test := fun face =>
    inferInstanceAs (Decidable (vertex = (owner.highestFaceCorner height face).vertex))
  let faces := (List.ofFn fun face : Fin faceCount => face).filter fun face => decide (test face)
  have testFaces : owner.heightFaces height vertex = (faces.length : Int) := by
    change (sumFin fun face : Fin faceCount => if test face then (1 : Int) else 0) = _
    exact countIndicators test id
  have corner_eq (corner : Corner owner) (member : corner ∈ lowerEdges order height vertex) :
      owner.highestFaceCorner height corner.face = corner := by
    have previous := Filter.mem_filter.mp member
    have next := Filter.mem_filter.mp previous.1
    have reads := link.member_vertex corner next.1
    exact (highestFaceCorner_eq_iff height checked.distinctFaces strict corner).mpr
      ⟨reads.symm ▸ of_decide_eq_true next.2, reads.symm ▸ of_decide_eq_true previous.2⟩
  let paired : ListBijection (lowerEdges order height vertex) faces := {
    forward := Corner.face
    backward := owner.highestFaceCorner height
    forward_mem corner member := by
      have incident := link.member_vertex corner (Filter.mem_filter.mp (Filter.mem_filter.mp member).1).1
      have same := congrArg Corner.vertex (corner_eq corner member)
      exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨corner.face, rfl⟩,
        decide_eq_true (same.trans incident).symm⟩
    backward_mem face member := by
      have assigned := (of_decide_eq_true (Filter.mem_filter.mp member).2).symm
      obtain ⟨corner, located, faceEq, next, previous⟩ :=
        (highestFaceVertex_eq_iff_lowerLink height checked.distinctFaces strict link face).mp assigned
      have lower : corner ∈ lowerEdges order height vertex :=
        Filter.mem_filter.mpr ⟨Filter.mem_filter.mpr ⟨located, decide_eq_true next⟩, decide_eq_true previous⟩
      have same := corner_eq corner lower
      rw [faceEq] at same
      exact same.symm ▸ lower
    backward_forward := corner_eq
    forward_backward face _ := owner.highestFaceCorner_face height face }
  have length := paired.length_eq (Nodup.filter _ (Nodup.filter _ link.unique))
    (Nodup.filter _ (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)))
  exact testFaces.trans (congrArg Int.ofNat length.symm)

/-- The finite height index reads the signed count of the actual lower link. -/
public theorem heightIndex_eq_lowerCounts (link : VertexLink checked vertex order) (closed : order.closed = true)
    (height : Fin vertexCount → Rational) (strict : Function.Injective height) :
    owner.heightIndex height vertex =
      1 - ((lowerVertices order height vertex).length : Int) + ((lowerEdges order height vertex).length : Int) := by
  unfold Stokes.Triangulation.heightIndex
  rw [link.heightEdges_eq_lowerVertices closed height strict, link.heightFaces_eq_lowerEdges height strict]

end Purelib.Topology.Surface.Triangulation.VertexLink
