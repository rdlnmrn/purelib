module

import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Gluing
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Arc
public import Purelib.Topology.Surface.Triangulation.Subdivision
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Link
import Purelib.Data.Fin
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Subdivide requested original edge pairs while retaining their two original occurrences -/

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation.Insertion (newVertex)
open Purelib.Data

universe u

variable {Point : Type u} {vertices otherFaces : Nat}
  {original : Stokes.Triangulation vertices (otherFaces + 1)} {sourceGluing : Gluing original}

set_option genInjectivity false in
/-- A current placement of one original paired edge.

An intact edge keeps both original oriented occurrences together in a single
live pair. A split edge keeps its inserted point at the actual new vertex,
with the two original oriented slots retained separately by the schedule.
-/
public inductive PairPlacement {nextVertices nextFaces : Nat} {owner : Stokes.Triangulation nextVertices nextFaces}
    (point : Fin nextVertices → Point) (slots : Slot original → Slot owner)
    (index : Fin original.internalEdges.length) (requested : Option Point) where
  /-- Both original directions remain the two sides of this exact current pair. -/
  | intact (pair : Fin owner.internalEdges.length)
      (sides : ∀ reversed, slots (.interior index reversed) = .interior pair reversed)
  /-- The actual appended vertex reads the given original request. -/
  | inserted (vertex : Fin nextVertices) (appended : vertices ≤ vertex.val) (read : some (point vertex) = requested)

namespace PairPlacement

variable {nextVertices nextFaces : Nat} {owner : Stokes.Triangulation nextVertices nextFaces}
  {point : Fin nextVertices → Point} {slots : Slot original → Slot owner}
  {index : Fin original.internalEdges.length} {requested : Option Point}

/-- Locate the inserted vertex if this original pair has been split. -/
@[expose] public def vertex : PairPlacement point slots index requested → Option (Fin nextVertices)
  | .intact _ _ => none
  | .inserted vertex _ _ => some vertex

/-- A located inserted index is appended and reads the exact requested sample. -/
public theorem vertex_read (placement : PairPlacement point slots index requested) (vertex : Fin nextVertices)
    (found : placement.vertex = some vertex) : vertices ≤ vertex.val ∧ some (point vertex) = requested := by
  cases placement with
  | intact _ _ => cases found
  | inserted placed appended read =>
    have same := Option.some.inj found
    exact same ▸ ⟨appended, read⟩

end PairPlacement

set_option genInjectivity false in
/-- Preservation laws linking a subdivision schedule back to its original incidence and positions. -/
public structure ScheduleLaws {vertexCount faceTail : Nat}
    {owner : Stokes.Triangulation vertexCount (faceTail + 1)} {gluing : Gluing owner}
    (source : Incidence sourceGluing) (points : Fin vertices → Point)
    (checked : Incidence gluing) (point : Fin vertexCount → Point)
    (oldVertex : Fin vertices → Fin vertexCount) (slot : Slot original → Slot owner)
    (faceParent : Fin (faceTail + 1) → Fin (otherFaces + 1)) : Prop where
  /-- Original vertex indices retain their values. -/
  oldVertex_index : ∀ vertex, (oldVertex vertex).val = vertex.val
  /-- Original vertex positions retain their actual supplied readings. -/
  oldVertex_point : ∀ vertex, point (oldVertex vertex) = points vertex
  /-- Distinct original occurrences always remain distinct current slots. -/
  slot_injective : ∀ first last, slot first = slot last → first = last
  /-- Original outgoing slots remain in children of their same original triangle. -/
  slot_parent : ∀ originalSlot, faceParent (checked.corner (slot originalSlot)).face =
    (source.corner originalSlot).face
  /-- The current outgoing occurrence starts at its same original vertex. -/
  slot_vertex : ∀ originalSlot, (checked.corner (slot originalSlot)).vertex =
    oldVertex (source.corner originalSlot).vertex
  /-- Current vertices include the full original bounded vertex bank. -/
  originalBound : vertices ≤ vertexCount
  /-- Interior moves preserve the original boundary occurrence count. -/
  boundary_count : owner.boundary.length = original.boundary.length
  /-- Each original boundary occurrence keeps its physical index and mapped endpoints. -/
  boundary_read : ∀ index : Fin original.boundary.length,
    owner.boundary.get ⟨index.val, boundary_count.symm ▸ index.isLt⟩ = (original.boundary.get index).map oldVertex

set_option genInjectivity false in
/-- The current triangulation, gluing, incidence and vertex positions of an interior-split schedule. -/
public structure ScheduleState (Point : Type u) where
  /-- The actual current vertex count. -/
  vertexCount : Nat
  /-- The predecessor of the actual current face count. -/
  faceTail : Nat
  /-- The actual triangulation after the retained moves. -/
  owner : Stokes.Triangulation vertexCount (faceTail + 1)
  /-- Its actual gluing. -/
  gluing : Gluing owner
  /-- Checked current occurrence incidence. -/
  checked : Incidence gluing
  /-- Read all current original and inserted vertex positions. -/
  point : Fin vertexCount → Point

set_option genInjectivity false in
/-- The actual triangulation, geometry and occurrence placements during original-pair subdivision.

The request is indexed by the actual original paired edge bank. The current
slot map retains each original outgoing occurrence, and every current face
retains its original owner. The accumulating path witnesses the exact moves.
-/
public structure Schedule (source : Incidence sourceGluing) (points : Fin vertices → Point)
    (request : Fin original.internalEdges.length → Option Point) where
  /-- The current triangulation, gluing, incidence and vertex positions. -/
  state : ScheduleState Point
  /-- The same bounded original vertex in the current bank. -/
  oldVertex : Fin vertices → Fin state.vertexCount
  /-- The actual current outgoing slot for each original oriented occurrence. -/
  slot : Slot original → Slot state.owner
  /-- The actual original triangle parent of any current triangle occurrence. -/
  faceParent : Fin (state.faceTail + 1) → Fin (otherFaces + 1)
  /-- All original pairs retain exact current intact or inserted placements. -/
  pair : (index : Fin original.internalEdges.length) → PairPlacement state.point slot index (request index)
  /-- The actual subdivision chain from the same original triangulation. -/
  path : Subdivision original state.owner
  /-- Vertex, slot, ancestry, bound, and boundary preservation laws for the current state. -/
  laws : ScheduleLaws source points state.checked state.point oldVertex slot faceParent

namespace Schedule

variable {source : Incidence sourceGluing} {points : Fin vertices → Point}
  {request : Fin original.internalEdges.length → Option Point}

/-- The actual current vertex count. -/
public abbrev vertexCount (saved : Schedule source points request) : Nat := saved.state.vertexCount

/-- The predecessor of the actual current face count. -/
public abbrev faceTail (saved : Schedule source points request) : Nat := saved.state.faceTail

/-- The actual triangulation after the retained moves. -/
public abbrev owner (saved : Schedule source points request) :
    Stokes.Triangulation saved.vertexCount (saved.faceTail + 1) :=
  saved.state.owner

/-- Its actual gluing. -/
public abbrev gluing (saved : Schedule source points request) : Gluing saved.owner :=
  saved.state.gluing

/-- Checked current occurrence incidence. -/
public abbrev checked (saved : Schedule source points request) : Incidence saved.gluing :=
  saved.state.checked

/-- Read all current original and inserted vertex positions. -/
public abbrev point (saved : Schedule source points request) : Fin saved.vertexCount → Point :=
  saved.state.point

/-- Start from the original incidence and exact original vertex positions. -/
public def start (source : Incidence sourceGluing) (points : Fin vertices → Point)
    (request : Fin original.internalEdges.length → Option Point) : Schedule source points request where
  state :=
    { vertexCount := vertices
      faceTail := otherFaces
      owner := original
      gluing := sourceGluing
      checked := source
      point := points }
  oldVertex := id
  slot := id
  faceParent := id
  pair := fun index => .intact index (fun _ => rfl)
  path := .retain
  laws :=
    { oldVertex_index := fun _ => rfl
      oldVertex_point := fun _ => rfl
      slot_injective := fun _ _ same => same
      slot_parent := fun _ => rfl
      slot_vertex := fun _ => rfl
      originalBound := Nat.le_refl _
      boundary_count := rfl
      boundary_read := fun index => by
        change original.boundary.get index = (original.boundary.get index).map id
        cases original.boundary.get index
        rfl }

/-- The two original directed occurrences of an intact pair read the same original endpoints. -/
public theorem intact_edge (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (current : Fin saved.owner.internalEdges.length)
    (sides : ∀ reversed, saved.slot (.interior index reversed) = .interior current reversed)
    (reversed : Bool) : (Slot.interior current reversed : Slot saved.owner).edge =
      ((Slot.interior index reversed : Slot original).edge).map saved.oldVertex := by
  let initial : Slot original := .interior index reversed
  let against : Slot original := .interior index (!reversed)
  let live : Slot saved.owner := .interior current reversed
  let opposite : Slot saved.owner := .interior current (!reversed)
  have startAt : live.edge.start = saved.oldVertex initial.edge.start := by
    have reads := saved.laws.slot_vertex initial
    rw [show saved.slot initial = live from sides reversed] at reads
    exact (congrArg Stokes.OrientedEdge.start (saved.checked.corner_edge live)).symm.trans
      (reads.trans (congrArg (fun edge : Stokes.OrientedEdge vertices => saved.oldVertex edge.start)
        (source.corner_edge initial)))
  have endAt : opposite.edge.start = saved.oldVertex against.edge.start := by
    have reads := saved.laws.slot_vertex against
    rw [show saved.slot against = opposite from sides (!reversed)] at reads
    exact (congrArg Stokes.OrientedEdge.start (saved.checked.corner_edge opposite)).symm.trans
      (reads.trans (congrArg (fun edge : Stokes.OrientedEdge vertices => saved.oldVertex edge.start)
        (source.corner_edge against)))
  have oldOpposite := congrArg Stokes.OrientedEdge.start (Slot.opposite_edge index reversed)
  have liveOpposite := congrArg Stokes.OrientedEdge.start (Slot.opposite_edge current reversed)
  change against.edge.start = initial.edge.finish at oldOpposite
  change opposite.edge.start = live.edge.finish at liveOpposite
  have finishAt := liveOpposite.symm.trans (endAt.trans (congrArg saved.oldVertex oldOpposite))
  change live.edge = ⟨saved.oldVertex initial.edge.start, saved.oldVertex initial.edge.finish⟩
  rw [← startAt, ← finishAt]

/-- Transport one original pair through the exact selected live interior subdivision. -/
private def pairAfter (saved : Schedule source points request) (chosen : Fin original.internalEdges.length)
    (selected : Fin saved.owner.internalEdges.length)
    (sides : ∀ reversed, saved.slot (.interior chosen reversed) = .interior selected reversed)
    (sample : Point) (accepted : request chosen = some sample) (index : Fin original.internalEdges.length) :
    PairPlacement (Data.Fin.lastCases sample saved.point)
      (fun slot => oldSlot saved.checked selected (saved.slot slot)) index (request index) := by
  if same : index = chosen then
    refine .inserted (newVertex saved.vertexCount) saved.laws.originalBound ?_
    exact (congrArg some (Data.Fin.lastCases_last sample saved.point)).trans
      (accepted.symm.trans (congrArg request same.symm))
  else
    match saved.pair index with
    | .inserted vertex appended read =>
      exact .inserted (Insertion.oldVertex vertex) appended
        ((congrArg some (Data.Fin.lastCases_castSucc sample saved.point vertex)).trans read)
    | .intact current preserved =>
      have different : current ≠ selected := by
        intro equal
        have slots := (preserved false).trans
          ((congrArg (fun pair => Slot.interior pair false) equal).trans (sides false).symm)
        have originalSlots := saved.laws.slot_injective (.interior index false) (.interior chosen false) slots
        exact same (Slot.interior.inj originalSlots).1
      refine .intact (oldInternalIndex saved.checked selected current different) (fun reversed => ?_)
      exact (congrArg (oldSlot saved.checked selected) (preserved reversed)).trans
        (oldSlot_internal saved.checked selected current different reversed)

/-- Apply one requested split by its actual original pair and current exact sided placement. -/
private def splitAt (saved : Schedule source points request) (chosen : Fin original.internalEdges.length)
    (selected : Fin saved.owner.internalEdges.length)
    (sides : ∀ reversed, saved.slot (.interior chosen reversed) = .interior selected reversed)
    (sample : Point) (accepted : request chosen = some sample) : Schedule source points request where
  state :=
    { vertexCount := saved.vertexCount + 1
      faceTail := saved.faceTail + 2
      owner := ofEdge saved.checked selected
      gluing := Interior.gluing saved.checked selected
      checked := incidence saved.checked selected
      point := Data.Fin.lastCases sample saved.point }
  oldVertex := fun vertex => Insertion.oldVertex (saved.oldVertex vertex)
  slot := fun slot => oldSlot saved.checked selected (saved.slot slot)
  faceParent := fun face => saved.faceParent (parentFace saved.checked selected face)
  pair := pairAfter saved chosen selected sides sample accepted
  path := .splitInterior saved.path saved.checked selected
  laws :=
    { oldVertex_index := saved.laws.oldVertex_index
      oldVertex_point := fun vertex =>
        (Data.Fin.lastCases_castSucc sample saved.point (saved.oldVertex vertex)).trans
          (saved.laws.oldVertex_point vertex)
      slot_injective := fun first last same => saved.laws.slot_injective first last
        (oldSlot_injective saved.checked selected _ _ same)
      slot_parent := fun originalSlot => by
        rw [incidence_oldSlot, parentFace_edgeCorner]
        exact saved.laws.slot_parent originalSlot
      slot_vertex := fun originalSlot => by
        rw [incidence_oldSlot, edgeCorner_vertex, saved.laws.slot_vertex]
      originalBound := Nat.le_trans saved.laws.originalBound (Nat.le_succ _)
      boundary_count := (Interior.boundary_count saved.checked selected).trans saved.laws.boundary_count
      boundary_read := fun index =>
        let previous : Fin saved.owner.boundary.length := ⟨index.val, saved.laws.boundary_count.symm ▸ index.isLt⟩
        let old := Interior.oldBoundary_readback saved.checked selected previous
        old.trans (congrArg (Stokes.OrientedEdge.map Insertion.oldVertex) (saved.laws.boundary_read index)) }

/-- The selected original pair records the exact new appended sample produced by this split. -/
private theorem splitAt_new (saved : Schedule source points request) (chosen : Fin original.internalEdges.length)
    (selected : Fin saved.owner.internalEdges.length)
    (sides : ∀ reversed, saved.slot (.interior chosen reversed) = .interior selected reversed)
    (sample : Point) (accepted : request chosen = some sample) :
    let next := saved.splitAt chosen selected sides sample accepted
    ∃ vertex, (next.pair chosen).vertex = some vertex ∧
      vertex.val = saved.vertexCount ∧ next.point vertex = sample := by
  unfold splitAt
  refine ⟨newVertex saved.vertexCount, ?_, rfl, Data.Fin.lastCases_last sample saved.point⟩
  change (pairAfter saved chosen selected sides sample accepted chosen).vertex = _
  unfold pairAfter
  rw [dite_eq_left rfl]
  rfl

/-- A different already inserted original point remains present at the same appended index. -/
private theorem splitAt_old_inserted (saved : Schedule source points request)
    (chosen : Fin original.internalEdges.length) (selected : Fin saved.owner.internalEdges.length)
    (sides : ∀ reversed, saved.slot (.interior chosen reversed) = .interior selected reversed)
    (sample : Point) (accepted : request chosen = some sample) (index : Fin original.internalEdges.length)
    (different : index ≠ chosen) (vertex : Fin saved.vertexCount)
    (found : (saved.pair index).vertex = some vertex) :
    let next := saved.splitAt chosen selected sides sample accepted
    ∃ retained, (next.pair index).vertex = some retained ∧ retained.val = vertex.val ∧
      next.point retained = saved.point vertex := by
  unfold splitAt
  refine ⟨Insertion.oldVertex vertex, ?_, rfl, Data.Fin.lastCases_castSucc sample saved.point vertex⟩
  change (pairAfter saved chosen selected sides sample accepted index).vertex = _
  unfold pairAfter
  rw [dite_eq_right different]
  cases read : saved.pair index with
  | intact _ _ =>
    rw [read] at found
    cases found
  | inserted placed _ _ =>
    rw [read] at found
    exact congrArg (fun vertex => some (Insertion.oldVertex vertex)) (Option.some.inj found)

/-- An original pair has an actual inserted vertex in the current bank. -/
@[expose] public def Inserted (saved : Schedule source points request)
    (index : Fin original.internalEdges.length) : Prop :=
  ∃ vertex, (saved.pair index).vertex = some vertex

set_option genInjectivity false in
/-- A finite schedule step retains its existing vertex indices and fulfills the selected request. -/
public structure Advance (saved : Schedule source points request) (index : Fin original.internalEdges.length) where
  /-- The actual next triangulation and occurrence data. -/
  target : Schedule source points request
  /-- The selected original pair has an inserted vertex whenever a split was requested. -/
  complete : ∀ sample, request index = some sample → target.Inserted index
  /-- A first insertion is appended after all previously present vertices and reads the original sample. -/
  appended : ∀ sample, request index = some sample → (saved.pair index).vertex = none →
    ∃ vertex, (target.pair index).vertex = some vertex ∧ vertex.val = saved.vertexCount ∧ target.point vertex = sample
  /-- Every previously inserted original pair retains its exact bounded index and spatial reading. -/
  retained : ∀ origin vertex, (saved.pair origin).vertex = some vertex →
    ∃ kept, (target.pair origin).vertex = some kept ∧ kept.val = vertex.val ∧ target.point kept = saved.point vertex

set_option genInjectivity false in
/-- Decide the next action once for all views of this same original request. -/
private inductive Choice (saved : Schedule source points request) (index : Fin original.internalEdges.length) where
  | unasked (missing : request index = none)
  | placed (vertex : Fin saved.vertexCount) (reading : (saved.pair index).vertex = some vertex)
  | split (selected : Fin saved.owner.internalEdges.length)
      (sides : ∀ reversed, saved.slot (.interior index reversed) = .interior selected reversed)
      (sample : Point) (accepted : request index = some sample) (fresh : (saved.pair index).vertex = none)

/-- Read the selected original request and its actual current pair placement. -/
private def choose (saved : Schedule source points request) (index : Fin original.internalEdges.length) :
    Choice saved index := by
  match accepted : request index with
  | none => exact .unasked accepted
  | some sample =>
    match reading : saved.pair index with
    | .inserted vertex _ _ => exact .placed vertex (by rw [reading]; rfl)
    | .intact selected sides => exact .split selected sides sample accepted (by rw [reading]; rfl)

/-- Execute the same selected action and retain its original request fulfillment. -/
private def advanceChoice (saved : Schedule source points request) (index : Fin original.internalEdges.length) :
    Choice saved index → saved.Advance index
  | .unasked accepted => by
    have impossible (sample : Point) (owes : request index = some sample) : False := by
      have different := accepted.symm.trans owes
      cases different
    exact ⟨saved, fun sample owes => (impossible sample owes).elim,
      fun sample owes _ => (impossible sample owes).elim, fun _ vertex found => ⟨vertex, found, rfl, rfl⟩⟩
  | .placed vertex reading => by
    refine ⟨saved, fun _ _ => ⟨vertex, reading⟩, ?_, fun _ vertex found => ⟨vertex, found, rfl, rfl⟩⟩
    intro _ _ missing
    have conflict := missing.symm.trans reading
    cases conflict
  | .split selected sides sample accepted fresh => by
    let next := splitAt saved index selected sides sample accepted
    have placed := splitAt_new saved index selected sides sample accepted
    refine ⟨next, fun _ _ => placed.elim (fun vertex read => ⟨vertex, read.1⟩), ?_, ?_⟩
    · intro requested owes _
      have same := Option.some.inj (accepted.symm.trans owes)
      exact same ▸ placed
    · intro origin vertex found
      have different : origin ≠ index := by
        intro same
        subst origin
        have conflict := fresh.symm.trans found
        cases conflict
      exact splitAt_old_inserted saved index selected sides sample accepted origin different vertex found

/-- Fulfill this original request once, using its exact current pair when it still needs splitting. -/
public def advance (saved : Schedule source points request) (index : Fin original.internalEdges.length) :
    saved.Advance index := advanceChoice saved index (choose saved index)

set_option genInjectivity false in
/-- A finished finite list of original pair requests, with all requested samples accounted for. -/
public structure Finished (saved : Schedule source points request) (indices : List (Fin original.internalEdges.length))
    where
  /-- The actual endpoint of the scheduled subdivisions. -/
  target : Schedule source points request
  /-- Every listed original request has its actual inserted vertex. -/
  complete : ∀ index ∈ indices, ∀ sample, request index = some sample → target.Inserted index
  /-- Every previously inserted original sample retains its exact index and position at the endpoint. -/
  retained : ∀ origin vertex, (saved.pair origin).vertex = some vertex →
    ∃ kept, (target.pair origin).vertex = some kept ∧ kept.val = vertex.val ∧ target.point kept = saved.point vertex

/-- Execute the original requests in the supplied order, keeping each existing insertion in every later mesh. -/
public def run (saved : Schedule source points request) :
    (indices : List (Fin original.internalEdges.length)) → saved.Finished indices
  | [] => ⟨saved, (fun _ member => nomatch member), fun _ vertex found => ⟨vertex, found, rfl, rfl⟩⟩
  | head :: tail => by
    let step := saved.advance head
    let finished := step.target.run tail
    refine ⟨finished.target, ?_, ?_⟩
    · intro index member sample owes
      rcases List.Membership.mem_cons.mp member with atHead | later
      · subst index
        rcases step.complete sample owes with ⟨vertex, read⟩
        rcases finished.retained head vertex read with ⟨kept, final, _, _⟩
        exact ⟨kept, final⟩
      · exact finished.complete index later sample owes
    · intro origin vertex found
      rcases step.retained origin vertex found with ⟨first, read, index, point⟩
      rcases finished.retained origin first read with ⟨last, final, endIndex, endPoint⟩
      exact ⟨last, final, endIndex.trans index, endPoint.trans point⟩

set_option genInjectivity false in
/-- An actual current pair whose two directions are separate from all transported original slots.

Every request selects an original pair whose two oriented slots are still
in the image of the same original incidence. Neither direction of this
pair can be selected when processing any such request.
-/
public structure ProtectedPair (saved : Schedule source points request) where
  /-- The actual current paired slot. -/
  index : Fin saved.owner.internalEdges.length
  /-- Neither orientation is a transported original outgoing occurrence. -/
  outside : ∀ originalSlot side, saved.slot originalSlot ≠ .interior index side

/-- Read the exact indices and positions of the two actual directed edge endpoints. -/
@[expose] public def pairPoints (saved : Schedule source points request) (pair : Fin saved.owner.internalEdges.length)
    (side : Bool) : (Nat × Point) × (Nat × Point) :=
  let edge := (Slot.interior pair side : Slot saved.owner).edge
  ((edge.start.val, saved.point edge.start), (edge.finish.val, saved.point edge.finish))

/-- Read the actual original face ancestor of a directed paired occurrence. -/
@[expose] public def pairFace (saved : Schedule source points request) (pair : Fin saved.owner.internalEdges.length)
    (side : Bool) : Fin (otherFaces + 1) :=
  saved.faceParent (saved.checked.corner (.interior pair side)).face

set_option genInjectivity false in
/-- The same protected pair retained in an actual later schedule state. -/
public structure PairTransport {saved : Schedule source points request} (original : ProtectedPair saved)
    (target : Schedule source points request) where
  /-- The exact current paired slot, still outside the original image. -/
  retained : ProtectedPair target
  /-- Both actual oriented endpoints keep their exact indices and positions. -/
  points : ∀ side, target.pairPoints retained.index side = saved.pairPoints original.index side
  /-- The actual face incident on each side has the same original ancestor. -/
  faces : ∀ side, target.pairFace retained.index side = saved.pairFace original.index side

/-- An actual requested split retains the protected pair at the exact untouched-slot index. -/
private def keepSplit (saved : Schedule source points request) (chosen : Fin original.internalEdges.length)
    (selected : Fin saved.owner.internalEdges.length)
    (sides : ∀ reversed, saved.slot (.interior chosen reversed) = .interior selected reversed)
    (sample : Point) (accepted : request chosen = some sample) (kept : ProtectedPair saved) :
    PairTransport kept (splitAt saved chosen selected sides sample accepted) := by
  let next := splitAt saved chosen selected sides sample accepted
  have different : kept.index ≠ selected := fun same =>
    kept.outside (.interior chosen false) false
      ((sides false).trans (congrArg (fun pair => Slot.interior pair false) same.symm))
  let retained := oldInternalIndex saved.checked selected kept.index different
  have directions (side : Bool) : oldSlot saved.checked selected (.interior kept.index side) =
      .interior retained side := oldSlot_internal saved.checked selected kept.index different side
  have keepsClear (originalSlot : Slot original) (side : Bool) :
      next.slot originalSlot ≠ .interior retained side := by
    intro conflict
    change oldSlot saved.checked selected (saved.slot originalSlot) = .interior retained side at conflict
    have sameSlots := oldSlot_injective saved.checked selected _ _ (conflict.trans (directions side).symm)
    exact kept.outside originalSlot side sameSlots
  refine ⟨⟨retained, keepsClear⟩, ?_, ?_⟩
  · intro side
    let prior : Slot saved.owner := .interior kept.index side
    let current : Slot (ofEdge saved.checked selected) := .interior retained side
    have safe (other : Bool) : prior ≠ .interior selected other := fun same =>
      different (Slot.interior.inj same).1
    have read : current.edge = prior.edge.map Insertion.oldVertex :=
      (congrArg Slot.edge (directions side)).symm.trans (oldSlot_edge saved.checked selected prior safe)
    change ((current.edge.start.val, Data.Fin.lastCases sample saved.point current.edge.start),
      (current.edge.finish.val, Data.Fin.lastCases sample saved.point current.edge.finish)) =
      ((prior.edge.start.val, saved.point prior.edge.start), (prior.edge.finish.val, saved.point prior.edge.finish))
    rw [read]
    change ((prior.edge.start.val, Data.Fin.lastCases sample saved.point prior.edge.start.castSucc),
      (prior.edge.finish.val, Data.Fin.lastCases sample saved.point prior.edge.finish.castSucc)) = _
    rw [Data.Fin.lastCases_castSucc, Data.Fin.lastCases_castSucc]
  · intro side
    change saved.faceParent (parentFace saved.checked selected
      ((incidence saved.checked selected).corner (.interior retained side)).face) = _
    rw [incidence_oldInternal, parentFace_edgeCorner]
    rfl

/-- Read a protected pair at the endpoint of the same selected action. -/
private def keepChoice (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (kept : ProtectedPair saved) (choice : Choice saved index) :
    PairTransport kept (advanceChoice saved index choice).target :=
  match choice with
  | .unasked _ => ⟨kept, fun _ => rfl, fun _ => rfl⟩
  | .placed _ _ => ⟨kept, fun _ => rfl, fun _ => rfl⟩
  | .split selected sides sample accepted _ => keepSplit saved index selected sides sample accepted kept

/-- Move an actual protected pair through the same `advance` used by the original schedule. -/
public def keepPair (saved : Schedule source points request) (kept : ProtectedPair saved)
    (index : Fin original.internalEdges.length) : PairTransport kept (saved.advance index).target :=
  keepChoice saved index kept (choose saved index)

/-- The actual endpoint of the whole schedule keeps the same protected pair through all later requests. -/
public def keepPairRun (saved : Schedule source points request) (kept : ProtectedPair saved) :
    (indices : List (Fin original.internalEdges.length)) → PairTransport kept (saved.run indices).target
  | [] => ⟨kept, fun _ => rfl, fun _ => rfl⟩
  | index :: tail =>
    let choice := choose saved index
    let action := advanceChoice saved index choice
    let next := keepChoice saved index kept choice
    let endpoint := action.target.keepPairRun next.retained tail
    ⟨endpoint.retained, fun side => (endpoint.points side).trans (next.points side),
      fun side => (endpoint.faces side).trans (next.faces side)⟩

set_option genInjectivity false in
/-- The protected radial edge created in one incidence side by executing an actual original split. -/
public structure RadialPair (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (parent : Bool) (target : Schedule source points request) where
  /-- The currently selected pair before that actual split. -/
  selected : Fin saved.owner.internalEdges.length
  /-- Both checked directions belong to the original selected pair. -/
  sides : ∀ reversed, saved.slot (.interior index reversed) = .interior selected reversed
  /-- The same original request point appended by the split. -/
  sample : Point
  /-- This is precisely the supplied original pair's request. -/
  requested : request index = some sample
  /-- The actual created incidence, outside all transported original slots. -/
  edge : ProtectedPair target
  /-- The forward radial joins the exact appended vertex to the previous vertex of the selected side. -/
  points : let opposite := (saved.checked.corner (.interior selected parent)).previous.vertex
    target.pairPoints edge.index false = ((saved.vertexCount, sample), (opposite.val, saved.point opposite))
  /-- Both new face children have the selected side's actual original parent. -/
  faces : ∀ side, target.pairFace edge.index side = (source.corner (.interior index parent)).face

/-- Build the actual radial pair of the selected saved split using its original side. -/
private def splitRadial (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (selected : Fin saved.owner.internalEdges.length)
    (sides : ∀ reversed, saved.slot (.interior index reversed) = .interior selected reversed)
    (sample : Point) (accepted : request index = some sample) (parent : Bool) :
    RadialPair saved index parent (splitAt saved index selected sides sample accepted) := by
  let next := splitAt saved index selected sides sample accepted
  let radial := radialIndex saved.checked selected parent
  have clear (originalSlot : Slot original) (side : Bool) : next.slot originalSlot ≠ .interior radial side :=
    oldSlot_ne_radialSlot saved.checked selected (saved.slot originalSlot) parent side
  refine ⟨selected, sides, sample, accepted, ⟨radial, clear⟩, ?_, ?_⟩
  · let opposite := (saved.checked.corner (.interior selected parent)).previous.vertex
    let edge : Slot (ofEdge saved.checked selected) := .interior radial false
    have read : edge.edge = EdgeSplit.radialEdge (saved.checked.corner (.interior selected parent)) :=
      radial_readback saved.checked selected parent
    change ((edge.edge.start.val, Data.Fin.lastCases sample saved.point edge.edge.start),
      (edge.edge.finish.val, Data.Fin.lastCases sample saved.point edge.edge.finish)) = _
    rw [read]
    change ((saved.vertexCount, Data.Fin.lastCases sample saved.point (Fin.last saved.vertexCount)),
      (opposite.val, Data.Fin.lastCases sample saved.point opposite.castSucc)) = _
    rw [Data.Fin.lastCases_last, Data.Fin.lastCases_castSucc]
  · intro side
    change saved.faceParent (parentFace saved.checked selected
      ((incidence saved.checked selected).corner (.interior radial side)).face) = _
    rw [incidence_radial]
    have fromSelected : parentFace saved.checked selected (radialCorner saved.checked selected parent side).face =
        (saved.checked.corner (.interior selected parent)).face := by
      cases side
      · exact parentFace_child saved.checked selected parent 0
      · exact parentFace_child saved.checked selected parent 1
    have ancestry := saved.laws.slot_parent (.interior index parent)
    rw [sides parent] at ancestry
    exact (congrArg saved.faceParent fromSelected).trans ancestry

set_option genInjectivity false in
/-- The created radial of a particular scheduled request, or the exact reason the request made no new split. -/
public inductive RadialOutcome (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (parent : Bool) (target : Schedule source points request) where
  /-- No sample is requested for this original pair. -/
  | unasked (missing : request index = none)
  /-- The directed pair already has a valid insertion. -/
  | placed (vertex : Fin saved.vertexCount) (reading : (saved.pair index).vertex = some vertex)
  /-- The original pair has executed a fresh split and returned its actual protected radial. -/
  | created (radial : RadialPair saved index parent target)

/-- Interpret the same selected action as its exact original-side radial outcome. -/
private def radialChoice (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (parent : Bool) (choice : Choice saved index) : RadialOutcome saved index parent
      (advanceChoice saved index choice).target :=
  match choice with
  | .unasked missing => .unasked missing
  | .placed vertex read => .placed vertex read
  | .split selected sides sample accepted _ => .created (splitRadial saved index selected sides sample accepted parent)

/-- Read the actual radial edge from the same scheduled advance at its chosen original incidence side. -/
public def advanceRadial (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (parent : Bool) : RadialOutcome saved index parent (saved.advance index).target :=
  radialChoice saved index parent (choose saved index)

set_option genInjectivity false in
/-- One original triangle whose three outgoing occurrences still form one whole current face. -/
public structure UntouchedFace (saved : Schedule source points request) (face : Fin (otherFaces + 1)) where
  /-- The actual current triangle corresponding to the original triangle. -/
  current : Fin (saved.faceTail + 1)
  /-- Every original corner has the same cyclic position of that current triangle. -/
  corner : ∀ position, saved.checked.corner (saved.slot (source.slot ⟨face, position⟩)) = ⟨current, position⟩

/-- Before any subdivision, each original triangle is itself in the current bank. -/
public def startFace (source : Incidence sourceGluing) (points : Fin vertices → Point)
    (request : Fin original.internalEdges.length → Option Point) (face : Fin (otherFaces + 1)) :
    UntouchedFace (start source points request) face :=
  ⟨face, fun position => source.corner_slot ⟨face, position⟩⟩

/-- The checked current face retains this same actual original ancestor. -/
public theorem UntouchedFace.parent {saved : Schedule source points request} {face : Fin (otherFaces + 1)}
    (placed : UntouchedFace saved face) : saved.faceParent placed.current = face := by
  let slot := source.slot (⟨face, 0⟩ : Corner original)
  have parent := saved.laws.slot_parent slot
  change saved.faceParent (saved.checked.corner (saved.slot slot)).face = (source.corner slot).face at parent
  rw [show saved.checked.corner (saved.slot slot) = ⟨placed.current, 0⟩ from placed.corner 0,
    show source.corner slot = ⟨face, 0⟩ from source.corner_slot ⟨face, 0⟩] at parent
  exact parent

/-- Read an arbitrary original outgoing slot of the untouched face in its same cyclic position. -/
public theorem UntouchedFace.corner_of_slot {saved : Schedule source points request} {face : Fin (otherFaces + 1)}
    (placed : UntouchedFace saved face) (slot : Slot original) (inside : (source.corner slot).face = face) :
    saved.checked.corner (saved.slot slot) = ⟨placed.current, (source.corner slot).position⟩ := by
  let corner := source.corner slot
  have origin : (⟨face, corner.position⟩ : Corner original) = corner := Corner.ext inside.symm rfl
  have read := placed.corner corner.position
  rw [origin, source.slot_corner] at read
  exact read

/-- The actual opposite corner of an original side reads its same original vertex in an untouched face. -/
public theorem UntouchedFace.previous_vertex {saved : Schedule source points request} {face : Fin (otherFaces + 1)}
    (placed : UntouchedFace saved face) (slot : Slot original) (inside : (source.corner slot).face = face) :
    (saved.checked.corner (saved.slot slot)).previous.vertex =
      saved.oldVertex (source.corner slot).previous.vertex := by
  let opposite := (source.corner slot).previous
  have transport := placed.corner_of_slot (source.slot opposite) (by rw [source.corner_slot]; exact inside)
  rw [source.corner_slot] at transport
  have label := saved.laws.slot_vertex (source.slot opposite)
  rw [source.corner_slot, transport] at label
  rw [placed.corner_of_slot slot inside]
  exact label

/-- A split along an edge of other original faces preserves the untouched triangle's whole cyclic order. -/
private def keepFaceChoice (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    {face : Fin (otherFaces + 1)} (placed : UntouchedFace saved face)
    (elsewhere : ∀ sample, request index = some sample → ∀ side, (source.corner (.interior index side)).face ≠ face)
    (choice : Choice saved index) : UntouchedFace (advanceChoice saved index choice).target face := by
  cases choice with
  | unasked _ => exact placed
  | placed _ _ => exact placed
  | split selected sides sample accepted _ =>
    have different (side : Bool) : placed.current ≠ (saved.checked.corner (.interior selected side)).face := by
      intro same
      have selectedParent := saved.laws.slot_parent (.interior index side)
      rw [sides side] at selectedParent
      exact elsewhere sample accepted side
        (selectedParent.symm.trans ((congrArg saved.faceParent same).symm.trans placed.parent))
    refine ⟨oldFace saved.checked selected placed.current, fun position => ?_⟩
    change (incidence saved.checked selected).corner
      (oldSlot saved.checked selected (saved.slot (source.slot ⟨face, position⟩))) = _
    rw [incidence_oldSlot, placed.corner]
    exact edgeCorner_unchanged saved.checked selected ⟨placed.current, position⟩ (different false) (different true)

/-- A scheduled request on other original faces leaves this original triangle whole. -/
public def keepFace (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    {face : Fin (otherFaces + 1)} (placed : UntouchedFace saved face)
    (elsewhere : ∀ sample, request index = some sample → ∀ side, (source.corner (.interior index side)).face ≠ face) :
    UntouchedFace (saved.advance index).target face :=
  keepFaceChoice saved index placed elsewhere (choose saved index)

/-- A different original request cannot preempt the first insertion of this original pair. -/
private theorem keepFreshChoice (saved : Schedule source points request)
    (index later : Fin original.internalEdges.length) (different : later ≠ index)
    (fresh : (saved.pair later).vertex = none) (choice : Choice saved index) :
    ((advanceChoice saved index choice).target.pair later).vertex = none := by
  cases choice with
  | unasked _ => exact fresh
  | placed _ _ => exact fresh
  | split selected sides sample accepted _ =>
    change (pairAfter saved index selected sides sample accepted later).vertex = none
    unfold pairAfter
    rw [dite_eq_right different]
    cases reading : saved.pair later with
    | intact _ _ => rfl
    | inserted _ _ _ =>
      rw [reading] at fresh
      cases fresh

set_option genInjectivity false in
/-- The actual final chord from an original cut edge to its original opposite vertex. -/
public structure VertexChord (index : Fin original.internalEdges.length) (side : Bool) (sample : Point)
    (target : Schedule source points request) where
  /-- The actual final paired edge that was created by the original one-edge cut. -/
  chord : ProtectedPair target
  /-- The exact final insertion of the specified original paired sample. -/
  appended : Fin target.vertexCount
  /-- The original paired index records exactly this appended vertex. -/
  placed : (target.pair index).vertex = some appended
  /-- The appended vertex reads exactly the specified original sample. -/
  point : target.point appended = sample
  /-- The actual final directed seam runs from the new sample to the original opposite vertex. -/
  endpoints : (Slot.interior chord.index false : Slot target.owner).edge =
    ⟨appended, target.oldVertex (source.corner (.interior index side)).previous.vertex⟩
  /-- Both actual final faces retain the same original cut face ancestor. -/
  faces : ∀ reversed, target.pairFace chord.index reversed = (source.corner (.interior index side)).face

/-- When the untouched face's only selected edge is processed now, its actual radial becomes the final chord. -/
private def vertexChordHead (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (side : Bool) (sample : Point) (accepted : request index = some sample)
    (fresh : (saved.pair index).vertex = none)
    (placed : UntouchedFace saved (source.corner (.interior index side)).face)
    (tail : List (Fin original.internalEdges.length)) :
    VertexChord index side sample (saved.run (index :: tail)).target := by
  let choice := choose saved index
  let step := advanceChoice saved index choice
  let ended := step.target.run tail
  match radialChoice saved index side choice with
  | .unasked empty =>
    have conflict := empty.symm.trans accepted
    cases conflict
  | .placed _ reading =>
    have conflict := fresh.symm.trans reading
    cases conflict
  | .created radial =>
    let kept := step.target.keepPairRun radial.edge tail
    let edge := (Slot.interior kept.retained.index false : Slot ended.target.owner).edge
    let oldOriginal := (source.corner (.interior index side)).previous.vertex
    have opposite := placed.previous_vertex (.interior index side) rfl
    rw [radial.sides side] at opposite
    have sameSample := Option.some.inj (radial.requested.symm.trans accepted)
    have read := (kept.points false).trans radial.points
    dsimp only [Schedule.point] at read
    rw [opposite, saved.laws.oldVertex_index, saved.laws.oldVertex_point, sameSample] at read
    refine ⟨kept.retained, edge.start, ?_, congrArg (fun entry => entry.1.2) read, ?_, fun reversed =>
      (kept.faces reversed).trans (radial.faces reversed)⟩
    · have recorded := step.appended sample accepted fresh
      rcases recorded with ⟨initial, initialRead, initialIndex, _⟩
      rcases ended.retained index initial initialRead with ⟨final, record, finalIndex, _⟩
      have edgeIndex : edge.start.val = saved.vertexCount := congrArg (fun entry => entry.1.1) read
      exact record.trans (congrArg some (Fin.ext ((finalIndex.trans initialIndex).trans edgeIndex.symm)))
    · have finishIndex : edge.finish.val = oldOriginal.val := congrArg (fun entry => entry.2.1) read
      have finish : edge.finish = ended.target.oldVertex oldOriginal :=
        Fin.ext (finishIndex.trans (ended.target.laws.oldVertex_index oldOriginal).symm)
      change edge = ⟨edge.start, ended.target.oldVertex oldOriginal⟩
      rw [← finish]

/-- The isolated one-edge request creates its exact chord in the endpoint of the actual request order.

Other original faces may be cut before or after this request. Until its first
visit, all three original corner positions are transported together. The
actual radial then survives the rest of the same original schedule.
-/
public def vertexChord (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (side : Bool) (sample : Point) (accepted : request index = some sample)
    (only : ∀ other, other ≠ index → ∀ direction,
      (source.corner (.interior other direction)).face = (source.corner (.interior index side)).face →
        request other = none)
    (fresh : (saved.pair index).vertex = none)
    (placed : UntouchedFace saved (source.corner (.interior index side)).face) :
    (indices : List (Fin original.internalEdges.length)) → index ∈ indices →
      VertexChord index side sample (saved.run indices).target
  | [], member => nomatch member
  | head :: tail, member => by
    if same : head = index then
      subst head
      exact vertexChordHead saved index side sample accepted fresh placed tail
    else
      let choice := choose saved head
      let step := advanceChoice saved head choice
      have different : index ≠ head := Ne.symm same
      have elsewhere (candidate : Point) (requested : request head = some candidate) (direction : Bool) :
          (source.corner (.interior head direction)).face ≠ (source.corner (.interior index side)).face := by
        intro incident
        have conflict := (only head same direction incident).symm.trans requested
        cases conflict
      have later : index ∈ tail := (List.Membership.mem_cons.mp member).resolve_left different
      exact step.target.vertexChord index side sample accepted only
        (keepFreshChoice saved head index different fresh choice)
        (keepFaceChoice saved head placed elsewhere choice) tail later

/-- Start from the original whole triangle and execute its sole original cut through the given actual list. -/
public def runVertexChord (source : Incidence sourceGluing) (points : Fin vertices → Point)
    (request : Fin original.internalEdges.length → Option Point) (index : Fin original.internalEdges.length)
    (side : Bool) (sample : Point) (accepted : request index = some sample)
    (only : ∀ other, other ≠ index → ∀ direction,
      (source.corner (.interior other direction)).face = (source.corner (.interior index side)).face →
        request other = none)
    (indices : List (Fin original.internalEdges.length)) (member : index ∈ indices) :
    VertexChord index side sample ((start source points request).run indices).target :=
  (start source points request).vertexChord index side sample accepted only rfl (startFace source points request _)
    indices member

set_option genInjectivity false in
/-- After the first edge cut, the other original side has the first inserted vertex opposite it. -/
public structure PendingChord (saved : Schedule source points request) (arc : Arc source) where
  /-- The actual first inserted label in the current triangulation. -/
  first : Fin saved.vertexCount
  /-- The exact original entry pair records this insertion. -/
  inserted : (saved.pair arc.entry).vertex = some first
  /-- The original exit pair has yet to be split. -/
  pending : (saved.pair arc.exit).vertex = none
  /-- The current corner opposite the original exit side is this first insertion. -/
  opposite : (saved.checked.corner (saved.slot (.interior arc.exit arc.exitSide))).previous.vertex = first

/-- Executing the original first request in an otherwise untouched face prepares its exact second chord end. -/
public def beginChord (saved : Schedule source points request) (arc : Arc source)
    (face : UntouchedFace saved (source.corner (.interior arc.entry arc.entrySide)).face)
    (sample : Point) (accepted : request arc.entry = some sample)
    (firstFresh : (saved.pair arc.entry).vertex = none) (lastFresh : (saved.pair arc.exit).vertex = none) :
    PendingChord (saved.advance arc.entry).target arc := by
  unfold advance
  match result : choose saved arc.entry with
  | .unasked empty =>
    have conflict := empty.symm.trans accepted
    cases conflict
  | .placed _ read =>
    have conflict := firstFresh.symm.trans read
    cases conflict
  | .split selected sides value requested fresh =>
    match later : saved.pair arc.exit with
    | .inserted _ _ _ =>
      have failed := lastFresh
      rw [later] at failed
      cases failed
    | .intact exitIndex exitSides =>
      have distinct : exitIndex ≠ selected := by
        intro same
        have slotEq := (exitSides false).trans
          ((congrArg (fun index => Slot.interior index false) same).trans (sides false).symm)
        exact arc.different (Slot.interior.inj (saved.laws.slot_injective _ _ slotEq)).1
      have entryCorner := face.corner_of_slot (.interior arc.entry arc.entrySide) rfl
      have exitCorner := face.corner_of_slot (.interior arc.exit arc.exitSide) arc.sameFace
      rw [sides arc.entrySide] at entryCorner
      rw [exitSides arc.exitSide] at exitCorner
      let localArc : Arc saved.checked := ⟨selected, arc.entrySide, exitIndex, arc.exitSide, distinct,
        (congrArg Corner.face exitCorner).trans (congrArg Corner.face entryCorner).symm⟩
      refine ⟨newVertex saved.vertexCount, ?_,
        keepFreshChoice saved arc.entry arc.exit arc.different lastFresh
          (.split selected sides value requested fresh), ?_⟩
      · have read := splitAt_new saved arc.entry selected sides value requested
        rcases read with ⟨vertex, located, index, _⟩
        exact located.trans (congrArg some (Fin.ext index))
      · change ((incidence saved.checked selected).corner
          (oldSlot saved.checked selected (saved.slot (.interior arc.exit arc.exitSide)))).previous.vertex = _
        rw [exitSides arc.exitSide, oldSlot_internal saved.checked selected exitIndex distinct arc.exitSide]
        exact localArc.transported_opposite

/-- A different requested edge preserves the first insertion opposite the pending original exit side. -/
private def keepPendingChoice (saved : Schedule source points request) (arc : Arc source)
    (pending : PendingChord saved arc) (index : Fin original.internalEdges.length) (different : index ≠ arc.exit)
    (only : arc.OtherEdgesUnrequested request) (choice : Choice saved index) :
    PendingChord (advanceChoice saved index choice).target arc := by
  cases choice with
  | unasked _ => exact pending
  | placed _ _ => exact pending
  | split selected sides sample accepted fresh =>
    have differentFirst : arc.entry ≠ index := by
      intro same
      have here : (saved.pair index).vertex = some pending.first :=
        (congrArg (fun edge => (saved.pair edge).vertex) same).symm.trans pending.inserted
      have contradiction := fresh.symm.trans here
      cases contradiction
    let slot : Slot original := .interior arc.exit arc.exitSide
    let corner := saved.checked.corner (saved.slot slot)
    have apart (side : Bool) : corner.face ≠ (saved.checked.corner (.interior selected side)).face := by
      intro touched
      have chosen := saved.laws.slot_parent (.interior index side)
      rw [sides side] at chosen
      have parent := (saved.laws.slot_parent slot).trans arc.sameFace
      have same := chosen.symm.trans ((congrArg saved.faceParent touched).symm.trans parent)
      have noRequest := only index (Ne.symm differentFirst) different side same
      have contradiction := noRequest.symm.trans accepted
      cases contradiction
    refine ⟨Insertion.oldVertex pending.first, ?_,
      keepFreshChoice saved index arc.exit (Ne.symm different) pending.pending
        (.split selected sides sample accepted fresh), ?_⟩
    · have retained := splitAt_old_inserted saved index selected sides sample accepted arc.entry differentFirst
        pending.first pending.inserted
      rcases retained with ⟨vertex, read, index, _⟩
      exact read.trans (congrArg some (Fin.ext index))
    · have previous : (edgeCorner saved.checked selected corner).previous =
          edgeCorner saved.checked selected corner.previous := by
        rw [edgeCorner_unchanged saved.checked selected corner (apart false) (apart true),
          edgeCorner_unchanged saved.checked selected corner.previous (apart false) (apart true)]
        rfl
      change ((incidence saved.checked selected).corner
        (oldSlot saved.checked selected (saved.slot slot))).previous.vertex = _
      rw [incidence_oldSlot, previous]
      exact (edgeCorner_vertex saved.checked selected corner.previous).trans
        (congrArg Insertion.oldVertex pending.opposite)

set_option genInjectivity false in
/-- The actual final chord between the original entry and exit requests after both are split. -/
public structure EdgeChord (arc : Arc source) (target : Schedule source points request) where
  /-- The protected paired slot of the actual chord. -/
  seam : ProtectedPair target
  /-- The direction of the recorded original entry-to-exit segment. -/
  side : Bool
  /-- The exact final inserted entry label. -/
  first : Fin target.vertexCount
  /-- The exact final inserted exit label. -/
  last : Fin target.vertexCount
  /-- The original pair of the entry edge reads its actual first inserted label. -/
  entry : (target.pair arc.entry).vertex = some first
  /-- The original pair of the exit edge reads its actual last inserted label. -/
  exit : (target.pair arc.exit).vertex = some last
  /-- The actual final directed seam joins exactly the two original inserted endpoints. -/
  endpoints : (Slot.interior seam.index side : Slot target.owner).edge = ⟨first, last⟩
  /-- Both incident final faces retain the two-cut face's exact original ancestor. -/
  faces : ∀ direction, target.pairFace seam.index direction = (source.corner (.interior arc.entry arc.entrySide)).face

/-- Splitting the pending second side now creates the exact final chord through the actual later requests. -/
private def edgeChordHead (saved : Schedule source points request) (arc : Arc source)
    (pending : PendingChord saved arc) (sample : Point) (accepted : request arc.exit = some sample)
    (tail : List (Fin original.internalEdges.length)) : EdgeChord arc (saved.run (arc.exit :: tail)).target := by
  let choice := choose saved arc.exit
  let step := advanceChoice saved arc.exit choice
  let ended := step.target.run tail
  match radialChoice saved arc.exit arc.exitSide choice with
  | .unasked empty =>
    have conflict := empty.symm.trans accepted
    cases conflict
  | .placed _ read =>
    have conflict := pending.pending.symm.trans read
    cases conflict
  | .created radial =>
    let kept := step.target.keepPairRun radial.edge tail
    let edge := (Slot.interior kept.retained.index false : Slot ended.target.owner).edge
    have opposite := pending.opposite
    rw [radial.sides arc.exitSide] at opposite
    have pairRead := (kept.points false).trans radial.points
    rw [opposite] at pairRead
    have entryIndex : edge.finish.val = pending.first.val := congrArg (fun e => e.2.1) pairRead
    have exitIndex : edge.start.val = saved.vertexCount := congrArg (fun e => e.1.1) pairRead
    refine ⟨kept.retained, true, edge.finish, edge.start, ?_, ?_, ?_, fun side =>
      ((kept.faces side).trans (radial.faces side)).trans arc.sameFace⟩
    · rcases step.retained arc.entry pending.first pending.inserted with ⟨advanced, firstRead, advancedIndex, _⟩
      rcases ended.retained arc.entry advanced firstRead with ⟨final, owns, finalIndex, _⟩
      exact owns.trans (congrArg some (Fin.ext ((finalIndex.trans advancedIndex).trans entryIndex.symm)))
    · rcases step.appended sample accepted pending.pending with ⟨appended, firstRead, madeIndex, _⟩
      rcases ended.retained arc.exit appended firstRead with ⟨final, owns, finalIndex, _⟩
      exact owns.trans (congrArg some (Fin.ext ((finalIndex.trans madeIndex).trans exitIndex.symm)))
    · have opposite := Slot.opposite_edge kept.retained.index false
      exact opposite

/-- Finish a two-edge chord after its first original request has been visited. -/
private def finishChord (saved : Schedule source points request) (arc : Arc source)
    (pending : PendingChord saved arc) (sample : Point) (accepted : request arc.exit = some sample)
    (only : arc.OtherEdgesUnrequested request) :
    (indices : List (Fin original.internalEdges.length)) → arc.exit ∈ indices →
      EdgeChord arc (saved.run indices).target
  | [], member => nomatch member
  | head :: tail, member => by
    if same : head = arc.exit then
      subst head
      exact edgeChordHead saved arc pending sample accepted tail
    else
      let choice := choose saved head
      let step := advanceChoice saved head choice
      let next := keepPendingChoice saved arc pending head same only choice
      exact finishChord step.target arc next sample accepted only tail
        ((List.Membership.mem_cons.mp member).resolve_left (Ne.symm same))

/-- The original chord with the same source face and reversed original entry and exit. -/
private def reverseArc (arc : Arc source) : Arc source :=
  ⟨arc.exit, arc.exitSide, arc.entry, arc.entrySide, Ne.symm arc.different, arc.sameFace.symm⟩

/-- Recover the original direction when the original exit was the first visited pair. -/
private def reverseChord (arc : Arc source) {target : Schedule source points request}
    (born : EdgeChord (reverseArc arc) target) : EdgeChord arc target := by
  refine ⟨born.seam, !born.side, born.last, born.first, born.exit, born.entry, ?_, fun side =>
    (born.faces side).trans arc.sameFace⟩
  exact (Slot.opposite_edge born.seam.index born.side).trans
    (congrArg Stokes.OrientedEdge.reverse born.endpoints)

/-- The actual schedule creates the full two-edge chord in whichever request order it visits.

The first selected edge creates the opposite vertex of the still-live second
edge's exact child occurrence. All other requested edges preserve that
occurrence, and the second split creates the protected final chord.
-/
public def edgeChord (saved : Schedule source points request) (arc : Arc source) (first last : Point)
    (entry : request arc.entry = some first) (exit : request arc.exit = some last)
    (only : arc.OtherEdgesUnrequested request)
    (entryFresh : (saved.pair arc.entry).vertex = none) (exitFresh : (saved.pair arc.exit).vertex = none)
    (placed : UntouchedFace saved (source.corner (.interior arc.entry arc.entrySide)).face) :
    (indices : List (Fin original.internalEdges.length)) → arc.entry ∈ indices → arc.exit ∈ indices →
      EdgeChord arc (saved.run indices).target
  | [], entryMember, _ => nomatch entryMember
  | head :: tail, entryMember, exitMember => by
    if firstHere : head = arc.entry then
      subst head
      let next := saved.advance arc.entry
      let pending := saved.beginChord arc placed first entry entryFresh exitFresh
      exact finishChord next.target arc pending last exit only tail
        ((List.Membership.mem_cons.mp exitMember).resolve_left arc.different)
    else if lastHere : head = arc.exit then
      subst head
      let swapped := reverseArc arc
      let next := saved.advance arc.exit
      let starting := Eq.mp (congrArg (UntouchedFace saved) arc.sameFace.symm) placed
      let pending := saved.beginChord swapped starting last exit exitFresh entryFresh
      have permitted : swapped.OtherEdgesUnrequested request := fun index awayExit awayEntry side incident =>
        only index awayEntry awayExit side (incident.trans arc.sameFace)
      exact reverseChord arc (finishChord next.target swapped pending first entry permitted tail
        ((List.Membership.mem_cons.mp entryMember).resolve_left (Ne.symm arc.different)))
    else
      let choice := choose saved head
      let step := advanceChoice saved head choice
      have elsewhere (sample : Point) (accepted : request head = some sample) (side : Bool) :
          (source.corner (.interior head side)).face ≠ (source.corner (.interior arc.entry arc.entrySide)).face := by
        intro incident
        have conflict := (only head firstHere lastHere side incident).symm.trans accepted
        cases conflict
      exact step.target.edgeChord arc first last entry exit only
        (keepFreshChoice saved head arc.entry (Ne.symm firstHere) entryFresh choice)
        (keepFreshChoice saved head arc.exit (Ne.symm lastHere) exitFresh choice)
        (keepFaceChoice saved head placed elsewhere choice) tail
        ((List.Membership.mem_cons.mp entryMember).resolve_left (Ne.symm firstHere))
        ((List.Membership.mem_cons.mp exitMember).resolve_left (Ne.symm lastHere))

/-- Create a chord from two original samples in the same original face of the actual scheduled endpoint. -/
public def runEdgeChord (source : Incidence sourceGluing) (points : Fin vertices → Point)
    (request : Fin original.internalEdges.length → Option Point) (arc : Arc source) (first last : Point)
    (entry : request arc.entry = some first) (exit : request arc.exit = some last)
    (only : arc.OtherEdgesUnrequested request) (indices : List (Fin original.internalEdges.length))
    (entryMember : arc.entry ∈ indices) (exitMember : arc.exit ∈ indices) :
    EdgeChord arc ((start source points request).run indices).target :=
  (start source points request).edgeChord arc first last entry exit only rfl rfl (startFace source points request _)
    indices entryMember exitMember

/-- Schedule every bounded original pair once in bank order and expose exhaustive request coverage. -/
public def runAll (saved : Schedule source points request) :
    {result : Schedule source points request // ∀ index sample, request index = some sample → result.Inserted index} :=
  let finished := saved.run (List.ofFn id)
  ⟨finished.target, fun index => finished.complete index (List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)⟩

/-- The exhaustive original-pair scheduler keeps the endpoint of the same original-index list. -/
public theorem runAll_target (saved : Schedule source points request) :
    saved.runAll.val = (saved.run (List.ofFn id)).target := (rfl)

/-- A condition on the actual two forward endpoint positions of a current internal edge. -/
@[expose] public def PairSatisfies (saved : Schedule source points request) (safe : Point → Point → Prop)
    (pair : Fin saved.owner.internalEdges.length) : Prop :=
  let edge := (Slot.interior pair false : Slot saved.owner).edge
  safe (saved.point edge.start) (saved.point edge.finish)

/-- A current edge either satisfies the condition already or retains a still-requested original pair. -/
private def SafeOrPending (saved : Schedule source points request) (safe : Point → Point → Prop)
    (pair : Fin saved.owner.internalEdges.length) : Prop :=
  saved.PairSatisfies safe pair ∨ ∃ index sample, request index = some sample ∧
    (saved.pair index).vertex = none ∧ saved.slot (.interior index false) = .interior pair false

/-- Every new half of the actual selected edge has the same inserted sample as one endpoint. -/
private theorem halfSatisfies (saved : Schedule source points request) (selected : Fin saved.owner.internalEdges.length)
    (safe : Point → Point → Prop) (sample : Point) (star : ∀ point, safe sample point ∧ safe point sample)
    (half : Fin 2) :
    let edge := (Slot.interior (halfIndex saved.checked selected half) false :
      Slot (ofEdge saved.checked selected)).edge
    let values := Data.Fin.lastCases sample saved.point
    safe (values edge.start) (values edge.finish) := by
  let edge := (Slot.interior (halfIndex saved.checked selected half) false : Slot (ofEdge saved.checked selected)).edge
  let values := Data.Fin.lastCases sample saved.point
  have reads : edge =
      (EdgeSplit.boundaryHalves (saved.checked.corner (.interior selected false)))[half.val]'half.isLt :=
    half_readback saved.checked selected half
  change safe (values edge.start) (values edge.finish)
  rw [reads]
  rcases (by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  · change safe (values _) (Data.Fin.lastCases sample saved.point (Fin.last saved.vertexCount))
    rw [Data.Fin.lastCases_last]
    exact (star _).2
  · change safe (Data.Fin.lastCases sample saved.point (Fin.last saved.vertexCount)) (values _)
    rw [Data.Fin.lastCases_last]
    exact (star _).1

/-- Each new radial has the same inserted sample as its forward starting endpoint. -/
private theorem radialSatisfies (saved : Schedule source points request)
    (selected : Fin saved.owner.internalEdges.length)
    (safe : Point → Point → Prop) (sample : Point) (star : ∀ point, safe sample point ∧ safe point sample)
    (parent : Bool) :
    let edge := (Slot.interior (radialIndex saved.checked selected parent) false : Slot
      (ofEdge saved.checked selected)).edge
    let values := Data.Fin.lastCases sample saved.point
    safe (values edge.start) (values edge.finish) := by
  let edge := (Slot.interior (radialIndex saved.checked selected parent) false : Slot
    (ofEdge saved.checked selected)).edge
  let values := Data.Fin.lastCases sample saved.point
  have reads : edge = EdgeSplit.radialEdge (saved.checked.corner (.interior selected parent)) :=
    radial_readback saved.checked selected parent
  change safe (values edge.start) (values edge.finish)
  rw [reads]
  change safe (Data.Fin.lastCases sample saved.point (Fin.last saved.vertexCount)) (values _)
  rw [Data.Fin.lastCases_last]
  exact (star _).1

/-- All actual edges of a split retain either a safe endpoint pair or a still-pending request. -/
private theorem splitSafe (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (safe : Point → Point → Prop) (selected : Fin saved.owner.internalEdges.length)
    (sides : ∀ side, saved.slot (.interior index side) = .interior selected side)
    (sample : Point) (accepted : request index = some sample) (fresh : (saved.pair index).vertex = none)
    (star : ∀ point, safe sample point ∧ safe point sample)
    (before : ∀ pair, SafeOrPending saved safe pair) :
    let next := splitAt saved index selected sides sample accepted
    ∀ pair, SafeOrPending next safe pair := by
  let next := splitAt saved index selected sides sample accepted
  change ∀ pair : Fin next.owner.internalEdges.length, SafeOrPending next safe pair
  intro pair
  by_cases isHalf : pair.val < 2
  · let half : Fin 2 := ⟨pair.val, isHalf⟩
    have same : pair = halfIndex saved.checked selected half := Fin.ext rfl
    rw [same]
    exact Or.inl (halfSatisfies saved selected safe sample star half)
  · by_cases isFirstRadial : pair.val = 2
    · have same : pair = radialIndex saved.checked selected false := Fin.ext isFirstRadial
      rw [same]
      exact Or.inl (radialSatisfies saved selected safe sample star false)
    · by_cases isLastRadial : pair.val = 3
      · have same : pair = radialIndex saved.checked selected true := Fin.ext isLastRadial
        rw [same]
        exact Or.inl (radialSatisfies saved selected safe sample star true)
      · have unchanged : 4 ≤ pair.val := by omega0
        let prior := originalInternal saved.checked selected pair unchanged
        let different := originalInternal_ne_selected saved.checked selected pair unchanged
        have same : oldInternalIndex saved.checked selected prior different = pair :=
          oldInternal_originalInternal saved.checked selected pair unchanged
        rw [← same]
        rcases before prior with satisfied | ⟨origin, value, requested, pending, routed⟩
        · apply Or.inl
          let oldEdge := (Slot.interior prior false : Slot saved.owner).edge
          let newEdge := (Slot.interior (oldInternalIndex saved.checked selected prior different) false : Slot
            (ofEdge saved.checked selected)).edge
          have read : newEdge = oldEdge.map Insertion.oldVertex :=
            oldInternal_readback saved.checked selected prior different
          change safe (Data.Fin.lastCases sample saved.point newEdge.start)
            (Data.Fin.lastCases sample saved.point newEdge.finish)
          rw [read]
          change safe (Data.Fin.lastCases sample saved.point oldEdge.start.castSucc)
            (Data.Fin.lastCases sample saved.point oldEdge.finish.castSucc)
          rw [Data.Fin.lastCases_castSucc, Data.Fin.lastCases_castSucc]
          exact satisfied
        · have other : origin ≠ index := by
            intro equal
            have sameSlot := routed.symm.trans
              ((congrArg (fun edge => saved.slot (.interior edge false)) equal).trans (sides false))
            exact different (Slot.interior.inj sameSlot).1
          refine Or.inr ⟨origin, value, requested,
            keepFreshChoice saved index origin other pending (.split selected sides sample accepted fresh), ?_⟩
          change oldSlot saved.checked selected (saved.slot (.interior origin false)) = _
          exact (congrArg (oldSlot saved.checked selected) routed).trans
            (oldSlot_internal saved.checked selected prior different false)

/-- One step preserves the actual edge coverage property through the normal original request selection. -/
private theorem advanceSafe (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (safe : Point → Point → Prop)
    (star : ∀ index sample, request index = some sample → ∀ point, safe sample point ∧ safe point sample)
    (before : ∀ pair, SafeOrPending saved safe pair) (choice : Choice saved index) :
    ∀ pair, SafeOrPending (advanceChoice saved index choice).target safe pair :=
  match choice with
  | .unasked _ => before
  | .placed _ _ => before
  | .split selected sides sample accepted fresh =>
    splitSafe saved index safe selected sides sample accepted fresh (star index sample accepted) before

/-- All internal edges are safe or pending throughout the actual scheduled list. -/
private theorem runSafe (saved : Schedule source points request) (safe : Point → Point → Prop)
    (star : ∀ index sample, request index = some sample → ∀ point, safe sample point ∧ safe point sample)
    (before : ∀ pair, SafeOrPending saved safe pair) :
    (indices : List (Fin original.internalEdges.length)) →
    ∀ pair, SafeOrPending (saved.run indices).target safe pair
  | [] => before
  | index :: tail =>
    let choice := choose saved index
    let step := advanceChoice saved index choice
    step.target.runSafe safe star (advanceSafe saved index safe star before choice) tail

/-- In the completed original schedule every actual internal edge satisfies the endpoint condition.

Original unrequested edges must satisfy it. Every requested sample must
satisfy it against any other point in either direction. Old edges retain
their original positions, and every new half and radial has the inserted
sample as one endpoint. Exhaustive original request coverage excludes all
still-pending original pairs.
-/
public theorem runAll_pairs (safe : Point → Point → Prop)
    (unasked : ∀ index, request index = none → let edge := (Slot.interior index false : Slot original).edge
      safe (points edge.start) (points edge.finish))
    (star : ∀ index sample, request index = some sample → ∀ point, safe sample point ∧ safe point sample) :
    ∀ pair, ((start source points request).runAll.val).PairSatisfies safe pair := by
  let initial := start source points request
  let indices := List.ofFn (fun index : Fin original.internalEdges.length => index)
  let finished := initial.run indices
  have coverage (pair : Fin initial.owner.internalEdges.length) : SafeOrPending initial safe pair := by
    change Fin original.internalEdges.length at pair
    cases requested : request pair with
    | none => exact Or.inl (unasked pair requested)
    | some sample => exact Or.inr ⟨pair, sample, requested, rfl, rfl⟩
  change ∀ pair, initial.runAll.val.PairSatisfies safe pair
  rw [initial.runAll_target]
  intro pair
  rcases runSafe initial safe star coverage indices pair with satisfied | ⟨index, sample, requested, pending, _⟩
  · exact satisfied
  · have member : index ∈ indices := List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
    rcases finished.complete index member sample requested with ⟨vertex, found⟩
    have contradiction := pending.symm.trans found
    cases contradiction

/-- Every executed original split keeps the whole original Euler count. -/
public theorem euler_eq (saved : Schedule source points request) :
    saved.owner.eulerCharacteristic = original.eulerCharacteristic := saved.path.euler_eq

/-- Each actual ordered face satisfies a predicate indexed by its original face parent. -/
@[expose] public def FacesSatisfy (saved : Schedule source points request)
    (property : Fin (otherFaces + 1) → Point → Point → Point → Prop) : Prop :=
  ∀ face, let triangle := saved.owner.faces face
    property (saved.faceParent face) (saved.point triangle.first) (saved.point triangle.second)
      (saved.point triangle.third)

section Faces

variable (property : Fin (otherFaces + 1) → Point → Point → Point → Prop)
  (admissible : Point → Point → Point → Prop)

/-- The same face predicate holds after rotating to any of its actual corner occurrences. -/
private theorem faceAt (saved : Schedule source points request) (before : saved.FacesSatisfy property)
    (cyclic : ∀ parent first last third, property parent first last third → property parent last third first)
    (corner : Corner saved.owner) :
    property (saved.faceParent corner.face) (saved.point corner.vertex) (saved.point corner.next.vertex)
      (saved.point corner.previous.vertex) := by
  rcases corner with ⟨face, position⟩
  have casesPosition : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2 := by decide +kernel
  rcases casesPosition position with rfl | rfl | rfl
  · exact before face
  · exact cyclic _ _ _ _ (before face)
  · exact cyclic _ _ _ _ (cyclic _ _ _ _ (before face))

/-- A requested sample satisfies the edge predicate on either actual live incident occurrence. -/
private theorem localAdmissible (saved : Schedule source points request)
    (tested : ∀ index sample, request index = some sample →
      let edge := (Slot.interior index false : Slot original).edge
      admissible (points edge.start) (points edge.finish) sample)
    (reverse : ∀ {first last sample}, admissible first last sample → admissible last first sample)
    (chosen : Fin original.internalEdges.length) (selected : Fin saved.owner.internalEdges.length)
    (sides : ∀ reversed, saved.slot (.interior chosen reversed) = .interior selected reversed)
    (sample : Point) (accepted : request chosen = some sample) (side : Bool) :
    let corner := saved.checked.corner (.interior selected side)
    admissible (saved.point corner.vertex) (saved.point corner.next.vertex) sample := by
  let corner := saved.checked.corner (.interior selected side)
  let originalEdge := (Slot.interior chosen side : Slot original).edge
  have read : corner.edge = originalEdge.map saved.oldVertex :=
    (saved.checked.corner_edge (.interior selected side)).trans (saved.intact_edge chosen selected sides side)
  have starts : corner.vertex = saved.oldVertex originalEdge.start := congrArg Stokes.OrientedEdge.start read
  have ends : corner.next.vertex = saved.oldVertex originalEdge.finish := congrArg Stokes.OrientedEdge.finish read
  change admissible (saved.state.point corner.vertex) (saved.state.point corner.next.vertex) sample
  rw [starts, ends, saved.laws.oldVertex_point, saved.laws.oldVertex_point]
  cases side
  · exact tested chosen sample accepted
  · have backwards : (Slot.interior chosen true : Slot original).edge =
        ((Slot.interior chosen false : Slot original).edge).reverse := Slot.opposite_edge chosen false
    change admissible (points (Slot.interior chosen true : Slot original).edge.start)
      (points (Slot.interior chosen true : Slot original).edge.finish) sample
    rw [backwards]
    exact reverse (tested chosen sample accepted)

/-- A single exact live split preserves the original face-indexed property on both children and its untouched tail. -/
private theorem splitFaces (saved : Schedule source points request)
    (before : saved.FacesSatisfy property)
    (cyclic : ∀ parent first last third, property parent first last third → property parent last third first)
    (tested : ∀ index sample, request index = some sample →
      let edge := (Slot.interior index false : Slot original).edge
      admissible (points edge.start) (points edge.finish) sample)
    (reverse : ∀ {first last sample}, admissible first last sample → admissible last first sample)
    (divide : ∀ parent first last third sample, property parent first last third → admissible first last sample →
      property parent first sample third ∧ property parent sample last third)
    (chosen : Fin original.internalEdges.length) (selected : Fin saved.owner.internalEdges.length)
    (sides : ∀ reversed, saved.slot (.interior chosen reversed) = .interior selected reversed)
    (sample : Point) (accepted : request chosen = some sample) :
    (saved.splitAt chosen selected sides sample accepted).FacesSatisfy property := by
  let enlarged := ofEdge saved.checked selected
  let reading := Data.Fin.lastCases sample saved.point
  let parent := parentFace saved.checked selected
  have old (vertex : Fin saved.vertexCount) : reading (Insertion.oldVertex vertex) = saved.point vertex :=
    Data.Fin.lastCases_castSucc sample saved.point vertex
  have inserted : reading (newVertex saved.vertexCount) = sample := Data.Fin.lastCases_last sample saved.point
  have child (side : Bool) (half : Fin 2) :
      let current := childFace saved.checked selected (childPosition side half)
      let triangle := enlarged.faces current
      property (saved.faceParent (parent current)) (reading triangle.first) (reading triangle.second)
        (reading triangle.third) := by
    let corner := saved.checked.corner (.interior selected side)
    have atCorner := faceAt property saved before cyclic corner
    have atEdge := localAdmissible admissible saved tested reverse chosen selected sides sample accepted side
    have pieces := divide (saved.faceParent corner.face) (saved.point corner.vertex) (saved.point corner.next.vertex)
      (saved.point corner.previous.vertex) sample atCorner atEdge
    dsimp only
    change property (saved.faceParent (parentFace saved.checked selected _))
      (reading ((ofEdge saved.checked selected).faces _).first)
      (reading ((ofEdge saved.checked selected).faces _).second)
      (reading ((ofEdge saved.checked selected).faces _).third)
    rw [parentFace_child, faces_parent]
    have halves : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
    rcases halves half with rfl | rfl
    · change property (saved.faceParent corner.face) (reading (Insertion.oldVertex corner.vertex))
        (reading (newVertex saved.vertexCount)) (reading (Insertion.oldVertex corner.previous.vertex))
      rw [old, inserted, old]
      exact pieces.1
    · change property (saved.faceParent corner.face) (reading (newVertex saved.vertexCount))
        (reading (Insertion.oldVertex corner.next.vertex)) (reading (Insertion.oldVertex corner.previous.vertex))
      rw [inserted, old, old]
      exact pieces.2
  intro face
  change property (saved.faceParent (parent face)) (reading (enlarged.faces face).first)
    (reading (enlarged.faces face).second) (reading (enlarged.faces face).third)
  if low : face.val < 2 then
    have index : face = childFace saved.checked selected (childPosition false ⟨face.val, low⟩) := Fin.ext rfl
    rw [index]
    exact child false ⟨face.val, low⟩
  else if high : face.val < 4 then
    let half : Fin 2 := ⟨face.val - 2, by omega0⟩
    have index : face = childFace saved.checked selected (childPosition true half) := by
      apply Fin.ext
      change face.val = face.val - 2 + 2
      omega0
    rw [index]
    exact child true half
  else
    let sourceFace := originalFace saved.checked selected face
    have parentRead : parent face = sourceFace := parentFace_original saved.checked selected face high
    have read : enlarged.faces face = (saved.owner.faces sourceFace).map Insertion.oldVertex := by
      change Interior.faces saved.checked selected face = _
      unfold Interior.faces facesInOrder
      rw [dite_eq_right high]
      rfl
    rw [parentRead, read]
    change property (saved.faceParent sourceFace) (reading (Insertion.oldVertex (saved.owner.faces sourceFace).first))
      (reading (Insertion.oldVertex (saved.owner.faces sourceFace).second))
      (reading (Insertion.oldVertex (saved.owner.faces sourceFace).third))
    rw [old, old, old]
    exact before sourceFace

/-- One original schedule selection preserves the same actual ordered face property. -/
private theorem advanceFaces (saved : Schedule source points request) (index : Fin original.internalEdges.length)
    (before : saved.FacesSatisfy property)
    (cyclic : ∀ parent first last third, property parent first last third → property parent last third first)
    (tested : ∀ index sample, request index = some sample →
      let edge := (Slot.interior index false : Slot original).edge
      admissible (points edge.start) (points edge.finish) sample)
    (reverse : ∀ {first last sample}, admissible first last sample → admissible last first sample)
    (divide : ∀ parent first last third sample, property parent first last third → admissible first last sample →
      property parent first sample third ∧ property parent sample last third) (choice : Choice saved index) :
    (advanceChoice saved index choice).target.FacesSatisfy property :=
  match choice with
  | .unasked _ | .placed _ _ => before
  | .split selected sides sample accepted _ =>
    splitFaces property admissible saved before cyclic tested reverse divide index selected sides sample accepted

/-- Preserve an original face-indexed property along every choice of the actual requested schedule. -/
private theorem runFaces (saved : Schedule source points request)
    (before : saved.FacesSatisfy property)
    (cyclic : ∀ parent first last third, property parent first last third → property parent last third first)
    (tested : ∀ index sample, request index = some sample →
      let edge := (Slot.interior index false : Slot original).edge
      admissible (points edge.start) (points edge.finish) sample)
    (reverse : ∀ {first last sample}, admissible first last sample → admissible last first sample)
    (divide : ∀ parent first last third sample, property parent first last third → admissible first last sample →
      property parent first sample third ∧ property parent sample last third) :
    (indices : List (Fin original.internalEdges.length)) → (saved.run indices).target.FacesSatisfy property
  | [] => before
  | index :: tail =>
    let choice := choose saved index
    let step := advanceChoice saved index choice
    runFaces step.target
      (advanceFaces property admissible saved index before cyclic tested reverse divide choice)
      cyclic tested reverse divide tail

/-- Every face in the full original-pair schedule inherits its original face property.

The local rule acts on the retained actual live edge in either orientation. The schedule uses
its existing selection, subdivision and parent map, including triangles cut on more than one edge.
-/
public theorem runAll_faces
    (initial : ∀ face, let triangle := original.faces face
      property face (points triangle.first) (points triangle.second) (points triangle.third))
    (cyclic : ∀ parent first last third, property parent first last third → property parent last third first)
    (tested : ∀ index sample, request index = some sample →
      let edge := (Slot.interior index false : Slot original).edge
      admissible (points edge.start) (points edge.finish) sample)
    (reverse : ∀ {first last sample}, admissible first last sample → admissible last first sample)
    (divide : ∀ parent first last third sample, property parent first last third → admissible first last sample →
      property parent first sample third ∧ property parent sample last third) :
    (start source points request).runAll.val.FacesSatisfy property :=
  runFaces property admissible (start source points request) initial cyclic tested reverse divide (List.ofFn id)

end Faces

end Schedule
end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
