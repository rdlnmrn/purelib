module

public import Purelib.Topology.Surface.Triangulation.Preparation
public import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.List.Membership
import Purelib.Data.List.Filter
import Purelib.Data.List.Permutation
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.Fin.Cardinality

/-!
# Original boundary cells and checked boundary vertices

Each actual boundary cell has one original start and finish vertex. Exhaustive
checked links identify one outgoing and one incoming boundary cell at each
boundary vertex. Both correspondences retain the original bounded cell bank;
equal endpoints in different cells are never used as cell identities.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

namespace OccurrenceIncidence

variable {orders : Fin vertexCount → LinkOrder owner}

/-- The actual original corner of a boundary slot has no outgoing link successor. -/
theorem successor_boundary_corner (checked : OccurrenceIncidence gluing) (index : Fin owner.boundary.length) :
    checked.successor (checked.corner (.boundary index)) = none := by
  unfold successor
  rewrite [checked.mate_of_boundary _ index (checked.slot_corner (.boundary index))]
  rfl

/-- The next original corner after a boundary edge has no incoming link predecessor. -/
theorem predecessor_boundary_next (checked : OccurrenceIncidence gluing) (index : Fin owner.boundary.length) :
    checked.predecessor (checked.corner (.boundary index)).next = none := by
  unfold predecessor
  rewrite [Corner.previous_next]
  exact checked.mate_of_boundary _ index (checked.slot_corner (.boundary index))

/-- The original boundary slot's corner reads that same retained cell's actual start vertex. -/
theorem boundary_corner_vertex (checked : OccurrenceIncidence gluing) (index : Fin owner.boundary.length) :
    (checked.corner (.boundary index)).vertex = (owner.boundary[index.val]'index.isLt).start := by
  have same := checked.slot_edge (checked.corner (.boundary index))
  rewrite [checked.slot_corner] at same
  exact congrArg Stokes.OrientedEdge.start same.symm

/-- The original boundary slot's next corner reads that same retained cell's actual finish vertex. -/
theorem boundary_next_vertex (checked : OccurrenceIncidence gluing) (index : Fin owner.boundary.length) :
    (checked.corner (.boundary index)).next.vertex = (owner.boundary[index.val]'index.isLt).finish := by
  have same := checked.slot_edge (checked.corner (.boundary index))
  rewrite [checked.slot_corner] at same
  exact congrArg Stokes.OrientedEdge.finish same.symm

/-- The exact original vertices whose retained checked links are boundary paths. -/
@[expose] def BoundaryVertex (_checked : OccurrenceIncidence gluing)
    (_links : ∀ vertex, _checked.VertexLink vertex (orders vertex)) : Type :=
  { vertex : Fin vertexCount // (orders vertex).closed = false }

/-- The final original corner of a boundary link is assigned to an actual original boundary cell. -/
theorem last_slot_boundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    ∃ index : Fin owner.boundary.length, checked.slot (links vertex.val).last = .boundary index := by
  cases slotEq : checked.slot (links vertex.val).last with
  | boundary index => exact ⟨index, rfl⟩
  | interior index reversed =>
      have absent := ((links vertex.val).endpoints_of_path vertex.property).2
      unfold OccurrenceIncidence.successor at absent
      rewrite [checked.mate_of_internal _ index reversed slotEq] at absent
      cases absent

/-- The incoming original edge of the first boundary-link corner is an actual original boundary cell. -/
theorem first_previous_slot_boundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    ∃ index : Fin owner.boundary.length, checked.slot (links vertex.val).first.previous = .boundary index := by
  cases slotEq : checked.slot (links vertex.val).first.previous with
  | boundary index => exact ⟨index, rfl⟩
  | interior index reversed =>
      have absent := ((links vertex.val).endpoints_of_path vertex.property).1
      unfold OccurrenceIncidence.predecessor at absent
      rewrite [checked.mate_of_internal _ index reversed slotEq] at absent
      cases absent

/-- Read the original outgoing boundary-cell index directly from the same final retained link corner. -/
@[expose] def outgoingBoundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) : Fin owner.boundary.length :=
  match slotEq : checked.slot (links vertex.val).last with
  | .boundary index => index
  | .interior _ _ => False.elim (by
      rcases checked.last_slot_boundary links vertex with ⟨index, boundary⟩
      rewrite [slotEq] at boundary
      cases boundary)

/-- The outgoing index keeps the exact original slot of that same retained final link corner. -/
theorem outgoingBoundary_slot (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    checked.slot (links vertex.val).last = .boundary (checked.outgoingBoundary links vertex) := by
  unfold outgoingBoundary
  split
  · assumption
  · rcases checked.last_slot_boundary links vertex with ⟨index, boundary⟩
    rename_i slotEq
    rewrite [slotEq] at boundary
    cases boundary

/-- Read the original incoming boundary-cell index from the first retained link corner's actual previous edge. -/
@[expose] def incomingBoundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) : Fin owner.boundary.length :=
  match slotEq : checked.slot (links vertex.val).first.previous with
  | .boundary index => index
  | .interior _ _ => False.elim (by
      rcases checked.first_previous_slot_boundary links vertex with ⟨index, boundary⟩
      rewrite [slotEq] at boundary
      cases boundary)

/-- The incoming index retains the exact original slot of the first link corner's actual previous edge. -/
theorem incomingBoundary_slot (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    checked.slot (links vertex.val).first.previous = .boundary (checked.incomingBoundary links vertex) := by
  unfold incomingBoundary
  split
  · assumption
  · rcases checked.first_previous_slot_boundary links vertex with ⟨index, boundary⟩
    rename_i slotEq
    rewrite [slotEq] at boundary
    cases boundary

/-- The original incoming boundary edge finishes at the vertex of its retained open link. -/
theorem incomingBoundary_finish (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    (owner.boundary[(checked.incomingBoundary links vertex).val]'(checked.incomingBoundary links vertex).isLt).finish =
      vertex.val := by
  have edge := checked.slot_edge (links vertex.val).first.previous
  rewrite [checked.incomingBoundary_slot links vertex] at edge
  have finish := congrArg Stokes.OrientedEdge.finish edge
  change _ = (links vertex.val).first.previous.next.vertex at finish
  rewrite [Corner.next_previous] at finish
  exact finish.trans (links vertex.val).first_vertex

/-- The original start vertex of a boundary cell has its checked original boundary-path link. -/
@[expose] def boundaryStart (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) : checked.BoundaryVertex links :=
  let corner := checked.corner (.boundary index)
  ⟨corner.vertex, (links corner.vertex).path_of_successor_none corner rfl
    (checked.successor_boundary_corner index)⟩

/-- The original finish vertex of a boundary cell has its checked original boundary-path link. -/
@[expose] def boundaryFinish (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) : checked.BoundaryVertex links :=
  let corner := (checked.corner (.boundary index)).next
  ⟨corner.vertex, (links corner.vertex).path_of_predecessor_none corner rfl
    (checked.predecessor_boundary_next index)⟩

/-- The boundary-start view projects to the same original boundary cell's actual start vertex. -/
theorem boundaryStart_vertex (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) :
    (checked.boundaryStart links index).val = (owner.boundary[index.val]'index.isLt).start :=
  checked.boundary_corner_vertex index

/-- The boundary-finish view projects to the same original boundary cell's actual finish vertex. -/
theorem boundaryFinish_vertex (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) :
    (checked.boundaryFinish links index).val = (owner.boundary[index.val]'index.isLt).finish :=
  checked.boundary_next_vertex index

/-- The original corner of a vertex's outgoing boundary cell is its exact retained final link corner. -/
theorem outgoingBoundary_corner (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    checked.corner (.boundary (checked.outgoingBoundary links vertex)) = (links vertex.val).last := by
  rewrite [← checked.outgoingBoundary_slot links vertex]
  exact checked.corner_slot _

/-- The original corner of a vertex's incoming boundary cell is the first retained link corner's previous corner. -/
theorem incomingBoundary_corner (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    checked.corner (.boundary (checked.incomingBoundary links vertex)) = (links vertex.val).first.previous := by
  rewrite [← checked.incomingBoundary_slot links vertex]
  exact checked.corner_slot _

/-- Reading the start of a vertex's actual outgoing boundary cell returns that same original boundary vertex. -/
theorem boundaryStart_outgoing (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    checked.boundaryStart links (checked.outgoingBoundary links vertex) = vertex := by
  apply Subtype.ext
  change (checked.corner (.boundary (checked.outgoingBoundary links vertex))).vertex = vertex.val
  rewrite [checked.outgoingBoundary_corner links]
  exact (links vertex.val).last_vertex

/-- Reading the finish of a vertex's actual incoming boundary cell returns that same original boundary vertex. -/
theorem boundaryFinish_incoming (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    checked.boundaryFinish links (checked.incomingBoundary links vertex) = vertex := by
  apply Subtype.ext
  change (checked.corner (.boundary (checked.incomingBoundary links vertex))).next.vertex = vertex.val
  rewrite [checked.incomingBoundary_corner links, Corner.next_previous]
  exact (links vertex.val).first_vertex

/-- The actual outgoing boundary cell at an original cell's start is that same retained original cell. -/
theorem outgoing_boundaryStart (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) :
    checked.outgoingBoundary links (checked.boundaryStart links index) = index := by
  let corner := checked.corner (.boundary index)
  have lastEq := (links corner.vertex).eq_last_of_successor_none corner rfl
    (checked.successor_boundary_corner index)
  have slotEq := checked.outgoingBoundary_slot links (checked.boundaryStart links index)
  change checked.slot (links corner.vertex).last = _ at slotEq
  rewrite [← lastEq, checked.slot_corner] at slotEq
  exact (Slot.boundary.inj slotEq).symm

/-- The actual incoming boundary cell at an original cell's finish is that same retained original cell. -/
theorem incoming_boundaryFinish (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) :
    checked.incomingBoundary links (checked.boundaryFinish links index) = index := by
  let corner := (checked.corner (.boundary index)).next
  have firstEq := (links corner.vertex).eq_first_of_predecessor_none corner rfl
    (checked.predecessor_boundary_next index)
  have slotEq := checked.incomingBoundary_slot links (checked.boundaryFinish links index)
  change checked.slot (links corner.vertex).first.previous = _ at slotEq
  rewrite [← firstEq, Corner.previous_next, checked.slot_corner] at slotEq
  exact (Slot.boundary.inj slotEq).symm

/-- Advance along the actual oriented boundary by taking the outgoing cell at the current cell's finish. -/
@[expose] def nextBoundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) : Fin owner.boundary.length :=
  checked.outgoingBoundary links (checked.boundaryFinish links index)

/-- Retreat along the actual oriented boundary by taking the incoming cell at the current cell's start. -/
@[expose] def previousBoundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) : Fin owner.boundary.length :=
  checked.incomingBoundary links (checked.boundaryStart links index)

/-- Retreating after advancing restores the same original boundary-cell index. -/
theorem previous_nextBoundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) :
    checked.previousBoundary links (checked.nextBoundary links index) = index := by
  unfold previousBoundary nextBoundary
  rewrite [checked.boundaryStart_outgoing links]
  exact checked.incoming_boundaryFinish links index

/-- Advancing after retreating restores the same original boundary-cell index. -/
theorem next_previousBoundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) :
    checked.nextBoundary links (checked.previousBoundary links index) = index := by
  unfold previousBoundary nextBoundary
  rewrite [checked.boundaryFinish_incoming links]
  exact checked.outgoing_boundaryStart links index

/-- Successive actual boundary cells have the same original shared finish/start vertex. -/
theorem nextBoundary_endpoints (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) :
    (owner.boundary[(checked.nextBoundary links index).val]'(checked.nextBoundary links index).isLt).start =
      (owner.boundary[index.val]'index.isLt).finish := by
  rewrite [← checked.boundaryStart_vertex links, ← checked.boundaryFinish_vertex links]
  change (checked.boundaryStart links (checked.outgoingBoundary links (checked.boundaryFinish links index))).val = _
  exact congrArg Subtype.val (checked.boundaryStart_outgoing links (checked.boundaryFinish links index))

/-- Materialize the original boundary traversal and inverse as a finite checked permutation. -/
@[expose] def boundaryPermutation (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    Bijection owner.boundary.length owner.boundary.length :=
  let forward := vectorOfFn (checked.nextBoundary links)
  let backward := vectorOfFn (checked.previousBoundary links)
  { forward, backward
    backward_forward := by
      intro index
      rewrite [vectorOfFn_apply, vectorOfFn_apply]
      exact checked.previous_nextBoundary links index
    forward_backward := by
      intro index
      rewrite [vectorOfFn_apply, vectorOfFn_apply]
      exact checked.next_previousBoundary links index }

/-- Enumerate exactly the original boundary vertices in their original bounded vertex order. -/
@[expose] def boundaryVertices (_checked : OccurrenceIncidence gluing)
    (_links : ∀ vertex, _checked.VertexLink vertex (orders vertex)) : List (Fin vertexCount) :=
  (List.ofFn fun vertex : Fin vertexCount => vertex).filter (fun vertex => !(orders vertex).closed)

/-- A retained boundary-vertex occurrence is exactly an original vertex with a boundary-path link. -/
theorem mem_boundaryVertices (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : Fin vertexCount) :
    vertex ∈ checked.boundaryVertices links ↔ (orders vertex).closed = false := by
  constructor
  · intro member
    have selected := (Filter.mem_filter.mp member).2
    cases closed : (orders vertex).closed with
    | false => rfl
    | true => rewrite [closed] at selected; cases selected
  · intro boundary
    apply Filter.mem_filter.mpr
    exact ⟨OfFn.Basic.mem_ofFn.mpr ⟨vertex, rfl⟩, by rewrite [boundary]; rfl⟩

/-- The same original boundary-vertex enumeration has no repeated original vertex indices. -/
theorem boundaryVertices_unique (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    (checked.boundaryVertices links).Nodup :=
  Nodup.filter _ (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))

/-- Read one original boundary-vertex occurrence together with its checked boundary-path identity. -/
@[expose] def boundaryVertexAt (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin (checked.boundaryVertices links).length) : checked.BoundaryVertex links :=
  let vertex := (checked.boundaryVertices links)[index.val]'index.isLt
  ⟨vertex, (checked.mem_boundaryVertices links vertex).mp (List.getElem_mem index.isLt)⟩

/-- Locate an original boundary vertex in the same retained exhaustive boundary-vertex enumeration. -/
@[expose] def boundaryVertexIndex (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) : Fin (checked.boundaryVertices links).length :=
  Membership.indexOf vertex.val (checked.boundaryVertices links) ((checked.mem_boundaryVertices links vertex.val).mpr
    vertex.property)

/-- Reading the coordinate of an original boundary vertex recovers that same original bounded vertex. -/
theorem boundaryVertexAt_index (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (vertex : checked.BoundaryVertex links) :
    checked.boundaryVertexAt links (checked.boundaryVertexIndex links vertex) = vertex := by
  apply Subtype.ext
  exact Membership.indexOf_getElem _ _ _

/-- Locating an enumerated original boundary vertex recovers its same unique retained coordinate. -/
theorem boundaryVertexIndex_at (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin (checked.boundaryVertices links).length) :
    checked.boundaryVertexIndex links (checked.boundaryVertexAt links index) = index := by
  apply Fin.ext
  apply Nodup.getElem_index_injective (checked.boundaryVertices_unique links)
    (checked.boundaryVertexIndex links (checked.boundaryVertexAt links index)).isLt index.isLt
  exact Membership.indexOf_getElem _ _ _

/-- The original enumerated boundary vertices and original boundary cells have two explicit inverse maps. -/
@[expose] def boundaryBijection (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    Bijection (checked.boundaryVertices links).length owner.boundary.length :=
  let vertices := checked.boundaryVertices links
  let toEdge (index : Fin vertices.length) : Fin owner.boundary.length :=
    let vertex := vertices[index.val]'index.isLt
    checked.outgoingBoundary links
      ⟨vertex, (checked.mem_boundaryVertices links vertex).mp (List.getElem_mem index.isLt)⟩
  let toVertex (index : Fin owner.boundary.length) : Fin vertices.length :=
    let vertex := checked.boundaryStart links index
    Membership.indexOf vertex.val vertices ((checked.mem_boundaryVertices links vertex.val).mpr vertex.property)
  let forward := vectorOfFn toEdge
  let backward := vectorOfFn toVertex
  { forward, backward
    backward_forward := by
      intro index
      rewrite [vectorOfFn_apply, vectorOfFn_apply]
      change checked.boundaryVertexIndex links
        (checked.boundaryStart links (checked.outgoingBoundary links (checked.boundaryVertexAt links index))) = index
      rewrite [checked.boundaryStart_outgoing links]
      exact checked.boundaryVertexIndex_at links index
    forward_backward := by
      intro index
      rewrite [vectorOfFn_apply, vectorOfFn_apply]
      change checked.outgoingBoundary links
        (checked.boundaryVertexAt links (checked.boundaryVertexIndex links (checked.boundaryStart links index))) = index
      rewrite [checked.boundaryVertexAt_index links]
      exact checked.outgoing_boundaryStart links index }

/-- The retained boundary correspondence reads the actual outgoing cell of the same original enumerated vertex. -/
theorem boundaryBijection_forward (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin (checked.boundaryVertices links).length) :
    (checked.boundaryBijection links).forward index =
      checked.outgoingBoundary links (checked.boundaryVertexAt links index) :=
  vectorOfFn_apply _ index

/-- The retained inverse correspondence locates the same actual boundary cell's original start vertex. -/
theorem boundaryBijection_backward (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (index : Fin owner.boundary.length) :
    (checked.boundaryBijection links).backward index =
      checked.boundaryVertexIndex links (checked.boundaryStart links index) :=
  vectorOfFn_apply _ index

/-- The original boundary vertex and edge-cell counts agree by their derived actual incidence bijection. -/
theorem boundary_count (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    (checked.boundaryVertices links).length = owner.boundary.length := by
  have forward := Purelib.Data.Fin.Cardinality.fin_card_le_of_injective_direct (checked.boundaryBijection links).forward
    (checked.boundaryBijection links).forward_injective
  have backward := Purelib.Data.Fin.Cardinality.fin_card_le_of_injective_direct
    (checked.boundaryBijection links).backward
    (by
      intro first second same
      have recovered := congrArg (checked.boundaryBijection links).forward same
      rewrite [(checked.boundaryBijection links).forward_backward,
        (checked.boundaryBijection links).forward_backward] at recovered
      exact recovered)
  exact Nat.le_antisymm forward backward

/-- Enumerate the original interior vertices whose retained original links are closed cycles. -/
@[expose] def interiorVertices (_checked : OccurrenceIncidence gluing)
    (_links : ∀ vertex, _checked.VertexLink vertex (orders vertex)) : List (Fin vertexCount) :=
  (List.ofFn fun vertex : Fin vertexCount => vertex).filter (fun vertex => (orders vertex).closed)

/-- Interior and boundary enumerations exhaust the same original bounded vertex bank by complementary filters. -/
theorem vertex_count (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    (checked.interiorVertices links).length + (checked.boundaryVertices links).length = vertexCount := by
  have split := Filter.filter_bool_add_complement_length (List.ofFn fun vertex : Fin vertexCount => vertex)
    (fun vertex => (orders vertex).closed)
  exact split.trans (OfFn.Basic.length_ofFn (function := fun vertex : Fin vertexCount => vertex))

/-- Complementary original Boolean filters partition every occurrence of the same retained list. -/
private theorem complementary_filter_permutation {Item : Type u} (selected : Item → Bool) :
    (items : List Item) → List.Perm (items.filter selected ++ items.filter (fun item => !selected item)) items
  | [] => .nil
  | head :: tail => by
      rewrite [Filter.filter_cons, Filter.filter_cons]
      cases branch : selected head with
      | false =>
          change List.Perm (tail.filter selected ++ head :: tail.filter (fun item => !selected item)) (head :: tail)
          exact (Permutation.move_head head (tail.filter selected)
            (tail.filter (fun item => !selected item))).symm.trans
            (.cons head (complementary_filter_permutation selected tail))
      | true =>
          change List.Perm (head :: (tail.filter selected ++ tail.filter (fun item => !selected item))) (head :: tail)
          exact .cons head (complementary_filter_permutation selected tail)

/-- The actual closed and open checked links exhaust the original bounded vertex bank with its multiplicities. -/
theorem vertex_permutation (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    List.Perm (checked.interiorVertices links ++ checked.boundaryVertices links)
      (List.ofFn (fun vertex : Fin vertexCount => vertex)) :=
  complementary_filter_permutation (fun vertex => (orders vertex).closed) _

end OccurrenceIncidence

namespace Incidence

/-- The actual original corner of a boundary slot has no outgoing link successor. -/
theorem successor_boundary_corner (checked : Incidence gluing) (index : Fin owner.boundary.length) :
    checked.successor (checked.corner (.boundary index)) = none :=
  checked.toOccurrenceIncidence.successor_boundary_corner index

/-- The next original corner after a boundary edge has no incoming link predecessor. -/
theorem predecessor_boundary_next (checked : Incidence gluing) (index : Fin owner.boundary.length) :
    checked.predecessor (checked.corner (.boundary index)).next = none :=
  checked.toOccurrenceIncidence.predecessor_boundary_next index

/-- The original boundary slot's corner reads that same retained cell's actual start vertex. -/
theorem boundary_corner_vertex (checked : Incidence gluing) (index : Fin owner.boundary.length) :
    (checked.corner (.boundary index)).vertex = (owner.boundary[index.val]'index.isLt).start :=
  checked.toOccurrenceIncidence.boundary_corner_vertex index

/-- The original boundary slot's next corner reads that same retained cell's actual finish vertex. -/
theorem boundary_next_vertex (checked : Incidence gluing) (index : Fin owner.boundary.length) :
    (checked.corner (.boundary index)).next.vertex = (owner.boundary[index.val]'index.isLt).finish :=
  checked.toOccurrenceIncidence.boundary_next_vertex index

end Incidence

namespace Manifold

variable {orders : VectorData (LinkOrder owner) vertexCount}

/-- The exact original vertices whose retained checked links are boundary paths. -/
@[expose] def BoundaryVertex (surface : Manifold gluing orders) : Type :=
  surface.incidence.toOccurrenceIncidence.BoundaryVertex surface.links

/-- The final original corner of a boundary link is assigned to an actual original boundary cell. -/
theorem last_slot_boundary (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    ∃ index : Fin owner.boundary.length, surface.incidence.slot (surface.links vertex.val).last = .boundary index :=
  surface.incidence.toOccurrenceIncidence.last_slot_boundary surface.links vertex

/-- The incoming original edge of the first boundary-link corner is an actual original boundary cell. -/
theorem first_previous_slot_boundary (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    ∃ index : Fin owner.boundary.length,
      surface.incidence.slot (surface.links vertex.val).first.previous = .boundary index :=
  surface.incidence.toOccurrenceIncidence.first_previous_slot_boundary surface.links vertex

/-- Read the original outgoing boundary-cell index directly from the same final retained link corner. -/
@[expose] def outgoingBoundary (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    Fin owner.boundary.length :=
  surface.incidence.toOccurrenceIncidence.outgoingBoundary surface.links vertex

/-- The outgoing index keeps the exact original slot of that same retained final link corner. -/
theorem outgoingBoundary_slot (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    surface.incidence.slot (surface.links vertex.val).last = .boundary (surface.outgoingBoundary vertex) :=
  surface.incidence.toOccurrenceIncidence.outgoingBoundary_slot surface.links vertex

/-- Read the original incoming boundary-cell index from the first retained link corner's actual previous edge. -/
@[expose] def incomingBoundary (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    Fin owner.boundary.length :=
  surface.incidence.toOccurrenceIncidence.incomingBoundary surface.links vertex

/-- The incoming index retains the exact original slot of the first link corner's actual previous edge. -/
theorem incomingBoundary_slot (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    surface.incidence.slot (surface.links vertex.val).first.previous =
      .boundary (surface.incomingBoundary vertex) :=
  surface.incidence.toOccurrenceIncidence.incomingBoundary_slot surface.links vertex

/-- The original start vertex of a boundary cell has its checked original boundary-path link. -/
@[expose] def boundaryStart (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    surface.BoundaryVertex :=
  surface.incidence.toOccurrenceIncidence.boundaryStart surface.links index

/-- The original finish vertex of a boundary cell has its checked original boundary-path link. -/
@[expose] def boundaryFinish (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    surface.BoundaryVertex :=
  surface.incidence.toOccurrenceIncidence.boundaryFinish surface.links index

/-- The boundary-start view projects to the same original boundary cell's actual start vertex. -/
theorem boundaryStart_vertex (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    (surface.boundaryStart index).val = (owner.boundary[index.val]'index.isLt).start :=
  surface.incidence.toOccurrenceIncidence.boundaryStart_vertex surface.links index

/-- The boundary-finish view projects to the same original boundary cell's actual finish vertex. -/
theorem boundaryFinish_vertex (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    (surface.boundaryFinish index).val = (owner.boundary[index.val]'index.isLt).finish :=
  surface.incidence.toOccurrenceIncidence.boundaryFinish_vertex surface.links index

/-- The original corner of a vertex's outgoing boundary cell is its exact retained final link corner. -/
theorem outgoingBoundary_corner (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    surface.incidence.corner (.boundary (surface.outgoingBoundary vertex)) = (surface.links vertex.val).last :=
  surface.incidence.toOccurrenceIncidence.outgoingBoundary_corner surface.links vertex

/-- The original corner of a vertex's incoming boundary cell is the first retained link corner's previous corner. -/
theorem incomingBoundary_corner (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    surface.incidence.corner (.boundary (surface.incomingBoundary vertex)) =
      (surface.links vertex.val).first.previous :=
  surface.incidence.toOccurrenceIncidence.incomingBoundary_corner surface.links vertex

/-- Reading the start of a vertex's actual outgoing boundary cell returns that same original boundary vertex. -/
theorem boundaryStart_outgoing (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    surface.boundaryStart (surface.outgoingBoundary vertex) = vertex :=
  surface.incidence.toOccurrenceIncidence.boundaryStart_outgoing surface.links vertex

/-- Reading the finish of a vertex's actual incoming boundary cell returns that same original boundary vertex. -/
theorem boundaryFinish_incoming (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    surface.boundaryFinish (surface.incomingBoundary vertex) = vertex :=
  surface.incidence.toOccurrenceIncidence.boundaryFinish_incoming surface.links vertex

/-- The actual outgoing boundary cell at an original cell's start is that same retained original cell. -/
theorem outgoing_boundaryStart (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    surface.outgoingBoundary (surface.boundaryStart index) = index :=
  surface.incidence.toOccurrenceIncidence.outgoing_boundaryStart surface.links index

/-- The actual incoming boundary cell at an original cell's finish is that same retained original cell. -/
theorem incoming_boundaryFinish (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    surface.incomingBoundary (surface.boundaryFinish index) = index :=
  surface.incidence.toOccurrenceIncidence.incoming_boundaryFinish surface.links index

/-- Advance along the actual oriented boundary by taking the outgoing cell at the current cell's finish. -/
@[expose] def nextBoundary (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    Fin owner.boundary.length :=
  surface.incidence.toOccurrenceIncidence.nextBoundary surface.links index

/-- Retreat along the actual oriented boundary by taking the incoming cell at the current cell's start. -/
@[expose] def previousBoundary (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    Fin owner.boundary.length :=
  surface.incidence.toOccurrenceIncidence.previousBoundary surface.links index

/-- Retreating after advancing restores the same original boundary-cell index. -/
theorem previous_nextBoundary (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    surface.previousBoundary (surface.nextBoundary index) = index :=
  surface.incidence.toOccurrenceIncidence.previous_nextBoundary surface.links index

/-- Advancing after retreating restores the same original boundary-cell index. -/
theorem next_previousBoundary (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    surface.nextBoundary (surface.previousBoundary index) = index :=
  surface.incidence.toOccurrenceIncidence.next_previousBoundary surface.links index

/-- Successive actual boundary cells have the same original shared finish/start vertex. -/
theorem nextBoundary_endpoints (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    (owner.boundary[(surface.nextBoundary index).val]'(surface.nextBoundary index).isLt).start =
      (owner.boundary[index.val]'index.isLt).finish :=
  surface.incidence.toOccurrenceIncidence.nextBoundary_endpoints surface.links index

/-- Materialize the original boundary traversal and inverse as a finite checked permutation. -/
@[expose] def boundaryPermutation (surface : Manifold gluing orders) :
    Bijection owner.boundary.length owner.boundary.length :=
  surface.incidence.toOccurrenceIncidence.boundaryPermutation surface.links

/-- The stored original boundary permutation reads the same actual successor cell. -/
theorem boundaryPermutation_forward (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    surface.boundaryPermutation.forward index = surface.nextBoundary index := vectorOfFn_apply _ index

/-- The stored inverse boundary permutation reads the same actual predecessor cell. -/
theorem boundaryPermutation_backward (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    surface.boundaryPermutation.backward index = surface.previousBoundary index := vectorOfFn_apply _ index

/-- Enumerate exactly the original boundary vertices in their original bounded vertex order. -/
@[expose] def boundaryVertices (surface : Manifold gluing orders) : List (Fin vertexCount) :=
  surface.incidence.toOccurrenceIncidence.boundaryVertices surface.links

/-- A retained boundary-vertex occurrence is exactly an original vertex with a boundary-path link. -/
theorem mem_boundaryVertices (surface : Manifold gluing orders) (vertex : Fin vertexCount) :
    vertex ∈ surface.boundaryVertices ↔ (orders vertex).closed = false :=
  surface.incidence.toOccurrenceIncidence.mem_boundaryVertices surface.links vertex

/-- The same original boundary-vertex enumeration has no repeated original vertex indices. -/
theorem boundaryVertices_unique (surface : Manifold gluing orders) : surface.boundaryVertices.Nodup :=
  surface.incidence.toOccurrenceIncidence.boundaryVertices_unique surface.links

/-- Read one original boundary-vertex occurrence together with its checked boundary-path identity. -/
@[expose] def boundaryVertexAt (surface : Manifold gluing orders) (index : Fin surface.boundaryVertices.length) :
    surface.BoundaryVertex :=
  surface.incidence.toOccurrenceIncidence.boundaryVertexAt surface.links index

/-- Locate an original boundary vertex in the same retained exhaustive boundary-vertex enumeration. -/
@[expose] def boundaryVertexIndex (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    Fin surface.boundaryVertices.length :=
  surface.incidence.toOccurrenceIncidence.boundaryVertexIndex surface.links vertex

/-- Reading the coordinate of an original boundary vertex recovers that same original bounded vertex. -/
theorem boundaryVertexAt_index (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    surface.boundaryVertexAt (surface.boundaryVertexIndex vertex) = vertex :=
  surface.incidence.toOccurrenceIncidence.boundaryVertexAt_index surface.links vertex

/-- Locating an enumerated original boundary vertex recovers its same unique retained coordinate. -/
theorem boundaryVertexIndex_at (surface : Manifold gluing orders) (index : Fin surface.boundaryVertices.length) :
    surface.boundaryVertexIndex (surface.boundaryVertexAt index) = index :=
  surface.incidence.toOccurrenceIncidence.boundaryVertexIndex_at surface.links index

/-- The original enumerated boundary vertices and original boundary cells have two explicit inverse maps. -/
@[expose] def boundaryBijection (surface : Manifold gluing orders) :
    Bijection surface.boundaryVertices.length owner.boundary.length :=
  surface.incidence.toOccurrenceIncidence.boundaryBijection surface.links

/-- The retained boundary correspondence reads the actual outgoing cell of the same original enumerated vertex. -/
theorem boundaryBijection_forward (surface : Manifold gluing orders) (index : Fin surface.boundaryVertices.length) :
    surface.boundaryBijection.forward index = surface.outgoingBoundary (surface.boundaryVertexAt index) :=
  surface.incidence.toOccurrenceIncidence.boundaryBijection_forward surface.links index

/-- The retained inverse correspondence locates the same actual boundary cell's original start vertex. -/
theorem boundaryBijection_backward (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    surface.boundaryBijection.backward index = surface.boundaryVertexIndex (surface.boundaryStart index) :=
  surface.incidence.toOccurrenceIncidence.boundaryBijection_backward surface.links index

/-- The original boundary vertex and edge-cell counts agree by their derived actual incidence bijection. -/
theorem boundary_count (surface : Manifold gluing orders) :
    surface.boundaryVertices.length = owner.boundary.length :=
  surface.incidence.toOccurrenceIncidence.boundary_count surface.links

/-- Enumerate the original interior vertices whose retained original links are closed cycles. -/
@[expose] def interiorVertices (surface : Manifold gluing orders) : List (Fin vertexCount) :=
  surface.incidence.toOccurrenceIncidence.interiorVertices surface.links

/-- Interior and boundary enumerations exhaust the same original bounded vertex bank by complementary filters. -/
theorem vertex_count (surface : Manifold gluing orders) :
    surface.interiorVertices.length + surface.boundaryVertices.length = vertexCount :=
  surface.incidence.toOccurrenceIncidence.vertex_count surface.links

/-- The actual closed and open checked links exhaust the original bounded vertex bank with its multiplicities. -/
theorem vertex_permutation (surface : Manifold gluing orders) :
    List.Perm (surface.interiorVertices ++ surface.boundaryVertices)
      (List.ofFn (fun vertex : Fin vertexCount => vertex)) :=
  surface.incidence.toOccurrenceIncidence.vertex_permutation surface.links

/-- The original incoming boundary edge ends at the first corner of its same retained open vertex link. -/
theorem boundaryFinish_first (surface : Manifold gluing orders) (cell : Fin owner.boundary.length) :
    (surface.links (surface.boundaryFinish cell).val).first =
      (surface.incidence.corner (.boundary cell)).next :=
  ((surface.links (surface.boundaryFinish cell).val).eq_first_of_predecessor_none
    (surface.incidence.corner (.boundary cell)).next rfl
    (surface.incidence.predecessor_boundary_next cell)).symm

/-- The last corner of the same original open link belongs to its actual next boundary edge. -/
theorem boundaryFinish_last (surface : Manifold gluing orders) (cell : Fin owner.boundary.length) :
    (surface.links (surface.boundaryFinish cell).val).last =
      surface.incidence.corner (.boundary (surface.nextBoundary cell)) :=
  (surface.outgoingBoundary_corner (surface.boundaryFinish cell)).symm

end Manifold

end Purelib.Topology.Surface.Triangulation
