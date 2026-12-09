module

public import Purelib.Topology.Surface.Triangulation.Preparation
public import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.Vector.Basic

/-!
# Relabeling the same original surface occurrences

The explicit original vertex map changes endpoint labels while retaining
original face positions, corner codes and boundary/internal cell positions.
The new gluing tables are materialized from the same retained original table
lookups; no endpoint matching or occurrence search is performed.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Data.List
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Fin (Bijection)

variable {vertexCount targetVertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount faceCount}

namespace Corner

/-- Map original global vertex labels while retaining the same original face and cyclic corner positions. -/
@[expose] def map (vertices : Fin vertexCount → Fin targetVertexCount) (corner : Corner owner) :
    Corner (owner.mapVertices vertices) := ⟨corner.face, corner.position⟩

/-- A relabeled original corner reads the mapped original vertex through its same original face position. -/
theorem map_vertex (vertices : Fin vertexCount → Fin targetVertexCount) (corner : Corner owner) :
    (corner.map vertices).vertex = vertices corner.vertex :=
  SewnPrimitiveFaces.corner_map vertices (owner.faces corner.face) corner.position

/-- Relabeling preserves the exact original row-major corner occurrence code. -/
theorem map_code (vertices : Fin vertexCount → Fin targetVertexCount) (corner : Corner owner) :
    (corner.map vertices).code = corner.code := rfl

/-- Decoding the same original occurrence code changes only its original vertex labels. -/
theorem map_ofCode (vertices : Fin vertexCount → Fin targetVertexCount) (index : Fin (faceCount * 3)) :
    (Corner.ofCode owner index).map vertices = Corner.ofCode (owner.mapVertices vertices) index := rfl

/-- Advancing the same original cyclic corner commutes with vertex relabeling. -/
theorem map_next (vertices : Fin vertexCount → Fin targetVertexCount) (corner : Corner owner) :
    corner.next.map vertices = (corner.map vertices).next := rfl

/-- Retreating the same original cyclic corner commutes with vertex relabeling. -/
theorem map_previous (vertices : Fin vertexCount → Fin targetVertexCount) (corner : Corner owner) :
    corner.previous.map vertices = (corner.map vertices).previous := rfl

/-- The actual same original outgoing occurrence maps both of its original endpoints in order. -/
theorem map_edge (vertices : Fin vertexCount → Fin targetVertexCount) (corner : Corner owner) :
    (corner.map vertices).edge = corner.edge.map vertices := by
  exact congrArg₂ Stokes.OrientedEdge.mk (map_vertex vertices corner) (map_vertex vertices corner.next)

/-- Mapping original vertex labels never identifies distinct original face-corner occurrences. -/
theorem map_injective (vertices : Fin vertexCount → Fin targetVertexCount) :
    Function.Injective (map (owner := owner) vertices) := by
  intro first last same
  exact Corner.ext (congrArg (fun target : Corner (owner.mapVertices vertices) => target.face) same)
    (congrArg (fun target : Corner (owner.mapVertices vertices) => target.position) same)

end Corner

/-- Relabeling retains the same number of original boundary and paired internal-cell occurrences. -/
theorem slotCount_map (vertices : Fin vertexCount → Fin targetVertexCount) :
    slotCount (owner.mapVertices vertices) = slotCount owner := by
  change (owner.boundary.map (Stokes.OrientedEdge.map vertices)).length +
    (owner.internalEdges.map (Stokes.OrientedEdge.map vertices)).length * 2 = _
  rewrite [Map.length_map, Map.length_map]
  rfl

namespace Slot

/-- Relabel the endpoints of the same original boundary/internal occurrence, retaining its bounded cell position. -/
@[expose] def map (vertices : Fin vertexCount → Fin targetVertexCount) : Slot owner → Slot (owner.mapVertices vertices)
  | .boundary index => .boundary ⟨index.val, by
      change index.val < (owner.boundary.map (Stokes.OrientedEdge.map vertices)).length
      rewrite [Map.length_map]
      exact index.isLt⟩
  | .interior index reversed => .interior ⟨index.val, by
      change index.val < (owner.internalEdges.map (Stokes.OrientedEdge.map vertices)).length
      rewrite [Map.length_map]
      exact index.isLt⟩ reversed

/-- The exact original slot code is retained, with only its bound transported through the same occurrence count. -/
theorem map_code (vertices : Fin vertexCount → Fin targetVertexCount) (slot : Slot owner) :
    (slot.map vertices).code = Fin.cast (slotCount_map vertices).symm slot.code := by
  apply Fin.ext
  cases slot with
  | boundary index => rfl
  | interior index reversed =>
      change (owner.boundary.map (Stokes.OrientedEdge.map vertices)).length +
        (index.val * 2 + if reversed then 1 else 0) =
          owner.boundary.length + (index.val * 2 + if reversed then 1 else 0)
      rewrite [Map.length_map]
      rfl

/-- Decoding the transported original code retains the same original cell position and orientation. -/
theorem map_ofCode (vertices : Fin vertexCount → Fin targetVertexCount) (index : Fin (slotCount owner)) :
    (Slot.ofCode owner index).map vertices =
      Slot.ofCode (owner.mapVertices vertices) (Fin.cast (slotCount_map vertices).symm index) := by
  apply Slot.code_injective
  rewrite [map_code, Slot.code_ofCode, Slot.code_ofCode]
  rfl

/-- The same original slot reads its mapped original oriented edge, without an endpoint-based lookup. -/
theorem map_edge (vertices : Fin vertexCount → Fin targetVertexCount) (slot : Slot owner) :
    (slot.map vertices).edge = slot.edge.map vertices := by
  cases slot with
  | boundary index =>
      exact Map.getElem_map (Stokes.OrientedEdge.map vertices) owner.boundary index.val index.isLt _
  | interior index reversed =>
      have retained := Map.getElem_map (Stokes.OrientedEdge.map vertices) owner.internalEdges index.val index.isLt
        (by rewrite [Map.length_map]; exact index.isLt)
      cases reversed
      · exact retained
      · exact (congrArg Stokes.OrientedEdge.reverse retained).trans
          (Stokes.OrientedEdge.map_reverse vertices _).symm

/-- The actual opposite slot remains the same original paired occurrence after relabeling. -/
theorem map_opposite (vertices : Fin vertexCount → Fin targetVertexCount) (slot : Slot owner) :
    (slot.map vertices).opposite = slot.opposite.map (Slot.map vertices) := by
  cases slot <;> rfl

end Slot

namespace Gluing

variable {gluing : Gluing owner}

/-- Materialize transported bounds from the same original cached occurrence-table lookups.

Every entry retains the same original natural occurrence index. The target
lookup tables are filled once from the original tables, with no new pairing
search and no identification of coincident endpoint pairs.
-/
@[expose] def map (vertices : Fin vertexCount → Fin targetVertexCount) (gluing : Gluing owner) :
    Gluing (owner.mapVertices vertices) where
  slots := vectorOfFn (fun index => Fin.cast (slotCount_map vertices).symm (gluing.slots index))
  corners := vectorOfFn (fun index => gluing.corners (Fin.cast (slotCount_map vertices) index))

/-- Each target table entry consumes the same cached original slot lookup and retains its exact occurrence value. -/
theorem map_slots (vertices : Fin vertexCount → Fin targetVertexCount) (gluing : Gluing owner)
    (index : Fin (faceCount * 3)) :
    (gluing.map vertices).slots index = Fin.cast (slotCount_map vertices).symm (gluing.slots index) :=
  vectorOfFn_apply _ index

/-- The target inverse table reads the same original cached corner at the same transported original slot index. -/
theorem map_corners (vertices : Fin vertexCount → Fin targetVertexCount) (gluing : Gluing owner)
    (index : Fin (slotCount (owner.mapVertices vertices))) :
    (gluing.map vertices).corners index = gluing.corners (Fin.cast (slotCount_map vertices) index) :=
  vectorOfFn_apply _ index

end Gluing

namespace Incidence

variable {gluing : Gluing owner}

/-- Relabel checked original incidence through an explicit original vertex bijection.

The target adopts the transported original gluing tables. Distinctness follows
from the supplied injective original label map; inverse occurrence laws and
endpoint laws follow from the original cached incidence checks.
-/
theorem relabel (checked : Incidence gluing) (vertices : Bijection vertexCount targetVertexCount) :
    Incidence (gluing.map vertices.forward) where
  distinctFaces := by
    intro face
    have retained := checked.distinctFaces face
    exact ⟨fun same => retained.1 (vertices.forward_injective same),
      fun same => retained.2.1 (vertices.forward_injective same),
      fun same => retained.2.2 (vertices.forward_injective same)⟩
  cornerInverse := by
    intro index
    change (gluing.map vertices.forward).corners ((gluing.map vertices.forward).slots index) = index
    rewrite [Gluing.map_slots, Gluing.map_corners]
    exact checked.cornerInverse index
  slotInverse := by
    intro index
    change (gluing.map vertices.forward).slots ((gluing.map vertices.forward).corners index) = index
    rewrite [Gluing.map_corners, Gluing.map_slots, checked.slotInverse]
    apply Fin.ext
    rfl
  endpoints := by
    intro index
    have source := checked.edge_eq index
    have mapped := (Corner.map_edge vertices.forward (Corner.ofCode owner index)).trans
      ((congrArg (Stokes.OrientedEdge.map vertices.forward) source).trans
        (Slot.map_edge vertices.forward (Slot.ofCode owner (gluing.slots index))).symm)
    rewrite [Corner.map_ofCode, Slot.map_ofCode] at mapped
    have target : (Corner.ofCode (owner.mapVertices vertices.forward) index).edge =
        (Slot.ofCode (owner.mapVertices vertices.forward) ((gluing.map vertices.forward).slots index)).edge := by
      rewrite [Gluing.map_slots]
      exact mapped
    exact ⟨congrArg Stokes.OrientedEdge.start target, congrArg Stokes.OrientedEdge.finish target⟩

/-- The target corner-to-cell operation retains the same original slot occurrence with transported endpoint labels. -/
theorem relabel_slot (checked : Incidence gluing) (vertices : Bijection vertexCount targetVertexCount)
    (corner : Corner owner) :
    (checked.relabel vertices).slot (corner.map vertices.forward) = (checked.slot corner).map vertices.forward := by
  change Slot.ofCode _ ((gluing.map vertices.forward).slots (corner.map vertices.forward).code) = _
  rewrite [Corner.map_code, Gluing.map_slots, ← Slot.map_ofCode]
  rfl

/-- The target's actual cell-to-corner lookup keeps the same original face and cyclic occurrence positions. -/
theorem relabel_corner (checked : Incidence gluing) (vertices : Bijection vertexCount targetVertexCount)
    (slot : Slot owner) :
    (checked.relabel vertices).corner (slot.map vertices.forward) = (checked.corner slot).map vertices.forward := by
  change Corner.ofCode _ ((gluing.map vertices.forward).corners (slot.map vertices.forward).code) = _
  rewrite [Slot.map_code, Gluing.map_corners, ← Corner.map_ofCode]
  rfl

/-- Crossing the same original paired occurrence commutes with relabeling all of its retained endpoint labels. -/
theorem relabel_mate (checked : Incidence gluing) (vertices : Bijection vertexCount targetVertexCount)
    (corner : Corner owner) :
    (checked.relabel vertices).mate (corner.map vertices.forward) =
      (checked.mate corner).map (Corner.map vertices.forward) := by
  have slotEq : (checked.relabel vertices).toOccurrenceIncidence.slot (corner.map vertices.forward) =
      (checked.toOccurrenceIncidence.slot corner).map vertices.forward := relabel_slot checked vertices corner
  unfold mate OccurrenceIncidence.mate
  rewrite [slotEq, Slot.map_opposite]
  cases opposite : (checked.toOccurrenceIncidence.slot corner).opposite with
  | none => rfl
  | some paired =>
      change some ((checked.relabel vertices).corner (paired.map vertices.forward)) =
        some ((checked.corner paired).map vertices.forward)
      exact congrArg some (relabel_corner checked vertices paired)

/-- The target successor traverses the same original cell and next original corner as its source successor. -/
theorem relabel_successor (checked : Incidence gluing) (vertices : Bijection vertexCount targetVertexCount)
    (corner : Corner owner) :
    (checked.relabel vertices).successor (corner.map vertices.forward) =
      (checked.successor corner).map (Corner.map vertices.forward) := by
  change ((checked.relabel vertices).mate (corner.map vertices.forward)).map Corner.next =
    ((checked.mate corner).map Corner.next).map (Corner.map vertices.forward)
  rewrite [relabel_mate checked vertices corner]
  cases paired : checked.mate corner with
  | none => rfl
  | some paired => rfl

/-- The target predecessor follows the same original incoming cell occurrence as the source predecessor. -/
theorem relabel_predecessor (checked : Incidence gluing) (vertices : Bijection vertexCount targetVertexCount)
    (corner : Corner owner) :
    (checked.relabel vertices).predecessor (corner.map vertices.forward) =
      (checked.predecessor corner).map (Corner.map vertices.forward) := by
  change (checked.relabel vertices).mate (corner.map vertices.forward).previous = _
  rewrite [← Corner.map_previous, relabel_mate checked vertices corner.previous]
  rfl

end Incidence

namespace LinkOrder

/-- Transport the same retained original link order, keeping its cycle/path flag and every original corner position. -/
@[expose] def map (vertices : Fin vertexCount → Fin targetVertexCount) (order : LinkOrder owner) :
    LinkOrder (owner.mapVertices vertices) := ⟨order.closed, order.corners.map (Corner.map vertices)⟩

/-- The mapped original order retains exactly the same number of original corner occurrences. -/
theorem map_length (vertices : Fin vertexCount → Fin targetVertexCount) (order : LinkOrder owner) :
    (order.map vertices).corners.length = order.corners.length := Map.length_map _ _

end LinkOrder

namespace VertexLink

variable {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- Transport the actual exhaustive original link along an explicit original vertex bijection.

The mapped order retains every original corner in the same order and the
same cycle/path flag. Its actual successors and boundary endpoint absences
are transported from the original retained gluing, without link preparation.
-/
theorem relabel (link : VertexLink checked vertex order) (vertices : Bijection vertexCount targetVertexCount) :
    VertexLink (checked.relabel vertices) (vertices.forward vertex) (order.map vertices.forward) where
  nonempty := by
    intro empty
    cases original : order.corners with
    | nil => exact link.nonempty original
    | cons first remaining =>
        change (order.corners.map (Corner.map vertices.forward)) = [] at empty
        rewrite [original] at empty
        cases empty
  unique := Nodup.nodup_map_of_injective (Corner.map_injective vertices.forward) link.unique
  atVertex := by
    intro index
    have bound : index.val < order.corners.length := (order.map_length vertices.forward) ▸ index.isLt
    change ((order.corners.map (Corner.map vertices.forward))[index.val]'index.isLt).vertex = _
    rewrite [Map.getElem_map (Corner.map vertices.forward) order.corners index.val bound index.isLt,
      Corner.map_vertex]
    exact congrArg vertices.forward (link.atVertex ⟨index.val, bound⟩)
  covered := by
    intro index incident
    have readback := Corner.map_vertex vertices.forward (Corner.ofCode owner index)
    rewrite [Corner.map_ofCode] at readback
    have original : (Corner.ofCode owner index).vertex = vertex :=
      vertices.forward_injective (readback.symm.trans incident)
    have member := link.covered index original
    change Corner.ofCode (owner.mapVertices vertices.forward) index ∈ order.corners.map (Corner.map vertices.forward)
    rewrite [← Corner.map_ofCode]
    exact Map.mem_map_of_mem member
  adjacent := by
    intro index
    have bound : index.val < order.corners.length := (order.map_length vertices.forward) ▸ index.isLt
    unfold OccurrenceIncidence.Adjacent
    split
    · rename_i following
      have oldFollowing : index.val + 1 < order.corners.length := (order.map_length vertices.forward) ▸ following
      have retained := link.adjacent ⟨index.val, bound⟩
      unfold OccurrenceIncidence.Adjacent at retained
      rewrite [dite_eq_left oldFollowing] at retained
      change (checked.relabel vertices).successor
        ((order.corners.map (Corner.map vertices.forward))[index.val]'index.isLt) =
          some ((order.corners.map (Corner.map vertices.forward))[index.val + 1]'following)
      rewrite [Map.getElem_map (Corner.map vertices.forward) order.corners index.val bound index.isLt,
        Map.getElem_map (Corner.map vertices.forward) order.corners (index.val + 1) oldFollowing following,
        Incidence.relabel_successor checked vertices]
      exact congrArg (Option.map (Corner.map vertices.forward)) retained
    · exact True.intro
  endpoints := by
    have retained := link.endpoints
    unfold OccurrenceIncidence.Endpoints at retained
    unfold OccurrenceIncidence.Endpoints
    dsimp only [LinkOrder.map]
    cases original : order.corners with
    | nil => exact False.elim (link.nonempty original)
    | cons first remaining =>
        change (if order.closed then _ else _)
        rewrite [original] at retained
        have mapLast : ∀ (tail : List (Corner owner)) (head : Corner owner),
            (tail.map (Corner.map vertices.forward)).getLastD (head.map vertices.forward) =
              (tail.getLastD head).map vertices.forward := by
          intro tail
          induction tail with
          | nil => intro head; rfl
          | cons next tail tailMap =>
              intro head
              rewrite [List.map_cons, List.getLastD_cons, List.getLastD_cons]
              exact tailMap next
        have lastMapped := mapLast remaining first
        change (if order.closed then
          (checked.relabel vertices).successor
            ((remaining.map (Corner.map vertices.forward)).getLastD (first.map vertices.forward)) =
              some (first.map vertices.forward)
          else (checked.relabel vertices).predecessor (first.map vertices.forward) = none ∧
            (checked.relabel vertices).successor
              ((remaining.map (Corner.map vertices.forward)).getLastD (first.map vertices.forward)) = none)
        rewrite [lastMapped, Incidence.relabel_successor checked vertices,
          Incidence.relabel_predecessor checked vertices]
        cases closed : order.closed
        · rewrite [closed] at retained
          exact ⟨(congrArg (Option.map (Corner.map vertices.forward)) retained.1),
            (congrArg (Option.map (Corner.map vertices.forward)) retained.2)⟩
        · rewrite [closed] at retained
          exact congrArg (Option.map (Corner.map vertices.forward)) retained

end VertexLink

namespace Manifold

variable {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

/-- Materialize each target vertex's same original link order through the supplied original inverse vertex map. -/
@[expose] def relabelOrders (vertices : Bijection vertexCount targetVertexCount)
    (orders : VectorData (LinkOrder owner) vertexCount) : VectorData (LinkOrder (owner.mapVertices vertices.forward))
      targetVertexCount :=
  vectorOfFn (fun vertex => (orders (vertices.backward vertex)).map vertices.forward)

/-- Every target order reads the same original source vertex order and retains all of its ordered occurrences. -/
theorem relabelOrders_get (vertices : Bijection vertexCount targetVertexCount)
    (orders : VectorData (LinkOrder owner) vertexCount) (vertex : Fin targetVertexCount) :
    relabelOrders vertices orders vertex = (orders (vertices.backward vertex)).map vertices.forward :=
  vectorOfFn_apply _ vertex

/-- The order at a mapped original vertex is the mapped same original order with its original cycle/path flag. -/
theorem relabelOrders_forward (vertices : Bijection vertexCount targetVertexCount)
    (orders : VectorData (LinkOrder owner) vertexCount) (vertex : Fin vertexCount) :
    relabelOrders vertices orders (vertices.forward vertex) = (orders vertex).map vertices.forward := by
  rewrite [relabelOrders_get, vertices.backward_forward]
  rfl

/-- Relabel the entire original checked surface while preserving each original face, cell and link occurrence.

The new actual gluing and link-order banks are materialized from the original
cached lookups. Their manifold certificate transports the original incidence
and exhaustive links; it does not run preparation or search for new mates.
-/
theorem relabel (surface : Manifold gluing orders) (vertices : Bijection vertexCount targetVertexCount) :
    Manifold (gluing.map vertices.forward) (relabelOrders vertices orders) where
  incidence := surface.incidence.relabel vertices
  links := by
    intro vertex
    rewrite [relabelOrders_get]
    have retained := (surface.links (vertices.backward vertex)).relabel vertices
    rewrite [vertices.forward_backward] at retained
    exact retained

end Manifold

end Purelib.Topology.Surface.Triangulation
