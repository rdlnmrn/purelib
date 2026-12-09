module

public import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup

/-!
# Active labels of a retained triangulation

The active label list enumerates the original vertices used by the actual
faces. Bounded positions in the list recover the same original labels, and
the retained incidence certifies both endpoints of every signed edge.
-/

public section

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Data.List

variable {vertexCount faceCount : Nat}

set_option genInjectivity false in
/-- The distinct original vertex labels used by a triangulation.

Each listed label starts an actual bounded face-side occurrence, and every
such start has a position in the list.
-/
structure ActiveVertices (mesh : Triangulation vertexCount faceCount) where
  /-- The retained active labels in their enumeration order. -/
  labels : List (Fin vertexCount)
  /-- No two positions represent the same original label. -/
  distinct : labels.Nodup
  /-- The list covers precisely the labels used by the original face-side occurrences. -/
  mem_iff (vertex : Fin vertexCount) :
    vertex ∈ labels ↔ ∃ face : Fin faceCount, ∃ side : Fin 3, ((mesh.faces face).edge side).start = vertex

/-- Enumerate the actual vertex labels in original ambient index order.

The original signed face-side starts are materialized once. Filtering the
original finite index table against that word retains each active label once.
-/
def enumerateActiveVertices (mesh : Triangulation vertexCount faceCount) : ActiveVertices mesh := by
  let starts := (triangleEdgeOccurrences mesh.faces).map OrientedEdge.start
  let keep (vertex : Fin vertexCount) := @decide (vertex ∈ starts) (Membership.decideEq vertex starts)
  refine ⟨(List.ofFn (fun vertex : Fin vertexCount => vertex)).filter keep, ?_, ?_⟩
  · exact Filter.pairwise_filter keep (OfFn.Nodup.nodup_ofFn_of_injective fun _ _ same => same)
  · intro vertex
    constructor
    · intro member
      have onFace : vertex ∈ starts :=
        @of_decide_eq_true _ (Membership.decideEq vertex starts) (Filter.mem_filter.mp member).2
      obtain ⟨edge, occurrence, startsAt⟩ := Map.mem_map.mp onFace
      obtain ⟨face, side, signed⟩ := (triangleEdgeOccurrences_mem_iff mesh.faces edge).mp occurrence
      exact ⟨face, side, (congrArg OrientedEdge.start signed).trans startsAt⟩
    · rintro ⟨face, side, same⟩
      have occurrence := (triangleEdgeOccurrences_mem_iff mesh.faces ((mesh.faces face).edge side)).mpr
        ⟨face, side, rfl⟩
      have onFace : vertex ∈ starts := Map.mem_map.mpr ⟨_, occurrence, same⟩
      exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨vertex, rfl⟩,
        @decide_eq_true _ (Membership.decideEq vertex starts) onFace⟩

namespace ActiveVertices

variable {mesh : Triangulation vertexCount faceCount}

/-- Read the original vertex label stored at a bounded enumeration position. -/
def original (active : ActiveVertices mesh) (position : Fin active.labels.length) : Fin vertexCount :=
  active.labels[position.val]'position.isLt

/-- The original label read from a bounded position belongs to that same enumeration. -/
theorem original_mem (active : ActiveVertices mesh) (position : Fin active.labels.length) :
    active.original position ∈ active.labels :=
  List.getElem_mem position.isLt

/-- An original active label has its own bounded position in the retained enumeration. -/
def index (active : ActiveVertices mesh) (vertex : Fin vertexCount) (member : vertex ∈ active.labels) :
    Fin active.labels.length :=
  Membership.indexOf vertex active.labels member

/-- Reading the located active position returns its exact original label. -/
theorem original_index (active : ActiveVertices mesh) (vertex : Fin vertexCount)
    (member : vertex ∈ active.labels) : active.original (active.index vertex member) = vertex :=
  Membership.indexOf_getElem vertex active.labels member

/-- Equal original label readings identify their bounded positions. -/
theorem original_injective (active : ActiveVertices mesh) : Function.Injective active.original := by
  intro first last same
  exact Fin.ext (Nodup.getElem_index_injective active.distinct first.isLt last.isLt same)

/-- Locating the original label at a bounded position returns that same position. -/
theorem index_original (active : ActiveVertices mesh) (position : Fin active.labels.length) :
    active.index (active.original position) (active.original_mem position) = position :=
  active.original_injective (active.original_index _ _)

/-- A triangle side's finish is the start of its next original side. -/
private theorem finish_eq_start (triangle : OrientedTriangle vertexCount) (side : Fin 3) :
    ∃ next : Fin 3, (triangle.edge next).start = (triangle.edge side).finish := by
  by_cases first : side.val = 0
  · have readSide : triangle.edge side = ⟨triangle.first, triangle.second⟩ := ite_eq_left first
    exact ⟨1, (congrArg OrientedEdge.finish readSide).symm⟩
  · have readRemaining : triangle.edge side =
        (if side.val = 1 then ⟨triangle.second, triangle.third⟩ else ⟨triangle.third, triangle.first⟩) :=
      ite_eq_right first
    by_cases second : side.val = 1
    · have readSide : triangle.edge side = ⟨triangle.second, triangle.third⟩ :=
        readRemaining.trans (ite_eq_left second)
      exact ⟨2, (congrArg OrientedEdge.finish readSide).symm⟩
    · have readSide : triangle.edge side = ⟨triangle.third, triangle.first⟩ :=
        readRemaining.trans (ite_eq_right second)
      exact ⟨0, (congrArg OrientedEdge.finish readSide).symm⟩

/-- Both endpoints of a retained signed edge have active positions.

The original incidence transports the given boundary or internal edge
occurrence to its original face and side. In particular this applies to
each of the two orientations of every retained internal edge.
-/
theorem endpoints_mem (active : ActiveVertices mesh) (edge : OrientedEdge vertexCount)
    (member : edge ∈ mesh.boundary ++ pairedEdgeOccurrences mesh.internalEdges) :
    edge.start ∈ active.labels ∧ edge.finish ∈ active.labels := by
  have occurrence := (EdgeReordering.mem_iff mesh.incidence edge).mpr member
  obtain ⟨face, side, signed⟩ := (triangleEdgeOccurrences_mem_iff mesh.faces edge).mp occurrence
  obtain ⟨next, joins⟩ := finish_eq_start (mesh.faces face) side
  exact ⟨(active.mem_iff _).mpr ⟨face, side, congrArg OrientedEdge.start signed⟩,
    (active.mem_iff _).mpr ⟨face, next, joins.trans (congrArg OrientedEdge.finish signed)⟩⟩

end ActiveVertices

end Purelib.Topology.Polygon.Stokes.Triangulation
