module
import Purelib.Data.List.Nodup

import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
public import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Tactic.QuotientFreeOmega

public section

/-! Unique source faces identify actual cut occurrences, including their
orientation. No equality of values at different cut vertices is assumed. -/
namespace Purelib.Topology.Surface.Cut.SourceUniqueness

open Purelib
open Purelib.Data.Rat

open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.SewnPrimitiveFaces (OrientedOwner PathSources)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {indices : List (Fin faceCount)} {boundary : List (OrientedEdge vertexCount)}
  {patch : CutPatch faces indices boundary}

namespace OrientedOwner

/-- The retained source index reads the original face-index list at its certified position. -/
private theorem source_index (route : OrientedOwner patch)
  :
    route.sourceEdge.source = indices[route.owner.position.val]'(by
      rw [← patch.triangles_length]; exact route.owner.position.isLt) := by
  rcases route with ⟨edge, owner, reversed⟩
  cases reversed <;> rfl

/-- Recover the cut edge from the exact local corners selected by its retained source edge. -/
private theorem cutEdge_corners (route : OrientedOwner
  patch) :
    route.cutEdge = ⟨corner patch.triangles[route.owner.position.val] route.sourceEdge.first,
      corner patch.triangles[route.owner.position.val]
        route.sourceEdge.last⟩ := by
  rcases route with ⟨edge, owner, reversed⟩
  cases reversed <;> simp only [OrientedOwner.cutEdge,
    OrientedOwner.sourceEdge, ite_eq_right Bool.false_ne_true,
    ite_eq_left (rfl : true = true),
    Sewing.SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge, owner.start_eq, owner.finish_eq,
      -eq_self, -iff_self]
  all_goals rfl

open Purelib in
/-- Unique original face indices make equal source edges identify the original cut edges. -/
theorem cutEdge_eq_of_source_eq (unique : indices.Nodup) {left right :
  OrientedOwner patch}
    (equal : left.sourceEdge = right.sourceEdge) : left.cutEdge = right.cutEdge := by
  have source := congrArg SourceEdge.source equal
  rw [source_index,
    source_index] at source
  have position : left.owner.position = right.owner.position := Fin.ext
    (Data.List.Nodup.getElem_index_injective unique _ _ source)
  rw [cutEdge_corners,
    cutEdge_corners]
  simp only [position, equal, -eq_self, -iff_self]
  rfl

end OrientedOwner

namespace PathSources

open Purelib
/-- Equal ordered source-edge readings identify the original cut-edge lists under unique face indices. -/
private theorem edges_of_sources (unique : indices.Nodup) :
    ∀ (left right : List (OrientedOwner patch)),
    left.map OrientedOwner.sourceEdge = right.map
      OrientedOwner.sourceEdge →
    left.map OrientedOwner.cutEdge = right.map
      OrientedOwner.cutEdge
  | [], [], _ => rfl
  | [], _ :: _, equal => by cases equal
  | _ :: _, [], equal => by cases equal
  | left :: tail, right :: rest, equal => by
      have parts := List.cons.inj equal
      exact congrArg₂ List.cons (OrientedOwner.cutEdge_eq_of_source_eq unique
        parts.1)
        (PathSources.edges_of_sources unique tail rest parts.2)

/-- Equal retained source lists recover the exact original path-edge lists. -/
theorem edges_eq_of_sources_eq (unique : indices.Nodup)
    {leftEdges rightEdges : List (OrientedEdge patch.count)}
    (left : PathSources patch leftEdges) (right :
      PathSources patch rightEdges)
    (equal : left.sources = right.sources) : leftEdges = rightEdges := by
  rw [left.sources_eq, right.sources_eq] at equal
  exact left.edges_eq.symm.trans ((edges_of_sources unique
    left.entries right.entries equal).trans right.edges_eq)

end PathSources
end Purelib.Topology.Surface.Cut.SourceUniqueness
