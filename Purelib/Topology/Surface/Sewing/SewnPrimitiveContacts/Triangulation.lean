module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Cut.BoundaryPairs
import Purelib.Topology.Surface.Sewing.SewnPrimitiveBoundary
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.List.OfFn.Basic

/-! # Original paired internal sources of a retained oriented triangulation -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Cut.BoundaryPairs (pairedEdgeOccurrences_reverse_mem)
open SewnPrimitiveBoundary (TriangleEdgeOwner)
open SewnPrimitiveFaces (corner)

variable {vertices faces : Nat}

/-- Retag both original corners of an occurrence from the original materialized face list. -/
private def indexedSource (mesh : Triangulation vertices faces)
    (triangles : List (OrientedTriangle vertices)) (same : triangles = List.ofFn mesh.faces)
    (edge : OrientedEdge vertices) (member : edge ∈ triangles.flatMap OrientedTriangle.boundary) :
    {source : SourceEdge faces // source.project mesh.faces = edge} := by
  let owner := TriangleEdgeOwner.find edge triangles member
  let face : Fin faces := Fin.cast
    ((congrArg List.length same).trans OfFn.Basic.length_ofFn) owner.position
  have bound : face.val < (List.ofFn mesh.faces).length :=
    face.isLt.trans_eq OfFn.Basic.length_ofFn.symm
  have triangle : triangles[owner.position.val]'owner.position.isLt = mesh.faces face :=
    (getElem_congr same rfl owner.position.isLt).trans (OfFn.Basic.getElem_ofFn mesh.faces face bound)
  let source : SourceEdge faces := ⟨face, owner.first, owner.last⟩
  refine ⟨source, ?_⟩
  exact congrArg₂ Stokes.OrientedEdge.mk
    ((congrArg (fun value => corner value owner.first) triangle).symm.trans owner.start_eq)
    ((congrArg (fun value => corner value owner.last) triangle).symm.trans owner.finish_eq)

/-- The original bounded internal representative is retained in the ordered paired word. -/
private theorem internal_member (edges : List (OrientedEdge vertices)) (index : Fin edges.length) :
    edges[index.val]'index.isLt ∈ pairedEdgeOccurrences edges := by
  rewrite [pairedEdgeOccurrences_split edges index]
  exact Membership.mem_append.mpr (.inl (Membership.mem_append.mpr (.inr (List.Mem.head _))))

set_option cleanup.letToHave false in
/-- Select both original directed sources of one retained paired internal edge.

The original face word is shared by the two finite searches. Incidence
supplies membership for both signed occurrences. The selected source face
and each pair of original corners are retained in the returned contact.
-/
public def internalContact (mesh : Triangulation vertices faces)
    (triangles : List (OrientedTriangle vertices)) (same : triangles = List.ofFn mesh.faces)
    (index : Fin mesh.internalEdges.length) :
    {contact : SourceContact mesh.faces //
      contact.left.project mesh.faces = mesh.internalEdges[index.val]'index.isLt} := by
  let edge := mesh.internalEdges[index.val]'index.isLt
  have located (directed : OrientedEdge vertices) (member : directed ∈ pairedEdgeOccurrences mesh.internalEdges) :
      directed ∈ triangles.flatMap OrientedTriangle.boundary := by
    rewrite [same]
    exact (EdgeReordering.mem_iff mesh.incidence directed).mpr (Membership.mem_append.mpr (.inr member))
  have member := internal_member mesh.internalEdges index
  let left := indexedSource mesh triangles same edge (located edge member)
  let right := indexedSource mesh triangles same edge.reverse
    (located edge.reverse (pairedEdgeOccurrences_reverse_mem mesh.internalEdges member))
  exact ⟨⟨left.val, right.val, right.property.trans (congrArg OrientedEdge.reverse left.property).symm⟩,
    left.property⟩

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
