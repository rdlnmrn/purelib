module

public import Purelib.Topology.Surface.Cut.PairedBoundary
import Purelib.Topology.Surface.Cut.BoundaryPairs
public import Purelib.Topology.Surface.Cut.VertexGluing
import Purelib.Topology.Surface.Cut.BoundaryVertices
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingForest
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Vertices
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.DualWalks
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.QuotientFreeOmega

/-!
# Connected sewings of cyclic two-layer meshes

Original vertex-preserving routes connect successive first triangles.
Prepending their short steps constructs a face-to-root walk by structural
recursion. One reversal gives the original root-to-face connection. The
same actual face table then supplies one retained forest and its sole cut
polygon, with their original checked sewing and occurrence coverage.
-/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals

open Purelib.Data.List
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh.CornerWalks
open Purelib.Topology.Mesh.DualWalks (DualWalk DualConnection)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.BoundaryPairs.SewingForest.SinglePolygon
  (edgePairing originalEdges_unique boundary_iff boundary_member)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs
open Purelib.Topology.Surface.Cut.VertexGluing (PairVertexJoin)
open Purelib.Topology.Surface.Cut.VertexGluing.SewingForest.SinglePolygon (vertexJoin_iff)
open Purelib.Topology.Surface.Cut.BoundaryVertices.SewingForest.SinglePolygon (boundary_projection_mem_iff)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon singlePolygon)

/-- Prepend consecutive original first-triangle steps toward the retained zero-index root.

Structural recursion follows the requested natural position. Each step
uses the same original outer vertex in both incident faces and appends
its short vertex-preserving route to the already constructed tail.
-/
private def firstToRoot {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) :
    (position : Nat) → (bound : position < count) →
      DualWalk mesh.faces (Code.encode (⟨position, bound⟩ : Fin count) (0 : Fin 2))
        (Code.encode (⟨0, positive⟩ : Fin count) (0 : Fin 2))
  | 0, _ => .nil _
  | position + 1, bound => by
      let previous : Fin count := ⟨position, Nat.lt_trans (Nat.lt_succ_self position) bound⟩
      let current : Fin count := ⟨position + 1, bound⟩
      have next : Successor.cyclicSuccessor positive previous = current := by
        apply Fin.ext
        rewrite [Successor.cyclicSuccessor, dite_eq_left bound]
        rfl
      let tail := firstToRoot positive mesh faceTable position previous.isLt
      let step := cyclicVertexConnection positive mesh faceTable (outerIndex current)
        (Code.encode current (0 : Fin 2)) (Code.encode previous (0 : Fin 2))
        (by
          rewrite [faceTable _, cyclicFace_encode]
          change outerIndex current = _ ∨ outerIndex current = _ ∨ outerIndex current = _
          exact Or.inr (Or.inl rfl))
        (by
          rewrite [faceTable _, cyclicFace_encode]
          change outerIndex current = outerIndex (Successor.cyclicSuccessor positive previous) ∨ _
          exact Or.inl (congrArg outerIndex next.symm))
      exact step.val.append tail

/-- Read one original face's route to the same zero-index root without rebuilding its tail.

The bounded face code selects its original first or second triangle. The
first-triangle route is prepared once; a second triangle prepends its own
vertex-preserving diagonal step to that same retained route.
-/
private def toRoot {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) (face : Fin (2 * count)) :
    DualWalk mesh.faces face (Code.encode (⟨0, positive⟩ : Fin count) (0 : Fin 2)) := by
  let index := edgeIndex face
  let tail := firstToRoot positive mesh faceTable index.val index.isLt
  have decoded : Code.encode (edgeIndex face) (sideIndex face) = face :=
    Code.encode_decode (by decide) face
  refine decoded ▸ ?_
  by_cases lower : sideIndex face = (0 : Fin 2)
  · rewrite [lower]
    exact tail
  · have nonzero : (sideIndex face).val ≠ 0 := by
      intro zero
      apply lower
      apply Fin.ext
      exact zero
    have upper : sideIndex face = (1 : Fin 2) := by
      apply Fin.ext
      change (sideIndex face).val = 1
      have bound := (sideIndex face).isLt
      omega0
    rewrite [upper]
    let vertex := outerIndex (Successor.cyclicSuccessor positive index)
    let step := cyclicVertexConnection positive mesh faceTable vertex
      (Code.encode index (1 : Fin 2)) (Code.encode index (0 : Fin 2))
      (by
        rewrite [faceTable _, cyclicFace_encode]
        change vertex = _ ∨ vertex = _ ∨ vertex = _
        exact Or.inl rfl)
      (by
        rewrite [faceTable _, cyclicFace_encode]
        change vertex = _ ∨ vertex = _ ∨ vertex = _
        exact Or.inl rfl)
    exact step.val.append tail

/-- Construct complete face connectivity on the same retained cyclic mesh.

The original zero-index first triangle supplies the root. Every query
constructs its face-to-root walk by short prefixes, then reverses it once.
All steps retain actual opposite triangle-edge occurrences from the same
face table; no mesh or coordinate preparation is repeated.
-/
public def cyclicDualConnection {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) : DualConnection mesh.faces :=
  { root := Code.encode (⟨0, positive⟩ : Fin count) (0 : Fin 2)
    paths := fun face => (toRoot positive mesh faceTable face).reverse }

/-- Sew the same actual cyclic faces once and retain their original forest and sole cut polygon.

Unique original oriented incidence and the internally constructed dual
connection prove that the canonical forest has exactly one patch. That
patch retains its complete checked assembly and covers every original
face once; it is read from the same stored forest without replaying it.
-/
public def cyclicSewing {count : Nat} (positive : 0 < count) (large : 2 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) :
    (forest : SewingForest mesh.faces) × SinglePolygon forest := by
  let doubled := 2 * count
  let forest := SewingForest.build (vertexCount := doubled) (faceCount := doubled) mesh.faces
  have original := triangleEdgeOccurrences_congr faceTable
  have unique : (triangleEdgeOccurrences mesh.faces).Nodup :=
    original.symm ▸ cyclicFace_edges_nodup positive large
  exact ⟨forest, singlePolygon forest unique (cyclicDualConnection positive mesh faceTable)⟩

/-- A pairing of the same cut polygon with one actual pair and its original physical boundary.

This exact view retains the original pairing, its sole stored pair and
an occurrence-preserving reordering of the projected residual boundary
to the supplied mesh boundary. Its one pair generates exactly the
surface-label fibers on active cut vertices, and every original surface
vertex is represented on that cut boundary. Both edges keep their own
cut vertices and the original complete pairing. Every surface label
also has an actual residual boundary source, and the pair's four cut
endpoints are distinct.
-/
public abbrev SingleCut {count : Nat} (mesh : Triangulation (2 * count) (2 * count))
    {forest : SewingForest mesh.faces} (polygon : SinglePolygon forest) :=
  (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary) ×
    {pair : ProjectedEdgePair polygon.patch.cut.vertexLabels //
      pairing.pairs = [pair] ∧
        EdgeReordering (pairing.boundary.map
          (VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels)) mesh.boundary ∧
        (∀ first last : Fin polygon.patch.cut.count,
          first ∈ polygon.patch.cut.boundary.map OrientedEdge.start →
          last ∈ polygon.patch.cut.boundary.map OrientedEdge.start →
          (PairVertexJoin [pair] first last ↔
            polygon.patch.cut.vertexLabels first = polygon.patch.cut.vertexLabels last)) ∧
        (∀ vertex : Fin (2 * count), ∃ source : Fin polygon.patch.cut.count,
          source ∈ polygon.patch.cut.boundary.map OrientedEdge.start ∧
            polygon.patch.cut.vertexLabels source = vertex) ∧
        (∀ vertex : Fin (2 * count), ∃ edge ∈ pairing.boundary,
          polygon.patch.cut.vertexLabels edge.start = vertex) ∧
        [pair.first.start, pair.first.finish, pair.second.start, pair.second.finish].Nodup}

namespace SingleCut

variable {count : Nat} {mesh : Triangulation (2 * count) (2 * count)}
  {forest : SewingForest mesh.faces} {polygon : SinglePolygon forest}

/-- The retained residual occurrences reorder to the same original physical mesh boundary. -/
public theorem boundary_reordering (cut : SingleCut mesh polygon) :
    EdgeReordering (cut.1.boundary.map
      (VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels)) mesh.boundary :=
  cut.2.property.2.1

/-- The actual sole pair generates precisely the surface-label fibers on the active cut boundary.

Both vertices belong to the same retained cut disk. The equivalence keeps
that pair's original cut endpoints and excludes additional vertex pinches
or separate active cut vertices above one unconnected surface label.
-/
public theorem vertexJoin_iff (cut : SingleCut mesh polygon) {first last : Fin polygon.patch.cut.count}
    (firstMember : first ∈ polygon.patch.cut.boundary.map OrientedEdge.start)
    (lastMember : last ∈ polygon.patch.cut.boundary.map OrientedEdge.start) :
    PairVertexJoin [cut.2.val] first last ↔
      polygon.patch.cut.vertexLabels first = polygon.patch.cut.vertexLabels last :=
  cut.2.property.2.2.1 first last firstMember lastMember

/-- Every original mesh vertex is the label of an active source on this same cut boundary. -/
public theorem boundary_surjective (cut : SingleCut mesh polygon) (vertex : Fin (2 * count)) :
    ∃ source : Fin polygon.patch.cut.count,
      source ∈ polygon.patch.cut.boundary.map OrientedEdge.start ∧
        polygon.patch.cut.vertexLabels source = vertex :=
  cut.2.property.2.2.2.1 vertex

/-- Every original vertex labels an actual residual cut edge on the physical boundary. -/
public theorem physical_boundary_surjective (cut : SingleCut mesh polygon) (vertex : Fin (2 * count)) :
    ∃ edge ∈ cut.1.boundary, polygon.patch.cut.vertexLabels edge.start = vertex :=
  cut.2.property.2.2.2.2.1 vertex

/-- The retained pair has four distinct actual cut endpoints.

The simple cut disk separates its pair from the residual physical
boundary. Exact vertex fibers and physical coverage exclude either
collapsed matched endpoint, retaining two distinct endpoint joins.
-/
public theorem endpoints_nodup (cut : SingleCut mesh polygon) :
    [cut.2.val.first.start, cut.2.val.first.finish, cut.2.val.second.start,
      cut.2.val.second.finish].Nodup :=
  cut.2.property.2.2.2.2.2

/-- Construct both original boundary paths from this same retained cut polygon and pair.

The polygon is passed as a value so the procedure consumes its actual
cached boundary. The result retains the two original splits and one
shared first remainder, with exact cut paths and residual incidence.
-/
public def split (polygon : SinglePolygon forest) (cut : SingleCut mesh polygon) :
    PairedBoundary.Split cut.1 cut.2.val :=
  PairedBoundary.split polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
    cut.1 cut.2.val cut.2.property.1 polygon.patch.cut.closed (endpoints_nodup cut)

end SingleCut

/-- Pair a retained cyclic cut polygon once and identify its sole remaining cut pair.

Unique oriented incidence identifies the projected residual occurrences
with the same original reduced mesh boundary. Exact occurrence counts
then give one stored pair, read directly from that pairing. The original
forest, cut vertices, edge labels and physical boundary are preserved.
Vertex-preserving routes identify the exact active label fibers, and
original triangle incidence represents every original mesh vertex.
-/
public def cyclicCut {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse))
    {forest : SewingForest mesh.faces} (polygon : SinglePolygon forest) : SingleCut mesh polygon := by
  have original := triangleEdgeOccurrences_congr faceTable
  have enough : 2 ≤ count := Nat.le_trans (by decide : 2 ≤ 3) large
  have unique : (triangleEdgeOccurrences mesh.faces).Nodup :=
    original.symm ▸ cyclicFace_edges_nodup positive enough
  have nonloop : ∀ edge ∈ triangleEdgeOccurrences mesh.faces, edge.start ≠ edge.finish := by
    intro edge member
    rcases (triangleEdgeOccurrences_mem_iff _ _).mp (original ▸ member) with ⟨face, side, same⟩
    cases same
    exact cyclicFace_edge_nonloop positive enough face side
  let pairing := edgePairing polygon nonloop
  have cutUnique : (polygon.patch.cut.boundary.map
      (VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels)).Nodup := by
    rewrite [polygon.patch.cut.boundary_eq]
    exact BoundaryPairs.SewnPatch.boundary_unique polygon.patch (originalEdges_unique polygon unique)
  have residualUnique := pairing.boundary_nodup cutUnique
  have physicalUnique := (Permutation.nodup_append_parts (mesh.incidence.nodup unique)).1
  have ordering : EdgeReordering (pairing.boundary.map
      (VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels)) mesh.boundary :=
    EdgeReordering.ofPerm (Permutation.of_nodup_mem_iff residualUnique physicalUnique
      (fun edge => (boundary_iff polygon unique pairing edge).trans
        (mesh.boundary_mem_iff unique nonloop reduced edge).symm))
  have residualCount := ordering.length_eq
  rewrite [Map.length_map] at residualCount
  have physicalCount := cyclic_boundary_length positive large mesh faceTable reduced
  have cutCount := polygon.boundaryCount
  have incidenceCount := pairing.length_eq
  have one : pairing.pairs.length = 1 := by omega0
  let selected := pairing.singlePair one
  have joins (first last : Fin polygon.patch.cut.count)
      (firstMember : first ∈ polygon.patch.cut.boundary.map OrientedEdge.start)
      (lastMember : last ∈ polygon.patch.cut.boundary.map OrientedEdge.start) :
      PairVertexJoin [selected.val] first last ↔
        polygon.patch.cut.vertexLabels first = polygon.patch.cut.vertexLabels last := by
    have firstActive := (BoundaryVertices.CutPatch.Assembly.active_iff_boundary
      polygon.patch.assembly first).mpr firstMember
    have lastActive := (BoundaryVertices.CutPatch.Assembly.active_iff_boundary
      polygon.patch.assembly last).mpr lastMember
    have originalJoin := vertexJoin_iff polygon unique nonloop
      (cyclicVertexConnection positive mesh faceTable) pairing firstActive lastActive
    rewrite [selected.property] at originalJoin
    exact originalJoin
  have covers (vertex : Fin (2 * count)) : ∃ source : Fin polygon.patch.cut.count,
      source ∈ polygon.patch.cut.boundary.map OrientedEdge.start ∧
        polygon.patch.cut.vertexLabels source = vertex :=
    Map.mem_map.mp ((boundary_projection_mem_iff polygon vertex).mpr
      (cyclic_vertex_incident positive mesh faceTable vertex))
  have residualCovers (vertex : Fin (2 * count)) :
      ∃ edge ∈ pairing.boundary, polygon.patch.cut.vertexLabels edge.start = vertex := by
    obtain ⟨edge, member, sourceEq⟩ := cyclic_boundary_vertex positive large mesh faceTable reduced vertex
    obtain ⟨originalEdge, originalMember, equal⟩ := Map.mem_map.mp ((ordering.mem_iff edge).mpr member)
    exact ⟨originalEdge, originalMember, (congrArg OrientedEdge.start equal).trans sourceEq⟩
  have cutNonloop : ∀ edge ∈ polygon.patch.cut.boundary,
      polygon.patch.cut.vertexLabels edge.start ≠ polygon.patch.cut.vertexLabels edge.finish := by
    intro edge member
    apply nonloop (VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels edge)
    apply boundary_member polygon
    have mapped := Map.mem_map_of_mem
      (f := VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels) member
    rewrite [polygon.patch.cut.boundary_eq] at mapped
    exact mapped
  have distinct := PairVertexJoin.endpoints_nodup pairing selected.val selected.property
    polygon.patch.cut.simple cutNonloop
    (fun first firstMember last lastMember same => (joins first last firstMember lastMember).mpr same)
    residualCovers
  exact ⟨pairing, selected.val, selected.property, ordering, joins, covers, residualCovers, distinct⟩

end Purelib.Topology.Mesh.IndexedQuadrilaterals
