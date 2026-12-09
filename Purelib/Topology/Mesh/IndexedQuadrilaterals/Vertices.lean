module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.List.Membership
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Tactic.QuotientFreeOmega

/-!
# Vertex connections in cyclic two-layer meshes

Every incident face occurs among three displayed positions at its vertex.
Two explicit seams connect those positions while preserving that vertex,
including the final-to-first cyclic join.
-/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals

open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh.CornerWalks
open Purelib.Topology.Mesh.DualWalks (DualWalk)

/-- A retained dual walk whose every crossed seam contains the same original vertex. -/
private abbrev VertexWalk {vertices faces : Nat} (table : Fin faces → OrientedTriangle vertices)
    (vertex : Fin vertices) (first last : Fin faces) :=
  {path : DualWalk table first last // CornerWalks.DualWalk.AtVertex vertex path}

/-- Incident faces at one original vertex retain a route through that same vertex. -/
private abbrev VertexConnectionAt {vertices faces : Nat} (table : Fin faces → OrientedTriangle vertices)
    (vertex : Fin vertices) :=
  (first last : Fin faces) → OrientedTriangle.ContainsVertex (table first) vertex →
    OrientedTriangle.ContainsVertex (table last) vertex → VertexWalk table vertex first last

/-- Choose one of three retained routes to their common middle triangle.

The bounded source face selects its original outer route or the empty
middle route. Complete coverage identifies the remaining face without a
search or another face construction.
-/
private def toMiddle {vertices faces : Nat} {table : Fin faces → OrientedTriangle vertices}
    {vertex : Fin vertices} {first middle last : Fin faces}
    (left : VertexWalk table vertex first middle) (right : VertexWalk table vertex last middle)
    (face : Fin faces) (covered : face = first ∨ face = middle ∨ face = last) :
    VertexWalk table vertex face middle :=
  if atFirst : face = first then atFirst.symm ▸ left
  else if atMiddle : face = middle then atMiddle.symm ▸ ⟨.nil middle, trivial⟩
  else ((covered.resolve_left atFirst).resolve_left atMiddle).symm ▸ right

/-- Join two incident triangles through the same retained middle triangle and vertex.

Both endpoint queries consume the same two prepared routes. Reversing the
target route and appending it to the source route preserves the original
vertex at every crossed seam.
-/
private def connectThree {vertices faces : Nat} {table : Fin faces → OrientedTriangle vertices}
    {vertex : Fin vertices} {first middle last : Fin faces}
    (left : VertexWalk table vertex first middle) (right : VertexWalk table vertex last middle)
    (covered : ∀ face, OrientedTriangle.ContainsVertex (table face) vertex →
      face = first ∨ face = middle ∨ face = last)
    (source target : Fin faces) (sourceAt : OrientedTriangle.ContainsVertex (table source) vertex)
    (targetAt : OrientedTriangle.ContainsVertex (table target) vertex) :
    VertexWalk table vertex source target :=
  let sourcePath := toMiddle left right source (covered source sourceAt)
  let targetPath := toMiddle left right target (covered target targetAt)
  ⟨sourcePath.val.append targetPath.val.reverse, sourcePath.property.append targetPath.property.reverse⟩

/-- Every face incident to an original outer vertex is one of its three actual bounded occurrences.

The doubled layer labels exclude all inner corners. The remaining scalar
index identities identify the original edge or its cyclic predecessor and
the actual first or second triangle position.
-/
private theorem outer_faces {count : Nat} (positive : 0 < count)
    (index : Fin count) (face : Fin (2 * count))
    (contains : OrientedTriangle.ContainsVertex (cyclicFace positive face) (outerIndex index)) :
    face = Code.encode (Predecessor.cyclicPredecessor positive index) (0 : Fin 2) ∨
      face = Code.encode (Predecessor.cyclicPredecessor positive index) (1 : Fin 2) ∨
        face = Code.encode index (0 : Fin 2) := by
  have faceBound := face.isLt
  have indexBound := index.isLt
  dsimp only [OrientedTriangle.ContainsVertex, cyclicFace, cyclicQuadrilateral, IndexedQuadrilateral.face,
    IndexedQuadrilateral.firstTriangle, IndexedQuadrilateral.secondTriangle, outerIndex, innerIndex,
    edgeIndex, sideIndex, Successor.cyclicSuccessor] at contains
  by_cases face.val % 2 = 0 <;>
    by_cases face.val / 2 + 1 < count <;>
    simp (disch := assumption) only [-eq_self, -iff_self, ite_eq_left, ite_eq_right,
      dite_eq_left, dite_eq_right] at contains
  all_goals
    rcases contains with same | same | same
    all_goals
      have values := congrArg Fin.val same
      dsimp only [OrientedTriangle.first, OrientedTriangle.second, OrientedTriangle.third, Fin.val] at values
      dsimp only [Code.encode, Predecessor.cyclicPredecessor]
      by_cases zero : index.val = 0 <;>
        (first | rewrite [dite_eq_left zero] | rewrite [dite_eq_right zero]) <;> first
      | apply Or.inl; apply Fin.ext; dsimp only [Fin.val]; omega0
      | apply Or.inr; apply Or.inl; apply Fin.ext; dsimp only [Fin.val]; omega0
      | apply Or.inr; apply Or.inr; apply Fin.ext; dsimp only [Fin.val]; omega0

/-- Every face incident to an original inner vertex is one of its three actual bounded occurrences.

The doubled layer labels exclude all outer corners. The remaining scalar
index identities retain both triangles on the original edge and the second
triangle on its cyclic predecessor.
-/
private theorem inner_faces {count : Nat} (positive : 0 < count)
    (index : Fin count) (face : Fin (2 * count))
    (contains : OrientedTriangle.ContainsVertex (cyclicFace positive face) (innerIndex index)) :
    face = Code.encode (Predecessor.cyclicPredecessor positive index) (1 : Fin 2) ∨
      face = Code.encode index (0 : Fin 2) ∨ face = Code.encode index (1 : Fin 2) := by
  have faceBound := face.isLt
  have indexBound := index.isLt
  dsimp only [OrientedTriangle.ContainsVertex, cyclicFace, cyclicQuadrilateral, IndexedQuadrilateral.face,
    IndexedQuadrilateral.firstTriangle, IndexedQuadrilateral.secondTriangle, outerIndex, innerIndex,
    edgeIndex, sideIndex, Successor.cyclicSuccessor] at contains
  by_cases face.val % 2 = 0 <;>
    by_cases face.val / 2 + 1 < count <;>
    simp (disch := assumption) only [-eq_self, -iff_self, ite_eq_left, ite_eq_right,
      dite_eq_left, dite_eq_right] at contains
  all_goals
    rcases contains with same | same | same
    all_goals
      have values := congrArg Fin.val same
      dsimp only [OrientedTriangle.first, OrientedTriangle.second, OrientedTriangle.third, Fin.val] at values
      dsimp only [Code.encode, Predecessor.cyclicPredecessor]
      by_cases zero : index.val = 0 <;>
        (first | rewrite [dite_eq_left zero] | rewrite [dite_eq_right zero]) <;> first
      | apply Or.inl; apply Fin.ext; dsimp only [Fin.val]; omega0
      | apply Or.inr; apply Or.inl; apply Fin.ext; dsimp only [Fin.val]; omega0
      | apply Or.inr; apply Or.inr; apply Fin.ext; dsimp only [Fin.val]; omega0

/-- Connect all original incident faces at one outer vertex through its diagonal and radial seam.

The previous quadrilateral supplies the middle triangle. Its diagonal
connects the other previous triangle, and its radial side connects the
first triangle on the original edge, including the cyclic wrap.
-/
private def outerConnection {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) (index : Fin count) :
    VertexConnectionAt mesh.faces (outerIndex index) := by
  let previous := Predecessor.cyclicPredecessor positive index
  let first := Code.encode previous (0 : Fin 2)
  let middle := Code.encode previous (1 : Fin 2)
  let last := Code.encode index (0 : Fin 2)
  have firstFace : mesh.faces first = ⟨outerIndex index, outerIndex previous, innerIndex previous⟩ := by
    rewrite [faceTable _, cyclicFace_encode]
    change (⟨outerIndex (Successor.cyclicSuccessor positive previous), outerIndex previous,
      innerIndex previous⟩ : OrientedTriangle (2 * count)) = _
    rewrite [Successor.successor_predecessor]
    rfl
  have middleFace : mesh.faces middle = ⟨outerIndex index, innerIndex previous, innerIndex index⟩ := by
    rewrite [faceTable _, cyclicFace_encode]
    change (⟨outerIndex (Successor.cyclicSuccessor positive previous), innerIndex previous,
      innerIndex (Successor.cyclicSuccessor positive previous)⟩ : OrientedTriangle (2 * count)) = _
    rewrite [Successor.successor_predecessor]
    rfl
  have lastFace : mesh.faces last =
      ⟨outerIndex (Successor.cyclicSuccessor positive index), outerIndex index, innerIndex index⟩ := by
    rewrite [faceTable _, cyclicFace_encode]
    rfl
  let left : VertexWalk mesh.faces (outerIndex index) first middle :=
    ⟨.cons ⟨innerIndex previous, outerIndex index⟩
      (by rewrite [firstFace]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (by rewrite [middleFace]; exact List.mem_cons_self) (.nil _), by
      dsimp only [CornerWalks.DualWalk.AtVertex]
      exact ⟨Or.inr rfl, trivial⟩⟩
  let right : VertexWalk mesh.faces (outerIndex index) last middle :=
    ⟨.cons ⟨outerIndex index, innerIndex index⟩
      (by rewrite [lastFace]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (by rewrite [middleFace]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (.nil _), by
      dsimp only [CornerWalks.DualWalk.AtVertex]
      exact ⟨Or.inl rfl, trivial⟩⟩
  exact connectThree left right (fun face contains =>
    outer_faces positive index face (faceTable face ▸ contains))

/-- Connect all original incident faces at one inner vertex through its radial seam and diagonal.

The original edge's first triangle supplies the middle triangle. Its
radial seam meets the previous edge's second triangle; its diagonal meets
the second triangle on the original edge.
-/
private def innerConnection {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) (index : Fin count) :
    VertexConnectionAt mesh.faces (innerIndex index) := by
  let previous := Predecessor.cyclicPredecessor positive index
  let first := Code.encode previous (1 : Fin 2)
  let middle := Code.encode index (0 : Fin 2)
  let last := Code.encode index (1 : Fin 2)
  have firstFace : mesh.faces first = ⟨outerIndex index, innerIndex previous, innerIndex index⟩ := by
    rewrite [faceTable _, cyclicFace_encode]
    change (⟨outerIndex (Successor.cyclicSuccessor positive previous), innerIndex previous,
      innerIndex (Successor.cyclicSuccessor positive previous)⟩ : OrientedTriangle (2 * count)) = _
    rewrite [Successor.successor_predecessor]
    rfl
  have middleFace : mesh.faces middle =
      ⟨outerIndex (Successor.cyclicSuccessor positive index), outerIndex index, innerIndex index⟩ := by
    rewrite [faceTable _, cyclicFace_encode]
    rfl
  have lastFace : mesh.faces last = ⟨outerIndex (Successor.cyclicSuccessor positive index),
      innerIndex index, innerIndex (Successor.cyclicSuccessor positive index)⟩ := by
    rewrite [faceTable _, cyclicFace_encode]
    rfl
  let left : VertexWalk mesh.faces (innerIndex index) first middle :=
    ⟨.cons ⟨innerIndex index, outerIndex index⟩
      (by rewrite [firstFace]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (by rewrite [middleFace]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (.nil _), by
      dsimp only [CornerWalks.DualWalk.AtVertex]
      exact ⟨Or.inl rfl, trivial⟩⟩
  let right : VertexWalk mesh.faces (innerIndex index) last middle :=
    ⟨.cons ⟨outerIndex (Successor.cyclicSuccessor positive index), innerIndex index⟩
      (by rewrite [lastFace]; exact List.mem_cons_self)
      (by rewrite [middleFace]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (.nil _), by
      dsimp only [CornerWalks.DualWalk.AtVertex]
      exact ⟨Or.inr rfl, trivial⟩⟩
  exact connectThree left right (fun face contains =>
    inner_faces positive index face (faceTable face ▸ contains))

/-- Construct vertex-preserving routes between every pair of incident faces in the same retained cyclic mesh.

The doubled vertex label selects its original layer and cyclic index.
Complete incident-face classification selects one of three retained
positions; two explicit seam steps connect them through their original
middle triangle. Every crossed seam contains that same requested vertex.
-/
public def cyclicVertexConnection {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) : VertexConnection mesh.faces := by
  intro vertex first last firstAt lastAt
  by_cases outer : vertex.val < count
  · let index : Fin count := ⟨vertex.val, outer⟩
    have same : outerIndex index = vertex := Fin.ext rfl
    let path := outerConnection positive mesh faceTable index first last
      (same.symm ▸ firstAt) (same.symm ▸ lastAt)
    exact ⟨path.val, same ▸ path.property⟩
  · let index : Fin count := ⟨vertex.val - count, by have bound := vertex.isLt; omega0⟩
    have same : innerIndex index = vertex := by
      apply Fin.ext
      change count + (vertex.val - count) = vertex.val
      omega0
    let path := innerConnection positive mesh faceTable index first last
      (same.symm ▸ firstAt) (same.symm ▸ lastAt)
    exact ⟨path.val, same ▸ path.property⟩

/-- Every original doubled-layer vertex occurs in an actual retained triangle.

Its layer selects the second or third corner of the first triangle on
its original cyclic edge. The bounded index is retained in that same
face bank, so there are no unused original surface-vertex labels.
-/
public theorem cyclic_vertex_incident {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) (vertex : Fin (2 * count)) :
    ∃ face, OrientedTriangle.ContainsVertex (mesh.faces face) vertex := by
  by_cases outer : vertex.val < count
  · let index : Fin count := ⟨vertex.val, outer⟩
    refine ⟨Code.encode index (0 : Fin 2), ?_⟩
    rewrite [faceTable _, cyclicFace_encode]
    change vertex = outerIndex (Successor.cyclicSuccessor positive index) ∨
      vertex = outerIndex index ∨ vertex = innerIndex index
    exact Or.inr (Or.inl (Fin.ext rfl))
  · let index : Fin count := ⟨vertex.val - count, by have bound := vertex.isLt; omega0⟩
    refine ⟨Code.encode index (0 : Fin 2), ?_⟩
    rewrite [faceTable _, cyclicFace_encode]
    change vertex = outerIndex (Successor.cyclicSuccessor positive index) ∨
      vertex = outerIndex index ∨ vertex = innerIndex index
    apply Or.inr
    apply Or.inr
    apply Fin.ext
    change vertex.val = count + (vertex.val - count)
    omega0

/-- Every original doubled-layer vertex starts an actual edge of the reduced physical boundary.

The outer layer uses the first triangle's outer side on the preceding
cyclic edge. The inner layer uses the second triangle's inner side on
its own edge. Both sources retain their original bounded surface labels.
-/
public theorem cyclic_boundary_vertex {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (vertex : Fin (2 * count)) : ∃ edge ∈ mesh.boundary, edge.start = vertex := by
  by_cases outer : vertex.val < count
  · let index : Fin count := ⟨vertex.val, outer⟩
    let previous := Predecessor.cyclicPredecessor positive index
    let face := Code.encode previous (0 : Fin 2)
    refine ⟨(mesh.faces face).edge 0, ?_, ?_⟩
    · apply (cyclicFace_boundary_iff positive large mesh faceTable reduced face 0).mpr
      rewrite [sideIndex_encode]
      exact Or.inl ⟨rfl, rfl⟩
    · rewrite [faceTable _, cyclicFace_encode]
      change outerIndex (Successor.cyclicSuccessor positive previous) = vertex
      rewrite [Successor.successor_predecessor]
      exact Fin.ext rfl
  · let index : Fin count := ⟨vertex.val - count, by have bound := vertex.isLt; omega0⟩
    let face := Code.encode index (1 : Fin 2)
    refine ⟨(mesh.faces face).edge 1, ?_, ?_⟩
    · apply (cyclicFace_boundary_iff positive large mesh faceTable reduced face 1).mpr
      rewrite [sideIndex_encode]
      exact Or.inr ⟨rfl, rfl⟩
    · rewrite [faceTable _, cyclicFace_encode]
      change innerIndex index = vertex
      apply Fin.ext
      change count + (vertex.val - count) = vertex.val
      omega0

/-- The current and preceding same-layer face positions differ in a cycle with at least two edges.

Their original edge coordinates decode from the same face positions.
Both predecessor branches exclude a fixed position under the size bound.
-/
private theorem current_face_ne_previous {count : Nat} (positive : 0 < count) (large : 2 ≤ count)
    (index : Fin count) (side : Fin 2) :
    Code.encode index side ≠ Code.encode (Predecessor.cyclicPredecessor positive index) side := by
  intro same
  have original := congrArg edgeIndex same
  rewrite [edgeIndex_encode, edgeIndex_encode] at original
  have values := congrArg Fin.val original
  have bounded := index.isLt
  dsimp only [Predecessor.cyclicPredecessor] at values
  split at values
  all_goals
    dsimp only [Fin.val] at values
    omega0

/-- A classified boundary side is retained and has no reverse in the same original triangle bank.

The original reduced-boundary criterion supplies retention. Its complete
face-side reverse classification excludes every opposite occurrence.
-/
private theorem exposed_side {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (face : Fin (2 * count)) (side : Fin 3)
    (boundary : (sideIndex face).val = 0 ∧ side.val = 0 ∨ (sideIndex face).val = 1 ∧ side.val = 1) :
    (mesh.faces face).edge side ∈ mesh.boundary ∧
      ((mesh.faces face).edge side).reverse ∉ triangleEdgeOccurrences mesh.faces := by
  refine ⟨(cyclicFace_boundary_iff positive large mesh faceTable reduced face side).mpr boundary, ?_⟩
  have original := triangleEdgeOccurrences_congr faceTable
  intro reversed
  rewrite [original, faceTable face] at reversed
  exact ((cyclicFace_reverse_mem_iff positive large face side).mp reversed) boundary

/-- The original outer connection traverses its three incident faces in their directed corner order.

The first and final face positions are distinct from the stored middle.
Selecting those original routes exposes their unchanged two-step walk.
-/
private theorem outer_link_order {count : Nat} (positive : 0 < count) (large : 2 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) (index : Fin count)
    (firstAt : OrientedTriangle.ContainsVertex
      (mesh.faces (Code.encode (Predecessor.cyclicPredecessor positive index) (0 : Fin 2))) (outerIndex index))
    (lastAt : OrientedTriangle.ContainsVertex (mesh.faces (Code.encode index (0 : Fin 2))) (outerIndex index)) :
    let path := outerConnection positive mesh faceTable index _ _ firstAt lastAt
    DualWalk.Around (outerIndex index) path.val ∧ path.val.faceIndices =
      [Code.encode (Predecessor.cyclicPredecessor positive index) (0 : Fin 2),
        Code.encode (Predecessor.cyclicPredecessor positive index) (1 : Fin 2), Code.encode index (0 : Fin 2)] := by
  have apart := current_face_ne_previous positive large index (0 : Fin 2)
  have middleApart : Code.encode index (0 : Fin 2) ≠
      Code.encode (Predecessor.cyclicPredecessor positive index) (1 : Fin 2) := by
    intro same
    have positions := congrArg sideIndex same
    rewrite [sideIndex_encode, sideIndex_encode] at positions
    exact (by decide : (0 : Fin 2) ≠ 1) positions
  dsimp only [outerConnection, connectThree, toMiddle]
  rewrite [dite_eq_left rfl]
  rewrite [dite_eq_right apart]
  rewrite [dite_eq_right middleApart]
  dsimp only [DualWalk.append, DualWalk.reverse, DualWalk.faceIndices, DualWalk.Around, OrientedEdge.reverse]
  exact ⟨⟨rfl, rfl, trivial⟩, rfl⟩

/-- The original inner connection traverses its three incident faces in the reverse index order.

The direction starts on the current second triangle, passes through the
current first triangle, and ends on the preceding second triangle.
-/
private theorem inner_link_order {count : Nat} (positive : 0 < count) (large : 2 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) (index : Fin count)
    (firstAt : OrientedTriangle.ContainsVertex (mesh.faces (Code.encode index (1 : Fin 2))) (innerIndex index))
    (lastAt : OrientedTriangle.ContainsVertex
      (mesh.faces (Code.encode (Predecessor.cyclicPredecessor positive index) (1 : Fin 2))) (innerIndex index)) :
    let path := innerConnection positive mesh faceTable index _ _ firstAt lastAt
    DualWalk.Around (innerIndex index) path.val ∧ path.val.faceIndices =
      [Code.encode index (1 : Fin 2), Code.encode index (0 : Fin 2),
        Code.encode (Predecessor.cyclicPredecessor positive index) (1 : Fin 2)] := by
  have apart := current_face_ne_previous positive large index (1 : Fin 2)
  have middleApart : Code.encode index (1 : Fin 2) ≠ Code.encode index (0 : Fin 2) := by
    intro same
    have positions := congrArg sideIndex same
    rewrite [sideIndex_encode, sideIndex_encode] at positions
    exact (by decide : (1 : Fin 2) ≠ 0) positions
  dsimp only [innerConnection, connectThree, toMiddle]
  rewrite [dite_eq_right apart]
  rewrite [dite_eq_right middleApart]
  rewrite [dite_eq_left rfl]
  dsimp only [DualWalk.append, DualWalk.reverse, DualWalk.faceIndices, DualWalk.Around, OrientedEdge.reverse]
  exact ⟨⟨rfl, rfl, trivial⟩, rfl⟩

/-- Retain the complete ordered boundary link at one original outer vertex.

The original connection supplies the walk. Its first and last original
zero-side occurrences are exposed boundary edges, and the three visited
faces exhaust the same vertex's nondegenerate triangle occurrences.
-/
private def outerBoundaryLink {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse)) (index : Fin count) :
    BoundaryLink mesh (outerIndex index) := by
  let previous := Predecessor.cyclicPredecessor positive index
  let first := Code.encode previous (0 : Fin 2)
  let middle := Code.encode previous (1 : Fin 2)
  let last := Code.encode index (0 : Fin 2)
  have firstAt : OrientedTriangle.ContainsVertex (mesh.faces first) (outerIndex index) := by
    rewrite [faceTable _, cyclicFace_encode]
    change outerIndex index = outerIndex (Successor.cyclicSuccessor positive previous) ∨ _
    exact Or.inl (congrArg outerIndex (Successor.successor_predecessor positive index).symm)
  have lastAt : OrientedTriangle.ContainsVertex (mesh.faces last) (outerIndex index) := by
    rewrite [faceTable _, cyclicFace_encode]
    exact Or.inr (Or.inl rfl)
  let path := outerConnection positive mesh faceTable index first last firstAt lastAt
  have order := outer_link_order positive (Nat.le_trans (by decide : 2 ≤ 3) large)
    mesh faceTable index firstAt lastAt
  have firstBoundary := exposed_side positive large mesh faceTable reduced first 0 (by
    rewrite [sideIndex_encode]; exact Or.inl ⟨rfl, rfl⟩)
  have lastBoundary := exposed_side positive large mesh faceTable reduced last 0 (by
    rewrite [sideIndex_encode]; exact Or.inl ⟨rfl, rfl⟩)
  have currentApart := current_face_ne_previous positive (Nat.le_trans (by decide : 2 ≤ 3) large) index 0
  have firstMiddle : first ≠ middle := by
    intro same
    have positions := congrArg sideIndex same
    rewrite [sideIndex_encode, sideIndex_encode] at positions
    exact (by decide : (0 : Fin 2) ≠ 1) positions
  have middleLast : middle ≠ last := by
    intro same
    have positions := congrArg sideIndex same
    rewrite [sideIndex_encode, sideIndex_encode] at positions
    exact (by decide : (1 : Fin 2) ≠ 0) positions
  refine ⟨(first, 0), (last, 0), path.val, ⟨?_, firstBoundary.1, firstBoundary.2⟩,
    ⟨?_, lastBoundary.1, lastBoundary.2⟩, order.1, ?_, ?_, ?_, ?_⟩
  · rewrite [faceTable _, cyclicFace_encode]
    change outerIndex (Successor.cyclicSuccessor positive previous) = outerIndex index
    exact congrArg outerIndex (Successor.successor_predecessor positive index)
  · rewrite [faceTable _, cyclicFace_encode]
    rfl
  · rewrite [order.2]
    apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, .nil⟩⟩⟩
    · intro face member same
      rcases Membership.mem_cons.mp member with equal | member
      · exact firstMiddle (same.trans equal)
      · exact currentApart (same.trans (Membership.mem_singleton.mp member)).symm
    · intro face member same
      exact middleLast (same.trans (Membership.mem_singleton.mp member))
    · intro face member
      exact (List.not_mem_nil member).elim
  · intro face
    rewrite [order.2]
    constructor
    · intro member
      rcases Membership.mem_cons.mp member with equal | member
      · cases equal; exact firstAt
      · rcases Membership.mem_cons.mp member with equal | member
        · cases equal
          rewrite [faceTable _, cyclicFace_encode]
          change outerIndex index = outerIndex (Successor.cyclicSuccessor positive previous) ∨ _
          exact Or.inl (congrArg outerIndex (Successor.successor_predecessor positive index).symm)
        · cases Membership.mem_singleton.mp member
          exact lastAt
    · intro contains
      rcases outer_faces positive index face (faceTable face ▸ contains) with same | same | same
      · exact Membership.mem_cons.mpr (.inl same)
      · exact List.mem_cons_of_mem _ (Membership.mem_cons.mpr (.inl same))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (Membership.mem_singleton.mpr same))
  · have original := triangleEdgeOccurrences_congr faceTable
    exact original.symm ▸ cyclicFace_edges_nodup positive (Nat.le_trans (by decide : 2 ≤ 3) large)
  · intro face member side
    rewrite [faceTable face]
    exact cyclicFace_edge_nonloop positive (Nat.le_trans (by decide : 2 ≤ 3) large) face side

/-- Retain the complete ordered boundary link at one original inner vertex.

The current second triangle, current first triangle and preceding second
triangle follow the oriented inner corner order. Their original one-side
boundary occurrences supply both exposed endpoint rays.
-/
private def innerBoundaryLink {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse)) (index : Fin count) :
    BoundaryLink mesh (innerIndex index) := by
  let previous := Predecessor.cyclicPredecessor positive index
  let first := Code.encode index (1 : Fin 2)
  let middle := Code.encode index (0 : Fin 2)
  let last := Code.encode previous (1 : Fin 2)
  have firstAt : OrientedTriangle.ContainsVertex (mesh.faces first) (innerIndex index) := by
    rewrite [faceTable _, cyclicFace_encode]
    exact Or.inr (Or.inl rfl)
  have lastAt : OrientedTriangle.ContainsVertex (mesh.faces last) (innerIndex index) := by
    rewrite [faceTable _, cyclicFace_encode]
    change _ ∨ _ ∨ innerIndex index = innerIndex (Successor.cyclicSuccessor positive previous)
    exact Or.inr (Or.inr (congrArg innerIndex (Successor.successor_predecessor positive index).symm))
  let path := innerConnection positive mesh faceTable index first last firstAt lastAt
  have order := inner_link_order positive (Nat.le_trans (by decide : 2 ≤ 3) large)
    mesh faceTable index firstAt lastAt
  have firstBoundary := exposed_side positive large mesh faceTable reduced first 1 (by
    rewrite [sideIndex_encode]; exact Or.inr ⟨rfl, rfl⟩)
  have lastBoundary := exposed_side positive large mesh faceTable reduced last 1 (by
    rewrite [sideIndex_encode]; exact Or.inr ⟨rfl, rfl⟩)
  have firstLast := current_face_ne_previous positive (Nat.le_trans (by decide : 2 ≤ 3) large) index 1
  have firstMiddle : first ≠ middle := by
    intro same
    have positions := congrArg sideIndex same
    rewrite [sideIndex_encode, sideIndex_encode] at positions
    exact (by decide : (1 : Fin 2) ≠ 0) positions
  have middleLast : middle ≠ last := by
    intro same
    have positions := congrArg sideIndex same
    rewrite [sideIndex_encode, sideIndex_encode] at positions
    exact (by decide : (0 : Fin 2) ≠ 1) positions
  refine ⟨(first, 1), (last, 1), path.val, ⟨?_, firstBoundary.1, firstBoundary.2⟩,
    ⟨?_, lastBoundary.1, lastBoundary.2⟩, order.1, ?_, ?_, ?_, ?_⟩
  · rewrite [faceTable _, cyclicFace_encode]
    rfl
  · rewrite [faceTable _, cyclicFace_encode]
    change innerIndex (Successor.cyclicSuccessor positive previous) = innerIndex index
    exact congrArg innerIndex (Successor.successor_predecessor positive index)
  · rewrite [order.2]
    apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, .nil⟩⟩⟩
    · intro face member same
      rcases Membership.mem_cons.mp member with equal | member
      · exact firstMiddle (same.trans equal)
      · exact firstLast (same.trans (Membership.mem_singleton.mp member))
    · intro face member same
      exact middleLast (same.trans (Membership.mem_singleton.mp member))
    · intro face member
      exact (List.not_mem_nil member).elim
  · intro face
    rewrite [order.2]
    constructor
    · intro member
      rcases Membership.mem_cons.mp member with equal | member
      · cases equal; exact firstAt
      · rcases Membership.mem_cons.mp member with equal | member
        · cases equal
          rewrite [faceTable _, cyclicFace_encode]
          exact Or.inr (Or.inr rfl)
        · cases Membership.mem_singleton.mp member
          exact lastAt
    · intro contains
      rcases inner_faces positive index face (faceTable face ▸ contains) with same | same | same
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (Membership.mem_singleton.mpr same))
      · exact List.mem_cons_of_mem _ (Membership.mem_cons.mpr (.inl same))
      · exact Membership.mem_cons.mpr (.inl same)
  · have original := triangleEdgeOccurrences_congr faceTable
    exact original.symm ▸ cyclicFace_edges_nodup positive (Nat.le_trans (by decide : 2 ≤ 3) large)
  · intro face member side
    rewrite [faceTable face]
    exact cyclicFace_edge_nonloop positive (Nat.le_trans (by decide : 2 ≤ 3) large) face side

/-- Construct the exhaustive ordered boundary link at every original doubled-bank vertex.

The actual vertex label selects its layer and original cyclic index.
Each branch reuses the original connection walk and retains both bounded
exposed face sides, complete corner order and exact incidence coverage.
-/
public def cyclicBoundaryLink {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (vertex : Fin (2 * count)) : BoundaryLink mesh vertex := by
  by_cases outer : vertex.val < count
  · let index : Fin count := ⟨vertex.val, outer⟩
    have same : outerIndex index = vertex := Fin.ext rfl
    exact same ▸ outerBoundaryLink positive large mesh faceTable reduced index
  · let index : Fin count := ⟨vertex.val - count, by have bounded := vertex.isLt; omega0⟩
    have same : innerIndex index = vertex := by
      apply Fin.ext
      change count + (vertex.val - count) = vertex.val
      omega0
    exact same ▸ innerBoundaryLink positive large mesh faceTable reduced index

end Purelib.Topology.Mesh.IndexedQuadrilaterals
