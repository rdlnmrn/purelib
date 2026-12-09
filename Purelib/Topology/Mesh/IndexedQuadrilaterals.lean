module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.Basic
import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Mesh.TriangleSourceUniqueness
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
public import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Bijection
public import Purelib.Data.Fin.Product.Code
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Data.List.Reverse
import Purelib.Data.List.Permutation
import Purelib.Data.List.Append
import Purelib.Data.List.Map
public import Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Chain.PathBoundary.Cyclic

open Purelib.Topology.Mesh.EdgeCancellation
open _root_.Purelib.Topology.Mesh renaming EdgeCancellation -> EdgeCancellation

open Purelib.Topology.Polygon

open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles.PolygonStokes (BoundaryCycleDecomposition)

public section

/-!
# Indexed quadrilaterals and their actual diagonal cancellation

The diagonal of the two-triangle subdivision occurs in both orientations.
The explicit incidence reordering exposes exactly the four original sides,
independently of any chosen primitive values or geometric embedding.
-/

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals

open Purelib.Topology.Polygon.Stokes (EdgeReordering OrientedEdge OrientedTriangle PrimitivePoint edgeArea_reverse
  edgeListArea pairedEdgeOccurrences triangleBoundaryArea triangleBoundaryArea_eq_wedgeArea triangleWedgeArea)

namespace IndexedQuadrilateral

open Purelib.Topology.Surface.Sewing

open Purelib.Data.List
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {count : Nat}

/-- Read one of the four SAME signed vertex occurrences in boundary order. -/
@[expose] def corner (quad : IndexedQuadrilateral count) : Fin 4 → Fin count :=
  Fin.cases quad.first (Fin.cases quad.second (Fin.cases quad.third (Fin.cases quad.fourth Fin.elim0)))

/-- Corner zero is the original first signed vertex. -/
theorem corner_zero (quad : IndexedQuadrilateral count) : quad.corner 0 = quad.first := by rfl

/-- Corner one is the original second signed vertex. -/
theorem corner_one (quad : IndexedQuadrilateral count) : quad.corner 1 = quad.second := by rfl

/-- Corner two is the original third signed vertex. -/
theorem corner_two (quad : IndexedQuadrilateral count) : quad.corner 2 = quad.third := by rfl

/-- Corner three is the original fourth signed vertex. -/
theorem corner_three (quad : IndexedQuadrilateral count) : quad.corner 3 = quad.fourth := by rfl

/-- The two original triangle occurrences indexed in their retained order. -/
@[expose] def faces (quad : IndexedQuadrilateral count) (index : Fin 2) : Stokes.OrientedTriangle count :=
  if index.val = 0 then quad.firstTriangle else quad.secondTriangle

/-- The first indexed face is the original lower-diagonal triangle. -/
theorem faces_zero (quad : IndexedQuadrilateral count) : quad.faces 0 = quad.firstTriangle := by rfl

/-- The second indexed face is the original upper-diagonal triangle. -/
theorem faces_one (quad : IndexedQuadrilateral count) : quad.faces 1 = quad.secondTriangle := by rfl

/-- Four original source occurrences in bottom, right, top and left order.

The first two belong to the first triangle. The final two belong to the
second triangle, preserving its third-to-first closing orientation.
-/
def boundarySources : List (SourceEdge 2) :=
  [⟨0, 0, 1⟩, ⟨0, 1, 2⟩, ⟨1, 1, 2⟩, ⟨1, 2, 0⟩]

/-- Each retained source is a positive oriented occurrence of its actual triangle. -/
theorem boundarySources_positive (quad : IndexedQuadrilateral count) :
    ∀ source ∈ boundarySources,
      TriangleSourceUniqueness.SourceEdge.Positive source quad.faces := by
  intro source member
  rcases Membership.mem_cons.mp member with same | member
  · subst source
    exact List.mem_cons_self
  · rcases Membership.mem_cons.mp member with same | member
    · subst source
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases Membership.mem_cons.mp member with same | member
      · subst source
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases Membership.mem_cons.mp member with same | member
        · subst source
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact (List.not_mem_nil member).elim

/-- Projecting those SAME source occurrences gives the exact original quadrilateral boundary. -/
theorem boundarySources_project (quad : IndexedQuadrilateral count) :
    boundarySources.map (fun source => source.project quad.faces) = quad.boundary := by
  rfl

/-- Every selected exterior side is an actual original ordered boundary occurrence. -/
theorem boundaryEdge_mem (quad : IndexedQuadrilateral count) :
    ∀ side, quad.boundaryEdge side ∈ quad.boundary := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))))
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Preserve whether an indexed source is an exterior side, shared diagonal, or stationary corner.

The direction flag reverses the SAME original edge. The alternatives are
selected from source face/corner positions, so repeated signed vertex
indices are not collapsed by equality or coordinate lookup.
-/
abbrev EdgeOccurrence (quad : IndexedQuadrilateral count) (source : SourceEdge 2) :=
  (Σ side : Fin 4, {reverse : Bool // source.project quad.faces =
    if reverse then (quad.boundaryEdge side).reverse else quad.boundaryEdge side}) ⊕
  ({reverse : Bool // source.project quad.faces = if reverse then quad.diagonal.reverse else quad.diagonal} ⊕
    {position : Fin 4 // source.project quad.faces = ⟨quad.corner position, quad.corner position⟩})

/-- Classify each literal original source occurrence without comparing vertex labels or coordinates.

All eighteen face/corner cases retain their real direction. Stationary
formal corners and repeated indices remain separate occurrences; no root,
Point, query, row, join or observation is acquired.
-/
def edgeOccurrence (quad : IndexedQuadrilateral count) (source : SourceEdge 2) : quad.EdgeOccurrence source := by
  rcases source with ⟨face, first, last⟩
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)) face
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) first
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) last
      · exact .inr (.inr ⟨0, by rfl⟩)
      · exact .inl ⟨0, false, by rfl⟩
      · exact .inr (.inl ⟨true, by rfl⟩)
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) last
      · exact .inl ⟨0, true, by rfl⟩
      · exact .inr (.inr ⟨1, by rfl⟩)
      · exact .inl ⟨1, false, by rfl⟩
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) last
      · exact .inr (.inl ⟨false, by rfl⟩)
      · exact .inl ⟨1, true, by rfl⟩
      · exact .inr (.inr ⟨2, by rfl⟩)
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) first
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) last
      · exact .inr (.inr ⟨0, by rfl⟩)
      · exact .inr (.inl ⟨true, by rfl⟩)
      · exact .inl ⟨3, true, by rfl⟩
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) last
      · exact .inr (.inl ⟨false, by rfl⟩)
      · exact .inr (.inr ⟨2, by rfl⟩)
      · exact .inl ⟨2, false, by rfl⟩
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) last
      · exact .inl ⟨3, false, by rfl⟩
      · exact .inl ⟨2, true, by rfl⟩
      · exact .inr (.inr ⟨3, by rfl⟩)

/-- Read the original quadrilateral corner of one literal source-face corner. -/
@[expose] def faceCorner : Fin 2 → Fin 3 → Fin 4 :=
  Fin.cases (Fin.cases 0 (Fin.cases 1 (Fin.cases 2 Fin.elim0)))
    (Fin.cases (Fin.cases 0 (Fin.cases 2 (Fin.cases 3 Fin.elim0))) Fin.elim0)

/-- Original source-face corner lookup retains its exact quadrilateral occurrence.

The equation is about bounded indices. Coincident coordinate or root
labels do not identify any of these six original corner occurrences.
-/
theorem faceCorner_eq (quad : IndexedQuadrilateral count) : ∀ face corner,
    quad.corner (faceCorner face corner) = SewnPrimitiveFaces.corner (quad.faces face) corner := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) <;>
      rfl
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible))) <;>
      rfl

end IndexedQuadrilateral

open Purelib.Data.Fin.Cyclic

/-- Embed an original cyclic vertex in the first layer of its doubled vertex bank. -/
@[expose] def outerIndex {count : Nat} (index : Fin count) : Fin (2 * count) :=
  ⟨index.val, by have bounded := index.isLt; omega0⟩

/-- Embed an original cyclic vertex in the second layer of the same doubled bank. -/
@[expose] def innerIndex {count : Nat} (index : Fin count) : Fin (2 * count) :=
  ⟨count + index.val, by have bounded := index.isLt; omega0⟩

/-- Every original vertex of a doubled bank retains its bounded outer or inner layer position.

The first layer keeps its original value. Subtracting the retained count
recovers the second layer's bounded position and exact original index.
-/
theorem vertex_cases {count : Nat} (vertex : Fin (2 * count)) :
    (∃ index : Fin count, outerIndex index = vertex) ∨ (∃ index : Fin count, innerIndex index = vertex) := by
  by_cases outer : vertex.val < count
  · exact Or.inl ⟨⟨vertex.val, outer⟩, Fin.ext rfl⟩
  · have bounded : vertex.val - count < count := by
      have upper := vertex.isLt
      omega0
    refine Or.inr ⟨⟨vertex.val - count, bounded⟩, ?_⟩
    apply Fin.ext
    change count + (vertex.val - count) = vertex.val
    omega0

/-- The positively oriented two-layer quadrilateral on an original clockwise cyclic edge.

The outer side reverses the original edge. The inner side follows its
original source-to-successor order, retaining both bounded vertex labels.
-/
@[expose] def cyclicQuadrilateral {count : Nat} (positive : 0 < count) (index : Fin count) :
    IndexedQuadrilateral (2 * count) :=
  let next := Successor.cyclicSuccessor positive index
  ⟨outerIndex next, outerIndex index, innerIndex index, innerIndex next⟩

/-- The original cyclic edge position underlying a bounded face in the doubled face bank. -/
@[expose] def edgeIndex {count : Nat} (index : Fin (2 * count)) : Fin count :=
  ⟨index.val / 2, by have bounded := index.isLt; omega0⟩

/-- The first or second triangle position inside its original cyclic quadrilateral. -/
@[expose] def sideIndex {count : Nat} (index : Fin (2 * count)) : Fin 2 :=
  ⟨index.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Select one of the two retained triangles on every original cyclic edge. -/
@[expose] def cyclicFace {count : Nat} (positive : 0 < count) (index : Fin (2 * count)) :
    Stokes.OrientedTriangle (2 * count) :=
  (cyclicQuadrilateral positive (edgeIndex index)).face (sideIndex index)

open Purelib.Data.Fin.Product
open Purelib.Data.List

/-- The original finite-pair encoding preserves the cyclic edge position of a face. -/
theorem edgeIndex_encode {count : Nat} (edge : Fin count) (side : Fin 2) :
    edgeIndex (Code.encode edge side) = edge := by
  apply Fin.ext
  exact congrArg Fin.val (Code.first_encode (by decide) edge side)

/-- The same finite-pair encoding preserves the original first-or-second face position. -/
theorem sideIndex_encode {count : Nat} (edge : Fin count) (side : Fin 2) :
    sideIndex (Code.encode edge side) = side := by
  apply Fin.ext
  exact congrArg Fin.val (Code.second_encode (by decide) edge side)

/-- Encoding an original edge and triangle position preserves that same cyclic face. -/
theorem cyclicFace_encode {count : Nat} (positive : 0 < count) (edge : Fin count) (side : Fin 2) :
    cyclicFace positive (Code.encode edge side) = (cyclicQuadrilateral positive edge).face side := by
  unfold cyclicFace
  rewrite [edgeIndex_encode, sideIndex_encode]
  rfl

/-- The first actual face-side occurrence of every diagonal and radial seam in original edge-index order.

The even position selects the first triangle's diagonal side. The odd
position selects its radial side at the same original outer vertex. This
structural enumeration does not change the mesh's cancellation schedule.
-/
@[expose] def cyclicSeamFirst {count : Nat} (seam : Fin (2 * count)) : Fin (2 * count) × Fin 3 :=
  if (sideIndex seam).val = 0 then (Code.encode (edgeIndex seam) (0 : Fin 2), 2)
  else (Code.encode (edgeIndex seam) (0 : Fin 2), 1)

/-- The opposite retained face-side occurrence of the same diagonal or radial seam.

A diagonal uses the same edge's second triangle. A radial seam uses the
previous original edge's second triangle, retaining the cyclic wrap.
-/
@[expose] def cyclicSeamSecond {count : Nat} (positive : 0 < count) (seam : Fin (2 * count)) :
    Fin (2 * count) × Fin 3 :=
  if (sideIndex seam).val = 0 then (Code.encode (edgeIndex seam) (1 : Fin 2), 0)
  else (Code.encode (Predecessor.cyclicPredecessor positive (edgeIndex seam)) (1 : Fin 2), 2)

/-- Every original diagonal and radial seam pairs exactly opposite actual triangle-side readings.

The predecessor-successor identity identifies the original shared radial
vertex, including the final-to-first join. Diagonals retain their same
original quadrilateral and its two original triangle positions.
-/
theorem cyclicSeam_opposite {count : Nat} (positive : 0 < count) (seam : Fin (2 * count)) :
    (cyclicFace positive (cyclicSeamSecond positive seam).1).edge (cyclicSeamSecond positive seam).2 =
      ((cyclicFace positive (cyclicSeamFirst seam).1).edge (cyclicSeamFirst seam).2).reverse := by
  by_cases diagonal : (sideIndex seam).val = 0
  · simp only [-eq_self, -iff_self, cyclicSeamFirst, cyclicSeamSecond, ite_eq_left diagonal, cyclicFace_encode]
    rfl
  · simp only [-eq_self, -iff_self, cyclicSeamFirst, cyclicSeamSecond, ite_eq_right diagonal, cyclicFace_encode]
    change (⟨innerIndex (Successor.cyclicSuccessor positive
        (Predecessor.cyclicPredecessor positive (edgeIndex seam))),
      outerIndex (Successor.cyclicSuccessor positive
        (Predecessor.cyclicPredecessor positive (edgeIndex seam)))⟩ : OrientedEdge (2 * count)) =
      ⟨innerIndex (edgeIndex seam), outerIndex (edgeIndex seam)⟩
    rewrite [Successor.successor_predecessor]
    rfl

private theorem outerIndex_inj {count : Nat} {a b : Fin count} (h : outerIndex a = outerIndex b) : a = b := by
  have hv := congrArg Fin.val h
  exact Fin.ext hv

private theorem innerIndex_inj {count : Nat} {a b : Fin count} (h : innerIndex a = innerIndex b) : a = b := by
  have hv := congrArg Fin.val h
  change count + a.val = count + b.val at hv
  exact Fin.ext (by omega0)

private theorem outerIndex_ne_innerIndex {count : Nat} (a b : Fin count) : outerIndex a ≠ innerIndex b := by
  intro h
  have hv := congrArg Fin.val h
  change a.val = count + b.val at hv
  have ha := a.isLt
  omega0

private theorem cyclicSuccessor_ne_self {count : Nat} (positive : 0 < count) (large : 2 ≤ count) (e : Fin count) :
    Successor.cyclicSuccessor positive e ≠ e := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [Successor.cyclicSuccessor] at hv
  by_cases hlt : e.val + 1 < count
  · rw [dite_eq_left hlt] at hv; dsimp only at hv; omega0
  · rw [dite_eq_right hlt] at hv; dsimp only at hv; have he := e.isLt; omega0

private theorem cyclicSuccessor_inj {count : Nat} (positive : 0 < count) {a b : Fin count}
    (h : Successor.cyclicSuccessor positive a = Successor.cyclicSuccessor positive b) : a = b := by
  have hv := congrArg Fin.val h
  dsimp only [Successor.cyclicSuccessor] at hv
  have ha := a.isLt; have hb := b.isLt
  by_cases hla : a.val + 1 < count <;> by_cases hlb : b.val + 1 < count
  · rw [dite_eq_left hla, dite_eq_left hlb] at hv; dsimp only at hv; exact Fin.ext (by omega0)
  · rw [dite_eq_left hla, dite_eq_right hlb] at hv; dsimp only at hv; exact Fin.ext (by omega0)
  · rw [dite_eq_right hla, dite_eq_left hlb] at hv; dsimp only at hv; exact Fin.ext (by omega0)
  · rw [dite_eq_right hla, dite_eq_right hlb] at hv; dsimp only at hv; exact Fin.ext (by omega0)

private theorem cyclicSuccessor_two_ne_self {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (a b : Fin count) (h1 : Successor.cyclicSuccessor positive a = b)
    (h2 : Successor.cyclicSuccessor positive b = a) : False := by
  have hv1 := congrArg Fin.val h1
  have hv2 := congrArg Fin.val h2
  dsimp only [Successor.cyclicSuccessor] at hv1 hv2
  have ha := a.isLt; have hb := b.isLt
  by_cases hla : a.val + 1 < count <;> by_cases hlb : b.val + 1 < count
  · rw [dite_eq_left hla] at hv1; rw [dite_eq_left hlb] at hv2; dsimp only at hv1 hv2; omega0
  · rw [dite_eq_left hla] at hv1; rw [dite_eq_right hlb] at hv2; dsimp only at hv1 hv2; omega0
  · rw [dite_eq_right hla] at hv1; rw [dite_eq_left hlb] at hv2; dsimp only at hv1 hv2; omega0
  · rw [dite_eq_right hla] at hv1; rw [dite_eq_right hlb] at hv2; dsimp only at hv1 hv2; omega0

private theorem face_eq_of_edge_side {count : Nat} {a b : Fin (2 * count)}
    (he : edgeIndex a = edgeIndex b) (hs : sideIndex a = sideIndex b) : a = b := by
  have h1 := congrArg Fin.val he
  have h2 := congrArg Fin.val hs
  change a.val / 2 = b.val / 2 at h1
  change a.val % 2 = b.val % 2 at h2
  exact Fin.ext (by omega0)

private theorem fin2_eq_or (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  cases v with
  | zero => exact .inl rfl
  | succ v =>
      cases v with
      | zero => exact .inr rfl
      | succ v => omega0

private theorem fin3_eq_or (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v, hv⟩
  cases v with
  | zero => exact .inl rfl
  | succ v =>
      cases v with
      | zero => exact .inr (.inl rfl)
      | succ v =>
          cases v with
          | zero => exact .inr (.inr rfl)
          | succ v => omega0

private theorem cyclicFace_edge_cases {count : Nat} (positive : 0 < count)
    (face : Fin (2 * count)) (side : Fin 3) :
    let e := edgeIndex face
    let n := Successor.cyclicSuccessor positive e
    let edge := (cyclicFace positive face).edge side
    (sideIndex face = 0 ∧ side = 0 ∧ edge = ⟨outerIndex n, outerIndex e⟩) ∨
    (sideIndex face = 0 ∧ side = 1 ∧ edge = ⟨outerIndex e, innerIndex e⟩) ∨
    (sideIndex face = 0 ∧ side = 2 ∧ edge = ⟨innerIndex e, outerIndex n⟩) ∨
    (sideIndex face = 1 ∧ side = 0 ∧ edge = ⟨outerIndex n, innerIndex e⟩) ∨
    (sideIndex face = 1 ∧ side = 1 ∧ edge = ⟨innerIndex e, innerIndex n⟩) ∨
    (sideIndex face = 1 ∧ side = 2 ∧ edge = ⟨innerIndex n, outerIndex n⟩) := by
  dsimp only
  unfold cyclicFace
  rcases fin2_eq_or (sideIndex face) with hs | hs <;>
  rcases fin3_eq_or side with hp | hp | hp <;>
  rw [hs, hp]
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))))

private theorem orientedEdge_inj {count : Nat} {a b c d : Fin count}
    (h : (⟨a, b⟩ : OrientedEdge count) = ⟨c, d⟩) : a = c ∧ b = d :=
  ⟨congrArg OrientedEdge.start h, congrArg OrientedEdge.finish h⟩

/-- Original face-side readings in a cyclic two-layer mesh identify both retained positions.

At least two vertices distinguish each diagonal from its radial neighbor.
The layer labels and cyclic successor separate all six directed edge
occurrences of each original quadrilateral.
-/
theorem cyclicFace_edge_injective {count : Nat} (positive : 0 < count) (large : 2 ≤ count)
    (first : Fin (2 * count)) (firstSide : Fin 3) (last : Fin (2 * count)) (lastSide : Fin 3)
    (same : (cyclicFace positive first).edge firstSide = (cyclicFace positive last).edge lastSide) :
    first = last ∧ firstSide = lastSide := by
  rcases cyclicFace_edge_cases positive first firstSide with
    ⟨hs1, hside1, he1⟩ | ⟨hs1, hside1, he1⟩ | ⟨hs1, hside1, he1⟩ |
    ⟨hs1, hside1, he1⟩ | ⟨hs1, hside1, he1⟩ | ⟨hs1, hside1, he1⟩ <;>
  rcases cyclicFace_edge_cases positive last lastSide with
    ⟨hs2, hside2, he2⟩ | ⟨hs2, hside2, he2⟩ | ⟨hs2, hside2, he2⟩ |
    ⟨hs2, hside2, he2⟩ | ⟨hs2, hside2, he2⟩ | ⟨hs2, hside2, he2⟩ <;>
  (have hEq := he1.symm.trans (same.trans he2)
   obtain ⟨hStart, hFinish⟩ := orientedEdge_inj hEq)
  all_goals first
    | exact False.elim (outerIndex_ne_innerIndex _ _ hStart)
    | exact False.elim (outerIndex_ne_innerIndex _ _ hStart.symm)
    | exact False.elim (outerIndex_ne_innerIndex _ _ hFinish)
    | exact False.elim (outerIndex_ne_innerIndex _ _ hFinish.symm)
    | exact ⟨face_eq_of_edge_side (outerIndex_inj hFinish) (hs1.trans hs2.symm), hside1.trans hside2.symm⟩
    | exact ⟨face_eq_of_edge_side (outerIndex_inj hStart) (hs1.trans hs2.symm), hside1.trans hside2.symm⟩
    | exact ⟨face_eq_of_edge_side (innerIndex_inj hStart) (hs1.trans hs2.symm), hside1.trans hside2.symm⟩
    | exact ⟨face_eq_of_edge_side (innerIndex_inj hFinish) (hs1.trans hs2.symm), hside1.trans hside2.symm⟩
    | exact ⟨face_eq_of_edge_side (cyclicSuccessor_inj positive (outerIndex_inj hFinish)) (hs1.trans hs2.symm),
        hside1.trans hside2.symm⟩
    | (have h1 := outerIndex_inj hStart; have h2 := innerIndex_inj hFinish
       rw [h2] at h1; exact False.elim (cyclicSuccessor_ne_self positive large _ h1))
    | (have h1 := outerIndex_inj hStart; have h2 := innerIndex_inj hFinish
       rw [← h2] at h1; exact False.elim (cyclicSuccessor_ne_self positive large _ h1.symm))
    | (have h1 := innerIndex_inj hStart; have h2 := outerIndex_inj hFinish
       rw [h1] at h2; exact False.elim (cyclicSuccessor_ne_self positive large _ h2))
    | (have h1 := innerIndex_inj hStart; have h2 := outerIndex_inj hFinish
       rw [← h1] at h2; exact False.elim (cyclicSuccessor_ne_self positive large _ h2.symm))

/-- Every retained cyclic face-side occurrence has distinct original bounded endpoints. -/
theorem cyclicFace_edge_nonloop {count : Nat} (positive : 0 < count) (large : 2 ≤ count)
    (face : Fin (2 * count)) (side : Fin 3) :
    ((cyclicFace positive face).edge side).start ≠ ((cyclicFace positive face).edge side).finish := by
  intro same
  rcases cyclicFace_edge_cases positive face side with
    ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ <;>
  rw [he] at same
  · exact cyclicSuccessor_ne_self positive large _ (outerIndex_inj same)
  · exact outerIndex_ne_innerIndex _ _ same
  · exact outerIndex_ne_innerIndex _ _ same.symm
  · exact outerIndex_ne_innerIndex _ _ same
  · exact cyclicSuccessor_ne_self positive large _ (innerIndex_inj same).symm
  · exact outerIndex_ne_innerIndex _ _ same.symm

/-- The complete original cyclic two-layer edge spine has no repeated directed occurrence. -/
theorem cyclicFace_edges_nodup {count : Nat} (positive : 0 < count) (large : 2 ≤ count) :
    (triangleEdgeOccurrences (cyclicFace positive)).Nodup :=
  triangleEdgeOccurrences_nodup _ (cyclicFace_edge_injective positive large)

/-- A cyclic face-side has an opposite original occurrence exactly when it is diagonal or radial.

Three original vertices exclude two-edge cyclic reversals on either
boundary layer. Every other side retains its explicit original opposite
face and bounded side position, including the radial cyclic join.
-/
theorem cyclicFace_reverse_mem_iff {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (face : Fin (2 * count)) (side : Fin 3) :
    ((cyclicFace positive face).edge side).reverse ∈ triangleEdgeOccurrences (cyclicFace positive) ↔
      ¬ ((sideIndex face).val = 0 ∧ side.val = 0 ∨ (sideIndex face).val = 1 ∧ side.val = 1) := by
  constructor
  · intro member
    rcases (triangleEdgeOccurrences_mem_iff _ _).mp member with ⟨last, lastSide, same⟩
    rintro (⟨kind, position⟩ | ⟨kind, position⟩)
    · have hFace : (cyclicFace positive face).edge side =
          ⟨outerIndex (Successor.cyclicSuccessor positive (edgeIndex face)), outerIndex (edgeIndex face)⟩ := by
        have hk : sideIndex face = 0 := Fin.ext kind
        have hp : side = 0 := Fin.ext position
        unfold cyclicFace; rw [hk, hp]; rfl
      rw [hFace] at same
      rcases cyclicFace_edge_cases positive last lastSide with
        ⟨_, _, he2⟩ | ⟨_, _, he2⟩ | ⟨_, _, he2⟩ | ⟨_, _, he2⟩ | ⟨_, _, he2⟩ | ⟨_, _, he2⟩ <;>
      (have hEq := same.symm.trans he2; obtain ⟨hStart, hFinish⟩ := orientedEdge_inj hEq)
      · exact cyclicSuccessor_two_ne_self positive large (edgeIndex face) (edgeIndex last)
          (outerIndex_inj hFinish) (outerIndex_inj hStart).symm
      · exact outerIndex_ne_innerIndex _ _ hFinish
      · exact outerIndex_ne_innerIndex _ _ hStart
      · exact outerIndex_ne_innerIndex _ _ hFinish
      · exact outerIndex_ne_innerIndex _ _ hStart
      · exact outerIndex_ne_innerIndex _ _ hStart
    · have hFace : (cyclicFace positive face).edge side =
          ⟨innerIndex (edgeIndex face), innerIndex (Successor.cyclicSuccessor positive (edgeIndex face))⟩ := by
        have hk : sideIndex face = 1 := Fin.ext kind
        have hp : side = 1 := Fin.ext position
        unfold cyclicFace; rw [hk, hp]; rfl
      rw [hFace] at same
      rcases cyclicFace_edge_cases positive last lastSide with
        ⟨_, _, he2⟩ | ⟨_, _, he2⟩ | ⟨_, _, he2⟩ | ⟨_, _, he2⟩ | ⟨_, _, he2⟩ | ⟨_, _, he2⟩ <;>
      (have hEq := same.symm.trans he2; obtain ⟨hStart, hFinish⟩ := orientedEdge_inj hEq)
      · exact outerIndex_ne_innerIndex _ _ hStart.symm
      · exact outerIndex_ne_innerIndex _ _ hStart.symm
      · exact outerIndex_ne_innerIndex _ _ hFinish.symm
      · exact outerIndex_ne_innerIndex _ _ hStart.symm
      · exact cyclicSuccessor_two_ne_self positive large (edgeIndex face) (edgeIndex last)
          (innerIndex_inj hStart) (innerIndex_inj hFinish).symm
      · exact outerIndex_ne_innerIndex _ _ hFinish.symm
  · intro internal
    by_cases first : (sideIndex face).val = 0
    · have kind : sideIndex face = 0 := Fin.ext first
      by_cases zero : side.val = 0
      · exact (internal (.inl ⟨first, zero⟩)).elim
      by_cases one : side.val = 1
      · have position : side = 1 := Fin.ext one
        refine (triangleEdgeOccurrences_mem_iff _ _).mpr
          ⟨Code.encode (Predecessor.cyclicPredecessor positive (edgeIndex face)) (1 : Fin 2), 2, ?_⟩
        rewrite [cyclicFace_encode]
        unfold cyclicFace
        rewrite [kind, position]
        change (⟨innerIndex (Successor.cyclicSuccessor positive
            (Predecessor.cyclicPredecessor positive (edgeIndex face))),
          outerIndex (Successor.cyclicSuccessor positive
            (Predecessor.cyclicPredecessor positive (edgeIndex face)))⟩ : OrientedEdge (2 * count)) =
          ⟨innerIndex (edgeIndex face), outerIndex (edgeIndex face)⟩
        rewrite [Successor.successor_predecessor]
        rfl
      · have position : side = 2 := Fin.ext (by have bound := side.isLt; omega0)
        refine (triangleEdgeOccurrences_mem_iff _ _).mpr ⟨Code.encode (edgeIndex face) (1 : Fin 2), 0, ?_⟩
        rewrite [cyclicFace_encode]
        unfold cyclicFace
        rewrite [kind, position]
        rfl
    · have kind : sideIndex face = 1 := Fin.ext (by have bound := (sideIndex face).isLt; omega0)
      by_cases one : side.val = 1
      · exact (internal (.inr ⟨congrArg Fin.val kind, one⟩)).elim
      by_cases zero : side.val = 0
      · have position : side = 0 := Fin.ext zero
        refine (triangleEdgeOccurrences_mem_iff _ _).mpr ⟨Code.encode (edgeIndex face) (0 : Fin 2), 2, ?_⟩
        rewrite [cyclicFace_encode]
        unfold cyclicFace
        rewrite [kind, position]
        rfl
      · have position : side = 2 := Fin.ext (by have bound := side.isLt; omega0)
        refine (triangleEdgeOccurrences_mem_iff _ _).mpr
          ⟨Code.encode (Successor.cyclicSuccessor positive (edgeIndex face)) (0 : Fin 2), 1, ?_⟩
        rewrite [cyclicFace_encode]
        unfold cyclicFace
        rewrite [kind, position]
        rfl

/-- A side of the same reduced cyclic mesh survives exactly on its original outer or inner boundary layer.

The actual retained face table and incidence remain fixed. Original
bounded positions zero-zero and one-one are respectively the reversed
outer side and the forward inner side; all diagonal and radial pairs are
absent from the boundary, regardless of their cancellation order.
-/
theorem cyclicFace_boundary_iff {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (face : Fin (2 * count)) (side : Fin 3) :
    (mesh.faces face).edge side ∈ mesh.boundary ↔
      ((sideIndex face).val = 0 ∧ side.val = 0 ∨ (sideIndex face).val = 1 ∧ side.val = 1) := by
  have original : triangleEdgeOccurrences mesh.faces = triangleEdgeOccurrences (cyclicFace positive) :=
    triangleEdgeOccurrences_congr faceTable
  have enough : 2 ≤ count := Nat.le_trans (by decide) large
  have unique : (triangleEdgeOccurrences mesh.faces).Nodup :=
    original.symm ▸ cyclicFace_edges_nodup positive enough
  have nonloop : ∀ edge ∈ triangleEdgeOccurrences mesh.faces, edge.start ≠ edge.finish := by
    intro edge member
    rcases (triangleEdgeOccurrences_mem_iff _ _).mp (original ▸ member) with ⟨index, position, same⟩
    cases same
    exact cyclicFace_edge_nonloop positive enough index position
  have criterion := mesh.boundary_mem_iff unique nonloop reduced ((mesh.faces face).edge side)
  rewrite [original, faceTable face] at criterion
  rewrite [faceTable face]
  constructor
  · intro retained
    have absent := (criterion.mp retained).2
    by_cases boundary : (sideIndex face).val = 0 ∧ side.val = 0 ∨ (sideIndex face).val = 1 ∧ side.val = 1
    · exact boundary
    · exact (absent ((cyclicFace_reverse_mem_iff positive large face side).mpr boundary)).elim
  · intro boundary
    apply criterion.mpr
    refine ⟨(triangleEdgeOccurrences_mem_iff _ _).mpr ⟨face, side, rfl⟩, ?_⟩
    intro opposite
    exact ((cyclicFace_reverse_mem_iff positive large face side).mp opposite) boundary

/-- The same reduced cyclic mesh boundary consists exactly of its original outer and inner side families.

Each returned bounded index belongs to the original cyclic vertex bank.
The two alternatives read the retained mesh's original zero-zero outer
side or one-one inner side; no boundary ordering or pairing schedule is
replaced by this characterization.
-/
theorem cyclic_boundary_mem_iff {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (edge : OrientedEdge (2 * count)) : edge ∈ mesh.boundary ↔
      ∃ index : Fin count, edge = (mesh.faces (Code.encode index (0 : Fin 2))).edge 0 ∨
        edge = (mesh.faces (Code.encode index (1 : Fin 2))).edge 1 := by
  constructor
  · intro retained
    have original := (mesh.incidence.mem_iff edge).mpr (Membership.mem_append.mpr (.inl retained))
    rcases (triangleEdgeOccurrences_mem_iff _ _).mp original with ⟨face, side, same⟩
    have boundary := (cyclicFace_boundary_iff positive large mesh faceTable reduced face side).mp
      (same.symm ▸ retained)
    have code : Code.encode (edgeIndex face) (sideIndex face) = face := Code.encode_decode (by decide) face
    rcases boundary with ⟨kind, position⟩ | ⟨kind, position⟩
    · have kindEq : sideIndex face = 0 := Fin.ext kind
      have sideEq : side = 0 := Fin.ext position
      have faceEq : face = Code.encode (edgeIndex face) (0 : Fin 2) :=
        code.symm.trans (congrArg (Code.encode (edgeIndex face)) kindEq)
      refine ⟨edgeIndex face, .inl ?_⟩
      have reading := same.symm
      rewrite [faceEq, sideEq] at reading
      exact reading
    · have kindEq : sideIndex face = 1 := Fin.ext kind
      have sideEq : side = 1 := Fin.ext position
      have faceEq : face = Code.encode (edgeIndex face) (1 : Fin 2) :=
        code.symm.trans (congrArg (Code.encode (edgeIndex face)) kindEq)
      refine ⟨edgeIndex face, .inr ?_⟩
      have reading := same.symm
      rewrite [faceEq, sideEq] at reading
      exact reading
  · rintro ⟨index, outer | inner⟩
    · have retained := (cyclicFace_boundary_iff positive large mesh faceTable reduced
        (Code.encode index (0 : Fin 2)) 0).mpr (.inl ⟨congrArg Fin.val (sideIndex_encode index 0), rfl⟩)
      exact outer.symm ▸ retained
    · have retained := (cyclicFace_boundary_iff positive large mesh faceTable reduced
        (Code.encode index (1 : Fin 2)) 1).mpr (.inr ⟨congrArg Fin.val (sideIndex_encode index 1), rfl⟩)
      exact inner.symm ▸ retained

/-- The same actual boundary reorders to its original outer reversed word followed by its inner forward word.

Both words retain their original bounded cyclic positions and actual mesh
sides. Distinct face-side readings preserve their complete multiplicities;
the certificate changes no retained boundary data or cancellation order.
-/
theorem cyclic_boundary_reordering {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse)) :
    EdgeReordering mesh.boundary
      ((List.ofFn fun index : Fin count => (mesh.faces (Code.encode index (0 : Fin 2))).edge 0).reverse ++
        List.ofFn fun index : Fin count => (mesh.faces (Code.encode index (1 : Fin 2))).edge 1) := by
  let outer := fun index : Fin count => (mesh.faces (Code.encode index (0 : Fin 2))).edge 0
  let inner := fun index : Fin count => (mesh.faces (Code.encode index (1 : Fin 2))).edge 1
  have enough : 2 ≤ count := Nat.le_trans (by decide) large
  have sameSides (first last : Fin (2 * count)) (firstSide lastSide : Fin 3)
      (same : (mesh.faces first).edge firstSide = (mesh.faces last).edge lastSide) :
      first = last ∧ firstSide = lastSide :=
    cyclicFace_edge_injective positive enough first firstSide last lastSide
      ((congrArg (fun triangle => triangle.edge firstSide) (faceTable first)).symm.trans
        (same.trans (congrArg (fun triangle => triangle.edge lastSide) (faceTable last))))
  have outerUnique : Function.Injective outer := by
    intro first last same
    have positions := sameSides (Code.encode first (0 : Fin 2)) (Code.encode last (0 : Fin 2)) 0 0 same
    have original := congrArg edgeIndex positions.1
    rewrite [edgeIndex_encode, edgeIndex_encode] at original
    exact original
  have innerUnique : Function.Injective inner := by
    intro first last same
    have positions := sameSides (Code.encode first (1 : Fin 2)) (Code.encode last (1 : Fin 2)) 1 1 same
    have original := congrArg edgeIndex positions.1
    rewrite [edgeIndex_encode, edgeIndex_encode] at original
    exact original
  have orderedUnique : ((List.ofFn outer).reverse ++ List.ofFn inner).Nodup := by
    apply Nodup.nodup_append (Nodup.reverse (OfFn.Nodup.nodup_ofFn_of_injective outerUnique))
      (OfFn.Nodup.nodup_ofFn_of_injective innerUnique)
    intro first firstMember last lastMember same
    rcases OfFn.Basic.mem_ofFn.mp ((Reverse.mem_reverse _).mp firstMember) with ⟨firstIndex, firstEq⟩
    rcases OfFn.Basic.mem_ofFn.mp lastMember with ⟨lastIndex, lastEq⟩
    have positions := sameSides (Code.encode firstIndex (0 : Fin 2)) (Code.encode lastIndex (1 : Fin 2)) 0 1
      (firstEq.trans (same.trans lastEq.symm))
    exact Nat.noConfusion (congrArg Fin.val positions.2)
  have original : triangleEdgeOccurrences mesh.faces = triangleEdgeOccurrences (cyclicFace positive) :=
    triangleEdgeOccurrences_congr faceTable
  have actualUnique : mesh.boundary.Nodup :=
    (Permutation.nodup_append_parts (mesh.incidence.nodup
      (original.symm ▸ cyclicFace_edges_nodup positive enough))).1
  apply EdgeReordering.ofPerm
  apply Permutation.of_nodup_mem_iff actualUnique orderedUnique
  intro edge
  constructor
  · intro member
    rcases (cyclic_boundary_mem_iff positive large mesh faceTable reduced edge).mp member with
      ⟨index, outerEq | innerEq⟩
    · exact Membership.mem_append.mpr (.inl ((Reverse.mem_reverse _).mpr
        (OfFn.Basic.mem_ofFn.mpr ⟨index, outerEq.symm⟩)))
    · exact Membership.mem_append.mpr (.inr (OfFn.Basic.mem_ofFn.mpr ⟨index, innerEq.symm⟩))
  · intro member
    apply (cyclic_boundary_mem_iff positive large mesh faceTable reduced edge).mpr
    rcases Membership.mem_append.mp member with outerMember | innerMember
    · rcases OfFn.Basic.mem_ofFn.mp ((Reverse.mem_reverse _).mp outerMember) with ⟨index, same⟩
      exact ⟨index, .inl same.symm⟩
    · rcases OfFn.Basic.mem_ofFn.mp innerMember with ⟨index, same⟩
      exact ⟨index, .inr same.symm⟩

/-- The same actual cyclic boundary retains exactly two occurrences per original bounded vertex. -/
theorem cyclic_boundary_length {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse)) :
    mesh.boundary.length = 2 * count := by
  have ordered := (cyclic_boundary_reordering positive large mesh faceTable reduced).length_eq
  rewrite [Append.length_append, Reverse.length_reverse, OfFn.Basic.length_ofFn, OfFn.Basic.length_ofFn] at ordered
  omega0

/-- The actual retained cancellation has exactly two internal pairs per original bounded cyclic vertex.

The original triangle spine has six occurrences per vertex, and its two
boundary words retain two. Exact incidence therefore accounts for four
internal occurrences and two retained pair representatives per vertex.
-/
theorem cyclic_internalEdges_length {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse)) :
    mesh.internalEdges.length = 2 * count := by
  have incidence := mesh.incidence.length_eq
  rewrite [triangleEdgeOccurrences_length, Append.length_append, pairedEdgeOccurrences_length] at incidence
  have boundary := cyclic_boundary_length positive large mesh faceTable reduced
  omega0

/-- The actual zero-zero side retains its two original outer vertices with reversed orientation. -/
theorem cyclic_outer_edge {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) (index : Fin count) :
    (mesh.faces (Code.encode index (0 : Fin 2))).edge 0 =
      ⟨outerIndex (Successor.cyclicSuccessor positive index), outerIndex index⟩ := by
  rewrite [faceTable _, cyclicFace_encode]
  rfl

/-- The actual one-one side retains its two original inner vertices in forward cyclic order. -/
theorem cyclic_inner_edge {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) (index : Fin count) :
    (mesh.faces (Code.encode index (1 : Fin 2))).edge 1 =
      ⟨innerIndex index, innerIndex (Successor.cyclicSuccessor positive index)⟩ := by
  rewrite [faceTable _, cyclicFace_encode]
  rfl

/-- The original outer side word in reverse index order closes at its same zero-index outer vertex.

The actual retained face-side readings supply every consecutive join.
Exchanging endpoint maps before reversing the word preserves each original
edge value, including its final-to-first join.
-/
theorem cyclic_outer_closed {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      (List.ofFn fun index : Fin count => (mesh.faces (Code.encode index (0 : Fin 2))).edge 0).reverse
      (outerIndex ⟨0, positive⟩) (outerIndex ⟨0, positive⟩) := by
  let edges := fun index : Fin count => (mesh.faces (Code.encode index (0 : Fin 2))).edge 0
  have continuous (index : Fin count) : (edges index).start =
      (edges (Successor.cyclicSuccessor positive index)).finish := by
    dsimp only [edges]
    rewrite [cyclic_outer_edge positive mesh faceTable, cyclic_outer_edge positive mesh faceTable]
    rfl
  have path := PathEndpoints.ofFn_cyclic (edgeStart := OrientedEdge.finish)
    (edgeFinish := OrientedEdge.start) positive edges continuous
  have anchor : (edges ⟨0, positive⟩).finish = outerIndex ⟨0, positive⟩ := by
    dsimp only [edges]
    rewrite [cyclic_outer_edge positive mesh faceTable]
    rfl
  exact (path.reverseOrder.castStart anchor).castFinish anchor

/-- The original forward inner side word closes at its same zero-index inner vertex. -/
theorem cyclic_inner_closed {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      (List.ofFn fun index : Fin count => (mesh.faces (Code.encode index (1 : Fin 2))).edge 1)
      (innerIndex ⟨0, positive⟩) (innerIndex ⟨0, positive⟩) := by
  let edges := fun index : Fin count => (mesh.faces (Code.encode index (1 : Fin 2))).edge 1
  have continuous (index : Fin count) : (edges index).finish =
      (edges (Successor.cyclicSuccessor positive index)).start := by
    dsimp only [edges]
    rewrite [cyclic_inner_edge positive mesh faceTable, cyclic_inner_edge positive mesh faceTable]
    rfl
  have path := PathEndpoints.ofFn_cyclic positive edges continuous
  have anchor : (edges ⟨0, positive⟩).start = innerIndex ⟨0, positive⟩ := by
    dsimp only [edges]
    rewrite [cyclic_inner_edge positive mesh faceTable]
    rfl
  exact (path.castStart anchor).castFinish anchor

/-- Both original boundary words have distinct source vertices, within each word and between the two layers.

The outer sources are the original successor vertices in reverse order.
The inner sources retain their original index order. Successor cancellation
proves uniqueness within the outer layer, and the doubled labels separate
all sources across the two layers.
-/
theorem cyclic_boundary_sources_unique {count : Nat} (positive : 0 < count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face) :
    (((List.ofFn fun index : Fin count => (mesh.faces (Code.encode index (0 : Fin 2))).edge 0).reverse ++
      List.ofFn fun index : Fin count => (mesh.faces (Code.encode index (1 : Fin 2))).edge 1).map
        OrientedEdge.start).Nodup := by
  have outerSources :
      ((List.ofFn fun index : Fin count => (mesh.faces (Code.encode index (0 : Fin 2))).edge 0).reverse.map
        OrientedEdge.start) =
        (List.ofFn fun index : Fin count => outerIndex (Successor.cyclicSuccessor positive index)).reverse := by
    rewrite [Reverse.map_reverse, OfFn.Basic.map_ofFn]
    exact congrArg List.reverse (OfFn.Basic.ofFn_congr fun index =>
      congrArg OrientedEdge.start (cyclic_outer_edge positive mesh faceTable index))
  have innerSources :
      (List.ofFn fun index : Fin count => (mesh.faces (Code.encode index (1 : Fin 2))).edge 1).map
        OrientedEdge.start = List.ofFn (fun index : Fin count => innerIndex index) := by
    rewrite [OfFn.Basic.map_ofFn]
    exact OfFn.Basic.ofFn_congr fun index =>
      congrArg OrientedEdge.start (cyclic_inner_edge positive mesh faceTable index)
  have outerUnique : Function.Injective (fun index : Fin count => outerIndex
      (Successor.cyclicSuccessor positive index)) := by
    intro first last same
    have values := congrArg Fin.val same
    have next : Successor.cyclicSuccessor positive first = Successor.cyclicSuccessor positive last :=
      Fin.ext values
    have original := congrArg (Predecessor.cyclicPredecessor positive) next
    rewrite [Successor.predecessor_successor, Successor.predecessor_successor] at original
    exact original
  have innerUnique : Function.Injective (innerIndex (count := count)) := by
    intro first last same
    have values := congrArg Fin.val same
    exact Fin.ext (Nat.add_left_cancel values)
  rewrite [Map.map_append, outerSources, innerSources]
  apply Nodup.nodup_append (Nodup.reverse (OfFn.Nodup.nodup_ofFn_of_injective outerUnique))
    (OfFn.Nodup.nodup_ofFn_of_injective innerUnique)
  intro first firstMember last lastMember same
  rcases OfFn.Basic.mem_ofFn.mp ((Reverse.mem_reverse _).mp firstMember) with ⟨firstIndex, firstEq⟩
  rcases OfFn.Basic.mem_ofFn.mp lastMember with ⟨lastIndex, lastEq⟩
  have values := congrArg Fin.val (firstEq.trans (same.trans lastEq.symm))
  have bound := (Successor.cyclicSuccessor positive firstIndex).isLt
  change (Successor.cyclicSuccessor positive firstIndex).val = count + lastIndex.val at values
  omega0

/-- An exact view of the original cycle owner retaining the same two ordered cyclic boundary words. -/
abbrev CyclicBoundary {count : Nat} (mesh : Triangulation (2 * count) (2 * count)) : Type :=
  {boundary : BoundaryCycleDecomposition (triangleEdgeOccurrences mesh.faces) //
    boundary.cycles =
      [(List.ofFn fun index : Fin count => (mesh.faces (Code.encode index (0 : Fin 2))).edge 0).reverse,
        List.ofFn fun index : Fin count => (mesh.faces (Code.encode index (1 : Fin 2))).edge 1]}

/-- Materialize both original boundary cycles once with their closed paths, distinct sources and exact support.

The same face table remains data. Its two ordered side words are retained
before constructing the original cycle-decomposition owner. Exact incidence
identifies every surviving original occurrence, and all certificates refer
to those same materialized words.
-/
def cyclicBoundary {count : Nat} (positive : 0 < count) (large : 3 ≤ count)
    (mesh : Triangulation (2 * count) (2 * count))
    (faceTable : ∀ face, mesh.faces face = cyclicFace positive face)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse)) : CyclicBoundary mesh := by
  let retainedFaces := mesh.faces
  let outer := (List.ofFn fun index : Fin count => (retainedFaces (Code.encode index (0 : Fin 2))).edge 0).reverse
  let inner := List.ofFn fun index : Fin count => (retainedFaces (Code.encode index (1 : Fin 2))).edge 1
  have flattened : ([outer, inner] : List (List (OrientedEdge (2 * count)))).flatten = outer ++ inner := by
    change outer ++ (inner ++ []) = outer ++ inner
    rewrite [Append.append_nil]
    rfl
  have original : triangleEdgeOccurrences mesh.faces = triangleEdgeOccurrences (cyclicFace positive) :=
    triangleEdgeOccurrences_congr faceTable
  have enough : 2 ≤ count := Nat.le_trans (by decide) large
  have unique : (triangleEdgeOccurrences mesh.faces).Nodup :=
    original.symm ▸ cyclicFace_edges_nodup positive enough
  have nonloop : ∀ edge ∈ triangleEdgeOccurrences mesh.faces, edge.start ≠ edge.finish := by
    intro edge member
    rcases (triangleEdgeOccurrences_mem_iff _ _).mp (original ▸ member) with ⟨face, side, same⟩
    cases same
    exact cyclicFace_edge_nonloop positive enough face side
  let boundary : BoundaryCycleDecomposition (triangleEdgeOccurrences mesh.faces) :=
    { cycles := [outer, inner]
      closed := by
        intro word member
        rcases Membership.mem_cons.mp member with same | member
        · cases same
          exact ⟨outerIndex ⟨0, positive⟩, cyclic_outer_closed positive mesh faceTable⟩
        rcases Membership.mem_cons.mp member with same | member
        · cases same
          exact ⟨innerIndex ⟨0, positive⟩, cyclic_inner_closed positive mesh faceTable⟩
        · exact (List.not_mem_nil member).elim
      min_length := by
        intro word member
        rcases Membership.mem_cons.mp member with same | member
        · cases same
          have length : outer.length = count :=
            (Reverse.length_reverse _).trans OfFn.Basic.length_ofFn
          exact length.symm ▸ large
        rcases Membership.mem_cons.mp member with same | member
        · cases same
          have length : inner.length = count := OfFn.Basic.length_ofFn
          exact length.symm ▸ large
        · exact (List.not_mem_nil member).elim
      sources_unique := by
        rewrite [flattened]
        exact cyclic_boundary_sources_unique positive mesh faceTable
      edge_iff := by
        intro edge
        rewrite [flattened]
        exact (cyclic_boundary_reordering positive large mesh faceTable reduced).mem_iff edge |>.symm.trans
          (mesh.boundary_mem_iff unique nonloop reduced edge) }
  exact ⟨boundary, rfl⟩

end Purelib.Topology.Mesh.IndexedQuadrilaterals
