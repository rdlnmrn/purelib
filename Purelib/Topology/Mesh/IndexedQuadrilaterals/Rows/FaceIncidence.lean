module

public import Purelib.Topology.Mesh.IndexedQuadrilaterals.Rows
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Tactic.QuotientFreeOmega

/-! # Original face incidence of the indexed row triangulation -/

public section

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Surface.Triangulation

universe u v

variable {Row : Type u} {Payload : Type v} {count : Nat}
  {length : Row → Fin count → Nat}
  {read : (values : Row) → (row : Fin count) → Fin (length values row) → Payload}
  {minimum : ∀ values row, 2 ≤ length values row} {first : Fin count}

namespace Triangulation

variable (retained : Triangulation length read minimum first)

/-- The original nodes of any bounded saved side have distinct global labels. -/
private theorem side_nodup (row : Fin count) :
    (sideAt retained.sizes retained.sides first row.val).vertices.Nodup := by
  rewrite [retained.side_row row, side_vertices]
  apply OfFn.Nodup.nodup_ofFn_of_injective
  intro left right equal
  let index (vertex : Fin (Fin.Family.total count (sizeAt retained.sizes))) :=
    (Fin.Family.decode count (sizeAt retained.sizes) vertex).2.val
  have positions := congrArg index equal
  change (Fin.Family.decode count (sizeAt retained.sizes) (label retained.sizes row left)).2.val =
    (Fin.Family.decode count (sizeAt retained.sizes) (label retained.sizes row right)).2.val at positions
  rewrite [decode_label, decode_label] at positions
  exact Fin.ext positions

/-- Distinct original rows have disjoint global label words. -/
private theorem sides_disjoint (left right : Fin count) (different : left ≠ right) :
    ∀ a ∈ (sideAt retained.sizes retained.sides first left.val).vertices,
      ∀ b ∈ (sideAt retained.sizes retained.sides first right.val).vertices, a ≠ b := by
  rewrite [retained.side_row left, retained.side_row right, side_vertices, side_vertices]
  intro a aMember b bMember equal
  obtain ⟨i, iRead⟩ := OfFn.Basic.mem_ofFn.mp aMember
  obtain ⟨j, jRead⟩ := OfFn.Basic.mem_ofFn.mp bMember
  let row (vertex : Fin (Fin.Family.total count (sizeAt retained.sizes))) :=
    (Fin.Family.decode count (sizeAt retained.sizes) vertex).1
  have original := congrArg row (iRead.trans (equal.trans jRead.symm))
  change (Fin.Family.decode count (sizeAt retained.sizes) (label retained.sizes left i)).1 =
    (Fin.Family.decode count (sizeAt retained.sizes) (label retained.sizes right j)).1 at original
  rewrite [decode_label, decode_label] at original
  exact different original

/-- The same indexed row triangulation has three distinct vertices in every original face.

The original row indices separate every two neighboring label banks.
The actual face index decodes to its original strip and local fan face.
-/
theorem distinctFaces : Corner.DistinctFaces retained.mesh := by
  intro face
  let rows := sideAt retained.sizes retained.sides first
  let stripSizes := fun position => stripSize (rows position) (rows (position + 1))
  let actual := Fin.cast retained.faceCount_eq face
  let selected := Fin.Family.decode (count - 1) stripSizes actual
  have owner : retained.faceIndex selected.1 selected.2 = face := retained.faceIndex_decode face
  have faceRead := (congrArg retained.mesh.faces owner.symm).trans
    (retained.faceIndex_read selected.1 selected.2)
  let before : Fin count := ⟨selected.1.val, by have bound := selected.1.isLt; omega0⟩
  let after : Fin count := ⟨selected.1.val + 1, by have bound := selected.1.isLt; omega0⟩
  have different : before ≠ after := fun same => Nat.ne_of_lt (Nat.lt_succ_self selected.1.val)
    (congrArg Fin.val same)
  let distinct (triangle : Purelib.Topology.Polygon.Stokes.OrientedTriangle
      (Fin.Family.total count (sizeAt retained.sizes))) :=
    triangle.first ≠ triangle.second ∧ triangle.second ≠ triangle.third ∧ triangle.third ≠ triangle.first
  exact Eq.mpr (congrArg distinct faceRead)
    (triangulateStrip_distinct (rows before.val) (rows after.val)
      (retained.side_nodup before) (retained.side_nodup after)
      (retained.sides_disjoint before after different) selected.2)

/-- Build the original face-corner correspondence on the same saved row mesh.

The existing triangulation incidence gives its rank-matched inverse
tables. The row construction proves distinctness of every face's labels.
Boundary slots keep the original mesh order, including any distinct
vertices whose geometric readings later agree.
-/
def prepareIncidence : {gluing : Gluing retained.mesh // Incidence gluing} :=
  Gluing.ofTriangulation retained.mesh retained.distinctFaces

/-- The retained original corners read the same directed edges in boundary-bank order. -/
theorem boundary_corner_edges {gluing : Gluing retained.mesh} (checked : Incidence gluing) :
    checked.boundaryCorners.map Corner.edge = retained.mesh.boundary := by
  rewrite [checked.boundaryCorners_original, OfFn.Basic.map_ofFn]
  exact (OfFn.Basic.ofFn_congr checked.boundaryCorner_edge).trans
    (OfFn.Basic.ofFn_getElem retained.mesh.boundary)

/-- Read the complete endpoint payloads from original face corners in their mesh boundary order.

The existing incidence table selects the original corner of every
boundary slot. Both payloads come from the same saved global vertex bank.
-/
theorem boundary_corner_pairs {Query : Type _} {gluing : Gluing retained.mesh}
    (checked : Incidence gluing) (query : Payload → Query) :
    checked.boundaryCorners.map (fun corner =>
      (query (retained.vertices corner.vertex), query (retained.vertices corner.next.vertex))) =
      retained.mesh.boundary.map (fun edge =>
        (query (retained.vertices edge.start), query (retained.vertices edge.finish))) := by
  let read := fun edge : Purelib.Topology.Polygon.Stokes.OrientedEdge _ =>
    (query (retained.vertices edge.start), query (retained.vertices edge.finish))
  exact (Map.map_map read Corner.edge checked.boundaryCorners).symm.trans
    (congrArg (List.map read) (retained.boundary_corner_edges checked))

end Triangulation

end Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.Rows
