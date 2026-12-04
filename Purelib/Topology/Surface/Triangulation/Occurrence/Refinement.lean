module

public import Purelib.Topology.Surface.Triangulation.Occurrence
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-! # Occurrence-aware six-child face bank

The vertex bank consists of original vertices, original edge-cell positions,
and original faces. The midpoint of a corner is selected by its retained
incidence slot, so equal endpoint labels do not identify different edge cells.
This module constructs faces only; it does not construct a target gluing.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

/-- The number of original boundary and internal edge-cell positions. -/
@[expose] def edgeCount (owner : Stokes.Triangulation vertexCount faceCount) : Nat :=
  owner.boundary.length + owner.internalEdges.length

/-- The new vertex bank has one position for each original vertex, edge cell, and face. -/
@[expose] def vertexCount' (owner : Stokes.Triangulation vertexCount faceCount) : Nat :=
  vertexCount + edgeCount owner + faceCount

/-- Original vertices occupy the first range of the new vertex bank. -/
@[expose] def vertex (owner : Stokes.Triangulation vertexCount faceCount)
    (index : Fin vertexCount) : Fin (vertexCount' owner) :=
  Fin.castAdd faceCount (Fin.castAdd (edgeCount owner) index)

/-- The original edge-cell position is encoded in boundary-first order. -/
@[expose] def cellIndex : EdgeCell owner → Fin (edgeCount owner)
  | .boundary index => Fin.castAdd owner.internalEdges.length index
  | .interior index => Fin.natAdd owner.boundary.length index

/-- The midpoint retains the exact original edge-cell position. -/
@[expose] def midpoint (cell : EdgeCell owner) : Fin (vertexCount' owner) :=
  Fin.castAdd faceCount (Fin.natAdd vertexCount (cellIndex cell))

/-- The center retains the exact original face position. -/
@[expose] def center (face : Fin faceCount) : Fin (vertexCount' owner) :=
  Fin.natAdd (vertexCount + edgeCount owner) face

/-- Boundary-first coding preserves every original edge-cell position. -/
theorem cellIndex_injective (left right : EdgeCell owner) (same : cellIndex left = cellIndex right) :
    left = right := by
  cases left with
  | boundary left =>
      cases right with
      | boundary right =>
          have values := congrArg Fin.val same
          change left.val = right.val at values
          exact congrArg EdgeCell.boundary (Fin.ext values)
      | interior right =>
          have values := congrArg Fin.val same
          change left.val = owner.boundary.length + right.val at values
          have bound := left.isLt
          omega0
  | interior left =>
      cases right with
      | boundary right =>
          have values := congrArg Fin.val same
          change owner.boundary.length + left.val = right.val at values
          have bound := right.isLt
          omega0
      | interior right =>
          have values := congrArg Fin.val same
          change owner.boundary.length + left.val = owner.boundary.length + right.val at values
          have equal : left.val = right.val := by omega0
          exact congrArg EdgeCell.interior (Fin.ext equal)

/-- The midpoint bank preserves the identity of every original edge cell. -/
theorem midpoint_injective (left right : EdgeCell owner) (same : midpoint left = midpoint right) :
    left = right := by
  apply cellIndex_injective
  apply Fin.ext
  have values := congrArg Fin.val same
  change vertexCount + (cellIndex left).val = vertexCount + (cellIndex right).val at values
  omega0

/-- The original vertex injection preserves the original vertex index. -/
theorem vertex_injective (left right : Fin vertexCount) (same : vertex owner left = vertex owner right) :
    left = right := by
  apply Fin.ext
  have values := congrArg (fun index : Fin (vertexCount' owner) => index.val) same
  change left.val = right.val at values
  exact values

/-- The face-center injection preserves the original face index. -/
theorem center_injective (left right : Fin faceCount) (same : center (owner := owner) left = center right) :
    left = right := by
  apply Fin.ext
  have values := congrArg Fin.val same
  change vertexCount + edgeCount owner + left.val = vertexCount + edgeCount owner + right.val at values
  omega0

/-- No original vertex is an edge-cell midpoint. -/
theorem vertex_ne_midpoint (index : Fin vertexCount) (cell : EdgeCell owner) :
    vertex owner index ≠ midpoint cell := by
  intro same
  have values := congrArg Fin.val same
  change index.val = vertexCount + (cellIndex cell).val at values
  have bound := index.isLt
  omega0

/-- No original edge-cell midpoint is an original face center. -/
theorem midpoint_ne_center (cell : EdgeCell owner) (face : Fin faceCount) :
    midpoint cell ≠ center face := by
  intro same
  have values := congrArg Fin.val same
  change vertexCount + (cellIndex cell).val = vertexCount + edgeCount owner + face.val at values
  have bound := (cellIndex cell).isLt
  omega0

/-- No original face center is an original vertex. -/
theorem center_ne_vertex (face : Fin faceCount) (index : Fin vertexCount) :
    center face ≠ vertex owner index := by
  intro same
  have values := congrArg Fin.val same
  change vertexCount + edgeCount owner + face.val = index.val at values
  have bound := index.isLt
  omega0

/-- Each original corner selects its midpoint through the original checked slot. -/
@[expose] def cornerMidpoint {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) : Fin (vertexCount' owner) :=
  midpoint (checked.slot corner).cell

/-- The number of indexed children is six times the original face count. -/
@[expose] def childCount (_owner : Stokes.Triangulation vertexCount faceCount) : Nat :=
  faceCount * 3 * 2

/-- The indexed children have the required six-per-face cardinality. -/
theorem childCount_eq (owner : Stokes.Triangulation vertexCount faceCount) :
    childCount owner = faceCount * 6 := by
  unfold childCount
  omega0

/-- Encode the ordered child of an original face-corner occurrence. -/
@[expose] def child (corner : Corner owner) (side : Fin 2) : Fin (childCount owner) :=
  ⟨corner.code.val * 2 + side.val, by
    have a := corner.code.isLt
    have b := side.isLt
    unfold childCount
    omega0⟩

/-- Decode a child to its original face-corner occurrence. -/
@[expose] def parentCorner (index : Fin (childCount owner)) : Corner owner :=
  Corner.ofCode owner ⟨index.val / 2, by
    have a := index.isLt
    unfold childCount at a
    omega0⟩

/-- Decode a child to its original parent face. -/
@[expose] def parentFace (index : Fin (childCount owner)) : Fin faceCount :=
  (parentCorner index).face

/-- Decode which of the two ordered children belongs to its original corner. -/
@[expose] def childSide (index : Fin (childCount owner)) : Fin 2 :=
  ⟨index.val % 2, Nat.mod_lt _ (by decide)⟩

/-- The encoded child recovers its original corner occurrence. -/
theorem parentCorner_child (corner : Corner owner) (side : Fin 2) :
    parentCorner (child corner side) = corner := by
  have same : (⟨(corner.code.val * 2 + side.val) / 2, by
      have a := corner.code.isLt
      have b := side.isLt
      omega0⟩ : Fin (faceCount * 3)) = corner.code := by
    apply Fin.ext
    change (corner.code.val * 2 + side.val) / 2 = corner.code.val
    rewrite [Nat.mul_comm corner.code.val 2,
      Purelib.Data.Nat.Division.mul_add_div (by decide),
      Purelib.Data.Nat.Division.div_eq_of_lt side.isLt, Nat.add_zero]
    rfl
  unfold parentCorner child
  rewrite [same, Corner.ofCode_code]
  rfl

/-- The encoded child recovers its actual original parent face. -/
theorem parentFace_child (corner : Corner owner) (side : Fin 2) :
    parentFace (child corner side) = corner.face := by
  unfold parentFace
  rewrite [parentCorner_child]
  rfl

/-- The two ordered children recover their original side. -/
theorem childSide_child (corner : Corner owner) (side : Fin 2) :
    childSide (child corner side) = side := by
  apply Fin.ext
  change (corner.code.val * 2 + side.val) % 2 = side.val
  have b := side.isLt
  omega0

/-- Every bounded child is recovered from its original corner and ordered side. -/
theorem child_parentCorner (index : Fin (childCount owner)) :
    child (parentCorner index) (childSide index) = index := by
  apply Fin.ext
  change (Corner.ofCode owner ⟨index.val / 2, by
    have bound := index.isLt
    unfold childCount at bound
    omega0⟩).code.val * 2 + index.val % 2 = index.val
  have code := Corner.code_ofCode owner ⟨index.val / 2, by
    have bound := index.isLt
    unfold childCount at bound
    omega0⟩
  have codeVal := congrArg Fin.val code
  change (Corner.ofCode owner ⟨index.val / 2, _⟩).code.val = index.val / 2 at codeVal
  rewrite [codeVal, Nat.mul_comm (index.val / 2) 2, Nat.add_comm]
  exact Purelib.Data.Nat.Division.mod_add_div index.val 2

/-- The face bank contains `(vᵢ,mᵢ,c)` followed by `(mᵢ,vᵢ₊₁,c)` for each original corner. -/
@[expose] def faces {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (childCount owner)) : Stokes.OrientedTriangle (vertexCount' owner) :=
  let corner := parentCorner index
  let middle := cornerMidpoint checked corner
  if (childSide index).val = 0 then
    ⟨vertex owner corner.vertex, middle, center corner.face⟩
  else
    ⟨middle, vertex owner corner.next.vertex, center corner.face⟩

/-- The first child retains the original corner, its exact cell midpoint, and its face center. -/
theorem faces_first {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) : faces checked (child corner 0) =
      ⟨vertex owner corner.vertex, cornerMidpoint checked corner, center corner.face⟩ := by
  unfold faces
  rewrite [parentCorner_child, childSide_child]
  rfl

/-- The second child retains the same cell midpoint, the next original vertex, and the same center. -/
theorem faces_second {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) : faces checked (child corner 1) =
      ⟨cornerMidpoint checked corner, vertex owner corner.next.vertex, center corner.face⟩ := by
  unfold faces
  rewrite [parentCorner_child, childSide_child]
  rfl

/-- Every child has three distinct tagged vertices, even if the original labels repeat. -/
theorem faces_distinct {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (childCount owner)) :
    (faces checked index).first ≠ (faces checked index).second ∧
    (faces checked index).second ≠ (faces checked index).third ∧
    (faces checked index).third ≠ (faces checked index).first := by
  unfold faces cornerMidpoint
  split
  · exact ⟨vertex_ne_midpoint _ _, midpoint_ne_center _ _, center_ne_vertex _ _⟩
  · exact ⟨fun h => vertex_ne_midpoint _ _ h.symm,
      fun h => center_ne_vertex _ _ h.symm, fun h => midpoint_ne_center _ _ h.symm⟩

/-- The outgoing child and its first corner retain this original vertex occurrence. -/
@[expose] def outgoingCorner (corner : Corner owner) : Fin (childCount owner) × Fin 3 :=
  (child corner 0, 0)

/-- The incoming child and its second corner retain this original vertex occurrence. -/
@[expose] def incomingCorner (corner : Corner owner) : Fin (childCount owner) × Fin 3 :=
  (child corner.previous 1, 1)

/-- The outgoing child reads the same original vertex in its first corner. -/
theorem outgoingCorner_vertex {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) :
    (faces checked (outgoingCorner corner).1).first = vertex owner corner.vertex := by
  exact congrArg Stokes.OrientedTriangle.first (faces_first checked corner)

/-- The incoming child reads the same original vertex in its second corner. -/
theorem incomingCorner_vertex {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) :
    (faces checked (incomingCorner corner).1).second = vertex owner corner.vertex := by
  have result := congrArg Stokes.OrientedTriangle.second (faces_second checked corner.previous)
  change _ = vertex owner corner.previous.next.vertex at result
  rewrite [Corner.next_previous] at result
  exact result

end Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

end
