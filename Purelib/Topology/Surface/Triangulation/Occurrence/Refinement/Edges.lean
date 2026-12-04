module

public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement
import Purelib.Data.Fin
import Purelib.Tactic.QuotientFreeOmega

/-! # Edge positions of the occurrence refinement

The first range contains two oriented halves of each original edge cell. The
second contains a vertex spoke and a midpoint spoke for every original corner.
These positions retain cell and corner occurrences even when endpoint labels
coincide. This bank does not assert that the refined faces have been glued.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

/-- The refined edge bank has two halves per original cell and two spokes per corner. -/
@[expose] def refinedEdgeCount (owner : Stokes.Triangulation vertexCount faceCount) : Nat :=
  edgeCount owner * 2 + childCount owner

/-- The count is two per original cell and six per original face. -/
theorem refinedEdgeCount_eq (owner : Stokes.Triangulation vertexCount faceCount) :
    refinedEdgeCount owner = 2 * edgeCount owner + 6 * faceCount := by
  unfold refinedEdgeCount childCount
  omega0

/-- The bounded position of one oriented half of an original edge cell. -/
@[expose] def half (cell : EdgeCell owner) (side : Fin 2) : Fin (refinedEdgeCount owner) :=
  Fin.castAdd (childCount owner) ⟨(cellIndex cell).val * 2 + side.val, by
    have a := (cellIndex cell).isLt
    have b := side.isLt
    omega0⟩

/-- The bounded position of one of the two spokes of an original corner. -/
@[expose] def spoke (corner : Corner owner) (kind : Fin 2) : Fin (refinedEdgeCount owner) :=
  Fin.natAdd (edgeCount owner * 2) (child corner kind)

/-- Half positions retain both the original cell and the half. -/
theorem half_injective (left right : EdgeCell owner) (a b : Fin 2)
    (same : half left a = half right b) : left = right ∧ a = b := by
  have values := congrArg Fin.val same
  change (cellIndex left).val * 2 + a.val = (cellIndex right).val * 2 + b.val at values
  have ab := a.isLt
  have bb := b.isLt
  have cells : (cellIndex left).val = (cellIndex right).val := by omega0
  have sides : a.val = b.val := by omega0
  exact ⟨cellIndex_injective left right (Fin.ext cells), Fin.ext sides⟩

/-- The two halves remain different even for a loop edge. -/
theorem half_ne (cell : EdgeCell owner) : half cell 0 ≠ half cell 1 := by
  intro same
  have sides := (half_injective cell cell 0 1 same).2
  have values := congrArg Fin.val sides
  contradiction

/-- A half position cannot be a spoke position. -/
theorem half_ne_spoke (cell : EdgeCell owner) (side : Fin 2) (corner : Corner owner) (kind : Fin 2) :
    half cell side ≠ spoke corner kind := by
  intro same
  have values := congrArg Fin.val same
  change (cellIndex cell).val * 2 + side.val = edgeCount owner * 2 + (child corner kind).val at values
  have a := (cellIndex cell).isLt
  have b := side.isLt
  omega0

/-- Spoke positions retain their original corner occurrence and spoke kind. -/
theorem spoke_injective (left right : Corner owner) (a b : Fin 2)
    (same : spoke left a = spoke right b) : left = right ∧ a = b := by
  have values := congrArg Fin.val same
  change edgeCount owner * 2 + (child left a).val = edgeCount owner * 2 + (child right b).val at values
  have eq : child left a = child right b := Fin.ext (by omega0)
  exact ⟨(parentCorner_child left a).symm.trans ((congrArg parentCorner eq).trans (parentCorner_child right b)),
    (childSide_child left a).symm.trans ((congrArg childSide eq).trans (childSide_child right b))⟩

/-- Boundary positions are exactly the two halves of the original boundary cells. -/
@[expose] def BoundaryEdge (owner : Stokes.Triangulation vertexCount faceCount)
    (index : Fin (refinedEdgeCount owner)) : Prop :=
  index.val < owner.boundary.length * 2

/-- Both halves of an original boundary cell are boundary positions. -/
theorem boundary_half (index : Fin owner.boundary.length) (side : Fin 2) :
    BoundaryEdge owner (half (.boundary index) side) := by
  change index.val * 2 + side.val < owner.boundary.length * 2
  have a := index.isLt
  have b := side.isLt
  omega0

/-- Both halves of an original internal cell are internal positions. -/
theorem interior_half (index : Fin owner.internalEdges.length) (side : Fin 2) :
    ¬ BoundaryEdge owner (half (.interior index) side) := by
  change ¬ (owner.boundary.length + index.val) * 2 + side.val < owner.boundary.length * 2
  omega0

/-- Every original-face spoke is an internal position. -/
theorem interior_spoke (corner : Corner owner) (kind : Fin 2) :
    ¬ BoundaryEdge owner (spoke corner kind) := by
  change ¬ (owner.boundary.length + owner.internalEdges.length) * 2 +
    (child corner kind).val < owner.boundary.length * 2
  omega0

/-- The original bank orientation of an edge cell. -/
@[expose] def cellEdge : EdgeCell owner → Stokes.OrientedEdge vertexCount
  | .boundary index => (Slot.boundary index).edge
  | .interior index => (Slot.interior index false).edge

/-- The endpoints of a half in the original bank orientation. -/
@[expose] def halfEdge (cell : EdgeCell owner) (side : Fin 2) : Stokes.OrientedEdge (vertexCount' owner) :=
  if side.val = 0 then ⟨vertex owner (cellEdge cell).start, midpoint cell⟩
  else ⟨midpoint cell, vertex owner (cellEdge cell).finish⟩

/-- The two center spokes of an original corner, oriented towards its face center. -/
@[expose] def spokeEdge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) (kind : Fin 2) : Stokes.OrientedEdge (vertexCount' owner) :=
  if kind.val = 0 then ⟨vertex owner corner.vertex, center corner.face⟩
  else ⟨cornerMidpoint checked corner, center corner.face⟩

/-- Decode a boundary-first original cell index without discarding its parent. -/
@[expose] def cellOfIndex (owner : Stokes.Triangulation vertexCount faceCount)
    (index : Fin (edgeCount owner)) : EdgeCell owner :=
  Purelib.Data.Fin.addCases (fun boundary => .boundary boundary)
    (fun interior => .interior interior) index

/-- Cell decoding recovers the original retained cell. -/
theorem cellOfIndex_cellIndex (cell : EdgeCell owner) : cellOfIndex owner (cellIndex cell) = cell := by
  cases cell with
  | boundary index =>
      unfold cellOfIndex cellIndex
      rewrite [Purelib.Data.Fin.addCases_left]
      rfl
  | interior index =>
      unfold cellOfIndex cellIndex
      rewrite [Purelib.Data.Fin.addCases_right]
      rfl

/-- Read the actual endpoints at any bounded edge-bank position. -/
@[expose] def edgeAt {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (refinedEdgeCount owner)) : Stokes.OrientedEdge (vertexCount' owner) :=
  Purelib.Data.Fin.addCases
    (fun position : Fin (edgeCount owner * 2) =>
      halfEdge (cellOfIndex owner ⟨position.val / 2, by
        have bound := position.isLt
        omega0⟩) ⟨position.val % 2, Nat.mod_lt _ (by decide)⟩)
    (fun position => spokeEdge checked (parentCorner position) (childSide position)) index

/-- A spoke position reads the endpoints of its original corner and kind. -/
theorem edgeAt_spoke {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) (kind : Fin 2) : edgeAt checked (spoke corner kind) = spokeEdge checked corner kind := by
  unfold edgeAt spoke
  rewrite [Purelib.Data.Fin.addCases_right, parentCorner_child, childSide_child]
  rfl

/-- A half position reads the endpoints of its original cell and half. -/
theorem edgeAt_half {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (cell : EdgeCell owner) (side : Fin 2) : edgeAt checked (half cell side) = halfEdge cell side := by
  unfold edgeAt half
  rewrite [Purelib.Data.Fin.addCases_left]
  have quotient : (⟨((cellIndex cell).val * 2 + side.val) / 2, by
      have a := (cellIndex cell).isLt
      have b := side.isLt
      omega0⟩ : Fin (edgeCount owner)) = cellIndex cell := by
    apply Fin.ext
    change ((cellIndex cell).val * 2 + side.val) / 2 = (cellIndex cell).val
    rewrite [Nat.mul_comm (cellIndex cell).val 2,
      Purelib.Data.Nat.Division.mul_add_div (by decide),
      Purelib.Data.Nat.Division.div_eq_of_lt side.isLt, Nat.add_zero]
    rfl
  have remainder : (⟨((cellIndex cell).val * 2 + side.val) % 2,
      Nat.mod_lt _ (by decide)⟩ : Fin 2) = side := by
    apply Fin.ext
    change ((cellIndex cell).val * 2 + side.val) % 2 = side.val
    have bound := side.isLt
    omega0
  rewrite [quotient, cellOfIndex_cellIndex, remainder]
  rfl

/-- The original slot determines whether its oriented occurrence reverses the bank orientation. -/
@[expose] def slotReversed : Slot owner → Bool
  | .boundary _ => false
  | .interior _ reversed => reversed

/-- The half met first when traversing an original oriented slot. -/
@[expose] def firstHalf (slot : Slot owner) : Fin (refinedEdgeCount owner) :=
  half slot.cell (if slotReversed slot then 1 else 0)

/-- The half met second when traversing an original oriented slot. -/
@[expose] def secondHalf (slot : Slot owner) : Fin (refinedEdgeCount owner) :=
  half slot.cell (if slotReversed slot then 0 else 1)

/-- The ordered halves of each original slot are distinct, including loop slots. -/
theorem firstHalf_ne_secondHalf (slot : Slot owner) : firstHalf slot ≠ secondHalf slot := by
  cases slot with
  | boundary index => exact half_ne (.boundary index)
  | interior index reversed =>
      cases reversed
      · exact half_ne (.interior index)
      · exact fun same => half_ne (.interior index) same.symm

/-- Read the first half in the orientation of an original slot. -/
@[expose] def firstSlotEdge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (slot : Slot owner) : Stokes.OrientedEdge (vertexCount' owner) :=
  if slotReversed slot then (edgeAt checked (firstHalf slot)).reverse
  else edgeAt checked (firstHalf slot)

/-- Read the second half in the orientation of an original slot. -/
@[expose] def secondSlotEdge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (slot : Slot owner) : Stokes.OrientedEdge (vertexCount' owner) :=
  if slotReversed slot then (edgeAt checked (secondHalf slot)).reverse
  else edgeAt checked (secondHalf slot)

/-- The first oriented slot half runs from the original start to its midpoint. -/
theorem firstSlotEdge_eq {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (slot : Slot owner) : firstSlotEdge checked slot =
      ⟨vertex owner slot.edge.start, midpoint slot.cell⟩ := by
  cases slot with
  | boundary index =>
      change edgeAt checked (half (.boundary index) 0) = _
      rewrite [edgeAt_half]
      rfl
  | interior index reversed =>
      cases reversed
      · change edgeAt checked (half (.interior index) 0) = _
        rewrite [edgeAt_half]
        rfl
      · change (edgeAt checked (half (.interior index) 1)).reverse = _
        rewrite [edgeAt_half]
        rfl

/-- The second oriented slot half runs from its midpoint to the original finish. -/
theorem secondSlotEdge_eq {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (slot : Slot owner) : secondSlotEdge checked slot =
      ⟨midpoint slot.cell, vertex owner slot.edge.finish⟩ := by
  cases slot with
  | boundary index =>
      change edgeAt checked (half (.boundary index) 1) = _
      rewrite [edgeAt_half]
      rfl
  | interior index reversed =>
      cases reversed
      · change edgeAt checked (half (.interior index) 1) = _
        rewrite [edgeAt_half]
        rfl
      · change (edgeAt checked (half (.interior index) 0)).reverse = _
        rewrite [edgeAt_half]
        rfl

/-- The first actual child begins along the first oriented half of its checked slot. -/
theorem first_child_half {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) :
    (faces checked (child corner 0)).first = (firstSlotEdge checked (checked.slot corner)).start ∧
    (faces checked (child corner 0)).second = (firstSlotEdge checked (checked.slot corner)).finish := by
  rewrite [faces_first, firstSlotEdge_eq, checked.slot_edge]
  exact ⟨rfl, rfl⟩

/-- The second actual child begins along the second oriented half of its checked slot. -/
theorem second_child_half {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) :
    (faces checked (child corner 1)).first = (secondSlotEdge checked (checked.slot corner)).start ∧
    (faces checked (child corner 1)).second = (secondSlotEdge checked (checked.slot corner)).finish := by
  rewrite [faces_second, secondSlotEdge_eq, checked.slot_edge]
  exact ⟨rfl, rfl⟩

/-- The first child's center edge is the original corner's midpoint spoke. -/
theorem first_child_midpoint_spoke {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) :
    (faces checked (child corner 0)).second = (spokeEdge checked corner 1).start ∧
    (faces checked (child corner 0)).third = (spokeEdge checked corner 1).finish := by
  rewrite [faces_first]
  exact ⟨rfl, rfl⟩

/-- The second child's center edge is the same original midpoint spoke. -/
theorem second_child_midpoint_spoke {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) :
    (faces checked (child corner 1)).first = (spokeEdge checked corner 1).start ∧
    (faces checked (child corner 1)).third = (spokeEdge checked corner 1).finish := by
  rewrite [faces_second]
  exact ⟨rfl, rfl⟩

/-- The first child's remaining center edge is the original vertex spoke. -/
theorem first_child_vertex_spoke {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) :
    (faces checked (child corner 0)).first = (spokeEdge checked corner 0).start ∧
    (faces checked (child corner 0)).third = (spokeEdge checked corner 0).finish := by
  rewrite [faces_first]
  exact ⟨rfl, rfl⟩

/-- The second child's remaining center edge is the next original vertex spoke. -/
theorem second_child_vertex_spoke {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) :
    (faces checked (child corner 1)).second = (spokeEdge checked corner.next 0).start ∧
    (faces checked (child corner 1)).third = (spokeEdge checked corner.next 0).finish := by
  rewrite [faces_second]
  exact ⟨rfl, rfl⟩

end Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

end
