module

public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Edges
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Data.List.OfFn.Blocks
import Purelib.Data.List.OfFn.Basic
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.List.Flatten
import Purelib.Topology.Polygon.Stokes.Relabeling

/-! # Raw occurrence correspondence for six-child refinement

A raw target slot records either an original oriented slot and one of its
bank-ordered halves, or an original corner, spoke kind and orientation. It
preserves occurrences even when their projected endpoint pairs coincide.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

open Purelib.Topology.Polygon
open Purelib.Data.List
open Purelib.Data.Fin (block)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

set_option genInjectivity false in
/-- One directed occurrence of a half or spoke in the refined edge bank.

For halves the original slot retains its cell and orientation; the Boolean
selects the half in bank order. For spokes the first Boolean selects the
midpoint spoke, and the second reverses the bank orientation.
-/
inductive RawSlot (owner : Stokes.Triangulation vertexCount faceCount) where
  /-- An original oriented slot and one bank-ordered half of its cell. -/
  | half (slot : Slot owner) (second : Bool)
  /-- One directed spoke of an original corner. -/
  | spoke (corner : Corner owner) (midpoint reversed : Bool)

set_option genInjectivity false in
/-- One directed edge position of a child of an original corner. -/
structure ChildOccurrence (owner : Stokes.Triangulation vertexCount faceCount) where
  /-- The actual original parent corner. -/
  corner : Corner owner
  /-- False selects the first child; true selects the second. -/
  second : Bool
  /-- The directed edge position within the child triangle. -/
  position : Fin 3

/-- Assign a child occurrence to its actual original half or corner spoke. -/
@[expose] def rawSlot {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (occurrence : ChildOccurrence owner) : RawSlot owner :=
  if occurrence.position.val = 0 then
    let slot := checked.slot occurrence.corner
    .half slot (if slotReversed slot then !occurrence.second else occurrence.second)
  else if occurrence.position.val = 1 then
    if occurrence.second then .spoke occurrence.corner.next false false
    else .spoke occurrence.corner true false
  else
    if occurrence.second then .spoke occurrence.corner true true
    else .spoke occurrence.corner false true

/-- Recover the child occurrence from its original oriented half or corner spoke. -/
@[expose] def rawCorner {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (slot : RawSlot owner) : ChildOccurrence owner :=
  match slot with
  | .half original second =>
      ⟨checked.corner original, if slotReversed original then !second else second, 0⟩
  | .spoke corner midpoint reversed =>
      if midpoint then
        if reversed then ⟨corner, true, 2⟩ else ⟨corner, false, 1⟩
      else
        if reversed then ⟨corner, false, 2⟩ else ⟨corner.previous, true, 1⟩

/-- The source-slot reversal exchanges bank halves twice. -/
theorem reverse_half_twice (slot : Slot owner) (side : Bool) :
    (if slotReversed slot then !(if slotReversed slot then !side else side)
      else (if slotReversed slot then !side else side)) = side := by
  cases slot with
  | boundary index => rfl
  | interior index reversed => cases reversed <;> cases side <;> rfl

/-- Decoding an assigned child occurrence recovers the same parent and child edge. -/
theorem rawCorner_rawSlot {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (occurrence : ChildOccurrence owner) : rawCorner checked (rawSlot checked occurrence) = occurrence := by
  obtain ⟨corner, second, position⟩ := occurrence
  have positions : position = 0 ∨ position = 1 ∨ position = 2 := by
    have bound := position.isLt
    by_cases zero : position.val = 0
    · exact .inl (Fin.ext zero)
    · by_cases one : position.val = 1
      · exact .inr (.inl (Fin.ext one))
      · exact .inr (.inr (Fin.ext (by omega0)))
  rcases positions with zero | one | two
  · cases zero
    change (⟨checked.corner (checked.slot corner),
      if slotReversed (checked.slot corner) then
        !(if slotReversed (checked.slot corner) then !second else second)
      else (if slotReversed (checked.slot corner) then !second else second), 0⟩ : ChildOccurrence owner) = _
    rewrite [reverse_half_twice, checked.corner_slot]
    rfl
  · cases one
    cases second
    · rfl
    · change (⟨corner.next.previous, true, 1⟩ : ChildOccurrence owner) = _
      rewrite [Corner.previous_next]
      rfl
  · cases two
    cases second <;> rfl

/-- Encoding a recovered half or spoke preserves its original occurrence and direction. -/
theorem rawSlot_rawCorner {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (slot : RawSlot owner) : rawSlot checked (rawCorner checked slot) = slot := by
  cases slot with
  | half original second =>
      change RawSlot.half (checked.slot (checked.corner original))
        (if slotReversed (checked.slot (checked.corner original)) then
          !(if slotReversed original then !second else second)
        else (if slotReversed original then !second else second)) = _
      rewrite [checked.slot_corner, reverse_half_twice]
      rfl
  | spoke corner midpoint reversed =>
      cases midpoint <;> cases reversed
      · change RawSlot.spoke corner.previous.next false false = _
        rewrite [Corner.next_previous]
        rfl
      · rfl
      · rfl
      · rfl

/-- Encode a Boolean as the corresponding ordered two-element index. -/
@[expose] def boolIndex (value : Bool) : Fin 2 := if value then 1 else 0

/-- Recover the Boolean selected by a bounded two-element index. -/
@[expose] def indexBool (index : Fin 2) : Bool := if index.val = 0 then false else true

/-- A Boolean survives its ordered finite encoding. -/
theorem indexBool_boolIndex (value : Bool) : indexBool (boolIndex value) = value := by
  cases value <;> rfl

/-- Every bounded two-element index is recovered from its Boolean. -/
theorem boolIndex_indexBool (index : Fin 2) : boolIndex (indexBool index) = index := by
  have bound := index.isLt
  by_cases zero : index.val = 0
  · have same : index = 0 := Fin.ext zero
    cases same
    rfl
  · have same : index = 1 := Fin.ext (by omega0)
    cases same
    rfl

namespace ChildOccurrence

/-- The actual child-face index of this occurrence, preserving its parent and side. -/
@[expose] def childFace (occurrence : ChildOccurrence owner) : Fin (childCount owner) :=
  child occurrence.corner (boolIndex occurrence.second)

/-- Encode the child face and its edge position in row-major order. -/
@[expose] def code (occurrence : ChildOccurrence owner) : Fin (childCount owner * 3) :=
  Fin.mkDivMod occurrence.childFace occurrence.position

/-- Decode an actual child-face edge index into its original parent, side and position. -/
@[expose] def ofCode (owner : Stokes.Triangulation vertexCount faceCount)
    (index : Fin (childCount owner * 3)) : ChildOccurrence owner :=
  ⟨parentCorner (Purelib.Data.Fin.divNat index),
    indexBool (childSide (Purelib.Data.Fin.divNat index)), Purelib.Data.Fin.modNat index⟩

/-- Decoding an occurrence code retains its original corner, child side and edge position. -/
theorem ofCode_code (occurrence : ChildOccurrence owner) : ofCode owner occurrence.code = occurrence := by
  cases occurrence with
  | mk corner second position =>
      unfold ofCode code childFace
      rewrite [Purelib.Data.Fin.divNat_mkDivMod, Purelib.Data.Fin.modNat_mkDivMod,
        parentCorner_child, childSide_child, indexBool_boolIndex]
      rfl

/-- Encoding a decoded position recovers the original row-major child edge index. -/
theorem code_ofCode (owner : Stokes.Triangulation vertexCount faceCount)
    (index : Fin (childCount owner * 3)) : (ofCode owner index).code = index := by
  unfold code childFace ofCode
  rewrite [boolIndex_indexBool, child_parentCorner, Purelib.Data.Fin.mkDivMod_divNat_modNat]
  rfl

end ChildOccurrence

/-- The number of refined boundary cells, two for each original boundary cell. -/
@[expose] def refinedBoundaryCount (owner : Stokes.Triangulation vertexCount faceCount) : Nat :=
  owner.boundary.length * 2

/-- The number of refined internal cells, in original-half then corner-spoke order. -/
@[expose] def refinedInternalCount (owner : Stokes.Triangulation vertexCount faceCount) : Nat :=
  owner.internalEdges.length * 2 + childCount owner

/-- The number of directed positions in the refined boundary and internal banks. -/
@[expose] def refinedSlotCount (owner : Stokes.Triangulation vertexCount faceCount) : Nat :=
  refinedBoundaryCount owner + refinedInternalCount owner * 2

namespace RawSlot

/-- Encode a raw occurrence in boundary-first target-bank order.

Internal cells are ordered by original internal cell and bank half, followed
by corner and spoke kind; each internal cell has forward then reverse slots.
-/
@[expose] def code : RawSlot owner → Fin (refinedSlotCount owner)
  | .half (.boundary index) second =>
      Fin.castAdd ((owner.internalEdges.length * 2 + childCount owner) * 2) (Fin.mkDivMod index (boolIndex second))
  | .half (.interior index reversed) second =>
      Fin.natAdd (owner.boundary.length * 2)
        (Fin.mkDivMod (Fin.castAdd (childCount owner) (Fin.mkDivMod index (boolIndex second)))
          (boolIndex reversed))
  | .spoke corner midpoint reversed =>
      Fin.natAdd (owner.boundary.length * 2)
        (Fin.mkDivMod (Fin.natAdd (owner.internalEdges.length * 2) (child corner (boolIndex midpoint)))
          (boolIndex reversed))

/-- Decode a boundary-first target-bank slot without discarding its original occurrence. -/
@[expose] def ofCode (owner : Stokes.Triangulation vertexCount faceCount)
    (index : Fin (refinedSlotCount owner)) : RawSlot owner :=
  Purelib.Data.Fin.addCases
    (fun boundary : Fin (owner.boundary.length * 2) =>
      .half (.boundary (Purelib.Data.Fin.divNat boundary)) (indexBool (Purelib.Data.Fin.modNat boundary)))
    (fun internal : Fin ((owner.internalEdges.length * 2 + childCount owner) * 2) =>
      let cell := Purelib.Data.Fin.divNat internal
      let reversed := indexBool (Purelib.Data.Fin.modNat internal)
      Purelib.Data.Fin.addCases
        (fun half : Fin (owner.internalEdges.length * 2) =>
          .half (.interior (Purelib.Data.Fin.divNat half) reversed) (indexBool (Purelib.Data.Fin.modNat half)))
        (fun position : Fin (childCount owner) =>
          .spoke (parentCorner position) (indexBool (childSide position)) reversed) cell) index

/-- Decoding a target-bank code recovers the original oriented half or spoke occurrence. -/
theorem ofCode_code (slot : RawSlot owner) : ofCode owner slot.code = slot := by
  cases slot with
  | half original second =>
      cases original with
      | boundary index =>
          change ofCode owner (Fin.castAdd _ (Fin.mkDivMod index (boolIndex second))) = _
          unfold ofCode refinedBoundaryCount refinedInternalCount
          rewrite [Purelib.Data.Fin.addCases_left, Purelib.Data.Fin.divNat_mkDivMod,
            Purelib.Data.Fin.modNat_mkDivMod, indexBool_boolIndex]
          rfl
      | interior index reversed =>
          change ofCode owner (Fin.natAdd _ (Fin.mkDivMod
            (Fin.castAdd _ (Fin.mkDivMod index (boolIndex second))) (boolIndex reversed))) = _
          unfold ofCode refinedBoundaryCount refinedInternalCount
          rewrite [Purelib.Data.Fin.addCases_right, Purelib.Data.Fin.divNat_mkDivMod,
            Purelib.Data.Fin.modNat_mkDivMod, Purelib.Data.Fin.addCases_left,
            Purelib.Data.Fin.divNat_mkDivMod, Purelib.Data.Fin.modNat_mkDivMod,
            indexBool_boolIndex, indexBool_boolIndex]
          rfl
  | spoke corner midpoint reversed =>
      change ofCode owner (Fin.natAdd _ (Fin.mkDivMod
        (Fin.natAdd _ (child corner (boolIndex midpoint))) (boolIndex reversed))) = _
      unfold ofCode refinedBoundaryCount refinedInternalCount
      rewrite [Purelib.Data.Fin.addCases_right, Purelib.Data.Fin.divNat_mkDivMod,
        Purelib.Data.Fin.modNat_mkDivMod, Purelib.Data.Fin.addCases_right,
        parentCorner_child, childSide_child, indexBool_boolIndex, indexBool_boolIndex]
      rfl

/-- Encoding a decoded target slot recovers its exact boundary-first bank position. -/
theorem code_ofCode (owner : Stokes.Triangulation vertexCount faceCount)
    (index : Fin (refinedSlotCount owner)) : (ofCode owner index).code = index := by
  rcases Purelib.Data.Fin.addCases_split index with ⟨boundary, equal⟩ | ⟨internal, equal⟩
  · cases equal
    change Fin (owner.boundary.length * 2) at boundary
    unfold ofCode refinedBoundaryCount refinedInternalCount
    rewrite [Purelib.Data.Fin.addCases_left]
    change Fin.castAdd ((owner.internalEdges.length * 2 + childCount owner) * 2)
      (Fin.mkDivMod (Purelib.Data.Fin.divNat boundary) (boolIndex (indexBool (Purelib.Data.Fin.modNat boundary)))) = _
    rewrite [boolIndex_indexBool, Purelib.Data.Fin.mkDivMod_divNat_modNat]
    rfl
  · cases equal
    change Fin ((owner.internalEdges.length * 2 + childCount owner) * 2) at internal
    unfold ofCode refinedBoundaryCount refinedInternalCount
    rewrite [Purelib.Data.Fin.addCases_right]
    rcases Purelib.Data.Fin.addCases_split (Purelib.Data.Fin.divNat internal) with
      ⟨half, selected⟩ | ⟨spoke, selected⟩
    · rewrite [selected, Purelib.Data.Fin.addCases_left]
      change Fin.natAdd (owner.boundary.length * 2)
        (Fin.mkDivMod (Fin.castAdd (childCount owner)
          (Fin.mkDivMod (Purelib.Data.Fin.divNat half) (boolIndex (indexBool (Purelib.Data.Fin.modNat half)))))
          (boolIndex (indexBool (Purelib.Data.Fin.modNat internal)))) = _
      rewrite [boolIndex_indexBool, Purelib.Data.Fin.mkDivMod_divNat_modNat, boolIndex_indexBool,
        ← selected, Purelib.Data.Fin.mkDivMod_divNat_modNat]
      rfl
    · rewrite [selected, Purelib.Data.Fin.addCases_right]
      change Fin.natAdd (owner.boundary.length * 2)
        (Fin.mkDivMod (Fin.natAdd (owner.internalEdges.length * 2)
          (child (parentCorner spoke) (boolIndex (indexBool (childSide spoke)))))
          (boolIndex (indexBool (Purelib.Data.Fin.modNat internal)))) = _
      rewrite [boolIndex_indexBool, child_parentCorner, boolIndex_indexBool, ← selected,
        Purelib.Data.Fin.mkDivMod_divNat_modNat]
      rfl

end RawSlot

/-- The explicit finite bijection between child edge occurrences and target bank slots.

Both maps retain the original checked gluing and its corner/slot parents.
No edge is selected by comparing its endpoints.
-/
@[expose] def slotBijection {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    Purelib.Data.Fin.Bijection (childCount owner * 3) (refinedSlotCount owner) where
  forward := fun index => (rawSlot checked (ChildOccurrence.ofCode owner index)).code
  backward := fun index => (rawCorner checked (RawSlot.ofCode owner index)).code
  backward_forward := by
    intro index
    rewrite [RawSlot.ofCode_code, rawCorner_rawSlot, ChildOccurrence.code_ofCode]
    rfl
  forward_backward := by
    intro index
    rewrite [ChildOccurrence.ofCode_code, rawSlot_rawCorner, RawSlot.code_ofCode]
    rfl

/-- Read the actual oriented edge of a raw refined slot. -/
@[expose] def RawSlot.edge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    RawSlot owner → Stokes.OrientedEdge (vertexCount' owner)
  | .half slot second =>
      let edge := edgeAt checked (OccurrenceRefinement.half slot.cell (boolIndex second))
      if slotReversed slot then edge.reverse else edge
  | .spoke corner midpoint reversed =>
      let edge := spokeEdge checked corner (boolIndex midpoint)
      if reversed then edge.reverse else edge

/-- Read the directed edge at the child's actual bounded face and edge position. -/
@[expose] def ChildOccurrence.edge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (occurrence : ChildOccurrence owner) : Stokes.OrientedEdge (vertexCount' owner) :=
  let triangle := faces checked occurrence.childFace
  if occurrence.position.val = 0 then ⟨triangle.first, triangle.second⟩
  else if occurrence.position.val = 1 then ⟨triangle.second, triangle.third⟩
  else ⟨triangle.third, triangle.first⟩

/-- Reading the bank half selected by a traversal recovers that traversal's ordered half. -/
theorem rawHalf_edge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (slot : Slot owner) (second : Bool) :
    RawSlot.edge checked (.half slot (if slotReversed slot then !second else second)) =
      if second then secondSlotEdge checked slot else firstSlotEdge checked slot := by
  cases slot with
  | boundary index => cases second <;> rfl
  | interior index reversed => cases reversed <;> cases second <;> rfl

/-- The raw occurrence map preserves the child's actual oriented edge.

The half cases use the original checked endpoint identity; the spoke cases
use the retained corner and the child face readbacks. Equal projected edges do
not identify their distinct occurrences.
-/
theorem rawSlot_edge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (occurrence : ChildOccurrence owner) : (rawSlot checked occurrence).edge checked = occurrence.edge checked := by
  obtain ⟨corner, second, position⟩ := occurrence
  have positions : position = 0 ∨ position = 1 ∨ position = 2 := by
    have bound := position.isLt
    by_cases zero : position.val = 0
    · exact .inl (Fin.ext zero)
    · by_cases one : position.val = 1
      · exact .inr (.inl (Fin.ext one))
      · exact .inr (.inr (Fin.ext (by omega0)))
  rcases positions with zero | one | two
  · cases zero
    cases second
    · change RawSlot.edge checked (.half (checked.slot corner)
        (if slotReversed (checked.slot corner) then !false else false)) =
        ⟨(faces checked (child corner 0)).first, (faces checked (child corner 0)).second⟩
      rewrite [rawHalf_edge, firstSlotEdge_eq, faces_first, checked.slot_edge]
      rfl
    · change RawSlot.edge checked (.half (checked.slot corner)
        (if slotReversed (checked.slot corner) then !true else true)) =
        ⟨(faces checked (child corner 1)).first, (faces checked (child corner 1)).second⟩
      rewrite [rawHalf_edge, secondSlotEdge_eq, faces_second, checked.slot_edge]
      rfl
  · cases one
    cases second
    · change RawSlot.edge checked (.spoke corner true false) =
        ⟨(faces checked (child corner 0)).second, (faces checked (child corner 0)).third⟩
      rewrite [faces_first]
      rfl
    · change RawSlot.edge checked (.spoke corner.next false false) =
        ⟨(faces checked (child corner 1)).second, (faces checked (child corner 1)).third⟩
      rewrite [faces_second]
      rfl
  · cases two
    cases second
    · change RawSlot.edge checked (.spoke corner false true) =
        ⟨(faces checked (child corner 0)).third, (faces checked (child corner 0)).first⟩
      rewrite [faces_first]
      rfl
    · change RawSlot.edge checked (.spoke corner true true) =
        ⟨(faces checked (child corner 1)).third, (faces checked (child corner 1)).first⟩
      rewrite [faces_second]
      rfl

/-- Read a refined boundary edge in the bank's original half order. -/
@[expose] def boundaryEdge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (refinedBoundaryCount owner)) : Stokes.OrientedEdge (vertexCount' owner) :=
  (RawSlot.ofCode owner (Fin.castAdd (refinedInternalCount owner * 2) index)).edge checked

/-- Read a refined internal cell in original-half then corner-spoke order. -/
@[expose] def internalEdge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (refinedInternalCount owner)) : Stokes.OrientedEdge (vertexCount' owner) :=
  (RawSlot.ofCode owner (Fin.natAdd (refinedBoundaryCount owner) (Fin.mkDivMod index 0))).edge checked

/-- The ordered refined boundary edge bank. -/
@[expose] def boundaryEdges {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    List (Stokes.OrientedEdge (vertexCount' owner)) := List.ofFn (boundaryEdge checked)

/-- The ordered refined internal edge-cell bank. -/
@[expose] def internalEdges {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    List (Stokes.OrientedEdge (vertexCount' owner)) := List.ofFn (internalEdge checked)

/-- The boundary list retains exactly two halves per original boundary cell. -/
theorem boundaryEdges_length {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    (boundaryEdges checked).length = refinedBoundaryCount owner := OfFn.Basic.length_ofFn

/-- The internal list retains both original internal halves and all corner spokes. -/
theorem internalEdges_length {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    (internalEdges checked).length = refinedInternalCount owner := OfFn.Basic.length_ofFn

/-- Each internal cell's second coded slot reads the reverse of its first slot. -/
theorem internalEdge_reverse {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (refinedInternalCount owner)) :
    (RawSlot.ofCode owner (Fin.natAdd (refinedBoundaryCount owner) (Fin.mkDivMod index 1))).edge checked =
      (internalEdge checked index).reverse := by
  change Fin (owner.internalEdges.length * 2 + childCount owner) at index
  unfold internalEdge RawSlot.ofCode refinedBoundaryCount refinedInternalCount
  rewrite [Purelib.Data.Fin.addCases_right, Purelib.Data.Fin.addCases_right,
    Purelib.Data.Fin.divNat_mkDivMod, Purelib.Data.Fin.divNat_mkDivMod,
    Purelib.Data.Fin.modNat_mkDivMod, Purelib.Data.Fin.modNat_mkDivMod]
  rcases Purelib.Data.Fin.addCases_split index with ⟨halfIndex, same⟩ | ⟨spokeIndex, same⟩
  · cases same
    rewrite [Purelib.Data.Fin.addCases_left, Purelib.Data.Fin.addCases_left]
    rfl
  · cases same
    rewrite [Purelib.Data.Fin.addCases_right, Purelib.Data.Fin.addCases_right]
    rfl

/-- The ordered child-face edge word decoded through the original child occurrences. -/
@[expose] def childEdgeWord {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    List (Stokes.OrientedEdge (vertexCount' owner)) :=
  List.ofFn (fun index => (ChildOccurrence.ofCode owner index).edge checked)

/-- The ordered target-slot edge word decoded through the retained raw bank. -/
@[expose] def slotEdgeWord {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    List (Stokes.OrientedEdge (vertexCount' owner)) :=
  List.ofFn (fun index => (RawSlot.ofCode owner index).edge checked)

/-- Decoding a row and position retains the exact child-face index. -/
private theorem childOccurrence_ofCode_block (face : Fin (childCount owner)) (position : Fin 3) :
    ChildOccurrence.ofCode owner (block face position) =
      ⟨parentCorner face, indexBool (childSide face), position⟩ := by
  have code : (⟨parentCorner face, indexBool (childSide face), position⟩ : ChildOccurrence owner).code =
      block face position := by
    apply Fin.ext
    change 3 * (child (parentCorner face) (boolIndex (indexBool (childSide face)))).val + position.val =
      face.val * 3 + position.val
    rewrite [boolIndex_indexBool, child_parentCorner, Nat.mul_comm 3 face.val]
    rfl
  rewrite [← code, ChildOccurrence.ofCode_code]
  rfl

/-- The coded child-edge word is the actual flattened boundary word of the refined faces. -/
theorem childEdgeWord_eq {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    childEdgeWord checked = Stokes.triangleEdgeOccurrences (faces checked) := by
  dsimp only [childEdgeWord, Stokes.triangleEdgeOccurrences]
  rewrite [OfFn.Basic.ofFn_blocks, Flatten.flatMap_eq, OfFn.Basic.map_ofFn]
  apply congrArg List.flatten
  apply OfFn.Basic.ofFn_congr
  intro face
  rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.ofFn_zero,
    childOccurrence_ofCode_block, childOccurrence_ofCode_block, childOccurrence_ofCode_block]
  change ([⟨(faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).first,
      (faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).second⟩,
    ⟨(faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).second,
      (faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).third⟩,
    ⟨(faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).third,
      (faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).first⟩] :
      List (Stokes.OrientedEdge (vertexCount' owner))) = _
  rewrite [boolIndex_indexBool, child_parentCorner]
  rfl

/-- The checked occurrence bijection permutes the exact child and target-slot edge words. -/
theorem edgeWords_perm {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    List.Perm (childEdgeWord checked) (slotEdgeWord checked) := by
  have perm := (slotBijection checked).ofFn_perm (fun index => (RawSlot.ofCode owner index).edge checked)
  have source : List.ofFn (fun index =>
      (RawSlot.ofCode owner ((slotBijection checked).forward index)).edge checked) = childEdgeWord checked := by
    apply OfFn.Basic.ofFn_congr
    intro index
    change (RawSlot.ofCode owner (rawSlot checked (ChildOccurrence.ofCode owner index)).code).edge checked = _
    rewrite [RawSlot.ofCode_code, rawSlot_edge]
    rfl
  rewrite [source] at perm
  exact perm

/-- Flattening forward/reverse rows gives the actual paired edge word. -/
private theorem pairedEdges_eq : ∀ edges : List (Stokes.OrientedEdge (vertexCount' owner)),
    (edges.map (fun edge => [edge, edge.reverse])).flatten = Stokes.pairedEdgeOccurrences edges
  | [] => rfl
  | edge :: edges => congrArg (fun tail => edge :: edge.reverse :: tail) (pairedEdges_eq edges)

/-- The existing row-major block and finite product encode the same two indices. -/
private theorem block_eq_mkDivMod {rows width : Nat} (row : Fin rows) (column : Fin width) :
    block row column = Fin.mkDivMod row column := by
  apply Fin.ext
  change row.val * width + column.val = width * row.val + column.val
  rewrite [Nat.mul_comm row.val width]
  rfl

/-- The coded target-slot word is the displayed boundary followed by the paired internal bank. -/
theorem slotEdgeWord_eq {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    slotEdgeWord checked = boundaryEdges checked ++ Stokes.pairedEdgeOccurrences (internalEdges checked) := by
  let values (index : Fin (refinedSlotCount owner)) := (RawSlot.ofCode owner index).edge checked
  have first : List.ofFn (fun index : Fin (refinedBoundaryCount owner) =>
      values (index.castLE (Nat.le_add_right (refinedBoundaryCount owner) (refinedInternalCount owner * 2)))) =
      boundaryEdges checked := by
    apply OfFn.Basic.ofFn_congr
    intro index
    rfl
  have rows := OfFn.Basic.ofFn_blocks (fun index : Fin (refinedInternalCount owner * 2) =>
    values (Fin.natAdd (refinedBoundaryCount owner) index))
  have each : List.ofFn (fun row : Fin (refinedInternalCount owner) =>
      List.ofFn (fun column : Fin 2 => values (Fin.natAdd (refinedBoundaryCount owner) (block row column)))) =
      List.ofFn (fun row : Fin (refinedInternalCount owner) =>
        [internalEdge checked row, (internalEdge checked row).reverse]) := by
    apply OfFn.Basic.ofFn_congr
    intro row
    rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.ofFn_zero,
      block_eq_mkDivMod, block_eq_mkDivMod]
    change [internalEdge checked row,
      (RawSlot.ofCode owner (Fin.natAdd (refinedBoundaryCount owner) (Fin.mkDivMod row 1))).edge checked] = _
    rewrite [internalEdge_reverse]
    rfl
  have paired : (List.ofFn (fun row : Fin (refinedInternalCount owner) =>
      [internalEdge checked row, (internalEdge checked row).reverse])).flatten =
      Stokes.pairedEdgeOccurrences (internalEdges checked) := by
    have mapped : (internalEdges checked).map (fun edge => [edge, edge.reverse]) =
        List.ofFn (fun row : Fin (refinedInternalCount owner) =>
          [internalEdge checked row, (internalEdge checked row).reverse]) := by
      unfold internalEdges
      rewrite [OfFn.Basic.map_ofFn]
      rfl
    rewrite [← mapped]
    exact pairedEdges_eq (internalEdges checked)
  change List.ofFn values = _
  exact (OfFn.Basic.ofFn_add (function := values)).trans
    (congrArg₂ List.append first (rows.trans ((congrArg List.flatten each).trans paired)))

/-- The actual refined face-edge word reorders into its displayed boundary and internal pairs. -/
theorem edgeReordering {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences (faces checked))
      (boundaryEdges checked ++ Stokes.pairedEdgeOccurrences (internalEdges checked)) := by
  have perm := edgeWords_perm checked
  rewrite [childEdgeWord_eq, slotEdgeWord_eq] at perm
  exact Stokes.EdgeReordering.ofPermutation perm

/-- The refined triangulation with its actual child faces and ordered edge banks.

Its incidence is derived from the explicit occurrence bijection and oriented
edge readbacks, including repeated endpoint labels.
-/
@[expose] def triangulation {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    Stokes.Triangulation (vertexCount' owner) (childCount owner) where
  faces := faces checked
  boundary := boundaryEdges checked
  internalEdges := internalEdges checked
  incidence := edgeReordering checked

/-- The target slot bound is the exact original boundary-first refined slot count. -/
theorem triangulation_slotCount {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    slotCount (triangulation checked) = refinedSlotCount owner := by
  change (boundaryEdges checked).length + (internalEdges checked).length * 2 = refinedSlotCount owner
  rewrite [boundaryEdges_length, internalEdges_length]
  rfl

/-- Map each actual child face-edge index to its retained refined slot code. -/
@[expose] def targetSlots {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (childCount owner * 3)) : Fin (slotCount (triangulation checked)) :=
  Fin.cast (triangulation_slotCount checked).symm ((slotBijection checked).forward index)

/-- Map each actual refined slot back to its original child face-edge index. -/
@[expose] def targetCorners {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (slotCount (triangulation checked))) : Fin (childCount owner * 3) :=
  (slotBijection checked).backward (Fin.cast (triangulation_slotCount checked) index)

/-- The target gluing materializes the explicit occurrence maps on the refined triangulation. -/
@[expose] def targetGluing {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    Gluing (triangulation checked) := Gluing.ofMaps (targetSlots checked) (targetCorners checked)

/-- The target gluing's cached forward table reads the original explicit slot map. -/
theorem targetGluing_slots {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (childCount owner * 3)) : (targetGluing checked).slots index = targetSlots checked index :=
  Gluing.ofMaps_slots (targetSlots checked) (targetCorners checked) index

/-- The target gluing's cached backward table reads the original explicit child map. -/
theorem targetGluing_corners {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (slotCount (triangulation checked))) :
    (targetGluing checked).corners index = targetCorners checked index :=
  Gluing.ofMaps_corners (targetSlots checked) (targetCorners checked) index

/-- The retained target gluing maps recover each child face-edge occurrence. -/
theorem targetGluing_cornerInverse {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (childCount owner * 3)) : (targetGluing checked).CornerInverse index := by
  change (Gluing.ofMaps (targetSlots checked) (targetCorners checked)).corners
    ((Gluing.ofMaps (targetSlots checked) (targetCorners checked)).slots index) = index
  rewrite [Gluing.ofMaps_slots, Gluing.ofMaps_corners]
  change (slotBijection checked).backward
    (Fin.cast (triangulation_slotCount checked)
      (Fin.cast (triangulation_slotCount checked).symm ((slotBijection checked).forward index))) = index
  have castBack (value : Fin (refinedSlotCount owner)) :
      Fin.cast (triangulation_slotCount checked) (Fin.cast (triangulation_slotCount checked).symm value) = value := by
    apply Fin.ext
    rfl
  rewrite [castBack, (slotBijection checked).backward_forward]
  rfl

/-- The retained target gluing maps recover each refined boundary or internal slot. -/
theorem targetGluing_slotInverse {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (slotCount (triangulation checked))) : (targetGluing checked).SlotInverse index := by
  change (Gluing.ofMaps (targetSlots checked) (targetCorners checked)).slots
    ((Gluing.ofMaps (targetSlots checked) (targetCorners checked)).corners index) = index
  rewrite [Gluing.ofMaps_corners, Gluing.ofMaps_slots]
  change Fin.cast (triangulation_slotCount checked).symm
    ((slotBijection checked).forward ((slotBijection checked).backward
      (Fin.cast (triangulation_slotCount checked) index))) = index
  rewrite [(slotBijection checked).forward_backward]
  apply Fin.ext
  rfl

/-- The target corner code reads the same actual child-face edge as the retained occurrence code. -/
theorem targetCorner_edge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (childCount owner * 3)) :
    (Corner.ofCode (triangulation checked) index).edge = (ChildOccurrence.ofCode owner index).edge checked := by
  have each (face : Fin (childCount owner)) (position : Fin 3) :
      (Corner.ofCode (triangulation checked) (block face position)).edge =
        (ChildOccurrence.ofCode owner (block face position)).edge checked := by
    have code : (⟨face, position⟩ : Corner (triangulation checked)).code = block face position := by
      apply Fin.ext
      rfl
    rewrite [← code, Corner.ofCode_code]
    have retained : (⟨face, position⟩ : Corner (triangulation checked)).code = block face position := code
    rewrite [retained, childOccurrence_ofCode_block]
    have faceEq : child (parentCorner face) (boolIndex (indexBool (childSide face))) = face := by
      rewrite [boolIndex_indexBool, child_parentCorner]
      rfl
    have positions : position = 0 ∨ position = 1 ∨ position = 2 := by
      have bound := position.isLt
      by_cases zero : position.val = 0
      · exact .inl (Fin.ext zero)
      · by_cases one : position.val = 1
        · exact .inr (.inl (Fin.ext one))
        · exact .inr (.inr (Fin.ext (by omega0)))
    rcases positions with zero | one | two
    · cases zero
      change (⟨(faces checked face).first, (faces checked face).second⟩ :
        Stokes.OrientedEdge (vertexCount' owner)) =
        ⟨(faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).first,
          (faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).second⟩
      rewrite [faceEq]
      rfl
    · cases one
      change (⟨(faces checked face).second, (faces checked face).third⟩ :
        Stokes.OrientedEdge (vertexCount' owner)) =
        ⟨(faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).second,
          (faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).third⟩
      rewrite [faceEq]
      rfl
    · cases two
      change (⟨(faces checked face).third, (faces checked face).first⟩ :
        Stokes.OrientedEdge (vertexCount' owner)) =
        ⟨(faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).third,
          (faces checked (child (parentCorner face) (boolIndex (indexBool (childSide face))))).first⟩
      rewrite [faceEq]
      rfl
  have result := each (Purelib.Data.Fin.divNat index) (Purelib.Data.Fin.modNat index)
  rewrite [block_eq_mkDivMod, Purelib.Data.Fin.mkDivMod_divNat_modNat] at result
  exact result

/-- Each target slot reads the same oriented edge as its original raw slot code. -/
theorem targetSlot_edge_raw {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (slot : Slot (triangulation checked)) :
    slot.edge = (RawSlot.ofCode owner (Fin.cast (triangulation_slotCount checked) slot.code)).edge checked := by
  cases slot with
  | boundary index =>
      let position : Fin (refinedBoundaryCount owner) := Fin.cast (boundaryEdges_length checked) index
      have codeEq : Fin.cast (triangulation_slotCount checked)
          (Slot.boundary index : Slot (triangulation checked)).code =
          Fin.castAdd (refinedInternalCount owner * 2) position := by
        apply Fin.ext
        rfl
      rewrite [codeEq]
      change (List.ofFn (boundaryEdge checked))[index.val]'index.isLt = boundaryEdge checked position
      exact OfFn.Basic.getElem_ofFn (boundaryEdge checked) position index.isLt
  | interior index reversed =>
      let position : Fin (refinedInternalCount owner) := Fin.cast (internalEdges_length checked) index
      have codeEq : Fin.cast (triangulation_slotCount checked)
          (Slot.interior index reversed : Slot (triangulation checked)).code =
          Fin.natAdd (refinedBoundaryCount owner) (Fin.mkDivMod position (if reversed then 1 else 0)) := by
        cases reversed
        · apply Fin.ext
          change (boundaryEdges checked).length + (index.val * 2 + 0) =
            refinedBoundaryCount owner + (2 * index.val + 0)
          rewrite [boundaryEdges_length]
          omega0
        · apply Fin.ext
          change (boundaryEdges checked).length + (index.val * 2 + 1) =
            refinedBoundaryCount owner + (2 * index.val + 1)
          rewrite [boundaryEdges_length]
          omega0
      cases reversed
      · rewrite [codeEq]
        change (List.ofFn (internalEdge checked))[index.val]'index.isLt = internalEdge checked position
        exact OfFn.Basic.getElem_ofFn (internalEdge checked) position index.isLt
      · rewrite [codeEq]
        change (Slot.interior index true : Slot (triangulation checked)).edge =
          (RawSlot.ofCode owner (Fin.natAdd (refinedBoundaryCount owner) (Fin.mkDivMod position 1))).edge checked
        rewrite [internalEdge_reverse]
        change ((List.ofFn (internalEdge checked))[index.val]'index.isLt).reverse =
          (internalEdge checked position).reverse
        exact congrArg Stokes.OrientedEdge.reverse
          (OfFn.Basic.getElem_ofFn (internalEdge checked) position index.isLt)

/-- The target slot decoder reads the same oriented edge as its raw indexed occurrence. -/
theorem targetSlot_edge {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (slotCount (triangulation checked))) :
    (Slot.ofCode (triangulation checked) index).edge =
      (RawSlot.ofCode owner (Fin.cast (triangulation_slotCount checked) index)).edge checked := by
  have result := targetSlot_edge_raw checked (Slot.ofCode (triangulation checked) index)
  rewrite [Slot.code_ofCode] at result
  exact result

/-- The target gluing preserves both actual oriented endpoints at every child occurrence. -/
theorem targetGluing_endpoints {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)
    (index : Fin (childCount owner * 3)) : (targetGluing checked).CorrectEndpoints index := by
  have sameSlot : (Slot.ofCode (triangulation checked) (targetSlots checked index)).edge =
      (ChildOccurrence.ofCode owner index).edge checked := by
    rewrite [targetSlot_edge]
    change (RawSlot.ofCode owner (Fin.cast (triangulation_slotCount checked)
      (Fin.cast (triangulation_slotCount checked).symm
        (rawSlot checked (ChildOccurrence.ofCode owner index)).code))).edge checked = _
    have castBack (value : Fin (refinedSlotCount owner)) :
        Fin.cast (triangulation_slotCount checked) (Fin.cast (triangulation_slotCount checked).symm value) = value := by
      apply Fin.ext
      rfl
    rewrite [castBack, RawSlot.ofCode_code, rawSlot_edge]
    rfl
  have edgeEq := (targetCorner_edge checked index).trans sameSlot.symm
  change (Corner.ofCode (triangulation checked) index).edge.start =
      (Slot.ofCode (triangulation checked)
        ((Gluing.ofMaps (targetSlots checked) (targetCorners checked)).slots index)).edge.start ∧
    (Corner.ofCode (triangulation checked) index).edge.finish =
      (Slot.ofCode (triangulation checked)
        ((Gluing.ofMaps (targetSlots checked) (targetCorners checked)).slots index)).edge.finish
  rewrite [Gluing.ofMaps_slots]
  exact ⟨congrArg Stokes.OrientedEdge.start edgeEq, congrArg Stokes.OrientedEdge.finish edgeEq⟩

/-- The explicit target gluing is checked on the actual refined triangulation and banks. -/
theorem targetIncidence {gluing : Gluing owner} (checked : OccurrenceIncidence gluing) :
    OccurrenceIncidence (targetGluing checked) :=
  ⟨targetGluing_cornerInverse checked, targetGluing_slotInverse checked, targetGluing_endpoints checked⟩

variable {gluing : Gluing owner}

/-- Interpret a raw refined occurrence as its actual slot in the target bank. -/
@[expose] def targetRawSlot (checked : OccurrenceIncidence gluing) (raw : RawSlot owner) :
    Slot (triangulation checked) :=
  Slot.ofCode (triangulation checked) (Fin.cast (triangulation_slotCount checked).symm raw.code)

/-- The target slot of a raw spoke retains its original corner, spoke kind and orientation. -/
theorem targetRawSlot_spoke (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) (kind reversed : Bool) :
    targetRawSlot checked (.spoke corner kind reversed) =
      .interior (Fin.cast (internalEdges_length checked).symm
        (Fin.natAdd (owner.internalEdges.length * 2) (child corner (boolIndex kind)))) reversed := by
  let index : Fin (triangulation checked).internalEdges.length :=
    Fin.cast (internalEdges_length checked).symm
      (Fin.natAdd (owner.internalEdges.length * 2) (child corner (boolIndex kind)))
  have code : Fin.cast (triangulation_slotCount checked).symm
      (RawSlot.spoke corner kind reversed).code = (Slot.interior index reversed).code := by
    cases reversed
    · apply Fin.ext
      change owner.boundary.length * 2 + 2 * (owner.internalEdges.length * 2 +
        (child corner (boolIndex kind)).val) + 0 =
        (boundaryEdges checked).length + ((owner.internalEdges.length * 2 +
          (child corner (boolIndex kind)).val) * 2 + 0)
      rewrite [boundaryEdges_length]
      unfold refinedBoundaryCount
      omega0
    · apply Fin.ext
      change owner.boundary.length * 2 + 2 * (owner.internalEdges.length * 2 +
        (child corner (boolIndex kind)).val) + 1 =
        (boundaryEdges checked).length + ((owner.internalEdges.length * 2 +
          (child corner (boolIndex kind)).val) * 2 + 1)
      rewrite [boundaryEdges_length]
      unfold refinedBoundaryCount
      omega0
  unfold targetRawSlot
  rewrite [code, Slot.ofCode_code]
  rfl

/-- A raw boundary half retains its original boundary cell and selected half. -/
theorem targetRawSlot_boundary (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) (second : Bool) :
    targetRawSlot checked (.half (.boundary index) second) =
      .boundary (Fin.cast (boundaryEdges_length checked).symm (Fin.mkDivMod index (boolIndex second))) := by
  apply Slot.code_injective
  unfold targetRawSlot
  rw [Slot.code_ofCode]
  apply Fin.ext
  rfl

end Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

end
