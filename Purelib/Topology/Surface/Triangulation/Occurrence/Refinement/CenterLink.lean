module

public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Gluing
public import Purelib.Topology.Surface.Triangulation.Link.Occurrence
import Purelib.Data.List.Nodup
import Purelib.Data.List.Map
import Purelib.Data.Fin.Cases
import Purelib.Tactic.QuotientFreeOmega

/-! # Face-center occurrences in the six-child refinement

Each original face contributes six distinct child corners at its retained center.
The order follows the actual crossing orientation of the refined spoke slots.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} (checked : OccurrenceIncidence gluing)

/-- The center corner of one actual child of an original corner. -/
@[expose] def centerCorner (corner : Corner owner) (side : Fin 2) : Corner (triangulation checked) :=
  ⟨child corner side, 2⟩

/-- The six original corner positions and child sides in successor order. -/
@[expose] def centerPositions : List (Fin 3 × Fin 2) :=
  [(0, 0), (2, 1), (2, 0), (1, 1), (1, 0), (0, 1)]

/-- The six child corners in the direction of the retained occurrence successor. -/
@[expose] def centerOrder (face : Fin faceCount) : LinkOrder (triangulation checked) :=
  LinkOrder.cycle (centerPositions.map fun entry => centerCorner checked ⟨face, entry.1⟩ entry.2)

/-- Either child corner reads the original face's center. -/
theorem centerCorner_vertex (corner : Corner owner) (side : Fin 2) :
    (centerCorner checked corner side).vertex = center corner.face := by
  have sideCases : side = 0 ∨ side = 1 := (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side
  rcases sideCases with zero | one
  · cases zero
    change (faces checked (child corner 0)).third = center corner.face
    rw [faces_first]
  · cases one
    change (faces checked (child corner 1)).third = center corner.face
    rw [faces_second]

/-- Equal center corners retain both the original corner and child side. -/
theorem centerCorner_injective (left right : Corner owner) (a b : Fin 2)
    (same : centerCorner checked left a = centerCorner checked right b) : left = right ∧ a = b := by
  have childEq : child left a = child right b := congrArg Corner.face same
  exact ⟨(parentCorner_child left a).symm.trans
      ((congrArg parentCorner childEq).trans (parentCorner_child right b)),
    (childSide_child left a).symm.trans ((congrArg childSide childEq).trans (childSide_child right b))⟩

/-- The submitted center order is nonempty and contains no repeated child occurrence. -/
theorem centerOrder_nonempty (face : Fin faceCount) : (centerOrder checked face).corners ≠ [] := by
  intro impossible
  cases impossible

/-- Distinct position-side pairs retain distinct child corner occurrences. -/
theorem centerOrder_unique (face : Fin faceCount) : (centerOrder checked face).corners.Nodup := by
  apply Purelib.Data.List.Nodup.nodup_map_of_injective
  · intro left right same
    have equal := centerCorner_injective checked ⟨face, left.1⟩ ⟨face, right.1⟩ left.2 right.2 same
    apply Prod.ext
    · exact congrArg Corner.position equal.1
    · exact equal.2
  · decide

/-- Every retained entry of the center order reads the specified face center. -/
theorem centerOrder_atVertex (face : Fin faceCount) (index : Fin (centerOrder checked face).corners.length) :
    (centerOrder checked face).AtVertex (center face) index := by
  have member := List.getElem_mem (l := (centerOrder checked face).corners) index.isLt
  change (centerOrder checked face).corners[index.val]'index.isLt ∈
    centerPositions.map (fun entry => centerCorner checked ⟨face, entry.1⟩ entry.2) at member
  obtain ⟨entry, _, equal⟩ := Purelib.Data.List.Map.mem_map.mp member
  change ((centerOrder checked face).corners[index.val]'index.isLt).vertex = center face
  rw [← equal]
  exact centerCorner_vertex checked ⟨face, entry.1⟩ entry.2

/-- An occurrence at a face center is the third corner of a child of that original face. -/
theorem center_fiber (face : Fin faceCount) (corner : Corner (triangulation checked))
    (incident : corner.vertex = center face) :
    corner.position = 2 ∧ parentFace corner.face = face := by
  cases corner with
  | mk childFace position =>
    let original := parentCorner childFace
    let side := childSide childFace
    have childEq : child original side = childFace := child_parentCorner childFace
    have sides : side = 0 ∨ side = 1 := (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side
    rcases Purelib.Data.Fin.Cases.three position with zero | one | two
    · cases zero
      rcases sides with sideEq | sideEq
      · rw [← childEq, sideEq] at incident
        change (faces checked (child original 0)).first = center face at incident
        rw [faces_first] at incident
        exact False.elim (center_ne_vertex face original.vertex incident.symm)
      · rw [← childEq, sideEq] at incident
        change (faces checked (child original 1)).first = center face at incident
        rw [faces_second] at incident
        exact False.elim (midpoint_ne_center _ face incident)
    · cases one
      rcases sides with sideEq | sideEq
      · rw [← childEq, sideEq] at incident
        change (faces checked (child original 0)).second = center face at incident
        rw [faces_first] at incident
        exact False.elim (midpoint_ne_center _ face incident)
      · rw [← childEq, sideEq] at incident
        change (faces checked (child original 1)).second = center face at incident
        rw [faces_second] at incident
        exact False.elim (center_ne_vertex face original.next.vertex incident.symm)
    · cases two
      constructor
      · rfl
      · rcases sides with sideEq | sideEq
        · rw [← childEq, sideEq] at incident
          change (faces checked (child original 0)).third = center face at incident
          rw [faces_first] at incident
          exact center_injective original.face face incident
        · rw [← childEq, sideEq] at incident
          change (faces checked (child original 1)).third = center face at incident
          rw [faces_second] at incident
          exact center_injective original.face face incident

/-- The six listed corners exhaust the actual target occurrences at the face center. -/
theorem centerOrder_covered (face : Fin faceCount) (index : Fin (childCount owner * 3)) :
    (centerOrder checked face).Covered (center face) index := by
  intro incident
  let corner := Corner.ofCode (triangulation checked) index
  have fiber := center_fiber checked face corner incident
  let original := parentCorner corner.face
  let side := childSide corner.face
  have faceEq : original.face = face := fiber.2
  apply Purelib.Data.List.Map.mem_map.mpr
  refine ⟨(original.position, side), ?_, ?_⟩
  · have sides : side = 0 ∨ side = 1 := (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side
    rcases Purelib.Data.Fin.Cases.three original.position with zero | one | two
    · rcases sides with sideEq | sideEq
      · rw [zero, sideEq]; exact .head _
      · rw [zero, sideEq]; exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    · rcases sides with sideEq | sideEq
      · rw [one, sideEq]; exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
      · rw [one, sideEq]; exact .tail _ (.tail _ (.tail _ (.head _)))
    · rcases sides with sideEq | sideEq
      · rw [two, sideEq]; exact .tail _ (.tail _ (.head _))
      · rw [two, sideEq]; exact .tail _ (.head _)
  · apply Corner.ext
    · change child (⟨face, original.position⟩ : Corner owner) side = corner.face
      have originalEq : (⟨face, original.position⟩ : Corner owner) = original :=
        Corner.ext faceEq.symm rfl
      rw [originalEq, child_parentCorner]
    · exact fiber.1.symm

/-- The actual target slot of an original corner spoke and orientation. -/
@[expose] def targetSpoke (corner : Corner owner) (midpoint reversed : Bool) : Slot (triangulation checked) :=
  .interior (Fin.cast (internalEdges_length checked).symm
    (Fin.natAdd (owner.internalEdges.length * 2) (child corner (boolIndex midpoint)))) reversed

/-- The target spoke slot has the same code as the retained raw spoke. -/
theorem targetSpoke_code (corner : Corner owner) (midpoint reversed : Bool) :
    Fin.cast (triangulation_slotCount checked) (targetSpoke checked corner midpoint reversed).code =
      (RawSlot.spoke corner midpoint reversed).code := by
  cases reversed
  · apply Fin.ext
    change (boundaryEdges checked).length +
      ((owner.internalEdges.length * 2 + (child corner (boolIndex midpoint)).val) * 2 + 0) =
      refinedBoundaryCount owner + (2 * (owner.internalEdges.length * 2 +
        (child corner (boolIndex midpoint)).val) + 0)
    rw [boundaryEdges_length]
    omega0
  · apply Fin.ext
    change (boundaryEdges checked).length +
      ((owner.internalEdges.length * 2 + (child corner (boolIndex midpoint)).val) * 2 + 1) =
      refinedBoundaryCount owner + (2 * (owner.internalEdges.length * 2 +
        (child corner (boolIndex midpoint)).val) + 1)
    rw [boundaryEdges_length]
    omega0

/-- The target slot table assigns each coded child occurrence its retained raw slot. -/
theorem targetSlot_occurrence (occurrence : ChildOccurrence owner) :
    (targetIncidence checked).slot (Corner.ofCode (triangulation checked) occurrence.code) =
      Slot.ofCode (triangulation checked)
        (Fin.cast (triangulation_slotCount checked).symm (rawSlot checked occurrence).code) := by
  unfold OccurrenceIncidence.slot
  rw [Corner.code_ofCode, targetGluing_slots]
  change Slot.ofCode (triangulation checked) (Fin.cast (triangulation_slotCount checked).symm
    (rawSlot checked (ChildOccurrence.ofCode owner occurrence.code)).code) = _
  rw [ChildOccurrence.ofCode_code]

/-- The target corner table reads the raw spoke's original child occurrence. -/
theorem targetCorner_spoke (corner : Corner owner) (midpoint reversed : Bool) :
    (targetIncidence checked).corner (targetSpoke checked corner midpoint reversed) =
      Corner.ofCode (triangulation checked) (rawCorner checked (.spoke corner midpoint reversed)).code := by
  unfold OccurrenceIncidence.corner
  rw [targetGluing_corners]
  change Corner.ofCode (triangulation checked)
    (rawCorner checked (RawSlot.ofCode owner
      (Fin.cast (triangulation_slotCount checked) (targetSpoke checked corner midpoint reversed).code))).code = _
  rw [targetSpoke_code, RawSlot.ofCode_code]

/-- The raw child code decodes to the corresponding actual target corner. -/
theorem childOccurrence_corner (corner : Corner owner) (side : Bool) (position : Fin 3) :
    Corner.ofCode (triangulation checked) (ChildOccurrence.mk corner side position).code =
      ⟨child corner (boolIndex side), position⟩ := by
  have code : (ChildOccurrence.mk corner side position).code =
      (⟨child corner (boolIndex side), position⟩ : Corner (triangulation checked)).code := by
    apply Fin.ext
    change 3 * (child corner (boolIndex side)).val + position.val =
      (child corner (boolIndex side)).val * 3 + position.val
    omega0
  rw [code, Corner.ofCode_code]

/-- The outgoing edge at a center corner is the reverse of its retained spoke. -/
theorem centerCorner_slot (corner : Corner owner) (side : Bool) :
    (targetIncidence checked).slot (centerCorner checked corner (boolIndex side)) =
      targetSpoke checked corner side true := by
  have occurrence := targetSlot_occurrence checked ⟨corner, side, 2⟩
  rw [childOccurrence_corner] at occurrence
  change (targetIncidence checked).slot (centerCorner checked corner (boolIndex side)) = _ at occurrence
  rw [occurrence]
  have rawEq : rawSlot checked ⟨corner, side, 2⟩ = .spoke corner side true := by
    cases side <;> rfl
  rw [rawEq]
  have code : Fin.cast (triangulation_slotCount checked).symm
      (RawSlot.spoke corner side true).code = (targetSpoke checked corner side true).code := by
    apply Fin.ext
    exact (congrArg Fin.val (targetSpoke_code checked corner side true)).symm
  rw [code, Slot.ofCode_code]

/-- Crossing a first child's outgoing center spoke reaches the preceding corner's second child. -/
theorem center_successor_first (corner : Corner owner) :
    (targetIncidence checked).successor (centerCorner checked corner 0) =
      some (centerCorner checked corner.previous 1) := by
  unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
  rw [show (targetIncidence checked).slot (centerCorner checked corner 0) =
    targetSpoke checked corner false true from centerCorner_slot checked corner false]
  change some (((targetIncidence checked).corner (targetSpoke checked corner false false)).next) = _
  rw [targetCorner_spoke]
  change some ((Corner.ofCode (triangulation checked)
    (ChildOccurrence.mk corner.previous true 1).code).next) = _
  rw [childOccurrence_corner]
  rfl

/-- Crossing a second child's outgoing center spoke reaches the first child of the same corner. -/
theorem center_successor_second (corner : Corner owner) :
    (targetIncidence checked).successor (centerCorner checked corner 1) =
      some (centerCorner checked corner 0) := by
  unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
  rw [show (targetIncidence checked).slot (centerCorner checked corner 1) =
    targetSpoke checked corner true true from centerCorner_slot checked corner true]
  change some (((targetIncidence checked).corner (targetSpoke checked corner true false)).next) = _
  rw [targetCorner_spoke]
  change some ((Corner.ofCode (triangulation checked)
    (ChildOccurrence.mk corner false 1).code).next) = _
  rw [childOccurrence_corner]
  rfl

/-- Every adjacent pair of the center order follows the actual target successor. -/
theorem centerOrder_adjacent (face : Fin faceCount)
    (index : Fin (centerOrder checked face).corners.length) :
    (targetIncidence checked).Adjacent (centerOrder checked face) index := by
  change Fin 6 at index
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 :=
    (by decide : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5) index
  rcases choices with eq | eq | eq | eq | eq | eq <;> cases eq
  · exact center_successor_first checked ⟨face, 0⟩
  · exact center_successor_second checked ⟨face, 2⟩
  · exact center_successor_first checked ⟨face, 2⟩
  · exact center_successor_second checked ⟨face, 1⟩
  · exact center_successor_first checked ⟨face, 1⟩
  · exact True.intro

/-- The last center corner crosses back to the first through the retained target gluing. -/
theorem centerOrder_endpoints (face : Fin faceCount) :
    (targetIncidence checked).Endpoints (centerOrder checked face) := by
  exact center_successor_second checked ⟨face, 0⟩

/-- The actual target incidence has the exhaustive six-corner cycle at each original face center. -/
theorem centerLink (face : Fin faceCount) :
    (targetIncidence checked).VertexLink (center face) (centerOrder checked face) :=
  ⟨centerOrder_nonempty checked face, centerOrder_unique checked face, centerOrder_atVertex checked face,
    centerOrder_covered checked face, centerOrder_adjacent checked face, centerOrder_endpoints checked face⟩

/-- The actual predecessor of a first child center corner is its second child. -/
theorem center_predecessor_first (corner : Corner owner) :
    (targetIncidence checked).predecessor (centerCorner checked corner 0) =
      some (centerCorner checked corner 1) :=
  (targetIncidence checked).predecessor_successor _ _ (center_successor_second checked corner)

/-- The actual predecessor of a second child center corner is the next original corner's first child. -/
theorem center_predecessor_second (corner : Corner owner) :
    (targetIncidence checked).predecessor (centerCorner checked corner 1) =
      some (centerCorner checked corner.next 0) := by
  have step := center_successor_first checked corner.next
  rw [Corner.previous_next] at step
  exact (targetIncidence checked).predecessor_successor _ _ step

end Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

end
