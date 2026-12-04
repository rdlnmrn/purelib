module

public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Gluing
public import Purelib.Topology.Surface.Triangulation.Link.Occurrence
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.QuotientFreeOmega

/-! # Boundary midpoint link in the occurrence refinement

The two corners retain the original boundary cell and its checked corner,
including when distinct edge cells have equal endpoint labels.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- The retained target incidence reads the raw slot assigned to an actual child occurrence. -/
theorem target_slot_child (checked : OccurrenceIncidence gluing) (occurrence : ChildOccurrence owner) :
    (targetIncidence checked).slot ⟨occurrence.childFace, occurrence.position⟩ =
      targetRawSlot checked (rawSlot checked occurrence) := by
  unfold OccurrenceIncidence.slot targetRawSlot
  rw [targetGluing_slots]
  unfold targetSlots slotBijection
  have same : (⟨occurrence.childFace, occurrence.position⟩ : Corner (triangulation checked)).code =
      occurrence.code := by
    apply Fin.ext
    change occurrence.childFace.val * 3 + occurrence.position.val =
      3 * occurrence.childFace.val + occurrence.position.val
    rw [Nat.mul_comm]
  rw [same]
  change Slot.ofCode (triangulation checked) (Fin.cast (triangulation_slotCount checked).symm
    (rawSlot checked (ChildOccurrence.ofCode owner occurrence.code)).code) = _
  rw [ChildOccurrence.ofCode_code]

/-- The original corner matched to a boundary-cell occurrence. -/
@[expose] def boundaryCorner (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) : Corner owner :=
  checked.corner (.boundary index)

/-- The first midpoint corner in the first child of the original boundary corner. -/
@[expose] def boundaryMidpointFirst (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) : Corner (triangulation checked) :=
  ⟨child (boundaryCorner checked index) 0, 1⟩

/-- The second midpoint corner in the second child of the same original corner. -/
@[expose] def boundaryMidpointSecond (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) : Corner (triangulation checked) :=
  ⟨child (boundaryCorner checked index) 1, 0⟩

/-- The two actual child corners in successor order form the submitted boundary path. -/
@[expose] def boundaryMidpointOrder (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) : LinkOrder (triangulation checked) :=
  .path [boundaryMidpointFirst checked index, boundaryMidpointSecond checked index]

/-- The selected original corner retains the exact original boundary slot. -/
theorem boundaryCorner_slot (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    checked.slot (boundaryCorner checked index) = .boundary index :=
  checked.slot_corner (.boundary index)

/-- The first child corner reads the midpoint of the original boundary cell. -/
theorem boundaryMidpointFirst_vertex (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (boundaryMidpointFirst checked index).vertex = midpoint (.boundary index) := by
  change (faces checked (child (boundaryCorner checked index) 0)).second = _
  rw [faces_first]
  change midpoint (checked.slot (boundaryCorner checked index)).cell = _
  rw [boundaryCorner_slot]
  rfl

/-- The second child corner reads the same original boundary-cell midpoint. -/
theorem boundaryMidpointSecond_vertex (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (boundaryMidpointSecond checked index).vertex = midpoint (.boundary index) := by
  change (faces checked (child (boundaryCorner checked index) 1)).first = _
  rw [faces_second]
  change midpoint (checked.slot (boundaryCorner checked index)).cell = _
  rw [boundaryCorner_slot]
  rfl

/-- The two selected child corners are distinct occurrences. -/
theorem boundaryMidpointFirst_ne_second (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    boundaryMidpointFirst checked index ≠ boundaryMidpointSecond checked index := by
  intro same
  have positions := congrArg Corner.position same
  exact (by decide : (1 : Fin 3) ≠ 0) positions

/-- The submitted path has an actual corner. -/
theorem boundaryMidpointOrder_nonempty (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (boundaryMidpointOrder checked index).corners ≠ [] := by
  intro impossible
  cases impossible

/-- The submitted path contains no repeated corner occurrence. -/
theorem boundaryMidpointOrder_unique (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (boundaryMidpointOrder checked index).corners.Nodup := by
  apply List.Pairwise.cons
  · intro value member
    cases member with
    | head => exact boundaryMidpointFirst_ne_second checked index
    | tail _ impossible => cases impossible
  · apply List.Pairwise.cons
    · intro value impossible
      cases impossible
    · exact List.Pairwise.nil

/-- Each submitted corner lies at the retained original boundary-cell midpoint. -/
theorem boundaryMidpointOrder_atVertex (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) (position : Fin (boundaryMidpointOrder checked index).corners.length) :
    (boundaryMidpointOrder checked index).AtVertex (midpoint (.boundary index)) position := by
  change Fin 2 at position
  have bound : position.val < 2 := position.isLt
  by_cases zero : position.val = 0
  · have same : position = 0 := Fin.ext zero
    cases same
    exact boundaryMidpointFirst_vertex checked index
  · have same : position = 1 := Fin.ext (by omega0)
    cases same
    exact boundaryMidpointSecond_vertex checked index

/-- The outgoing edge of the first midpoint corner is the forward midpoint spoke. -/
theorem boundaryMidpointFirst_slot (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (targetIncidence checked).slot (boundaryMidpointFirst checked index) =
      targetRawSlot checked (.spoke (boundaryCorner checked index) true false) := by
  change (targetIncidence checked).slot
    ⟨(⟨boundaryCorner checked index, false, 1⟩ : ChildOccurrence owner).childFace, 1⟩ = _
  rw [target_slot_child]
  rfl

/-- The previous edge of the second midpoint corner is the reverse midpoint spoke. -/
theorem boundaryMidpointSecond_previous_slot (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (targetIncidence checked).slot (boundaryMidpointSecond checked index).previous =
      targetRawSlot checked (.spoke (boundaryCorner checked index) true true) := by
  change (targetIncidence checked).slot
    ⟨(⟨boundaryCorner checked index, true, 2⟩ : ChildOccurrence owner).childFace, 2⟩ = _
  rw [target_slot_child]
  rfl

/-- The first midpoint corner crosses its retained spoke to the second child corner. -/
theorem boundaryMidpoint_successor (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (targetIncidence checked).successor (boundaryMidpointFirst checked index) =
      some (boundaryMidpointSecond checked index) := by
  let cell := Fin.cast (internalEdges_length checked).symm
    (Fin.natAdd (owner.internalEdges.length * 2) (child (boundaryCorner checked index) (boolIndex true)))
  have first : (targetIncidence checked).slot (boundaryMidpointFirst checked index) = .interior cell false := by
    rw [boundaryMidpointFirst_slot, targetRawSlot_spoke]
    rfl
  have second : (targetIncidence checked).slot (boundaryMidpointSecond checked index).previous =
      .interior cell true := by
    rw [boundaryMidpointSecond_previous_slot, targetRawSlot_spoke]
    rfl
  unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
  rw [first]
  change some ((targetIncidence checked).corner (.interior cell true)).next = _
  rw [← second, (targetIncidence checked).corner_slot, Corner.next_previous]


/-- The incoming edge at the first corner is the first half of the original boundary cell. -/
theorem boundaryMidpointFirst_previous_slot (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (targetIncidence checked).slot (boundaryMidpointFirst checked index).previous =
      targetRawSlot checked (.half (.boundary index) false) := by
  change (targetIncidence checked).slot
    ⟨(⟨boundaryCorner checked index, false, 0⟩ : ChildOccurrence owner).childFace, 0⟩ = _
  rw [target_slot_child]
  unfold rawSlot
  rw [boundaryCorner_slot]
  rfl

/-- The outgoing edge at the second corner is the second half of the original boundary cell. -/
theorem boundaryMidpointSecond_slot (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (targetIncidence checked).slot (boundaryMidpointSecond checked index) =
      targetRawSlot checked (.half (.boundary index) true) := by
  change (targetIncidence checked).slot
    ⟨(⟨boundaryCorner checked index, true, 0⟩ : ChildOccurrence owner).childFace, 0⟩ = _
  rw [target_slot_child]
  unfold rawSlot
  rw [boundaryCorner_slot]
  rfl

/-- Both endpoint steps are absent at the original boundary cell's two halves. -/
theorem boundaryMidpoint_endpoints (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (targetIncidence checked).predecessor (boundaryMidpointFirst checked index) = none ∧
      (targetIncidence checked).successor (boundaryMidpointSecond checked index) = none := by
  constructor
  · unfold OccurrenceIncidence.predecessor OccurrenceIncidence.mate
    rw [boundaryMidpointFirst_previous_slot, targetRawSlot_boundary]
    rfl
  · unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
    rw [boundaryMidpointSecond_slot, targetRawSlot_boundary]
    rfl

/-- A corner selecting a boundary midpoint is the original corner of that same cell. -/
theorem boundaryCorner_of_midpoint (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) (corner : Corner owner)
    (same : cornerMidpoint checked corner = midpoint (.boundary index)) :
    corner = boundaryCorner checked index := by
  have cell := midpoint_injective (checked.slot corner).cell (.boundary index) same
  cases located : checked.slot corner with
  | boundary selected =>
      rw [located] at cell
      have equal : selected = index := EdgeCell.boundary.inj cell
      have recovered := checked.corner_slot corner
      rw [located, equal] at recovered
      exact recovered.symm
  | interior selected reversed =>
      rw [located] at cell
      cases cell

/-- Only the second corner of a first child can read the selected boundary midpoint. -/
theorem firstChild_at_boundaryMidpoint (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) (corner : Corner owner) (position : Fin 3)
    (same : (⟨child corner 0, position⟩ : Corner (triangulation checked)).vertex =
      midpoint (.boundary index)) :
    (⟨child corner 0, position⟩ : Corner (triangulation checked)) = boundaryMidpointFirst checked index := by
  have bound := position.isLt
  by_cases zero : position.val = 0
  · have equal : position = 0 := Fin.ext zero
    cases equal
    change (faces checked (child corner 0)).first = _ at same
    rw [faces_first] at same
    exact False.elim (vertex_ne_midpoint _ _ same)
  · by_cases one : position.val = 1
    · have equal : position = 1 := Fin.ext one
      cases equal
      change (faces checked (child corner 0)).second = _ at same
      rw [faces_first] at same
      have original := boundaryCorner_of_midpoint checked index corner same
      cases original
      rfl
    · have equal : position = 2 := Fin.ext (by omega0)
      cases equal
      change (faces checked (child corner 0)).third = _ at same
      rw [faces_first] at same
      exact False.elim (midpoint_ne_center _ _ same.symm)

/-- Only the first corner of a second child can read the selected boundary midpoint. -/
theorem secondChild_at_boundaryMidpoint (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) (corner : Corner owner) (position : Fin 3)
    (same : (⟨child corner 1, position⟩ : Corner (triangulation checked)).vertex =
      midpoint (.boundary index)) :
    (⟨child corner 1, position⟩ : Corner (triangulation checked)) = boundaryMidpointSecond checked index := by
  have bound := position.isLt
  by_cases zero : position.val = 0
  · have equal : position = 0 := Fin.ext zero
    cases equal
    change (faces checked (child corner 1)).first = _ at same
    rw [faces_second] at same
    have original := boundaryCorner_of_midpoint checked index corner same
    cases original
    rfl
  · by_cases one : position.val = 1
    · have equal : position = 1 := Fin.ext one
      cases equal
      change (faces checked (child corner 1)).second = _ at same
      rw [faces_second] at same
      exact False.elim (vertex_ne_midpoint _ _ same)
    · have equal : position = 2 := Fin.ext (by omega0)
      cases equal
      change (faces checked (child corner 1)).third = _ at same
      rw [faces_second] at same
      exact False.elim (midpoint_ne_center _ _ same.symm)

/-- Every target corner at this boundary midpoint is one of its two actual child occurrences. -/
theorem boundaryMidpoint_exhaustive (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) (corner : Corner (triangulation checked))
    (same : corner.vertex = midpoint (.boundary index)) :
    corner = boundaryMidpointFirst checked index ∨ corner = boundaryMidpointSecond checked index := by
  rcases corner with ⟨face, position⟩
  have recovered := child_parentCorner face
  have bound := (childSide face).isLt
  by_cases zero : (childSide face).val = 0
  · have side : childSide face = 0 := Fin.ext zero
    rw [side] at recovered
    have cornerEq := congrArg (fun f => (⟨f, position⟩ : Corner (triangulation checked))) recovered
    have reading := (congrArg Corner.vertex cornerEq).trans same
    exact Or.inl (cornerEq.symm.trans (firstChild_at_boundaryMidpoint checked index _ position reading))
  · have side : childSide face = 1 := Fin.ext (by omega0)
    rw [side] at recovered
    have cornerEq := congrArg (fun f => (⟨f, position⟩ : Corner (triangulation checked))) recovered
    have reading := (congrArg Corner.vertex cornerEq).trans same
    exact Or.inr (cornerEq.symm.trans (secondChild_at_boundaryMidpoint checked index _ position reading))

/-- Every target corner at the original boundary midpoint occurs in the submitted path. -/
theorem boundaryMidpointOrder_covered (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) (position : Fin (childCount owner * 3)) :
    (boundaryMidpointOrder checked index).Covered (midpoint (.boundary index)) position := by
  intro same
  cases boundaryMidpoint_exhaustive checked index (Corner.ofCode (triangulation checked) position) same with
  | inl first =>
      rw [first]
      exact List.Mem.head _
  | inr second =>
      rw [second]
      exact List.Mem.tail _ (List.Mem.head _)

/-- Every adjacent pair in the midpoint path follows the actual target successor. -/
theorem boundaryMidpointOrder_adjacent (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) (position : Fin (boundaryMidpointOrder checked index).corners.length) :
    (targetIncidence checked).Adjacent (boundaryMidpointOrder checked index) position := by
  change Fin 2 at position
  have bound := position.isLt
  by_cases zero : position.val = 0
  · have equal : position = 0 := Fin.ext zero
    cases equal
    change (targetIncidence checked).successor (boundaryMidpointFirst checked index) =
      some (boundaryMidpointSecond checked index)
    exact boundaryMidpoint_successor checked index
  · have equal : position = 1 := Fin.ext (by omega0)
    cases equal
    exact True.intro

/-- The two submitted endpoints have absent incoming and outgoing target steps. -/
theorem boundaryMidpointOrder_endpoints (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (targetIncidence checked).Endpoints (boundaryMidpointOrder checked index) :=
  boundaryMidpoint_endpoints checked index

/-- The original boundary-cell midpoint has its actual exhaustive two-corner path link.

The order and every step use the same target gluing constructed from the
original checked occurrence incidence, retaining the original cell position.
-/
theorem boundaryMidpointLink (checked : OccurrenceIncidence gluing)
    (index : Fin owner.boundary.length) :
    (targetIncidence checked).VertexLink (midpoint (.boundary index)) (boundaryMidpointOrder checked index) :=
  ⟨boundaryMidpointOrder_nonempty checked index, boundaryMidpointOrder_unique checked index,
    boundaryMidpointOrder_atVertex checked index, boundaryMidpointOrder_covered checked index,
    boundaryMidpointOrder_adjacent checked index, boundaryMidpointOrder_endpoints checked index⟩

end Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

end
