module

public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Gluing
public import Purelib.Topology.Surface.Triangulation.Link.Occurrence
import Purelib.Data.List.Nodup
import Purelib.Tactic.QuotientFreeOmega

/-! # Interior midpoint corner cycle

The four corners retain both oriented slots of the same original interior
edge cell, even when different cells have identical endpoints.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- The first child corner at the midpoint of an original corner's edge. -/
@[expose] def firstMidpointCorner (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) : Corner (triangulation checked) :=
  ⟨child corner 0, 1⟩

/-- The second child corner at the midpoint of an original corner's edge. -/
@[expose] def secondMidpointCorner (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) : Corner (triangulation checked) :=
  ⟨child corner 1, 0⟩

/-- The four actual child corners for an original interior cell in successor order. -/
@[expose] def interiorMidpointOrder (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length) : LinkOrder (triangulation checked) :=
  let forward := checked.corner (.interior index false)
  let reverse := checked.corner (.interior index true)
  .cycle [firstMidpointCorner checked forward, secondMidpointCorner checked forward,
    firstMidpointCorner checked reverse, secondMidpointCorner checked reverse]

/-- The first child corner reads the midpoint of the same original edge occurrence. -/
theorem firstMidpointCorner_vertex (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (firstMidpointCorner checked corner).vertex = cornerMidpoint checked corner := by
  change (faces checked (child corner 0)).second = _
  rewrite [faces_first]
  rfl

/-- The second child corner reads the midpoint of the same original edge occurrence. -/
theorem secondMidpointCorner_vertex (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (secondMidpointCorner checked corner).vertex = cornerMidpoint checked corner := by
  change (faces checked (child corner 1)).first = _
  rewrite [faces_second]
  rfl

/-- Each original oriented slot selects the midpoint of its own retained cell. -/
theorem cornerMidpoint_corner (checked : OccurrenceIncidence gluing) (slot : Slot owner) :
    cornerMidpoint checked (checked.corner slot) = midpoint slot.cell := by
  unfold cornerMidpoint
  rewrite [checked.slot_corner]
  rfl

/-- A corner at an interior cell midpoint is one of its two original oriented slots. -/
theorem cornerMidpoint_eq_interior (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) (index : Fin owner.internalEdges.length)
    (same : cornerMidpoint checked corner = midpoint (.interior index)) :
    corner = checked.corner (.interior index false) ∨
      corner = checked.corner (.interior index true) := by
  have cells := midpoint_injective (checked.slot corner).cell (.interior index) same
  have slots : checked.slot corner = .interior index false ∨
      checked.slot corner = .interior index true := by
    cases selected : checked.slot corner with
    | boundary boundary =>
        rewrite [selected] at cells
        change EdgeCell.boundary boundary = EdgeCell.interior index at cells
        cases cells
    | interior original reversed =>
        rewrite [selected] at cells
        change EdgeCell.interior original = EdgeCell.interior index at cells
        cases cells
        cases reversed
        · exact .inl rfl
        · exact .inr rfl
  rcases slots with forward | reverse
  · exact .inl ((checked.corner_slot corner).symm.trans (congrArg checked.corner forward))
  · exact .inr ((checked.corner_slot corner).symm.trans (congrArg checked.corner reverse))

/-- Every target corner retains a child of its decoded original corner. -/
theorem targetCorner_child (checked : OccurrenceIncidence gluing)
    (target : Corner (triangulation checked)) :
    target = ⟨child (parentCorner target.face) (childSide target.face), target.position⟩ := by
  apply Corner.ext
  · exact (child_parentCorner target.face).symm
  · rfl

/-- The target's cached slot is the encoded raw slot of the same child occurrence. -/
theorem targetSlot_child (checked : OccurrenceIncidence gluing)
    (corner : Corner owner) (second : Bool) (position : Fin 3) :
    (targetIncidence checked).slot ⟨child corner (boolIndex second), position⟩ =
      Slot.ofCode (triangulation checked) (Fin.cast (triangulation_slotCount checked).symm
        (rawSlot checked ⟨corner, second, position⟩).code) := by
  have code : (⟨child corner (boolIndex second), position⟩ : Corner (triangulation checked)).code =
      (⟨corner, second, position⟩ : ChildOccurrence owner).code := by
    apply Fin.ext
    change (child corner (boolIndex second)).val * 3 + position.val =
      3 * (child corner (boolIndex second)).val + position.val
    rewrite [Nat.mul_comm 3 (child corner (boolIndex second)).val]
    rfl
  unfold OccurrenceIncidence.slot
  rewrite [targetGluing_slots, code]
  change Slot.ofCode (triangulation checked) (Fin.cast (triangulation_slotCount checked).symm
    (rawSlot checked (ChildOccurrence.ofCode owner
      (⟨corner, second, position⟩ : ChildOccurrence owner).code)).code) = _
  rewrite [ChildOccurrence.ofCode_code]
  rfl

/-- The target slot of a raw interior half keeps the original cell, half and orientation. -/
theorem targetRawSlot_half (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length) (side reversed : Bool) :
    targetRawSlot checked (.half (.interior index reversed) side) =
      .interior (Fin.cast (internalEdges_length checked).symm
        (Fin.castAdd (childCount owner) (Fin.mkDivMod index (boolIndex side)))) reversed := by
  let cell : Fin (triangulation checked).internalEdges.length :=
    Fin.cast (internalEdges_length checked).symm
      (Fin.castAdd (childCount owner) (Fin.mkDivMod index (boolIndex side)))
  have code : Fin.cast (triangulation_slotCount checked).symm
      (RawSlot.half (.interior index reversed) side).code = (Slot.interior cell reversed).code := by
    cases reversed <;> cases side <;> apply Fin.ext <;>
      change owner.boundary.length * 2 + (2 * (2 * index.val + _) + _) =
        (boundaryEdges checked).length + ((2 * index.val + _) * 2 + _)
    all_goals rewrite [boundaryEdges_length]
    all_goals unfold refinedBoundaryCount
    all_goals dsimp [boolIndex]
    all_goals omega0
  unfold targetRawSlot
  rewrite [code, Slot.ofCode_code]
  rfl

/-- The target reverse table decodes a raw slot to its original child occurrence. -/
theorem targetCorner_raw (checked : OccurrenceIncidence gluing) (raw : RawSlot owner) :
    (targetIncidence checked).corner (targetRawSlot checked raw) =
      ⟨(rawCorner checked raw).childFace, (rawCorner checked raw).position⟩ := by
  have code : (⟨(rawCorner checked raw).childFace, (rawCorner checked raw).position⟩ :
      Corner (triangulation checked)).code = (rawCorner checked raw).code := by
    apply Fin.ext
    change (rawCorner checked raw).childFace.val * 3 + (rawCorner checked raw).position.val =
      3 * (rawCorner checked raw).childFace.val + (rawCorner checked raw).position.val
    rewrite [Nat.mul_comm 3 (rawCorner checked raw).childFace.val]
    rfl
  have castBack (value : Fin (refinedSlotCount owner)) :
      Fin.cast (triangulation_slotCount checked)
        (Fin.cast (triangulation_slotCount checked).symm value) = value := by
    apply Fin.ext
    rfl
  unfold OccurrenceIncidence.corner targetRawSlot
  rewrite [Slot.code_ofCode, targetGluing_corners]
  change Corner.ofCode (triangulation checked)
    (rawCorner checked (RawSlot.ofCode owner
      (Fin.cast (triangulation_slotCount checked)
        (Fin.cast (triangulation_slotCount checked).symm raw.code)))).code = _
  rewrite [castBack, RawSlot.ofCode_code, ← code, Corner.ofCode_code]
  rfl

/-- Crossing the midpoint spoke advances from the first child to the second child. -/
theorem successor_firstMidpointCorner (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (targetIncidence checked).successor (firstMidpointCorner checked corner) =
      some (secondMidpointCorner checked corner) := by
  have assigned : (targetIncidence checked).slot (firstMidpointCorner checked corner) =
      targetRawSlot checked (.spoke corner true false) := by
    exact targetSlot_child checked corner false 1
  have opposite : (targetRawSlot checked (.spoke corner true false)).opposite =
      some (targetRawSlot checked (.spoke corner true true)) := by
    rewrite [targetRawSlot_spoke, targetRawSlot_spoke]
    rfl
  unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
  rewrite [assigned, opposite]
  change some ((targetIncidence checked).corner (targetRawSlot checked (.spoke corner true true))).next = _
  rewrite [targetCorner_raw]
  rfl

/-- Crossing an interior half advances to the opposite original slot's first child. -/
theorem successor_secondMidpointCorner (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length) (reversed : Bool) :
    (targetIncidence checked).successor
      (secondMidpointCorner checked (checked.corner (.interior index reversed))) =
      some (firstMidpointCorner checked (checked.corner (.interior index (!reversed)))) := by
  cases reversed
  · have assigned : (targetIncidence checked).slot
        (secondMidpointCorner checked (checked.corner (.interior index false))) =
          targetRawSlot checked (.half (.interior index false) true) := by
      have result := targetSlot_child checked (checked.corner (.interior index false)) true 0
      change _ = targetRawSlot checked (.half (checked.slot (checked.corner (.interior index false)))
        (if slotReversed (checked.slot (checked.corner (.interior index false))) then !true else true)) at result
      rewrite [checked.slot_corner] at result
      exact result
    have opposite : (targetRawSlot checked (.half (.interior index false) true)).opposite =
        some (targetRawSlot checked (.half (.interior index true) true)) := by
      rewrite [targetRawSlot_half, targetRawSlot_half]
      rfl
    unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
    rewrite [assigned, opposite]
    change some ((targetIncidence checked).corner
      (targetRawSlot checked (.half (.interior index true) true))).next = _
    rewrite [targetCorner_raw]
    rfl
  · have assigned : (targetIncidence checked).slot
        (secondMidpointCorner checked (checked.corner (.interior index true))) =
          targetRawSlot checked (.half (.interior index true) false) := by
      have result := targetSlot_child checked (checked.corner (.interior index true)) true 0
      change _ = targetRawSlot checked (.half (checked.slot (checked.corner (.interior index true)))
        (if slotReversed (checked.slot (checked.corner (.interior index true))) then !true else true)) at result
      rewrite [checked.slot_corner] at result
      exact result
    have opposite : (targetRawSlot checked (.half (.interior index true) false)).opposite =
        some (targetRawSlot checked (.half (.interior index false) false)) := by
      rewrite [targetRawSlot_half, targetRawSlot_half]
      rfl
    unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
    rewrite [assigned, opposite]
    change some ((targetIncidence checked).corner
      (targetRawSlot checked (.half (.interior index false) false))).next = _
    rewrite [targetCorner_raw]
    rfl

/-- The second child retreats across the midpoint spoke to the first child. -/
theorem predecessor_secondMidpointCorner (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (targetIncidence checked).predecessor (secondMidpointCorner checked corner) =
      some (firstMidpointCorner checked corner) := by
  have assigned : (targetIncidence checked).slot (secondMidpointCorner checked corner).previous =
      targetRawSlot checked (.spoke corner true true) := by
    exact targetSlot_child checked corner true 2
  have opposite : (targetRawSlot checked (.spoke corner true true)).opposite =
      some (targetRawSlot checked (.spoke corner true false)) := by
    rewrite [targetRawSlot_spoke, targetRawSlot_spoke]
    rfl
  unfold OccurrenceIncidence.predecessor OccurrenceIncidence.mate
  rewrite [assigned, opposite]
  change some ((targetIncidence checked).corner (targetRawSlot checked (.spoke corner true false))) = _
  rewrite [targetCorner_raw]
  rfl

/-- The first child retreats across the interior half to the opposite original slot's second child. -/
theorem predecessor_firstMidpointCorner (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length) (reversed : Bool) :
    (targetIncidence checked).predecessor
      (firstMidpointCorner checked (checked.corner (.interior index reversed))) =
      some (secondMidpointCorner checked (checked.corner (.interior index (!reversed)))) := by
  cases reversed
  · have assigned : (targetIncidence checked).slot
        (firstMidpointCorner checked (checked.corner (.interior index false))).previous =
          targetRawSlot checked (.half (.interior index false) false) := by
      have result := targetSlot_child checked (checked.corner (.interior index false)) false 0
      change _ = targetRawSlot checked (.half (checked.slot (checked.corner (.interior index false)))
        (if slotReversed (checked.slot (checked.corner (.interior index false))) then !false else false)) at result
      rewrite [checked.slot_corner] at result
      exact result
    have opposite : (targetRawSlot checked (.half (.interior index false) false)).opposite =
        some (targetRawSlot checked (.half (.interior index true) false)) := by
      rewrite [targetRawSlot_half, targetRawSlot_half]
      rfl
    unfold OccurrenceIncidence.predecessor OccurrenceIncidence.mate
    rewrite [assigned, opposite]
    change some ((targetIncidence checked).corner
      (targetRawSlot checked (.half (.interior index true) false))) = _
    rewrite [targetCorner_raw]
    rfl
  · have assigned : (targetIncidence checked).slot
        (firstMidpointCorner checked (checked.corner (.interior index true))).previous =
          targetRawSlot checked (.half (.interior index true) true) := by
      have result := targetSlot_child checked (checked.corner (.interior index true)) false 0
      change _ = targetRawSlot checked (.half (checked.slot (checked.corner (.interior index true)))
        (if slotReversed (checked.slot (checked.corner (.interior index true))) then !false else false)) at result
      rewrite [checked.slot_corner] at result
      exact result
    have opposite : (targetRawSlot checked (.half (.interior index true) true)).opposite =
        some (targetRawSlot checked (.half (.interior index false) true)) := by
      rewrite [targetRawSlot_half, targetRawSlot_half]
      rfl
    unfold OccurrenceIncidence.predecessor OccurrenceIncidence.mate
    rewrite [assigned, opposite]
    change some ((targetIncidence checked).corner
      (targetRawSlot checked (.half (.interior index false) true))) = _
    rewrite [targetCorner_raw]
    rfl

/-- Every child corner at an interior midpoint is one of the four retained occurrences. -/
theorem childCorner_atInteriorMidpoint (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length) (original : Corner owner) (side : Fin 2)
    (position : Fin 3)
    (incident : (⟨child original side, position⟩ : Corner (triangulation checked)).vertex =
      midpoint (.interior index)) :
    (⟨child original side, position⟩ : Corner (triangulation checked)) =
        firstMidpointCorner checked (checked.corner (.interior index false)) ∨
      (⟨child original side, position⟩ : Corner (triangulation checked)) =
        secondMidpointCorner checked (checked.corner (.interior index false)) ∨
      (⟨child original side, position⟩ : Corner (triangulation checked)) =
        firstMidpointCorner checked (checked.corner (.interior index true)) ∨
      (⟨child original side, position⟩ : Corner (triangulation checked)) =
        secondMidpointCorner checked (checked.corner (.interior index true)) := by
  rcases (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side with first | second
  · cases first
    rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
      zero | one | two
    · cases zero
      change (faces checked (child original 0)).first = _ at incident
      rewrite [faces_first] at incident
      exact False.elim (vertex_ne_midpoint original.vertex (.interior index) incident)
    · cases one
      change (faces checked (child original 0)).second = _ at incident
      rewrite [faces_first] at incident
      rcases cornerMidpoint_eq_interior checked original index incident with forward | reverse
      · left
        change firstMidpointCorner checked original = _
        rewrite [forward]
        rfl
      · right; right; left
        change firstMidpointCorner checked original = _
        rewrite [reverse]
        rfl
    · cases two
      change (faces checked (child original 0)).third = _ at incident
      rewrite [faces_first] at incident
      exact False.elim (midpoint_ne_center (.interior index) original.face incident.symm)
  · cases second
    rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
      zero | one | two
    · cases zero
      change (faces checked (child original 1)).first = _ at incident
      rewrite [faces_second] at incident
      rcases cornerMidpoint_eq_interior checked original index incident with forward | reverse
      · right; left
        change secondMidpointCorner checked original = _
        rewrite [forward]
        rfl
      · right; right; right
        change secondMidpointCorner checked original = _
        rewrite [reverse]
        rfl
    · cases one
      change (faces checked (child original 1)).second = _ at incident
      rewrite [faces_second] at incident
      exact False.elim (vertex_ne_midpoint original.next.vertex (.interior index) incident)
    · cases two
      change (faces checked (child original 1)).third = _ at incident
      rewrite [faces_second] at incident
      exact False.elim (midpoint_ne_center (.interior index) original.face incident.symm)

/-- The displayed four corners exhaust all target corners at this midpoint. -/
theorem interiorMidpointOrder_covered (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length)
    (position : Fin (childCount owner * 3)) :
    (interiorMidpointOrder checked index).Covered (midpoint (.interior index)) position := by
  intro incident
  let target := Corner.ofCode (triangulation checked) position
  have same := targetCorner_child checked target
  have childIncident :
      (⟨child (parentCorner target.face) (childSide target.face), target.position⟩ :
        Corner (triangulation checked)).vertex = midpoint (.interior index) := by
    rewrite [← same]
    exact incident
  rcases childCorner_atInteriorMidpoint checked index (parentCorner target.face)
      (childSide target.face) target.position childIncident with first | second | third | fourth
  · change target ∈ _
    rewrite [same, first]
    exact .head _
  · change target ∈ _
    rewrite [same, second]
    exact .tail _ (.head _)
  · change target ∈ _
    rewrite [same, third]
    exact .tail _ (.tail _ (.head _))
  · change target ∈ _
    rewrite [same, fourth]
    exact .tail _ (.tail _ (.tail _ (.head _)))

/-- The two original oriented slots of an interior cell select distinct occurrences. -/
theorem interiorCorners_ne (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length) :
    checked.corner (.interior index false) ≠ checked.corner (.interior index true) := by
  intro same
  have slots := congrArg checked.slot same
  rewrite [checked.slot_corner, checked.slot_corner] at slots
  cases slots

/-- A first-child midpoint corner retains its original parent occurrence. -/
theorem firstMidpointCorner_injective (checked : OccurrenceIncidence gluing)
    (left right : Corner owner)
    (same : firstMidpointCorner checked left = firstMidpointCorner checked right) : left = right := by
  have faces := congrArg Corner.face same
  change child left 0 = child right 0 at faces
  have parents := congrArg parentCorner faces
  rewrite [parentCorner_child, parentCorner_child] at parents
  exact parents

/-- A second-child midpoint corner retains its original parent occurrence. -/
theorem secondMidpointCorner_injective (checked : OccurrenceIncidence gluing)
    (left right : Corner owner)
    (same : secondMidpointCorner checked left = secondMidpointCorner checked right) : left = right := by
  have faces := congrArg Corner.face same
  change child left 1 = child right 1 at faces
  have parents := congrArg parentCorner faces
  rewrite [parentCorner_child, parentCorner_child] at parents
  exact parents

/-- The two midpoint corners are different occurrences, even for coincident parents. -/
theorem firstMidpointCorner_ne_second (checked : OccurrenceIncidence gluing)
    (left right : Corner owner) : firstMidpointCorner checked left ≠ secondMidpointCorner checked right := by
  intro same
  have positions := congrArg Corner.position same
  change (1 : Fin 3) = 0 at positions
  have values := congrArg Fin.val positions
  exact Nat.noConfusion values

/-- Every displayed occurrence is at the selected original interior cell's midpoint. -/
theorem interiorMidpointOrder_atVertex (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length)
    (position : Fin (interiorMidpointOrder checked index).corners.length) :
    (interiorMidpointOrder checked index).AtVertex (midpoint (.interior index)) position := by
  change Fin 4 at position
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) position with
    first | second | third | fourth
  · cases first
    change (firstMidpointCorner checked (checked.corner (.interior index false))).vertex = _
    exact (firstMidpointCorner_vertex checked _).trans (cornerMidpoint_corner checked _)
  · cases second
    change (secondMidpointCorner checked (checked.corner (.interior index false))).vertex = _
    exact (secondMidpointCorner_vertex checked _).trans (cornerMidpoint_corner checked _)
  · cases third
    change (firstMidpointCorner checked (checked.corner (.interior index true))).vertex = _
    exact (firstMidpointCorner_vertex checked _).trans (cornerMidpoint_corner checked _)
  · cases fourth
    change (secondMidpointCorner checked (checked.corner (.interior index true))).vertex = _
    exact (secondMidpointCorner_vertex checked _).trans (cornerMidpoint_corner checked _)

/-- The displayed four child corner occurrences are pairwise distinct. -/
theorem interiorMidpointOrder_unique (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length) :
    (interiorMidpointOrder checked index).corners.Nodup := by
  apply List.pairwise_cons.mpr
  constructor
  · intro corner member same
    cases member with
    | head => exact firstMidpointCorner_ne_second checked _ _ same
    | tail _ member =>
        cases member with
        | head => exact interiorCorners_ne checked index (firstMidpointCorner_injective checked _ _ same)
        | tail _ member =>
            cases member with
            | head => exact firstMidpointCorner_ne_second checked _ _ same
            | tail _ impossible => nomatch impossible
  · apply List.pairwise_cons.mpr
    constructor
    · intro corner member same
      cases member with
      | head => exact firstMidpointCorner_ne_second checked _ _ same.symm
      | tail _ member =>
          cases member with
          | head => exact interiorCorners_ne checked index (secondMidpointCorner_injective checked _ _ same)
          | tail _ impossible => nomatch impossible
    · apply List.pairwise_cons.mpr
      constructor
      · intro corner member same
        cases member with
        | head => exact firstMidpointCorner_ne_second checked _ _ same
        | tail _ impossible => nomatch impossible
      · exact Purelib.Data.List.Nodup.nodup_singleton _

/-- The actual target gluing makes the four exhaustive midpoint corners a closed link. -/
theorem interiorMidpointLink (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length) :
    (targetIncidence checked).VertexLink (midpoint (.interior index))
      (interiorMidpointOrder checked index) := by
  refine ⟨?_, interiorMidpointOrder_unique checked index, interiorMidpointOrder_atVertex checked index,
    interiorMidpointOrder_covered checked index, ?_, ?_⟩
  · intro impossible
    cases impossible
  · intro position
    change Fin 4 at position
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) position with
      first | second | third | fourth
    · cases first
      exact successor_firstMidpointCorner checked (checked.corner (.interior index false))
    · cases second
      exact successor_secondMidpointCorner checked index false
    · cases third
      exact successor_firstMidpointCorner checked (checked.corner (.interior index true))
    · cases fourth
      trivial
  · exact successor_secondMidpointCorner checked index true

end Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

end
