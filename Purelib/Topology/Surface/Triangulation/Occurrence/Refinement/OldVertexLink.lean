module
import Purelib.Data.List.Map

public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Gluing
public import Purelib.Topology.Surface.Triangulation.Link.Occurrence
public import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Data.List.Nodup
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.Chain
import Purelib.Data.List.GetD
import Purelib.Tactic.QuotientFreeOmega

/-! # Old vertex occurrences in six-child refinement

Each original corner contributes the incoming and outgoing child corners in
that order. These occurrences retain their original face and corner parents.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

open Purelib.Topology.Polygon
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- The incoming refined occurrence at an original corner. -/
@[expose] def incoming (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    Corner (triangulation checked) :=
  ⟨(incomingCorner corner).1, (incomingCorner corner).2⟩

/-- The outgoing refined occurrence at an original corner. -/
@[expose] def outgoing (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    Corner (triangulation checked) :=
  ⟨(outgoingCorner corner).1, (outgoingCorner corner).2⟩

/-- The incoming occurrence reads the original vertex in the actual refined face bank. -/
theorem incoming_vertex (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (incoming checked corner).vertex = vertex owner corner.vertex := by
  change (faces checked (incomingCorner corner).1).second = vertex owner corner.vertex
  exact incomingCorner_vertex checked corner

/-- The outgoing occurrence reads the original vertex in the actual refined face bank. -/
theorem outgoing_vertex (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (outgoing checked corner).vertex = vertex owner corner.vertex := by
  change (faces checked (outgoingCorner corner).1).first = vertex owner corner.vertex
  exact outgoingCorner_vertex checked corner

/-- Incoming occurrences preserve their original corner identities. -/
theorem incoming_injective (checked : OccurrenceIncidence gluing) (left right : Corner owner)
    (same : incoming checked left = incoming checked right) : left = right := by
  have faces : child left.previous 1 = child right.previous 1 := congrArg Corner.face same
  have parents := congrArg parentCorner faces
  rewrite [parentCorner_child, parentCorner_child] at parents
  have next := congrArg Corner.next parents
  rewrite [Corner.next_previous, Corner.next_previous] at next
  exact next

/-- Outgoing occurrences preserve their original corner identities. -/
theorem outgoing_injective (checked : OccurrenceIncidence gluing) (left right : Corner owner)
    (same : outgoing checked left = outgoing checked right) : left = right := by
  have faces : child left 0 = child right 0 := congrArg Corner.face same
  have parents := congrArg parentCorner faces
  rewrite [parentCorner_child, parentCorner_child] at parents
  exact parents

/-- The incoming and outgoing occurrences have distinct target corner positions. -/
theorem incoming_ne_outgoing (checked : OccurrenceIncidence gluing) (left right : Corner owner) :
    incoming checked left ≠ outgoing checked right := by
  intro same
  have positions : (1 : Fin 3) = 0 := congrArg Corner.position same
  exact (by decide : (1 : Fin 3) ≠ 0) positions

/-- Expand each original corner to its incoming and outgoing refined occurrences.

The original cycle/path flag and the ordered parent occurrences are retained.
This order alone does not assert that the target link conditions hold.
-/
@[expose] def oldVertexOrder (checked : OccurrenceIncidence gluing) (order : LinkOrder owner) :
    LinkOrder (triangulation checked) :=
  ⟨order.closed, order.corners.flatMap fun corner => [incoming checked corner, outgoing checked corner]⟩

/-- A nonempty original order yields a nonempty expanded target order. -/
theorem oldVertexOrder_nonempty (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (nonempty : order.corners ≠ []) : (oldVertexOrder checked order).corners ≠ [] := by
  cases corners : order.corners with
  | nil => exact False.elim (nonempty corners)
  | cons first rest =>
      change order.corners.flatMap _ ≠ []
      rewrite [corners]
      intro impossible
      cases impossible

/-- Distinct original corners expand to a duplicate-free target order.

Both child maps are injective and have disjoint corner positions, so the
ordered two-element fibers remain disjoint over the original order.
-/
theorem oldVertexOrder_unique (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (unique : order.corners.Nodup) : (oldVertexOrder checked order).corners.Nodup := by
  apply Nodup.flatMap _ unique
  · intro corner _
    apply List.Pairwise.cons
    · intro entry member
      cases member with
      | head => exact incoming_ne_outgoing checked corner corner
      | tail _ impossible => cases impossible
    · exact List.Pairwise.cons (fun _ impossible => nomatch impossible) .nil
  · intro left _ right _ different entry leftMember rightMember
    rcases Membership.mem_cons.mp leftMember with leftIn | leftOut
    · rcases Membership.mem_cons.mp rightMember with rightIn | rightOut
      · exact different (incoming_injective checked left right (leftIn.symm.trans rightIn))
      · have rightEq := Membership.mem_singleton.mp rightOut
        exact incoming_ne_outgoing checked left right (leftIn.symm.trans rightEq)
    · have leftEq := Membership.mem_singleton.mp leftOut
      rcases Membership.mem_cons.mp rightMember with rightIn | rightOut
      · exact incoming_ne_outgoing checked right left (rightIn.symm.trans leftEq)
      · have rightEq := Membership.mem_singleton.mp rightOut
        exact different (outgoing_injective checked left right (leftEq.symm.trans rightEq))

/-- Every expanded occurrence reads the original order's vertex.

Each target member belongs to one of the two children of an actual retained
original corner; the original link's vertex condition supplies its label.
-/
theorem oldVertexOrder_atVertex (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (oldVertex : Fin vertexCount) (link : checked.VertexLink oldVertex order)
    (index : Fin (oldVertexOrder checked order).corners.length) :
    (oldVertexOrder checked order).AtVertex (vertex owner oldVertex) index := by
  have member := List.getElem_mem index.isLt
  change (oldVertexOrder checked order).corners[index.val]'index.isLt ∈
    order.corners.flatMap (fun corner => [incoming checked corner, outgoing checked corner]) at member
  obtain ⟨corner, originalMember, childMember⟩ := Flatten.mem_flatMap.mp member
  obtain ⟨position, bound, selected⟩ := Membership.getElem_of_mem originalMember
  have original := link.atVertex ⟨position, bound⟩
  change (order.corners[position]'bound).vertex = oldVertex at original
  rw [selected] at original
  rcases Membership.mem_cons.mp childMember with incomingEq | outgoingMember
  · change ((oldVertexOrder checked order).corners[index.val]'index.isLt).vertex = _
    rw [incomingEq, incoming_vertex, original]
  · have outgoingEq := Membership.mem_singleton.mp outgoingMember
    change ((oldVertexOrder checked order).corners[index.val]'index.isLt).vertex = _
    rw [outgoingEq, outgoing_vertex, original]

/-- Every refined corner at an old vertex is one of its two original child occurrences.

The original child face and position determine the parent corner. Midpoint
and center positions cannot read an original vertex because the three target
vertex ranges are disjoint.
-/
theorem oldVertex_corner (checked : OccurrenceIncidence gluing)
    (oldVertex : Fin vertexCount) (target : Corner (triangulation checked))
    (atVertex : target.vertex = vertex owner oldVertex) :
    ∃ original : Corner owner, original.vertex = oldVertex ∧
      (target = incoming checked original ∨ target = outgoing checked original) := by
  obtain ⟨face, position⟩ := target
  have sides : childSide face = 0 ∨ childSide face = 1 := by
    have bound := (childSide face).isLt
    by_cases zero : (childSide face).val = 0
    · exact .inl (Fin.ext zero)
    · exact .inr (Fin.ext (by omega0))
  have positions : position = 0 ∨ position = 1 ∨ position = 2 := by
    have bound := position.isLt
    by_cases zero : position.val = 0
    · exact .inl (Fin.ext zero)
    · by_cases one : position.val = 1
      · exact .inr (.inl (Fin.ext one))
      · exact .inr (.inr (Fin.ext (by omega0)))
  rcases positions with position | position | position
  · cases position
    rcases sides with side | side
    · have targetEq : (⟨face, 0⟩ : Corner (triangulation checked)) = outgoing checked (parentCorner face) := by
        apply Corner.ext
        · change face = child (parentCorner face) 0
          rw [← side, child_parentCorner]
        · rfl
      have vertexEq := targetEq ▸ atVertex
      rw [outgoing_vertex] at vertexEq
      exact ⟨parentCorner face, vertex_injective _ _ vertexEq, .inr targetEq⟩
    · have read : (faces checked face).first = cornerMidpoint checked (parentCorner face) := by
        rw [← child_parentCorner face, side, faces_second, parentCorner_child]
      change (faces checked face).first = _ at atVertex
      rw [read] at atVertex
      exact False.elim (vertex_ne_midpoint oldVertex _ atVertex.symm)
  · cases position
    rcases sides with side | side
    · have read : (faces checked face).second = cornerMidpoint checked (parentCorner face) := by
        rw [← child_parentCorner face, side, faces_first, parentCorner_child]
      change (faces checked face).second = _ at atVertex
      rw [read] at atVertex
      exact False.elim (vertex_ne_midpoint oldVertex _ atVertex.symm)
    · have targetEq : (⟨face, 1⟩ : Corner (triangulation checked)) = incoming checked (parentCorner face).next := by
        apply Corner.ext
        · change face = child (parentCorner face).next.previous 1
          rw [Corner.previous_next, ← side, child_parentCorner]
        · rfl
      have vertexEq := targetEq ▸ atVertex
      rw [incoming_vertex] at vertexEq
      exact ⟨(parentCorner face).next, vertex_injective _ _ vertexEq, .inl targetEq⟩
  · cases position
    rcases sides with side | side
    · have read : (faces checked face).third = center (parentCorner face).face := by
        rw [← child_parentCorner face, side, faces_first, parentCorner_child]
      change (faces checked face).third = _ at atVertex
      rw [read] at atVertex
      exact False.elim (center_ne_vertex _ _ atVertex)
    · have read : (faces checked face).third = center (parentCorner face).face := by
        rw [← child_parentCorner face, side, faces_second, parentCorner_child]
      change (faces checked face).third = _ at atVertex
      rw [read] at atVertex
      exact False.elim (center_ne_vertex _ _ atVertex)

/-- The expanded order covers every target occurrence at the original vertex.

The classification retains its actual original parent, which the supplied
exhaustive original link contains. Its corresponding child is then present in
the expanded order.
-/
theorem oldVertexOrder_covered (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (oldVertex : Fin vertexCount) (link : checked.VertexLink oldVertex order)
    (index : Fin (childCount owner * 3)) :
    (oldVertexOrder checked order).Covered (vertex owner oldVertex) index := by
  intro targetVertex
  obtain ⟨original, originalVertex, child⟩ := oldVertex_corner checked oldVertex
    (Corner.ofCode (triangulation checked) index) targetVertex
  have originalMember := link.covered original.code
  change (Corner.ofCode owner original.code).vertex = oldVertex →
    Corner.ofCode owner original.code ∈ order.corners at originalMember
  rw [Corner.ofCode_code] at originalMember
  apply Flatten.mem_flatMap.mpr
  refine ⟨original, originalMember originalVertex, ?_⟩
  rcases child with incomingEq | outgoingEq
  · rw [incomingEq]
    exact List.Mem.head _
  · rw [outgoingEq]
    exact List.Mem.tail _ (List.Mem.head _)

/-- The refined corner determined by a retained original child occurrence. -/
@[expose] def childCorner (checked : OccurrenceIncidence gluing) (occurrence : ChildOccurrence owner) :
    Corner (triangulation checked) := ⟨occurrence.childFace, occurrence.position⟩

/-- A child corner and its original child-occurrence code select the same target index. -/
theorem childCorner_code (checked : OccurrenceIncidence gluing) (occurrence : ChildOccurrence owner) :
    (childCorner checked occurrence).code = occurrence.code := by
  apply Fin.ext
  change occurrence.childFace.val * 3 + occurrence.position.val =
    3 * occurrence.childFace.val + occurrence.position.val
  omega0

/-- The actual target forward cache reads the retained raw slot for each child occurrence. -/
theorem targetSlot_childCorner (checked : OccurrenceIncidence gluing) (occurrence : ChildOccurrence owner) :
    (targetIncidence checked).slot (childCorner checked occurrence) =
      targetRawSlot checked (rawSlot checked occurrence) := by
  change Slot.ofCode (triangulation checked) ((targetGluing checked).slots (childCorner checked occurrence).code) = _
  rw [targetGluing_slots, childCorner_code]
  change Slot.ofCode (triangulation checked) (Fin.cast (triangulation_slotCount checked).symm
    (rawSlot checked (ChildOccurrence.ofCode owner occurrence.code)).code) = _
  rw [ChildOccurrence.ofCode_code]
  rfl

/-- The actual target reverse cache recovers the child occurrence of each raw slot. -/
theorem targetCorner_rawSlot (checked : OccurrenceIncidence gluing) (slot : RawSlot owner) :
    (targetIncidence checked).corner (targetRawSlot checked slot) = childCorner checked (rawCorner checked slot) := by
  have result := (targetIncidence checked).corner_slot (childCorner checked (rawCorner checked slot))
  rw [targetSlot_childCorner, rawSlot_rawCorner] at result
  exact result

/-- A raw internal half retains its original cell, selected half and orientation. -/
theorem targetRawSlot_interior (checked : OccurrenceIncidence gluing)
    (index : Fin owner.internalEdges.length) (reversed second : Bool) :
    targetRawSlot checked (.half (.interior index reversed) second) =
      .interior (Fin.cast (internalEdges_length checked).symm
        (Fin.castAdd (childCount owner) (Fin.mkDivMod index (boolIndex second)))) reversed := by
  apply Slot.code_injective
  unfold targetRawSlot
  rw [Slot.code_ofCode]
  apply Fin.ext
  cases reversed <;> cases second
  · change owner.boundary.length * 2 + (2 * (2 * index.val + 0) + 0) =
      (boundaryEdges checked).length + ((2 * index.val + 0) * 2 + 0)
    rw [boundaryEdges_length]
    unfold refinedBoundaryCount
    omega0
  · change owner.boundary.length * 2 + (2 * (2 * index.val + 1) + 0) =
      (boundaryEdges checked).length + ((2 * index.val + 1) * 2 + 0)
    rw [boundaryEdges_length]
    unfold refinedBoundaryCount
    omega0
  · change owner.boundary.length * 2 + (2 * (2 * index.val + 0) + 1) =
      (boundaryEdges checked).length + ((2 * index.val + 0) * 2 + 1)
    rw [boundaryEdges_length]
    unfold refinedBoundaryCount
    omega0
  · change owner.boundary.length * 2 + (2 * (2 * index.val + 1) + 1) =
      (boundaryEdges checked).length + ((2 * index.val + 1) * 2 + 1)
    rw [boundaryEdges_length]
    unfold refinedBoundaryCount
    omega0

/-- Crossing a half uses the opposite original slot and retains the same bank half. -/
theorem targetRawSlot_half_opposite (checked : OccurrenceIncidence gluing)
    (slot : Slot owner) (second : Bool) :
    (targetRawSlot checked (.half slot second)).opposite =
      slot.opposite.map (fun opposite => targetRawSlot checked (.half opposite second)) := by
  cases slot with
  | boundary index =>
      rw [targetRawSlot_boundary]
      rfl
  | interior index reversed =>
      cases reversed <;> rw [targetRawSlot_interior] <;>
        change some _ = some (targetRawSlot checked (.half (.interior index _) second))
      all_goals rw [targetRawSlot_interior]

/-- A refined outgoing child crosses the same original half-edge as its parent.

The original successor determines the next incoming child, and an original
boundary slot produces the absent target successor.
-/
theorem successor_outgoing (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (targetIncidence checked).successor (outgoing checked corner) =
      (checked.successor corner).map (incoming checked) := by
  have childEq : outgoing checked corner = childCorner checked ⟨corner, false, 0⟩ := by
    apply Corner.ext <;> rfl
  have rawEq : rawSlot checked ⟨corner, false, 0⟩ =
      .half (checked.slot corner) (slotReversed (checked.slot corner)) := by
    unfold rawSlot
    cases slot : checked.slot corner with
    | boundary index => rfl
    | interior index reversed => cases reversed <;> rfl
  rw [childEq]
  unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
  rw [targetSlot_childCorner, rawEq, targetRawSlot_half_opposite]
  cases slot : checked.slot corner with
  | boundary index => rfl
  | interior index reversed =>
      cases reversed
      · change some ((targetIncidence checked).corner
          (targetRawSlot checked (.half (.interior index true) false))).next = _
        rw [targetCorner_rawSlot]
        change some (childCorner checked ⟨checked.corner (.interior index true), true, 0⟩).next =
          some (incoming checked (checked.corner (.interior index true)).next)
        congr 1
        apply Corner.ext
        · change child (checked.corner (.interior index true)) 1 =
            child (checked.corner (.interior index true)).next.previous 1
          rw [Corner.previous_next]
        · rfl
      · change some ((targetIncidence checked).corner
          (targetRawSlot checked (.half (.interior index false) true))).next = _
        rw [targetCorner_rawSlot]
        change some (childCorner checked ⟨checked.corner (.interior index false), true, 0⟩).next =
          some (incoming checked (checked.corner (.interior index false)).next)
        congr 1
        apply Corner.ext
        · change child (checked.corner (.interior index false)) 1 =
            child (checked.corner (.interior index false)).next.previous 1
          rw [Corner.previous_next]
        · rfl

/-- An incoming child follows the actual vertex spoke to its outgoing sibling.

The matched slots are opposite orientations of the same original corner's
vertex spoke. Both corners are recovered from the target's cached maps.
-/
theorem successor_incoming (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (targetIncidence checked).successor (incoming checked corner) = some (outgoing checked corner) := by
  have opposite : (targetRawSlot checked (.spoke corner false false)).opposite =
      some (targetRawSlot checked (.spoke corner false true)) := by
    rw [targetRawSlot_spoke, targetRawSlot_spoke]
    rfl
  have childEq : incoming checked corner = childCorner checked ⟨corner.previous, true, 1⟩ := by
    apply Corner.ext
    · rfl
    · rfl
  rw [childEq]
  unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
  rw [targetSlot_childCorner]
  have rawEq : rawSlot checked ⟨corner.previous, true, 1⟩ = .spoke corner false false := by
    unfold rawSlot
    change RawSlot.spoke corner.previous.next false false = _
    rw [Corner.next_previous]
  rw [rawEq, opposite]
  change some ((targetIncidence checked).corner (targetRawSlot checked (.spoke corner false true))).next = _
  rw [targetCorner_rawSlot]
  rfl

/-- A retained original crossing follows the original incidence successor. -/
theorem crossing_successor (checked : OccurrenceIncidence gluing) {first next : Corner owner}
    (crossing : Incidence.Crossing checked first next) : checked.successor first = some next := by
  unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
  rw [crossing.slot_eq]
  exact congrArg some crossing.target_eq

/-- The incoming child's actual source slot is the original corner's vertex spoke. -/
theorem incoming_slot (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (targetIncidence checked).slot (incoming checked corner) =
      targetRawSlot checked (.spoke corner false false) := by
  have childEq : incoming checked corner = childCorner checked ⟨corner.previous, true, 1⟩ := by
    apply Corner.ext <;> rfl
  rw [childEq, targetSlot_childCorner]
  change targetRawSlot checked (.spoke corner.previous.next false false) = _
  rw [Corner.next_previous]

/-- The outgoing child's actual source slot retains the original oriented half-edge. -/
theorem outgoing_slot (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (targetIncidence checked).slot (outgoing checked corner) =
      targetRawSlot checked (.half (checked.slot corner) (slotReversed (checked.slot corner))) := by
  have childEq : outgoing checked corner = childCorner checked ⟨corner, false, 0⟩ := by
    apply Corner.ext <;> rfl
  rw [childEq, targetSlot_childCorner]
  unfold rawSlot
  cases slot : checked.slot corner with
  | boundary index => rfl
  | interior index reversed => cases reversed <;> rfl

/-- The two source slots of a refined original crossing identify its spoke and oriented half-cell.

The spoke retains the original source corner. The half retains the original
cell and orientation, and selects the first half in that orientation.
-/
theorem crossing_refined_slots (checked : OccurrenceIncidence gluing) {first next : Corner owner}
    (crossing : Incidence.Crossing checked first next) :
    (targetIncidence checked).slot (incoming checked first) =
        .interior (Fin.cast (internalEdges_length checked).symm
          (Fin.natAdd (owner.internalEdges.length * 2) (child first (boolIndex false)))) false ∧
    (targetIncidence checked).slot (outgoing checked first) =
        .interior (Fin.cast (internalEdges_length checked).symm
          (Fin.castAdd (childCount owner) (Fin.mkDivMod crossing.cell (boolIndex crossing.reversed))))
            crossing.reversed := by
  constructor
  · rw [incoming_slot, targetRawSlot_spoke]
  · rw [outgoing_slot, crossing.slot_eq]
    cases reversed : crossing.reversed <;> rw [targetRawSlot_interior] <;> rfl

/-- Expand each original crossing into its actual spoke and original half-edge crossings.

The path starts and ends at the incoming children of the original endpoints;
each original crossing contributes its source spoke before its half-edge.
-/
@[expose] def refinePath (checked : OccurrenceIncidence gluing) :
    {first last : Corner owner} → Incidence.Path checked first last →
      Incidence.Path (targetIncidence checked) (incoming checked first) (incoming checked last)
  | _, _, .nil corner => .nil (incoming checked corner)
  | first, _, .cons crossing tail =>
      .cons (Incidence.Crossing.ofSuccessor (targetIncidence checked) (successor_incoming checked first))
        (.cons (Incidence.Crossing.ofSuccessor (targetIncidence checked) (by
          rw [successor_outgoing, crossing_successor checked crossing]
          rfl)) (refinePath checked tail))

/-- Refined path source occurrences are the original sources expanded in order. -/
theorem refinePath_sources (checked : OccurrenceIncidence gluing) {first last : Corner owner}
    (path : Incidence.Path checked first last) :
    (refinePath checked path).sources =
      path.sources.flatMap (fun corner => [incoming checked corner, outgoing checked corner]) := by
  induction path with
  | nil corner => rfl
  | cons crossing tail retained => exact congrArg (List.cons _) (congrArg (List.cons _) retained)

/-- The incoming child's predecessor is the outgoing child across the original incoming edge.

The original boundary case remains absent; an interior case retains the
original opposite slot and retrieves its actual cached original corner.
-/
theorem predecessor_incoming (checked : OccurrenceIncidence gluing) (corner : Corner owner) :
    (targetIncidence checked).predecessor (incoming checked corner) =
      (checked.predecessor corner).map (outgoing checked) := by
  have previousEq : (incoming checked corner).previous = childCorner checked ⟨corner.previous, true, 0⟩ := by
    apply Corner.ext <;> rfl
  have rawEq : rawSlot checked ⟨corner.previous, true, 0⟩ =
      .half (checked.slot corner.previous) (!(slotReversed (checked.slot corner.previous))) := by
    unfold rawSlot
    cases slot : checked.slot corner.previous with
    | boundary index => rfl
    | interior index reversed => cases reversed <;> rfl
  unfold OccurrenceIncidence.predecessor OccurrenceIncidence.mate
  rw [previousEq, targetSlot_childCorner, rawEq, targetRawSlot_half_opposite]
  cases slot : checked.slot corner.previous with
  | boundary index => rfl
  | interior index reversed =>
      cases reversed
      · change some ((targetIncidence checked).corner
          (targetRawSlot checked (.half (.interior index true) true))) = _
        rw [targetCorner_rawSlot]
        rfl

      · change some ((targetIncidence checked).corner
          (targetRawSlot checked (.half (.interior index false) false))) = _
        rw [targetCorner_rawSlot]
        rfl

/-- Every adjacent expanded pair follows the actual target successor. -/
theorem oldVertexOrder_adjacent (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (oldVertex : Fin vertexCount) (link : checked.VertexLink oldVertex order)
    (index : Fin (oldVertexOrder checked order).corners.length) :
    (targetIncidence checked).Adjacent (oldVertexOrder checked order) index := by
  have originalChain : order.corners.IsChain (fun left right => checked.successor left = some right) := by
    apply Chain.of_steps
    intro position following
    have adjacent := link.adjacent position
    unfold OccurrenceIncidence.Adjacent at adjacent
    rw [dite_eq_left following] at adjacent
    exact adjacent
  have expandedChain : (oldVertexOrder checked order).corners.IsChain
      (fun left right => (targetIncidence checked).successor left = some right) := by
    change (order.corners.flatMap (fun corner => [incoming checked corner, outgoing checked corner])).IsChain _
    apply Chain.flatMap _ (incoming checked) (outgoing checked) ?_ ?_ ?_ ?_ order.corners originalChain
    · intro source
      rfl
    · intro source fallback
      rfl
    · intro source
      exact .cons_cons (successor_incoming checked source) (.singleton _)
    · intro left right stepped
      rw [successor_outgoing, stepped]
      rfl
  unfold OccurrenceIncidence.Adjacent
  split
  · exact Chain.step expandedChain index ‹_›
  · exact True.intro

/-- The last expanded occurrence is the outgoing child of the last original corner. -/
theorem oldVertexOrder_last (checked : OccurrenceIncidence gluing) (first : Corner owner)
    (remaining : List (Corner owner)) (fallback : Corner (triangulation checked)) :
    ((first :: remaining).flatMap
      (fun corner => [incoming checked corner, outgoing checked corner])).getLastD fallback =
      outgoing checked (remaining.getLastD first) := by
  induction remaining generalizing first fallback with
  | nil => rfl
  | cons next tail retained =>
      change ([incoming checked first, outgoing checked first] ++
        (next :: tail).flatMap (fun corner => [incoming checked corner, outgoing checked corner])).getLastD fallback = _
      change ([incoming checked first, outgoing checked first] ++
        (incoming checked next :: outgoing checked next ::
          tail.flatMap (fun corner => [incoming checked corner, outgoing checked corner]))).getLastD fallback = _
      rw [Purelib.Data.List.getLastD_append_cons, List.getLastD_cons]
      have result := retained next (incoming checked next)
      change (incoming checked next :: outgoing checked next ::
        tail.flatMap (fun corner => [incoming checked corner, outgoing checked corner])).getLastD _ = _ at result
      rw [List.getLastD_cons, List.getLastD_cons] at result
      rw [List.getLastD_cons]
      exact result

/-- The expanded order preserves the original closed-cycle or boundary-path endpoints. -/
theorem oldVertexOrder_endpoints (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (oldVertex : Fin vertexCount) (link : checked.VertexLink oldVertex order) :
    (targetIncidence checked).Endpoints (oldVertexOrder checked order) := by
  cases originalWord : order.corners with
  | nil => exact False.elim (link.nonempty originalWord)
  | cons first tail =>
      have lastRead := oldVertexOrder_last checked first tail (incoming checked first)
      have endpoints := link.endpoints
      unfold OccurrenceIncidence.Endpoints at endpoints
      rw [originalWord] at endpoints
      change (if order.closed then checked.successor (tail.getLastD first) = some first
        else checked.predecessor first = none ∧ checked.successor (tail.getLastD first) = none) at endpoints
      unfold OccurrenceIncidence.Endpoints oldVertexOrder
      rw [originalWord]
      change (if order.closed then
        (targetIncidence checked).successor ((outgoing checked first ::
          tail.flatMap (fun corner => [incoming checked corner, outgoing checked corner])).getLastD
            (incoming checked first)) = some (incoming checked first)
        else (targetIncidence checked).predecessor (incoming checked first) = none ∧
          (targetIncidence checked).successor ((outgoing checked first ::
            tail.flatMap (fun corner => [incoming checked corner, outgoing checked corner])).getLastD
              (incoming checked first)) = none)
      change (incoming checked first :: outgoing checked first ::
        tail.flatMap (fun corner => [incoming checked corner, outgoing checked corner])).getLastD _ = _ at lastRead
      rw [List.getLastD_cons] at lastRead
      rw [lastRead]
      cases closed : order.closed with
      | false =>
          rw [closed] at endpoints
          change checked.predecessor first = none ∧ checked.successor (tail.getLastD first) = none at endpoints
          change (targetIncidence checked).predecessor (incoming checked first) = none ∧
            (targetIncidence checked).successor (outgoing checked (tail.getLastD first)) = none
          constructor
          · rw [predecessor_incoming, endpoints.1]
            rfl
          · rw [successor_outgoing, endpoints.2]
            rfl
      | true =>
          rw [closed] at endpoints
          change checked.successor (tail.getLastD first) = some first at endpoints
          change (targetIncidence checked).successor (outgoing checked (tail.getLastD first)) =
            some (incoming checked first)
          rw [successor_outgoing, endpoints]
          rfl

/-- Expand an actual exhaustive original link into the target old-vertex link. -/
theorem oldVertexLink (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (oldVertex : Fin vertexCount) (link : checked.VertexLink oldVertex order) :
    (targetIncidence checked).VertexLink (vertex owner oldVertex) (oldVertexOrder checked order) :=
  ⟨oldVertexOrder_nonempty checked order link.nonempty,
    oldVertexOrder_unique checked order link.unique,
    oldVertexOrder_atVertex checked order oldVertex link,
    oldVertexOrder_covered checked order oldVertex link,
    oldVertexOrder_adjacent checked order oldVertex link,
    oldVertexOrder_endpoints checked order oldVertex link⟩

/-- The actual expanded link starts at the incoming child of the original first corner. -/
theorem oldVertexLink_first (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (oldVertex : Fin vertexCount) (link : checked.VertexLink oldVertex order) :
    (oldVertexLink checked order oldVertex link).first = incoming checked link.first := by
  have expanded : (oldVertexOrder checked order).corners =
      incoming checked link.first :: outgoing checked link.first ::
        order.corners.tail.flatMap (fun corner => [incoming checked corner, outgoing checked corner]) := by
    change order.corners.flatMap _ = _
    rw [link.corners_eq_first_cons_tail]
    rfl
  exact List.getElem_of_eq (i := 0) expanded (oldVertexLink checked order oldVertex link).length_pos

/-- The refined original closed path and the actual expanded link have the same ordered source occurrences. -/
theorem refinePath_closed_sources (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (oldVertex : Fin vertexCount) (link : checked.VertexLink oldVertex order)
    (closed : order.closed = true) :
    (refinePath checked (link.closedPath closed)).sources =
      ((oldVertexLink checked order oldVertex link).closedPath closed).sources := by
  rewrite [refinePath_sources, link.closedPath_sources]
  exact ((oldVertexLink checked order oldVertex link).closedPath_sources closed).symm

/-- The refined original closed path reads exactly the actual expanded link's ordered target crossings.

The equality compares the target internal-cell indices and their orientations,
including the spoke and half-edge belonging to the original closing step.
-/
theorem refinePath_closed_crossings (checked : OccurrenceIncidence gluing) (order : LinkOrder owner)
    (oldVertex : Fin vertexCount) (link : checked.VertexLink oldVertex order)
    (closed : order.closed = true) :
    (refinePath checked (link.closedPath closed)).crossings =
      ((oldVertexLink checked order oldVertex link).closedPath closed).crossings := by
  let left := refinePath checked (link.closedPath closed)
  let right := (oldVertexLink checked order oldVertex link).closedPath closed
  have same := refinePath_closed_sources checked order oldVertex link closed
  have slots := left.source_slots |>.symm |>.trans
    ((congrArg (List.map (targetIncidence checked).slot) same).trans right.source_slots)
  have injective : Function.Injective (fun occurrence : Fin (triangulation checked).internalEdges.length × Bool =>
      (Slot.interior occurrence.1 occurrence.2 : Slot (triangulation checked))) := by
    intro first second equal
    exact Prod.ext (Slot.interior.inj equal).1 (Slot.interior.inj equal).2
  exact (Purelib.Data.List.Map.map_inj_right injective).mp slots

end Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

end
