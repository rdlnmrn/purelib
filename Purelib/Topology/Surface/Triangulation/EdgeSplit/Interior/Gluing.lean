module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Incidence
import Purelib.Topology.Surface.Triangulation.Insertion.Gluing
import Purelib.Data.Fin.Cases
import Purelib.Tactic.QuotientFreeOmega

/-!
# Actual interior-subdivision occurrence tables

The four actual child faces retain both original outgoing occurrence banks.
The new slots read their exact half and radial corners. Unchanged slots and
corners execute their original cached lookups through explicit original-parent
maps, retaining separate cells independently of endpoint coincidence.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Surface.Triangulation.Insertion
  (oldVertex newVertex oldVertex_injective oldVertex_ne_newVertex)
open Purelib.Data.Fin

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- Assign every actual target corner to its retained original or explicitly indexed new half/radial slot. -/
@[expose] def slotOfCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (corner : Corner (ofEdge checked selected)) : Slot (ofEdge checked selected) :=
  let first := checked.corner (.interior selected false)
  let second := checked.corner (.interior selected true)
  if corner.face.val = 0 then
    if corner.position.val = 0 then .interior (halfIndex checked selected 0) false
    else if corner.position.val = 1 then radialSlot checked selected false false
    else oldSlot checked selected (checked.slot first.previous)
  else if corner.face.val = 1 then
    if corner.position.val = 0 then .interior (halfIndex checked selected 1) false
    else if corner.position.val = 1 then oldSlot checked selected (checked.slot first.next)
    else radialSlot checked selected false true
  else if corner.face.val = 2 then
    if corner.position.val = 0 then .interior (halfIndex checked selected 1) true
    else if corner.position.val = 1 then radialSlot checked selected true false
    else oldSlot checked selected (checked.slot second.previous)
  else if corner.face.val = 3 then
    if corner.position.val = 0 then .interior (halfIndex checked selected 0) true
    else if corner.position.val = 1 then oldSlot checked selected (checked.slot second.next)
    else radialSlot checked selected true true
  else oldSlot checked selected (checked.slot
    ⟨originalFace checked selected corner.face, corner.position⟩)

/-- Recover each target slot's actual corner from its indexed new cell or retained original cached slot lookup. -/
@[expose] def cornerOfSlot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Slot (ofEdge checked selected) → Corner (ofEdge checked selected)
  | .boundary index => edgeCorner checked selected (checked.corner
      (.boundary (originalBoundary checked selected index)))
  | .interior index reversed =>
      if half : index.val < 2 then halfCorner checked selected ⟨index.val, half⟩ reversed
      else if two : index.val = 2 then radialCorner checked selected false reversed
      else if three : index.val = 3 then radialCorner checked selected true reversed
      else edgeCorner checked selected (checked.corner
        (.interior (originalInternal checked selected index (by omega0)) reversed))

/-- Every injected original slot executes its exact same original cached corner route. -/
theorem cornerOfSlot_oldSlot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Slot owner) : cornerOfSlot checked selected (oldSlot checked selected original) =
      edgeCorner checked selected (checked.corner original) := by
  cases original with
  | boundary index =>
      dsimp only [cornerOfSlot, oldSlot]
      rewrite [originalBoundary_oldBoundary]
      rfl
  | interior index reversed =>
      by_cases changed : index = selected
      · cases changed
        rewrite [oldSlot_selected]
        cases reversed
        · change halfCorner checked selected 0 false = _
          exact halfCorner_selected checked selected false
        · change halfCorner checked selected 1 true = _
          exact halfCorner_selected checked selected true
      · rewrite [oldSlot_internal checked selected index changed]
        have bound : 4 ≤ (oldInternalIndex checked selected index changed).val := by
          change 4 ≤ 4 + _
          exact Nat.le_add_right _ _
        have notHalf : ¬ (oldInternalIndex checked selected index changed).val < 2 := by omega0
        have notTwo : (oldInternalIndex checked selected index changed).val ≠ 2 := by omega0
        have notThree : (oldInternalIndex checked selected index changed).val ≠ 3 := by omega0
        dsimp only [cornerOfSlot]
        rewrite [dite_eq_right notHalf, dite_eq_right notTwo, dite_eq_right notThree, originalInternal_oldInternal]
        rfl

/-- Every actual radial slot recovers its same original parent and target orientation. -/
theorem cornerOfSlot_radialSlot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent reversed : Bool) :
    cornerOfSlot checked selected (radialSlot checked selected parent reversed) =
      radialCorner checked selected parent reversed := by
  cases parent <;> rfl

/-- Every selected half-cell slot recovers its exact actual child occurrence. -/
theorem cornerOfSlot_half (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (half : Fin 2) (reversed : Bool) :
    cornerOfSlot checked selected (.interior (halfIndex checked selected half) reversed) =
      halfCorner checked selected half reversed := by
  dsimp only [cornerOfSlot, halfIndex]
  rewrite [dite_eq_left half.isLt]
  rfl

/-- Each actual radial corner executes its own original parent's indexed radial slot and orientation. -/
theorem slotOfCorner_radialCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent reversed : Bool) :
    slotOfCorner checked selected (radialCorner checked selected parent reversed) =
      radialSlot checked selected parent reversed := by
  cases parent <;> cases reversed <;> rfl

/-- Every actual selected half corner executes its same indexed half-cell orientation. -/
theorem slotOfCorner_half (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (half : Fin 2) (reversed : Bool) : slotOfCorner checked selected (halfCorner checked selected half reversed) =
      .interior (halfIndex checked selected half) reversed := by
  rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) half with half | half <;> cases half
  all_goals cases reversed <;> rfl

/-- Each original selected outgoing corner reads its same injected original cell orientation. -/
theorem slotOfCorner_source (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) :
    slotOfCorner checked selected ⟨childFace checked selected (childPosition parent 0), 0⟩ =
      oldSlot checked selected (.interior selected parent) := by
  rewrite [oldSlot_selected]
  cases parent <;> rfl

/-- Each selected parent's original second endpoint retains its same cached original outgoing slot. -/
theorem slotOfCorner_next (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) :
    slotOfCorner checked selected ⟨childFace checked selected (childPosition parent 1), 1⟩ =
      oldSlot checked selected (checked.slot (checked.corner (.interior selected parent)).next) := by
  cases parent <;> rfl

/-- Each selected parent's original opposite endpoint retains its same cached original outgoing slot. -/
theorem slotOfCorner_previous (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) :
    slotOfCorner checked selected ⟨childFace checked selected (childPosition parent 0), 2⟩ =
      oldSlot checked selected (checked.slot (checked.corner (.interior selected parent)).previous) := by
  cases parent <;> rfl

/-- Each corner of either selected original face executes its same actual original cached outgoing slot route. -/
theorem slotOfCorner_selected (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (original : Corner owner)
    (sameFace : original.face = (checked.corner (.interior selected parent)).face) :
    slotOfCorner checked selected (edgeCorner checked selected original) =
      oldSlot checked selected (checked.slot original) := by
  let source := checked.corner (.interior selected parent)
  rcases Corner.cyclic_positions source.position original.position with first | next | previous
  · have same : original = source := Corner.ext sameFace first
    rewrite [same, edgeCorner_source, slotOfCorner_source, checked.slot_corner]
    rfl
  · have same : original = source.next := Corner.ext sameFace next
    rewrite [same, edgeCorner_next, slotOfCorner_next]
    rfl
  · have same : original = source.previous := Corner.ext sameFace previous
    rewrite [same, edgeCorner_previous, slotOfCorner_previous]
    rfl

/-- Every retained original outgoing occurrence executes its same injected original cached slot. -/
theorem slotOfCorner_edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    slotOfCorner checked selected (edgeCorner checked selected original) =
      oldSlot checked selected (checked.slot original) := by
  by_cases first : original.face = (checked.corner (.interior selected false)).face
  · exact slotOfCorner_selected checked selected false original first
  · by_cases second : original.face = (checked.corner (.interior selected true)).face
    · exact slotOfCorner_selected checked selected true original second
    · have notChild := oldFace_not_child checked selected original.face first second
      have notZero : (oldFace checked selected original.face).val ≠ 0 := by omega0
      have notOne : (oldFace checked selected original.face).val ≠ 1 := by omega0
      have notTwo : (oldFace checked selected original.face).val ≠ 2 := by omega0
      have notThree : (oldFace checked selected original.face).val ≠ 3 := by omega0
      rewrite [edgeCorner_unchanged checked selected original first second]
      dsimp only [oldCorner, slotOfCorner]
      rewrite [ite_eq_right notZero, ite_eq_right notOne, ite_eq_right notTwo, ite_eq_right notThree,
        originalFace_oldFace]
      rfl

/-- Every injected original outgoing corner is recovered through its actual retained slot route. -/
theorem cornerOfSlot_edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) :
    cornerOfSlot checked selected (slotOfCorner checked selected (edgeCorner checked selected original)) =
      edgeCorner checked selected original := by
  rewrite [slotOfCorner_edgeCorner, cornerOfSlot_oldSlot, checked.corner_slot]
  rfl

/-- Every actual child corner retains an original outgoing parent, a radial orientation or a half-cell orientation. -/
theorem child_corner_cases (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (half : Fin 2) (corner : Corner (ofEdge checked selected))
    (face : corner.face = childFace checked selected (childPosition parent half)) :
    (∃ original : Corner owner, corner = edgeCorner checked selected original) ∨
      (∃ parent reversed : Bool, corner = radialCorner checked selected parent reversed) ∨
        (∃ half : Fin 2, ∃ reversed : Bool, corner = halfCorner checked selected half reversed) := by
  let source := checked.corner (.interior selected parent)
  rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) half with half | half <;> cases half
  · rcases Cases.three corner.position with first | second | third
    · exact .inl ⟨source, (Corner.ext face first).trans (edgeCorner_source checked selected parent).symm⟩
    · apply Or.inr
      apply Or.inl
      refine ⟨parent, false, ?_⟩
      change corner = ⟨childFace checked selected (childPosition parent 0), 1⟩
      exact Corner.ext face second
    · exact .inl ⟨source.previous,
        (Corner.ext face third).trans (edgeCorner_previous checked selected parent).symm⟩
  · rcases Cases.three corner.position with first | second | third
    · apply Or.inr
      apply Or.inr
      refine ⟨if parent then 0 else 1, parent, ?_⟩
      have atHalf : halfCorner checked selected (if parent then 0 else 1) parent =
          ⟨childFace checked selected (childPosition parent 1), 0⟩ := by cases parent <;> rfl
      exact (Corner.ext face first).trans atHalf.symm
    · exact .inl ⟨source.next, (Corner.ext face second).trans (edgeCorner_next checked selected parent).symm⟩
    · apply Or.inr
      apply Or.inl
      refine ⟨parent, true, ?_⟩
      change corner = ⟨childFace checked selected (childPosition parent 1), 2⟩
      exact Corner.ext face third

/-- Every actual enlarged corner keeps its original outgoing parent or its own indexed half/radial occurrence. -/
theorem corner_cases (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (corner : Corner (ofEdge checked selected)) :
    (∃ original : Corner owner, corner = edgeCorner checked selected original) ∨
      (∃ parent reversed : Bool, corner = radialCorner checked selected parent reversed) ∨
        (∃ half : Fin 2, ∃ reversed : Bool, corner = halfCorner checked selected half reversed) := by
  by_cases zero : corner.face.val = 0
  · exact child_corner_cases checked selected false 0 corner (Fin.ext zero)
  · by_cases one : corner.face.val = 1
    · exact child_corner_cases checked selected false 1 corner (Fin.ext one)
    · by_cases two : corner.face.val = 2
      · exact child_corner_cases checked selected true 0 corner (Fin.ext two)
      · by_cases three : corner.face.val = 3
        · exact child_corner_cases checked selected true 1 corner (Fin.ext three)
        · have unchanged : ¬ corner.face.val < 4 := by omega0
          let original : Corner owner := ⟨originalFace checked selected corner.face, corner.position⟩
          have notFirst := originalFace_ne_first checked selected corner.face unchanged
          have notSecond := originalFace_ne_second checked selected corner.face unchanged
          apply Or.inl
          refine ⟨original, ?_⟩
          rewrite [edgeCorner_unchanged checked selected original notFirst notSecond]
          apply Corner.ext
          · exact (oldFace_originalFace checked selected corner.face unchanged).symm
          · rfl

/-- Every actual enlarged slot retains an original outgoing parent or its own indexed half/radial orientation. -/
theorem slot_cases (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (slot : Slot (ofEdge checked selected)) :
    (∃ original : Slot owner, slot = oldSlot checked selected original) ∨
      (∃ parent reversed : Bool, slot = radialSlot checked selected parent reversed) ∨
        (∃ half : Fin 2, ∃ reversed : Bool, slot = .interior (halfIndex checked selected half) reversed) := by
  cases slot with
  | boundary index =>
      exact .inl ⟨.boundary (originalBoundary checked selected index),
        congrArg Slot.boundary (oldBoundary_originalBoundary checked selected index).symm⟩
  | interior index reversed =>
      by_cases half : index.val < 2
      · exact .inr (.inr ⟨⟨index.val, half⟩, reversed,
          congrArg (fun cell => Slot.interior cell reversed) (Fin.ext rfl)⟩)
      · by_cases two : index.val = 2
        · exact .inr (.inl ⟨false, reversed,
            congrArg (fun cell => Slot.interior cell reversed) (Fin.ext two)⟩)
        · by_cases three : index.val = 3
          · exact .inr (.inl ⟨true, reversed,
              congrArg (fun cell => Slot.interior cell reversed) (Fin.ext three)⟩)
          · have unchanged : 4 ≤ index.val := by omega0
            let original := originalInternal checked selected index unchanged
            have different := originalInternal_ne_selected checked selected index unchanged
            apply Or.inl
            refine ⟨.interior original reversed, ?_⟩
            rewrite [oldSlot_internal checked selected original different reversed]
            exact congrArg (fun cell => Slot.interior cell reversed)
              (oldInternal_originalInternal checked selected index unchanged).symm

/-- Assigning and recovering every actual target corner preserves its same retained occurrence. -/
theorem corner_slot_inverse (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (corner : Corner (ofEdge checked selected)) : cornerOfSlot checked selected (slotOfCorner checked selected corner) =
      corner := by
  rcases corner_cases checked selected corner with ⟨original, same⟩ | ⟨parent, reversed, same⟩ | ⟨half, reversed, same⟩
  · rewrite [same, slotOfCorner_edgeCorner, cornerOfSlot_oldSlot, checked.corner_slot]
    rfl
  · rewrite [same, slotOfCorner_radialCorner, cornerOfSlot_radialSlot]
    rfl
  · rewrite [same, slotOfCorner_half, cornerOfSlot_half]
    rfl

/-- Recovering and assigning every actual target slot preserves its same retained cell and orientation. -/
theorem slot_corner_inverse (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (slot : Slot (ofEdge checked selected)) :
    slotOfCorner checked selected (cornerOfSlot checked selected slot) = slot := by
  rcases slot_cases checked selected slot with ⟨original, same⟩ | ⟨parent, reversed, same⟩ | ⟨half, reversed, same⟩
  · rewrite [same, cornerOfSlot_oldSlot, slotOfCorner_edgeCorner, checked.slot_corner]
    rfl
  · rewrite [same, cornerOfSlot_radialSlot, slotOfCorner_radialCorner]
    rfl
  · rewrite [same, cornerOfSlot_half, slotOfCorner_half]
    rfl

/-- Every untouched original corner keeps its actual original directed edge through its exact face map. -/
theorem oldCorner_edge (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner)
    (notFirst : original.face ≠ (checked.corner (.interior selected false)).face)
    (notSecond : original.face ≠ (checked.corner (.interior selected true)).face) :
    (oldCorner checked selected original notFirst notSecond).edge = original.edge.map oldVertex := by
  unfold Corner.edge Corner.vertex Corner.next oldCorner
  change Stokes.OrientedEdge.mk
    (SewnPrimitiveFaces.corner
      (faces checked selected (oldFace checked selected original.face)) original.position)
    (SewnPrimitiveFaces.corner
      (faces checked selected (oldFace checked selected original.face)) (Corner.nextPosition original.position)) = _
  rewrite [oldFace_readback checked selected original.face notFirst notSecond]
  rcases Cases.three original.position with position | position | position <;> rewrite [position] <;> rfl

/-- Every unsplit outgoing occurrence in either selected parent keeps its actual original directed edge. -/
theorem selectedCorner_edge (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (original : Corner owner)
    (sameFace : original.face = (checked.corner (.interior selected parent)).face)
    (different : original ≠ checked.corner (.interior selected parent)) :
    (edgeCorner checked selected original).edge = original.edge.map oldVertex := by
  let source := checked.corner (.interior selected parent)
  rcases Corner.cyclic_positions source.position original.position with first | next | previous
  · exact False.elim (different (Corner.ext sameFace first))
  · have same : original = source.next := Corner.ext sameFace next
    rewrite [same, edgeCorner_next]
    unfold Corner.edge Corner.vertex Corner.next
    rewrite [faces_parent]
    change Stokes.OrientedEdge.mk (oldVertex source.next.vertex) (oldVertex source.previous.vertex) =
      Stokes.OrientedEdge.mk (oldVertex source.next.vertex) (oldVertex source.next.next.vertex)
    have nextNext : source.next.next = source.previous := Corner.ext rfl (Corner.next_next_position source.position)
    rewrite [nextNext]
    rfl
  · have same : original = source.previous := Corner.ext sameFace previous
    rewrite [same, edgeCorner_previous]
    unfold Corner.edge Corner.vertex Corner.next
    rewrite [faces_parent]
    change Stokes.OrientedEdge.mk (oldVertex source.previous.vertex) (oldVertex source.vertex) =
      Stokes.OrientedEdge.mk (oldVertex source.previous.vertex) (oldVertex source.previous.next.vertex)
    rewrite [Corner.next_previous]
    rfl

/-- Every original outgoing occurrence outside the split cell retains its same actual directed endpoints. -/
theorem edgeCorner_edge (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) (different : ∀ parent : Bool, original ≠ checked.corner (.interior selected parent)) :
    (edgeCorner checked selected original).edge = original.edge.map oldVertex := by
  by_cases first : original.face = (checked.corner (.interior selected false)).face
  · exact selectedCorner_edge checked selected false original first (different false)
  · by_cases second : original.face = (checked.corner (.interior selected true)).face
    · exact selectedCorner_edge checked selected true original second (different true)
    · rewrite [edgeCorner_unchanged checked selected original first second]
      exact oldCorner_edge checked selected original first second

/-- Every radial corner reads its same original parent radial edge with its actual retained orientation. -/
theorem radialCorner_edge (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent reversed : Bool) :
    (radialCorner checked selected parent reversed).edge =
      if reversed then (EdgeSplit.radialEdge (checked.corner (.interior selected parent))).reverse
      else EdgeSplit.radialEdge (checked.corner (.interior selected parent)) := by
  cases reversed
  · change (Corner.mk (childFace checked selected (childPosition parent 0)) 1).edge = _
    unfold Corner.edge Corner.vertex Corner.next
    rewrite [faces_parent]
    rfl
  · change (Corner.mk (childFace checked selected (childPosition parent 1)) 2).edge = _
    unfold Corner.edge Corner.vertex Corner.next
    rewrite [faces_parent]
    rfl

/-- Every half-cell corner reads its same actual new edge with its retained source orientation. -/
theorem halfCorner_edge (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (half : Fin 2) (reversed : Bool) :
    (halfCorner checked selected half reversed).edge =
      (Slot.interior (halfIndex checked selected half) reversed : Slot (ofEdge checked selected)).edge := by
  have opposite := checked.mate_edge (checked.corner (.interior selected false))
    (checked.corner (.interior selected true)) (checked.mate_internal_corner selected false)
  have start := congrArg Stokes.OrientedEdge.start opposite
  have finish := congrArg Stokes.OrientedEdge.finish opposite
  change (checked.corner (.interior selected true)).vertex =
    (checked.corner (.interior selected false)).next.vertex at start
  change (checked.corner (.interior selected true)).next.vertex =
    (checked.corner (.interior selected false)).vertex at finish
  rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) half with half | half <;> cases half
  all_goals cases reversed
  all_goals dsimp only [Slot.edge]
  all_goals rewrite [half_readback]
  all_goals unfold halfCorner
  all_goals change (Corner.mk (childFace checked selected (childPosition _ _)) 0).edge = _
  all_goals unfold Corner.edge Corner.vertex Corner.next
  all_goals rewrite [faces_parent]
  · rfl
  · change Stokes.OrientedEdge.mk (newVertex vertexCount)
      (oldVertex (checked.corner (.interior selected true)).next.vertex) = _
    rewrite [finish]
    rfl
  · rfl
  · change Stokes.OrientedEdge.mk (oldVertex (checked.corner (.interior selected true)).vertex)
      (newVertex vertexCount) = _
    rewrite [start]
    rfl

/-- Every actual target slot preserves the exact directed endpoints of its same retained corner occurrence. -/
theorem slotOfCorner_edge (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (corner : Corner (ofEdge checked selected)) : (slotOfCorner checked selected corner).edge = corner.edge := by
  rcases corner_cases checked selected corner with ⟨original, same⟩ | ⟨parent, reversed, same⟩ | ⟨half, reversed, same⟩
  · rewrite [same, slotOfCorner_edgeCorner]
    by_cases first : original = checked.corner (.interior selected false)
    · rewrite [first, checked.slot_corner, oldSlot_selected]
      exact (halfCorner_edge checked selected 0 false).symm.trans
        (congrArg Corner.edge (halfCorner_selected checked selected false))
    · by_cases second : original = checked.corner (.interior selected true)
      · rewrite [second, checked.slot_corner, oldSlot_selected]
        exact (halfCorner_edge checked selected 1 true).symm.trans
          (congrArg Corner.edge (halfCorner_selected checked selected true))
      · have different : ∀ parent : Bool, original ≠ checked.corner (.interior selected parent) := by
          intro parent
          cases parent
          · exact first
          · exact second
        have slotDifferent : ∀ parent : Bool, checked.slot original ≠ .interior selected parent := by
          intro parent sameSlot
          exact different parent ((checked.corner_slot original).symm.trans (congrArg checked.corner sameSlot))
        exact (oldSlot_edge checked selected (checked.slot original) slotDifferent).trans
          ((congrArg (Stokes.OrientedEdge.map oldVertex) (checked.slot_edge original)).trans
            (edgeCorner_edge checked selected original different).symm)
  · rewrite [same, slotOfCorner_radialCorner, radialCorner_edge]
    cases reversed
    · change (ofEdge checked selected).internalEdges[(radialIndex checked selected parent).val]'
        (radialIndex checked selected parent).isLt = _
      exact radial_readback checked selected parent
    · change ((ofEdge checked selected).internalEdges[(radialIndex checked selected parent).val]'
        (radialIndex checked selected parent).isLt).reverse = _
      exact congrArg Stokes.OrientedEdge.reverse (radial_readback checked selected parent)
  · rewrite [same, slotOfCorner_half]
    exact (halfCorner_edge checked selected half reversed).symm

/-- Both actual children of each original parent have distinct labels derived from the same original distinct face. -/
theorem child_distinct (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (half : Fin 2) :
    let face := (ofEdge checked selected).faces (childFace checked selected (childPosition parent half))
    face.first ≠ face.second ∧ face.second ≠ face.third ∧ face.third ≠ face.first := by
  let source := checked.corner (.interior selected parent)
  have firstDifferent : source.previous.vertex ≠ source.vertex := by
    intro same
    have positions := Corner.vertex_injective checked.distinctFaces source.face
      (Corner.previousPosition source.position) source.position same
    exact (Corner.previous_position_ne source.position).1 positions
  have secondDifferent : source.previous.vertex ≠ source.next.vertex := by
    intro same
    have positions := Corner.vertex_injective checked.distinctFaces source.face
      (Corner.previousPosition source.position) (Corner.nextPosition source.position) same
    exact (Corner.previous_position_ne source.position).2 positions
  rewrite [faces_parent]
  rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) half with half | half <;> cases half
  · change oldVertex source.vertex ≠ newVertex vertexCount ∧
      newVertex vertexCount ≠ oldVertex source.previous.vertex ∧
        oldVertex source.previous.vertex ≠ oldVertex source.vertex
    exact ⟨oldVertex_ne_newVertex _, Ne.symm (oldVertex_ne_newVertex _),
      fun same => firstDifferent (oldVertex_injective _ _ same)⟩
  · change newVertex vertexCount ≠ oldVertex source.next.vertex ∧
      oldVertex source.next.vertex ≠ oldVertex source.previous.vertex ∧
        oldVertex source.previous.vertex ≠ newVertex vertexCount
    exact ⟨Ne.symm (oldVertex_ne_newVertex _),
      fun same => secondDifferent (oldVertex_injective _ _ same.symm), oldVertex_ne_newVertex _⟩

/-- All four actual children and every untouched original face retain pairwise distinct vertex labels. -/
theorem distinctFaces (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Corner.DistinctFaces (ofEdge checked selected) := by
  intro index
  by_cases zero : index.val = 0
  · have same : index = childFace checked selected (childPosition false 0) := Fin.ext zero
    rewrite [same]
    exact child_distinct checked selected false 0
  · by_cases one : index.val = 1
    · have same : index = childFace checked selected (childPosition false 1) := Fin.ext one
      rewrite [same]
      exact child_distinct checked selected false 1
    · by_cases two : index.val = 2
      · have same : index = childFace checked selected (childPosition true 0) := Fin.ext two
        rewrite [same]
        exact child_distinct checked selected true 0
      · by_cases three : index.val = 3
        · have same : index = childFace checked selected (childPosition true 1) := Fin.ext three
          rewrite [same]
          exact child_distinct checked selected true 1
        · have unchanged : ¬ index.val < 4 := by omega0
          let original := originalFace checked selected index
          have notFirst := originalFace_ne_first checked selected index unchanged
          have notSecond := originalFace_ne_second checked selected index unchanged
          have parent := oldFace_readback checked selected original notFirst notSecond
          rewrite [oldFace_originalFace checked selected index unchanged] at parent
          change (faces checked selected index).first ≠ (faces checked selected index).second ∧
            (faces checked selected index).second ≠ (faces checked selected index).third ∧
            (faces checked selected index).third ≠ (faces checked selected index).first
          rewrite [parent]
          have originalDistinct := checked.distinctFaces original
          exact ⟨fun same => originalDistinct.1 (oldVertex_injective _ _ same),
            fun same => originalDistinct.2.1 (oldVertex_injective _ _ same),
            fun same => originalDistinct.2.2 (oldVertex_injective _ _ same)⟩

/-- Materialize both actual target occurrence tables once from the same original cell and corner caches. -/
@[expose] def gluing (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Gluing (ofEdge checked selected) :=
  let target := ofEdge checked selected
  let slots := fun index => Slot.code (owner := target) (slotOfCorner checked selected (Corner.ofCode target index))
  let corners := fun index => Corner.code (owner := target) (cornerOfSlot checked selected (Slot.ofCode target index))
  Gluing.ofMaps slots corners

/-- The actual target tables have complete derived inverse, endpoint and distinct-face certificates. -/
theorem incidence (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Incidence (gluing checked selected) := by
  apply Incidence.ofConditions (distinctFaces checked selected)
  · intro index
    unfold Gluing.CornerInverse gluing
    rewrite [Gluing.ofMaps_slots, Gluing.ofMaps_corners, Slot.ofCode_code, corner_slot_inverse, Corner.code_ofCode]
    rfl
  · intro index
    unfold Gluing.SlotInverse gluing
    rewrite [Gluing.ofMaps_corners, Gluing.ofMaps_slots, Corner.ofCode_code, slot_corner_inverse, Slot.code_ofCode]
    rfl
  · intro index
    unfold Gluing.CorrectEndpoints gluing
    rewrite [Gluing.ofMaps_slots, Slot.ofCode_code]
    have edges := slotOfCorner_edge checked selected (Corner.ofCode (ofEdge checked selected) index)
    exact ⟨(congrArg Stokes.OrientedEdge.start edges).symm, (congrArg Stokes.OrientedEdge.finish edges).symm⟩

/-- The original executable incidence procedure admits those same retained actual interior-split tables. -/
theorem prepare_gluing (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    prepare (gluing checked selected) = .incidence (incidence checked selected) := prepare_of_incidence _

/-- The actual target forward lookup executes its same original or new slot route. -/
theorem incidence_slot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (corner : Corner (ofEdge checked selected)) :
    (incidence checked selected).slot corner = slotOfCorner checked selected corner := by
  unfold Incidence.slot OccurrenceIncidence.slot gluing
  rewrite [Gluing.ofMaps_slots, Corner.ofCode_code, Slot.ofCode_code]
  rfl

/-- The actual target backward lookup executes its same original or new corner route. -/
theorem incidence_corner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (slot : Slot (ofEdge checked selected)) :
    (incidence checked selected).corner slot = cornerOfSlot checked selected slot := by
  unfold Incidence.corner OccurrenceIncidence.corner gluing
  rewrite [Gluing.ofMaps_corners, Slot.ofCode_code, Corner.ofCode_code]
  rfl

/-- Each actual half-cell cache executes its same retained half-corner occurrence and orientation. -/
theorem incidence_half (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (half : Fin 2) (reversed : Bool) :
    (incidence checked selected).corner (.interior (halfIndex checked selected half) reversed) =
      halfCorner checked selected half reversed :=
  (incidence_corner checked selected _).trans (cornerOfSlot_half checked selected half reversed)

/-- Every original outgoing slot follows its own corner into the actual target incidence. -/
theorem incidence_oldSlot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Slot owner) : (incidence checked selected).corner (oldSlot checked selected original) =
      edgeCorner checked selected (checked.corner original) :=
  (incidence_corner checked selected _).trans (cornerOfSlot_oldSlot checked selected original)

/-- Each unsplit original paired cell executes its same cached original corner through its bounded target injection. -/
theorem incidence_oldInternal (checked : Incidence sourceGluing) (selected index : Fin owner.internalEdges.length)
    (different : index ≠ selected) (reversed : Bool) :
    (incidence checked selected).corner
        (.interior (oldInternalIndex checked selected index different) reversed) =
      edgeCorner checked selected (checked.corner (.interior index reversed)) := by
  rewrite [← oldSlot_internal checked selected index different reversed]
  exact incidence_oldSlot checked selected _

/-- Each actual new radial cell executes its same retained child occurrence and orientation. -/
theorem incidence_radial (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent reversed : Bool) :
    (incidence checked selected).corner (.interior (radialIndex checked selected parent) reversed) =
      radialCorner checked selected parent reversed := by
  change (incidence checked selected).corner (radialSlot checked selected parent reversed) = _
  exact (incidence_corner checked selected _).trans (cornerOfSlot_radialSlot checked selected parent reversed)

end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
