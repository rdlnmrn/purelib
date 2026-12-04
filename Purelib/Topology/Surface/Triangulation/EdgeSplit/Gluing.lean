module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Incidence
import Purelib.Topology.Surface.Triangulation.Insertion.Gluing
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Fin.Cases
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Actual boundary-subdivision occurrence tables

The two child faces retain their original outgoing occurrences and introduce
one radial pair and the second boundary half. Unchanged corners and slots
execute the same original incidence caches through their bounded parent maps.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex newVertex oldVertex_injective oldVertex_ne_newVertex)
open Purelib.Data.Fin

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- Assign every actual enlarged corner to its retained original slot or its exact new half/radial slot. -/
@[expose] def slotOfCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (corner : Corner (ofBoundary checked selected)) : Slot (ofBoundary checked selected) :=
  let source := checked.corner (.boundary selected)
  if corner.face.val = 0 then
    if corner.position.val = 0 then .boundary (halfIndex checked selected 0)
    else if corner.position.val = 1 then radialSlot checked selected false
    else oldSlot checked selected (checked.slot source.previous)
  else if corner.face.val = 1 then
    if corner.position.val = 0 then .boundary (halfIndex checked selected 1)
    else if corner.position.val = 1 then oldSlot checked selected (checked.slot source.next)
    else radialSlot checked selected true
  else oldSlot checked selected (checked.slot ⟨originalFace source.face corner.face, corner.position⟩)

/-- Recover every actual target corner using its exact original cell-slot parent or its retained new occurrence. -/
@[expose] def cornerOfSlot (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (slot : Slot (ofBoundary checked selected)) : Corner (ofBoundary checked selected) :=
  match originalSlot checked selected slot with
  | some original => edgeCorner checked selected (checked.corner original)
  | none => match slot with
    | .boundary _ => secondHalfCorner checked selected
    | .interior _ reversed => radialCorner checked selected reversed

/-- Every injected original slot executes the same actual original cached corner lookup. -/
theorem cornerOfSlot_oldSlot (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Slot owner) :
    cornerOfSlot checked selected (oldSlot checked selected original) =
      edgeCorner checked selected (checked.corner original) := by
  dsimp only [cornerOfSlot]
  rewrite [originalSlot_oldSlot]
  rfl

/-- Both appended radial slots recover their exact child occurrences. -/
theorem cornerOfSlot_radialSlot (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (reversed : Bool) :
    cornerOfSlot checked selected (radialSlot checked selected reversed) = radialCorner checked selected reversed := by
  dsimp only [cornerOfSlot]
  rewrite [originalSlot_radialSlot]
  rfl

/-- The actual new radial corners execute the two retained orientations of the same appended cell. -/
theorem slotOfCorner_radialCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (reversed : Bool) :
    slotOfCorner checked selected (radialCorner checked selected reversed) = radialSlot checked selected reversed := by
  cases reversed
  · change slotOfCorner checked selected ⟨childFace 0, 1⟩ = _
    dsimp only [slotOfCorner]
    rewrite [ite_eq_left (show (childFace (faceCount := faceCount) 0).val = 0 from rfl),
      ite_eq_right (show (1 : Fin 3).val ≠ 0 from by decide), ite_eq_left (show (1 : Fin 3).val = 1 from rfl)]
    rfl
  · change slotOfCorner checked selected ⟨childFace 1, 2⟩ = _
    dsimp only [slotOfCorner]
    rewrite [ite_eq_right (show (childFace (faceCount := faceCount) 1).val ≠ 0 from by change (1 : Nat) ≠ 0; decide),
      ite_eq_left (show (childFace (faceCount := faceCount) 1).val = 1 from rfl),
      ite_eq_right (show (2 : Fin 3).val ≠ 0 from by decide), ite_eq_right (show (2 : Fin 3).val ≠ 1 from by decide)]
    rfl

/-- The new outgoing boundary occurrence executes the second half of the same original selected cell. -/
theorem slotOfCorner_secondHalf (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    slotOfCorner checked selected (secondHalfCorner checked selected) = .boundary (halfIndex checked selected 1) := by
  dsimp only [secondHalfCorner, slotOfCorner]
  rewrite [ite_eq_right (show (childFace (faceCount := faceCount) 1).val ≠ 0 from by change (1 : Nat) ≠ 0; decide),
    ite_eq_left (show (childFace (faceCount := faceCount) 1).val = 1 from rfl),
    ite_eq_left (show (0 : Fin 3).val = 0 from rfl)]
  rfl

/-- The selected second half recovers its exact actual new outgoing boundary corner. -/
theorem cornerOfSlot_secondHalf (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    cornerOfSlot checked selected (.boundary (halfIndex checked selected 1)) = secondHalfCorner checked selected := by
  have noParent : originalSlot checked selected (.boundary (halfIndex checked selected 1)) = none := by
    dsimp only [originalSlot]
    rewrite [dite_eq_right (show (halfIndex checked selected 1).val ≠ 0 from by change (1 : Nat) ≠ 0; decide),
      dite_eq_left (show (halfIndex checked selected 1).val = 1 from rfl)]
    rfl
  dsimp only [cornerOfSlot]
  rewrite [noParent]
  rfl

/-- The retained original outgoing occurrence always executes its exact injected original cell slot. -/
theorem slotOfCorner_edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) :
    slotOfCorner checked selected (edgeCorner checked selected original) =
      oldSlot checked selected (checked.slot original) := by
  let source := checked.corner (.boundary selected)
  by_cases replaced : original.face = source.face
  · rcases Corner.cyclic_positions source.position original.position with first | next | previous
    · have same : original = source := Corner.ext replaced first
      rewrite [same, edgeCorner_source]
      dsimp only [slotOfCorner]
      rewrite [ite_eq_left (show (childFace (faceCount := faceCount) 0).val = 0 from rfl),
        ite_eq_left (show (0 : Fin 3).val = 0 from rfl)]
      rewrite [checked.slot_corner]
      dsimp only [oldSlot]
      rewrite [dite_eq_left rfl]
      rfl
    · have same : original = source.next := Corner.ext replaced next
      rewrite [same, edgeCorner_next]
      dsimp only [slotOfCorner]
      rewrite [ite_eq_right (show (childFace (faceCount := faceCount) 1).val ≠ 0 from by change (1 : Nat) ≠ 0; decide),
        ite_eq_left (show (childFace (faceCount := faceCount) 1).val = 1 from rfl),
        ite_eq_right (show (1 : Fin 3).val ≠ 0 from by decide), ite_eq_left (show (1 : Fin 3).val = 1 from rfl)]
      rfl
    · have same : original = source.previous := Corner.ext replaced previous
      rewrite [same, edgeCorner_previous]
      dsimp only [slotOfCorner]
      rewrite [ite_eq_left (show (childFace (faceCount := faceCount) 0).val = 0 from rfl),
        ite_eq_right (show (2 : Fin 3).val ≠ 0 from by decide), ite_eq_right (show (2 : Fin 3).val ≠ 1 from by decide)]
      rfl
  · have different : original.face ≠ (checked.corner (.boundary selected)).face := replaced
    have notChild := oldFace_not_child source.face original.face different
    have notZero : (oldFace source.face original.face).val ≠ 0 := by omega0
    have notOne : (oldFace source.face original.face).val ≠ 1 := by omega0
    rewrite [edgeCorner_unchanged checked selected original different]
    dsimp only [oldCorner, slotOfCorner]
    rewrite [ite_eq_right notZero, ite_eq_right notOne, originalFace_oldFace]
    rfl

/-- Every actual enlarged corner is an original outgoing occurrence, one radial orientation or the new boundary half. -/
theorem corner_cases (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (corner : Corner (ofBoundary checked selected)) :
    (∃ original : Corner owner, corner = edgeCorner checked selected original) ∨
      (∃ reversed : Bool, corner = radialCorner checked selected reversed) ∨
        corner = secondHalfCorner checked selected := by
  let source := checked.corner (.boundary selected)
  by_cases zero : corner.face.val = 0
  · have face : corner.face = childFace 0 := Fin.ext zero
    rcases Cases.three corner.position with first | second | third
    · apply Or.inl
      exact ⟨source, (Corner.ext face first).trans (edgeCorner_source checked selected).symm⟩
    · apply Or.inr
      apply Or.inl
      exact ⟨false, Corner.ext face second⟩
    · apply Or.inl
      exact ⟨source.previous, (Corner.ext face third).trans (edgeCorner_previous checked selected).symm⟩
  · by_cases one : corner.face.val = 1
    · have face : corner.face = childFace 1 := Fin.ext one
      rcases Cases.three corner.position with first | second | third
      · exact .inr (.inr (Corner.ext face first))
      · apply Or.inl
        exact ⟨source.next, (Corner.ext face second).trans (edgeCorner_next checked selected).symm⟩
      · apply Or.inr
        apply Or.inl
        exact ⟨true, Corner.ext face third⟩
    · have unchanged : ¬ corner.face.val < 2 := by omega0
      let original : Corner owner := ⟨originalFace source.face corner.face, corner.position⟩
      have different := originalFace_ne_selected source.face corner.face unchanged
      apply Or.inl
      refine ⟨original, ?_⟩
      rewrite [edgeCorner_unchanged checked selected original different]
      apply Corner.ext
      · exact (oldFace_originalFace source.face corner.face unchanged).symm
      · rfl

/-- Every actual enlarged slot is an injected original slot, a new radial orientation or the second boundary half. -/
theorem slot_cases (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (slot : Slot (ofBoundary checked selected)) :
    (∃ original : Slot owner, slot = oldSlot checked selected original) ∨
      (∃ reversed : Bool, slot = radialSlot checked selected reversed) ∨
        slot = .boundary (halfIndex checked selected 1) := by
  cases slot with
  | boundary index =>
      by_cases first : index.val = 0
      · apply Or.inl
        refine ⟨.boundary selected, ?_⟩
        dsimp only [oldSlot]
        rewrite [dite_eq_left rfl]
        exact congrArg Slot.boundary (Fin.ext first)
      · by_cases second : index.val = 1
        · exact .inr (.inr (congrArg Slot.boundary (Fin.ext second)))
        · have unchanged : 2 ≤ index.val := by omega0
          let original := originalBoundary checked selected index unchanged
          have different := originalBoundary_ne_selected checked selected index unchanged
          apply Or.inl
          refine ⟨.boundary original, ?_⟩
          dsimp only [oldSlot]
          rewrite [dite_eq_right different]
          exact congrArg Slot.boundary (oldBoundary_originalBoundary checked selected index unchanged).symm
  | interior index reversed =>
      by_cases old : index.val < owner.internalEdges.length
      · apply Or.inl
        exact ⟨.interior ⟨index.val, old⟩ reversed, congrArg (fun index => Slot.interior index reversed) (Fin.ext rfl)⟩
      · have bound : index.val < owner.internalEdges.length + 1 :=
          Nat.lt_of_lt_of_eq index.isLt (internal_count checked selected)
        have radial : index = radialIndex checked selected := Fin.ext (by
          change index.val = owner.internalEdges.length
          omega0)
        exact .inr (.inl ⟨reversed, congrArg (fun index => Slot.interior index reversed) radial⟩)

/-- Assigning and recovering every actual enlarged corner preserves that same original or new occurrence. -/
theorem corner_slot_inverse (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (corner : Corner (ofBoundary checked selected)) :
    cornerOfSlot checked selected (slotOfCorner checked selected corner) = corner := by
  rcases corner_cases checked selected corner with ⟨original, same⟩ | ⟨reversed, same⟩ | same
  · rewrite [same, slotOfCorner_edgeCorner, cornerOfSlot_oldSlot, checked.corner_slot]
    rfl
  · rewrite [same, slotOfCorner_radialCorner, cornerOfSlot_radialSlot]
    rfl
  · rewrite [same, slotOfCorner_secondHalf, cornerOfSlot_secondHalf]
    rfl

/-- Recovering and assigning every actual enlarged slot preserves that same original or new cell orientation. -/
theorem slot_corner_inverse (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (slot : Slot (ofBoundary checked selected)) :
    slotOfCorner checked selected (cornerOfSlot checked selected slot) = slot := by
  rcases slot_cases checked selected slot with ⟨original, same⟩ | ⟨reversed, same⟩ | same
  · rewrite [same, cornerOfSlot_oldSlot, slotOfCorner_edgeCorner, checked.slot_corner]
    rfl
  · rewrite [same, cornerOfSlot_radialSlot, slotOfCorner_radialCorner]
    rfl
  · rewrite [same, cornerOfSlot_secondHalf, slotOfCorner_secondHalf]
    rfl

/-- An untouched original outgoing occurrence executes its same original directed edge. -/
theorem oldCorner_edge (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (different : original.face ≠ (checked.corner (.boundary selected)).face) :
    (oldCorner checked selected original different).edge = original.edge.map oldVertex := by
  apply EdgeCancellation.edge_eq_of_endpoints
  · exact oldCorner_vertex checked selected original different
  · exact oldCorner_vertex checked selected original.next different

/-- Every original outgoing occurrence except the selected split edge keeps its same original mapped edge. -/
theorem edgeCorner_edge (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (different : original ≠ checked.corner (.boundary selected)) :
    (edgeCorner checked selected original).edge = original.edge.map oldVertex := by
  let source := checked.corner (.boundary selected)
  by_cases replaced : original.face = source.face
  · rcases Corner.cyclic_positions source.position original.position with first | next | previous
    · exact False.elim (different (Corner.ext replaced first))
    · have same : original = source.next := Corner.ext replaced next
      rewrite [same, edgeCorner_next]
      change (⟨oldVertex source.next.vertex, oldVertex source.previous.vertex⟩ :
        Stokes.OrientedEdge (vertexCount + 1)) = ⟨oldVertex source.next.vertex, oldVertex source.next.next.vertex⟩
      have corners : source.next.next = source.previous :=
        Corner.ext rfl (Corner.next_next_position source.position)
      exact congrArg (fun finish => (⟨oldVertex source.next.vertex, oldVertex finish⟩ :
        Stokes.OrientedEdge (vertexCount + 1))) (congrArg Corner.vertex corners).symm
    · have same : original = source.previous := Corner.ext replaced previous
      rewrite [same, edgeCorner_previous]
      change (⟨oldVertex source.previous.vertex, oldVertex source.vertex⟩ :
        Stokes.OrientedEdge (vertexCount + 1)) =
          ⟨oldVertex source.previous.vertex, oldVertex source.previous.next.vertex⟩
      exact congrArg (fun finish => (⟨oldVertex source.previous.vertex, oldVertex finish⟩ :
        Stokes.OrientedEdge (vertexCount + 1))) (congrArg Corner.vertex (Corner.next_previous source)).symm
  · rewrite [edgeCorner_unchanged checked selected original replaced]
    exact oldCorner_edge checked selected original replaced

/-- The actual forward occurrence table preserves both directed endpoints of every original or new corner. -/
theorem slotOfCorner_edge (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (corner : Corner (ofBoundary checked selected)) : (slotOfCorner checked selected corner).edge = corner.edge := by
  let source := checked.corner (.boundary selected)
  rcases corner_cases checked selected corner with ⟨original, same⟩ | ⟨reversed, same⟩ | same
  · rewrite [same, slotOfCorner_edgeCorner]
    by_cases splitEdge : original = source
    · rewrite [splitEdge, checked.slot_corner, edgeCorner_source]
      dsimp only [oldSlot]
      rewrite [dite_eq_left rfl]
      exact half_readback checked selected 0
    · have slotDifferent : checked.slot original ≠ .boundary selected := by
        intro equal
        exact splitEdge ((checked.corner_slot original).symm.trans (congrArg checked.corner equal))
      exact (oldSlot_edge checked selected (checked.slot original) slotDifferent).trans
        ((congrArg (Stokes.OrientedEdge.map oldVertex) (checked.slot_edge original)).trans
          (edgeCorner_edge checked selected original splitEdge).symm)
  · rewrite [same, slotOfCorner_radialCorner]
    cases reversed
    · change (ofBoundary checked selected).internalEdges[(radialIndex checked selected).val]'
        (radialIndex checked selected).isLt = _
      exact radial_readback checked selected
    · change ((ofBoundary checked selected).internalEdges[(radialIndex checked selected).val]'
        (radialIndex checked selected).isLt).reverse = _
      rewrite [radial_readback]
      rfl
  · rewrite [same, slotOfCorner_secondHalf]
    exact half_readback checked selected 1

/-- The two actual children and all untouched original faces retain pairwise distinct vertex labels. -/
theorem distinctFaces (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    Corner.DistinctFaces (ofBoundary checked selected) := by
  let source := checked.corner (.boundary selected)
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
  intro index
  by_cases zero : index.val = 0
  · have position : index = childFace 0 := Fin.ext zero
    rewrite [position]
    change oldVertex source.vertex ≠ newVertex vertexCount ∧
      newVertex vertexCount ≠ oldVertex source.previous.vertex ∧
        oldVertex source.previous.vertex ≠ oldVertex source.vertex
    exact ⟨oldVertex_ne_newVertex _, Ne.symm (oldVertex_ne_newVertex _),
      fun same => firstDifferent (oldVertex_injective _ _ same)⟩
  · by_cases one : index.val = 1
    · have position : index = childFace 1 := Fin.ext one
      rewrite [position]
      change newVertex vertexCount ≠ oldVertex source.next.vertex ∧
        oldVertex source.next.vertex ≠ oldVertex source.previous.vertex ∧
          oldVertex source.previous.vertex ≠ newVertex vertexCount
      exact ⟨Ne.symm (oldVertex_ne_newVertex _),
        fun same => secondDifferent (oldVertex_injective _ _ same.symm), oldVertex_ne_newVertex _⟩
    · have unchanged : ¬ index.val < 2 := by omega0
      let original := originalFace source.face index
      have different := originalFace_ne_selected source.face index unchanged
      have parent := oldFace_readback source original different
      rewrite [oldFace_originalFace source.face index unchanged] at parent
      change (faces source index).first ≠ (faces source index).second ∧
        (faces source index).second ≠ (faces source index).third ∧
        (faces source index).third ≠ (faces source index).first
      rewrite [parent]
      have originalDistinct := checked.distinctFaces original
      exact ⟨fun same => originalDistinct.1 (oldVertex_injective _ _ same),
        fun same => originalDistinct.2.1 (oldVertex_injective _ _ same),
        fun same => originalDistinct.2.2 (oldVertex_injective _ _ same)⟩

/-- Materialize both actual target occurrence tables once while retaining the same original source cache. -/
@[expose] def gluing (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    Gluing (ofBoundary checked selected) :=
  let target := ofBoundary checked selected
  let slots := fun index => Slot.code (owner := target) (slotOfCorner checked selected (Corner.ofCode target index))
  let corners := fun index => Corner.code (owner := target) (cornerOfSlot checked selected (Slot.ofCode target index))
  Gluing.ofMaps slots corners

/-- The actual cached target tables have complete derived inverse, endpoint and distinct-face certificates. -/
theorem incidence (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    Incidence (gluing checked selected) := by
  apply Incidence.ofConditions (distinctFaces checked selected)
  · intro index
    unfold Gluing.CornerInverse gluing
    rewrite [Gluing.ofMaps_slots, Gluing.ofMaps_corners, Slot.ofCode_code,
      corner_slot_inverse, Corner.code_ofCode]
    rfl
  · intro index
    unfold Gluing.SlotInverse gluing
    rewrite [Gluing.ofMaps_corners, Gluing.ofMaps_slots, Corner.ofCode_code,
      slot_corner_inverse, Slot.code_ofCode]
    rfl
  · intro index
    unfold Gluing.CorrectEndpoints gluing
    rewrite [Gluing.ofMaps_slots, Slot.ofCode_code]
    have edges := slotOfCorner_edge checked selected (Corner.ofCode (ofBoundary checked selected) index)
    exact ⟨(congrArg Stokes.OrientedEdge.start edges).symm, (congrArg Stokes.OrientedEdge.finish edges).symm⟩

/-- The original executable incidence procedure admits the same retained enlarged boundary-split tables. -/
theorem prepare_gluing (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    prepare (gluing checked selected) = .incidence (incidence checked selected) :=
  prepare_of_incidence (incidence checked selected)

/-- The retained target forward lookup executes its exact supplied original/new slot route. -/
theorem incidence_slot (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (corner : Corner (ofBoundary checked selected)) :
    (incidence checked selected).slot corner = slotOfCorner checked selected corner := by
  unfold Incidence.slot OccurrenceIncidence.slot gluing
  rewrite [Gluing.ofMaps_slots, Corner.ofCode_code, Slot.ofCode_code]
  rfl

/-- The retained target backward lookup executes its exact supplied original/new corner route. -/
theorem incidence_corner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (slot : Slot (ofBoundary checked selected)) :
    (incidence checked selected).corner slot = cornerOfSlot checked selected slot := by
  unfold Incidence.corner OccurrenceIncidence.corner gluing
  rewrite [Gluing.ofMaps_corners, Slot.ofCode_code, Corner.ofCode_code]
  rfl

/-- Each retained original paired cell executes its same cached original corner at its explicit target injection. -/
theorem incidence_oldInternal (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (index : Fin owner.internalEdges.length) (reversed : Bool) :
    (incidence checked selected).corner (.interior (oldInternalIndex checked selected index) reversed) =
      edgeCorner checked selected (checked.corner (.interior index reversed)) := by
  change (incidence checked selected).corner (oldSlot checked selected (.interior index reversed)) = _
  exact (incidence_corner checked selected _).trans (cornerOfSlot_oldSlot checked selected _)

/-- Each actual new radial cell executes its same retained child occurrence and orientation. -/
theorem incidence_radial (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (reversed : Bool) :
    (incidence checked selected).corner (.interior (radialIndex checked selected) reversed) =
      radialCorner checked selected reversed := by
  change (incidence checked selected).corner (radialSlot checked selected reversed) = _
  exact (incidence_corner checked selected _).trans (cornerOfSlot_radialSlot checked selected reversed)

end Purelib.Topology.Surface.Triangulation.EdgeSplit
