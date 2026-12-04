module

public import Purelib.Topology.Surface.Triangulation.Insertion.Incidence
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega

/-!
# Retained occurrence tables after original-face insertion

Old outgoing edge occurrences retain their original cell slots. The six
additional radial occurrences have explicit child-face and paired-cell
positions. Both lookup directions consume the same original incidence data.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Insertion

open Purelib.Topology.Polygon
open Purelib.Data.Fin
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Data.List

variable {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- Embed one retained child position in the enlarged bounded face bank. -/
@[expose] def childFace (index : Fin 3) : Fin (faceCount + 3) :=
  ⟨index.val, by have bound := index.isLt; omega0⟩

/-- Recover the original source face index from an enlarged face's retained enumeration coordinate. -/
@[expose] def originalFace (selected : Fin (faceCount + 1)) (index : Fin (faceCount + 3)) : Fin (faceCount + 1) :=
  (faceOrder selected).forward ⟨index.val - 2, by have bound := index.isLt; omega0⟩

/-- A retained target face position recovers the exact original source index. -/
theorem originalFace_oldFace (selected index : Fin (faceCount + 1)) :
    originalFace selected (oldFace selected index) = index := by
  let frame := (faceOrder selected).backward index
  have coordinate : (⟨(oldFace selected index).val - 2, by
      have bound := (oldFace selected index).isLt
      omega0⟩ : Fin (faceCount + 1)) = frame := by
    apply Fin.ext
    change frame.val + 2 - 2 = frame.val
    omega0
  exact (congrArg (faceOrder selected).forward coordinate).trans ((faceOrder selected).forward_backward index)

/-- The target outgoing-edge occurrence corresponding to one exact original corner occurrence. -/
@[expose] def edgeCorner (selected : Fin (faceCount + 1)) (original : Corner owner) : Corner (ofFace owner selected) :=
  if replaced : original.face = selected then ⟨childFace original.position, 0⟩
  else oldCorner selected original replaced

/-- The target corner of one new radial slot retains its child position and actual opposite orientation. -/
@[expose] def radialCorner (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) (position : Fin 3) (reversed : Bool) : Corner (ofFace owner selected) :=
  if reversed then ⟨childFace (Corner.nextPosition position), 2⟩ else ⟨childFace position, 1⟩

/-- The paired new radial slot retains its appended cell position and original orientation. -/
@[expose] def radialSlot (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) (position : Fin 3) (reversed : Bool) : Slot (ofFace owner selected) :=
  .interior (radialIndex owner selected position) reversed

/-- Assign each actual enlarged corner to its retained original slot or its exact new radial cell slot.

The child's old-edge position reads the original selected face occurrence.
Its other positions use the appended radial cells; unchanged faces recover
their original face indices through the retained enumeration bijection.
-/
@[expose] def slotOfCorner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (corner : Corner (ofFace owner selected)) : Slot (ofFace owner selected) :=
  if child : corner.face.val < 3 then
    let position : Fin 3 := ⟨corner.face.val, child⟩
    if corner.position.val = 0 then oldSlot selected (checked.slot ⟨selected, position⟩)
    else if corner.position.val = 1 then radialSlot owner selected position false
    else radialSlot owner selected (Corner.previousPosition position) true
  else oldSlot selected (checked.slot ⟨originalFace selected corner.face, corner.position⟩)

/-- Recover the exact enlarged outgoing corner from an original cell slot or its appended radial position.

Original boundary and internal cells consume the original inverse lookup.
The three appended cells select their actual child corner according to the
retained pair orientation.
-/
@[expose] def cornerOfSlot (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1)) :
    Slot (ofFace owner selected) → Corner (ofFace owner selected)
  | .boundary index =>
      edgeCorner selected (checked.corner (.boundary ⟨index.val, by
        have bound := index.isLt
        have count := boundary_count owner selected
        omega0⟩))
  | .interior index reversed =>
      if original : index.val < owner.internalEdges.length then
        edgeCorner selected (checked.corner (.interior ⟨index.val, original⟩ reversed))
      else radialCorner owner selected ⟨index.val - owner.internalEdges.length, by
        have bound := index.isLt
        have count := internal_count owner selected
        omega0⟩ reversed

/-- Reading an injected original slot recovers its same exact original outgoing-edge occurrence. -/
theorem cornerOfSlot_oldSlot (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Slot owner) :
    cornerOfSlot checked selected (oldSlot selected original) = edgeCorner selected (checked.corner original) := by
  cases original with
  | boundary index => rfl
  | interior index reversed =>
      dsimp only [oldSlot, cornerOfSlot, oldInternalIndex]
      rewrite [dite_eq_left index.isLt]
      rfl

/-- An untouched face's retained target position lies beyond all three child positions. -/
theorem oldFace_not_child (selected index : Fin (faceCount + 1)) (different : index ≠ selected) :
    ¬ (oldFace selected index).val < 3 := by
  have frameDifferent : (faceOrder selected).backward index ≠ 0 := by
    intro zero
    have restored := (faceOrder selected).forward_backward index
    rewrite [zero, faceOrder_first] at restored
    exact different restored.symm
  have nonzero : ((faceOrder selected).backward index).val ≠ 0 :=
    fun zero => frameDifferent (Fin.ext zero)
  change ¬ ((faceOrder selected).backward index).val + 2 < 3
  omega0

/-- Assigning an original outgoing occurrence retains its same exact original cell slot. -/
theorem slotOfCorner_edgeCorner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Corner owner) :
    slotOfCorner checked selected (edgeCorner selected original) = oldSlot selected (checked.slot original) := by
  unfold edgeCorner
  split
  · rename_i replaced
    dsimp only [slotOfCorner, childFace]
    rewrite [dite_eq_left original.position.isLt]
    change oldSlot selected (checked.slot ⟨selected, original.position⟩) = _
    apply congrArg (oldSlot selected)
    apply congrArg checked.slot
    exact Corner.ext replaced.symm rfl
  · rename_i unchanged
    dsimp only [slotOfCorner, oldCorner]
    rewrite [dite_eq_right (oldFace_not_child selected original.face unchanged), originalFace_oldFace]
    rfl

/-- The two enlarged lookup directions recover every injected original edge-cell slot. -/
theorem slot_corner_old (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (original : Slot owner) :
    slotOfCorner checked selected (cornerOfSlot checked selected (oldSlot selected original)) =
      oldSlot selected original := by
  rewrite [cornerOfSlot_oldSlot, slotOfCorner_edgeCorner, checked.slot_corner]
  rfl

/-- Reading a new radial slot recovers its exact child-face corner and pair orientation. -/
theorem cornerOfSlot_radialSlot (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (position : Fin 3) (reversed : Bool) :
    cornerOfSlot checked selected (radialSlot owner selected position reversed) =
      radialCorner owner selected position reversed := by
  have notOld : ¬ owner.internalEdges.length + position.val < owner.internalEdges.length := by omega0
  dsimp only [radialSlot, cornerOfSlot, radialIndex]
  rewrite [dite_eq_right notOld]
  apply congrArg (fun position => radialCorner owner selected position reversed)
  apply Fin.ext
  change owner.internalEdges.length + position.val - owner.internalEdges.length = position.val
  omega0

/-- Assigning a new radial corner retains its exact appended cell and pair orientation. -/
theorem slotOfCorner_radialCorner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (position : Fin 3) (reversed : Bool) :
    slotOfCorner checked selected (radialCorner owner selected position reversed) =
      radialSlot owner selected position reversed := by
  cases reversed
  · change slotOfCorner checked selected ⟨childFace position, 1⟩ = _
    dsimp only [slotOfCorner, childFace]
    rewrite [dite_eq_left position.isLt]
    rfl
  · change slotOfCorner checked selected ⟨childFace (Corner.nextPosition position), 2⟩ = _
    dsimp only [slotOfCorner, childFace]
    rewrite [dite_eq_left (Corner.nextPosition position).isLt]
    change radialSlot owner selected (Corner.previousPosition (Corner.nextPosition position)) true = _
    rewrite [Corner.previous_next_position]
    rfl

/-- Every enlarged slot is an injected original occurrence or one of the six actual new radial occurrences. -/
theorem slot_cases (selected : Fin (faceCount + 1)) (slot : Slot (ofFace owner selected)) :
    (∃ original : Slot owner, slot = oldSlot selected original) ∨
      (∃ position : Fin 3, ∃ reversed : Bool, slot = radialSlot owner selected position reversed) := by
  cases slot with
  | boundary index =>
      have bound := index.isLt
      have count := boundary_count owner selected
      let original : Fin owner.boundary.length := ⟨index.val, by omega0⟩
      exact .inl ⟨.boundary original, rfl⟩
  | interior index reversed =>
      by_cases retained : index.val < owner.internalEdges.length
      · exact .inl ⟨.interior ⟨index.val, retained⟩ reversed, rfl⟩
      · have bound := index.isLt
        have count := internal_count owner selected
        let position : Fin 3 := ⟨index.val - owner.internalEdges.length, by omega0⟩
        apply Or.inr
        refine ⟨position, reversed, ?_⟩
        apply congrArg (fun index => Slot.interior index reversed)
        apply Fin.ext
        change index.val = owner.internalEdges.length + (index.val - owner.internalEdges.length)
        omega0

/-- The two retained enlarged lookup directions recover every actual enlarged cell slot. -/
theorem slot_corner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (slot : Slot (ofFace owner selected)) : slotOfCorner checked selected (cornerOfSlot checked selected slot) = slot :=
  by
    rcases slot_cases selected slot with ⟨original, same⟩ | ⟨position, reversed, same⟩
    · cases same
      exact slot_corner_old checked selected original
    · cases same
      rewrite [cornerOfSlot_radialSlot, slotOfCorner_radialCorner]
      rfl

/-- An untouched target position recovers itself after passing through its original source index. -/
theorem oldFace_originalFace (selected : Fin (faceCount + 1)) (index : Fin (faceCount + 3))
    (unchanged : ¬ index.val < 3) : oldFace selected (originalFace selected index) = index := by
  let coordinate : Fin (faceCount + 1) := ⟨index.val - 2, by have bound := index.isLt; omega0⟩
  have restored := (faceOrder selected).backward_forward coordinate
  change (faceOrder selected).backward (originalFace selected index) = coordinate at restored
  apply Fin.ext
  change ((faceOrder selected).backward (originalFace selected index)).val + 2 = index.val
  rewrite [restored]
  change index.val - 2 + 2 = index.val
  omega0

/-- An untouched target face comes from a source index distinct from the replaced original face. -/
theorem originalFace_ne_selected (selected : Fin (faceCount + 1)) (index : Fin (faceCount + 3))
    (unchanged : ¬ index.val < 3) : originalFace selected index ≠ selected := by
  intro same
  let coordinate : Fin (faceCount + 1) := ⟨index.val - 2, by have bound := index.isLt; omega0⟩
  have image : (faceOrder selected).forward coordinate = (faceOrder selected).forward 0 :=
    same.trans (faceOrder_first selected).symm
  have original := (faceOrder selected).forward_injective image
  have values := congrArg Fin.val original
  change index.val - 2 = 0 at values
  omega0

/-- Every enlarged corner is an injected original outgoing occurrence or an actual new radial occurrence.

The three child old-edge positions correspond to the selected original
face. Their remaining six positions are radial occurrences. Every untouched
face recovers its own original index through the same retained bijection.
-/
theorem corner_cases (selected : Fin (faceCount + 1)) (corner : Corner (ofFace owner selected)) :
    (∃ original : Corner owner, corner = edgeCorner selected original) ∨
      (∃ position : Fin 3, ∃ reversed : Bool, corner = radialCorner owner selected position reversed) := by
  by_cases child : corner.face.val < 3
  · let position : Fin 3 := ⟨corner.face.val, child⟩
    by_cases zero : corner.position.val = 0
    · apply Or.inl
      refine ⟨⟨selected, position⟩, ?_⟩
      unfold edgeCorner
      rewrite [dite_eq_left (show selected = selected from rfl)]
      apply Corner.ext
      · apply Fin.ext
        rfl
      · exact Fin.ext zero
    · by_cases one : corner.position.val = 1
      · apply Or.inr
        refine ⟨position, false, ?_⟩
        change corner = ⟨childFace position, 1⟩
        apply Corner.ext
        · apply Fin.ext
          rfl
        · exact Fin.ext one
      · apply Or.inr
        refine ⟨Corner.previousPosition position, true, ?_⟩
        change corner = ⟨childFace (Corner.nextPosition (Corner.previousPosition position)), 2⟩
        rewrite [Corner.next_previous_position]
        apply Corner.ext
        · apply Fin.ext
          rfl
        · apply Fin.ext
          have bound := corner.position.isLt
          change corner.position.val = 2
          omega0
  · let original : Corner owner := ⟨originalFace selected corner.face, corner.position⟩
    have different : original.face ≠ selected := originalFace_ne_selected selected corner.face child
    apply Or.inl
    refine ⟨original, ?_⟩
    unfold edgeCorner
    rewrite [dite_eq_right different]
    change corner = ⟨oldFace selected (originalFace selected corner.face), corner.position⟩
    exact Corner.ext (oldFace_originalFace selected corner.face child).symm rfl

/-- The two retained enlarged lookup directions recover every actual enlarged corner occurrence. -/
theorem corner_slot (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (corner : Corner (ofFace owner selected)) :
    cornerOfSlot checked selected (slotOfCorner checked selected corner) = corner := by
  rcases corner_cases selected corner with ⟨original, same⟩ | ⟨position, reversed, same⟩
  · cases same
    rewrite [slotOfCorner_edgeCorner, cornerOfSlot_oldSlot, checked.corner_slot]
    rfl
  · cases same
    rewrite [slotOfCorner_radialCorner, cornerOfSlot_radialSlot]
    rfl

/-- Materialize both enlarged occurrence tables once from their same original incidence and selected face. -/
@[expose] def gluing (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1)) :
    Gluing (ofFace owner selected) :=
  let target := ofFace owner selected
  Gluing.ofMaps (owner := target)
    (fun index => Slot.code (owner := target) (slotOfCorner checked selected (Corner.ofCode target index)))
    (fun index => Corner.code (owner := target) (cornerOfSlot checked selected (Slot.ofCode target index)))

/-- The stored enlarged forward table reads its exact original or radial slot at every corner. -/
theorem gluing_slot (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (corner : Corner (ofFace owner selected)) :
    (gluing checked selected).slots corner.code = (slotOfCorner checked selected corner).code := by
  rewrite [gluing, Gluing.ofMaps_slots, Corner.ofCode_code]
  rfl

/-- The stored enlarged backward table reads its exact original or radial corner at every slot. -/
theorem gluing_corner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (slot : Slot (ofFace owner selected)) :
    (gluing checked selected).corners slot.code = (cornerOfSlot checked selected slot).code := by
  rewrite [gluing, Gluing.ofMaps_corners, Slot.ofCode_code]
  rfl

/-- The materialized enlarged tables recover every bounded original target corner code. -/
theorem gluing_cornerInverse (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (index : Fin ((faceCount + 3) * 3)) : (gluing checked selected).CornerInverse index := by
  unfold Gluing.CornerInverse
  have forward := gluing_slot checked selected (Corner.ofCode (ofFace owner selected) index)
  rewrite [Corner.code_ofCode] at forward
  rewrite [forward, gluing_corner, corner_slot, Corner.code_ofCode]
  rfl

/-- The materialized enlarged tables recover every bounded original target cell-slot code. -/
theorem gluing_slotInverse (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (index : Fin (slotCount (ofFace owner selected))) : (gluing checked selected).SlotInverse index := by
  unfold Gluing.SlotInverse
  have backward := gluing_corner checked selected (Slot.ofCode (ofFace owner selected) index)
  rewrite [Slot.code_ofCode] at backward
  rewrite [backward, gluing_slot, slot_corner, Slot.code_ofCode]
  rfl

/-- Injecting original vertices preserves their original distinctness. -/
theorem oldVertex_injective (first second : Fin vertexCount) (same : oldVertex first = oldVertex second) :
    first = second := by
  have values := congrArg Fin.val same
  change first.val = second.val at values
  exact Fin.ext values

/-- The appended vertex differs from every original injected vertex. -/
theorem oldVertex_ne_newVertex (vertex : Fin vertexCount) : oldVertex vertex ≠ newVertex vertexCount := by
  intro same
  have values := congrArg Fin.val same
  change vertex.val = vertexCount at values
  have bound := vertex.isLt
  omega0

/-- Every child position reads its own actual selected-original-face triangle. -/
theorem faces_child (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) (position : Fin 3) :
    (ofFace owner selected).faces (childFace position) = children (owner.faces selected) position := by
  rcases Cases.three position with position | position | position <;> cases position <;> rfl

/-- The injected outgoing occurrence retains both exact original endpoint indices. -/
theorem edgeCorner_edge (selected : Fin (faceCount + 1)) (original : Corner owner) :
    (edgeCorner selected original).edge = original.edge.map oldVertex := by
  unfold edgeCorner
  split
  · rename_i replaced
    rcases Cases.three original.position with position | position | position <;> rewrite [position]
    all_goals
      unfold Corner.edge Corner.vertex Corner.next
      rewrite [replaced, position]
      rfl
  · rename_i unchanged
    apply EdgeCancellation.edge_eq_of_endpoints
    · exact oldCorner_vertex selected original unchanged
    · exact oldCorner_vertex selected original.next unchanged

/-- The appended radial position reads its exact retained radial edge. -/
theorem radial_readback (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) (position : Fin 3) :
    (ofFace owner selected).internalEdges[(radialIndex owner selected position).val]'
      (radialIndex owner selected position).isLt =
        (radialEdges (owner.faces selected))[position.val]'position.isLt := by
  let mapped := owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex)
  let radial := radialEdges (owner.faces selected)
  have mappedLength : mapped.length = owner.internalEdges.length := Map.length_map _ _
  have shiftedBound : mapped.length + position.val < (mapped ++ radial).length := by
    have bound := position.isLt
    have count := Append.length_append mapped radial
    change mapped.length + position.val < (mapped ++ radial).length
    change (mapped ++ radial).length = mapped.length + 3 at count
    omega0
  have read := Append.getElem_append_right mapped radial position.val position.isLt shiftedBound
  have offset := congrArg (fun count : Nat => count + position.val) mappedLength
  have shifted := getElem_congr (rfl : mapped ++ radial = mapped ++ radial) offset shiftedBound
  exact shifted.symm.trans read

/-- The actual new radial corner reads the same oriented retained radial-cell edge. -/
theorem radialCorner_edge (selected : Fin (faceCount + 1)) (position : Fin 3) (reversed : Bool) :
    (radialCorner owner selected position reversed).edge = (radialSlot owner selected position reversed).edge := by
  cases reversed
  · change (⟨childFace position, 1⟩ : Corner (ofFace owner selected)).edge =
      (ofFace owner selected).internalEdges[(radialIndex owner selected position).val]'
        (radialIndex owner selected position).isLt
    rewrite [radial_readback]
    rcases Cases.three position with position | position | position <;> cases position <;> rfl
  · change (⟨childFace (Corner.nextPosition position), 2⟩ : Corner (ofFace owner selected)).edge =
      ((ofFace owner selected).internalEdges[(radialIndex owner selected position).val]'
        (radialIndex owner selected position).isLt).reverse
    rewrite [radial_readback]
    rcases Cases.three position with position | position | position <;> cases position <;> rfl

/-- Every enlarged corner and its assigned slot have precisely the same actual oriented edge. -/
theorem slotOfCorner_edge (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (corner : Corner (ofFace owner selected)) :
    (slotOfCorner checked selected corner).edge = corner.edge := by
  rcases corner_cases selected corner with ⟨original, same⟩ | ⟨position, reversed, same⟩
  · cases same
    rewrite [slotOfCorner_edgeCorner, oldSlot_edge, checked.slot_edge, edgeCorner_edge]
    rfl
  · cases same
    rewrite [slotOfCorner_radialCorner]
    exact (radialCorner_edge selected position reversed).symm

/-- Every materialized enlarged occurrence correspondence preserves both actual original endpoints. -/
theorem gluing_endpoints (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (index : Fin ((faceCount + 3) * 3)) : (gluing checked selected).CorrectEndpoints index := by
  have forward := gluing_slot checked selected (Corner.ofCode (ofFace owner selected) index)
  rewrite [Corner.code_ofCode] at forward
  unfold Gluing.CorrectEndpoints
  rewrite [forward, Slot.ofCode_code]
  have same := slotOfCorner_edge checked selected (Corner.ofCode (ofFace owner selected) index)
  exact ⟨(congrArg Stokes.OrientedEdge.start same).symm, (congrArg Stokes.OrientedEdge.finish same).symm⟩

/-- A distinct original triangle's three children retain distinct old endpoints and the appended new vertex.

The injected original labels keep their old inequalities. The new final
vertex lies beyond every original vertex's retained bound.
-/
private theorem children_distinct (face : Stokes.OrientedTriangle vertexCount)
    (distinct : face.first ≠ face.second ∧ face.second ≠ face.third ∧ face.third ≠ face.first)
    (position : Fin 3) :
    (children face position).first ≠ (children face position).second ∧
      (children face position).second ≠ (children face position).third ∧
        (children face position).third ≠ (children face position).first := by
  rcases Cases.three position with position | position | position <;> cases position
  · change oldVertex face.first ≠ oldVertex face.second ∧ oldVertex face.second ≠ newVertex vertexCount ∧
      newVertex vertexCount ≠ oldVertex face.first
    exact ⟨fun same => distinct.1 (oldVertex_injective _ _ same), oldVertex_ne_newVertex _,
      Ne.symm (oldVertex_ne_newVertex _)⟩
  · change oldVertex face.second ≠ oldVertex face.third ∧ oldVertex face.third ≠ newVertex vertexCount ∧
      newVertex vertexCount ≠ oldVertex face.second
    exact ⟨fun same => distinct.2.1 (oldVertex_injective _ _ same), oldVertex_ne_newVertex _,
      Ne.symm (oldVertex_ne_newVertex _)⟩
  · change oldVertex face.third ≠ oldVertex face.first ∧ oldVertex face.first ≠ newVertex vertexCount ∧
      newVertex vertexCount ≠ oldVertex face.third
    exact ⟨fun same => distinct.2.2 (oldVertex_injective _ _ same), oldVertex_ne_newVertex _,
      Ne.symm (oldVertex_ne_newVertex _)⟩

/-- Every actual enlarged face has distinct vertex labels inherited from the original incidence. -/
theorem distinctFaces (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1)) :
    Corner.DistinctFaces (ofFace owner selected) := by
  intro index
  by_cases child : index.val < 3
  · let position : Fin 3 := ⟨index.val, child⟩
    have face : childFace position = index := Fin.ext rfl
    rewrite [← face, faces_child]
    exact children_distinct (owner.faces selected) (checked.distinctFaces selected) position
  · have original := oldFace_readback owner selected (originalFace selected index)
      (originalFace_ne_selected selected index child)
    rewrite [oldFace_originalFace selected index child] at original
    rewrite [original]
    have distinct := checked.distinctFaces (originalFace selected index)
    exact ⟨fun same => distinct.1 (oldVertex_injective _ _ same),
      fun same => distinct.2.1 (oldVertex_injective _ _ same),
      fun same => distinct.2.2 (oldVertex_injective _ _ same)⟩

/-- The actual enlarged occurrence tables have distinct faces, both inverse laws and exact endpoint agreement. -/
theorem incidence (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1)) :
    Incidence (gluing checked selected) :=
  Incidence.ofConditions (distinctFaces checked selected) (gluing_cornerInverse checked selected)
    (gluing_slotInverse checked selected) (gluing_endpoints checked selected)

/-- The original public checker admits the exact retained enlarged occurrence tables. -/
theorem prepare_gluing (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1)) :
    Triangulation.prepare (gluing checked selected) = .incidence (incidence checked selected) :=
  Triangulation.prepare_of_incidence (incidence checked selected)

/-- The enlarged incidence reads the same retained original or new radial slot map. -/
theorem incidence_slot (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (corner : Corner (ofFace owner selected)) :
    (incidence checked selected).slot corner = slotOfCorner checked selected corner := by
  unfold Incidence.slot OccurrenceIncidence.slot
  rewrite [gluing_slot, Slot.ofCode_code]
  rfl

/-- The enlarged incidence reads the same retained original or new radial corner map. -/
theorem incidence_corner (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (slot : Slot (ofFace owner selected)) :
    (incidence checked selected).corner slot = cornerOfSlot checked selected slot := by
  unfold Incidence.corner OccurrenceIncidence.corner
  rewrite [gluing_corner, Corner.ofCode_code]
  rfl

/-- Each retained original paired cell executes its same cached original corner at its explicit target injection. -/
theorem incidence_oldInternal (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (index : Fin owner.internalEdges.length) (reversed : Bool) :
    (incidence checked selected).corner (.interior (oldInternalIndex owner selected index) reversed) =
      edgeCorner selected (checked.corner (.interior index reversed)) := by
  change (incidence checked selected).corner (oldSlot selected (.interior index reversed)) = _
  exact (incidence_corner checked selected _).trans (cornerOfSlot_oldSlot checked selected _)

/-- Each actual new radial cell executes its same retained child occurrence and orientation. -/
theorem incidence_radial (checked : Incidence sourceGluing) (selected : Fin (faceCount + 1))
    (position : Fin 3) (reversed : Bool) :
    (incidence checked selected).corner (.interior (radialIndex owner selected position) reversed) =
      radialCorner owner selected position reversed := by
  change (incidence checked selected).corner (radialSlot owner selected position reversed) = _
  exact (incidence_corner checked selected _).trans (cornerOfSlot_radialSlot checked selected position reversed)

end Purelib.Topology.Surface.Triangulation.Insertion

namespace Purelib.Topology.Surface.Triangulation.Insertion

variable {faceCount : Nat}

/-- Every actual inserted child retains the selected original face as its source parent. -/
theorem originalFace_childFace (selected : Fin (faceCount + 1)) (position : Fin 3) :
    originalFace selected (childFace position) = selected := by
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
    rfl | rfl | rfl
  all_goals
    change (faceOrder selected).forward 0 = selected
    exact faceOrder_first selected

end Purelib.Topology.Surface.Triangulation.Insertion
