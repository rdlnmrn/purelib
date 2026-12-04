module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit
public import Purelib.Data.List.GetD
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.Prefix.Take
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original edge-cell and corner parents after boundary splitting

The original requested cell has two explicitly retained half-cell positions.
Every other original boundary cell and every original internal cell has a
bounded target injection and exact original bank readback. Original cell
parents stay distinct independently of projected endpoint coincidence.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex faceOrder faceOrder_first)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- The first or second half retains its exact bounded position in the enlarged original boundary bank. -/
@[expose] def halfIndex (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (position : Fin 2) : Fin (ofBoundary checked selected).boundary.length :=
  ⟨position.val, by
    rewrite [boundary_count]
    have selectedBound := selected.isLt
    have halfBound := position.isLt
    omega0⟩

/-- An unchanged original boundary cell keeps an explicit target position after the two selected halves. -/
@[expose] def oldBoundaryIndex (checked : Incidence sourceGluing) (selected index : Fin owner.boundary.length)
    (different : index ≠ selected) : Fin (ofBoundary checked selected).boundary.length :=
  ⟨2 + if index.val < selected.val then index.val else index.val - 1, by
    rewrite [boundary_count]
    have bound := index.isLt
    have selectedBound := selected.isLt
    have unequal : index.val ≠ selected.val := fun same => different (Fin.ext same)
    split <;> omega0⟩

/-- The retained target position reads its same original boundary occurrence through the original vertex injection. -/
theorem oldBoundary_readback (checked : Incidence sourceGluing) (selected index : Fin owner.boundary.length)
    (different : index ≠ selected) :
    (ofBoundary checked selected).boundary[(oldBoundaryIndex checked selected index different).val]'
      (oldBoundaryIndex checked selected index different).isLt =
      (owner.boundary[index.val]'index.isLt).map oldVertex := by
  let before := (owner.boundary.take selected.val).map (Stokes.OrientedEdge.map oldVertex)
  let after := (owner.boundary.drop (selected.val + 1)).map (Stokes.OrientedEdge.map oldVertex)
  let halves := boundaryHalves (checked.corner (.boundary selected))
  have beforeLength : before.length = selected.val :=
    (Map.length_map _ _).trans (Prefix.Take.length_take_of_le (Nat.le_of_lt selected.isLt))
  have afterLength : after.length = owner.boundary.length - (selected.val + 1) :=
    (Map.length_map _ _).trans (Prefix.Take.length_drop _ _)
  by_cases lower : index.val < selected.val
  · have prefixBound : index.val < (owner.boundary.take selected.val).length := by
      rewrite [Prefix.Take.length_take_of_le (Nat.le_of_lt selected.isLt)]
      exact lower
    have beforeBound : index.val < before.length := beforeLength.symm ▸ lower
    have restBound : index.val < (before ++ after).length := by
      rewrite [Append.length_append]
      exact Nat.lt_of_lt_of_le beforeBound (Nat.le_add_right _ _)
    have totalBound : halves.length + index.val < (halves ++ (before ++ after)).length := by
      rewrite [Append.length_append]
      exact Nat.add_lt_add_left restBound _
    have read := (Append.getElem_append_right halves (before ++ after) index.val restBound totalBound).trans
      ((Append.getElem_append_left before after index.val beforeBound restBound).trans
        ((Map.getElem_map (Stokes.OrientedEdge.map oldVertex) (owner.boundary.take selected.val)
          index.val prefixBound beforeBound).trans
          (congrArg (Stokes.OrientedEdge.map oldVertex)
            (getElem_take owner.boundary selected.val index.val prefixBound index.isLt))))
    change ((halves ++ before) ++ after)[(oldBoundaryIndex checked selected index different).val]'_ = _
    have same : (oldBoundaryIndex checked selected index different).val = halves.length + index.val := by
      change 2 + (if index.val < selected.val then index.val else index.val - 1) = 2 + index.val
      rewrite [ite_eq_left lower]
      rfl
    exact (getElem_congr (Append.append_assoc halves before after) same _).trans read
  · have unequal : index.val ≠ selected.val := fun same => different (Fin.ext same)
    have above : selected.val < index.val := by omega0
    let coordinate := index.val - (selected.val + 1)
    have restored : selected.val + 1 + coordinate = index.val := by dsimp only [coordinate]; omega0
    have suffixBound : coordinate < (owner.boundary.drop (selected.val + 1)).length := by
      rewrite [Prefix.Take.length_drop]
      have bound := index.isLt
      dsimp only [coordinate]
      omega0
    have afterBound : coordinate < after.length := (Map.length_map _ _).symm ▸ suffixBound
    have totalBound : (halves ++ before).length + coordinate < ((halves ++ before) ++ after).length := by
      rewrite [Append.length_append, Append.length_append, Append.length_append]
      exact Nat.add_lt_add_left afterBound _
    have read := (Append.getElem_append_right (halves ++ before) after coordinate afterBound totalBound).trans
      ((Map.getElem_map (Stokes.OrientedEdge.map oldVertex) (owner.boundary.drop (selected.val + 1))
        coordinate suffixBound afterBound).trans
        (congrArg (Stokes.OrientedEdge.map oldVertex)
          ((getElem_drop owner.boundary (selected.val + 1) coordinate suffixBound (restored.symm ▸ index.isLt)).trans
            (getElem_congr rfl restored _))))
    have same : (oldBoundaryIndex checked selected index different).val = (halves ++ before).length + coordinate := by
      change 2 + (if index.val < selected.val then index.val else index.val - 1) = _
      rewrite [ite_eq_right lower, Append.length_append, beforeLength]
      change 2 + (index.val - 1) = (2 + selected.val) + coordinate
      dsimp only [coordinate]
      omega0
    exact (getElem_congr rfl same _).trans read

/-- Different unchanged original boundary cells remain different target bank occurrences. -/
theorem oldBoundaryIndex_injective (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (first second : Fin owner.boundary.length) (firstDifferent : first ≠ selected) (secondDifferent : second ≠ selected)
    (same : oldBoundaryIndex checked selected first firstDifferent =
      oldBoundaryIndex checked selected second secondDifferent) : first = second := by
  have values := congrArg Fin.val same
  have firstUnequal : first.val ≠ selected.val := fun equal => firstDifferent (Fin.ext equal)
  have secondUnequal : second.val ≠ selected.val := fun equal => secondDifferent (Fin.ext equal)
  change 2 + (if first.val < selected.val then first.val else first.val - 1) =
    2 + (if second.val < selected.val then second.val else second.val - 1) at values
  apply Fin.ext
  split at values <;> split at values <;> omega0

/-- Every original internal cell retains its original natural position before the appended radial cell. -/
@[expose] def oldInternalIndex (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (index : Fin owner.internalEdges.length) : Fin (ofBoundary checked selected).internalEdges.length :=
  ⟨index.val, by rewrite [internal_count]; exact Nat.lt_succ_of_lt index.isLt⟩

/-- The target's retained internal cell executes the same original bounded bank entry. -/
theorem oldInternal_readback (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (index : Fin owner.internalEdges.length) :
    (ofBoundary checked selected).internalEdges[(oldInternalIndex checked selected index).val]'
      (oldInternalIndex checked selected index).isLt =
      (owner.internalEdges[index.val]'index.isLt).map oldVertex :=
  (Append.getElem_append_left (owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex)) [_]
    index.val (by rewrite [Map.length_map]; exact index.isLt) (oldInternalIndex checked selected index).isLt).trans
      (Map.getElem_map _ _ index.val index.isLt _)

/-- The new radial cell occupies the first position after the same complete original internal-cell bank. -/
@[expose] def radialIndex (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    Fin (ofBoundary checked selected).internalEdges.length :=
  ⟨owner.internalEdges.length, by rewrite [internal_count]; exact Nat.lt_succ_self _⟩

/-- Every retained target internal index preserves original cell occurrence identity. -/
theorem oldInternalIndex_injective (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (first second : Fin owner.internalEdges.length)
    (same : oldInternalIndex checked selected first = oldInternalIndex checked selected second) : first = second := by
  have values := congrArg Fin.val same
  exact Fin.ext values

/-- Each selected half reads the corresponding actual ordered half-edge bank entry. -/
theorem half_readback (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (position : Fin 2) :
    (ofBoundary checked selected).boundary[(halfIndex checked selected position).val]'
      (halfIndex checked selected position).isLt =
      (boundaryHalves (checked.corner (.boundary selected)))[position.val]'(by exact position.isLt) := by
  let halves := boundaryHalves (checked.corner (.boundary selected))
  let before := (owner.boundary.take selected.val).map (Stokes.OrientedEdge.map oldVertex)
  let after := (owner.boundary.drop (selected.val + 1)).map (Stokes.OrientedEdge.map oldVertex)
  have bound : position.val < (halves ++ before).length := by
    rewrite [Append.length_append]
    exact Nat.lt_of_lt_of_le position.isLt (Nat.le_add_right _ _)
  exact (Append.getElem_append_left (halves ++ before) after position.val bound
    (halfIndex checked selected position).isLt).trans
      (Append.getElem_append_left halves before position.val position.isLt bound)

/-- No unchanged original boundary occurrence is identified with either half of the selected original cell. -/
theorem oldBoundaryIndex_ne_half (checked : Incidence sourceGluing) (selected index : Fin owner.boundary.length)
    (different : index ≠ selected) (half : Fin 2) :
    oldBoundaryIndex checked selected index different ≠ halfIndex checked selected half := by
  intro same
  have values := congrArg Fin.val same
  have bound := half.isLt
  change 2 + (if index.val < selected.val then index.val else index.val - 1) = half.val at values
  split at values <;> omega0

/-- The two retained halves are distinct actual boundary-cell bank occurrences. -/
theorem halfIndex_injective (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (first second : Fin 2) (same : halfIndex checked selected first = halfIndex checked selected second) :
    first = second := by
  have values := congrArg Fin.val same
  exact Fin.ext values

/-- The appended radial position reads its actual retained new radial edge. -/
theorem radial_readback (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    (ofBoundary checked selected).internalEdges[(radialIndex checked selected).val]'
      (radialIndex checked selected).isLt = radialEdge (checked.corner (.boundary selected)) := by
  let old := owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex)
  let radial := radialEdge (checked.corner (.boundary selected))
  have offset : (radialIndex checked selected).val = old.length + 0 := by
    change owner.internalEdges.length = old.length + 0
    exact ((Nat.add_zero old.length).trans (Map.length_map _ _)).symm
  have bound : old.length + 0 < (old ++ [radial]).length := by
    rewrite [← offset]
    exact (radialIndex checked selected).isLt
  exact (getElem_congr rfl offset (radialIndex checked selected).isLt).trans
    (Append.getElem_append_right old [radial] 0 (Nat.zero_lt_succ 0) bound)

/-- The appended radial occurrence is distinct from every retained original internal-cell position. -/
theorem oldInternalIndex_ne_radial (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (index : Fin owner.internalEdges.length) :
    oldInternalIndex checked selected index ≠ radialIndex checked selected := by
  intro same
  have values := congrArg Fin.val same
  exact (Nat.ne_of_lt index.isLt) values

/-- Embed an actual two-child position into its bounded target face bank. -/
@[expose] def childFace (position : Fin 2) : Fin (faceCount + 2) :=
  ⟨position.val, by have bound := position.isLt; omega0⟩

/-- Every target child reads the same actual selected original corner presentation. -/
theorem faces_child (selected : Corner owner) (position : Fin 2) :
    faces selected (childFace position) = children selected position := by
  have cases : position = 0 ∨ position = 1 := (by decide : ∀ position : Fin 2, position = 0 ∨ position = 1) position
  rcases cases with zero | one
  · cases zero
    rfl
  · cases one
    rfl

/-- Recover the exact original bounded face index from an untouched target enumeration coordinate. -/
@[expose] def originalFace (selected : Fin (faceCount + 1)) (index : Fin (faceCount + 2)) : Fin (faceCount + 1) :=
  (faceOrder selected).forward ⟨index.val - 1, by have bound := index.isLt; omega0⟩

/-- An untouched target face recovers its exact original bounded parent index. -/
theorem originalFace_oldFace (selected index : Fin (faceCount + 1)) :
    originalFace selected (oldFace selected index) = index := by
  let frame := (faceOrder selected).backward index
  have coordinate : (⟨(oldFace selected index).val - 1, by
      have bound := (oldFace selected index).isLt
      omega0⟩ : Fin (faceCount + 1)) = frame := by
    apply Fin.ext
    change frame.val + 1 - 1 = frame.val
    omega0
  exact (congrArg (faceOrder selected).forward coordinate).trans ((faceOrder selected).forward_backward index)

/-- The target position of an unchanged original face follows both actual children. -/
theorem oldFace_not_child (selected index : Fin (faceCount + 1)) (different : index ≠ selected) :
    ¬ (oldFace selected index).val < 2 := by
  intro child
  let frame := (faceOrder selected).backward index
  have zero : frame = 0 := by
    apply Fin.ext
    change frame.val = 0
    change frame.val + 1 < 2 at child
    omega0
  have original := (faceOrder selected).forward_backward index
  change (faceOrder selected).forward frame = index at original
  rewrite [zero, faceOrder_first] at original
  exact different original.symm

/-- Every untouched target face has an original parent distinct from the selected original face. -/
theorem originalFace_ne_selected (selected : Fin (faceCount + 1)) (index : Fin (faceCount + 2))
    (unchanged : ¬ index.val < 2) : originalFace selected index ≠ selected := by
  intro same
  let coordinate : Fin (faceCount + 1) := ⟨index.val - 1, by have bound := index.isLt; omega0⟩
  have image : (faceOrder selected).forward coordinate = (faceOrder selected).forward 0 :=
    same.trans (faceOrder_first selected).symm
  have original := (faceOrder selected).forward_injective image
  have values := congrArg Fin.val original
  change index.val - 1 = 0 at values
  omega0

/-- Every untouched target face is restored after recovering its original bounded parent. -/
theorem oldFace_originalFace (selected : Fin (faceCount + 1)) (index : Fin (faceCount + 2))
    (unchanged : ¬ index.val < 2) : oldFace selected (originalFace selected index) = index := by
  let coordinate : Fin (faceCount + 1) := ⟨index.val - 1, by have bound := index.isLt; omega0⟩
  have restored := (faceOrder selected).backward_forward coordinate
  change (faceOrder selected).backward (originalFace selected index) = coordinate at restored
  apply Fin.ext
  change ((faceOrder selected).backward (originalFace selected index)).val + 1 = index.val
  rewrite [restored]
  change index.val - 1 + 1 = index.val
  omega0

/-- An unchanged original corner retains its exact original face parent and cyclic position. -/
@[expose] def oldCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (_different : original.face ≠ (checked.corner (.boundary selected)).face) :
    Corner (ofBoundary checked selected) :=
  ⟨oldFace (checked.corner (.boundary selected)).face original.face, original.position⟩

/-- The target outgoing occurrence of each original corner retains its exact original source corner parent. -/
@[expose] def edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) : Corner (ofBoundary checked selected) :=
  let source := checked.corner (.boundary selected)
  if replaced : original.face = source.face then
    if original.position = source.position then ⟨childFace 0, 0⟩
    else if original.position = Corner.nextPosition source.position then ⟨childFace 1, 1⟩
    else ⟨childFace 0, 2⟩
  else oldCorner checked selected original replaced

/-- Every unchanged original slot has an actual target slot, including the first half of the selected original cell. -/
@[expose] def oldSlot (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    Slot owner → Slot (ofBoundary checked selected)
  | .boundary index => if replaced : index = selected then .boundary (halfIndex checked selected 0)
      else .boundary (oldBoundaryIndex checked selected index replaced)
  | .interior index reversed => .interior (oldInternalIndex checked selected index) reversed

/-- The new radial slot retains the appended original-cell offset and its exact orientation. -/
@[expose] def radialSlot (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (reversed : Bool) : Slot (ofBoundary checked selected) :=
  .interior (radialIndex checked selected) reversed

/-- Both radial orientations retain their exact child-face and corner positions. -/
@[expose] def radialCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (reversed : Bool) : Corner (ofBoundary checked selected) :=
  if reversed then ⟨childFace 1, 2⟩ else ⟨childFace 0, 1⟩

/-- The second boundary half retains the new vertex's actual outgoing boundary occurrence. -/
@[expose] def secondHalfCorner (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    Corner (ofBoundary checked selected) := ⟨childFace 1, 0⟩

/-- Every original internal slot or unchanged boundary slot reads the same exact original mapped edge. -/
theorem oldSlot_edge (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) (original : Slot owner)
    (unchanged : original ≠ .boundary selected) :
    (oldSlot checked selected original).edge = original.edge.map oldVertex := by
  cases original with
  | boundary index =>
      have different : index ≠ selected := fun same => unchanged (congrArg Slot.boundary same)
      dsimp only [oldSlot]
      rewrite [dite_eq_right different]
      exact oldBoundary_readback checked selected index different
  | interior index reversed =>
      dsimp only [oldSlot, Slot.edge]
      rewrite [oldInternal_readback]
      cases reversed <;> rfl

/-- Each selected original outgoing corner maps to the first actual boundary half. -/
theorem edgeCorner_source (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    edgeCorner checked selected (checked.corner (.boundary selected)) = ⟨childFace 0, 0⟩ := by
  dsimp only [edgeCorner]
  rewrite [dite_eq_left rfl, ite_eq_left rfl]
  rfl

/-- The original second endpoint reads its retained outgoing occurrence in the second actual child. -/
theorem edgeCorner_next (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    edgeCorner checked selected (checked.corner (.boundary selected)).next = ⟨childFace 1, 1⟩ := by
  dsimp only [edgeCorner, Corner.next]
  rewrite [dite_eq_left rfl, ite_eq_right (Corner.next_position_ne _), ite_eq_left rfl]
  rfl

/-- The original opposite vertex reads its retained outgoing occurrence in the first actual child. -/
theorem edgeCorner_previous (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    edgeCorner checked selected (checked.corner (.boundary selected)).previous = ⟨childFace 0, 2⟩ := by
  dsimp only [edgeCorner, Corner.previous]
  rewrite [dite_eq_left rfl, ite_eq_right (Corner.previous_position_ne _).1,
    ite_eq_right (Corner.previous_position_ne _).2]
  rfl

/-- An untouched original corner maps to its exact original-parent target corner. -/
theorem edgeCorner_unchanged (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (different : original.face ≠ (checked.corner (.boundary selected)).face) :
    edgeCorner checked selected original = oldCorner checked selected original different := by
  dsimp only [edgeCorner]
  rewrite [dite_eq_right different]
  rfl

/-- Every untouched original corner reads its same original vertex through the actual target face map. -/
theorem oldCorner_vertex (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Corner owner) (different : original.face ≠ (checked.corner (.boundary selected)).face) :
    (oldCorner checked selected original different).vertex = oldVertex original.vertex := by
  change SewnPrimitiveFaces.corner
    (faces (checked.corner (.boundary selected))
      (oldFace (checked.corner (.boundary selected)).face original.face)) original.position = _
  rewrite [oldFace_readback _ original.face different]
  unfold Corner.vertex
  have cases : original.position = 0 ∨ original.position = 1 ∨ original.position = 2 :=
    (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) original.position
  rcases cases with position | position | position <;> rewrite [position] <;> rfl

/-- Every target boundary occurrence after the two halves has an exact original bounded cell parent. -/
@[expose] def originalBoundary (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (index : Fin (ofBoundary checked selected).boundary.length) (_unchanged : 2 ≤ index.val) :
    Fin owner.boundary.length :=
  ⟨if index.val - 2 < selected.val then index.val - 2 else index.val - 1, by
    have bound : index.val < owner.boundary.length + 1 :=
      Nat.lt_of_lt_of_eq index.isLt (boundary_count checked selected)
    have selectedBound := selected.isLt
    split <;> omega0⟩

/-- An unchanged target boundary occurrence has an original parent distinct from the selected cell. -/
theorem originalBoundary_ne_selected (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (index : Fin (ofBoundary checked selected).boundary.length) (unchanged : 2 ≤ index.val) :
    originalBoundary checked selected index unchanged ≠ selected := by
  intro same
  have values := congrArg Fin.val same
  change (if index.val - 2 < selected.val then index.val - 2 else index.val - 1) = selected.val at values
  split at values <;> omega0

/-- Recovering an unchanged target boundary occurrence restores its exact original cell index. -/
theorem originalBoundary_oldBoundary (checked : Incidence sourceGluing) (selected index : Fin owner.boundary.length)
    (different : index ≠ selected) :
    originalBoundary checked selected (oldBoundaryIndex checked selected index different)
      (by change 2 ≤ 2 + _; exact Nat.le_add_right _ _) = index := by
  apply Fin.ext
  have unequal : index.val ≠ selected.val := fun same => different (Fin.ext same)
  change (if (2 + (if index.val < selected.val then index.val else index.val - 1)) - 2 < selected.val then
      (2 + (if index.val < selected.val then index.val else index.val - 1)) - 2
    else (2 + (if index.val < selected.val then index.val else index.val - 1)) - 1) = index.val
  by_cases lower : index.val < selected.val
  · rewrite [ite_eq_left lower]
    split <;> omega0
  · rewrite [ite_eq_right lower]
    split <;> omega0

/-- The original-parent injection restores every actual unchanged target boundary cell position. -/
theorem oldBoundary_originalBoundary (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (index : Fin (ofBoundary checked selected).boundary.length) (unchanged : 2 ≤ index.val) :
    oldBoundaryIndex checked selected (originalBoundary checked selected index unchanged)
      (originalBoundary_ne_selected checked selected index unchanged) = index := by
  apply Fin.ext
  change 2 + (if (if index.val - 2 < selected.val then index.val - 2 else index.val - 1) < selected.val then
    (if index.val - 2 < selected.val then index.val - 2 else index.val - 1)
    else (if index.val - 2 < selected.val then index.val - 2 else index.val - 1) - 1) = index.val
  by_cases lower : index.val - 2 < selected.val
  · rewrite [ite_eq_left lower, ite_eq_left lower]
    omega0
  · rewrite [ite_eq_right lower]
    split <;> omega0

/-- Recover an actual original cell-slot parent, keeping the extra boundary half and radial slots separate. -/
@[expose] def originalSlot (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length) :
    Slot (ofBoundary checked selected) → Option (Slot owner)
  | .boundary index =>
      if first : index.val = 0 then some (.boundary selected)
      else if second : index.val = 1 then none
      else some (.boundary (originalBoundary checked selected index (by omega0)))
  | .interior index reversed => if old : index.val < owner.internalEdges.length then
      some (.interior ⟨index.val, old⟩ reversed) else none

/-- The original-parent readback restores every same original boundary or internal slot occurrence. -/
theorem originalSlot_oldSlot (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Slot owner) : originalSlot checked selected (oldSlot checked selected original) = some original := by
  cases original with
  | boundary index =>
      by_cases replaced : index = selected
      · cases replaced
        dsimp only [oldSlot]
        rewrite [dite_eq_left rfl]
        dsimp only [originalSlot]
        rewrite [dite_eq_left (show (halfIndex checked selected 0).val = 0 from rfl)]
        rfl
      · have lowerBound : 2 ≤ (oldBoundaryIndex checked selected index replaced).val := by
          change 2 ≤ 2 + _
          exact Nat.le_add_right _ _
        have notZero : (oldBoundaryIndex checked selected index replaced).val ≠ 0 := by omega0
        have notOne : (oldBoundaryIndex checked selected index replaced).val ≠ 1 := by omega0
        dsimp only [oldSlot]
        rewrite [dite_eq_right replaced]
        dsimp only [originalSlot]
        rewrite [dite_eq_right notZero, dite_eq_right notOne, originalBoundary_oldBoundary]
        rfl
  | interior index reversed =>
      dsimp only [oldSlot, originalSlot]
      rewrite [dite_eq_left (show (oldInternalIndex checked selected index).val < owner.internalEdges.length from
        index.isLt)]
      rfl

/-- The target injection preserves every complete original slot identity independently of endpoint coincidence. -/
theorem oldSlot_injective (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (first second : Slot owner) (same : oldSlot checked selected first = oldSlot checked selected second) :
    first = second := by
  have recovered := congrArg (originalSlot checked selected) same
  rewrite [originalSlot_oldSlot, originalSlot_oldSlot] at recovered
  exact Option.some.inj recovered

/-- Neither new radial orientation has an original cell-slot parent. -/
theorem originalSlot_radialSlot (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (reversed : Bool) : originalSlot checked selected (radialSlot checked selected reversed) = none := by
  dsimp only [radialSlot, originalSlot]
  rewrite [dite_eq_right (show ¬ (radialIndex checked selected).val < owner.internalEdges.length from Nat.lt_irrefl _)]
  rfl

/-- No retained original cell slot is identified with a new radial slot. -/
theorem oldSlot_ne_radialSlot (checked : Incidence sourceGluing) (selected : Fin owner.boundary.length)
    (original : Slot owner) (reversed : Bool) :
    oldSlot checked selected original ≠ radialSlot checked selected reversed := by
  intro same
  have recovered := congrArg (originalSlot checked selected) same
  rewrite [originalSlot_oldSlot, originalSlot_radialSlot] at recovered
  nomatch recovered

end Purelib.Topology.Surface.Triangulation.EdgeSplit

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit

variable {faceCount : Nat}

/-- Both actual boundary-split children retain the selected original face as their parent. -/
theorem originalFace_childFace (selected : Fin (faceCount + 1)) (half : Fin 2) :
    originalFace selected (childFace half) = selected := by
  rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  all_goals
    change (Insertion.faceOrder selected).forward 0 = selected
    exact Insertion.faceOrder_first selected

end Purelib.Topology.Surface.Triangulation.EdgeSplit
