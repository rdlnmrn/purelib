module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
public import Purelib.Data.List.GetD
import Purelib.Data.List.Map
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.List.Append
import Purelib.Data.List.Prefix.Take
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original cell parents after actual interior subdivision

Both selected half cells and both radial cells retain their explicit target
positions. Every untouched original boundary and internal cell has its same
bounded injection and exact original bank readback, retaining separate cells
independently of projected endpoint coincidence.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- Every original boundary cell retains its same original position and bound in the target bank. -/
@[expose] def oldBoundaryIndex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin owner.boundary.length) : Fin (ofEdge checked selected).boundary.length :=
  ⟨index.val, by rewrite [boundary_count]; exact index.isLt⟩

/-- The target boundary entry reads the same original oriented cell through the original vertex injection. -/
theorem oldBoundary_readback (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin owner.boundary.length) :
    (ofEdge checked selected).boundary[(oldBoundaryIndex checked selected index).val]'
      (oldBoundaryIndex checked selected index).isLt = (owner.boundary[index.val]'index.isLt).map oldVertex :=
  Map.getElem_map _ _ index.val index.isLt _

/-- Each untouched original internal cell keeps an explicit position after the four actual new cells. -/
@[expose] def oldInternalIndex (checked : Incidence sourceGluing) (selected index : Fin owner.internalEdges.length)
    (different : index ≠ selected) : Fin (ofEdge checked selected).internalEdges.length :=
  ⟨4 + if index.val < selected.val then index.val else index.val - 1, by
    rewrite [internal_count]
    have bound := index.isLt
    have selectedBound := selected.isLt
    have unequal : index.val ≠ selected.val := fun same => different (Fin.ext same)
    split <;> omega0⟩

/-- The retained target position reads its same original internal occurrence through the original vertex injection. -/
theorem oldInternal_readback (checked : Incidence sourceGluing) (selected index : Fin owner.internalEdges.length)
    (different : index ≠ selected) :
    (ofEdge checked selected).internalEdges[(oldInternalIndex checked selected index different).val]'
      (oldInternalIndex checked selected index different).isLt =
      (owner.internalEdges[index.val]'index.isLt).map oldVertex := by
  let before := (owner.internalEdges.take selected.val).map (Stokes.OrientedEdge.map oldVertex)
  let after := (owner.internalEdges.drop (selected.val + 1)).map (Stokes.OrientedEdge.map oldVertex)
  let halves := newEdges checked selected
  have beforeLength : before.length = selected.val :=
    (Map.length_map _ _).trans (Prefix.Take.length_take_of_le (Nat.le_of_lt selected.isLt))
  have afterLength : after.length = owner.internalEdges.length - (selected.val + 1) :=
    (Map.length_map _ _).trans (Prefix.Take.length_drop _ _)
  by_cases lower : index.val < selected.val
  · have prefixBound : index.val < (owner.internalEdges.take selected.val).length := by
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
        ((Map.getElem_map (Stokes.OrientedEdge.map oldVertex) (owner.internalEdges.take selected.val)
          index.val prefixBound beforeBound).trans
          (congrArg (Stokes.OrientedEdge.map oldVertex)
            (getElem_take owner.internalEdges selected.val index.val prefixBound index.isLt))))
    change ((halves ++ before) ++ after)[(oldInternalIndex checked selected index different).val]'_ = _
    have same : (oldInternalIndex checked selected index different).val = halves.length + index.val := by
      change 4 + (if index.val < selected.val then index.val else index.val - 1) = 4 + index.val
      rewrite [ite_eq_left lower]
      rfl
    exact (getElem_congr (Append.append_assoc halves before after) same _).trans read
  · have unequal : index.val ≠ selected.val := fun same => different (Fin.ext same)
    have above : selected.val < index.val := by omega0
    let coordinate := index.val - (selected.val + 1)
    have restored : selected.val + 1 + coordinate = index.val := by dsimp only [coordinate]; omega0
    have suffixBound : coordinate < (owner.internalEdges.drop (selected.val + 1)).length := by
      rewrite [Prefix.Take.length_drop]
      have bound := index.isLt
      dsimp only [coordinate]
      omega0
    have afterBound : coordinate < after.length := (Map.length_map _ _).symm ▸ suffixBound
    have totalBound : (halves ++ before).length + coordinate < ((halves ++ before) ++ after).length := by
      rewrite [Append.length_append, Append.length_append, Append.length_append]
      exact Nat.add_lt_add_left afterBound _
    have read := (Append.getElem_append_right (halves ++ before) after coordinate afterBound totalBound).trans
      ((Map.getElem_map (Stokes.OrientedEdge.map oldVertex) (owner.internalEdges.drop (selected.val + 1))
        coordinate suffixBound afterBound).trans
        (congrArg (Stokes.OrientedEdge.map oldVertex)
          ((getElem_drop owner.internalEdges (selected.val + 1) coordinate suffixBound
          (restored.symm ▸ index.isLt)).trans
            (getElem_congr rfl restored _))))
    have same : (oldInternalIndex checked selected index different).val = (halves ++ before).length + coordinate := by
      change 4 + (if index.val < selected.val then index.val else index.val - 1) = _
      rewrite [ite_eq_right lower, Append.length_append, beforeLength]
      change 4 + (index.val - 1) = (4 + selected.val) + coordinate
      dsimp only [coordinate]
      omega0
    exact (getElem_congr rfl same _).trans read

/-- The selected first or second half keeps its exact position in the enlarged internal-cell bank. -/
@[expose] def halfIndex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (half : Fin 2) : Fin (ofEdge checked selected).internalEdges.length :=
  ⟨half.val, by
    rewrite [internal_count]
    have selectedBound := selected.isLt
    have bound := half.isLt
    omega0⟩

/-- Each selected half reads its actual original ordered endpoints and the same appended vertex. -/
theorem half_readback (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (half : Fin 2) :
    (ofEdge checked selected).internalEdges[(halfIndex checked selected half).val]'
      (halfIndex checked selected half).isLt =
      (EdgeSplit.boundaryHalves (checked.corner (.interior selected false)))[half.val]'half.isLt := by
  let new := newEdges checked selected
  let before := (owner.internalEdges.take selected.val).map (Stokes.OrientedEdge.map oldVertex)
  let after := (owner.internalEdges.drop (selected.val + 1)).map (Stokes.OrientedEdge.map oldVertex)
  have bound : half.val < new.length := by
    change half.val < 4
    have originalBound := half.isLt
    omega0
  have prefixBound : half.val < (new ++ before).length := by
    rewrite [Append.length_append]
    exact Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _)
  have read := (Append.getElem_append_left (new ++ before) after half.val prefixBound
    (halfIndex checked selected half).isLt).trans
      (Append.getElem_append_left new before half.val bound prefixBound)
  exact read.trans (Append.getElem_append_left
    (EdgeSplit.boundaryHalves (checked.corner (.interior selected false))) [_ , _] half.val half.isLt bound)

/-- Each original incident face retains its own appended radial-cell position. -/
@[expose] def radialIndex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) : Fin (ofEdge checked selected).internalEdges.length :=
  ⟨if parent then 3 else 2, by
    rewrite [internal_count]
    have bound := selected.isLt
    cases parent
    · change 2 < owner.internalEdges.length + 3
      omega0
    · change 3 < owner.internalEdges.length + 3
      omega0⟩

/-- Different untouched original internal cells stay separate target cells independently of endpoint coincidence. -/
theorem oldInternalIndex_injective (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (first second : Fin owner.internalEdges.length)
    (firstDifferent : first ≠ selected) (secondDifferent : second ≠ selected)
    (same : oldInternalIndex checked selected first firstDifferent =
      oldInternalIndex checked selected second secondDifferent) : first = second := by
  have values := congrArg Fin.val same
  have firstUnequal : first.val ≠ selected.val := fun equal => firstDifferent (Fin.ext equal)
  have secondUnequal : second.val ≠ selected.val := fun equal => secondDifferent (Fin.ext equal)
  change 4 + (if first.val < selected.val then first.val else first.val - 1) =
    4 + (if second.val < selected.val then second.val else second.val - 1) at values
  apply Fin.ext
  split at values <;> split at values <;> omega0

/-- Untouched original boundary cells retain their distinct original target positions. -/
theorem oldBoundaryIndex_injective (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (first second : Fin owner.boundary.length)
    (same : oldBoundaryIndex checked selected first = oldBoundaryIndex checked selected second) : first = second := by
  have values := congrArg Fin.val same
  exact Fin.ext values

/-- The two selected halves remain different actual internal-cell occurrences. -/
theorem halfIndex_injective (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (first second : Fin 2) (same : halfIndex checked selected first = halfIndex checked selected second) :
    first = second := by
  have values := congrArg Fin.val same
  exact Fin.ext values

/-- No untouched original cell is identified with either half of the selected original cell. -/
theorem oldInternalIndex_ne_half (checked : Incidence sourceGluing) (selected index : Fin owner.internalEdges.length)
    (different : index ≠ selected) (half : Fin 2) :
    oldInternalIndex checked selected index different ≠ halfIndex checked selected half := by
  intro same
  have values := congrArg Fin.val same
  have bound := half.isLt
  change 4 + (if index.val < selected.val then index.val else index.val - 1) = half.val at values
  split at values <;> omega0

/-- No untouched original cell is identified with either original face's new radial cell. -/
theorem oldInternalIndex_ne_radial (checked : Incidence sourceGluing) (selected index : Fin owner.internalEdges.length)
    (different : index ≠ selected) (parent : Bool) :
    oldInternalIndex checked selected index different ≠ radialIndex checked selected parent := by
  intro same
  have values := congrArg Fin.val same
  change 4 + (if index.val < selected.val then index.val else index.val - 1) = (if parent then 3 else 2) at values
  cases parent
  · change 4 + (if index.val < selected.val then index.val else index.val - 1) = 2 at values
    split at values <;> omega0
  · change 4 + (if index.val < selected.val then index.val else index.val - 1) = 3 at values
    split at values <;> omega0

/-- The actual radial position reads its same original face parent and the appended vertex. -/
theorem radial_readback (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) :
    (ofEdge checked selected).internalEdges[(radialIndex checked selected parent).val]'
      (radialIndex checked selected parent).isLt =
      EdgeSplit.radialEdge (checked.corner (.interior selected parent)) := by
  let new := newEdges checked selected
  let before := (owner.internalEdges.take selected.val).map (Stokes.OrientedEdge.map oldVertex)
  let after := (owner.internalEdges.drop (selected.val + 1)).map (Stokes.OrientedEdge.map oldVertex)
  have bound : (radialIndex checked selected parent).val < new.length := by
    cases parent
    · change 2 < 4
      decide
    · change 3 < 4
      decide
  have prefixBound : (radialIndex checked selected parent).val < (new ++ before).length := by
    rewrite [Append.length_append]
    exact Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _)
  have read := (Append.getElem_append_left (new ++ before) after
    (radialIndex checked selected parent).val prefixBound (radialIndex checked selected parent).isLt).trans
      (Append.getElem_append_left new before (radialIndex checked selected parent).val bound prefixBound)
  apply read.trans
  cases parent <;> rfl

/-- Each parent's local half position embeds into its same bounded four-child bank occurrence. -/
@[expose] def childPosition (parent : Bool) (half : Fin 2) : Fin 4 :=
  if parent then ⟨half.val + 2, by have bound := half.isLt; omega0⟩
  else ⟨half.val, by have bound := half.isLt; omega0⟩

/-- Every actual child face keeps the same original cell orientation and local two-child occurrence. -/
theorem faces_parent (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (half : Fin 2) :
    (ofEdge checked selected).faces (childFace checked selected (childPosition parent half)) =
      EdgeSplit.children (checked.corner (.interior selected parent)) half := by
  change faces checked selected (childFace checked selected (childPosition parent half)) = _
  rewrite [faces_child]
  cases parent
  · have bound := half.isLt
    change (if first : half.val < 2 then EdgeSplit.children _ ⟨half.val, first⟩ else _) = _
    rewrite [dite_eq_left bound]
    rfl
  · have notFirst : ¬ half.val + 2 < 2 := by omega0
    change (if first : half.val + 2 < 2 then
      EdgeSplit.children (checked.corner (.interior selected false)) ⟨half.val + 2, first⟩
    else EdgeSplit.children (checked.corner (.interior selected true))
      ⟨half.val + 2 - 2, by have bound := half.isLt; omega0⟩) = _
    rewrite [dite_eq_right notFirst]
    apply congrArg (EdgeSplit.children _)
    apply Fin.ext
    change half.val + 2 - 2 = half.val
    omega0

/-- An untouched target face has an original parent different from the first selected original face. -/
theorem originalFace_ne_first (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 3)) (unchanged : ¬ index.val < 4) :
    originalFace checked selected index ≠ (checked.corner (.interior selected false)).face := by
  intro same
  let coordinate : Fin (faceCount + 1) := ⟨index.val - 2, by have bound := index.isLt; omega0⟩
  have image : (faceOrder checked selected).forward coordinate = (faceOrder checked selected).forward 0 :=
    same.trans (faceOrder_first checked selected).symm
  have original := (faceOrder checked selected).forward_injective image
  have values := congrArg Fin.val original
  change index.val - 2 = 0 at values
  omega0

/-- An untouched target face has an original parent different from the second selected original face. -/
theorem originalFace_ne_second (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 3)) (unchanged : ¬ index.val < 4) :
    originalFace checked selected index ≠ (checked.corner (.interior selected true)).face := by
  intro same
  let coordinate : Fin (faceCount + 1) := ⟨index.val - 2, by have bound := index.isLt; omega0⟩
  have image : (faceOrder checked selected).forward coordinate =
      (faceOrder checked selected).forward (secondIndex checked selected) :=
    same.trans (faceOrder_second checked selected).symm
  have original := (faceOrder checked selected).forward_injective image
  have values := congrArg Fin.val original
  change index.val - 2 = 1 at values
  omega0

/-- Every untouched target face is restored after recovering its exact original bounded parent index. -/
theorem oldFace_originalFace (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 3)) (unchanged : ¬ index.val < 4) :
    oldFace checked selected (originalFace checked selected index) = index := by
  let coordinate : Fin (faceCount + 1) := ⟨index.val - 2, by have bound := index.isLt; omega0⟩
  have restored := (faceOrder checked selected).backward_forward coordinate
  change (faceOrder checked selected).backward (originalFace checked selected index) = coordinate at restored
  apply Fin.ext
  change ((faceOrder checked selected).backward (originalFace checked selected index)).val + 2 = index.val
  rewrite [restored]
  change index.val - 2 + 2 = index.val
  omega0

/-- An untouched original corner retains its original bounded face parent and cyclic position. -/
@[expose] def oldCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner)
    (_notFirst : original.face ≠ (checked.corner (.interior selected false)).face)
    (_notSecond : original.face ≠ (checked.corner (.interior selected true)).face) : Corner (ofEdge checked selected) :=
  ⟨oldFace checked selected original.face, original.position⟩

/-- A selected original face corner reads its actual two-child outgoing occurrence at the same original parent. -/
@[expose] def edgeCornerAt (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (original : Corner owner)
    (_same : original.face = (checked.corner (.interior selected parent)).face) : Corner (ofEdge checked selected) :=
  let source := checked.corner (.interior selected parent)
  if original.position = source.position then ⟨childFace checked selected (childPosition parent 0), 0⟩
  else if original.position = Corner.nextPosition source.position then
    ⟨childFace checked selected (childPosition parent 1), 1⟩
  else ⟨childFace checked selected (childPosition parent 0), 2⟩

/-- Every original outgoing occurrence keeps its original face parent through a child or untouched-face route. -/
@[expose] def edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner) : Corner (ofEdge checked selected) :=
  if first : original.face = (checked.corner (.interior selected false)).face then
    edgeCornerAt checked selected false original first
  else if second : original.face = (checked.corner (.interior selected true)).face then
    edgeCornerAt checked selected true original second
  else oldCorner checked selected original first second

/-- Every selected parent corner executes its same original parent's local outgoing-occurrence route. -/
theorem edgeCorner_parent (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (original : Corner owner)
    (same : original.face = (checked.corner (.interior selected parent)).face) :
    edgeCorner checked selected original = edgeCornerAt checked selected parent original same := by
  cases parent
  · dsimp only [edgeCorner]
    rewrite [dite_eq_left same]
    rfl
  · have different : original.face ≠ (checked.corner (.interior selected false)).face := fun equal =>
      original_faces_ne checked selected (same.symm.trans equal)
    dsimp only [edgeCorner]
    rewrite [dite_eq_right different, dite_eq_left same]
    rfl

/-- Each selected original outgoing corner maps to its own first actual child boundary half. -/
theorem edgeCorner_source (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) :
    edgeCorner checked selected (checked.corner (.interior selected parent)) =
      ⟨childFace checked selected (childPosition parent 0), 0⟩ := by
  rewrite [edgeCorner_parent checked selected parent _ rfl]
  dsimp only [edgeCornerAt]
  rewrite [ite_eq_left rfl]
  rfl

/-- Each second original endpoint reads its retained outgoing corner in its original parent's second child. -/
theorem edgeCorner_next (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) :
    edgeCorner checked selected (checked.corner (.interior selected parent)).next =
      ⟨childFace checked selected (childPosition parent 1), 1⟩ := by
  rewrite [edgeCorner_parent checked selected parent (checked.corner (.interior selected parent)).next rfl]
  dsimp only [edgeCornerAt, Corner.next]
  rewrite [ite_eq_right (Corner.next_position_ne _), ite_eq_left rfl]
  rfl

/-- Each opposite original vertex reads its retained outgoing corner in its original parent's first child. -/
theorem edgeCorner_previous (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) :
    edgeCorner checked selected (checked.corner (.interior selected parent)).previous =
      ⟨childFace checked selected (childPosition parent 0), 2⟩ := by
  rewrite [edgeCorner_parent checked selected parent (checked.corner (.interior selected parent)).previous rfl]
  dsimp only [edgeCornerAt, Corner.previous]
  rewrite [ite_eq_right (Corner.previous_position_ne _).1, ite_eq_right (Corner.previous_position_ne _).2]
  rfl

/-- Each untouched original corner executes its exact same bounded original-parent transport. -/
theorem edgeCorner_unchanged (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner)
    (notFirst : original.face ≠ (checked.corner (.interior selected false)).face)
    (notSecond : original.face ≠ (checked.corner (.interior selected true)).face) :
    edgeCorner checked selected original = oldCorner checked selected original notFirst notSecond := by
  dsimp only [edgeCorner]
  rewrite [dite_eq_right notFirst, dite_eq_right notSecond]
  rfl

/-- Every original slot retains its explicit target position and its actual original orientation. -/
@[expose] def oldSlot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Slot owner → Slot (ofEdge checked selected)
  | .boundary index => .boundary (oldBoundaryIndex checked selected index)
  | .interior index reversed =>
      if changed : index = selected then
        .interior (halfIndex checked selected (if reversed then 1 else 0)) reversed
      else .interior (oldInternalIndex checked selected index changed) reversed

/-- Each original parent's radial cell retains both of its actual target orientations. -/
@[expose] def radialSlot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent reversed : Bool) : Slot (ofEdge checked selected) :=
  .interior (radialIndex checked selected parent) reversed

/-- The actual new radial corner keeps its original face parent and orientation. -/
@[expose] def radialCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent reversed : Bool) : Corner (ofEdge checked selected) :=
  if reversed then ⟨childFace checked selected (childPosition parent 1), 2⟩
  else ⟨childFace checked selected (childPosition parent 0), 1⟩

/-- Each half-cell orientation reads its actual endpoint occurrence in the four retained children. -/
@[expose] def halfCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (half : Fin 2) (reversed : Bool) : Corner (ofEdge checked selected) :=
  if reversed then
    ⟨childFace checked selected (childPosition true (if half.val = 0 then 1 else 0)), 0⟩
  else ⟨childFace checked selected (childPosition false half), 0⟩

/-- The original half-slot route keeps its actual local parent and orientation. -/
theorem oldSlot_selected (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) : oldSlot checked selected (.interior selected parent) =
      .interior (halfIndex checked selected (if parent then 1 else 0)) parent := by
  dsimp only [oldSlot]
  rewrite [dite_eq_left rfl]
  rfl

/-- Each untouched original internal slot retains its same original orientation at its injected bank position. -/
theorem oldSlot_internal (checked : Incidence sourceGluing) (selected index : Fin owner.internalEdges.length)
    (different : index ≠ selected) (reversed : Bool) :
    oldSlot checked selected (.interior index reversed) =
      .interior (oldInternalIndex checked selected index different) reversed := by
  dsimp only [oldSlot]
  rewrite [dite_eq_right different]
  rfl

/-- Every untouched original corner reads its same original vertex through its exact original face map. -/
theorem oldCorner_vertex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Corner owner)
    (notFirst : original.face ≠ (checked.corner (.interior selected false)).face)
    (notSecond : original.face ≠ (checked.corner (.interior selected true)).face) :
    (oldCorner checked selected original notFirst notSecond).vertex = oldVertex original.vertex := by
  change SewnPrimitiveFaces.corner (faces checked selected (oldFace checked selected original.face))
    original.position = _
  rewrite [oldFace_readback checked selected original.face notFirst notSecond]
  unfold Corner.vertex
  have cases : original.position = 0 ∨ original.position = 1 ∨ original.position = 2 :=
    (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) original.position
  rcases cases with position | position | position <;> rewrite [position] <;> rfl

/-- Every target internal occurrence after the four new cells has an exact original bounded cell parent. -/
@[expose] def originalInternal (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (ofEdge checked selected).internalEdges.length) (_unchanged : 4 ≤ index.val) :
    Fin owner.internalEdges.length :=
  ⟨if index.val - 4 < selected.val then index.val - 4 else index.val - 3, by
    have bound : index.val < owner.internalEdges.length + 3 :=
      Nat.lt_of_lt_of_eq index.isLt (internal_count checked selected)
    have selectedBound := selected.isLt
    split <;> omega0⟩

/-- An unchanged target internal occurrence has an original parent distinct from the selected cell. -/
theorem originalInternal_ne_selected (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (ofEdge checked selected).internalEdges.length) (unchanged : 4 ≤ index.val) :
    originalInternal checked selected index unchanged ≠ selected := by
  intro same
  have values := congrArg Fin.val same
  change (if index.val - 4 < selected.val then index.val - 4 else index.val - 3) = selected.val at values
  split at values <;> omega0

/-- Recovering an unchanged target internal occurrence restores its exact original cell index. -/
theorem originalInternal_oldInternal (checked : Incidence sourceGluing)
    (selected index : Fin owner.internalEdges.length)
    (different : index ≠ selected) :
    originalInternal checked selected (oldInternalIndex checked selected index different)
      (by change 4 ≤ 4 + _; exact Nat.le_add_right _ _) = index := by
  apply Fin.ext
  have unequal : index.val ≠ selected.val := fun same => different (Fin.ext same)
  change (if (4 + (if index.val < selected.val then index.val else index.val - 1)) - 4 < selected.val then
      (4 + (if index.val < selected.val then index.val else index.val - 1)) - 4
    else (4 + (if index.val < selected.val then index.val else index.val - 1)) - 3) = index.val
  by_cases lower : index.val < selected.val
  · rewrite [ite_eq_left lower]
    split <;> omega0
  · rewrite [ite_eq_right lower]
    split <;> omega0

/-- The original-parent injection restores every actual unchanged target internal cell position. -/
theorem oldInternal_originalInternal (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (ofEdge checked selected).internalEdges.length) (unchanged : 4 ≤ index.val) :
    oldInternalIndex checked selected (originalInternal checked selected index unchanged)
      (originalInternal_ne_selected checked selected index unchanged) = index := by
  apply Fin.ext
  change 4 + (if (if index.val - 4 < selected.val then index.val - 4 else index.val - 3) < selected.val then
    (if index.val - 4 < selected.val then index.val - 4 else index.val - 3)
    else (if index.val - 4 < selected.val then index.val - 4 else index.val - 3) - 1) = index.val
  by_cases lower : index.val - 4 < selected.val
  · rewrite [ite_eq_left lower, ite_eq_left lower]
    omega0
  · rewrite [ite_eq_right lower]
    split <;> omega0

/-- Every actual target boundary position retains its same original bounded cell index. -/
@[expose] def originalBoundary (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (ofEdge checked selected).boundary.length) : Fin owner.boundary.length :=
  ⟨index.val, Nat.lt_of_lt_of_eq index.isLt (boundary_count checked selected)⟩

/-- The unchanged boundary injection retains its same exact original index. -/
theorem originalBoundary_oldBoundary (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin owner.boundary.length) :
    originalBoundary checked selected (oldBoundaryIndex checked selected index) = index := Fin.ext rfl

/-- Every actual target boundary position is restored from its same original bounded parent. -/
theorem oldBoundary_originalBoundary (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (ofEdge checked selected).boundary.length) :
    oldBoundaryIndex checked selected (originalBoundary checked selected index) = index := Fin.ext rfl

/-- Recover each original outgoing slot parent while keeping all new-point and radial occurrences separate. -/
@[expose] def originalSlot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Slot (ofEdge checked selected) → Option (Slot owner)
  | .boundary index => some (.boundary (originalBoundary checked selected index))
  | .interior index reversed =>
      if zero : index.val = 0 then if reversed then none else some (.interior selected false)
      else if one : index.val = 1 then if reversed then some (.interior selected true) else none
      else if radial : index.val < 4 then none
      else some (.interior (originalInternal checked selected index (by omega0)) reversed)

/-- Every injected original slot reads back the same original bounded cell and orientation. -/
theorem originalSlot_oldSlot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Slot owner) :
    originalSlot checked selected (oldSlot checked selected original) = some original := by
  cases original with
  | boundary index =>
      dsimp only [oldSlot, originalSlot]
      rewrite [originalBoundary_oldBoundary]
      rfl
  | interior index reversed =>
      by_cases changed : index = selected
      · cases changed
        rewrite [oldSlot_selected]
        cases reversed <;> rfl
      · rewrite [oldSlot_internal checked selected index changed]
        have bound : 4 ≤ (oldInternalIndex checked selected index changed).val := by
          change 4 ≤ 4 + _
          exact Nat.le_add_right _ _
        have notZero : (oldInternalIndex checked selected index changed).val ≠ 0 := by omega0
        have notOne : (oldInternalIndex checked selected index changed).val ≠ 1 := by omega0
        have notRadial : ¬ (oldInternalIndex checked selected index changed).val < 4 := by omega0
        dsimp only [originalSlot]
        rewrite [dite_eq_right notZero, dite_eq_right notOne, dite_eq_right notRadial, originalInternal_oldInternal]
        rfl

/-- Original slot injection keeps all original cell occurrences separate independently of their projected endpoints. -/
theorem oldSlot_injective (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (first second : Slot owner) (same : oldSlot checked selected first = oldSlot checked selected second) :
    first = second :=
  Option.some.inj ((originalSlot_oldSlot checked selected first).symm.trans
    ((congrArg (originalSlot checked selected) same).trans (originalSlot_oldSlot checked selected second)))

/-- Neither orientation of either actual radial cell is confused with an original outgoing slot parent. -/
theorem originalSlot_radialSlot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent reversed : Bool) : originalSlot checked selected (radialSlot checked selected parent reversed) = none := by
  cases parent <;> rfl

/-- Every original outgoing slot remains separate from both original parents' new radial slots. -/
theorem oldSlot_ne_radialSlot (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Slot owner) (parent reversed : Bool) : oldSlot checked selected original ≠
      radialSlot checked selected parent reversed := by
  intro same
  have parents := congrArg (originalSlot checked selected) same
  rewrite [originalSlot_oldSlot, originalSlot_radialSlot] at parents
  cases parents

/-- Every unchanged original cell slot preserves its actual original oriented endpoints. -/
theorem oldSlot_edge (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Slot owner)
    (unchanged : ∀ parent : Bool, original ≠ .interior selected parent) :
    (oldSlot checked selected original).edge = original.edge.map oldVertex := by
  cases original with
  | boundary index => exact oldBoundary_readback checked selected index
  | interior index reversed =>
      have different : index ≠ selected := fun same =>
        unchanged reversed (congrArg (fun cell => Slot.interior cell reversed) same)
      rewrite [oldSlot_internal checked selected index different reversed]
      dsimp only [Slot.edge]
      rewrite [oldInternal_readback]
      cases reversed <;> rfl

/-- Every original selected outgoing corner is the same actual retained oriented half-cell corner. -/
theorem halfCorner_selected (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) :
    halfCorner checked selected (if parent then 1 else 0) parent =
      edgeCorner checked selected (checked.corner (.interior selected parent)) := by
  rewrite [edgeCorner_source]
  cases parent <;> rfl

/-- The additional new-point half-cell occurrences have no original outgoing corner slot parent. -/
theorem originalSlot_newHalf (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) : originalSlot checked selected
      (.interior (halfIndex checked selected (if parent then 0 else 1)) parent) = none := by
  cases parent <;> rfl

/-- Neither new-point half-cell occurrence is confused with an injected original outgoing slot. -/
theorem oldSlot_ne_newHalf (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (original : Slot owner) (parent : Bool) :
    oldSlot checked selected original ≠ .interior (halfIndex checked selected (if parent then 0 else 1)) parent := by
  intro same
  have parents := congrArg (originalSlot checked selected) same
  rewrite [originalSlot_oldSlot, originalSlot_newHalf] at parents
  cases parents

end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount (faceCount + 1)} {sourceGluing : Gluing owner}

/-- Read every target face's actual original parent, including all four child occurrences.

The first two children retain the forward source face; the next two retain
the independently owned opposite source face. Untouched occurrences use
the existing inverse enumeration without changing its operation.
-/
def parentFace (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 3)) : Fin (faceCount + 1) :=
  if index.val < 2 then (checked.corner (.interior selected false)).face
  else if index.val < 4 then (checked.corner (.interior selected true)).face
  else originalFace checked selected index

/-- The complete parent lookup retains the original two child ranges and untouched-face decoder. -/
theorem parentFace_factory (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 3)) :
    parentFace checked selected index =
      if index.val < 2 then (checked.corner (.interior selected false)).face
      else if index.val < 4 then (checked.corner (.interior selected true)).face
      else originalFace checked selected index := by rfl

/-- Each original parent and local half retain their own actual source-face index. -/
theorem parentFace_child (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (parent : Bool) (half : Fin 2) :
    parentFace checked selected (childFace checked selected (childPosition parent half)) =
      (checked.corner (.interior selected parent)).face := by
  cases parent <;>
    rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl <;> rfl

/-- Outside the actual four children, the new lookup reads the unchanged original decoder. -/
theorem parentFace_original (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 3)) (unchanged : ¬ index.val < 4) :
    parentFace checked selected index = originalFace checked selected index := by
  have notFirst : ¬ index.val < 2 := fun small => unchanged (Nat.lt_trans small (by decide : 2 < 4))
  dsimp only [parentFace]
  rewrite [ite_eq_right notFirst, ite_eq_right unchanged]
  rfl

/-- Every unaffected old face retains its exact original parent without identifying the two incident charts. -/
theorem parentFace_oldFace (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 1))
    (notFirst : index ≠ (checked.corner (.interior selected false)).face)
    (notSecond : index ≠ (checked.corner (.interior selected true)).face) :
    parentFace checked selected (oldFace checked selected index) = index :=
  (parentFace_original checked selected _ (oldFace_not_child checked selected index notFirst notSecond)).trans
    (originalFace_oldFace checked selected index)

/-- The original and child corner correspondence preserves the original face parent. -/
theorem parentFace_edgeCorner (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (corner : Corner owner) : parentFace checked selected (edgeCorner checked selected corner).face = corner.face := by
  by_cases first : corner.face = (checked.corner (.interior selected false)).face
  · rw [edgeCorner_parent checked selected false corner first]
    dsimp only [edgeCornerAt]
    split
    · exact (parentFace_child checked selected false 0).trans first.symm
    · split
      · exact (parentFace_child checked selected false 1).trans first.symm
      · exact (parentFace_child checked selected false 0).trans first.symm
  · by_cases last : corner.face = (checked.corner (.interior selected true)).face
    · rw [edgeCorner_parent checked selected true corner last]
      dsimp only [edgeCornerAt]
      split
      · exact (parentFace_child checked selected true 0).trans last.symm
      · split
        · exact (parentFace_child checked selected true 1).trans last.symm
        · exact (parentFace_child checked selected true 0).trans last.symm
    · rw [edgeCorner_unchanged checked selected corner first last]
      exact parentFace_oldFace checked selected corner.face first last

end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
