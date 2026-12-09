module

public import Purelib.Topology.Surface.Triangulation.DiagonalFlip
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
import Purelib.Topology.Surface.Triangulation.Incidence

/-! # Occurrence transport for an interior diagonal exchange

The four inherited oriented rim occurrences and both selected half-edges
retain their own slots. The original corner and slot tables determine both
new tables before the ordinary incidence checker validates the result.
-/

namespace Purelib.Topology.Surface.Triangulation.DiagonalFlip

open Purelib.Topology.Polygon.Stokes (Triangulation)
open EdgeSplit

variable {vertices faces : Nat} {owner : Triangulation vertices (faces + 1)} {originalGluing : Gluing owner}

/-- Route one replacement face's three cyclic positions to its original inherited occurrences. -/
private def localSource (checked : Incidence originalGluing) (edge : Fin owner.internalEdges.length)
    (reversed : Bool) (position : Fin 3) : Corner owner :=
  let old := checked.corner (.interior edge reversed)
  let other := checked.corner (.interior edge (!reversed))
  Fin.cases old (Fin.cases old.previous (fun _ => other.next)) position

/-- Read the exact old occurrence supplying a target corner's slot.

The leading occurrence of each replacement face uses its selected old
half-edge slot. Its other two positions use the two inherited oriented
rim segments. Corners of untouched faces retain both original indices.
-/
public def sourceCorner (checked : Incidence originalGluing) (edge : Fin owner.internalEdges.length)
    (corner : Corner (triangulation checked edge)) : Corner owner :=
  if corner.face = (checked.corner (.interior edge false)).face then localSource checked edge false corner.position
  else if corner.face = (checked.corner (.interior edge true)).face then localSource checked edge true corner.position
  else ⟨corner.face, corner.position⟩

/-- Read the exact new occurrence assigned the same retained original slot.

On either changed face, the selected half-edge moves to its own leading
position, the old previous occurrence stays in the same face at position
one, and the old next occurrence moves to the opposite face at position two.
-/
public def targetCorner (checked : Incidence originalGluing) (edge : Fin owner.internalEdges.length)
    (corner : Corner owner) : Corner (triangulation checked edge) :=
  let first := checked.corner (.interior edge false)
  let last := checked.corner (.interior edge true)
  if corner.face = first.face then
    if corner.position = first.position then ⟨first.face, 0⟩
    else if corner.position = first.previous.position then ⟨first.face, 1⟩
    else ⟨last.face, 2⟩
  else if corner.face = last.face then
    if corner.position = last.position then ⟨last.face, 0⟩
    else if corner.position = last.previous.position then ⟨last.face, 1⟩
    else ⟨first.face, 2⟩
  else ⟨corner.face, corner.position⟩

/-- The target corner of an untouched original face retains both original indices. -/
public theorem targetCorner_other (checked : Incidence originalGluing) (edge : Fin owner.internalEdges.length)
    (corner : Corner owner) (first : corner.face ≠ (checked.corner (.interior edge false)).face)
    (last : corner.face ≠ (checked.corner (.interior edge true)).face) :
    targetCorner checked edge corner = ⟨corner.face, corner.position⟩ := by
  unfold targetCorner
  dsimp only
  rw [ite_eq_right first, ite_eq_right last]

/-- The target of either original selected half-edge is the leading corner of that same replacement face. -/
public theorem targetCorner_selected (checked : Incidence originalGluing) (edge : Fin owner.internalEdges.length)
    (reversed : Bool) : targetCorner checked edge (checked.corner (.interior edge reversed)) =
      ⟨(checked.corner (.interior edge reversed)).face, 0⟩ := by
  unfold targetCorner
  dsimp only
  cases reversed
  · rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (Interior.original_faces_ne checked edge), ite_eq_left rfl, ite_eq_left rfl]

/-- The unchanged boundary and internal banks retain the same row-major slot capacity. -/
public theorem slotCount_eq (checked : Incidence originalGluing) (edge : Fin owner.internalEdges.length) :
    slotCount (triangulation checked edge) = slotCount owner := by
  unfold slotCount
  rw [boundary_eq, internalEdges_length]

/-- Transport the cached gluing along the actual six-corner exchange.

Both maps reuse their original inverse lookup, with slot codes retaining
their original natural position. No endpoint-based pairing is performed.
-/
public def gluing (checked : Incidence originalGluing) (edge : Fin owner.internalEdges.length) :
    Gluing (triangulation checked edge) :=
  Gluing.ofMaps
    (fun index => Fin.cast (slotCount_eq checked edge).symm
      (originalGluing.slots (sourceCorner checked edge (Corner.ofCode _ index)).code))
    (fun index => (targetCorner checked edge (Corner.ofCode owner
      (originalGluing.corners (Fin.cast (slotCount_eq checked edge) index)))).code)

/-- Reading any cached destination slot uses the exact original slot of its source occurrence. -/
public theorem gluing_slots (checked : Incidence originalGluing) (edge : Fin owner.internalEdges.length)
    (corner : Corner (triangulation checked edge)) :
    (gluing checked edge).slots corner.code =
      Fin.cast (slotCount_eq checked edge).symm (originalGluing.slots (sourceCorner checked edge corner).code) := by
  unfold gluing
  rw [Gluing.ofMaps_slots, Corner.ofCode_code]

/-- Reading any original slot in the transported bank gives its same routed target corner. -/
public theorem gluing_corners (checked : Incidence originalGluing) (edge : Fin owner.internalEdges.length)
    (slot : Slot owner) : Corner.ofCode (triangulation checked edge)
      ((gluing checked edge).corners (Fin.cast (slotCount_eq checked edge).symm slot.code)) =
        targetCorner checked edge (checked.corner slot) := by
  unfold gluing
  rw [Gluing.ofMaps_corners, Corner.ofCode_code]
  have capacity : Fin.cast (slotCount_eq checked edge)
      (Fin.cast (slotCount_eq checked edge).symm slot.code) = slot.code := Fin.ext rfl
  rw [capacity]
  rfl

/-- Check the actual transported occurrence tables and retain any indexed failure of the original checker. -/
public def prepare (checked : Incidence originalGluing) (edge : Fin owner.internalEdges.length) :
    Preparation (gluing checked edge) :=
  Purelib.Topology.Surface.Triangulation.prepare (gluing checked edge)

end Purelib.Topology.Surface.Triangulation.DiagonalFlip
