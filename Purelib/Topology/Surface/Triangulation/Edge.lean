module

public import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Data.Fin
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original edge cells and their oriented slots

A cell is a bounded position in the original boundary or internal-edge bank.
Boundary cells have one slot; internal cells have the two opposite slots of
that same original cell. The complete slot code is bijective, and projected
endpoint equality never identifies different original bank positions.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Data.Nat

variable {vertexCount faceCount : Nat}

/-- The exact number of oriented edge slots in the original boundary and internal-cell banks. -/
@[expose] def slotCount (owner : Stokes.Triangulation vertexCount faceCount) : Nat :=
  owner.boundary.length + owner.internalEdges.length * 2

set_option genInjectivity false in
/-- One original boundary or internal edge cell, identified by its bounded position in that retained bank. -/
inductive EdgeCell (owner : Stokes.Triangulation vertexCount faceCount) where
  /-- The original boundary cell at this bounded bank position. -/
  | boundary (index : Fin owner.boundary.length)
  /-- The original internal cell at this bounded bank position. -/
  | interior (index : Fin owner.internalEdges.length)
deriving @[expose] DecidableEq

constructive_injectivity EdgeCell

set_option genInjectivity false in
/-- The single original boundary slot or one of the two opposite slots of an original internal cell. -/
inductive Slot (owner : Stokes.Triangulation vertexCount faceCount) where
  /-- The original boundary slot has its retained positive boundary orientation. -/
  | boundary (index : Fin owner.boundary.length)
  /-- False retains the internal bank orientation; true retains its opposite. -/
  | interior (index : Fin owner.internalEdges.length) (reversed : Bool)
deriving @[expose] DecidableEq

constructive_injectivity Slot

namespace Slot

variable {owner : Stokes.Triangulation vertexCount faceCount}

/-- Project a slot to its exact original edge-cell bank position. -/
@[expose] def cell : Slot owner → EdgeCell owner
  | .boundary index => .boundary index
  | .interior index _ => .interior index

/-- Read the original oriented edge occurrence with its retained bounded list position. -/
@[expose] def edge : Slot owner → Stokes.OrientedEdge vertexCount
  | .boundary index => owner.boundary[index.val]'index.isLt
  | .interior index reversed =>
      let original := owner.internalEdges[index.val]'index.isLt
      if reversed then original.reverse else original

/-- An internal slot has the opposite slot of its same original cell; a boundary slot has none. -/
@[expose] def opposite : Slot owner → Option (Slot owner)
  | .boundary _ => none
  | .interior index reversed => some (.interior index (!reversed))

/-- Code the original slot in the boundary-first, internal-pair occurrence bank. -/
@[expose] def code : Slot owner → Fin (slotCount owner)
  | .boundary index => Fin.castAdd (owner.internalEdges.length * 2) index
  | .interior index reversed => Fin.natAdd owner.boundary.length
      ⟨index.val * 2 + if reversed then 1 else 0, by
        have bound := index.isLt
        cases reversed
        · change index.val * 2 + 0 < owner.internalEdges.length * 2
          omega0
        · change index.val * 2 + 1 < owner.internalEdges.length * 2
          omega0⟩

/-- Decode the original bounded slot code, retaining its bank position and pair orientation. -/
@[expose] def ofCode (owner : Stokes.Triangulation vertexCount faceCount) (index : Fin (slotCount owner)) :
    Slot owner :=
  Purelib.Data.Fin.addCases (fun boundary => .boundary boundary)
    (fun internal : Fin (owner.internalEdges.length * 2) =>
      .interior ⟨internal.val / 2, by
        have balance := Division.mod_add_div internal.val 2
        have bound := internal.isLt
        omega0⟩ (if internal.val % 2 = 0 then false else true)) index

/-- Decoding the code retains the same original slot, including its internal-cell orientation. -/
theorem ofCode_code (slot : Slot owner) : ofCode owner slot.code = slot := by
  cases slot with
  | boundary index =>
      unfold ofCode code
      rewrite [Purelib.Data.Fin.addCases_left]
      rfl
  | interior index reversed =>
      cases reversed
      · unfold ofCode code
        rewrite [Purelib.Data.Fin.addCases_right]
        apply congrArg₂ (Slot.interior (owner := owner))
        · apply Fin.ext
          change (index.val * 2 + 0) / 2 = index.val
          rewrite [Nat.mul_comm index.val 2, Division.mul_add_div (by decide),
            Division.zero_div, Nat.add_zero]
          rfl
        · change (if (index.val * 2 + 0) % 2 = 0 then false else true) = false
          rewrite [Nat.mul_comm index.val 2, Remainder.mul_add_mod, Remainder.mod_eq_of_lt (by decide), ite_eq_left rfl]
          rfl
      · unfold ofCode code
        rewrite [Purelib.Data.Fin.addCases_right]
        apply congrArg₂ (Slot.interior (owner := owner))
        · apply Fin.ext
          change (index.val * 2 + 1) / 2 = index.val
          rewrite [Nat.mul_comm index.val 2, Division.mul_add_div (by decide),
            Division.div_eq_of_lt (by decide), Nat.add_zero]
          rfl
        · change (if (index.val * 2 + 1) % 2 = 0 then false else true) = true
          rewrite [Nat.mul_comm index.val 2, Remainder.mul_add_mod, Remainder.mod_eq_of_lt (by decide),
            ite_eq_right (by decide : (1 : Nat) ≠ 0)]
          rfl

/-- Encoding the decoded bounded position recovers the original slot-bank index. -/
theorem code_ofCode (owner : Stokes.Triangulation vertexCount faceCount) (index : Fin (slotCount owner)) :
    (ofCode owner index).code = index := by
  rcases Purelib.Data.Fin.addCases_split index with ⟨boundary, same⟩ | ⟨internal, same⟩
  · cases same
    unfold ofCode
    rewrite [Purelib.Data.Fin.addCases_left]
    rfl
  · cases same
    unfold ofCode
    rewrite [Purelib.Data.Fin.addCases_right]
    apply Fin.ext
    have balance := Division.mod_add_div internal.val 2
    have remainderBound := Nat.mod_lt internal.val (by decide : 0 < 2)
    by_cases zero : internal.val % 2 = 0
    · rewrite [ite_eq_left zero]
      change owner.boundary.length + (internal.val / 2 * 2 + 0) = owner.boundary.length + internal.val
      omega0
    · rewrite [ite_eq_right zero]
      change owner.boundary.length + (internal.val / 2 * 2 + 1) = owner.boundary.length + internal.val
      omega0

/-- Slot codes identify original cells and orientations even when their projected endpoints coincide. -/
theorem code_injective (left right : Slot owner) (same : left.code = right.code) : left = right :=
  left.ofCode_code.symm.trans ((congrArg (ofCode owner) same).trans right.ofCode_code)

/-- Two retained internal slots of the same original cell have opposite projected edges. -/
theorem opposite_edge (index : Fin owner.internalEdges.length) (reversed : Bool) :
    (Slot.interior index (!reversed) : Slot owner).edge = (Slot.interior index reversed : Slot owner).edge.reverse := by
  cases reversed
  · rfl
  · exact Stokes.OrientedEdge.reverse_reverse _ |>.symm

/-- Reversing twice restores the same original internal-cell slot. -/
theorem opposite_twice (index : Fin owner.internalEdges.length) (reversed : Bool) :
    (Slot.interior index (!(!reversed)) : Slot owner) = .interior index reversed := by
  cases reversed <;> rfl

/-- Opposite internal slots retain the same original edge-cell identity. -/
theorem opposite_cell (index : Fin owner.internalEdges.length) (reversed : Bool) :
    (Slot.interior index (!reversed) : Slot owner).cell = (Slot.interior index reversed : Slot owner).cell := rfl

end Slot

end Purelib.Topology.Surface.Triangulation
