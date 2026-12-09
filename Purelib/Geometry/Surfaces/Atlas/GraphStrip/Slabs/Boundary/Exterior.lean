module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Boundary
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
import Purelib.Data.Fin
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.Vector.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.QuotientFreeOmega

/-! # The exact directed exterior occurrences of an original slab chain -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (Index)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}

/-- An exterior occurrence retains its selected original slab and positively directed side. -/
public abbrev ExteriorPiece (slabs : Slabs strip cuts) :=
  (cell : slabs.Cell) × {side : Index // slabs.ExteriorSide cell side}

namespace ExteriorPiece

variable {slabs : Slabs strip cuts}

/-- The side's actual oriented edge in the original quadrilateral. -/
public def edge (piece : slabs.ExteriorPiece) :
    Stokes.OrientedEdge ((slabs.intervals.length + 1) + (slabs.intervals.length + 1)) :=
  (slabs.quadrilateral piece.1).boundaryEdge piece.2.val

/-- Compute the side's exact unchanged original triangulation boundary slot. -/
public def slot (piece : slabs.ExteriorPiece) : Fin slabs.triangulation.boundary.length :=
  (slabs.exteriorSlot piece.2.property).val

/-- The slot reads the exact directed edge of the selected original quadrilateral. -/
public theorem slot_edge (piece : slabs.ExteriorPiece) :
    (slabs.triangulation.boundary[piece.slot.val]'piece.slot.isLt) = piece.edge := by
  have same := slabs.incidence.property.slot_edge (slabs.sideCorner piece.1 piece.2.val)
  rw [(slabs.exteriorSlot piece.2.property).property] at same
  exact same.trans (slabs.sideCorner_edge piece.1 piece.2.val)

end ExteriorPiece

namespace Prepared

/-- The checked original interval chain has at least one retained cell. -/
private theorem hasCell (checked : Prepared strip cuts depth) : 0 < checked.slabs.intervals.length :=
  checked.slabs.chain.nonempty checked.proper.ne

/-- The first original cell reads its exact endpoint index. -/
private def firstCell (checked : Prepared strip cuts depth) : checked.slabs.Cell :=
  ⟨0, checked.hasCell⟩

/-- The last original cell reads its exact bounded terminal interval index. -/
private def lastCell (checked : Prepared strip cuts depth) : checked.slabs.Cell :=
  ⟨checked.slabs.intervals.length - 1, by have positive := checked.hasCell; omega0⟩

/-- The last original interval ends at the last retained endpoint index. -/
private theorem lastCell_finish (checked : Prepared strip cuts depth) :
    checked.lastCell.val + 1 = checked.slabs.intervals.length := by
  have positive := checked.hasCell
  change checked.slabs.intervals.length - 1 + 1 = _
  omega0

/-- The lower pass keeps increasing slab indices and then the terminal right side. -/
private def lowerPiece (checked : Prepared strip cuts depth)
    (position : Fin (checked.slabs.intervals.length + 1)) : checked.slabs.ExteriorPiece :=
  if inside : position.val < checked.slabs.intervals.length then
    let cell : checked.slabs.Cell := ⟨position.val, inside⟩
    ⟨cell, 0, .bottom cell⟩
  else ⟨checked.lastCell, 1, .right checked.lastCell checked.lastCell_finish⟩

/-- The upper pass keeps decreasing slab indices and then the initial left side. -/
private def upperPiece (checked : Prepared strip cuts depth)
    (position : Fin (checked.slabs.intervals.length + 1)) : checked.slabs.ExteriorPiece :=
  if last : position.val = checked.slabs.intervals.length then
    ⟨checked.firstCell, 3, .left checked.firstCell rfl⟩
  else
    let cell : checked.slabs.Cell := ⟨checked.slabs.intervals.length - (position.val + 1), by
      have positive := checked.hasCell
      omega0⟩
    ⟨cell, 2, .top cell⟩

/-- Read the exact source side in the positive order of the original graph strip boundary. -/
public def exteriorPiece (checked : Prepared strip cuts depth) :
    checked.slabs.Vertex → checked.slabs.ExteriorPiece :=
  addCases checked.lowerPiece checked.upperPiece

/-- The original exterior word computes each exact boundary slot once in the same positive order. -/
public def exteriorWord (checked : Prepared strip cuts depth) :
    List (Fin checked.slabs.triangulation.boundary.length) :=
  List.ofFn fun position => (checked.exteriorPiece position).slot

/-- The original first lower vertex starts the whole cyclic exterior traversal. -/
private def boundaryVertex (checked : Prepared strip cuts depth) :
    checked.slabs.Vertex → checked.slabs.Vertex :=
  addCases checked.slabs.lowerVertex
    (fun position => checked.slabs.upperVertex
      ⟨checked.slabs.intervals.length - position.val, by
        have bounded := position.isLt
        omega0⟩)

/-- Every original ordered lower position has its displayed lower start vertex. -/
private theorem lowerPiece_start (checked : Prepared strip cuts depth)
    (position : Fin (checked.slabs.intervals.length + 1)) :
    (checked.lowerPiece position).edge.start = checked.slabs.lowerVertex position := by
  unfold lowerPiece
  split
  · rfl
  · rename_i final
    have exactPosition : checked.lastCell.succ = position := by
      apply Fin.ext
      have last := checked.lastCell_finish
      have bounded := position.isLt
      change checked.lastCell.val + 1 = position.val
      omega0
    change checked.slabs.lowerVertex checked.lastCell.succ = checked.slabs.lowerVertex position
    exact congrArg checked.slabs.lowerVertex exactPosition

/-- Every original ordered upper position has its displayed right-to-left upper start vertex. -/
private theorem upperPiece_start (checked : Prepared strip cuts depth)
    (position : Fin (checked.slabs.intervals.length + 1)) :
    (checked.upperPiece position).edge.start = checked.slabs.upperVertex
      ⟨checked.slabs.intervals.length - position.val, by have bounded := position.isLt; omega0⟩ := by
  unfold upperPiece
  split
  · rename_i last
    apply congrArg checked.slabs.upperVertex
    apply Fin.ext
    change 0 = checked.slabs.intervals.length - position.val
    omega0
  · rename_i beforeEnd
    apply congrArg checked.slabs.upperVertex
    apply Fin.ext
    change checked.slabs.intervals.length - (position.val + 1) + 1 =
      checked.slabs.intervals.length - position.val
    have bounded := position.isLt
    omega0

/-- The actual selected source edge starts at the same original vertex as its exterior position. -/
private theorem exteriorPiece_start (checked : Prepared strip cuts depth) (position : checked.slabs.Vertex) :
    (checked.exteriorPiece position).edge.start = checked.boundaryVertex position := by
  rcases addCases_split position with ⟨index, selected⟩ | ⟨index, selected⟩
  · rw [selected, exteriorPiece, boundaryVertex, addCases_left, addCases_left]
    exact checked.lowerPiece_start index
  · rw [selected, exteriorPiece, boundaryVertex, addCases_right, addCases_right]
    exact checked.upperPiece_start index

/-- Reversing the exact upper bank and retaining the lower bank is an involution. -/
private theorem boundaryVertex_twice (checked : Prepared strip cuts depth) (position : checked.slabs.Vertex) :
    checked.boundaryVertex (checked.boundaryVertex position) = position := by
  rcases addCases_split position with ⟨index, selected⟩ | ⟨index, selected⟩
  · rw [selected, boundaryVertex, addCases_left, lowerVertex, addCases_left, lowerVertex]
  · rw [selected, boundaryVertex, addCases_right, upperVertex, addCases_right, upperVertex]
    apply Fin.ext
    have bounded := index.isLt
    change checked.slabs.intervals.length + 1 +
      (checked.slabs.intervals.length - (checked.slabs.intervals.length - index.val)) =
      checked.slabs.intervals.length + 1 + index.val
    omega0

/-- The ordered slot starts at the preserved original vertex of the selected exterior position. -/
private theorem exteriorSlot_start (checked : Prepared strip cuts depth) (position : checked.slabs.Vertex) :
    (checked.slabs.topology.boundaryStart (checked.exteriorPiece position).slot).val =
      checked.boundaryVertex position := by
  rw [checked.slabs.topology.boundaryStart_vertex, (checked.exteriorPiece position).slot_edge]
  exact checked.exteriorPiece_start position

/-- The exterior word preserves each bounded original boundary slot exactly once. -/
public theorem exteriorWord_permutation (checked : Prepared strip cuts depth) :
    List.Perm checked.exteriorWord
      (List.ofFn fun index : Fin checked.slabs.triangulation.boundary.length => index) := by
  have injective : Function.Injective (fun position => (checked.exteriorPiece position).slot) := by
    intro left right equal
    have start := congrArg (fun slot => (checked.slabs.topology.boundaryStart slot).val) equal
    rw [checked.exteriorSlot_start, checked.exteriorSlot_start] at start
    have restored := congrArg checked.boundaryVertex start
    rw [checked.boundaryVertex_twice, checked.boundaryVertex_twice] at restored
    exact restored
  apply Permutation.of_nodup_mem_iff (OfFn.Nodup.nodup_ofFn_of_injective injective)
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal))
  intro slot
  constructor
  · intro _
    exact OfFn.Basic.mem_ofFn.mpr ⟨slot, rfl⟩
  · intro _
    let start := checked.slabs.topology.boundaryStart slot
    let position := checked.boundaryVertex start.val
    have original :
        checked.slabs.topology.boundaryStart (checked.exteriorPiece position).slot = start := by
      apply Subtype.ext
      rw [checked.exteriorSlot_start]
      exact checked.boundaryVertex_twice start.val
    have recovered := congrArg checked.slabs.topology.outgoingBoundary original
    rw [checked.slabs.topology.outgoing_boundaryStart,
      checked.slabs.topology.outgoing_boundaryStart] at recovered
    exact OfFn.Basic.mem_ofFn.mpr ⟨position, recovered⟩

/-- Advance one exact bounded occurrence in the positive exterior order, wrapping at its terminal side. -/
public def exteriorNext (checked : Prepared strip cuts depth) (position : checked.slabs.Vertex) :
    checked.slabs.Vertex :=
  if next : position.val + 1 < (checked.slabs.intervals.length + 1) + (checked.slabs.intervals.length + 1)
  then ⟨position.val + 1, next⟩ else 0

/-- The lower piece finishes at the next original lower vertex or the first upper vertex. -/
private theorem lowerPiece_finish (checked : Prepared strip cuts depth)
    (position : Fin (checked.slabs.intervals.length + 1)) :
    (checked.lowerPiece position).edge.finish =
      checked.boundaryVertex (checked.exteriorNext (position.castAdd _)) := by
  unfold lowerPiece
  have advance : (position.castAdd (checked.slabs.intervals.length + 1)).val + 1 <
      (checked.slabs.intervals.length + 1) + (checked.slabs.intervals.length + 1) := by
    have bounded := position.isLt
    change position.val + 1 < (checked.slabs.intervals.length + 1) + (checked.slabs.intervals.length + 1)
    omega0
  rw [exteriorNext, dite_eq_left advance]
  split
  · rename_i inside
    let next : Fin (checked.slabs.intervals.length + 1) := ⟨position.val + 1, by omega0⟩
    have same : (⟨(position.castAdd _).val + 1, advance⟩ : checked.slabs.Vertex) = next.castAdd _ := by
      apply Fin.ext
      rfl
    rw [same, boundaryVertex, addCases_left]
    rfl
  · rename_i final
    let first : Fin (checked.slabs.intervals.length + 1) := 0
    have same : (⟨(position.castAdd _).val + 1, advance⟩ : checked.slabs.Vertex) = first.natAdd _ := by
      apply Fin.ext
      have bounded := position.isLt
      change position.val + 1 = checked.slabs.intervals.length + 1 + 0
      omega0
    rw [same, boundaryVertex, addCases_right]
    apply congrArg checked.slabs.upperVertex
    apply Fin.ext
    change checked.lastCell.val + 1 = checked.slabs.intervals.length - 0
    exact checked.lastCell_finish

/-- The upper piece finishes at the next reversed upper vertex or the original first lower vertex. -/
private theorem upperPiece_finish (checked : Prepared strip cuts depth)
    (position : Fin (checked.slabs.intervals.length + 1)) :
    (checked.upperPiece position).edge.finish =
      checked.boundaryVertex (checked.exteriorNext (position.natAdd _)) := by
  unfold upperPiece
  split
  · rename_i last
    have final : ¬(position.natAdd (checked.slabs.intervals.length + 1)).val + 1 <
        (checked.slabs.intervals.length + 1) + (checked.slabs.intervals.length + 1) := by
      change ¬checked.slabs.intervals.length + 1 + position.val + 1 <
        (checked.slabs.intervals.length + 1) + (checked.slabs.intervals.length + 1)
      omega0
    rw [exteriorNext, dite_eq_right final]
    change checked.slabs.lowerVertex checked.firstCell.castSucc =
      checked.boundaryVertex ((0 : Fin (checked.slabs.intervals.length + 1)).castAdd _)
    rw [boundaryVertex, addCases_left]
    rfl
  · rename_i beforeEnd
    have bounded := position.isLt
    have advance : (position.natAdd (checked.slabs.intervals.length + 1)).val + 1 <
        (checked.slabs.intervals.length + 1) + (checked.slabs.intervals.length + 1) := by
      change checked.slabs.intervals.length + 1 + position.val + 1 <
        (checked.slabs.intervals.length + 1) + (checked.slabs.intervals.length + 1)
      omega0
    let next : Fin (checked.slabs.intervals.length + 1) := ⟨position.val + 1, by omega0⟩
    have same : (⟨(position.natAdd _).val + 1, advance⟩ : checked.slabs.Vertex) = next.natAdd _ := by
      apply Fin.ext
      change checked.slabs.intervals.length + 1 + position.val + 1 =
        checked.slabs.intervals.length + 1 + (position.val + 1)
      exact Nat.add_assoc _ _ _
    rw [exteriorNext, dite_eq_left advance, same, boundaryVertex, addCases_right]
    rfl

/-- Each selected exterior side finishes at the original start vertex of its next exterior position. -/
private theorem exteriorPiece_finish (checked : Prepared strip cuts depth) (position : checked.slabs.Vertex) :
    (checked.exteriorPiece position).edge.finish = checked.boundaryVertex (checked.exteriorNext position) := by
  rcases addCases_split position with ⟨index, selected⟩ | ⟨index, selected⟩
  · rw [selected, exteriorPiece, addCases_left]
    exact checked.lowerPiece_finish index
  · rw [selected, exteriorPiece, addCases_right]
    exact checked.upperPiece_finish index

/-- The exact original topology follows the same positive exterior order, including its closing step. -/
public theorem exteriorNext_slot (checked : Prepared strip cuts depth) (position : checked.slabs.Vertex) :
    checked.slabs.topology.nextBoundary (checked.exteriorPiece position).slot =
      (checked.exteriorPiece (checked.exteriorNext position)).slot := by
  have connected : checked.slabs.topology.boundaryFinish (checked.exteriorPiece position).slot =
      checked.slabs.topology.boundaryStart (checked.exteriorPiece (checked.exteriorNext position)).slot := by
    apply Subtype.ext
    rw [checked.slabs.topology.boundaryFinish_vertex, (checked.exteriorPiece position).slot_edge,
      checked.exteriorPiece_finish, checked.exteriorSlot_start]
  change checked.slabs.topology.outgoingBoundary
      (checked.slabs.topology.boundaryFinish (checked.exteriorPiece position).slot) =
    (checked.exteriorPiece (checked.exteriorNext position)).slot
  rw [connected, checked.slabs.topology.outgoing_boundaryStart]

/-- Group the original ordered source occurrences by their displayed parent side. -/
public def exteriorGroup (checked : Prepared strip cuts depth) (side : Index) :
    List checked.slabs.ExteriorPiece :=
  (List.ofFn checked.exteriorPiece).filter (fun piece => decide (piece.2.val = side))

/-- A parent side group retains exactly its source occurrences in the checked exterior word. -/
public theorem mem_exteriorGroup (checked : Prepared strip cuts depth) (side : Index)
    (piece : checked.slabs.ExteriorPiece) :
    piece ∈ checked.exteriorGroup side ↔
      (∃ position, checked.exteriorPiece position = piece) ∧ piece.2.val = side := by
  unfold exteriorGroup
  constructor
  · intro member
    have retained := Filter.mem_filter.mp member
    exact ⟨OfFn.Basic.mem_ofFn.mp retained.1, of_decide_eq_true retained.2⟩
  · rintro ⟨⟨position, same⟩, selected⟩
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨position, same⟩, decide_eq_true selected⟩

/-- Locate the displayed original side, preserving the supplied cell on either graph bank. -/
public def exteriorPosition (checked : Prepared strip cuts depth) (side : Index) (cell : checked.slabs.Cell) :
    {position : checked.slabs.Vertex // (checked.exteriorPiece position).2.val = side ∧
      (side = 0 ∨ side = 2 → (checked.exteriorPiece position).1 = cell)} := by
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun rest =>
    Fin.cases ?_ (fun rest => Fin.cases ?_ (fun impossible => nomatch impossible) rest) rest) rest) side
  · refine ⟨cell.castSucc.castAdd _, ?_⟩
    rw [exteriorPiece, addCases_left, lowerPiece,
      dite_eq_left (show cell.castSucc.val < checked.slabs.intervals.length from cell.isLt)]
    exact ⟨rfl, fun _ => rfl⟩
  · let last : Fin (checked.slabs.intervals.length + 1) := ⟨checked.slabs.intervals.length, Nat.lt_succ_self _⟩
    have terminal : ¬last.val < checked.slabs.intervals.length := Nat.lt_irrefl _
    refine ⟨last.castAdd _, ?_⟩
    rw [exteriorPiece, addCases_left, lowerPiece, dite_eq_right terminal]
    exact ⟨rfl, fun horizontal => ((by decide +kernel : ¬((1 : Index) = 0 ∨ (1 : Index) = 2)) horizontal).elim⟩
  · let position : Fin (checked.slabs.intervals.length + 1) :=
      ⟨checked.slabs.intervals.length - (cell.val + 1), by have bound := cell.isLt; omega0⟩
    have beforeEnd : position.val ≠ checked.slabs.intervals.length := by
      have bound := cell.isLt
      change checked.slabs.intervals.length - (cell.val + 1) ≠ checked.slabs.intervals.length
      omega0
    refine ⟨position.natAdd _, ?_⟩
    rw [exteriorPiece, addCases_right, upperPiece, dite_eq_right beforeEnd]
    refine ⟨rfl, fun _ => Fin.ext ?_⟩
    have bound := cell.isLt
    change checked.slabs.intervals.length - (checked.slabs.intervals.length - (cell.val + 1) + 1) = cell.val
    omega0
  · let last : Fin (checked.slabs.intervals.length + 1) := ⟨checked.slabs.intervals.length, Nat.lt_succ_self _⟩
    refine ⟨last.natAdd _, ?_⟩
    rw [exteriorPiece, addCases_right, upperPiece, dite_eq_left (show last.val = _ from rfl)]
    exact ⟨rfl, fun horizontal => ((by decide +kernel : ¬((3 : Index) = 0 ∨ (3 : Index) = 2)) horizontal).elim⟩

end Prepared

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
