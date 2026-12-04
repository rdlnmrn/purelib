module

public import Purelib.Topology.Surface.Triangulation.Incidence
public import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.Ring

/-!
# Sums over the original bounded incidence banks

The actual corner-to-slot bijection preserves every bounded occurrence.
Reindexing its original finite sum separates the boundary slots and both
orientations of each retained internal cell, without identifying edges
that share endpoint labels.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (block)
open Purelib.Data.Nat

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {K : Type*} [CommRing K]

namespace Corner

/-- Sum the same original row-major corner bank as consecutive three-corner face blocks. -/
theorem sum_codes (values : Corner owner → K) :
    sumFin (fun index => values (ofCode owner index)) =
      sumFin (fun face => values ⟨face, 0⟩ + values ⟨face, 1⟩ + values ⟨face, 2⟩) := by
  apply (sumFin_blocks (fun index => values (ofCode owner index))).trans
  apply sumFin_congr
  intro face
  have entries (position : Fin 3) : ofCode owner (block face position) = ⟨face, position⟩ :=
    (ofCode_code ⟨face, position⟩)
  have same := sumFin_congr (fun position => congrArg values (entries position))
  apply same.trans
  rewrite [sumFin_succ, sumFin_succ, sumFin_succ]
  change values ⟨face, 0⟩ + (values ⟨face, 1⟩ + (values ⟨face, 2⟩ + 0)) = _
  ring1

end Corner

namespace Slot

/-- The row-major internal block decodes to the same retained cell and its original pair orientation. -/
theorem ofCode_block (index : Fin owner.internalEdges.length) (position : Fin 2) :
    ofCode owner (Fin.natAdd owner.boundary.length (block index position)) =
      .interior index (if position.val = 0 then false else true) := by
  dsimp only [ofCode]
  rewrite [Purelib.Data.Fin.addCases_right]
  apply congrArg₂ (Slot.interior (owner := owner))
  · apply Fin.ext
    change (index.val * 2 + position.val) / 2 = index.val
    rewrite [Nat.mul_comm index.val 2, Division.mul_add_div (by decide),
      Division.div_eq_of_lt position.isLt, Nat.add_zero]
    rfl
  · change (if (index.val * 2 + position.val) % 2 = 0 then false else true) = _
    rewrite [Nat.mul_comm index.val 2, Remainder.mul_add_mod, Remainder.mod_eq_of_lt position.isLt]
    rfl

/-- Sum every original slot as its boundary bank followed by both orientations of each internal cell. -/
theorem sum_codes (values : Slot owner → K) :
    sumFin (fun index => values (ofCode owner index)) =
      sumFin (fun index => values (.boundary index)) +
        sumFin (fun index => values (.interior index false) + values (.interior index true)) := by
  have split := sumFin_split (fun index => values (ofCode owner index))
  apply split.trans
  apply congrArg₂ (· + ·)
  · apply sumFin_congr
    intro index
    apply congrArg values
    dsimp only [ofCode]
    rewrite [Purelib.Data.Fin.addCases_left]
    rfl
  · apply (sumFin_blocks (fun index => values (ofCode owner (Fin.natAdd owner.boundary.length index)))).trans
    apply sumFin_congr
    intro index
    have entries := sumFin_congr (fun position => congrArg values (ofCode_block index position))
    apply entries.trans
    rewrite [sumFin_succ, sumFin_succ]
    change values (.interior index false) + (values (.interior index true) + 0) = _
    ring1

end Slot

namespace Incidence

variable {gluing : Gluing owner}

/-- The original incidence bijection reindexes complete face sums into boundary and internal-pair sums. -/
theorem sum_slots (checked : Incidence gluing) (values : Slot owner → K) :
    sumFin (fun face => values (checked.slot ⟨face, 0⟩) +
      values (checked.slot ⟨face, 1⟩) + values (checked.slot ⟨face, 2⟩)) =
        sumFin (fun index => values (.boundary index)) +
          sumFin (fun index => values (.interior index false) + values (.interior index true)) := by
  have each (index : Fin (faceCount * 3)) :
      values (checked.slot (Corner.ofCode owner index)) =
        values (Slot.ofCode owner (checked.bijection.forward index)) := by
    dsimp only [slot, OccurrenceIncidence.slot]
    rewrite [Corner.code_ofCode]
    rfl
  exact (Corner.sum_codes (fun corner => values (checked.slot corner))).symm.trans
    ((sumFin_congr each).trans ((sumFin_bijection checked.bijection _).trans (Slot.sum_codes values)))

/-- Endpoint differences cancel on the actual original boundary bank of a checked finite triangulation. -/
theorem boundary_difference_eq_zero (checked : Incidence gluing) (values : Fin vertexCount → K) :
    sumFin (fun index => values (Slot.boundary (owner := owner) index).edge.finish -
      values (Slot.boundary (owner := owner) index).edge.start) = 0 := by
  let difference (slot : Slot owner) := values slot.edge.finish - values slot.edge.start
  have faces (face : Fin faceCount) : difference (checked.slot ⟨face, 0⟩) +
      difference (checked.slot ⟨face, 1⟩) + difference (checked.slot ⟨face, 2⟩) = 0 := by
    dsimp only [difference]
    rewrite [checked.slot_edge, checked.slot_edge, checked.slot_edge]
    change (values (owner.faces face).second - values (owner.faces face).first) +
      (values (owner.faces face).third - values (owner.faces face).second) +
      (values (owner.faces face).first - values (owner.faces face).third) = 0
    ring1
  have pairs (index : Fin owner.internalEdges.length) :
      difference (.interior index false) + difference (.interior index true) = 0 := by
    let edge := owner.internalEdges[index.val]'index.isLt
    change (values edge.finish - values edge.start) + (values edge.start - values edge.finish) = 0
    ring1
  have allFaces := (sumFin_congr faces).trans sumFin_zero
  have allPairs := (sumFin_congr pairs).trans sumFin_zero
  have incidence := checked.sum_slots difference
  rewrite [allFaces, allPairs] at incidence
  change sumFin (fun index => difference (.boundary index)) = 0
  exact (show sumFin (fun index => difference (.boundary index)) =
    sumFin (fun index => difference (.boundary index)) + 0 by ring1).trans incidence.symm

end Incidence

end Purelib.Topology.Surface.Triangulation
