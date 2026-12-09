module

public import Purelib.Topology.Surface.Triangulation.Link.Word
public import Purelib.Data.Gaussian.Basic
public import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Surface.Triangulation.Incidence.Sum
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring

/-! # Dual edge weights of cochains on original triangle incidences -/

namespace Purelib.Topology.Surface.Triangulation.Incidence

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Sewing.SewingRetraction (wordValue)

variable {vertexCount faceCount : Nat} {owner : Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- Assign a cochain to the same bounded cells with the primal-first crossing sign.

The positive dual edge runs out across its false slot. Its coefficient
is the negative of the cochain reading in that slot's primal direction.
-/
public def dualWeights (value : OrientedEdge vertexCount → Canonical)
    (index : Fin owner.internalEdges.length) : Canonical :=
  -value (Slot.interior (owner := owner) index false).edge

/-- Read a dual weight at a signed original internal slot. -/
public def dualSlotWeight (weights : Fin owner.internalEdges.length → Canonical) : Slot owner → Canonical
  | .boundary _ => 0
  | .interior index reversed => if reversed then -weights index else weights index

/-- The signed dual slot is the negative cochain reading of its same primal side. -/
public theorem dualSlotWeight_eq (closed : owner.boundary = [])
    (value : OrientedEdge vertexCount → Canonical) (anti : ∀ edge, value edge.reverse = -value edge)
    (slot : Slot owner) : dualSlotWeight (dualWeights value) slot = -value slot.edge := by
  cases slot with
  | boundary index => exact Fin.elim0 (Fin.cast (congrArg List.length closed) index)
  | interior index reversed =>
    cases reversed
    · rfl
    · exact (congrArg Neg.neg (anti (Slot.interior (owner := owner) index false).edge)).symm

/-- Boundary coefficient of a weighted dual chain at one original face.

The same bounded internal edge supplies both incident faces. The false
slot is the start and the true slot is the finish. The coefficient
counts incoming weights positively and outgoing weights negatively.
-/
public def dualBoundary (checked : Incidence gluing) (weights : Fin owner.internalEdges.length → Canonical)
    (face : Fin faceCount) : Canonical :=
  sumFin fun index =>
    (if (checked.dualEdge index).finish = face then weights index else 0) -
    (if (checked.dualEdge index).start = face then weights index else 0)

/-- Negation commutes with selecting this one incident face's weight. -/
private theorem signedSelection (condition : Prop) [Decidable condition] (value : Canonical) :
    (if condition then -value else 0) = -(if condition then value else 0) := by
  by_cases selected : condition
  · rewrite [ite_eq_left selected, ite_eq_left selected]
    rfl
  · rewrite [ite_eq_right selected, ite_eq_right selected]
    exact neg_zero.symm

/-- The dual boundary of the signed cochain weights equals its original triangle-boundary reading.

Reindexing the original corner and slot tables proves the relation at
one face. Empty boundary excludes unpaired slots, and the opposite slot
of each retained internal edge has the negated reading.
-/
public theorem dualBoundary_dualWeights (checked : Incidence gluing) (closed : owner.boundary = [])
    (value : OrientedEdge vertexCount → Canonical) (anti : ∀ edge, value edge.reverse = -value edge)
    (face : Fin faceCount) :
    checked.dualBoundary (dualWeights value) face = wordValue value (owner.faces face).boundary := by
  let read (slot : Slot owner) := if (checked.corner slot).face = face then value slot.edge else 0
  have faceSum : sumFin (fun row => read (checked.slot ⟨row, 0⟩) +
      read (checked.slot ⟨row, 1⟩) + read (checked.slot ⟨row, 2⟩)) =
      wordValue value (owner.faces face).boundary := by
    let atFace (row : Fin faceCount) :=
      if row = face then wordValue value (owner.faces row).boundary else 0
    apply (sumFin_congr (right := atFace) ?_).trans (sumFin_ite_eq face _)
    intro row
    dsimp only [read, atFace]
    rewrite [checked.corner_slot, checked.corner_slot, checked.corner_slot,
      checked.slot_edge, checked.slot_edge, checked.slot_edge]
    change (if row = face then value (Corner.mk row 0 : Corner owner).edge else 0) +
      (if row = face then value (Corner.mk row 1 : Corner owner).edge else 0) +
      (if row = face then value (Corner.mk row 2 : Corner owner).edge else 0) = _
    by_cases same : row = face
    · rewrite [ite_eq_left same, ite_eq_left same, ite_eq_left same, ite_eq_left same]
      change _ = value (Corner.mk row 0 : Corner owner).edge +
        (value (Corner.mk row 1 : Corner owner).edge + (value (Corner.mk row 2 : Corner owner).edge + 0))
      ring1
    · rewrite [ite_eq_right same, ite_eq_right same, ite_eq_right same, ite_eq_right same]
      exact add_zero 0 |>.trans (add_zero 0)
  have noBoundary : sumFin (fun index => read (.boundary index)) = 0 :=
    (sumFin_congr (fun index => Fin.elim0 (Fin.cast (congrArg List.length closed) index))).trans sumFin_zero
  have internalSum : sumFin (fun index => read (.interior index false) + read (.interior index true)) =
      wordValue value (owner.faces face).boundary := by
    have all := checked.sum_slots read
    rewrite [faceSum, noBoundary, zero_add] at all
    exact all.symm
  rw [dualBoundary, ← internalSum]
  apply sumFin_congr
  intro index
  let initial := (checked.corner (.interior index false)).face
  let terminal := (checked.corner (.interior index true)).face
  let positive := value (Slot.interior (owner := owner) index false).edge
  change (if terminal = face then -positive else 0) - (if initial = face then -positive else 0) =
    (if initial = face then positive else 0) +
      (if terminal = face then value (Slot.interior (owner := owner) index true).edge else 0)
  have opposite : (Slot.interior index true : Slot owner).edge =
      (Slot.interior index false : Slot owner).edge.reverse :=
    Slot.opposite_edge index false
  have backward : value (Slot.interior (owner := owner) index true).edge = -positive :=
    (congrArg value opposite).trans (anti _)
  rewrite [backward, signedSelection (initial = face) positive, Canonical.sub_eq_add_neg, neg_neg]
  exact Canonical.add_comm _ _

end Purelib.Topology.Surface.Triangulation.Incidence
