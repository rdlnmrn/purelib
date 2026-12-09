module

public import Purelib.Topology.Polygon.Stokes.VertexWord
public import Purelib.Data.Fin.Bijection.Orbit
public import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Complementary original vertex arcs from one retained successor orbit -/

public section

namespace Purelib.Topology.Polygon.Stokes.VertexWord

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Fin
open Purelib.Data.Fin.Cyclic
open Purelib.Data.List

variable {vertexCount count : Nat} {base : Fin count}

/-- Read a retained original orbit position, repeating its base only at the closing endpoint.

Every ordinary index consumes the same stored orbit spine. The supplied
length is the exact cached length of that original spine, paid once before
repeated lookups. The additional final position closes the spine at its
retained base without scanning a new orbit or copying its complete bank.
-/
@[expose] def arcPosition (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base)
    (length : Nat) (stored : length = orbit.labels.length)
    (index : Fin (orbit.labels.length + 1)) : Fin count :=
  if before : index.val < length then orbit.get ⟨index.val, stored ▸ before⟩ else base

/-- An ordinary closed-spine position reads its exact original cached orbit entry. -/
theorem arcPosition_before (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base)
    (index : Fin (orbit.labels.length + 1)) (before : index.val < orbit.labels.length) :
    arcPosition positive orbit orbit.labels.length rfl index = orbit.get ⟨index.val, before⟩ := by
  unfold arcPosition
  rewrite [dite_eq_left before]
  rfl

/-- The final closed-spine position is the same original retained base. -/
theorem arcPosition_last (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base) :
    arcPosition positive orbit orbit.labels.length rfl (Fin.last orbit.labels.length) = base := by
  unfold arcPosition
  have notBefore : ¬(Fin.last orbit.labels.length).val < orbit.labels.length := Nat.lt_irrefl _
  rewrite [dite_eq_right notBefore]
  rfl

/-- Every closed-spine position retains its original iteration identity and final return. -/
theorem arcPosition_eq_iterate (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base)
    (index : Fin (orbit.labels.length + 1)) :
    arcPosition positive orbit orbit.labels.length rfl index =
      Bijection.iterateForward (Successor.bijection positive) index.val base := by
  unfold arcPosition
  by_cases before : index.val < orbit.labels.length
  · rewrite [dite_eq_left before]
    exact orbit.get_eq _
  · rewrite [dite_eq_right before]
    have last : index.val = orbit.labels.length := by
      have bound := index.isLt
      omega0
    rewrite [last]
    exact orbit.returns.symm

/-- Consecutive closed-spine readings retain one step of the original successor operation. -/
theorem arcPosition_next (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base) (index : Fin orbit.labels.length) :
    Successor.cyclicSuccessor positive
      (arcPosition positive orbit orbit.labels.length rfl index.castSucc) =
      arcPosition positive orbit orbit.labels.length rfl index.succ := by
  rewrite [arcPosition_eq_iterate, arcPosition_eq_iterate]
  rfl

/-- Retain the original word's arc from the stored base through the supplied cached cut occurrence.

The cut occurrence is included. Each lookup reads an original position
from the supplied orbit value and then that same label in the original
vertex word; no independent orbit producer is invoked.
-/
@[expose] def arcTo (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length) :
    Vec (Fin vertexCount) (cut.val + 1) :=
  let length := orbit.labels.length
  vectorOfFn fun index => values (arcPosition positive orbit length rfl ⟨index.val, by
    have bound := index.isLt
    have cutBound := cut.isLt
    omega0⟩)

/-- Retain the complementary original arc from the cached cut through the original closing base.

Both endpoint occurrences are included. The same closed-spine reader
consumes the supplied original orbit bank, sharing its cached labels with
the first arc and retaining the original final return as its last label.
-/
@[expose] def arcFrom (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length) :
    Vec (Fin vertexCount) (orbit.labels.length - cut.val + 1) :=
  let length := orbit.labels.length
  vectorOfFn (n := length - cut.val + 1) fun index =>
    values (arcPosition positive orbit length rfl ⟨cut.val + index.val, by
      have bound := index.isLt
      have cutBound := cut.isLt
      omega0⟩)

/-- Lookup on the first arc retains its exact original bounded cached position. -/
theorem arcTo_apply (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (index : Fin (cut.val + 1)) :
    arcTo positive values orbit cut index = values (orbit.get
      ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.succ_le_of_lt cut.isLt)⟩) := by
  unfold arcTo
  rewrite [vectorOfFn_apply]
  exact congrArg values (arcPosition_before positive orbit _
    (Nat.lt_of_lt_of_le index.isLt (Nat.succ_le_of_lt cut.isLt)))

/-- Lookup on the complementary arc retains its exact position in the same closed cached spine. -/
theorem arcFrom_apply (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (index : Fin (orbit.labels.length - cut.val + 1)) :
    arcFrom positive values orbit cut index = values
      (arcPosition positive orbit orbit.labels.length rfl
        ⟨cut.val + index.val, by
          have bound := index.isLt
          have cutBound := cut.isLt
          omega0⟩) := by
  unfold arcFrom
  exact vectorOfFn_apply _ _

/-- An injective original reading stays injective on the retained first arc.

Every position reads the same original bounded orbit entry. The original
stored spine has no repeated labels, so equality of two readings recovers
both original orbit positions and their corresponding arc positions.
-/
theorem arcTo_reading_injective {Alpha : Type*} (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (reading : Fin count → Alpha) (injective : Function.Injective reading) :
    Function.Injective (fun index : Fin (cut.val + 1) => reading (orbit.get
      ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.succ_le_of_lt cut.isLt)⟩)) := by
  intro first last same
  apply Fin.ext
  exact Nodup.getElem_index_injective orbit.labels_nodup
    (Nat.lt_of_lt_of_le first.isLt (Nat.succ_le_of_lt cut.isLt))
    (Nat.lt_of_lt_of_le last.isLt (Nat.succ_le_of_lt cut.isLt)) (injective same)

/-- An injective original reading stays injective on a complementary arc with a positive cut.

The retained closed spine repeats the base only at its final position.
A positive cut excludes its original initial position. Duplicate-free
ordinary readings and the same final base readback therefore recover
every original position of the complementary arc.
-/
theorem arcFrom_reading_injective {Alpha : Type*} (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (cutPositive : 0 < cut.val) (reading : Fin count → Alpha) (injective : Function.Injective reading) :
    Function.Injective (fun index : Fin (orbit.labels.length - cut.val + 1) => reading
      (arcPosition positive orbit orbit.labels.length rfl
        ⟨cut.val + index.val, by
          have bound := index.isLt
          omega0⟩)) := by
  intro first last same
  let originalFirst : Fin (orbit.labels.length + 1) := ⟨cut.val + first.val, by
    have bound := first.isLt
    have cutBound := cut.isLt
    omega0⟩
  let originalLast : Fin (orbit.labels.length + 1) := ⟨cut.val + last.val, by
    have bound := last.isLt
    have cutBound := cut.isLt
    omega0⟩
  have original := injective same
  change arcPosition positive orbit orbit.labels.length rfl originalFirst =
    arcPosition positive orbit orbit.labels.length rfl originalLast at original
  have final (position : Fin (orbit.labels.length + 1)) (notBefore : ¬position.val < orbit.labels.length) :
      position = Fin.last orbit.labels.length := by
    apply Fin.ext
    have bound := position.isLt
    change position.val = orbit.labels.length
    omega0
  by_cases firstBefore : originalFirst.val < orbit.labels.length
  · rewrite [arcPosition_before positive orbit originalFirst firstBefore] at original
    by_cases lastBefore : originalLast.val < orbit.labels.length
    · rewrite [arcPosition_before positive orbit originalLast lastBefore] at original
      have positions := Nodup.getElem_index_injective orbit.labels_nodup firstBefore lastBefore original
      apply Fin.ext
      exact Nat.add_left_cancel positions
    · rewrite [final originalLast lastBefore, arcPosition_last] at original
      have positions := Nodup.getElem_index_injective orbit.labels_nodup firstBefore orbit.labels_positive
        (original.trans orbit.first.symm)
      have firstPositive : 0 < originalFirst.val := by
        change 0 < cut.val + first.val
        omega0
      exact (Nat.ne_of_gt firstPositive positions).elim
  · by_cases lastBefore : originalLast.val < orbit.labels.length
    · rewrite [final originalFirst firstBefore, arcPosition_last,
        arcPosition_before positive orbit originalLast lastBefore] at original
      have positions := Nodup.getElem_index_injective orbit.labels_nodup orbit.labels_positive lastBefore
        (orbit.first.trans original)
      have lastPositive : 0 < originalLast.val := by
        change 0 < cut.val + last.val
        omega0
      exact (Nat.ne_of_gt lastPositive positions.symm).elim
    · have positions := congrArg Fin.val ((final originalFirst firstBefore).trans
        (final originalLast lastBefore).symm)
      apply Fin.ext
      exact Nat.add_left_cancel positions

/-- The first arc begins at the same original base label. -/
theorem arcTo_first (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length) :
    arcTo positive values orbit cut ⟨0, Nat.zero_lt_succ cut.val⟩ = values base := by
  rewrite [arcTo_apply, orbit.get_eq]
  rfl

/-- The first arc ends at the exact original cached cut label. -/
theorem arcTo_last (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length) :
    arcTo positive values orbit cut (Fin.last cut.val) = values (orbit.get cut) := by
  rewrite [arcTo_apply]
  rfl

/-- The complementary arc begins at the same original cached cut label. -/
theorem arcFrom_first (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length) :
    arcFrom positive values orbit cut
      ⟨0, Nat.zero_lt_succ (orbit.labels.length - cut.val)⟩ = values (orbit.get cut) := by
  rewrite [arcFrom_apply, arcPosition_eq_iterate, orbit.get_eq]
  rfl

/-- The complementary arc ends at the same original retained base label. -/
theorem arcFrom_last (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length) :
    arcFrom positive values orbit cut (Fin.last (orbit.labels.length - cut.val)) =
      values base := by
  rewrite [arcFrom_apply, arcPosition_eq_iterate]
  have last : cut.val + (orbit.labels.length - cut.val) = orbit.labels.length := by
    have cutBound := cut.isLt
    omega0
  change values (Bijection.iterateForward (Successor.bijection positive)
    (cut.val + (orbit.labels.length - cut.val)) base) = values base
  rewrite [last, orbit.returns]
  rfl

/-- An ordinary step on the first arc retains its original cached source position and successor. -/
theorem arcTo_succ (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (index : Fin cut.val) :
    arcTo positive values orbit cut index.succ =
      values (Successor.cyclicSuccessor positive
        (orbit.get ⟨index.val, Nat.lt_trans index.isLt cut.isLt⟩)) := by
  rewrite [arcTo_apply, orbit.get_eq, orbit.get_eq]
  rfl

/-- A step on the complementary arc retains its original successor, including the final return. -/
theorem arcFrom_succ (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (index : Fin (orbit.labels.length - cut.val)) :
    arcFrom positive values orbit cut index.succ =
      values (Successor.cyclicSuccessor positive (orbit.get ⟨cut.val + index.val, by
        have bound := index.isLt
        have cutBound := cut.isLt
        omega0⟩)) := by
  rewrite [arcFrom_apply, arcPosition_eq_iterate, orbit.get_eq]
  rfl

/-- The original position maps of the two retained arcs meet only at their shared endpoints.

Ordinary stored positions are unique in the same duplicate-free orbit.
The complementary arc's final position repeats only the original base,
so the two alternatives retain precisely the cut and base occurrences.
-/
theorem arc_positions_meeting (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (first : Fin (cut.val + 1)) (last : Fin (orbit.labels.length - cut.val + 1))
    (same : orbit.get ⟨first.val, Nat.lt_of_lt_of_le first.isLt (Nat.succ_le_of_lt cut.isLt)⟩ =
      arcPosition positive orbit orbit.labels.length rfl ⟨cut.val + last.val, by omega0⟩) :
    (first.val = cut.val ∧ last.val = 0) ∨
      (first.val = 0 ∧ last.val = orbit.labels.length - cut.val) := by
  let originalLast : Fin (orbit.labels.length + 1) := ⟨cut.val + last.val, by omega0⟩
  change orbit.get ⟨first.val, Nat.lt_of_lt_of_le first.isLt (Nat.succ_le_of_lt cut.isLt)⟩ =
    arcPosition positive orbit orbit.labels.length rfl originalLast at same
  by_cases before : originalLast.val < orbit.labels.length
  · rewrite [arcPosition_before positive orbit originalLast before] at same
    have positions := Nodup.getElem_index_injective orbit.labels_nodup
      (Nat.lt_of_lt_of_le first.isLt (Nat.succ_le_of_lt cut.isLt)) before same
    change first.val = cut.val + last.val at positions
    have bound := first.isLt
    exact .inl ⟨by omega0, by omega0⟩
  · have lastValue : originalLast.val = orbit.labels.length := by
      have bound := originalLast.isLt
      omega0
    have final : originalLast = Fin.last orbit.labels.length := Fin.ext lastValue
    rewrite [final, arcPosition_last] at same
    have positions := Nodup.getElem_index_injective orbit.labels_nodup
      (Nat.lt_of_lt_of_le first.isLt (Nat.succ_le_of_lt cut.isLt)) orbit.labels_positive
      (same.trans orbit.first.symm)
    change cut.val + last.val = orbit.labels.length at lastValue
    exact .inr ⟨positions, by omega0⟩

/-- Every original parent position occurs in one of the two retained complementary arc maps.

The complete stored successor orbit supplies an original bounded
occurrence. Its position lies at or before the cut, or retains its exact
offset after the cut in the same closed spine.
-/
theorem arc_positions_cover (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (original : Fin count) :
    (∃ index : Fin (cut.val + 1),
      orbit.get ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.succ_le_of_lt cut.isLt)⟩ = original) ∨
      (∃ index : Fin (orbit.labels.length - cut.val + 1),
        arcPosition positive orbit orbit.labels.length rfl ⟨cut.val + index.val, by omega0⟩ = original) := by
  have member := orbit.contains_of_singleCycle (Successor.bijection_isSingleCycle positive) original
  have tableMember : original ∈ List.ofFn (fun index : Fin orbit.labels.length => orbit.get index) :=
    Eq.mpr (congrArg (fun labels : List (Fin count) => original ∈ labels)
      (OfFn.Basic.ofFn_getElem orbit.labels)) member
  obtain ⟨position, same⟩ := OfFn.Basic.mem_ofFn.mp tableMember
  by_cases before : position.val ≤ cut.val
  · exact .inl ⟨⟨position.val, Nat.lt_succ_of_le before⟩, same⟩
  · let index : Fin (orbit.labels.length - cut.val + 1) := ⟨position.val - cut.val, by omega0⟩
    have inSpine : cut.val + index.val < orbit.labels.length := by
      have bound := position.isLt
      dsimp only [index]
      omega0
    refine .inr ⟨index, ?_⟩
    exact (arcPosition_before positive orbit _ inSpine).trans
      ((congrArg orbit.get (Fin.ext (by dsimp only [index]; omega0))).trans same)

/-- A positive stored position different from an edge's two ordinary positions avoids both original endpoints.

Duplicate-free original orbit readings exclude the source and ordinary
successor positions. If the edge closes the stored orbit, its target is
the original zero position, which the positive position also excludes.
-/
theorem position_away_from_edge (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base)
    (source tip : Fin orbit.labels.length) (tipPositive : 0 < tip.val)
    (notSource : tip.val ≠ source.val) (notNext : tip.val ≠ source.val + 1) :
    orbit.get tip ≠ orbit.get source ∧
      orbit.get tip ≠ Successor.cyclicSuccessor positive (orbit.get source) := by
  constructor
  · intro same
    exact notSource (Nodup.getElem_index_injective orbit.labels_nodup tip.isLt source.isLt same)
  · intro same
    have positions := Nodup.getElem_index_injective orbit.labels_nodup tip.isLt
      (Successor.cyclicSuccessor orbit.labels_positive source).isLt
      (same.trans (orbit.successor source))
    unfold Successor.cyclicSuccessor at positions
    split at positions
    · exact notNext positions
    · exact Nat.ne_of_gt tipPositive positions

/-- A positive stored orbit position retains its original predecessor reading.

The preceding stored position has the supplied position as its ordinary
successor. Cancelling the original cyclic successor preserves both
original labels and their retained finite bounds.
-/
private theorem get_predecessor (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base) (index : Fin orbit.labels.length)
    (indexPositive : 0 < index.val) :
    Predecessor.cyclicPredecessor positive (orbit.get index) =
      orbit.get ⟨index.val - 1, by omega0⟩ := by
  let previous : Fin orbit.labels.length := ⟨index.val - 1, by omega0⟩
  have next : Successor.cyclicSuccessor orbit.labels_positive previous = index := by
    unfold Successor.cyclicSuccessor
    have below : previous.val + 1 < orbit.labels.length := by
      have bound := index.isLt
      dsimp only [previous]
      omega0
    rewrite [dite_eq_left below]
    apply Fin.ext
    change index.val - 1 + 1 = index.val
    omega0
  have adjacent := orbit.successor previous
  rewrite [next] at adjacent
  have original := congrArg (Predecessor.cyclicPredecessor positive) adjacent
  change Predecessor.cyclicPredecessor positive (Successor.cyclicSuccessor positive (orbit.get previous)) =
    Predecessor.cyclicPredecessor positive (orbit.get index) at original
  rewrite [Successor.predecessor_successor] at original
  exact original.symm

/-- An interior first-arc tip keeps both original neighboring labels.

Strict separation from the two closing endpoints makes the child
predecessor and successor ordinary stored positions. Their readings
therefore agree with the original neighbors of the same retained tip.
-/
theorem arcTo_neighbors (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (tip : Fin (cut.val + 1)) (tipPositive : 0 < tip.val) (tipBefore : tip.val < cut.val) :
    arcTo positive values orbit cut (Predecessor.cyclicPredecessor (Nat.zero_lt_succ cut.val) tip) =
        values (Predecessor.cyclicPredecessor positive
          (orbit.get ⟨tip.val, Nat.lt_of_lt_of_le tip.isLt (Nat.succ_le_of_lt cut.isLt)⟩)) ∧
      arcTo positive values orbit cut (Successor.cyclicSuccessor (Nat.zero_lt_succ cut.val) tip) =
        values (Successor.cyclicSuccessor positive
          (orbit.get ⟨tip.val, Nat.lt_of_lt_of_le tip.isLt (Nat.succ_le_of_lt cut.isLt)⟩)) := by
  constructor
  · rewrite [Predecessor.cyclicPredecessor_of_ne_zero _ tip (Nat.ne_of_gt tipPositive), arcTo_apply]
    exact congrArg values (get_predecessor positive orbit
      ⟨tip.val, Nat.lt_of_lt_of_le tip.isLt (Nat.succ_le_of_lt cut.isLt)⟩ tipPositive).symm
  · have next : Successor.cyclicSuccessor (Nat.zero_lt_succ cut.val) tip =
        (⟨tip.val, tipBefore⟩ : Fin cut.val).succ := by
      unfold Successor.cyclicSuccessor
      have below : tip.val + 1 < cut.val + 1 := Nat.succ_lt_succ tipBefore
      rewrite [dite_eq_left below]
      rfl
    exact (congrArg (fun index => arcTo positive values orbit cut index) next).trans
      (arcTo_succ positive values orbit cut ⟨tip.val, tipBefore⟩)

/-- An interior complementary-arc tip keeps both original neighboring labels.

The same original closed-spine position identifies the tip. Its two
child neighbors retain the original predecessor and successor readings,
including a successor at the original orbit's final return.
-/
theorem arcFrom_neighbors (positive : 0 < count) (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (tip : Fin (orbit.labels.length - cut.val + 1))
    (tipPositive : 0 < tip.val) (tipBefore : tip.val < orbit.labels.length - cut.val) :
    arcFrom positive values orbit cut
        (Predecessor.cyclicPredecessor (Nat.zero_lt_succ (orbit.labels.length - cut.val)) tip) =
      values (Predecessor.cyclicPredecessor positive
        (arcPosition positive orbit orbit.labels.length rfl ⟨cut.val + tip.val, by omega0⟩)) ∧
      arcFrom positive values orbit cut
          (Successor.cyclicSuccessor (Nat.zero_lt_succ (orbit.labels.length - cut.val)) tip) =
        values (Successor.cyclicSuccessor positive
          (arcPosition positive orbit orbit.labels.length rfl ⟨cut.val + tip.val, by omega0⟩)) := by
  have currentBefore : cut.val + tip.val < orbit.labels.length := by omega0
  have currentPositive : 0 < cut.val + tip.val := by omega0
  constructor
  · rewrite [Predecessor.cyclicPredecessor_of_ne_zero _ tip (Nat.ne_of_gt tipPositive), arcFrom_apply]
    have previousBefore : cut.val + (tip.val - 1) < orbit.labels.length := by omega0
    rewrite [arcPosition_before positive orbit _ previousBefore,
      arcPosition_before positive orbit _ currentBefore]
    have previous := get_predecessor positive orbit ⟨cut.val + tip.val, currentBefore⟩ currentPositive
    apply congrArg values
    exact (congrArg orbit.get (Fin.ext (by
      change cut.val + (tip.val - 1) = cut.val + tip.val - 1
      omega0))).trans previous.symm
  · have next : Successor.cyclicSuccessor (Nat.zero_lt_succ (orbit.labels.length - cut.val)) tip =
        (⟨tip.val, tipBefore⟩ : Fin (orbit.labels.length - cut.val)).succ := by
      unfold Successor.cyclicSuccessor
      have below : tip.val + 1 < orbit.labels.length - cut.val + 1 := Nat.succ_lt_succ tipBefore
      rewrite [dite_eq_left below]
      rfl
    rewrite [arcPosition_before positive orbit _ currentBefore]
    exact (congrArg (fun index => arcFrom positive values orbit cut index) next).trans
      (arcFrom_succ positive values orbit cut ⟨tip.val, tipBefore⟩)

/-- Nonadjacent original endpoints give two triangle-sized arcs smaller than the original cycle.

The original stored cut cannot be the base, its next occurrence or the
last occurrence before returning. The same complete successor orbit has
the original carrier length, so these exclusions give both strict count
decreases without constructing or searching either arc again.
-/
theorem arc_counts (positive : 0 < count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (distinct : orbit.get cut ≠ base)
    (notNext : orbit.get cut ≠ Successor.cyclicSuccessor positive base)
    (notPrevious : orbit.get cut ≠ Predecessor.cyclicPredecessor positive base) :
    3 ≤ cut.val + 1 ∧ 3 ≤ orbit.labels.length - cut.val + 1 ∧
      cut.val + 1 < count ∧ orbit.labels.length - cut.val + 1 < count := by
  have length := orbit.length_eq_of_singleCycle (Successor.bijection_isSingleCycle positive)
  have notZero : cut.val ≠ 0 := by
    intro zero
    apply distinct
    rewrite [orbit.get_eq, zero]
    rfl
  have notOne : cut.val ≠ 1 := by
    intro one
    apply notNext
    rewrite [orbit.get_eq, one]
    rfl
  have notLast : cut.val + 1 ≠ orbit.labels.length := by
    intro last
    have notBelow : ¬cut.val + 1 < orbit.labels.length := by omega0
    have wraps : Successor.cyclicSuccessor orbit.labels_positive cut = ⟨0, orbit.labels_positive⟩ := by
      unfold Successor.cyclicSuccessor
      rewrite [dite_eq_right notBelow]
      rfl
    have next : Successor.cyclicSuccessor positive (orbit.get cut) = base :=
      (orbit.successor cut).trans ((congrArg orbit.get wraps).trans orbit.first)
    have original := congrArg (Predecessor.cyclicPredecessor positive) next
    rewrite [Successor.predecessor_successor] at original
    exact notPrevious original
  have cutBound := cut.isLt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega0

end Purelib.Topology.Polygon.Stokes.VertexWord
