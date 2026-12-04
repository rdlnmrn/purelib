module

public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Integration.Partition.Interval.Chain
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.List.Reverse
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Opposite readings of two independently supplied interval schedules -/

namespace Purelib.Integration.Partition.Interval.Chain

open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- The signed backward reading is the opposite of the forward reading at its original finish tags. -/
private theorem tagged_reverse_finish (backwards : List Interval) (read : Rational → Rational) :
    ((backwards.reverse.map (fun cell => (⟨cell.finish, cell.start⟩ : Interval))).map
      (fun cell => cell.signedLength * read cell.finish)).sum = -taggedReading backwards read := by
  rw [Map.map_map]
  let original (cell : Interval) := cell.signedLength * read cell.start
  let flipped (cell : Interval) := (cell.start - cell.finish) * read cell.start
  change (backwards.reverse.map flipped).sum = -(backwards.map original).sum
  rw [← Rat.Linear.sum_permutation flipped (Permutation.reverse backwards)]
  have pointwise : (backwards.map flipped).sum = (backwards.map (fun cell => original cell * -1)).sum :=
    Rat.Linear.sum_congr flipped _ backwards (fun cell _ => by
      dsimp only [flipped, original, signedLength]
      ring1)
  rw [pointwise, Rat.Linear.sum_mul_right]
  ring1

/-- An ordered mapped backward chain cancels the independently tagged original forward chain up to their tag errors.

The two schedules retain all original intervals, including coincident
endpoints. The backward tags become the finish tags of its forward
reversal. The first width pays that retagging and both widths pay the
overlap comparison with the independently prepared forward schedule.
-/
public theorem taggedReading_add_reversed_le {span : Interval} {backwards forwards : List Interval}
    (descending : Chain span.finish span.start backwards) (ascending : Chain span.start span.finish forwards)
    (ordered : span.start ≤ span.finish)
    (backInside : ∀ cell ∈ backwards,
      span.start ≤ cell.finish ∧ cell.finish ≤ cell.start ∧ cell.start ≤ span.finish)
    (forwardInside : ∀ cell ∈ forwards,
      span.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ span.finish)
    (read : Rational → Rational) (slope backWidth forwardWidth : Rational) (slopeNonnegative : 0 ≤ slope)
    (backSmall : ∀ cell ∈ backwards, cell.start - cell.finish ≤ backWidth)
    (forwardSmall : ∀ cell ∈ forwards, cell.signedLength ≤ forwardWidth)
    (variation : ∀ first last,
      span.start ≤ first → first ≤ span.finish → span.start ≤ last → last ≤ span.finish →
      Fraction.abs (read first - read last) ≤ slope * Fraction.abs (first - last)) :
    Fraction.abs (taggedReading backwards read + taggedReading forwards read) ≤
      span.signedLength * (slope * backWidth + slope * (backWidth + forwardWidth)) := by
  let flipped (cell : Interval) : Interval := ⟨cell.finish, cell.start⟩
  let paired := backwards.reverse.map flipped
  let start := taggedReading paired read
  let finish := (paired.map fun cell => cell.signedLength * read cell.finish).sum
  have pairChain : Chain span.start span.finish paired := descending.reverse
  have native (cell : Interval) (member : cell ∈ paired) :
      ∃ old ∈ backwards, flipped old = cell := by
    obtain ⟨old, occurs, same⟩ := Map.mem_map.mp member
    exact ⟨old, (Reverse.mem_reverse backwards).mp occurs, same⟩
  have inside (cell : Interval) (member : cell ∈ paired) :
      span.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ span.finish := by
    obtain ⟨old, occurs, same⟩ := native cell member
    rw [← same]
    exact backInside old occurs
  have small (cell : Interval) (member : cell ∈ paired) : cell.signedLength ≤ backWidth := by
    obtain ⟨old, occurs, same⟩ := native cell member
    rw [← same]
    exact backSmall old occurs
  have retag : Fraction.abs (start - finish) ≤ span.signedLength * (slope * backWidth) :=
    pairChain.weightedReading_sub_le (fun cell member => (inside cell member).2.1)
      (fun cell => read cell.start) (fun cell => read cell.finish) (fun cell member => by
        have bounds := inside cell member
        have actual := variation cell.start cell.finish bounds.1 (bounds.2.1.trans bounds.2.2)
          (bounds.1.trans bounds.2.1) bounds.2.2
        rw [Bounds.Abs.abs_sub_comm_direct cell.start cell.finish,
          Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct bounds.2.1)] at actual
        exact actual.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (small cell member) slopeNonnegative))
  have overlapBound :
      Fraction.abs (start - taggedReading forwards read) ≤ span.signedLength * (slope * (backWidth + forwardWidth)) :=
    pairChain.taggedReading_sub_le ascending ordered inside forwardInside read
      (fun first firstMem last lastMem overlaps => by
        have firstInside := inside first firstMem
        have lastInside := forwardInside last lastMem
        have tags := variation first.start last.start firstInside.1 (firstInside.2.1.trans firstInside.2.2)
          lastInside.1 (lastInside.2.1.trans lastInside.2.2)
        have distance := abs_sub_start_le firstInside.2.1 lastInside.2.1 overlaps
        exact tags.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (distance.trans (Arithmetic.add_le_add_direct (small first firstMem) (forwardSmall last lastMem)))
          slopeNonnegative))
  have split : taggedReading backwards read + taggedReading forwards read =
      (start - finish) + (taggedReading forwards read - start) := by
    have original : finish = -taggedReading backwards read := tagged_reverse_finish backwards read
    rw [original]
    ring1
  have forwardBound : Fraction.abs (taggedReading forwards read - start) ≤
      span.signedLength * (slope * (backWidth + forwardWidth)) :=
    (Bounds.Abs.abs_sub_comm_direct _ _).trans_le overlapBound
  rw [split]
  refine (Bounds.Abs.abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct retag forwardBound).trans_eq ?_)
  ring1

end Purelib.Integration.Partition.Interval.Chain
