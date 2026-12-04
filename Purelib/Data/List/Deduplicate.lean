module
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.List.Membership

import Purelib.Data.List.Nodup
import Purelib.Data.List.Reverse

/-!
# Ordered finite duplicate removal

The original recursion discards a head already present in its tail. The
lawful Boolean equality scan retains the same branch and the same ordered
last occurrences, with direct occurrence and length certificates.
-/
namespace Purelib.Data.List.Deduplicate

open Purelib.Data.List

variable {Entry : Type} [DecidableEq Entry]

/-- Remove repeated entries while retaining their final occurrences.

The recursion discards a head already present in the remaining tail and otherwise
retains it. Executable equality determines membership, and the order of retained
final occurrences is preserved. -/
@[expose] public def deduplicateCandidates : List Entry → List Entry
  | [] => []
  | candidate :: remaining =>
      if candidate ∈ remaining then
        deduplicateCandidates remaining
      else
        candidate :: deduplicateCandidates remaining

/-- Duplicate removal preserves the original members.

Each retained tail occurrence transports by the recursive certificate. A duplicate
head already has its tail occurrence; a fresh head keeps its original constructor. -/
public theorem mem_deduplicateCandidates (candidate : Entry) :
    (values : List Entry) →
      candidate ∈ deduplicateCandidates values ↔ candidate ∈ values
  | [] => by
      constructor
      · intro impossible; nomatch impossible
      · intro impossible; nomatch impossible
  | value :: remaining => by
      rw [deduplicateCandidates]
      split
      · rename_i duplicate
        constructor
        · intro retained
          exact List.Mem.tail value ((mem_deduplicateCandidates candidate remaining).mp retained)
        · intro source
          cases source with
          | head => exact (mem_deduplicateCandidates candidate remaining).mpr duplicate
          | tail _ retained => exact (mem_deduplicateCandidates candidate remaining).mpr retained
      · constructor
        · intro retained
          cases retained with
          | head => exact List.Mem.head remaining
          | tail _ retained =>
              exact List.Mem.tail value ((mem_deduplicateCandidates candidate remaining).mp retained)
        · intro source
          cases source with
          | head => exact List.Mem.head _
          | tail _ retained =>
              exact List.Mem.tail value ((mem_deduplicateCandidates candidate remaining).mpr retained)

/-- Removing repeated entries never increases the list length. -/
public theorem deduplicateCandidates_length_le (values : List Entry) :
    (deduplicateCandidates values).length ≤ values.length := by
  induction values with
  | nil => exact Nat.le_refl 0
  | cons value remaining inductionHypothesis =>
      rw [deduplicateCandidates]
      split
      · exact Nat.le_succ_of_le inductionHypothesis
      · exact Nat.succ_le_succ inductionHypothesis

/-- The retained final-occurrence bank has no duplicate values.

Each discarded head already belongs to its original tail. A retained head
is absent from that tail, and the original membership readback therefore
keeps it distinct from every retained tail occurrence.
-/
public theorem deduplicateCandidates_nodup (values : List Entry) :
    (deduplicateCandidates values).Nodup := by
  induction values with
  | nil => exact .nil
  | cons value remaining retained =>
      dsimp only [deduplicateCandidates]
      split
      · exact retained
      · rename_i absent
        apply List.pairwise_cons.mpr
        constructor
        · intro entry member same
          have original := (mem_deduplicateCandidates entry remaining).mp member
          rewrite [← same] at original
          exact absent original
        · exact retained

/-- Remove repeats in the order of their first original occurrences.

Reverse the word before choosing final occurrences, then reverse the
retained word to restore the order of those original positions.
-/
@[expose] public def firstOccurrences (values : List Entry) : List Entry :=
  (deduplicateCandidates values.reverse).reverse

/-- First-occurrence deduplication retains every original member. -/
public theorem mem_firstOccurrences (entry : Entry) (values : List Entry) :
    entry ∈ firstOccurrences values ↔ entry ∈ values :=
  (Reverse.mem_reverse _).trans ((mem_deduplicateCandidates entry values.reverse).trans (Reverse.mem_reverse values))

/-- The retained first-occurrence word has no duplicate entries. -/
public theorem firstOccurrences_nodup (values : List Entry) : (firstOccurrences values).Nodup :=
  Nodup.reverse (deduplicateCandidates_nodup values.reverse)

end Purelib.Data.List.Deduplicate
