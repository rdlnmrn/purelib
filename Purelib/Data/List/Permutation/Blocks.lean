module

import Purelib.Data.List.Permutation
import Purelib.Data.List.Append

/-! Complete ordered block moves preserve every retained occurrence,
including repeated payloads and empty original finite loops. -/

public section

namespace Purelib.Data.List.Permutation

universe u v w

variable {Alpha : Type u} {Beta : Type v}

/-- Pointwise permutations of the actual retained blocks preserve their ordered flat-map multiplicities. -/
theorem flatMap_congr (left right : Alpha → List Beta) : ∀ entries : List Alpha,
    (∀ entry ∈ entries, List.Perm (left entry) (right entry)) →
      List.Perm (entries.flatMap left) (entries.flatMap right)
  | [], _ => .nil
  | head :: tail, same => by
      have headPerm := same head List.mem_cons_self
      have tailPerm := flatMap_congr left right tail
        (fun entry member => same entry (List.mem_cons_of_mem head member))
      have appendRight : ∀ {first last : List Beta}, List.Perm first last → ∀ suffix : List Beta,
          List.Perm (first ++ suffix) (last ++ suffix) := by
        intro first last ordering
        induction ordering with
        | nil => intro suffix; exact refl suffix
        | cons entry ordering previous => intro suffix; exact .cons entry (previous suffix)
        | swap first second rest => intro suffix; exact .swap first second _
        | trans first second previousFirst previousSecond =>
            intro suffix
            exact (previousFirst suffix).trans (previousSecond suffix)
      exact (appendRight headPerm (tail.flatMap left)).trans (append_left (right head) tailPerm)

/-- Concatenated maps and flat-maps reorder to their original interleaved blocks.

Only complete retained blocks cross each other. Structural induction on
its displayed source spine preserves every original occurrence.
-/
theorem map_append_flatMap (entries : List Alpha) (head : Alpha → Beta) (tail : Alpha → List Beta) :
    List.Perm (entries.map head ++ entries.flatMap tail)
      (entries.flatMap fun entry => head entry :: tail entry) := by
  induction entries with
  | nil => exact .nil
  | cons entry remaining previous =>
      change List.Perm (head entry :: (remaining.map head ++ (tail entry ++ remaining.flatMap tail)))
        (head entry :: (tail entry ++ remaining.flatMap fun entry => head entry :: tail entry))
      have blocks := append_swap (remaining.map head) (tail entry) (remaining.flatMap tail)
      have aligned : List.Perm
          (remaining.map head ++ (tail entry ++ remaining.flatMap tail))
          (tail entry ++ (remaining.map head ++ remaining.flatMap tail)) := by
        rw [← Append.append_assoc, ← Append.append_assoc]
        exact blocks
      exact .cons (head entry) (aligned.trans (append_left (tail entry) previous))

/-- Exchanging the two displayed finite loops preserves every original output occurrence.

The output need not be injective and either loop may be empty or contain
repetitions. Complete block swaps prove the claim without a membership or
cardinality replacement.
-/
theorem flatMap_comm {Other : Type w} (left : List Alpha) (right : List Beta)
    (reading : Alpha → Beta → Other) :
    List.Perm (left.flatMap fun first => right.map (reading first))
      (right.flatMap fun last => left.map (fun first => reading first last)) := by
  induction left with
  | nil =>
      have empty : right.flatMap (fun _ => ([] : List Other)) = [] := by
        induction right with
        | nil => rfl
        | cons head tail previous => exact previous
      exact Eq.mpr (congrArg (List.Perm ([] : List Other)) empty) .nil
  | cons first remaining previous =>
      exact (append_left (right.map (reading first)) previous).trans
        (map_append_flatMap right (reading first) (fun last => remaining.map (fun first => reading first last)))

end Purelib.Data.List.Permutation

end
