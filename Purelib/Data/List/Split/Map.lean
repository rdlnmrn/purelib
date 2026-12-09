module

/-! Splitting a mapped finite word retains actual contiguous segments of
the original source spine. The target concatenation determines the cuts;
no injectivity of the reading function or replacement source entries are
needed, including empty segments and repeated readings.
-/

public section

namespace Purelib.Data.List.Split

universe u v

variable {Alpha : Type u} {Beta : Type v}

/-- A concatenation in a mapped word lifts to two contiguous segments of its same original source word.

Structural recursion follows the displayed first target segment. The
returned source prefix and suffix retain their exact concatenation and
their separate mapped readbacks, even when the reading is not injective.
-/
theorem map_append (reading : Alpha → Beta) :
    ∀ (source : List Alpha) {first last : List Beta}, source.map reading = first ++ last →
      ∃ left right, source = left ++ right ∧ left.map reading = first ∧ right.map reading = last
  | source, [], _, equal => ⟨[], source, rfl, rfl, equal⟩
  | [], _ :: _, _, equal => by cases equal
  | head :: remaining, target :: targetTail, _, equal => by
      obtain ⟨same, rest⟩ := List.cons.inj equal
      obtain ⟨left, right, split, firstReadback, lastReadback⟩ := map_append reading remaining rest
      exact ⟨head :: left, right, congrArg (List.cons head) split,
        (congrArg (List.cons (reading head)) firstReadback).trans
          (congrArg (fun value => value :: targetTail) same), lastReadback⟩

/-- An ordered partition of a mapped word lifts to an ordered partition of the same original source word.

Every target segment has its actual contiguous source segment. Flattening
those retained source segments recovers the original word, and mapping
their separate readings recovers the complete displayed target partition.
-/
theorem map_flatten (reading : Alpha → Beta) (source : List Alpha) (parts : List (List Beta))
    (equal : source.map reading = parts.flatten) :
    ∃ segments : List (List Alpha), source = segments.flatten ∧
      segments.map (fun segment => segment.map reading) = parts := by
  induction parts generalizing source with
  | nil =>
      cases source with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons head remaining => cases equal
  | cons first remaining ih =>
      obtain ⟨left, right, split, firstReadback, lastReadback⟩ := map_append reading source equal
      obtain ⟨segments, retained, readbacks⟩ := ih right lastReadback
      exact ⟨left :: segments, split.trans (congrArg (List.append left) retained),
        (congrArg (List.cons (left.map reading)) readbacks).trans
          (congrArg (fun part => part :: remaining) firstReadback)⟩

end Purelib.Data.List.Split
