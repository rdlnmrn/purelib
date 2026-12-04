module

import Purelib.Data.List.Reverse
import Purelib.Data.List.Map

/-!
# Optional and defaulting finite list coordinates

A retained list and its natural coordinate determine an optional entry; a
supplied fallback also defines a defaulting readback. Concatenation, reversal and out-of-range certificates concern
those same
spines and indices, without introducing a decidable membership construction.
-/

namespace Purelib.Data.List

universe u v

/-- Reading a bounded retained prefix reads the same original list occurrence. -/
public theorem getElem_take {Alpha : Type u} (values : List Alpha) (count index : Nat)
    (prefixBound : index < (values.take count).length) (originalBound : index < values.length) :
    (values.take count)[index]'prefixBound = values[index]'originalBound := by
  induction values generalizing count index with
  | nil => exact False.elim (Nat.not_lt_zero index originalBound)
  | cons first remaining retained =>
      cases count with
      | zero => exact False.elim (Nat.not_lt_zero index prefixBound)
      | succ count =>
          cases index with
          | zero => rfl
          | succ index =>
              exact retained count index (Nat.lt_of_succ_lt_succ prefixBound)
                (Nat.lt_of_succ_lt_succ originalBound)

/-- Reading a bounded retained suffix reads the same original occurrence at its exact drop offset. -/
public theorem getElem_drop {Alpha : Type u} (values : List Alpha) (count index : Nat)
    (suffixBound : index < (values.drop count).length) (originalBound : count + index < values.length) :
    (values.drop count)[index]'suffixBound = values[count + index]'originalBound := by
  induction values generalizing count index with
  | nil => exact False.elim (Nat.not_lt_zero (count + index) originalBound)
  | cons first remaining retained =>
      cases count with
      | zero => exact getElem_congr rfl (Nat.zero_add index).symm suffixBound
      | succ count =>
          have shifted : (count + 1) + index = (count + index) + 1 := Nat.succ_add count index
          have shiftedBound : (count + index) + 1 < (first :: remaining).length := by
            rewrite [← shifted]
            exact originalBound
          have tailBound : count + index < remaining.length := Nat.lt_of_succ_lt_succ shiftedBound
          have originalRead : (first :: remaining)[(count + index) + 1]'shiftedBound =
              remaining[count + index]'tailBound := rfl
          have suffix_eq : (first :: remaining).drop (count + 1) = remaining.drop count := List.drop_succ_cons
          have tailSuffixBound : index < (remaining.drop count).length := by
            rewrite [← suffix_eq]
            exact suffixBound
          exact (getElem_congr suffix_eq rfl suffixBound).trans
            ((retained count index tailSuffixBound tailBound).trans
              (originalRead.symm.trans (getElem_congr rfl shifted.symm shiftedBound)))

/-- The final bounded coordinate of a nonempty original list reads its last entry with the original head fallback. -/
public theorem getElem_last_cons {Alpha : Type u} (head : Alpha) : ∀ tail : List Alpha,
    (head :: tail)[tail.length]'(Nat.lt_succ_self tail.length) = tail.getLastD head
  | [] => rfl
  | next :: remaining => by
      rewrite [List.getLastD_cons]
      exact getElem_last_cons next remaining

/-- Appending a nonempty retained suffix reads its actual final entry for every original fallback. -/
public theorem getLastD_append_cons {Alpha : Type u} (left : List Alpha) (head : Alpha)
    (tail : List Alpha) (fallback : Alpha) :
    (left ++ head :: tail).getLastD fallback = tail.getLastD head := by
  induction left generalizing fallback with
  | nil => exact List.getLastD_cons
  | cons first remaining retained =>
      change (first :: (remaining ++ head :: tail)).getLastD fallback = _
      rewrite [List.getLastD_cons]
      exact retained first

/-- A coordinate whose successor equals the original list length reads its last entry.

The retained bound excludes an empty list. The successor equality identifies
the actual final coordinate, independently of the supplied fallback. -/
public theorem getElem_eq_getLastD {Alpha : Type u} (values : List Alpha) (index : Nat)
    (bound : index < values.length) (last : index + 1 = values.length) (fallback : Alpha) :
    values[index]'bound = values.getLastD fallback := by
  cases values with
  | nil => exact False.elim (Nat.not_lt_zero index bound)
  | cons head tail =>
      have same : index = tail.length := Nat.succ.inj last
      cases same
      rewrite [List.getLastD_cons]
      exact getElem_last_cons head tail

/-- Enumerate the bounded positions of the original finite list in their original order. -/
@[expose] public def indices {Alpha : Type u} : (values : List Alpha) → List (Fin values.length)
  | [] => []
  | _ :: remaining => ⟨0, Nat.zero_lt_succ _⟩ :: (indices remaining).map Fin.succ

/-- Reading all original bounded positions recovers the same ordered finite list. -/
public theorem indices_get {Alpha : Type u} : ∀ values : List Alpha, (indices values).map values.get = values
  | [] => rfl
  | head :: remaining => by
      change head :: ((indices remaining).map Fin.succ).map (head :: remaining).get = head :: remaining
      rw [Map.map_map]
      change head :: (indices remaining).map remaining.get = head :: remaining
      rw [indices_get remaining]

set_option backward.match.sparseCases false in
/-- Read a retained finite list coordinate, using the supplied fallback beyond its length.

A zero index reads the current head, and a successor consumes the same original
tail. Empty lists return the original fallback for every index; no bound witness
or membership enumeration replaces the original list and natural coordinate. -/
@[expose] public def getD {Alpha : Type u} : List Alpha → Nat → Alpha → Alpha
  | [], _, fallback => fallback
  | head :: _, 0, _ => head
  | _ :: tail, index + 1, fallback => getD tail index fallback

/-- Mapping the original list and fallback maps its same defaulting coordinate. -/
public theorem getD_map {Alpha : Type u} {Beta : Type v} (function : Alpha → Beta) :
    ∀ (values : List Alpha) (index : Nat) (fallback : Alpha),
      getD (values.map function) index (function fallback) = function (getD values index fallback)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: remaining, index + 1, fallback => getD_map function remaining index fallback

/-- Reading concatenation at the left length reads the first original right entry.

The same fallback and natural coordinate are retained. Each original left head
consumes one successor index before the unchanged right list is reached. -/
private theorem getD_append_at_length {Alpha : Type u} (left right : List Alpha)
    (fallback : Alpha) :
    getD (left ++ right) left.length fallback = getD right 0 fallback := by
  induction left with
  | nil => rfl
  | cons head tail retained => exact retained

/-- The last coordinate of a reversed nonempty list contains its original head.

The original reversal puts that head after the reversed tail. Their retained
lengths identify the same last coordinate, with the supplied fallback unchanged. -/
public theorem reverse_getD_last {Alpha : Type u} (head : Alpha) (tail : List Alpha)
    (fallback : Alpha) : getD (head :: tail).reverse tail.length fallback = head := by
  rewrite [Reverse.reverse_cons, ← Reverse.length_reverse tail,
    getD_append_at_length]
  exact Eq.refl _

set_option backward.match.sparseCases false in
/-- A coordinate at or beyond the retained list length returns its supplied fallback.

Each successor index consumes the original head and weak bound together.
The empty list returns the same fallback, while a zero index cannot satisfy the
required bound for a nonempty list. -/
public theorem getD_eq_default_of_length_le {Alpha : Type u} :
    ∀ (values : List Alpha) (index : Nat) (fallback : Alpha),
      values.length ≤ index → getD values index fallback = fallback
  | [], _, _, _ => rfl
  | _ :: _, 0, _, impossible => by cases impossible
  | _ :: remaining, index + 1, fallback, bound =>
      getD_eq_default_of_length_le remaining index fallback
        (Nat.le_of_succ_le_succ bound)

/-- Every coordinate of repeated fallback entries reads that same fallback, including beyond the block. -/
public theorem getD_replicate {Alpha : Type u} (fallback : Alpha) :
    ∀ count index, getD (List.replicate count fallback) index fallback = fallback
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | count + 1, index + 1 => getD_replicate fallback count index

/-- Appending a repeated fallback block preserves every original defaulting coordinate. -/
public theorem getD_append_replicate {Alpha : Type u} (fallback : Alpha) (count : Nat) :
    ∀ (values : List Alpha) index,
      getD (values ++ List.replicate count fallback) index fallback = getD values index fallback
  | [], index => getD_replicate fallback count index
  | _ :: _, 0 => rfl
  | _ :: remaining, index + 1 => getD_append_replicate fallback count remaining index

/-- Equal-length original finite lists are determined by their same defaulting scalar readings. -/
public theorem eq_of_getD {Alpha : Type u} (fallback : Alpha) :
    ∀ (left right : List Alpha), left.length = right.length →
      (∀ index, getD left index fallback = getD right index fallback) → left = right
  | [], [], _, _ => rfl
  | [], _ :: _, size, _ => by cases size
  | _ :: _, [], size, _ => by cases size
  | first :: left, second :: right, size, readings => by
      have heads : first = second := readings 0
      have tails := eq_of_getD fallback left right (Nat.succ.inj size) (fun index => readings (index + 1))
      exact (congrArg (fun head => head :: left) heads).trans (congrArg (List.cons second) tails)

set_option backward.match.sparseCases false in
/-- Read a retained finite list coordinate, returning no entry beyond its length.

A zero coordinate reads the current head and a successor consumes its original
tail. The empty list returns none at every natural coordinate, without constructing
an index-bound proof or deciding membership of an independently copied list. -/
@[expose] public def getElem? {Alpha : Type u} : List Alpha → Nat → Option Alpha
  | [], _ => none
  | head :: _, 0 => some head
  | _ :: tail, index + 1 => getElem? tail index

set_option backward.match.sparseCases false in
/-- A successful optional coordinate reads an actual occurrence of its original list.

Structural recursion follows the retained coordinate and list spine together.
The zero case identifies the original head, and every successor retains the
same occurrence in the original tail. -/
public theorem mem_of_getElem? {Alpha : Type u} :
    ∀ (values : List Alpha) (index : Nat) (entry : Alpha),
      getElem? values index = some entry → entry ∈ values
  | [], _, _, impossible => by cases impossible
  | head :: tail, 0, entry, same => by
      have retained : head = entry := Option.some.inj same
      cases retained
      exact List.Mem.head tail
  | head :: tail, index + 1, entry, same =>
      List.Mem.tail head (mem_of_getElem? tail index entry same)

/-- A successful optional coordinate is strictly below the original finite list length. -/
public theorem index_lt_length_of_getElem? {Alpha : Type u} :
    ∀ (values : List Alpha) (index : Nat) (entry : Alpha),
      getElem? values index = some entry → index < values.length
  | [], _, _, impossible => by cases impossible
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: tail, index + 1, entry, same =>
      Nat.succ_lt_succ (index_lt_length_of_getElem? tail index entry same)

/-- Reading a mapped finite list maps the retained optional coordinate.

The same natural index consumes each original head and tail. Out-of-range
coordinates remain absent, while a present entry applies the supplied function once. -/
public theorem getElem?_map {Alpha : Type u} {Beta : Type v}
    (function : Alpha → Beta) (values : List Alpha) (index : Nat) :
    getElem? (values.map function) index = (getElem? values index).map function := by
  induction values generalizing index with
  | nil => rfl
  | cons head tail retained =>
    cases index with
    | zero => rfl
    | succ index => exact retained index

/-- A bounded optional coordinate contains the exact original indexed entry.

The supplied strict length bound is retained explicitly. Structural recursion
consumes its successor bound along with the original list tail. -/
public theorem getElem?_eq_getElem {Alpha : Type u} (values : List Alpha)
    (index : Nat) (bound : index < values.length) :
    getElem? values index = some (values[index]'bound) := by
  induction values generalizing index with
  | nil => exact False.elim (Nat.not_lt_zero index bound)
  | cons head tail retained =>
    cases index with
    | zero => rfl
    | succ index => exact retained index (Nat.lt_of_succ_lt_succ bound)

/-- Transporting a bounded index along a list equality preserves its original entry.

The equality changes only the displayed list and its length certificate. The same
natural coordinate reads the original retained value after that transport. -/
public theorem at_cast {Alpha : Type u} {first last : List Alpha} (equal : first = last) (index : Fin first.length) :
    last[(Fin.cast (congrArg List.length equal) index).val]'
      (Fin.cast (congrArg List.length equal) index).isLt = first[index.val]'index.isLt := by
  cases equal
  rfl

end Purelib.Data.List
