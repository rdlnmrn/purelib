module

-- The pointwise prefix law reduces the original private `List.takeTR.go` worker.
import all Init.Data.List.Impl
import Init.Data.Array.Bootstrap

/-! Pointwise laws for finite list prefixes, suffixes, and their tail-recursive implementations. -/

namespace Purelib.Data.List.Prefix.Take

/-- Taking fewer entries of a finite list gives a prefix of a longer take.

The earlier count must not exceed the later count. Structural recursion supplies the
actual remaining suffix witnessing the prefix relation. -/
public theorem takePrefixTakeDirect
    {item : Type} :
    (values : List item) → (earlier later : Nat) → earlier ≤ later →
      (values.take earlier).IsPrefix (values.take later)
  | values, 0, later, _order => ⟨values.take later, rfl⟩
  | [], _earlier + 1, 0, order => nomatch order
  | [], _earlier + 1, _later + 1, _order => ⟨[], rfl⟩
  | _head :: _tail, _earlier + 1, 0, order => nomatch order
  | head :: tail, earlier + 1, later + 1, order => by
      rcases takePrefixTakeDirect tail earlier later
          (Nat.le_of_succ_le_succ order) with ⟨suffix, prefixProof⟩
      exact ⟨suffix, congrArg (head :: ·) prefixProof⟩

/-- The tail-recursive length counts the same original list spine as `List.length`.

Each step transfers one entry from the remaining spine into the natural accumulator. -/
public theorem lengthTR_eq_length {Item : Type u} (entries : List Item) :
    entries.lengthTR = entries.length := by
  have lengthAux (remaining : List Item) (count : Nat) :
      remaining.lengthTRAux count = remaining.length + count := by
    induction remaining generalizing count with
    | nil => exact (Nat.zero_add count).symm
    | cons _ tail ih => exact (ih (count + 1)).trans (Nat.succ_add tail.length count).symm
  exact lengthAux entries 0

/-- The tail-recursive take returns the same ordered prefix as `List.take`.

The array accumulator and remaining spine split the original input. On
exhaustion the worker can return that original list, and at a zero request it
can return the accumulated prefix. -/
public theorem takeTR_eq_take {Item : Type u} (entries : List Item) (count : Nat) :
    entries.takeTR count = entries.take count := by
  have takeAux (remaining : List Item) (count : Nat) (accumulated : Array Item)
      (split : entries = accumulated.toList ++ remaining) :
      List.takeTR.go entries remaining count accumulated = accumulated.toList ++ remaining.take count := by
    induction remaining generalizing count accumulated with
    | nil =>
        cases count <;> exact split
    | cons head tail ih =>
        cases count with
        | zero => exact (List.append_nil accumulated.toList).symm
        | succ count =>
            change List.takeTR.go entries tail count (accumulated.push head) =
              accumulated.toList ++ head :: tail.take count
            have push : (accumulated.push head).toList = accumulated.toList ++ [head] :=
              Array.toList_push
            have nextSplit : entries = (accumulated.push head).toList ++ tail := by
              rw [push, List.append_assoc]
              exact split
            exact (ih count (accumulated.push head) nextSplit).trans (by
              rw [push, List.append_assoc]
              rfl)
  exact takeAux entries count #[] rfl

/-- Increasing a take by one appends the original optional indexed entry.

Structural induction preserves the list's original indexed read and supplies
the equality for requests both within and beyond its length. -/
public theorem take_add_one {Alpha : Type u} (entries : List Alpha) (count : Nat) :
    entries.take (count + 1) = entries.take count ++ entries[count]?.toList := by
  induction entries generalizing count with
  | nil => cases count <;> rfl
  | cons entry remaining ih =>
      cases count with
      | zero => rfl
      | succ count => exact congrArg (entry :: ·) (ih count)

/-- Taking an initial segment retains the smaller of its request and original length.

Structural recursion follows the original take operation. The two natural
comparison branches keep the same displayed entries and exact request count. -/
public theorem length_take {Alpha : Type u} (entries : List Alpha) (count : Nat) :
    (entries.take count).length = min count entries.length := by
  induction count generalizing entries with
  | zero => rfl
  | succ count ih =>
      cases entries with
      | nil => rfl
      | cons entry remaining =>
          change (remaining.take count).length + 1 = min (count + 1) (remaining.length + 1)
          rw [ih]
          by_cases within : count ≤ remaining.length
          · simp only [-eq_self, -iff_self, Nat.min_def, ite_eq_left within,
              ite_eq_left (Nat.succ_le_succ within)]
            rfl
          · have beyond : ¬ count + 1 ≤ remaining.length + 1 :=
              fun ordered => within (Nat.le_of_succ_le_succ ordered)
            simp only [-eq_self, -iff_self, Nat.min_def, ite_eq_right within, ite_eq_right beyond]
            rfl

/-- Taking a finite prefix never exceeds the requested count.

Structural recursion follows the original take operation. Empty lists give
the zero bound; a retained head transports the tail's bound by successor. -/
public theorem length_take_le {Alpha : Type u} (entries : List Alpha) (count : Nat) :
    (entries.take count).length ≤ count := by
  induction count generalizing entries with
  | zero => exact Nat.le_refl 0
  | succ count ih =>
      cases entries with
      | nil => exact Nat.zero_le _
      | cons entry remaining => exact Nat.succ_le_succ (ih remaining)

/-- A take within the original list length retains exactly the requested length. -/
public theorem length_take_of_le {Alpha : Type u} {entries : List Alpha} {count : Nat}
    (within : count ≤ entries.length) : (entries.take count).length = count :=
  (length_take entries count).trans (ite_eq_left within)

/-- Dropping at least the original list length leaves no occurrences.

The proof removes one original head and one requested drop at each step;
its retained natural bound supplies the corresponding tail bound. -/
public theorem drop_eq_nil_of_le {Alpha : Type u} {entries : List Alpha} {count : Nat}
    (exhausted : entries.length ≤ count) : entries.drop count = [] := by
  induction entries generalizing count with
  | nil => cases count <;> rfl
  | cons entry remaining ih =>
      cases count with
      | zero => nomatch exhausted
      | succ count => exact ih (Nat.le_of_succ_le_succ exhausted)

/-- Split the actual original list at a retained bounded occurrence and keep its same prefix and suffix. -/
public theorem take_getElem_drop {Alpha : Type u} (entries : List Alpha) (index : Nat)
    (bound : index < entries.length) :
    entries.take index ++ entries[index]'bound :: entries.drop (index + 1) = entries := by
  induction entries generalizing index with
  | nil => exact False.elim (Nat.not_lt_zero index bound)
  | cons first remaining retained =>
      cases index with
      | zero => rfl
      | succ index => exact congrArg (List.cons first) (retained index (Nat.lt_of_succ_lt_succ bound))

/-- The retained suffix after a finite drop has the original length minus the requested count. -/
public theorem length_drop {Alpha : Type u} (entries : List Alpha) (count : Nat) :
    (entries.drop count).length = entries.length - count := by
  induction entries generalizing count with
  | nil => rewrite [List.drop_nil, List.length_nil, Nat.zero_sub]; rfl
  | cons first remaining retained =>
      cases count with
      | zero => rfl
      | succ count =>
          rewrite [List.drop_succ_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]
          exact retained count

end Purelib.Data.List.Prefix.Take
