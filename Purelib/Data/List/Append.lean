module
public import Batteries.Data.List.Basic
public import Purelib.Polynomial.Dense.Basic

namespace Purelib.Data.List.Append

/-- Tail-recursive append retains the same ordered entries as list append.

Transferring a head into the reversal accumulator preserves the pointwise
identity, with the original right list as the final suffix. -/
public theorem appendTR_eq_append {Item : Type u} (first second : List Item) :
    first.appendTR second = first ++ second := by
  have cancel (remaining accumulated : List Item) :
      List.reverseAux (List.reverseAux remaining accumulated) second =
        List.reverseAux accumulated (remaining ++ second) := by
    induction remaining generalizing accumulated with
    | nil => rfl
    | cons head tail ih => exact ih (head :: accumulated)
  exact cancel first []

/-- Regrouping three appended lists preserves the displayed entries.

Structural recursion on the first spine compares the same heads and transports
the equality of the remaining concatenations without changing their order. -/
public theorem append_assoc {Alpha : Type u} (first second third : List Alpha) :
    (first ++ second) ++ third = first ++ (second ++ third) := by
  induction first with
  | nil => rfl
  | cons head tail ih => exact congrArg (List.cons head) ih

/-- Appending two retained lists adds their displayed lengths.

Every entry of the original left spine contributes one successor to the
result's length; the unchanged right spine supplies the remaining length. -/
public theorem length_append {Alpha : Type u} (left right : List Alpha) :
    (left ++ right).length = left.length + right.length := by
  induction left with
  | nil => exact (Nat.zero_add right.length).symm
  | cons head tail ih =>
      change (tail ++ right).length + 1 = (tail.length + 1) + right.length
      rw [ih, Nat.succ_add]

/-- Appending an empty right list retains every original entry.

Structural recursion follows the original left spine. Each head is retained
unchanged, and scalar constructor congruence transports the empty-tail identity. -/
public theorem append_nil {Alpha : Type u} (entries : List Alpha) :
    entries ++ [] = entries := by
  induction entries with
  | nil => rfl
  | cons head tail ih => exact congrArg (List.cons head) ih

/-- A bounded position in the left list reads the same entry after concatenation.

Both bounds refer to the supplied original lists and the same natural coordinate.
Structural recursion removes matching head occurrences and retains the unchanged
right list throughout the readback. -/
public theorem getElem_append_left {Alpha : Type u} (left right : List Alpha)
    (index : Nat) (bound : index < left.length)
    (combinedBound : index < (left ++ right).length) :
    (left ++ right)[index]'combinedBound = left[index]'bound := by
  induction left generalizing index with
  | nil => cases bound
  | cons head tail retained =>
      cases index with
      | zero => rfl
      | succ index =>
          exact retained index (Nat.lt_of_succ_lt_succ bound)
            (Nat.lt_of_succ_lt_succ combinedBound)

/-- A right-list position reads the same entry at its concatenation offset.

The original left length supplies the offset, and the retained right bound
certifies the same displayed entry. Structural recursion removes exactly the
left prefix while keeping the right list and its coordinate unchanged. -/
public theorem getElem_append_right {Alpha : Type u} (left right : List Alpha)
    (index : Nat) (bound : index < right.length)
    (combinedBound : left.length + index < (left ++ right).length) :
    (left ++ right)[left.length + index]'combinedBound = right[index]'bound := by
  induction left with
  | nil => exact getElem_congr rfl (Nat.zero_add index) combinedBound
  | cons head tail retained =>
      have shift : (head :: tail).length + index = (tail.length + index) + 1 :=
        Nat.succ_add tail.length index
      have shiftedBound : (tail.length + index) + 1 < (tail ++ right).length + 1 :=
        shift ▸ combinedBound
      have tailBound : tail.length + index < (tail ++ right).length :=
        Nat.lt_of_succ_lt_succ shiftedBound
      exact (getElem_congr rfl shift combinedBound).trans (retained tailBound)

/-- Taking a list-concatenation prefix splits at the exact original first-list length. -/
public theorem take_append_direct {α : Type*} (first second : List α) (count : Nat) :
    (first ++ second).take count =
      first.take count ++ second.take (count - first.length) := by
  induction first generalizing count with
  | nil =>
      simp only [List.nil_append, List.take_nil, List.length_nil, Nat.sub_zero, -eq_self]
      rfl
  | cons entry remaining ih =>
      cases count with
      | zero =>
          simp only [List.take_zero, Nat.zero_sub, List.nil_append, -eq_self]
          rfl
      | succ count =>
          simpa only [List.cons_append, List.take_succ_cons, List.length_cons,
            Nat.succ_sub_succ_eq_sub, -eq_self, -iff_self] using
            congrArg (List.cons entry) (ih count)

/-- Taking the exact original prefix length from concatenation returns that prefix unchanged. -/
public theorem take_length_append {Alpha : Type u} (first second : List Alpha) :
    (first ++ second).take first.length = first := by
  induction first with
  | nil => rfl
  | cons head remaining induction => exact congrArg (List.cons head) induction

/-- Equal concatenations with the same retained suffix have exactly the same original prefix. -/
public theorem append_cancel_right {Alpha : Type u} (left right suffix : List Alpha)
    (same : left ++ suffix = right ++ suffix) : left = right := by
  have lengths := (length_append left suffix).symm.trans
    ((congrArg List.length same).trans (length_append right suffix))
  have aligned := Nat.add_right_cancel lengths
  have prefixes := congrArg (fun entries => entries.take left.length) same
  rewrite [take_length_append, aligned, take_length_append] at prefixes
  exact prefixes

/-- Dropping the exact original prefix length from concatenation returns its original suffix. -/
public theorem drop_length_append {Alpha : Type u} (first second : List Alpha) :
    (first ++ second).drop first.length = second := by
  induction first with
  | nil => rfl
  | cons head remaining induction => exact induction

/-- The head of concatenation comes from the first list when it is nonempty.

If the first list is empty, the second list supplies its original optional
head. Otherwise the first displayed occurrence is retained unchanged. -/
public theorem head?_append {Alpha : Type u} (first second : List Alpha) :
    (first ++ second).head? = first.head?.or second.head? := by
  cases first <;> rfl

/-- Appending a nonempty original list makes its last element the last of the concatenation.

The nonempty right spine supplies the final retained occurrence. Structural recursion removes only the original left
heads and leaves that right list unchanged. -/
public theorem getLast_append_nonempty
    {α : Type*} (left : List α) {right : List α} (nonempty : right ≠ []) :
    (left ++ right).getLast? = right.getLast? := by
  induction left with
  | nil => rfl
  | cons first remaining inductionHypothesis =>
      cases remaining with
      | nil =>
          cases right with
          | nil => exact (nonempty rfl).elim
          | cons head tail => rfl
      | cons second tail => exact inductionHypothesis

/-- Concatenating two original paired lists preserves every supplied pointwise relation in order. -/
public theorem forall₂_append {Alpha : Type u} {Beta : Type v} {relation : Alpha → Beta → Prop}
    {first third : List Alpha} {second fourth : List Beta}
    (left : List.Forall₂ relation first second) (right : List.Forall₂ relation third fourth) :
    List.Forall₂ relation (first ++ third) (second ++ fourth) := by
  induction left with
  | nil => exact right
  | cons head _ inductionHypothesis => exact .cons head inductionHypothesis

/-- Split a retained pointwise list relation at an actual appended right-hand prefix.

Both original source pieces and their exact concatenation are derived by
structural recursion on the supplied prefix. All decomposition is proof-only;
no source entry or pointwise relation is selected by choice.
-/
public theorem forall₂_split_right {Alpha : Type u} {Beta : Type v} {relation : Alpha → Beta → Prop}
    {source : List Alpha} (first second : List Beta)
    (paired : List.Forall₂ relation source (first ++ second)) :
    ∃ left right : List Alpha, source = left ++ right ∧
      List.Forall₂ relation left first ∧ List.Forall₂ relation right second := by
  induction first generalizing source with
  | nil => exact ⟨[], source, rfl, .nil, paired⟩
  | cons head remaining inherited =>
      cases source with
      | nil => cases paired
      | cons entry entries =>
          cases paired with
          | cons related tail =>
              obtain ⟨left, right, original, leftRelated, rightRelated⟩ := inherited tail
              exact ⟨entry :: left, right, congrArg (List.cons entry) original,
                .cons related leftRelated, rightRelated⟩

end Purelib.Data.List.Append

namespace Purelib.Data.List
open Purelib.Polynomial.Dense

/-- Prepend one retained coefficient list to another by structural recursion.

The empty prefix returns the existing list. A nonempty prefix retains its head
and recursively prepends its remaining entries, preserving order and the
original exact coefficient-polynomial carrier. -/
@[expose] public def prependConditions :
    List Polynomial.Dense.BoundaryFactorization.CoefficientPolynomial →
      List Polynomial.Dense.BoundaryFactorization.CoefficientPolynomial →
      List Polynomial.Dense.BoundaryFactorization.CoefficientPolynomial
  | [], existing => existing
  | condition :: remaining, existing =>
      condition :: Purelib.Data.List.prependConditions remaining existing

end Purelib.Data.List
