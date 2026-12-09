module

public import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.List.Maximum.Attainment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Filter

/-! # Attained minima of finite rational families -/

public section

namespace Purelib.Data.Rat.List.Minimum

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List

universe u

/-- A nonempty displayed list has an original occurrence of least rational weight.

The attained maximum of the negated weights selects the same original
payload. Direct rational negation reverses its complete comparison bound,
retaining membership without a second selection algorithm.
-/
theorem exists_minimizer {Alpha : Type u} (weight : Alpha → Fraction.Rational)
    (values : List Alpha) (nonempty : values ≠ []) :
    ∃ selected ∈ values, ∀ value ∈ values, weight selected ≤ weight value := by
  obtain ⟨selected, selectedMember, maximal⟩ :=
    Maximum.exists_maximizer (fun value => -weight value) values nonempty
  refine ⟨selected, selectedMember, ?_⟩
  intro value member
  exact (Arithmetic.neg_le_neg_iff_direct (weight value) (weight selected)).mp
    (maximal value member)

/-- A finite family is nonpositive everywhere or has a least positive original occurrence.

The Boolean positivity filter retains the original payloads and memberships.
An empty filter excludes every positive weight; a nonempty filter supplies
an attained minimum bounding every other positive original occurrence.
-/
theorem nonpositive_or_exists_positive_minimizer {Alpha : Type u}
    (weight : Alpha → Fraction.Rational) (values : List Alpha) :
    (∀ value ∈ values, weight value ≤ 0) ∨
      ∃ selected ∈ values, 0 < weight selected ∧
        ∀ value ∈ values, 0 < weight value → weight selected ≤ weight value := by
  let positives := values.filter fun value => decide (0 < weight value)
  have retained (value : Alpha) :
      value ∈ positives ↔ value ∈ values ∧ 0 < weight value := by
    constructor
    · intro member
      rcases Filter.mem_filter.mp member with ⟨originalMember, accepted⟩
      exact ⟨originalMember, of_decide_eq_true accepted⟩
    · rintro ⟨originalMember, positive⟩
      exact Filter.mem_filter.mpr ⟨originalMember, decide_eq_true positive⟩
  cases displayed : positives with
  | nil =>
      left
      intro value member
      apply Arithmetic.le_of_not_gt_direct
      intro positive
      have impossible := (retained value).mpr ⟨member, positive⟩
      rewrite [displayed] at impossible
      cases impossible
  | cons head tail =>
      right
      have nonempty : positives ≠ [] := by
        intro empty
        have impossible : head :: tail = [] := displayed.symm.trans empty
        cases impossible
      obtain ⟨selected, selectedMember, minimal⟩ := exists_minimizer weight positives nonempty
      have original := (retained selected).mp selectedMember
      refine ⟨selected, original.1, original.2, ?_⟩
      intro value member positive
      exact minimal value ((retained value).mpr ⟨member, positive⟩)

end Purelib.Data.Rat.List.Minimum
