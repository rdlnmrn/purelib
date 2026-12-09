module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Interval.Basic
import Purelib.Measure.Weighted.Basic
import Purelib.Measure.Classified.Basic
public import Purelib.Measure.Classified.Split
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Mathlib.Order.Basic

section
@[expose] public section

/-!
# Threshold events from finite rational enclosures

Pointwise rational enclosures can decide some threshold comparisons and leave
the rest explicitly unresolved.  The resulting lower and upper probability
sums contain the exact threshold probability of every rational observable
admitted by the displayed enclosures.  Refining the enclosures narrows the
probability bound.
-/

namespace Purelib.Measure

section
open Purelib
open Purelib.Data.Rat
/-- Classify an interval as wholly at or above the threshold, strictly below it, or unresolved. -/
def thresholdStatus (range : Data.Rat.Interval) (threshold : Fraction.Rational) : Status :=
  if threshold ≤ range.lower then .inside
  else if range.upper < threshold then .outside
  else .unresolved

/-- Narrowing an original interval preserves or refines its status at the same retained threshold. -/
theorem thresholdStatus_refines {inner outer : Data.Rat.Interval}
    {threshold : Fraction.Rational} (refines : Interval.Refines inner outer) :
    (Measure.thresholdStatus inner threshold).Refines
      (Measure.thresholdStatus outer threshold) := by
  by_cases outerInside : threshold ≤ outer.lower
  · have innerInside : threshold ≤ inner.lower :=
      outerInside.trans refines.lower
    unfold Measure.thresholdStatus
    rewrite [ite_eq_left outerInside, ite_eq_left innerInside]
    rfl
  · by_cases outerOutside : outer.upper < threshold
    · have innerOutside : inner.upper < threshold :=
        refines.upper.trans_lt outerOutside
      have innerNotInside : ¬threshold ≤ inner.lower := by
        intro selected
        exact innerOutside.2 (selected.trans inner.valid)
      unfold Measure.thresholdStatus
      rewrite [ite_eq_right outerInside, ite_eq_left outerOutside,
        ite_eq_right innerNotInside, ite_eq_left innerOutside]
      rfl
    · unfold Measure.thresholdStatus
      rewrite [ite_eq_right outerInside, ite_eq_right outerOutside]
      trivial

/-- Require the exact interval to lie wholly at or above the threshold or strictly below it. -/
def ThresholdResolved (range : Data.Rat.Interval) (threshold : Fraction.Rational) : Prop :=
  threshold ≤ range.lower ∨ range.upper < threshold

/-- An interval narrower than a retained reading's threshold margin resolves the threshold.

The endpoints may equal the reading. A strict width bound also handles a reading
exactly one margin below the threshold, whose upper endpoint must be strictly below it. -/
theorem ThresholdResolved.of_margin {range : Data.Rat.Interval} {threshold value margin : Fraction.Rational}
    (inside : range.Contains value) (small : range.width < margin)
    (separated : threshold + margin ≤ value ∨ value + margin ≤ threshold) :
    ThresholdResolved range threshold := by
  have upper : range.upper = range.lower + range.width := by unfold Interval.width; ring1
  rcases separated with above | below
  · apply Or.inl
    have order := (Fraction.Order.Arithmetic.add_lt_add_left_direct small threshold).le.trans (above.trans inside.2)
    exact Fraction.Order.Arithmetic.le_of_add_le_add_right_direct (upper ▸ order)
  · apply Or.inr
    calc
      range.upper = range.lower + range.width := upper
      _ ≤ value + range.width := Fraction.Order.Arithmetic.add_le_add_right_direct inside.1 _
      _ < value + margin := Fraction.Order.Arithmetic.add_lt_add_left_direct small value
      _ ≤ threshold := below

/-- Resolving every original atom's range at the threshold makes the exact classified frontier's unresolved weight zero.
-/
public theorem unresolvedWeight_thresholdFrontier_eq_zero
    {α : Type} (ranges : α → Data.Rat.Interval) (threshold : Fraction.Rational) :
    ∀ atoms : List (Weighted α),
      (∀ atom, atom ∈ atoms →
        Measure.ThresholdResolved (ranges atom.item) threshold) →
      unresolvedWeight (atoms.map fun atom =>
        ⟨atom, Measure.thresholdStatus (ranges atom.item) threshold⟩) = 0
  | [], _ => rfl
  | atom :: remaining, resolved => by
      have head := resolved atom List.mem_cons_self
      have tail : ∀ candidate, candidate ∈ remaining →
          Measure.ThresholdResolved (ranges candidate.item) threshold :=
        fun candidate member =>
          resolved candidate (List.mem_cons_of_mem atom member)
      simp only [-eq_self, -iff_self, List.map_cons, unresolvedWeight]
      rw [unresolvedWeight_thresholdFrontier_eq_zero
        ranges threshold remaining tail]
      rcases head with definitelyInside | definitelyOutside
      · unfold Measure.thresholdStatus
        rewrite [ite_eq_left definitelyInside]
        change (0 : Fraction.Rational) + 0 = 0
        exact zero_add 0
      · have notInside : ¬threshold ≤ (ranges atom.item).lower := by
          intro selected
          exact definitelyOutside.2
            (selected.trans (ranges atom.item).valid)
        unfold Measure.thresholdStatus
        rewrite [ite_eq_right notInside, ite_eq_left definitelyOutside]
        change (0 : Fraction.Rational) + 0 = 0
        exact zero_add 0

end

end Purelib.Measure

end
