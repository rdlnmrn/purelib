module

public import Purelib.Measure.Weighted.Event
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Locating an actual positive-weight occurrence in a positive-probability event. -/

public section

namespace Purelib.Measure

open Purelib.Data.Rat.Fraction

/-- Scan the displayed atoms to find a strictly positive occurrence selected by the event. -/
def positiveOccurrence {α : Type} (event : α → Bool) :
    (xs : List (Weighted α)) → 0 < eventWeight xs event →
      {a : Weighted α // a ∈ xs ∧ event a.item = true ∧ 0 < a.weight}
  | [], positive => (lt_irrefl _ positive).elim
  | a :: xs, positive => by
    have next (h : 0 < eventWeight xs event) :
        {b : Weighted α // b ∈ a :: xs ∧ event b.item = true ∧ 0 < b.weight} :=
      let w := positiveOccurrence event xs h
      ⟨w.val, .tail _ w.property.1, w.property.2⟩
    cases selected : event a.item with
    | false =>
      rw [eventWeight, selected] at positive
      exact next (positive.trans_eq (Purelib.Data.Rat.Fraction.zero_add _))
    | true =>
      by_cases pos : 0 < a.weight
      · exact ⟨a, .head _, selected, pos⟩
      · have zero := le_antisymm (le_of_not_gt pos) a.nonnegative
        rw [eventWeight, selected, zero] at positive
        exact next (positive.trans_eq (Purelib.Data.Rat.Fraction.zero_add _))

end Purelib.Measure
