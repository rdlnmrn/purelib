module

public import Purelib.Measure.Event.Family
import Purelib.Data.List.Membership

/-! Membership and uniqueness of the selected events of a finite event family. -/

public section

namespace Purelib.Measure

open Purelib.Data

/-- Selecting a member event selects the union of its original family. -/
theorem unionEvents_eq_true_of_mem {α : Type} :
    ∀ (events : List (α → Bool)) (event : α → Bool),
      event ∈ events → ∀ item, event item = true →
        unionEvents events item = true
  | [], _, member, _, _ => by cases member
  | head :: remaining, event, member, item, selected => by
      rcases List.Membership.mem_cons.mp member with rfl | tail
      · change (event item || unionEvents remaining item) = true
        rw [selected]
        rfl
      · have tailTrue := unionEvents_eq_true_of_mem remaining event tail item selected
        change (head item || unionEvents remaining item) = true
        rw [tailTrue]
        cases head item <;> rfl

/-- A selected finite union contains a member event selecting this same payload. -/
theorem exists_mem_of_unionEvents_eq_true {α : Type} :
    ∀ (events : List (α → Bool)) (item : α),
      unionEvents events item = true →
        ∃ event, event ∈ events ∧ event item = true
  | [], _, selected => Bool.noConfusion selected
  | head :: remaining, item, selected => by
      cases hHead : head item with
      | true => exact ⟨head, List.mem_cons_self, hHead⟩
      | false =>
          have hTail : unionEvents remaining item = true := by
            change (head item || unionEvents remaining item) = true at selected
            rw [hHead] at selected
            exact selected
          rcases exists_mem_of_unionEvents_eq_true remaining item hTail with
            ⟨event, member, eventTrue⟩
          exact ⟨event, List.mem_cons_of_mem head member, eventTrue⟩

/-- Two retained disjoint-family events selecting the same original atom are the same event. -/
theorem eq_of_mutuallyDisjointOn_of_both_true {α : Type}
    {atoms : List (Weighted α)} :
    ∀ {events : List (α → Bool)},
      MutuallyDisjointOn atoms events →
      ∀ {first second : α → Bool},
        first ∈ events → second ∈ events →
        ∀ {atom : Weighted α}, atom ∈ atoms →
          first atom.item = true → second atom.item = true →
          first = second
  | [], _, _, _, hFirst, _, _, _, _, _ => by cases hFirst
  | head :: remaining, disjoint, first, second, hFirst, hSecond, atom, hAtom,
      hFirstTrue, hSecondTrue => by
      rcases List.Membership.mem_cons.mp hFirst with rfl | tailFirst <;>
        rcases List.Membership.mem_cons.mp hSecond with rfl | tailSecond
      · rfl
      · have hUnion := unionEvents_eq_true_of_mem remaining second tailSecond
          atom.item hSecondTrue
        exact (disjoint.1 atom hAtom ⟨hFirstTrue, hUnion⟩).elim
      · have hUnion := unionEvents_eq_true_of_mem remaining first tailFirst
          atom.item hFirstTrue
        exact (disjoint.1 atom hAtom ⟨hSecondTrue, hUnion⟩).elim
      · exact eq_of_mutuallyDisjointOn_of_both_true disjoint.2
          tailFirst tailSecond hAtom hFirstTrue hSecondTrue

end Purelib.Measure
