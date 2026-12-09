module

public import Purelib.Data.Rat.List.Maximum
import Purelib.Data.List.OfFn.Basic

/-! # Attained maxima of nonempty finite rational families -/

public section

namespace Purelib.Data.Rat.List.Maximum

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List.OfFn.Basic (mem_ofFn)

universe u

/-- A nonempty displayed list has an original occurrence of greatest rational weight.

Structural induction compares the head with an already selected tail
occurrence. The witness retains its original value and membership; no
enumeration, ambient bound or choice principle is required.
-/
theorem exists_maximizer {Alpha : Type u} (weight : Alpha → Fraction.Rational)
    (values : List Alpha) (nonempty : values ≠ []) :
    ∃ selected ∈ values, ∀ value ∈ values, weight value ≤ weight selected := by
  induction values with
  | nil => exact (nonempty rfl).elim
  | cons head tail previous =>
      cases tail with
      | nil =>
          refine ⟨head, .head _, ?_⟩
          intro value member
          cases member with
          | head => exact Basic.le_refl _
          | tail _ impossible => cases impossible
      | cons next remaining =>
          obtain ⟨selected, selectedMember, maximal⟩ := previous (by intro empty; cases empty)
          rcases Basic.le_total (weight head) (weight selected) with headBelow | selectedBelow
          · refine ⟨selected, .tail _ selectedMember, ?_⟩
            intro value member
            cases member with
            | head => exact headBelow
            | tail _ member => exact maximal value member
          · refine ⟨head, .head _, ?_⟩
            intro value member
            cases member with
            | head => exact Basic.le_refl _
            | tail _ member => exact Basic.le_trans _ _ _ (maximal value member) selectedBelow

/-- A nonempty original bounded index family has an index of greatest rational weight.

The existing finite function table enumerates the same original indices.
Its attained maximum therefore returns an original index with its complete
pointwise bound, including tied and negative weights.
-/
theorem exists_maximizer_ofFn {count : Nat} (positive : 0 < count) (weight : Fin count → Fraction.Rational) :
    ∃ selected, ∀ index, weight index ≤ weight selected := by
  let indices := List.ofFn (fun index : Fin count => index)
  have member (index : Fin count) : index ∈ indices := mem_ofFn.mpr ⟨index, rfl⟩
  have nonempty : indices ≠ [] := by
    intro empty
    have impossible := member ⟨0, positive⟩
    rewrite [empty] at impossible
    cases impossible
  obtain ⟨selected, _member, maximal⟩ := exists_maximizer weight indices nonempty
  exact ⟨selected, fun index => maximal index (member index)⟩

end Purelib.Data.Rat.List.Maximum
