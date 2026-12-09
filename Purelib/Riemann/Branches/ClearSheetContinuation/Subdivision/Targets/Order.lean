module

public import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Exact order of the original dyadic target parameters -/

namespace Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision

open Purelib.Data.List
open Purelib.Data.Rat.Fraction.Order

/-- An actual dyadic target is strictly after the start and at most the end. -/
public theorem dyadicTargets_parameter_bounds (depth : Nat) (left right : Endpoint)
    (ordered : left.parameter < right.parameter) (target : Endpoint)
    (member : target ∈ dyadicTargets depth left right) :
    left.parameter < target.parameter ∧ target.parameter ≤ right.parameter := by
  induction depth generalizing left right with
  | zero =>
    have same := Membership.mem_singleton.mp member
    cases same
    exact ⟨ordered, Basic.le_refl _⟩
  | succ depth retained =>
    let middle : Endpoint := ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
    change target ∈ dyadicTargets depth left middle ++ dyadicTargets depth middle right at member
    have firstOrder : left.parameter < middle.parameter := left_lt_midpoint ordered
    have lastOrder : middle.parameter < right.parameter := midpoint_lt_right ordered
    cases Membership.mem_append.mp member with
    | inl first =>
      have localBounds := retained left middle firstOrder first
      exact ⟨localBounds.1, localBounds.2.trans lastOrder.le⟩
    | inr last =>
      have localBounds := retained middle right lastOrder last
      exact ⟨firstOrder.trans localBounds.1, localBounds.2⟩

/-- Read a bounded position after the first half as an offset in the second half. -/
private theorem get_append_after {Alpha : Type} (first last : List Alpha) (index : Fin (first ++ last).length)
    (after : first.length ≤ index.val) :
    let offset := index.val - first.length
    let bound : offset < last.length := Nat.sub_lt_left_of_lt_add after
      (index.isLt.trans_eq (Append.length_append first last))
    (first ++ last)[index.val]'index.isLt = last[offset]'bound := by
  intro offset bound
  have equal : first.length + offset = index.val := Nat.add_sub_of_le after
  have combined : first.length + offset < (first ++ last).length := equal.trans_lt index.isLt
  exact (getElem_congr rfl equal combined).symm.trans
    (Append.getElem_append_right first last offset bound combined)

/-- Strictly ordered clocks give distinct target parameters at distinct original positions.

A comparison within either half follows that half's original order. Every
first-half target is at most the midpoint and every second-half target
is strictly after it.
-/
public theorem dyadicTargets_parameter_lt (depth : Nat) (left right : Endpoint)
    (ordered : left.parameter < right.parameter)
    (first last : Fin (dyadicTargets depth left right).length) (before : first.val < last.val) :
    ((dyadicTargets depth left right).get first).parameter < ((dyadicTargets depth left right).get last).parameter := by
  induction depth generalizing left right with
  | zero => exact (Nat.not_lt_zero first.val (before.trans_le (Nat.le_of_lt_succ last.isLt))).elim
  | succ depth retained =>
    let middle : Endpoint := ⟨midpoint left.parameter right.parameter, midpoint_inside left.inside right.inside⟩
    let firstHalf := dyadicTargets depth left middle
    let suffix := dyadicTargets depth middle right
    let a : Fin (firstHalf ++ suffix).length := first
    let b : Fin (firstHalf ++ suffix).length := last
    have firstOrder : left.parameter < middle.parameter := left_lt_midpoint ordered
    have lastOrder : middle.parameter < right.parameter := midpoint_lt_right ordered
    change ((firstHalf ++ suffix)[a.val]'a.isLt).parameter < ((firstHalf ++ suffix)[b.val]'b.isLt).parameter
    by_cases early : b.val < firstHalf.length
    · have earlier := before.trans early
      rw [Append.getElem_append_left firstHalf suffix a.val earlier a.isLt,
        Append.getElem_append_left firstHalf suffix b.val early b.isLt]
      exact retained left middle firstOrder ⟨a.val, earlier⟩ ⟨b.val, early⟩ before
    · have later := Nat.le_of_not_gt early
      rw [get_append_after firstHalf suffix b later]
      by_cases earlier : a.val < firstHalf.length
      · rw [Append.getElem_append_left firstHalf suffix a.val earlier a.isLt]
        exact (dyadicTargets_parameter_bounds depth left middle firstOrder _ (List.getElem_mem earlier)).2.trans_lt
          (dyadicTargets_parameter_bounds depth middle right lastOrder _ (List.getElem_mem _)).1
      · have after := Nat.le_of_not_gt earlier
        rw [get_append_after firstHalf suffix a after]
        exact retained middle right lastOrder ⟨_, _⟩ ⟨_, _⟩ (Nat.sub_lt_sub_right after before)

/-- Equal target parameters identify the same bounded position of a strictly ordered dyadic interval. -/
public theorem dyadicTargets_index_eq (depth : Nat) (left right : Endpoint)
    (ordered : left.parameter < right.parameter)
    (first last : Fin (dyadicTargets depth left right).length)
    (same : ((dyadicTargets depth left right).get first).parameter =
      ((dyadicTargets depth left right).get last).parameter) : first = last := by
  cases Nat.lt_trichotomy first.val last.val with
  | inl before =>
    have strict := dyadicTargets_parameter_lt depth left right ordered first last before
    rw [same] at strict
    exact (strict.2 (Basic.le_refl _)).elim
  | inr equalOrAfter =>
    cases equalOrAfter with
    | inl equal => exact Fin.ext equal
    | inr after =>
      have strict := dyadicTargets_parameter_lt depth left right ordered last first after
      rw [same] at strict
      exact (strict.2 (Basic.le_refl _)).elim

end Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision
