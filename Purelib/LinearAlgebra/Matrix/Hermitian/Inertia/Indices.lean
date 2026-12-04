module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Data.List.CountWhere
import Purelib.Data.List.Filter

/-! Original bounded coordinates of positive diagonal entries. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.SignCounts

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Data.List

/-- Enumerate the original indices whose displayed rational value is strictly positive. -/
@[expose] def positiveIndices {n : Nat} (values : Fin n → Rational) : List (Fin n) :=
  (List.ofFn fun index : Fin n => index).filter fun index => decide (0 < values index)

/-- An original index occurs in the retained list exactly when its original value is positive. -/
theorem mem_positiveIndices {n : Nat} (values : Fin n → Rational) (index : Fin n) :
    index ∈ positiveIndices values ↔ 0 < values index := by
  unfold positiveIndices
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro positive
    apply Filter.mem_filter.mpr
    exact ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, decide_eq_true positive⟩

/-- The original positive indices occur without duplication. -/
theorem positiveIndices_nodup {n : Nat} (values : Fin n → Rational) :
    (positiveIndices values).Nodup := by
  unfold positiveIndices
  apply Filter.pairwise_filter
  apply OfFn.Nodup.nodup_ofFn_of_injective
  intro left right equal
  exact equal

/-- The enumeration length agrees with the already computed positive sign count. -/
theorem positiveIndices_length {n : Nat} (values : Fin n → Rational) :
    (positiveIndices values).length = (ofFamily values).positive := by
  induction n with
  | zero => rfl
  | succ n previous =>
    let tailValues : Fin n → Rational := fun index => values index.succ
    have tailLength :
        ((List.ofFn fun index : Fin n => index.succ).filter fun index => decide (0 < values index)).length =
          (positiveIndices tailValues).length := by
      change CountWhere.listCountWhere (List.ofFn fun index : Fin n => index.succ)
          (fun index => decide (0 < values index)) = _
      have table : List.ofFn (fun index : Fin n => index.succ) =
          (List.ofFn fun index : Fin n => index).map Fin.succ := by
        change List.ofFn (Fin.succ ∘ (fun index : Fin n => index)) = _
        exact (OfFn.Basic.map_ofFn (function := fun index : Fin n => index) (transform := Fin.succ)).symm
      rw [table]
      exact CountWhere.listCountWhere_map _ _ _
    unfold positiveIndices at ⊢
    rw [OfFn.Basic.ofFn_succ, Filter.filter_cons]
    change (if decide (0 < values 0) then
        (0 :: (List.ofFn fun index : Fin n => index.succ).filter fun index => decide (0 < values index))
      else (List.ofFn fun index : Fin n => index.succ).filter fun index => decide (0 < values index)).length = _
    by_cases negative : values 0 < 0
    · have notPositive : ¬ 0 < values 0 := fun positive => negative.2 positive.1
      rw [ite_eq_right (fun accepted => notPositive (of_decide_eq_true accepted))]
      change _ = (if values 0 < 0 then _ else if 0 < values 0 then _ else _ : SignCounts).positive
      rw [ite_eq_left negative]
      exact tailLength.trans (previous tailValues)
    · by_cases positive : 0 < values 0
      · rw [ite_eq_left (decide_eq_true positive)]
        change Nat.succ _ = (if values 0 < 0 then _ else if 0 < values 0 then _ else _ : SignCounts).positive
        rw [ite_eq_right negative, ite_eq_left positive]
        change Nat.succ _ = (ofFamily tailValues).positive + 1
        rw [tailLength, previous tailValues]
      · rw [ite_eq_right (fun accepted => positive (of_decide_eq_true accepted))]
        change _ = (if values 0 < 0 then _ else if 0 < values 0 then _ else _ : SignCounts).positive
        rw [ite_eq_right negative, ite_eq_right positive]
        exact tailLength.trans (previous tailValues)

/-- Select a positive original index using its bounded position in the computed sign count. -/
@[expose] def positiveIndex {n : Nat} (values : Fin n → Rational)
    (position : Fin (ofFamily values).positive) : Fin n :=
  (positiveIndices values)[position.val]'(by rw [positiveIndices_length]; exact position.isLt)

/-- Every selected original coordinate is positive. -/
theorem positiveIndex_positive {n : Nat} (values : Fin n → Rational)
    (position : Fin (ofFamily values).positive) : 0 < values (positiveIndex values position) := by
  apply (mem_positiveIndices values _).mp
  exact List.getElem_mem _

/-- Different positions select different original coordinates. -/
theorem positiveIndex_injective {n : Nat} (values : Fin n → Rational) :
    Function.Injective (positiveIndex values) := by
  intro left right equal
  apply Fin.ext
  exact Nodup.getElem_index_injective (positiveIndices_nodup values) _ _ equal

/-- Every positive original coordinate is selected by a bounded enumeration position. -/
theorem positiveIndex_complete {n : Nat} (values : Fin n → Rational)
    (index : Fin n) (positive : 0 < values index) :
    ∃ position, positiveIndex values position = index := by
  have member := (mem_positiveIndices values index).mpr positive
  have tableMember : index ∈ List.ofFn (fun position : Fin (positiveIndices values).length =>
      (positiveIndices values)[position.val]'position.isLt) := by
    rw [OfFn.Basic.ofFn_getElem]
    exact member
  rcases OfFn.Basic.mem_ofFn.mp tableMember with ⟨position, equal⟩
  let selected : Fin (ofFamily values).positive :=
    ⟨position.val, by rw [← positiveIndices_length values]; exact position.isLt⟩
  exact ⟨selected, equal⟩

end Purelib.LinearAlgebra.Matrix.Hermitian.SignCounts
