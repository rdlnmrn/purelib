module

public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Fin.Skip
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Finite sums over the original indices after deleting one position. -/

public section

namespace Purelib.Algebra.FiniteSum.Fin

open Purelib.Data.Fin (skipIndex)

variable {K : Type*} [CommRing K]

/-- Skipping zero maps every retained index to its successor. -/
private theorem skip_zero {n : Nat} (index : Fin n) :
    skipIndex (0 : Fin (n + 1)) index = index.succ := by
  unfold skipIndex
  have notBefore : ¬ index.val < (0 : Fin (n + 1)).val := Nat.not_lt_zero index.val
  exact ite_eq_right notBefore

/-- Skipping a successor position retains zero. -/
private theorem skip_succ_zero {n : Nat} (index : Fin (n + 1)) :
    skipIndex index.succ 0 = (0 : Fin (n + 2)) := by
  unfold skipIndex
  have before : (0 : Fin (n + 1)).val < index.succ.val := Nat.zero_lt_succ index.val
  exact ite_eq_left before

/-- Skipping successor positions commutes with the successor embedding. -/
private theorem skip_succ_succ {n : Nat} (removed : Fin (n + 1)) (index : Fin n) :
    skipIndex removed.succ index.succ = (skipIndex removed index).succ := by
  unfold skipIndex
  simp only [Fin.val_succ]
  by_cases before : index.val < removed.val
  · rw [ite_eq_left before, ite_eq_left (Nat.succ_lt_succ before)]
    rfl
  · rw [ite_eq_right before, ite_eq_right (fun h => before (Nat.lt_of_succ_lt_succ h))]
    rfl

/-- Split a finite sum at any one of its original positions.

The remainder is indexed by the existing `skipIndex` map, preserving its
original order and all bounded positions rather than choosing an enumeration. -/
theorem sumFin_skip {n : Nat} (removed : Fin (n + 1)) (values : Fin (n + 1) → K) :
    sumFin values = values removed + sumFin (fun index => values (skipIndex removed index)) := by
  induction n with
  | zero =>
      have zero : removed = 0 := by
        apply Fin.ext
        have bound := removed.isLt
        omega0
      subst removed
      rw [sumFin_succ]
      change values 0 + 0 = values 0 + 0
      rfl
  | succ n previous =>
      rcases removed with ⟨position, bound⟩
      cases position with
      | zero =>
          change sumFin values = values 0 + sumFin (fun index => values (skipIndex 0 index))
          rw [sumFin_succ]
          apply congrArg (fun tail => values 0 + tail)
          apply sumFin_congr
          intro index
          rw [skip_zero]
      | succ position =>
          let pivot : Fin (n + 1) := ⟨position, Nat.lt_of_succ_lt_succ bound⟩
          change sumFin values = values pivot.succ + sumFin (fun index => values (skipIndex pivot.succ index))
          rw [sumFin_succ values,
            sumFin_succ (fun index => values (skipIndex pivot.succ index)), skip_succ_zero]
          have tail : sumFin (fun index : Fin n => values (skipIndex pivot.succ index.succ)) =
              sumFin (fun index : Fin n => values (skipIndex pivot index).succ) := by
            apply sumFin_congr
            intro index
            rw [skip_succ_succ]
          rw [tail, previous pivot (fun index => values index.succ)]
          ring1

/-- Exchange the original coordinates of a double sum with vanishing diagonal.

Both sides enumerate exactly the original off-diagonal pairs using their
existing skip indices. The full square sum and the original finite-sum
interchange justify the comparison without choosing a permutation. -/
theorem sumFin_skip_swap {n : Nat} (values : Fin (n + 1) → Fin (n + 1) → K)
    (diagonal : ∀ index, values index index = 0) :
    sumFin (fun first => sumFin (fun second => values first (skipIndex first second))) =
      sumFin (fun second => sumFin (fun first => values (skipIndex second first) second)) := by
  have row (first : Fin (n + 1)) :
      sumFin (values first) = sumFin (fun second => values first (skipIndex first second)) := by
    rw [sumFin_skip first (values first), diagonal first, zero_add]
  have column (second : Fin (n + 1)) :
      sumFin (fun first => values first second) =
        sumFin (fun first => values (skipIndex second first) second) := by
    rw [sumFin_skip second (fun first => values first second), diagonal second, zero_add]
  calc
    _ = sumFin (fun first => sumFin (values first)) := sumFin_congr fun first => (row first).symm
    _ = sumFin (fun second => sumFin (fun first => values first second)) := sumFin_swap values
    _ = _ := sumFin_congr column

/-- Reverse each ordered pair of distinct original finite indices in a sum.

The second coordinate on the left is compressed at the first original
position. On the right the same two original positions are reversed and the
first position is compressed at the second. -/
theorem sumFin_skip_reverse {n : Nat} (values : Fin (n + 1) → Fin n → K) :
    sumFin (fun first => sumFin (fun second => values first second)) =
      sumFin (fun first => sumFin (fun second =>
        values (skipIndex first second)
          (Data.Fin.Remove.removeFinIndex (skipIndex first second) first
            (Ne.symm (Data.Fin.skipIndex_ne first second))))) := by
  let pairs : Fin (n + 1) → Fin (n + 1) → K := fun first second =>
    if different : second ≠ first then
      values first (Data.Fin.Remove.removeFinIndex first second different) else 0
  have diagonal (index : Fin (n + 1)) : pairs index index = 0 := by
    dsimp only [pairs]
    rw [dite_eq_right (fun different => different rfl)]
  calc
    _ = sumFin (fun first => sumFin (fun second => pairs first (skipIndex first second))) := by
      apply sumFin_congr
      intro first
      apply sumFin_congr
      intro second
      dsimp only [pairs]
      rw [dite_eq_left (Data.Fin.skipIndex_ne first second), Data.Fin.remove_skip]
    _ = sumFin (fun first => sumFin (fun second => pairs (skipIndex first second) first)) :=
      sumFin_skip_swap pairs diagonal
    _ = _ := by
      apply sumFin_congr
      intro first
      apply sumFin_congr
      intro second
      dsimp only [pairs]
      rw [dite_eq_left (Ne.symm (Data.Fin.skipIndex_ne first second))]

/-- A finite square sum of skew-symmetric entries with zero diagonal vanishes.

The proof pairs the first row with the first column and recurses on the
original successor-indexed subfamily. It does not divide by two. -/
theorem sumFin_skew_zero {n : Nat} (values : Fin n → Fin n → K)
    (diagonal : ∀ index, values index index = 0)
    (skew : ∀ first second, values first second = -values second first) :
    sumFin (fun first => sumFin (values first)) = 0 := by
  induction n with
  | zero => rfl
  | succ n previous =>
      rw [sumFin_succ]
      have tail : sumFin (fun first : Fin n => sumFin (values first.succ)) =
          sumFin (fun first : Fin n => values first.succ 0) +
            sumFin (fun first : Fin n => sumFin (fun second : Fin n => values first.succ second.succ)) := by
        calc
          _ = sumFin (fun first : Fin n => values first.succ 0 +
              sumFin (fun second : Fin n => values first.succ second.succ)) := by
            apply sumFin_congr
            intro first
            exact sumFin_succ (values first.succ)
          _ = _ := sumFin_add _ _
      rw [tail, previous (fun first second => values first.succ second.succ)
        (fun index => diagonal index.succ) (fun first second => skew first.succ second.succ)]
      rw [sumFin_succ (values 0), diagonal 0]
      have opposite : sumFin (fun first : Fin n => values first.succ 0) =
          -sumFin (fun first : Fin n => values 0 first.succ) := by
        calc
          _ = sumFin (fun first : Fin n => -values 0 first.succ) := sumFin_congr fun first => skew first.succ 0
          _ = _ := sumFin_neg _
      rw [opposite]
      ring1

/-- A sum over distinct original positions vanishes when reversed pairs cancel.

The condition compares the original skip and compression indices in both
orders. The proof embeds those entries into the same finite square and uses
the zero-diagonal skew cancellation, without assuming two is invertible. -/
theorem sumFin_skip_skew_zero {n : Nat} (values : Fin (n + 1) → Fin n → K)
    (skew : ∀ first second, values first second =
      -values (skipIndex first second)
        (Data.Fin.Remove.removeFinIndex (skipIndex first second) first
          (Ne.symm (Data.Fin.skipIndex_ne first second)))) :
    sumFin (fun first => sumFin (fun second => values first second)) = 0 := by
  let pairs : Fin (n + 1) → Fin (n + 1) → K := fun first second =>
    if different : second ≠ first then
      values first (Data.Fin.Remove.removeFinIndex first second different) else 0
  have diagonal (index : Fin (n + 1)) : pairs index index = 0 := by
    dsimp only [pairs]
    rw [dite_eq_right (fun different => different rfl)]
  have pairSkew (first second : Fin (n + 1)) : pairs first second = -pairs second first := by
    by_cases different : second ≠ first
    · dsimp only [pairs]
      rw [dite_eq_left different, dite_eq_left (Ne.symm different)]
      have reversed := skew first (Data.Fin.Remove.removeFinIndex first second different)
      simpa only [Data.Fin.skip_remove] using reversed
    · have same : second = first := by
        by_cases equal : second = first
        · exact equal
        · exact False.elim (different equal)
      subst second
      rw [diagonal first]
      exact (neg_zero : -(0 : K) = 0).symm
  calc
    _ = sumFin (fun first => sumFin (fun second => pairs first (skipIndex first second))) := by
      apply sumFin_congr
      intro first
      apply sumFin_congr
      intro second
      dsimp only [pairs]
      rw [dite_eq_left (Data.Fin.skipIndex_ne first second), Data.Fin.remove_skip]
    _ = sumFin (fun first => sumFin (pairs first)) := by
      apply sumFin_congr
      intro first
      symm
      rw [sumFin_skip first (pairs first), diagonal first, zero_add]
    _ = 0 := sumFin_skew_zero pairs diagonal pairSkew

end Purelib.Algebra.FiniteSum.Fin
