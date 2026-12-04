module

public import Purelib.Data.List.Sort.RationalKey.Basic
import Purelib.Data.List.Sort.RationalKey.Size

/-! # Retention of payload occurrences by rational-key sorting -/

namespace Purelib.Data.List.Sort.RationalKey.Permutation

open Purelib.Data.Rat.Fraction (Rational)

universe u
variable {Alpha : Type u} (key : Alpha → Rational)

/-- With no loss in length, key insertion retains the new and all old payload occurrences. -/
private theorem insert_perm_of_length_eq (entry : Alpha) (entries : List Alpha)
    (count : (Basic.insert key entry entries).length = entries.length + 1) :
    List.Perm (Basic.insert key entry entries) (entry :: entries) := by
  induction entries with
  | nil => exact .rfl
  | cons head tail ih =>
      by_cases before : key entry < key head
      · rw [Basic.insert, ite_eq_left before]
      · by_cases after : key head < key entry
        · rw [Basic.insert, ite_eq_right before, ite_eq_left after] at count ⊢
          exact (List.Perm.cons head (ih (Nat.succ.inj count))).trans (.swap entry head tail)
        · rw [Basic.insert, ite_eq_right before, ite_eq_right after] at count
          exact (Nat.ne_of_lt (Nat.lt_succ_self _) count).elim

/-- Sorting that preserves length is a permutation of the exact input payload occurrences. -/
public theorem sort_perm_of_length_eq (entries : List Alpha)
    (count : (Basic.sort key entries).length = entries.length) :
    List.Perm (Basic.sort key entries) entries := by
  induction entries with
  | nil => exact .rfl
  | cons head tail ih =>
      change (Basic.insert key head (Basic.sort key tail)).length = tail.length + 1 at count
      have lower : tail.length ≤ (Basic.sort key tail).length :=
        Nat.le_of_succ_le_succ
          (Nat.le_trans (Nat.le_of_eq count.symm) (Size.insert_length_le key head (Basic.sort key tail)))
      have tailCount := Nat.le_antisymm (Size.sort_length_le key tail) lower
      have headCount := count.trans (congrArg Nat.succ tailCount).symm
      exact (insert_perm_of_length_eq key head (Basic.sort key tail) headCount).trans (.cons head (ih tailCount))

end Purelib.Data.List.Sort.RationalKey.Permutation
