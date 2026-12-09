module

public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Fin.Minimum
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Shift a nonempty finite payoff matrix by one minus its attained minimum. -/

public section

namespace Purelib.GameTheory

open Purelib.Data.Rat.Fraction

variable {m n : Nat}

set_option genInjectivity false in
/-- An attained least entry of the original rational payoff matrix. -/
structure PayoffMinimum (A : Fin m → Fin n → Rational) where
  /-- A row containing the minimum entry. -/
  row : Fin m
  /-- A column attaining the minimum in that row. -/
  column : Fin n
  /-- Every original entry is at least the displayed one. -/
  least : ∀ i j, A row column ≤ A i j

namespace PayoffMinimum

private def argmin {s : Nat} (nonempty : 0 < s) (v : Fin s → Rational) :
    {k : Fin s // ∀ j, v k ≤ v j} :=
  match Data.Fin.Minimum.choose (fun _ : Fin s => True) (fun i j => v i ≤ v j)
      (fun i j => le_total (v i) (v j)) (fun _ _ _ => le_trans) with
  | .absent h => (h ⟨0, nonempty⟩ trivial).elim
  | .found k _ least => ⟨k, fun j => least j trivial⟩

/-- Find the minimum of each row and then the least among these actual row minima. -/
def find (A : Fin m → Fin n → Rational) (hm : 0 < m) (hn : 0 < n) : PayoffMinimum A :=
  let cols := fun i => argmin hn (A i)
  let rows := argmin hm (fun i => A i (cols i).val)
  ⟨rows.val, (cols rows.val).val, fun i j => (rows.property i).trans ((cols i).property j)⟩

variable {A : Fin m → Fin n → Rational} (M : PayoffMinimum A)

/-- The constant translating the least payoff to one. -/
@[expose] def offset : Rational := 1 - A M.row M.column

/-- The original matrix with a single common shift. -/
@[expose] def shifted (i : Fin m) (j : Fin n) : Rational := A i j + M.offset

/-- Every translated payoff is at least one. -/
theorem one_le (i : Fin m) (j : Fin n) : 1 ≤ M.shifted i j := by
  have bound := Order.Arithmetic.add_le_add_right_direct (M.least i j) M.offset
  exact (show A M.row M.column + M.offset = 1 by unfold offset; ring1).symm.trans_le bound

end PayoffMinimum

end Purelib.GameTheory
