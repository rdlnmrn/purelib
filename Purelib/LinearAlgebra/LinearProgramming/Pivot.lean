module

public import Purelib.LinearAlgebra.LinearProgramming.StandardForm
import Purelib.Tactic.Ring

/-! Reversible elementary rational row pivots acting on arbitrary right-hand sides. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming.Pivot

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {m n : Nat}

/-- Apply one normalized pivot row and its eliminations to a column of row values. -/
@[expose] def apply (column : Fin m → Rational) (leave : Fin m)
    (v : Fin m → Rational) (i : Fin m) : Rational :=
  let scaled := v leave / column leave
  if i = leave then scaled else v i - column i * scaled

/-- Coordinatewise equal columns have equal pivoted values at each row. -/
theorem apply_congr (c : Fin m → Rational) (l : Fin m) {v w : Fin m → Rational}
    (same : ∀ k, v k = w k) (i : Fin m) : apply c l v i = apply c l w i := by
  unfold apply
  rw [same l, same i]

/-- Recover the row values before the elimination by adding back the pivot row. -/
@[expose] def undo (column : Fin m → Rational) (leave : Fin m)
    (w : Fin m → Rational) (i : Fin m) : Rational :=
  if i = leave then w leave * column leave else w i + column i * w leave

/-- Each original coordinate is recovered from the pivoted column whenever the pivot is nonzero. -/
theorem undo_apply (c : Fin m → Rational) (l : Fin m) (nz : c l ≠ 0)
    (v : Fin m → Rational) (i : Fin m) : undo c l (apply c l v) i = v i := by
  by_cases same : i = l
  · subst i
    simp only [-eq_self, -iff_self, undo, apply, ite_eq_left rfl]
    exact Field.div_mul_cancel_of_ne _ _ nz
  · simp only [-eq_self, -iff_self, undo, apply, ite_eq_right same, ite_eq_left rfl]
    ring1

/-- Undoing a row pivot respects coordinatewise equality of the input columns. -/
theorem undo_congr (c : Fin m → Rational) (l : Fin m) {v w : Fin m → Rational}
    (same : ∀ k, v k = w k) (i : Fin m) : undo c l v i = undo c l w i := by
  unfold undo
  rw [same l, same i]

/-- Applying the pivot after its inverse recovers the supplied target column. -/
theorem apply_undo (c : Fin m → Rational) (l : Fin m) (nz : c l ≠ 0)
    (v : Fin m → Rational) (i : Fin m) : apply c l (undo c l v) i = v i := by
  have divide : (v l * c l) / c l = v l := by
    rw [Field.div_eq_mul_inv_direct, Purelib.Data.Rat.Fraction.mul_assoc,
      Purelib.Data.Rat.Fraction.Field.mul_inv_cancel _ nz, mul_one]
  by_cases same : i = l
  · subst i
    simp only [-eq_self, -iff_self, apply, undo, ite_eq_left rfl]
    exact divide
  · simp only [-eq_self, -iff_self, apply, undo, ite_eq_right same, ite_eq_left rfl, divide]
    ring1

/-- The entering column becomes the unit column at the leaving row. -/
theorem unit_column (c : Fin m → Rational) (l : Fin m) (nz : c l ≠ 0) (i : Fin m) :
    apply c l c i = if i = l then 1 else 0 := by
  have one : c l / c l = 1 :=
    (Field.div_eq_mul_inv_direct _ _).trans (Purelib.Data.Rat.Fraction.Field.mul_inv_cancel _ nz)
  by_cases same : i = l
  · rw [apply, ite_eq_left same, ite_eq_left same, one]
  · rw [apply, ite_eq_right same, ite_eq_right same, one]
    ring1

private theorem apply_leave (c : Fin m → Rational) (l : Fin m) (v : Fin m → Rational) :
    apply c l v l = v l / c l := ite_eq_left rfl

private theorem apply_other (c : Fin m → Rational) (l : Fin m) (v : Fin m → Rational)
    (i : Fin m) (other : i ≠ l) : apply c l v i = v i - c i * (v l / c l) := ite_eq_right other

/-- Applying a row pivot to a linear combination agrees with applying it to every column first. -/
theorem linearCombination (a : Fin m → Fin n → Rational) (c : Fin m → Rational)
    (l i : Fin m) (x : Fin n → Rational) :
    dot (fun j => apply c l (fun r => a r j) i) x = apply c l (fun r => dot (a r) x) i := by
  by_cases same : i = l
  · subst i
    rw [apply_leave, Field.div_eq_mul_inv_direct]
    exact (sumFin_congr (fun j => show apply c l (fun r => a r j) l * x j =
        a l j * x j * (c l)⁻¹ by rw [apply_leave, Field.div_eq_mul_inv_direct]; ring1)).trans
      (sumFin_mul_right _ _)
  · rw [apply_other c l _ i same, Field.div_eq_mul_inv_direct]
    calc
      _ = sumFin (fun j => a i j * x j - c i * (a l j * x j * (c l)⁻¹)) :=
        sumFin_congr fun j => by
          change apply c l (fun r => a r j) i * x j = _
          rw [apply_other c l (fun r => a r j) i same, Field.div_eq_mul_inv_direct]
          ring1
      _ = _ := by rw [sumFin_sub, sumFin_mul_left, sumFin_mul_right]; rfl

end Purelib.LinearAlgebra.LinearProgramming.Pivot
