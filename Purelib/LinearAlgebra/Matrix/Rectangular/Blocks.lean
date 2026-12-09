module

public import Purelib.LinearAlgebra.Matrix.Rectangular
public import Purelib.Data.Fin
import Purelib.Algebra.FiniteSum.Fin

/-! Horizontal and vertical concatenation of rectangular matrices. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Rectangular

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_zero sumFin_split sumFin_ite_eq)

/-- Place two matrices with common row dimension side by side. -/
@[expose] def hstack {K : Type*} {m l r : Nat} (A : Rectangular K m l) (B : Rectangular K m r) :
    Rectangular K m (l + r) := ofFn fun i => Data.Fin.addCases (A i) (B i)

/-- The left column block retains its original entries. -/
theorem hstack_left {K : Type*} {m l r : Nat} (A : Rectangular K m l) (B : Rectangular K m r)
    (i : Fin m) (j : Fin l) :
    hstack A B i (Fin.castAdd r j) = A i j := by rw [hstack, ofFn_apply, Data.Fin.addCases_left]

/-- The right column block retains its original entries. -/
theorem hstack_right {K : Type*} {m l r : Nat} (A : Rectangular K m l) (B : Rectangular K m r)
    (i : Fin m) (j : Fin r) :
    hstack A B i (Fin.natAdd l j) = B i j := by rw [hstack, ofFn_apply, Data.Fin.addCases_right]

/-- Place two matrices with common column dimension above one another. -/
@[expose] def vstack {K : Type*} {l r n : Nat} (A : Rectangular K l n) (B : Rectangular K r n) :
    Rectangular K (l + r) n := ofFn fun i j => Data.Fin.addCases (fun k => A k j) (fun k => B k j) i

/-- Left multiplication acts on each of the two original column blocks. -/
theorem mul_hstack {K : Type*} [CommRing K] {m n l r : Nat} (T : Rectangular K m n)
    (A : Rectangular K n l) (B : Rectangular K n r) : mul T (hstack A B) = hstack (mul T A) (mul T B) := by
  apply ext
  intro i j
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Data.Fin.addCases_split j
  · rw [hstack_left, mul_at, mul_at]
    apply sumFin_congr
    intro v
    rw [hstack, ofFn_apply, Data.Fin.addCases_left]
  · rw [hstack_right, mul_at, mul_at]
    apply sumFin_congr
    intro v
    rw [hstack, ofFn_apply, Data.Fin.addCases_right]

/-- Left multiplication preserves a rectangular zero block. -/
theorem mul_zeros {K : Type*} [CommRing K] {m n k : Nat} (A : Rectangular K m n) :
    mul A (ofFn (fun _ _ => 0) : Rectangular K n k) = ofFn (fun _ _ => 0) := by
  apply ext
  intro i j
  rw [mul_at, ofFn_apply]
  exact (sumFin_congr (right := fun _ => 0) (fun l => by rw [ofFn_apply, mul_zero])).trans
    sumFin_zero

/-- Right multiplication preserves a zero rectangular map. -/
theorem zeros_mul {K : Type*} [CommRing K] {r s t : Nat} (matrix : Rectangular K s t) :
    mul (ofFn fun _ _ => 0 : Rectangular K r s) matrix = ofFn fun _ _ => 0 := by
  apply ext
  intro i j
  rw [mul_at, ofFn_apply]
  exact (sumFin_congr (right := fun _ => 0) (fun k => by rw [ofFn_apply, zero_mul])).trans sumFin_zero

/-- The rectangular matrix selecting one input coordinate for each output coordinate. -/
@[expose] def reindex {K : Type*} [CommRing K] {m n : Nat} (read : Fin m → Fin n) : Rectangular K m n :=
  ofFn fun i j => if j = read i then 1 else 0

/-- Applying a coordinate selection obtains the requested original entry. -/
theorem reindex_apply {K : Type*} [CommRing K] {m n : Nat} (read : Fin m → Fin n) (u : Data.Vector K n) (i : Fin m) :
    apply (reindex read) u i = u (read i) := by
  rw [apply_at]
  calc
    _ = sumFin (fun j => if j = read i then u (read i) else 0) := by
      apply sumFin_congr
      intro j
      rw [reindex, ofFn_apply]
      by_cases eq : j = read i
      · subst j; rw [ite_eq_left rfl, one_mul, ite_eq_left rfl]
      · rw [ite_eq_right eq, ite_eq_right eq, zero_mul]
    _ = _ := sumFin_ite_eq (read i) _

/-- Applying a horizontal concatenation adds the two actions on their respective coordinate blocks. -/
theorem hstack_apply {K : Type*} [CommRing K] {m l r : Nat} (A : Rectangular K m l) (B : Rectangular K m r)
    (u : Data.Vector K (l + r)) (i : Fin m) : apply (hstack A B) u i =
      apply A (Data.Vector.Basic.vectorOfFn fun j => u (Fin.castAdd r j)) i +
      apply B (Data.Vector.Basic.vectorOfFn fun j => u (Fin.natAdd l j)) i := by
  rw [apply_at, apply_at, apply_at, sumFin_split]
  congr 1
  · apply sumFin_congr; intro j; rw [hstack_left, Data.Vector.Basic.vectorOfFn_apply]
  · apply sumFin_congr; intro j; rw [hstack_right, Data.Vector.Basic.vectorOfFn_apply]

/-- A zero rectangular map has zero action in every output coordinate. -/
theorem zeros_apply {K : Type*} [CommRing K] {m n : Nat} (u : Data.Vector K n) (i : Fin m) :
    apply (ofFn fun _ _ => 0) u i = 0 := by
  rw [apply_at]
  exact (sumFin_congr (right := fun _ => 0) (fun j => by rw [ofFn_apply, zero_mul])).trans sumFin_zero

/-- Left row block of a vertically assembled map. -/
theorem vstack_apply_left {K : Type*} [CommRing K] {l r n : Nat} (A : Rectangular K l n) (B : Rectangular K r n)
    (u : Data.Vector K n) (i : Fin l) : apply (vstack A B) u (Fin.castAdd r i) = apply A u i := by
  rw [apply_at, apply_at]
  apply sumFin_congr; intro j; rw [vstack, ofFn_apply, Data.Fin.addCases_left]

/-- Right row block of a vertically assembled map. -/
theorem vstack_apply_right {K : Type*} [CommRing K] {l r n : Nat} (A : Rectangular K l n) (B : Rectangular K r n)
    (u : Data.Vector K n) (i : Fin r) : apply (vstack A B) u (Fin.natAdd l i) = apply B u i := by
  rw [apply_at, apply_at]
  apply sumFin_congr; intro j; rw [vstack, ofFn_apply, Data.Fin.addCases_right]

end Purelib.LinearAlgebra.Matrix.Rectangular
