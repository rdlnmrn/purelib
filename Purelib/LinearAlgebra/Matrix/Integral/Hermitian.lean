module

public import Purelib.LinearAlgebra.Matrix.Integral.Sylvester
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive Sylvester inertia for Hermitian real-block integer matrices

Defines skew-symmetric integer matrices `IsSkewSymmetric` and the `2k × 2k` real-block symmetric
matrix `hermitianBlock A B = [[A, -B], [B, A]]` representing a Hermitian matrix `A + i B`, and
proves conjugation invariance (`sylvesterInertia_hermitianBlock_conj`), block-diagonal reduction
at `B = 0` (`sylvesterInertia_hermitianBlock_zero_skew`), and exact parity of all three Sylvester
inertia components (`sylvesterInertia_hermitianBlock_even`: `pos`, `neg`, and `nullity` are all
even).
-/

namespace Purelib.LinearAlgebra.Matrix.Integral.Hermitian

open Purelib.Data.Int
open Purelib.LinearAlgebra.Matrix.Integral.Kernel
open Purelib.LinearAlgebra.Matrix.Integral.Sylvester

public section

/-! ## Skew-symmetric matrices and real-block Hermitian embeddings -/

/-- Skew-symmetry predicate `Bᵀ = -B` for `IntMat k`. -/
@[expose] def IsSkewSymmetric {k : Nat} (B : IntMat k) : Prop :=
  ∀ i j : Fin k, B.get i j = -B.get j i

/-- Diagonal entries of a skew-symmetric integer matrix vanish. -/
theorem isSkewSymmetric_diag_zero {k : Nat} {B : IntMat k}
    (hSkew : IsSkewSymmetric B) (i : Fin k) : B.get i i = 0 := by
  have h := hSkew i i
  omega0

/-- The zero matrix is skew-symmetric. -/
theorem isSkewSymmetric_zero (k : Nat) : IsSkewSymmetric (IntMat.zero k) := fun i j => by
  rw [IntMat.get_zero, IntMat.get_zero]; rfl

/-- Scalar multiplication preserves skew-symmetry. -/
theorem isSkewSymmetric_scale {k : Nat} (c : Int) {B : IntMat k}
    (hSkew : IsSkewSymmetric B) : IsSkewSymmetric (B.scale c) := fun i j => by
  rw [IntMat.get_scale, IntMat.get_scale, hSkew i j, Arithmetic.mul_neg]

/-- Negation preserves skew-symmetry. -/
theorem isSkewSymmetric_neg {k : Nat} {B : IntMat k}
    (hSkew : IsSkewSymmetric B) : IsSkewSymmetric B.neg := fun i j => by
  rw [IntMat.get_neg, IntMat.get_neg, hSkew i j]

/-- Real-block symmetric `(k + k) × (k + k)` matrix `[[A, -B], [B, A]]` representing the
Hermitian matrix `A + i B` (for symmetric `A` and skew-symmetric `B`). -/
@[expose] def hermitianBlock {k : Nat} (A B : IntMat k) : IntMat (k + k) :=
  IntMat.ofFn (fun i j =>
    if hi : i.val < k then
      if hj : j.val < k then A.get ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else -B.get ⟨i.val, hi⟩ ⟨j.val - k, by have := j.isLt; omega0⟩
    else
      if hj : j.val < k then B.get ⟨i.val - k, by have := i.isLt; omega0⟩ ⟨j.val, hj⟩
      else A.get ⟨i.val - k, by have := i.isLt; omega0⟩ ⟨j.val - k, by have := j.isLt; omega0⟩)

/-- Top-left block evaluation of `hermitianBlock A B`. -/
theorem get_hermitianBlock_ll {k : Nat} (A B : IntMat k) (i j : Fin k) :
    (hermitianBlock A B).get ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = A.get i j := by
  unfold hermitianBlock
  rw [IntMat.get_ofFn, dite_eq_left i.isLt, dite_eq_left j.isLt]

/-- Top-right block evaluation of `hermitianBlock A B`. -/
theorem get_hermitianBlock_lr {k : Nat} (A B : IntMat k) (i j : Fin k) :
    (hermitianBlock A B).get ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = -B.get i j := by
  unfold hermitianBlock
  have hNot : ¬ (k + j.val < k) := by omega0
  rw [IntMat.get_ofFn, dite_eq_left i.isLt, dite_eq_right hNot]
  have hj : (⟨k + j.val - k, by have := j.isLt; omega0⟩ : Fin k) = j :=
    Fin.ext (show k + j.val - k = j.val by omega0)
  rw [hj]

/-- Bottom-left block evaluation of `hermitianBlock A B`. -/
theorem get_hermitianBlock_rl {k : Nat} (A B : IntMat k) (i j : Fin k) :
    (hermitianBlock A B).get ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = B.get i j := by
  unfold hermitianBlock
  have hNot : ¬ (k + i.val < k) := by omega0
  rw [IntMat.get_ofFn, dite_eq_right hNot, dite_eq_left j.isLt]
  have hi : (⟨k + i.val - k, by have := i.isLt; omega0⟩ : Fin k) = i :=
    Fin.ext (show k + i.val - k = i.val by omega0)
  rw [hi]

/-- Bottom-right block evaluation of `hermitianBlock A B`. -/
theorem get_hermitianBlock_rr {k : Nat} (A B : IntMat k) (i j : Fin k) :
    (hermitianBlock A B).get ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
      ⟨k + j.val, Nat.add_lt_add_left j.isLt k⟩ = A.get i j := by
  unfold hermitianBlock
  have hNotI : ¬ (k + i.val < k) := by omega0
  have hNotJ : ¬ (k + j.val < k) := by omega0
  rw [IntMat.get_ofFn, dite_eq_right hNotI, dite_eq_right hNotJ]
  have hi : (⟨k + i.val - k, by have := i.isLt; omega0⟩ : Fin k) = i :=
    Fin.ext (show k + i.val - k = i.val by omega0)
  have hj : (⟨k + j.val - k, by have := j.isLt; omega0⟩ : Fin k) = j :=
    Fin.ext (show k + j.val - k = j.val by omega0)
  rw [hi, hj]

/-- `hermitianBlock A B` is symmetric whenever `A` is symmetric and `B` is skew-symmetric. -/
theorem isSymmetric_hermitianBlock {k : Nat} {A B : IntMat k}
    (hSym : IsSymmetric A) (hSkew : IsSkewSymmetric B) :
    IsSymmetric (hermitianBlock A B) := fun i j => by
  unfold hermitianBlock
  rw [IntMat.get_ofFn, IntMat.get_ofFn]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hj, dite_eq_left hi]
    exact hSym _ _
  · rw [dite_eq_left hi, dite_eq_right hj, dite_eq_right hj, dite_eq_left hi]
    have h := hSkew ⟨j.val - k, by have := j.isLt; omega0⟩ ⟨i.val, hi⟩
    omega0
  · rw [dite_eq_right hi, dite_eq_left hj, dite_eq_left hj, dite_eq_right hi]
    exact hSkew _ _
  · rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hj, dite_eq_right hi]
    exact hSym _ _

/-- Complex-conjugation invariance: negating the skew block `B ↦ -B` preserves Sylvester inertia
of `hermitianBlock A B` (via diagonal `±1` congruence `diag(I, -I)`). -/
theorem sylvesterInertia_hermitianBlock_conj {k : Nat} (A B : IntMat k)
    (hSym : IsSymmetric A) (hSkew : IsSkewSymmetric B) :
    sylvesterInertia (hermitianBlock A B.neg) = sylvesterInertia (hermitianBlock A B) := by
  let s : Fin (k + k) → Int := fun i => if i.val < k then 1 else -1
  have hSign : ∀ i : Fin (k + k), s i = 1 ∨ s i = -1 := fun i => by
    change (if i.val < k then (1 : Int) else -1) = 1 ∨ (if i.val < k then (1 : Int) else -1) = -1
    by_cases h : i.val < k
    · rw [ite_eq_left h]; exact Or.inl rfl
    · rw [ite_eq_right h]; exact Or.inr rfl
  have hEq : hermitianBlock A B.neg = (hermitianBlock A B).diagSignConj s := by
    refine IntMat.ext (fun i j => ?_)
    rw [IntMat.get_diagSignConj]
    unfold hermitianBlock
    rw [IntMat.get_ofFn, IntMat.get_ofFn]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · repeat rw [dite_eq_left hi]
      repeat rw [dite_eq_left hj]
      change A.get ⟨i.val, hi⟩ ⟨j.val, hj⟩ =
        (if i.val < k then (1 : Int) else -1) * (if j.val < k then (1 : Int) else -1) *
          A.get ⟨i.val, hi⟩ ⟨j.val, hj⟩
      rw [ite_eq_left hi, ite_eq_left hj, Int.one_mul, Int.one_mul]
    · repeat rw [dite_eq_left hi]
      repeat rw [dite_eq_right hj]
      rw [IntMat.get_neg]
      change -(-B.get ⟨i.val, hi⟩ ⟨j.val - k, _⟩) =
        (if i.val < k then (1 : Int) else -1) * (if j.val < k then (1 : Int) else -1) *
          (-B.get ⟨i.val, hi⟩ ⟨j.val - k, _⟩)
      rw [ite_eq_left hi, ite_eq_right hj, Int.one_mul, Arithmetic.neg_one_mul]
    · repeat rw [dite_eq_right hi]
      repeat rw [dite_eq_left hj]
      rw [IntMat.get_neg]
      change -B.get ⟨i.val - k, _⟩ ⟨j.val, hj⟩ =
        (if i.val < k then (1 : Int) else -1) * (if j.val < k then (1 : Int) else -1) *
          B.get ⟨i.val - k, _⟩ ⟨j.val, hj⟩
      rw [ite_eq_right hi, ite_eq_left hj, Arithmetic.mul_one, Arithmetic.neg_one_mul]
    · repeat rw [dite_eq_right hi]
      repeat rw [dite_eq_right hj]
      change A.get ⟨i.val - k, _⟩ ⟨j.val - k, _⟩ =
        (if i.val < k then (1 : Int) else -1) * (if j.val < k then (1 : Int) else -1) *
          A.get ⟨i.val - k, _⟩ ⟨j.val - k, _⟩
      rw [ite_eq_right hi, ite_eq_right hj]
      change A.get _ _ = 1 * A.get _ _
      rw [Int.one_mul]
  rw [hEq]
  exact sylvesterInertia_diagSignConj s (hermitianBlock A B) (isSymmetric_hermitianBlock hSym hSkew) hSign

/-- `hermitianBlock A B` is symmetric if and only if `A` is symmetric and `B` is skew-symmetric. -/
theorem isSymmetric_hermitianBlock_iff {k : Nat} (A B : IntMat k) :
    IsSymmetric (hermitianBlock A B) ↔ IsSymmetric A ∧ IsSkewSymmetric B := by
  constructor
  · intro hSym
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have h := hSym ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
      rw [get_hermitianBlock_ll, get_hermitianBlock_ll] at h
      exact h
    · have h := hSym ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
      rw [get_hermitianBlock_rl, get_hermitianBlock_lr] at h
      exact h
  · rintro ⟨hSym, hSkew⟩
    exact isSymmetric_hermitianBlock hSym hSkew

/-- Entrywise negation of `hermitianBlock A B` equals `hermitianBlock A.neg B.neg`. -/
theorem hermitianBlock_neg {k : Nat} (A B : IntMat k) :
    (hermitianBlock A B).neg = hermitianBlock A.neg B.neg := by
  refine IntMat.ext (fun i j => ?_)
  rw [IntMat.get_neg]
  unfold hermitianBlock
  rw [IntMat.get_ofFn, IntMat.get_ofFn]
  cases Nat.decLt i.val k with
  | isTrue hi =>
      cases Nat.decLt j.val k with
      | isTrue hj =>
          rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi, dite_eq_left hj, IntMat.get_neg]
      | isFalse hj =>
          rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi, dite_eq_right hj, IntMat.get_neg]
  | isFalse hi =>
      cases Nat.decLt j.val k with
      | isTrue hj =>
          rw [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi, dite_eq_left hj, IntMat.get_neg]
      | isFalse hj =>
          rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi, dite_eq_right hj, IntMat.get_neg]

/-- Scalar multiplication commutes with `hermitianBlock`. -/
theorem hermitianBlock_scale {k : Nat} (c : Int) (A B : IntMat k) :
    (hermitianBlock A B).scale c = hermitianBlock (A.scale c) (B.scale c) := by
  refine IntMat.ext (fun i j => ?_)
  rw [IntMat.get_scale]
  unfold hermitianBlock
  rw [IntMat.get_ofFn, IntMat.get_ofFn]
  cases Nat.decLt i.val k with
  | isTrue hi =>
      cases Nat.decLt j.val k with
      | isTrue hj =>
          rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi, dite_eq_left hj, IntMat.get_scale]
      | isFalse hj =>
          rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi, dite_eq_right hj, IntMat.get_scale,
              Arithmetic.mul_neg]
  | isFalse hi =>
      cases Nat.decLt j.val k with
      | isTrue hj =>
          rw [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi, dite_eq_left hj, IntMat.get_scale]
      | isFalse hj =>
          rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi, dite_eq_right hj, IntMat.get_scale]

/-- Negating both blocks of a Hermitian real-block matrix flips its Sylvester inertia. -/
theorem sylvesterInertia_hermitianBlock_neg {k : Nat} (A B : IntMat k)
    (hSym : IsSymmetric A) (hSkew : IsSkewSymmetric B) :
    sylvesterInertia (hermitianBlock A.neg B.neg) =
      (sylvesterInertia (hermitianBlock A B)).flip := by
  rw [← hermitianBlock_neg]
  exact sylvesterInertia_neg _ (isSymmetric_hermitianBlock hSym hSkew)

/-- Negating only the symmetric block `A ↦ -A` flips Sylvester inertia (combining negation with
conjugation invariance `B ↦ -B`). -/
theorem sylvesterInertia_hermitianBlock_neg_sym {k : Nat} (A B : IntMat k)
    (hSym : IsSymmetric A) (hSkew : IsSkewSymmetric B) :
    sylvesterInertia (hermitianBlock A.neg B) =
      (sylvesterInertia (hermitianBlock A B)).flip := by
  have hSymNeg : IsSymmetric A.neg := fun i j => by
    rw [IntMat.get_neg, IntMat.get_neg, hSym i j]
  have hConj := sylvesterInertia_hermitianBlock_conj A.neg B hSymNeg hSkew
  rw [← hConj]
  exact sylvesterInertia_hermitianBlock_neg A B hSym hSkew

/-- A purely skew-Hermitian real-block matrix (`A = 0`) has balanced inertia (`pos = neg`) and
identically zero signature. -/
theorem sylvesterInertia_hermitianBlock_zero_sym {k : Nat} (B : IntMat k)
    (hSkew : IsSkewSymmetric B) :
    sylvesterInertia (hermitianBlock (IntMat.zero k) B) =
      (sylvesterInertia (hermitianBlock (IntMat.zero k) B)).flip := by
  have hZNeg : (IntMat.zero k).neg = IntMat.zero k := IntMat.ext (fun i j => by
    rw [IntMat.get_neg, IntMat.get_zero]; rfl)
  have h := sylvesterInertia_hermitianBlock_neg_sym (IntMat.zero k) B (isSymmetric_zero k) hSkew
  rw [hZNeg] at h
  exact h

/-- A purely skew-Hermitian real-block matrix (`A = 0`) has zero signature. -/
theorem matrixSignature_hermitianBlock_zero_sym {k : Nat} (B : IntMat k)
    (hSkew : IsSkewSymmetric B) :
    matrixSignature (hermitianBlock (IntMat.zero k) B) = 0 := by
  have hEq := sylvesterInertia_hermitianBlock_zero_sym B hSkew
  have hPosNeg : (sylvesterInertia (hermitianBlock (IntMat.zero k) B)).pos =
      (sylvesterInertia (hermitianBlock (IntMat.zero k) B)).neg :=
    congrArg Inertia.pos hEq
  unfold matrixSignature
  dsimp only
  rw [hPosNeg]
  omega0

/-- Positive scalar homogeneity for Hermitian real-block Sylvester inertia (`0 < c`). -/
theorem sylvesterInertia_hermitianBlock_scale_pos {k : Nat} (c : Int) (hc : 0 < c)
    (A B : IntMat k) (hSym : IsSymmetric A) (hSkew : IsSkewSymmetric B) :
    sylvesterInertia (hermitianBlock (A.scale c) (B.scale c)) =
      sylvesterInertia (hermitianBlock A B) := by
  rw [← hermitianBlock_scale]
  exact sylvesterInertia_scale_pos c hc _ (isSymmetric_hermitianBlock hSym hSkew)

/-- Negative scalar scaling (`c < 0`) flips Hermitian real-block Sylvester inertia. -/
theorem sylvesterInertia_hermitianBlock_scale_neg {k : Nat} (c : Int) (hc : c < 0)
    (A B : IntMat k) (hSym : IsSymmetric A) (hSkew : IsSkewSymmetric B) :
    sylvesterInertia (hermitianBlock (A.scale c) (B.scale c)) =
      (sylvesterInertia (hermitianBlock A B)).flip := by
  have hPos : 0 < -c := by omega0
  have hEq : hermitianBlock (A.scale c) (B.scale c) =
      ((hermitianBlock A B).scale (-c)).neg := by
    rw [← hermitianBlock_scale]
    refine IntMat.ext (fun i j => ?_)
    rw [IntMat.get_scale, IntMat.get_neg, IntMat.get_scale, Arithmetic.neg_mul]
    omega0
  rw [hEq, sylvesterInertia_neg _ (isSymmetric_scale (-c) (isSymmetric_hermitianBlock hSym hSkew)),
      sylvesterInertia_scale_pos (-c) hPos _ (isSymmetric_hermitianBlock hSym hSkew)]

/-- When the skew part vanishes (`B = 0`), `hermitianBlock A 0 = A ⊕ A` has exactly doubled
Sylvester inertia. -/
theorem sylvesterInertia_hermitianBlock_zero_skew {k : Nat} (A : IntMat k) (hSym : IsSymmetric A) :
    sylvesterInertia (hermitianBlock A (IntMat.zero k)) =
      ⟨2 * (sylvesterInertia A).pos,
       2 * (sylvesterInertia A).neg,
       2 * (sylvesterInertia A).nullity⟩ := by
  have hEq : hermitianBlock A (IntMat.zero k) = IntMat.blockDiag A A := by
    refine IntMat.ext (fun i j => ?_)
    unfold hermitianBlock IntMat.blockDiag
    rw [IntMat.get_ofFn, IntMat.get_ofFn]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · repeat rw [dite_eq_left hi]
      repeat rw [dite_eq_left hj]
    · repeat rw [dite_eq_left hi]
      repeat rw [dite_eq_right hj]
      rw [IntMat.get_zero]; rfl
    · repeat rw [dite_eq_right hi]
      repeat rw [dite_eq_left hj]
      rw [IntMat.get_zero]
    · repeat rw [dite_eq_right hi]
      repeat rw [dite_eq_right hj]
  rw [hEq, sylvesterInertia_blockDiag A A hSym hSym]
  have hp : (sylvesterInertia A).pos + (sylvesterInertia A).pos = 2 * (sylvesterInertia A).pos := by
    omega0
  have hn : (sylvesterInertia A).neg + (sylvesterInertia A).neg = 2 * (sylvesterInertia A).neg := by
    omega0
  have hz : (sylvesterInertia A).nullity + (sylvesterInertia A).nullity =
      2 * (sylvesterInertia A).nullity := by omega0
  rw [hp, hn, hz]

/-! ## Constructive even-inertia theorem for all Hermitian real-block matrices -/

/-- Pivot-at-0 Hermitian Schur step: if `A_{0, 0} = d ≠ 0`, `hermitianBlock A B` is integrally
congruent to `diag(d³, d³) ⊕ hermitianBlock A' B'` for symmetric `A'` and skew-symmetric `B'`. -/
private theorem hermitianBlock_pivot0 {m : Nat} (A B : IntMat (m + 1))
    (hSym : IsSymmetric A) (hSkew : IsSkewSymmetric B)
    (hd : A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ 0) :
    ∃ (A' B' : IntMat m), IsSymmetric A' ∧ IsSkewSymmetric B' ∧
      let d := A.get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
      let rest := sylvesterInertia (hermitianBlock A' B')
      sylvesterInertia (hermitianBlock A B) =
        if 0 < d then ⟨rest.pos + 2, rest.neg, rest.nullity⟩
        else ⟨rest.pos, rest.neg + 2, rest.nullity⟩ := by
  let z0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  let d : Int := A.get z0 z0
  have hB00 : B.get z0 z0 = 0 := isSkewSymmetric_diag_zero hSkew z0
  let A' : IntMat m := IntMat.ofFn (fun i j =>
    d * d * A.get i.succ j.succ -
      d * (A.get i.succ z0 * A.get z0 j.succ - B.get i.succ z0 * B.get z0 j.succ))
  let B' : IntMat m := IntMat.ofFn (fun i j =>
    d * d * B.get i.succ j.succ -
      d * (B.get i.succ z0 * A.get z0 j.succ + A.get i.succ z0 * B.get z0 j.succ))
  have hA'get : ∀ i j : Fin m, A'.get i j =
      d * d * A.get i.succ j.succ -
        d * (A.get i.succ z0 * A.get z0 j.succ - B.get i.succ z0 * B.get z0 j.succ) :=
    fun i j => IntMat.get_ofFn _ i j
  have hB'get : ∀ i j : Fin m, B'.get i j =
      d * d * B.get i.succ j.succ -
        d * (B.get i.succ z0 * A.get z0 j.succ + A.get i.succ z0 * B.get z0 j.succ) :=
    fun i j => IntMat.get_ofFn _ i j
  have hSym' : IsSymmetric A' := fun i j => by
    rw [hA'get i j, hA'get j i, hSym i.succ j.succ, hSym i.succ z0, hSym z0 j.succ,
        Arithmetic.mul_comm (A.get z0 i.succ) (A.get j.succ z0),
        hSkew i.succ z0, hSkew z0 j.succ, Arithmetic.neg_mul_neg,
        Arithmetic.mul_comm (B.get z0 i.succ) (B.get j.succ z0)]
  have hSkew' : IsSkewSymmetric B' := fun i j => by
    rw [hB'get i j, hB'get j i, hSkew i.succ j.succ, hSkew i.succ z0, hSkew z0 j.succ,
        hSym i.succ z0, hSym z0 j.succ, Arithmetic.mul_neg (d * d),
        Arithmetic.neg_mul (B.get z0 i.succ), Arithmetic.mul_neg (A.get z0 i.succ),
        Arithmetic.mul_comm (B.get z0 i.succ) (A.get j.succ z0),
        Arithmetic.mul_comm (A.get z0 i.succ) (B.get j.succ z0)]
    have hNegAdd : -(A.get j.succ z0 * B.get z0 i.succ) + -(B.get j.succ z0 * A.get z0 i.succ) =
        -(B.get j.succ z0 * A.get z0 i.succ + A.get j.succ z0 * B.get z0 i.succ) := by omega0
    rw [hNegAdd, Arithmetic.mul_neg]
    omega0
  refine ⟨A', B', hSym', hSkew', ?_⟩
  let d3 : Int := d * d * d
  let D2 : IntMat (1 + 1) := IntMat.blockDiag (IntMat.singleton d3) (IntMat.singleton d3)
  let T0 : IntMat ((1 + 1) + (m + m)) := IntMat.blockDiag D2 (hermitianBlock A' B')
  have hDim : (1 + 1) + (m + m) = (m + 1) + (m + 1) := by omega0
  let T : IntMat ((m + 1) + (m + 1)) := IntMat.ofFn (fun i j =>
    T0.get ⟨i.val, hDim.symm ▸ i.isLt⟩ ⟨j.val, hDim.symm ▸ j.isLt⟩)
  have hTget : ∀ i j : Fin ((m + 1) + (m + 1)),
      T.get i j = T0.get ⟨i.val, hDim.symm ▸ i.isLt⟩ ⟨j.val, hDim.symm ▸ j.isLt⟩ :=
    fun i j => IntMat.get_ofFn _ i j
  have hSymD2 : IsSymmetric D2 := isSymmetric_blockDiag (isSymmetric_singleton d3) (isSymmetric_singleton d3)
  have hSymT0 : IsSymmetric T0 := isSymmetric_blockDiag hSymD2 (isSymmetric_hermitianBlock hSym' hSkew')
  have hSymT : IsSymmetric T := fun i j => by
    rw [hTget i j, hTget j i]
    exact hSymT0 _ _
  -- Congruence matrix P where row i is the i-th basis vector of T inside ℤ^{(m+1)+(m+1)}.
  let P : Fin ((m + 1) + (m + 1)) → Fin ((m + 1) + (m + 1)) → Int := fun i r =>
    if h0 : i.val = 0 then (if r.val = 0 then d else 0)
    else if h1 : i.val = 1 then (if r.val = m + 1 then d else 0)
    else if hi : i.val < 2 + m then
      let a : Fin m := ⟨i.val - 2, by omega0⟩
      if r.val = 0 then -A.get z0 a.succ
      else if r.val = a.val + 1 then d
      else if r.val = m + 1 then -B.get z0 a.succ
      else 0
    else
      let a : Fin m := ⟨i.val - (2 + m), by have := i.isLt; omega0⟩
      if r.val = 0 then B.get z0 a.succ
      else if r.val = m + 1 then -A.get z0 a.succ
      else if r.val = (m + 1) + (a.val + 1) then d
      else 0
  -- Helper: evaluate ∑_r P i r * f r for each of the 4 row types of P.
  have hSum0 : ∀ f : Fin ((m + 1) + (m + 1)) → Int,
      sumFinInt (fun r => P ⟨0, by omega0⟩ r * f r) = d * f ⟨0, by omega0⟩ := fun f => by
    have h1 : sumFinInt (fun r : Fin ((m + 1) + (m + 1)) => P ⟨0, by omega0⟩ r * f r) =
        sumFinInt (fun r : Fin ((m + 1) + (m + 1)) =>
          if r.val = 0 then d * f ⟨0, by omega0⟩ else 0) :=
      sumFinInt_congr (fun r => by
        change (if r.val = 0 then d else 0) * f r = _
        cases decEq r.val 0 with
        | isTrue hEq =>
            have hFin : r = ⟨0, by omega0⟩ := Fin.ext hEq
            rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
        | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul])
    exact h1.trans (sumFinInt_single ⟨0, by omega0⟩ _)
  have hSum1 : ∀ f : Fin ((m + 1) + (m + 1)) → Int,
      sumFinInt (fun r => P ⟨1, by omega0⟩ r * f r) = d * f ⟨m + 1, by omega0⟩ := fun f => by
    have h1 : sumFinInt (fun r : Fin ((m + 1) + (m + 1)) => P ⟨1, by omega0⟩ r * f r) =
        sumFinInt (fun r : Fin ((m + 1) + (m + 1)) =>
          if r.val = m + 1 then d * f ⟨m + 1, by omega0⟩ else 0) :=
      sumFinInt_congr (fun r => by
        change (if r.val = m + 1 then d else 0) * f r = _
        cases decEq r.val (m + 1) with
        | isTrue hEq =>
            have hFin : r = ⟨m + 1, by omega0⟩ := Fin.ext hEq
            rw [ite_eq_left hEq, ite_eq_left hEq, hFin]
        | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul])
    exact h1.trans (sumFinInt_single ⟨m + 1, by omega0⟩ _)
  have hSumA : ∀ (a : Fin m) (f : Fin ((m + 1) + (m + 1)) → Int),
      sumFinInt (fun r => P ⟨2 + a.val, by have := a.isLt; omega0⟩ r * f r) =
        (-A.get z0 a.succ) * f ⟨0, by omega0⟩ +
        d * f ⟨a.val + 1, by have := a.isLt; omega0⟩ +
        (-B.get z0 a.succ) * f ⟨m + 1, by omega0⟩ := fun a f => by
    have h0 : 2 + a.val ≠ 0 := by omega0
    have h1 : 2 + a.val ≠ 1 := by omega0
    have hLt : 2 + a.val < 2 + m := by have := a.isLt; omega0
    have hSub : (⟨2 + a.val - 2, by omega0⟩ : Fin m) = a := Fin.ext (show 2 + a.val - 2 = a.val by omega0)
    rw [sumFinInt_split, sumFinInt_succ_eq, sumFinInt_succ_eq]
    have ht0 : P ⟨2 + a.val, by have := a.isLt; omega0⟩ ⟨0, by omega0⟩ = -A.get z0 a.succ := by
      change (if h0' : 2 + a.val = 0 then _ else if h1' : 2 + a.val = 1 then _ else
        if hi : 2 + a.val < 2 + m then
          if (0 : Nat) = 0 then -A.get z0 (⟨2 + a.val - 2, _⟩ : Fin m).succ else _ else _) = _
      rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left hLt, ite_eq_left rfl, hSub]
    have ht1 : P ⟨2 + a.val, by have := a.isLt; omega0⟩ ⟨m + 1, by omega0⟩ = -B.get z0 a.succ := by
      have haNe : m + 1 ≠ a.val + 1 := by have := a.isLt; omega0
      have hmNe : m + 1 ≠ 0 := by omega0
      change (if h0' : 2 + a.val = 0 then _ else if h1' : 2 + a.val = 1 then _ else
        if hi : 2 + a.val < 2 + m then
          if m + 1 = 0 then _ else if m + 1 = (⟨2 + a.val - 2, _⟩ : Fin m).val + 1 then _
          else if m + 1 = m + 1 then -B.get z0 (⟨2 + a.val - 2, _⟩ : Fin m).succ else _ else _) = _
      rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left hLt, hSub,
          ite_eq_right hmNe, ite_eq_right haNe, ite_eq_left rfl]
    have hTopRest : sumFinInt (fun r : Fin m =>
        P ⟨2 + a.val, by have := a.isLt; omega0⟩ ⟨r.val + 1, by have := r.isLt; omega0⟩ *
          f ⟨r.val + 1, by have := r.isLt; omega0⟩) =
        d * f ⟨a.val + 1, by have := a.isLt; omega0⟩ := by
      have hS : sumFinInt (fun r : Fin m =>
          P ⟨2 + a.val, by have := a.isLt; omega0⟩ ⟨r.val + 1, by have := r.isLt; omega0⟩ *
            f ⟨r.val + 1, by have := r.isLt; omega0⟩) =
          sumFinInt (fun r : Fin m =>
            if r.val = a.val then d * f ⟨a.val + 1, by have := a.isLt; omega0⟩ else 0) :=
        sumFinInt_congr (fun r => by
          have hr0 : r.val + 1 ≠ 0 := by omega0
          have hrm : r.val + 1 ≠ m + 1 := by have := r.isLt; omega0
          change (if h0' : 2 + a.val = 0 then _ else if h1' : 2 + a.val = 1 then _ else
            if hi : 2 + a.val < 2 + m then
              if r.val + 1 = 0 then _
              else if r.val + 1 = (⟨2 + a.val - 2, _⟩ : Fin m).val + 1 then d
              else if r.val + 1 = m + 1 then _ else 0 else _) * _ = _
          rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left hLt, hSub, ite_eq_right hr0]
          cases decEq r.val a.val with
          | isTrue hEq =>
              have hEq1 : r.val + 1 = a.val + 1 := by omega0
              have hFin : (⟨r.val + 1, by have := r.isLt; omega0⟩ : Fin ((m + 1) + (m + 1))) =
                  ⟨a.val + 1, by have := a.isLt; omega0⟩ := Fin.ext hEq1
              rw [ite_eq_left hEq1, ite_eq_left hEq, hFin]
          | isFalse hNe =>
              have hNe1 : r.val + 1 ≠ a.val + 1 := by omega0
              rw [ite_eq_right hNe1, ite_eq_right hrm, ite_eq_right hNe, Arithmetic.zero_mul])
      exact hS.trans (sumFinInt_single a _)
    have hBotRest : sumFinInt (fun r : Fin m =>
        P ⟨2 + a.val, by have := a.isLt; omega0⟩ ⟨(m + 1) + (r.val + 1), by have := r.isLt; omega0⟩ *
          f ⟨(m + 1) + (r.val + 1), by have := r.isLt; omega0⟩) = 0 :=
      (sumFinInt_congr (fun r => by
        have hr0 : (m + 1) + (r.val + 1) ≠ 0 := by omega0
        have hra : (m + 1) + (r.val + 1) ≠ a.val + 1 := by have := a.isLt; omega0
        have hrm : (m + 1) + (r.val + 1) ≠ m + 1 := by omega0
        change (if h0' : 2 + a.val = 0 then _ else if h1' : 2 + a.val = 1 then _ else
          if hi : 2 + a.val < 2 + m then
            if (m + 1) + (r.val + 1) = 0 then _
            else if (m + 1) + (r.val + 1) = (⟨2 + a.val - 2, _⟩ : Fin m).val + 1 then _
            else if (m + 1) + (r.val + 1) = m + 1 then _ else 0 else _) * _ = 0
        rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left hLt, hSub,
            ite_eq_right hr0, ite_eq_right hra, ite_eq_right hrm, Arithmetic.zero_mul])).trans
        sumFinInt_zero
    change P ⟨2 + a.val, _⟩ ⟨0, _⟩ * f ⟨0, _⟩ +
        sumFinInt (fun r : Fin m => P ⟨2 + a.val, _⟩ ⟨r.val + 1, _⟩ * f ⟨r.val + 1, _⟩) +
      (P ⟨2 + a.val, _⟩ ⟨m + 1, _⟩ * f ⟨m + 1, _⟩ +
        sumFinInt (fun r : Fin m =>
          P ⟨2 + a.val, _⟩ ⟨(m + 1) + (r.val + 1), _⟩ * f ⟨(m + 1) + (r.val + 1), _⟩)) = _
    rw [ht0, ht1, hTopRest, hBotRest, Int.add_zero]
  have hSumB : ∀ (a : Fin m) (f : Fin ((m + 1) + (m + 1)) → Int),
      sumFinInt (fun r => P ⟨2 + m + a.val, by have := a.isLt; omega0⟩ r * f r) =
        B.get z0 a.succ * f ⟨0, by omega0⟩ +
        (-A.get z0 a.succ) * f ⟨m + 1, by omega0⟩ +
        d * f ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ := fun a f => by
    have h0 : 2 + m + a.val ≠ 0 := by omega0
    have h1 : 2 + m + a.val ≠ 1 := by omega0
    have hNotLt : ¬ (2 + m + a.val < 2 + m) := by omega0
    have hSub : (⟨2 + m + a.val - (2 + m), by have := a.isLt; omega0⟩ : Fin m) = a :=
      Fin.ext (show 2 + m + a.val - (2 + m) = a.val by omega0)
    rw [sumFinInt_split, sumFinInt_succ_eq, sumFinInt_succ_eq]
    have ht0 : P ⟨2 + m + a.val, by have := a.isLt; omega0⟩ ⟨0, by omega0⟩ = B.get z0 a.succ := by
      change (if h0' : 2 + m + a.val = 0 then _ else if h1' : 2 + m + a.val = 1 then _ else
        if hi : 2 + m + a.val < 2 + m then _ else
          if (0 : Nat) = 0 then B.get z0 (⟨2 + m + a.val - (2 + m), _⟩ : Fin m).succ else _) = _
      rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right hNotLt, ite_eq_left rfl, hSub]
    have ht1 : P ⟨2 + m + a.val, by have := a.isLt; omega0⟩ ⟨m + 1, by omega0⟩ = -A.get z0 a.succ := by
      have hmNe : m + 1 ≠ 0 := by omega0
      change (if h0' : 2 + m + a.val = 0 then _ else if h1' : 2 + m + a.val = 1 then _ else
        if hi : 2 + m + a.val < 2 + m then _ else
          if m + 1 = 0 then _ else if m + 1 = m + 1 then
            -A.get z0 (⟨2 + m + a.val - (2 + m), _⟩ : Fin m).succ else _) = _
      rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right hNotLt, ite_eq_right hmNe,
          ite_eq_left rfl, hSub]
    have hTopRest : sumFinInt (fun r : Fin m =>
        P ⟨2 + m + a.val, by have := a.isLt; omega0⟩ ⟨r.val + 1, by have := r.isLt; omega0⟩ *
          f ⟨r.val + 1, by have := r.isLt; omega0⟩) = 0 :=
      (sumFinInt_congr (fun r => by
        have hr0 : r.val + 1 ≠ 0 := by omega0
        have hrm : r.val + 1 ≠ m + 1 := by have := r.isLt; omega0
        have hra : r.val + 1 ≠ (m + 1) + (a.val + 1) := by have := r.isLt; omega0
        change (if h0' : 2 + m + a.val = 0 then _ else if h1' : 2 + m + a.val = 1 then _ else
          if hi : 2 + m + a.val < 2 + m then _ else
            if r.val + 1 = 0 then _ else if r.val + 1 = m + 1 then _
            else if r.val + 1 = (m + 1) + ((⟨2 + m + a.val - (2 + m), _⟩ : Fin m).val + 1) then _
            else 0) * _ = 0
        rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right hNotLt, hSub,
            ite_eq_right hr0, ite_eq_right hrm, ite_eq_right hra, Arithmetic.zero_mul])).trans
        sumFinInt_zero
    have hBotRest : sumFinInt (fun r : Fin m =>
        P ⟨2 + m + a.val, by have := a.isLt; omega0⟩
          ⟨(m + 1) + (r.val + 1), by have := r.isLt; omega0⟩ *
          f ⟨(m + 1) + (r.val + 1), by have := r.isLt; omega0⟩) =
        d * f ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ := by
      have hS : sumFinInt (fun r : Fin m =>
          P ⟨2 + m + a.val, by have := a.isLt; omega0⟩
            ⟨(m + 1) + (r.val + 1), by have := r.isLt; omega0⟩ *
            f ⟨(m + 1) + (r.val + 1), by have := r.isLt; omega0⟩) =
          sumFinInt (fun r : Fin m =>
            if r.val = a.val then d * f ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ else 0) :=
        sumFinInt_congr (fun r => by
          have hr0 : (m + 1) + (r.val + 1) ≠ 0 := by omega0
          have hrm : (m + 1) + (r.val + 1) ≠ m + 1 := by omega0
          change (if h0' : 2 + m + a.val = 0 then _ else if h1' : 2 + m + a.val = 1 then _ else
            if hi : 2 + m + a.val < 2 + m then _ else
              if (m + 1) + (r.val + 1) = 0 then _
              else if (m + 1) + (r.val + 1) = m + 1 then _
              else if (m + 1) + (r.val + 1) =
                (m + 1) + ((⟨2 + m + a.val - (2 + m), _⟩ : Fin m).val + 1) then d else 0) * _ = _
          rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right hNotLt, hSub,
              ite_eq_right hr0, ite_eq_right hrm]
          cases decEq r.val a.val with
          | isTrue hEq =>
              have hEq1 : (m + 1) + (r.val + 1) = (m + 1) + (a.val + 1) := by omega0
              have hFin : (⟨(m + 1) + (r.val + 1), by have := r.isLt; omega0⟩ :
                  Fin ((m + 1) + (m + 1))) = ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ :=
                Fin.ext hEq1
              rw [ite_eq_left hEq1, ite_eq_left hEq, hFin]
          | isFalse hNe =>
              have hNe1 : (m + 1) + (r.val + 1) ≠ (m + 1) + (a.val + 1) := by omega0
              rw [ite_eq_right hNe1, ite_eq_right hNe, Arithmetic.zero_mul])
      exact hS.trans (sumFinInt_single a _)
    change P ⟨2 + m + a.val, _⟩ ⟨0, _⟩ * f ⟨0, _⟩ +
        sumFinInt (fun r : Fin m => P ⟨2 + m + a.val, _⟩ ⟨r.val + 1, _⟩ * f ⟨r.val + 1, _⟩) +
      (P ⟨2 + m + a.val, _⟩ ⟨m + 1, _⟩ * f ⟨m + 1, _⟩ +
        sumFinInt (fun r : Fin m =>
          P ⟨2 + m + a.val, _⟩ ⟨(m + 1) + (r.val + 1), _⟩ * f ⟨(m + 1) + (r.val + 1), _⟩)) = _
    rw [ht0, ht1, hTopRest, hBotRest, Int.add_zero]
    omega0
  -- Prove injectivity of P.
  have hInjP : ∀ x : Fin ((m + 1) + (m + 1)) → Int,
      (∀ r : Fin ((m + 1) + (m + 1)), sumFinInt (fun j => P j r * x j) = 0) →
      ∀ j : Fin ((m + 1) + (m + 1)), x j = 0 := by
    intro x hZero
    have hSplitSum : ∀ g : Fin ((m + 1) + (m + 1)) → Int,
        sumFinInt g = g ⟨0, by omega0⟩ + g ⟨1, by omega0⟩ +
          sumFinInt (fun a : Fin m => g ⟨2 + a.val, by have := a.isLt; omega0⟩) +
          sumFinInt (fun a : Fin m => g ⟨2 + m + a.val, by have := a.isLt; omega0⟩) := by
      intro g
      rw [← sumFinInt_cast hDim g, sumFinInt_split, sumFinInt_split, sumFinInt_split]
      have hL0 : sumFinInt (fun i : Fin 1 => g ⟨i.val, by have := i.isLt; omega0⟩) =
          g ⟨0, by omega0⟩ := by
        change g ⟨0, by omega0⟩ + 0 = g ⟨0, by omega0⟩; omega0
      have hL1 : sumFinInt (fun i : Fin 1 => g ⟨1 + i.val, by have := i.isLt; omega0⟩) =
          g ⟨1, by omega0⟩ := by
        change g ⟨1, by omega0⟩ + 0 = g ⟨1, by omega0⟩; omega0
      have hRA : sumFinInt (fun a : Fin m => g ⟨(1 + 1) + a.val, by have := a.isLt; omega0⟩) =
          sumFinInt (fun a : Fin m => g ⟨2 + a.val, by have := a.isLt; omega0⟩) :=
        sumFinInt_congr (fun a => rfl)
      have hRB : sumFinInt (fun a : Fin m => g ⟨(1 + 1) + (m + a.val), by have := a.isLt; omega0⟩) =
          sumFinInt (fun a : Fin m => g ⟨2 + m + a.val, by have := a.isLt; omega0⟩) :=
        sumFinInt_congr (fun a => congrArg g (Fin.ext (show (1 + 1) + (m + a.val) = 2 + m + a.val by omega0)))
      rw [hL0, hL1, hRA, hRB]
      omega0
    have hXA : ∀ a : Fin m, x ⟨2 + a.val, by have := a.isLt; omega0⟩ = 0 := fun a => by
      have hr := hZero ⟨a.val + 1, by have := a.isLt; omega0⟩
      rw [hSplitSum] at hr
      have ha0 : a.val + 1 ≠ 0 := by omega0
      have ham : a.val + 1 ≠ m + 1 := by have := a.isLt; omega0
      have hP0 : P ⟨0, by omega0⟩ ⟨a.val + 1, by have := a.isLt; omega0⟩ = 0 := by
        change (if a.val + 1 = 0 then d else 0) = 0; rw [ite_eq_right ha0]
      have hP1 : P ⟨1, by omega0⟩ ⟨a.val + 1, by have := a.isLt; omega0⟩ = 0 := by
        change (if a.val + 1 = m + 1 then d else 0) = 0; rw [ite_eq_right ham]
      have hPA : sumFinInt (fun b : Fin m =>
          P ⟨2 + b.val, by have := b.isLt; omega0⟩ ⟨a.val + 1, by have := a.isLt; omega0⟩ *
            x ⟨2 + b.val, by have := b.isLt; omega0⟩) =
          d * x ⟨2 + a.val, by have := a.isLt; omega0⟩ := by
        have hS : sumFinInt (fun b : Fin m =>
            P ⟨2 + b.val, by have := b.isLt; omega0⟩ ⟨a.val + 1, by have := a.isLt; omega0⟩ *
              x ⟨2 + b.val, by have := b.isLt; omega0⟩) =
            sumFinInt (fun b : Fin m =>
              if b.val = a.val then d * x ⟨2 + a.val, by have := a.isLt; omega0⟩ else 0) :=
          sumFinInt_congr (fun b => by
            have hb0 : 2 + b.val ≠ 0 := by omega0
            have hb1 : 2 + b.val ≠ 1 := by omega0
            have hbLt : 2 + b.val < 2 + m := by have := b.isLt; omega0
            have hbSub : (⟨2 + b.val - 2, by omega0⟩ : Fin m) = b :=
              Fin.ext (show 2 + b.val - 2 = b.val by omega0)
            change (if h0' : 2 + b.val = 0 then _ else if h1' : 2 + b.val = 1 then _ else
              if hi : 2 + b.val < 2 + m then
                if a.val + 1 = 0 then _
                else if a.val + 1 = (⟨2 + b.val - 2, _⟩ : Fin m).val + 1 then d
                else if a.val + 1 = m + 1 then _ else 0 else _) * _ = _
            rw [dite_eq_right hb0, dite_eq_right hb1, dite_eq_left hbLt, hbSub, ite_eq_right ha0]
            cases decEq b.val a.val with
            | isTrue hEq =>
                have hEq1 : a.val + 1 = b.val + 1 := by omega0
                have hFin : (⟨2 + b.val, by have := b.isLt; omega0⟩ : Fin ((m + 1) + (m + 1))) =
                    ⟨2 + a.val, by have := a.isLt; omega0⟩ := Fin.ext (show 2 + b.val = 2 + a.val by omega0)
                rw [ite_eq_left hEq1, ite_eq_left hEq, hFin]
            | isFalse hNe =>
                have hNe1 : a.val + 1 ≠ b.val + 1 := by omega0
                rw [ite_eq_right hNe1, ite_eq_right ham, ite_eq_right hNe, Arithmetic.zero_mul])
        exact hS.trans (sumFinInt_single a _)
      have hPB : sumFinInt (fun b : Fin m =>
          P ⟨2 + m + b.val, by have := b.isLt; omega0⟩ ⟨a.val + 1, by have := a.isLt; omega0⟩ *
            x ⟨2 + m + b.val, by have := b.isLt; omega0⟩) = 0 :=
        (sumFinInt_congr (fun b => by
          have hb0 : 2 + m + b.val ≠ 0 := by omega0
          have hb1 : 2 + m + b.val ≠ 1 := by omega0
          have hbNotLt : ¬ (2 + m + b.val < 2 + m) := by omega0
          have hba : a.val + 1 ≠ (m + 1) + (b.val + 1) := by have := a.isLt; omega0
          have hbSub : (⟨2 + m + b.val - (2 + m), by have := b.isLt; omega0⟩ : Fin m) = b :=
            Fin.ext (show 2 + m + b.val - (2 + m) = b.val by omega0)
          change (if h0' : 2 + m + b.val = 0 then _ else if h1' : 2 + m + b.val = 1 then _ else
            if hi : 2 + m + b.val < 2 + m then _ else
              if a.val + 1 = 0 then _ else if a.val + 1 = m + 1 then _
              else if a.val + 1 = (m + 1) + ((⟨2 + m + b.val - (2 + m), _⟩ : Fin m).val + 1) then _
              else 0) * _ = 0
          rw [dite_eq_right hb0, dite_eq_right hb1, dite_eq_right hbNotLt, hbSub,
              ite_eq_right ha0, ite_eq_right ham, ite_eq_right hba, Arithmetic.zero_mul])).trans
          sumFinInt_zero
      rw [hP0, hP1, Arithmetic.zero_mul, Arithmetic.zero_mul, hPA, hPB] at hr
      have hMul0 : d * x ⟨2 + a.val, by have := a.isLt; omega0⟩ = 0 := by omega0
      exact match Arithmetic.eq_zero_of_mul_eq_zero hMul0 with
        | Or.inl h => False.elim (hd h)
        | Or.inr h => h
    have hXB : ∀ a : Fin m, x ⟨2 + m + a.val, by have := a.isLt; omega0⟩ = 0 := fun a => by
      have hr := hZero ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩
      rw [hSplitSum] at hr
      have ha0 : (m + 1) + (a.val + 1) ≠ 0 := by omega0
      have ham : (m + 1) + (a.val + 1) ≠ m + 1 := by omega0
      have hP0 : P ⟨0, by omega0⟩ ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ = 0 := by
        change (if (m + 1) + (a.val + 1) = 0 then d else 0) = 0; rw [ite_eq_right ha0]
      have hP1 : P ⟨1, by omega0⟩ ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ = 0 := by
        change (if (m + 1) + (a.val + 1) = m + 1 then d else 0) = 0; rw [ite_eq_right ham]
      have hPA : sumFinInt (fun b : Fin m =>
          P ⟨2 + b.val, by have := b.isLt; omega0⟩
            ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ *
            x ⟨2 + b.val, by have := b.isLt; omega0⟩) = 0 :=
        (sumFinInt_congr (fun b => by rw [hXA b, Int.mul_zero])).trans sumFinInt_zero
      have hPB : sumFinInt (fun b : Fin m =>
          P ⟨2 + m + b.val, by have := b.isLt; omega0⟩
            ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ *
            x ⟨2 + m + b.val, by have := b.isLt; omega0⟩) =
          d * x ⟨2 + m + a.val, by have := a.isLt; omega0⟩ := by
        have hS : sumFinInt (fun b : Fin m =>
            P ⟨2 + m + b.val, by have := b.isLt; omega0⟩
              ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ *
              x ⟨2 + m + b.val, by have := b.isLt; omega0⟩) =
            sumFinInt (fun b : Fin m =>
              if b.val = a.val then d * x ⟨2 + m + a.val, by have := a.isLt; omega0⟩ else 0) :=
          sumFinInt_congr (fun b => by
            have hb0 : 2 + m + b.val ≠ 0 := by omega0
            have hb1 : 2 + m + b.val ≠ 1 := by omega0
            have hbNotLt : ¬ (2 + m + b.val < 2 + m) := by omega0
            have hbSub : (⟨2 + m + b.val - (2 + m), by have := b.isLt; omega0⟩ : Fin m) = b :=
              Fin.ext (show 2 + m + b.val - (2 + m) = b.val by omega0)
            change (if h0' : 2 + m + b.val = 0 then _ else if h1' : 2 + m + b.val = 1 then _ else
              if hi : 2 + m + b.val < 2 + m then _ else
                if (m + 1) + (a.val + 1) = 0 then _
                else if (m + 1) + (a.val + 1) = m + 1 then _
                else if (m + 1) + (a.val + 1) =
                  (m + 1) + ((⟨2 + m + b.val - (2 + m), _⟩ : Fin m).val + 1) then d else 0) * _ = _
            rw [dite_eq_right hb0, dite_eq_right hb1, dite_eq_right hbNotLt, hbSub,
                ite_eq_right ha0, ite_eq_right ham]
            cases decEq b.val a.val with
            | isTrue hEq =>
                have hEq1 : (m + 1) + (a.val + 1) = (m + 1) + (b.val + 1) := by omega0
                have hFin : (⟨2 + m + b.val, by have := b.isLt; omega0⟩ : Fin ((m + 1) + (m + 1))) =
                    ⟨2 + m + a.val, by have := a.isLt; omega0⟩ :=
                  Fin.ext (show 2 + m + b.val = 2 + m + a.val by omega0)
                rw [ite_eq_left hEq1, ite_eq_left hEq, hFin]
            | isFalse hNe =>
                have hNe1 : (m + 1) + (a.val + 1) ≠ (m + 1) + (b.val + 1) := by omega0
                rw [ite_eq_right hNe1, ite_eq_right hNe, Arithmetic.zero_mul])
        exact hS.trans (sumFinInt_single a _)
      rw [hP0, hP1, Arithmetic.zero_mul, Arithmetic.zero_mul, hPA, hPB] at hr
      have hMul0 : d * x ⟨2 + m + a.val, by have := a.isLt; omega0⟩ = 0 := by omega0
      exact match Arithmetic.eq_zero_of_mul_eq_zero hMul0 with
        | Or.inl h => False.elim (hd h)
        | Or.inr h => h
    have hX0 : x ⟨0, by omega0⟩ = 0 := by
      have hr := hZero ⟨0, by omega0⟩
      rw [hSplitSum] at hr
      have hPA : sumFinInt (fun b : Fin m =>
          P ⟨2 + b.val, by have := b.isLt; omega0⟩ ⟨0, by omega0⟩ *
            x ⟨2 + b.val, by have := b.isLt; omega0⟩) = 0 :=
        (sumFinInt_congr (fun b => by rw [hXA b, Int.mul_zero])).trans sumFinInt_zero
      have hPB : sumFinInt (fun b : Fin m =>
          P ⟨2 + m + b.val, by have := b.isLt; omega0⟩ ⟨0, by omega0⟩ *
            x ⟨2 + m + b.val, by have := b.isLt; omega0⟩) = 0 :=
        (sumFinInt_congr (fun b => by rw [hXB b, Int.mul_zero])).trans sumFinInt_zero
      have hP0 : P ⟨0, by omega0⟩ ⟨0, by omega0⟩ = d := rfl
      have hP1 : P ⟨1, by omega0⟩ ⟨0, by omega0⟩ = 0 := by
        have h0m : (0 : Nat) ≠ m + 1 := by omega0
        change (if (0 : Nat) = m + 1 then d else 0) = 0; rw [ite_eq_right h0m]
      rw [hP0, hP1, Arithmetic.zero_mul, hPA, hPB] at hr
      have hMul0 : d * x ⟨0, by omega0⟩ = 0 := by omega0
      exact match Arithmetic.eq_zero_of_mul_eq_zero hMul0 with
        | Or.inl h => False.elim (hd h)
        | Or.inr h => h
    have hX1 : x ⟨1, by omega0⟩ = 0 := by
      have hr := hZero ⟨m + 1, by omega0⟩
      rw [hSplitSum] at hr
      have hPA : sumFinInt (fun b : Fin m =>
          P ⟨2 + b.val, by have := b.isLt; omega0⟩ ⟨m + 1, by omega0⟩ *
            x ⟨2 + b.val, by have := b.isLt; omega0⟩) = 0 :=
        (sumFinInt_congr (fun b => by rw [hXA b, Int.mul_zero])).trans sumFinInt_zero
      have hPB : sumFinInt (fun b : Fin m =>
          P ⟨2 + m + b.val, by have := b.isLt; omega0⟩ ⟨m + 1, by omega0⟩ *
            x ⟨2 + m + b.val, by have := b.isLt; omega0⟩) = 0 :=
        (sumFinInt_congr (fun b => by rw [hXB b, Int.mul_zero])).trans sumFinInt_zero
      have hP0 : P ⟨0, by omega0⟩ ⟨m + 1, by omega0⟩ = 0 := by
        have hm0 : m + 1 ≠ 0 := by omega0
        change (if m + 1 = 0 then d else 0) = 0; rw [ite_eq_right hm0]
      have hP1 : P ⟨1, by omega0⟩ ⟨m + 1, by omega0⟩ = d := by
        change (if m + 1 = m + 1 then d else 0) = d; rw [ite_eq_left rfl]
      rw [hP0, hP1, Arithmetic.zero_mul, hPA, hPB] at hr
      have hMul0 : d * x ⟨1, by omega0⟩ = 0 := by omega0
      exact match Arithmetic.eq_zero_of_mul_eq_zero hMul0 with
        | Or.inl h => False.elim (hd h)
        | Or.inr h => h
    intro j
    by_cases hj0 : j.val = 0
    · have hFin : j = ⟨0, by omega0⟩ := Fin.ext hj0; rw [hFin]; exact hX0
    · by_cases hj1 : j.val = 1
      · have hFin : j = ⟨1, by omega0⟩ := Fin.ext hj1; rw [hFin]; exact hX1
      · by_cases hjA : j.val < 2 + m
        · let a : Fin m := ⟨j.val - 2, by omega0⟩
          have hFin : j = ⟨2 + a.val, by have := a.isLt; omega0⟩ :=
            Fin.ext (show j.val = 2 + (j.val - 2) by omega0)
          rw [hFin]; exact hXA a
        · let a : Fin m := ⟨j.val - (2 + m), by have := j.isLt; omega0⟩
          have hFin : j = ⟨2 + m + a.val, by have := a.isLt; omega0⟩ :=
            Fin.ext (show j.val = 2 + m + (j.val - (2 + m)) by omega0)
          rw [hFin]; exact hXB a
  -- Congruence equation: T = Pᵀ (hermitianBlock A B) P.
  let M := hermitianBlock A B
  have hM00 : M.get ⟨0, by omega0⟩ ⟨0, by omega0⟩ = d := get_hermitianBlock_ll A B z0 z0
  have hM0m : M.get ⟨0, by omega0⟩ ⟨m + 1, by omega0⟩ = 0 := by
    have h := get_hermitianBlock_lr A B z0 z0
    rw [hB00] at h; exact h
  have hMm0 : M.get ⟨m + 1, by omega0⟩ ⟨0, by omega0⟩ = 0 := by
    have h := get_hermitianBlock_rl A B z0 z0
    rw [hB00] at h; exact h
  have hMmm : M.get ⟨m + 1, by omega0⟩ ⟨m + 1, by omega0⟩ = d := get_hermitianBlock_rr A B z0 z0
  have hM0a : ∀ a : Fin m, M.get ⟨0, by omega0⟩ ⟨a.val + 1, by have := a.isLt; omega0⟩ = A.get z0 a.succ :=
    fun a => get_hermitianBlock_ll A B z0 a.succ
  have hMa0 : ∀ a : Fin m, M.get ⟨a.val + 1, by have := a.isLt; omega0⟩ ⟨0, by omega0⟩ = A.get a.succ z0 :=
    fun a => get_hermitianBlock_ll A B a.succ z0
  have hM0b : ∀ a : Fin m,
      M.get ⟨0, by omega0⟩ ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ = -B.get z0 a.succ :=
    fun a => get_hermitianBlock_lr A B z0 a.succ
  have hMb0 : ∀ a : Fin m,
      M.get ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ ⟨0, by omega0⟩ = B.get a.succ z0 :=
    fun a => get_hermitianBlock_rl A B a.succ z0
  have hMma : ∀ a : Fin m, M.get ⟨m + 1, by omega0⟩ ⟨a.val + 1, by have := a.isLt; omega0⟩ = B.get z0 a.succ :=
    fun a => get_hermitianBlock_rl A B z0 a.succ
  have hMam : ∀ a : Fin m, M.get ⟨a.val + 1, by have := a.isLt; omega0⟩ ⟨m + 1, by omega0⟩ = -B.get a.succ z0 :=
    fun a => get_hermitianBlock_lr A B a.succ z0
  have hMmb : ∀ a : Fin m,
      M.get ⟨m + 1, by omega0⟩ ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ = A.get z0 a.succ :=
    fun a => get_hermitianBlock_rr A B z0 a.succ
  have hMbm : ∀ a : Fin m,
      M.get ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ ⟨m + 1, by omega0⟩ = A.get a.succ z0 :=
    fun a => get_hermitianBlock_rr A B a.succ z0
  have hMll : ∀ a b : Fin m,
      M.get ⟨a.val + 1, by have := a.isLt; omega0⟩ ⟨b.val + 1, by have := b.isLt; omega0⟩ =
        A.get a.succ b.succ := fun a b => get_hermitianBlock_ll A B a.succ b.succ
  have hMlr : ∀ a b : Fin m,
      M.get ⟨a.val + 1, by have := a.isLt; omega0⟩ ⟨(m + 1) + (b.val + 1), by have := b.isLt; omega0⟩ =
        -B.get a.succ b.succ := fun a b => get_hermitianBlock_lr A B a.succ b.succ
  have hMrl : ∀ a b : Fin m,
      M.get ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ ⟨b.val + 1, by have := b.isLt; omega0⟩ =
        B.get a.succ b.succ := fun a b => get_hermitianBlock_rl A B a.succ b.succ
  have hMrr : ∀ a b : Fin m,
      M.get ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩
        ⟨(m + 1) + (b.val + 1), by have := b.isLt; omega0⟩ =
        A.get a.succ b.succ := fun a b => get_hermitianBlock_rr A B a.succ b.succ
  have hD2_01 : D2.get ⟨0, by omega0⟩ ⟨1, by omega0⟩ = 0 :=
    IntMat.get_blockDiag_lr (IntMat.singleton d3) (IntMat.singleton d3) ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
  have hD2_10 : D2.get ⟨1, by omega0⟩ ⟨0, by omega0⟩ = 0 :=
    IntMat.get_blockDiag_rl (IntMat.singleton d3) (IntMat.singleton d3) ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩
  have hD2_11 : D2.get ⟨1, by omega0⟩ ⟨1, by omega0⟩ = d3 :=
    (IntMat.get_blockDiag_rr (IntMat.singleton d3) (IntMat.singleton d3)
      ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩).trans (IntMat.get_ofFn _ _ _)
  -- Helper: evaluate ∑_c M.get r c * P j c for any r and j.
  have hInner : ∀ (i j : Fin ((m + 1) + (m + 1))),
      sumFinInt (fun r => sumFinInt (fun c => P i r * M.get r c * P j c)) =
        sumFinInt (fun r => P i r * sumFinInt (fun c => P j c * M.get r c)) := fun i j =>
    sumFinInt_congr (fun r => by
      rw [← sumFinInt_mul_left]
      exact sumFinInt_congr (fun c => by
        rw [Arithmetic.mul_assoc (P i r) (M.get r c) (P j c),
            Arithmetic.mul_comm (M.get r c) (P j c)]))
  have hCong : ∀ i j : Fin ((m + 1) + (m + 1)),
      T.get i j = sumFinInt (fun r => sumFinInt (fun c => P i r * M.get r c * P j c)) := by
    intro i j
    rw [hInner i j]
    -- Reduce to symmetric 4x4 block case split on (i, j).
    have hRow0 : ∀ c_idx : Fin ((m + 1) + (m + 1)),
        sumFinInt (fun r => P ⟨0, by omega0⟩ r * sumFinInt (fun c => P c_idx c * M.get r c)) =
        d * sumFinInt (fun c => P c_idx c * M.get ⟨0, by omega0⟩ c) := fun c_idx => hSum0 _
    have hRow1 : ∀ c_idx : Fin ((m + 1) + (m + 1)),
        sumFinInt (fun r => P ⟨1, by omega0⟩ r * sumFinInt (fun c => P c_idx c * M.get r c)) =
        d * sumFinInt (fun c => P c_idx c * M.get ⟨m + 1, by omega0⟩ c) := fun c_idx => hSum1 _
    have hCol0 : ∀ r : Fin ((m + 1) + (m + 1)),
        sumFinInt (fun c => P ⟨0, by omega0⟩ c * M.get r c) = d * M.get r ⟨0, by omega0⟩ :=
      fun r => hSum0 _
    have hCol1 : ∀ r : Fin ((m + 1) + (m + 1)),
        sumFinInt (fun c => P ⟨1, by omega0⟩ c * M.get r c) = d * M.get r ⟨m + 1, by omega0⟩ :=
      fun r => hSum1 _
    have hColA : ∀ (a : Fin m) (r : Fin ((m + 1) + (m + 1))),
        sumFinInt (fun c => P ⟨2 + a.val, by have := a.isLt; omega0⟩ c * M.get r c) =
          (-A.get z0 a.succ) * M.get r ⟨0, by omega0⟩ +
          d * M.get r ⟨a.val + 1, by have := a.isLt; omega0⟩ +
          (-B.get z0 a.succ) * M.get r ⟨m + 1, by omega0⟩ := fun a r => hSumA a _
    have hColB : ∀ (a : Fin m) (r : Fin ((m + 1) + (m + 1))),
        sumFinInt (fun c => P ⟨2 + m + a.val, by have := a.isLt; omega0⟩ c * M.get r c) =
          B.get z0 a.succ * M.get r ⟨0, by omega0⟩ +
          (-A.get z0 a.succ) * M.get r ⟨m + 1, by omega0⟩ +
          d * M.get r ⟨(m + 1) + (a.val + 1), by have := a.isLt; omega0⟩ := fun a r => hSumB a _
    by_cases hi0 : i.val = 0
    · have hiF : i = ⟨0, by omega0⟩ := Fin.ext hi0; rw [hiF, hRow0]
      by_cases hj0 : j.val = 0
      · have hjF : j = ⟨0, by omega0⟩ := Fin.ext hj0; rw [hjF, hTget, hCol0, hM00]
        rw [IntMat.get_blockDiag_ll D2 (hermitianBlock A' B') ⟨0, by omega0⟩ ⟨0, by omega0⟩,
            IntMat.get_blockDiag_ll (IntMat.singleton d3) (IntMat.singleton d3) ⟨0, by omega0⟩ ⟨0, by omega0⟩]
        unfold IntMat.singleton; rw [IntMat.get_ofFn]
        change d * d * d = d * (d * d)
        rw [Arithmetic.mul_assoc]
      · by_cases hj1 : j.val = 1
        · have hjF : j = ⟨1, by omega0⟩ := Fin.ext hj1; rw [hjF, hTget, hCol1, hM0m, Int.mul_zero, Int.mul_zero]
          rw [IntMat.get_blockDiag_ll D2 (hermitianBlock A' B') ⟨0, by omega0⟩ ⟨1, by omega0⟩, hD2_01]
        · by_cases hjA : j.val < 2 + m
          · let b : Fin m := ⟨j.val - 2, by omega0⟩
            have hjF : j = ⟨2 + b.val, by have := b.isLt; omega0⟩ :=
              Fin.ext (show j.val = 2 + (j.val - 2) by omega0)
            rw [hjF, hTget, hColA b, hM00, hM0a b, hM0m, Int.mul_zero, Int.add_zero,
                Arithmetic.neg_mul, Arithmetic.mul_comm (A.get z0 b.succ) d]
            have hZ : -(d * A.get z0 b.succ) + d * A.get z0 b.succ = 0 := by omega0
            rw [hZ, Int.mul_zero]
            exact IntMat.get_blockDiag_lr D2 (hermitianBlock A' B') ⟨0, by omega0⟩
              ⟨b.val, by have := b.isLt; omega0⟩
          · let b : Fin m := ⟨j.val - (2 + m), by have := j.isLt; omega0⟩
            have hjF : j = ⟨2 + m + b.val, by have := b.isLt; omega0⟩ :=
              Fin.ext (show j.val = 2 + m + (j.val - (2 + m)) by omega0)
            rw [hjF, hTget, hColB b, hM00, hM0m, hM0b b, Int.mul_zero, Int.add_zero,
                Arithmetic.mul_neg, Arithmetic.mul_comm (B.get z0 b.succ) d]
            have hZ : d * B.get z0 b.succ + -(d * B.get z0 b.succ) = 0 := by omega0
            rw [hZ, Int.mul_zero]
            have hIdx : (⟨2 + m + b.val, by have := b.isLt; omega0⟩ : Fin ((1 + 1) + (m + m))) =
                ⟨(1 + 1) + (m + b.val), by have := b.isLt; omega0⟩ :=
              Fin.ext (show 2 + m + b.val = (1 + 1) + (m + b.val) by omega0)
            rw [hIdx]
            exact IntMat.get_blockDiag_lr D2 (hermitianBlock A' B') ⟨0, by omega0⟩
              ⟨m + b.val, by have := b.isLt; omega0⟩
    · by_cases hi1 : i.val = 1
      · have hiF : i = ⟨1, by omega0⟩ := Fin.ext hi1; rw [hiF, hRow1]
        by_cases hj0 : j.val = 0
        · have hjF : j = ⟨0, by omega0⟩ := Fin.ext hj0; rw [hjF, hTget, hCol0, hMm0, Int.mul_zero, Int.mul_zero]
          rw [IntMat.get_blockDiag_ll D2 (hermitianBlock A' B') ⟨1, by omega0⟩ ⟨0, by omega0⟩, hD2_10]
        · by_cases hj1 : j.val = 1
          · have hjF : j = ⟨1, by omega0⟩ := Fin.ext hj1; rw [hjF, hTget, hCol1, hMmm]
            rw [IntMat.get_blockDiag_ll D2 (hermitianBlock A' B') ⟨1, by omega0⟩ ⟨1, by omega0⟩, hD2_11]
            change d * d * d = d * (d * d)
            rw [Arithmetic.mul_assoc]
          · by_cases hjA : j.val < 2 + m
            · let b : Fin m := ⟨j.val - 2, by omega0⟩
              have hjF : j = ⟨2 + b.val, by have := b.isLt; omega0⟩ :=
                Fin.ext (show j.val = 2 + (j.val - 2) by omega0)
              rw [hjF, hTget, hColA b, hMm0, hMma b, hMmm, Int.mul_zero, Arithmetic.zero_add,
                  Arithmetic.neg_mul, Arithmetic.mul_comm (B.get z0 b.succ) d]
              have hZ : d * B.get z0 b.succ + -(d * B.get z0 b.succ) = 0 := by omega0
              rw [hZ, Int.mul_zero]
              exact IntMat.get_blockDiag_lr D2 (hermitianBlock A' B') ⟨1, by omega0⟩
                ⟨b.val, by have := b.isLt; omega0⟩
            · let b : Fin m := ⟨j.val - (2 + m), by have := j.isLt; omega0⟩
              have hjF : j = ⟨2 + m + b.val, by have := b.isLt; omega0⟩ :=
                Fin.ext (show j.val = 2 + m + (j.val - (2 + m)) by omega0)
              rw [hjF, hTget, hColB b, hMm0, hMmm, hMmb b, Int.mul_zero, Arithmetic.zero_add,
                  Arithmetic.neg_mul, Arithmetic.mul_comm (A.get z0 b.succ) d]
              have hZ : -(d * A.get z0 b.succ) + d * A.get z0 b.succ = 0 := by omega0
              rw [hZ, Int.mul_zero]
              have hIdx : (⟨2 + m + b.val, by have := b.isLt; omega0⟩ : Fin ((1 + 1) + (m + m))) =
                  ⟨(1 + 1) + (m + b.val), by have := b.isLt; omega0⟩ :=
                Fin.ext (show 2 + m + b.val = (1 + 1) + (m + b.val) by omega0)
              rw [hIdx]
              exact IntMat.get_blockDiag_lr D2 (hermitianBlock A' B') ⟨1, by omega0⟩
                ⟨m + b.val, by have := b.isLt; omega0⟩
      · by_cases hiA : i.val < 2 + m
        · let a : Fin m := ⟨i.val - 2, by omega0⟩
          have hiF : i = ⟨2 + a.val, by have := a.isLt; omega0⟩ :=
            Fin.ext (show i.val = 2 + (i.val - 2) by omega0)
          rw [hiF, hSumA a]
          by_cases hj0 : j.val = 0
          · have hjF : j = ⟨0, by omega0⟩ := Fin.ext hj0
            rw [hjF, hTget, hCol0, hCol0, hCol0, hM00, hMa0 a, hMm0, Int.mul_zero, Int.mul_zero,
                Int.add_zero, hSym a.succ z0, Arithmetic.neg_mul,
                Arithmetic.mul_comm (A.get z0 a.succ) (d * d),
                Arithmetic.mul_assoc d d (A.get z0 a.succ)]
            have hZ : -(d * (d * A.get z0 a.succ)) + d * (d * A.get z0 a.succ) = 0 := by omega0
            rw [hZ]
            exact IntMat.get_blockDiag_rl D2 (hermitianBlock A' B')
              ⟨a.val, by have := a.isLt; omega0⟩ ⟨0, by omega0⟩
          · by_cases hj1 : j.val = 1
            · have hjF : j = ⟨1, by omega0⟩ := Fin.ext hj1
              rw [hjF, hTget, hCol1, hCol1, hCol1, hM0m, hMam a, hMmm, Int.mul_zero, Int.mul_zero,
                  Arithmetic.zero_add, hSkew a.succ z0]
              have hNegNeg : -(-B.get z0 a.succ) = B.get z0 a.succ := by omega0
              rw [hNegNeg, Arithmetic.neg_mul, Arithmetic.mul_comm (B.get z0 a.succ) (d * d),
                  Arithmetic.mul_assoc d d (B.get z0 a.succ)]
              have hZ : d * (d * B.get z0 a.succ) + -(d * (d * B.get z0 a.succ)) = 0 := by omega0
              rw [hZ]
              exact IntMat.get_blockDiag_rl D2 (hermitianBlock A' B')
                ⟨a.val, by have := a.isLt; omega0⟩ ⟨1, by omega0⟩
            · by_cases hjA : j.val < 2 + m
              · let b : Fin m := ⟨j.val - 2, by omega0⟩
                have hjF : j = ⟨2 + b.val, by have := b.isLt; omega0⟩ :=
                  Fin.ext (show j.val = 2 + (j.val - 2) by omega0)
                rw [hjF, hTget, hColA b, hColA b, hColA b, hM00, hM0a b, hM0m, hMa0 a, hMam a,
                    hMm0, hMma b, hMmm, hMll a b]
                rw [IntMat.get_blockDiag_rr D2 (hermitianBlock A' B')
                      ⟨a.val, by have := a.isLt; omega0⟩ ⟨b.val, by have := b.isLt; omega0⟩,
                    get_hermitianBlock_ll A' B' a b, hA'get a b]
                have hA0a : A.get z0 a.succ = A.get a.succ z0 := hSym z0 a.succ
                have hB0a : B.get z0 a.succ = -B.get a.succ z0 := hSkew z0 a.succ
                rw [hA0a, hB0a]
                let u := A.get a.succ z0
                let v := A.get z0 b.succ
                let p := B.get a.succ z0
                let q := B.get z0 b.succ
                let c := A.get a.succ b.succ
                change d * d * c - d * (u * v - p * q) =
                  (-u) * ((-v) * d + d * v + (-q) * 0) +
                  d * ((-v) * u + d * c + (-q) * (-p)) +
                  (-(-p)) * ((-v) * 0 + d * q + (-q) * d)
                have hZ1 : (-v) * d + d * v + (-q) * 0 = 0 := by
                  rw [Int.mul_zero, Int.add_zero, Arithmetic.neg_mul, Arithmetic.mul_comm v d]; omega0
                have hZ2 : (-v) * 0 + d * q + (-q) * d = 0 := by
                  rw [Int.mul_zero, Arithmetic.zero_add, Arithmetic.neg_mul, Arithmetic.mul_comm q d]; omega0
                rw [hZ1, hZ2, Int.mul_zero, Int.mul_zero, Arithmetic.zero_add, Int.add_zero,
                    Arithmetic.mul_add, Arithmetic.mul_add, Arithmetic.neg_mul,
                    Arithmetic.neg_mul_neg, Arithmetic.mul_comm v u, Arithmetic.mul_comm q p,
                    Arithmetic.mul_neg, ← Arithmetic.mul_assoc d d c, Arithmetic.mul_sub]
                omega0
              · let b : Fin m := ⟨j.val - (2 + m), by have := j.isLt; omega0⟩
                have hjF : j = ⟨2 + m + b.val, by have := b.isLt; omega0⟩ :=
                  Fin.ext (show j.val = 2 + m + (j.val - (2 + m)) by omega0)
                rw [hjF, hTget, hColB b, hColB b, hColB b, hM00, hM0m, hM0b b, hMa0 a, hMam a,
                    hMm0, hMmm, hMmb b, hMlr a b]
                have hIdx : (⟨2 + m + b.val, by have := b.isLt; omega0⟩ : Fin ((1 + 1) + (m + m))) =
                    ⟨(1 + 1) + (m + b.val), by have := b.isLt; omega0⟩ :=
                  Fin.ext (show 2 + m + b.val = (1 + 1) + (m + b.val) by omega0)
                rw [hIdx,
                    IntMat.get_blockDiag_rr D2 (hermitianBlock A' B')
                      ⟨a.val, by have := a.isLt; omega0⟩ ⟨m + b.val, by have := b.isLt; omega0⟩,
                    get_hermitianBlock_lr A' B' a b, hB'get a b]
                have hA0a : A.get z0 a.succ = A.get a.succ z0 := hSym z0 a.succ
                have hB0a : B.get z0 a.succ = -B.get a.succ z0 := hSkew z0 a.succ
                rw [hA0a, hB0a]
                let u := A.get a.succ z0
                let v := A.get z0 b.succ
                let p := B.get a.succ z0
                let q := B.get z0 b.succ
                let c := B.get a.succ b.succ
                change -(d * d * c - d * (p * v + u * q)) =
                  (-u) * (q * d + (-v) * 0 + d * (-q)) +
                  d * (q * u + (-v) * (-p) + d * (-c)) +
                  (-(-p)) * (q * 0 + (-v) * d + d * v)
                have hZ1 : q * d + (-v) * 0 + d * (-q) = 0 := by
                  rw [Int.mul_zero, Int.add_zero, Arithmetic.mul_neg, Arithmetic.mul_comm q d]; omega0
                have hZ2 : q * 0 + (-v) * d + d * v = 0 := by
                  rw [Int.mul_zero, Arithmetic.zero_add, Arithmetic.neg_mul, Arithmetic.mul_comm v d]; omega0
                rw [hZ1, hZ2, Int.mul_zero, Int.mul_zero, Arithmetic.zero_add, Int.add_zero,
                    Arithmetic.mul_add d (p * v) (u * q),
                    Arithmetic.mul_add d (q * u + (-v) * (-p)) (d * (-c)),
                    Arithmetic.mul_add d (q * u) ((-v) * (-p)),
                    Arithmetic.neg_mul_neg, Arithmetic.mul_neg d c, Arithmetic.mul_neg d (d * c),
                    ← Arithmetic.mul_assoc d d c, Arithmetic.mul_comm q u, Arithmetic.mul_comm v p]
                omega0
        · let a : Fin m := ⟨i.val - (2 + m), by have := i.isLt; omega0⟩
          have hiF : i = ⟨2 + m + a.val, by have := a.isLt; omega0⟩ :=
            Fin.ext (show i.val = 2 + m + (i.val - (2 + m)) by omega0)
          rw [hiF, hSumB a]
          by_cases hj0 : j.val = 0
          · have hjF : j = ⟨0, by omega0⟩ := Fin.ext hj0
            rw [hjF, hTget, hCol0, hCol0, hCol0, hM00, hMm0, hMb0 a, Int.mul_zero, Int.mul_zero,
                Int.add_zero, hSkew z0 a.succ, Arithmetic.neg_mul,
                Arithmetic.mul_comm (B.get a.succ z0) (d * d),
                Arithmetic.mul_assoc d d (B.get a.succ z0)]
            have hZ : -(d * (d * B.get a.succ z0)) + d * (d * B.get a.succ z0) = 0 := by omega0
            rw [hZ]
            have hIdx : (⟨2 + m + a.val, by have := a.isLt; omega0⟩ : Fin ((1 + 1) + (m + m))) =
                ⟨(1 + 1) + (m + a.val), by have := a.isLt; omega0⟩ :=
              Fin.ext (show 2 + m + a.val = (1 + 1) + (m + a.val) by omega0)
            rw [hIdx]
            exact IntMat.get_blockDiag_rl D2 (hermitianBlock A' B')
              ⟨m + a.val, by have := a.isLt; omega0⟩ ⟨0, by omega0⟩
          · by_cases hj1 : j.val = 1
            · have hjF : j = ⟨1, by omega0⟩ := Fin.ext hj1
              rw [hjF, hTget, hCol1, hCol1, hCol1, hM0m, hMmm, hMbm a, Int.mul_zero, Int.mul_zero,
                  Arithmetic.zero_add, hSym z0 a.succ, Arithmetic.neg_mul,
                  Arithmetic.mul_comm (A.get a.succ z0) (d * d),
                  Arithmetic.mul_assoc d d (A.get a.succ z0)]
              have hZ : -(d * (d * A.get a.succ z0)) + d * (d * A.get a.succ z0) = 0 := by omega0
              rw [hZ]
              have hIdx : (⟨2 + m + a.val, by have := a.isLt; omega0⟩ : Fin ((1 + 1) + (m + m))) =
                  ⟨(1 + 1) + (m + a.val), by have := a.isLt; omega0⟩ :=
                Fin.ext (show 2 + m + a.val = (1 + 1) + (m + a.val) by omega0)
              rw [hIdx]
              exact IntMat.get_blockDiag_rl D2 (hermitianBlock A' B')
                ⟨m + a.val, by have := a.isLt; omega0⟩ ⟨1, by omega0⟩
            · by_cases hjA : j.val < 2 + m
              · let b : Fin m := ⟨j.val - 2, by omega0⟩
                have hjF : j = ⟨2 + b.val, by have := b.isLt; omega0⟩ :=
                  Fin.ext (show j.val = 2 + (j.val - 2) by omega0)
                rw [hjF, hTget, hColA b, hColA b, hColA b, hM00, hM0a b, hM0m, hMm0, hMma b, hMmm,
                    hMb0 a, hMbm a, hMrl a b]
                have hIdx : (⟨2 + m + a.val, by have := a.isLt; omega0⟩ : Fin ((1 + 1) + (m + m))) =
                    ⟨(1 + 1) + (m + a.val), by have := a.isLt; omega0⟩ :=
                  Fin.ext (show 2 + m + a.val = (1 + 1) + (m + a.val) by omega0)
                rw [hIdx,
                    IntMat.get_blockDiag_rr D2 (hermitianBlock A' B')
                      ⟨m + a.val, by have := a.isLt; omega0⟩ ⟨b.val, by have := b.isLt; omega0⟩,
                    get_hermitianBlock_rl A' B' a b, hB'get a b]
                have hA0a : A.get z0 a.succ = A.get a.succ z0 := hSym z0 a.succ
                have hB0a : B.get z0 a.succ = -B.get a.succ z0 := hSkew z0 a.succ
                rw [hA0a, hB0a]
                let u := A.get a.succ z0
                let v := A.get z0 b.succ
                let p := B.get a.succ z0
                let q := B.get z0 b.succ
                let c := B.get a.succ b.succ
                change d * d * c - d * (p * v + u * q) =
                  (-p) * ((-v) * d + d * v + (-q) * 0) +
                  (-u) * ((-v) * 0 + d * q + (-q) * d) +
                  d * ((-v) * p + d * c + (-q) * u)
                have hZ1 : (-v) * d + d * v + (-q) * 0 = 0 := by
                  rw [Int.mul_zero, Int.add_zero, Arithmetic.neg_mul, Arithmetic.mul_comm v d]; omega0
                have hZ2 : (-v) * 0 + d * q + (-q) * d = 0 := by
                  rw [Int.mul_zero, Arithmetic.zero_add, Arithmetic.neg_mul, Arithmetic.mul_comm q d]; omega0
                rw [hZ1, hZ2, Int.mul_zero, Int.mul_zero, Arithmetic.zero_add, Arithmetic.zero_add,
                    Arithmetic.mul_add d (p * v) (u * q),
                    Arithmetic.mul_add d ((-v) * p + d * c) ((-q) * u),
                    Arithmetic.mul_add d ((-v) * p) (d * c),
                    Arithmetic.neg_mul v p, Arithmetic.neg_mul q u,
                    Arithmetic.mul_neg d (v * p), Arithmetic.mul_neg d (q * u),
                    Arithmetic.mul_comm v p, Arithmetic.mul_comm q u, ← Arithmetic.mul_assoc d d c]
                omega0
              · let b : Fin m := ⟨j.val - (2 + m), by have := j.isLt; omega0⟩
                have hjF : j = ⟨2 + m + b.val, by have := b.isLt; omega0⟩ :=
                  Fin.ext (show j.val = 2 + m + (j.val - (2 + m)) by omega0)
                rw [hjF, hTget, hColB b, hColB b, hColB b, hM00, hM0m, hM0b b, hMm0, hMmm, hMmb b,
                    hMb0 a, hMbm a, hMrr a b]
                have hIdxI : (⟨2 + m + a.val, by have := a.isLt; omega0⟩ : Fin ((1 + 1) + (m + m))) =
                    ⟨(1 + 1) + (m + a.val), by have := a.isLt; omega0⟩ :=
                  Fin.ext (show 2 + m + a.val = (1 + 1) + (m + a.val) by omega0)
                have hIdxJ : (⟨2 + m + b.val, by have := b.isLt; omega0⟩ : Fin ((1 + 1) + (m + m))) =
                    ⟨(1 + 1) + (m + b.val), by have := b.isLt; omega0⟩ :=
                  Fin.ext (show 2 + m + b.val = (1 + 1) + (m + b.val) by omega0)
                rw [hIdxI, hIdxJ,
                    IntMat.get_blockDiag_rr D2 (hermitianBlock A' B')
                      ⟨m + a.val, by have := a.isLt; omega0⟩ ⟨m + b.val, by have := b.isLt; omega0⟩,
                    get_hermitianBlock_rr A' B' a b, hA'get a b]
                have hA0a : A.get z0 a.succ = A.get a.succ z0 := hSym z0 a.succ
                have hB0a : B.get z0 a.succ = -B.get a.succ z0 := hSkew z0 a.succ
                rw [hA0a, hB0a]
                let u := A.get a.succ z0
                let v := A.get z0 b.succ
                let p := B.get a.succ z0
                let q := B.get z0 b.succ
                let c := A.get a.succ b.succ
                change d * d * c - d * (u * v - p * q) =
                  (-p) * (q * d + (-v) * 0 + d * (-q)) +
                  (-u) * (q * 0 + (-v) * d + d * v) +
                  d * (q * p + (-v) * u + d * c)
                have hZ1 : q * d + (-v) * 0 + d * (-q) = 0 := by
                  rw [Int.mul_zero, Int.add_zero, Arithmetic.mul_neg, Arithmetic.mul_comm q d]; omega0
                have hZ2 : q * 0 + (-v) * d + d * v = 0 := by
                  rw [Int.mul_zero, Arithmetic.zero_add, Arithmetic.neg_mul, Arithmetic.mul_comm v d]; omega0
                rw [hZ1, hZ2, Int.mul_zero, Int.mul_zero, Arithmetic.zero_add, Arithmetic.zero_add,
                    Arithmetic.mul_add, Arithmetic.mul_add, Arithmetic.neg_mul,
                    Arithmetic.mul_neg, Arithmetic.mul_comm q p, Arithmetic.mul_comm v u,
                    ← Arithmetic.mul_assoc d d c, Arithmetic.mul_sub]
                omega0
  have hInertiaEq : sylvesterInertia M = sylvesterInertia T0 := by
    have hCast : sylvesterInertia T = sylvesterInertia T0 :=
      sylvesterInertia_cast hDim.symm T T0 (fun i j => IntMat.get_ofFn _ i j)
    rw [← hCast]
    exact (sylvesterInertia_congruent M T (isSymmetric_hermitianBlock hSym hSkew) hSymT P hInjP hCong).symm
  rw [hInertiaEq, sylvesterInertia_blockDiag D2 (hermitianBlock A' B') hSymD2
        (isSymmetric_hermitianBlock hSym' hSkew'),
      sylvesterInertia_blockDiag (IntMat.singleton d3) (IntMat.singleton d3)
        (isSymmetric_singleton d3) (isSymmetric_singleton d3),
      sylvesterInertia_singleton d3]
  have hd2Pos : 0 < d * d := int_sq_pos hd
  dsimp only
  by_cases hPos : 0 < d
  · have hd3Pos : 0 < d3 := int_mul_pos_pos hd2Pos hPos
    rw [ite_eq_left hd3Pos, ite_eq_left hPos]
    dsimp only
    have hp : (1 + 1) + (sylvesterInertia (hermitianBlock A' B')).pos =
        (sylvesterInertia (hermitianBlock A' B')).pos + 2 := by omega0
    rw [hp, Nat.zero_add, Nat.zero_add]
  · have hdNeg : d < 0 := by
      have hd' : d ≠ 0 := hd
      omega0
    have hd3Neg : d3 < 0 := by
      have hP : 0 < (d * d) * (-d) := int_mul_pos_pos hd2Pos (by omega0)
      rw [Arithmetic.mul_neg] at hP
      change d * d * d < 0
      omega0
    have hd3NotPos : ¬ (0 < d3) := by omega0
    rw [ite_eq_right hd3NotPos, ite_eq_left hd3Neg, ite_eq_right hPos]
    dsimp only
    have hn : (1 + 1) + (sylvesterInertia (hermitianBlock A' B')).neg =
        (sylvesterInertia (hermitianBlock A' B')).neg + 2 := by omega0
    rw [hn, Nat.zero_add, Nat.zero_add]

/-- Simultaneous swap of index `0` and `p` in both `A` and `B` preserves Sylvester inertia of
`hermitianBlock A B` and symmetry/skew-symmetry. -/
private theorem sylvesterInertia_hermitianBlock_swap0 {m : Nat} (p : Fin (m + 1))
    (A B : IntMat (m + 1)) (hSym : IsSymmetric A) (hSkew : IsSkewSymmetric B) :
    sylvesterInertia (hermitianBlock (A.swap0 p) (B.swap0 p)) =
      sylvesterInertia (hermitianBlock A B) := by
  let idx (x : Fin (m + 1)) : Fin (m + 1) :=
    if x.val = 0 then p else if x.val = p.val then ⟨0, Nat.zero_lt_succ m⟩ else x
  have hInv : ∀ x : Fin (m + 1), idx (idx x) = x := fun x => by
    unfold idx
    by_cases h0 : x.val = 0
    · rw [ite_eq_left h0]
      by_cases hp0 : p.val = 0
      · rw [ite_eq_left hp0]; exact Fin.ext (hp0.trans h0.symm)
      · rw [ite_eq_right hp0, ite_eq_left rfl]; exact Fin.ext h0.symm
    · rw [ite_eq_right h0]
      by_cases hxp : x.val = p.val
      · rw [ite_eq_left hxp, ite_eq_left rfl]; exact Fin.ext hxp.symm
      · rw [ite_eq_right hxp, ite_eq_right h0, ite_eq_right hxp]
  let σ (i : Fin ((m + 1) + (m + 1))) : Fin ((m + 1) + (m + 1)) :=
    if hi : i.val < m + 1 then
      ⟨(idx ⟨i.val, hi⟩).val, Nat.lt_of_lt_of_le (idx ⟨i.val, hi⟩).isLt (Nat.le_add_right _ _)⟩
    else
      ⟨(m + 1) + (idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩).val,
        Nat.add_lt_add_left (idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩).isLt (m + 1)⟩
  have hσInv : ∀ i : Fin ((m + 1) + (m + 1)), σ (σ i) = i := fun i => by
    unfold σ
    by_cases hi : i.val < m + 1
    · rw [dite_eq_left hi]
      have hLt : (idx ⟨i.val, hi⟩).val < m + 1 := (idx ⟨i.val, hi⟩).isLt
      rw [dite_eq_left hLt]
      exact Fin.ext (by
        change (idx (idx ⟨i.val, hi⟩)).val = i.val
        rw [hInv ⟨i.val, hi⟩])
    · rw [dite_eq_right hi]
      have hNotLt : ¬ ((m + 1) + (idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩).val < m + 1) := by
        omega0
      rw [dite_eq_right hNotLt]
      have hSub : (⟨(m + 1) + (idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩).val - (m + 1),
          by omega0⟩ : Fin (m + 1)) = idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩ :=
        Fin.ext (show (m + 1) + (idx ⟨i.val - (m + 1), _⟩).val - (m + 1) =
          (idx ⟨i.val - (m + 1), _⟩).val by omega0)
      rw [hSub, hInv]
      exact Fin.ext (show (m + 1) + (i.val - (m + 1)) = i.val by omega0)
  let P : Fin ((m + 1) + (m + 1)) → Fin ((m + 1) + (m + 1)) → Int :=
    fun i r => if r.val = (σ i).val then 1 else 0
  have hInjP : ∀ x : Fin ((m + 1) + (m + 1)) → Int,
      (∀ r, sumFinInt (fun j => P j r * x j) = 0) → ∀ j, x j = 0 := by
    intro x hZero j
    have hr := hZero (σ j)
    have hS : sumFinInt (fun i : Fin ((m + 1) + (m + 1)) => P i (σ j) * x i) =
        sumFinInt (fun i : Fin ((m + 1) + (m + 1)) => if i.val = j.val then x j else 0) :=
      sumFinInt_congr (fun i => by
        change (if (σ j).val = (σ i).val then (1 : Int) else 0) * x i = _
        cases decEq i.val j.val with
        | isTrue hEq =>
            have hFin : i = j := Fin.ext hEq
            rw [ite_eq_left hEq, hFin, ite_eq_left rfl, Int.one_mul]
        | isFalse hNe =>
            have hNeσ : (σ j).val ≠ (σ i).val := fun h => by
              have hEqσ : σ j = σ i := Fin.ext h
              have hEqJI : j = i := by rw [← hσInv j, ← hσInv i, hEqσ]
              exact hNe (congrArg Fin.val hEqJI.symm)
            rw [ite_eq_right hNeσ, ite_eq_right hNe, Arithmetic.zero_mul])
    rw [hS, sumFinInt_single] at hr
    exact hr
  have hSymSwap : IsSymmetric (A.swap0 p) := fun i j => by
    unfold IntMat.swap0; rw [IntMat.get_ofFn, IntMat.get_ofFn]; exact hSym _ _
  have hSkewSwap : IsSkewSymmetric (B.swap0 p) := fun i j => by
    unfold IntMat.swap0; rw [IntMat.get_ofFn, IntMat.get_ofFn]; exact hSkew _ _
  have hCong : ∀ i j : Fin ((m + 1) + (m + 1)),
      (hermitianBlock (A.swap0 p) (B.swap0 p)).get i j =
        sumFinInt (fun r => sumFinInt (fun c => P i r * (hermitianBlock A B).get r c * P j c)) := by
    intro i j
    have hInner : ∀ r, sumFinInt (fun c => P i r * (hermitianBlock A B).get r c * P j c) =
        P i r * (hermitianBlock A B).get r (σ j) := fun r => by
      have hS : sumFinInt (fun c => P i r * (hermitianBlock A B).get r c * P j c) =
          sumFinInt (fun c => if c.val = (σ j).val then P i r * (hermitianBlock A B).get r (σ j) else 0) :=
        sumFinInt_congr (fun c => by
          change P i r * (hermitianBlock A B).get r c * (if c.val = (σ j).val then (1 : Int) else 0) = _
          cases decEq c.val (σ j).val with
          | isTrue hEq =>
              have hFin : c = σ j := Fin.ext hEq
              rw [ite_eq_left hEq, ite_eq_left hEq, hFin, Arithmetic.mul_one]
          | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Int.mul_zero])
      exact hS.trans (sumFinInt_single (σ j) _)
    rw [sumFinInt_congr hInner]
    have hOuter : sumFinInt (fun r => P i r * (hermitianBlock A B).get r (σ j)) =
        (hermitianBlock A B).get (σ i) (σ j) := by
      have hS : sumFinInt (fun r => P i r * (hermitianBlock A B).get r (σ j)) =
          sumFinInt (fun r => if r.val = (σ i).val then (hermitianBlock A B).get (σ i) (σ j) else 0) :=
        sumFinInt_congr (fun r => by
          change (if r.val = (σ i).val then (1 : Int) else 0) * (hermitianBlock A B).get r (σ j) = _
          cases decEq r.val (σ i).val with
          | isTrue hEq =>
              have hFin : r = σ i := Fin.ext hEq
              rw [ite_eq_left hEq, ite_eq_left hEq, hFin, Int.one_mul]
          | isFalse hNe => rw [ite_eq_right hNe, ite_eq_right hNe, Arithmetic.zero_mul])
      exact hS.trans (sumFinInt_single (σ i) _)
    rw [hOuter]
    unfold hermitianBlock IntMat.swap0 σ
    rw [IntMat.get_ofFn, IntMat.get_ofFn]
    by_cases hi : i.val < m + 1 <;> by_cases hj : j.val < m + 1
    · repeat rw [dite_eq_left hi]
      repeat rw [dite_eq_left hj]
      dsimp only
      rw [dite_eq_left (idx ⟨i.val, hi⟩).isLt, dite_eq_left (idx ⟨j.val, hj⟩).isLt, IntMat.get_ofFn]
    · have hNotJ : ¬ ((m + 1) + (idx ⟨j.val - (m + 1), by have := j.isLt; omega0⟩).val < m + 1) := by
        omega0
      repeat rw [dite_eq_left hi]
      repeat rw [dite_eq_right hj]
      dsimp only
      rw [dite_eq_left (idx ⟨i.val, hi⟩).isLt, dite_eq_right hNotJ, IntMat.get_ofFn]
      have hSub : (⟨(m + 1) + (idx ⟨j.val - (m + 1), by have := j.isLt; omega0⟩).val - (m + 1),
          by omega0⟩ : Fin (m + 1)) = idx ⟨j.val - (m + 1), by have := j.isLt; omega0⟩ :=
        Fin.ext (show (m + 1) + (idx ⟨j.val - (m + 1), _⟩).val - (m + 1) =
          (idx ⟨j.val - (m + 1), _⟩).val by omega0)
      rw [hSub]
    · have hNotI : ¬ ((m + 1) + (idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩).val < m + 1) := by
        omega0
      repeat rw [dite_eq_right hi]
      repeat rw [dite_eq_left hj]
      dsimp only
      rw [dite_eq_right hNotI, dite_eq_left (idx ⟨j.val, hj⟩).isLt, IntMat.get_ofFn]
      have hSub : (⟨(m + 1) + (idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩).val - (m + 1),
          by omega0⟩ : Fin (m + 1)) = idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩ :=
        Fin.ext (show (m + 1) + (idx ⟨i.val - (m + 1), _⟩).val - (m + 1) =
          (idx ⟨i.val - (m + 1), _⟩).val by omega0)
      rw [hSub]
    · have hNotI : ¬ ((m + 1) + (idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩).val < m + 1) := by
        omega0
      have hNotJ : ¬ ((m + 1) + (idx ⟨j.val - (m + 1), by have := j.isLt; omega0⟩).val < m + 1) := by
        omega0
      repeat rw [dite_eq_right hi]
      repeat rw [dite_eq_right hj]
      dsimp only
      rw [dite_eq_right hNotI, dite_eq_right hNotJ, IntMat.get_ofFn]
      have hSubI : (⟨(m + 1) + (idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩).val - (m + 1),
          by omega0⟩ : Fin (m + 1)) = idx ⟨i.val - (m + 1), by have := i.isLt; omega0⟩ :=
        Fin.ext (show (m + 1) + (idx ⟨i.val - (m + 1), _⟩).val - (m + 1) =
          (idx ⟨i.val - (m + 1), _⟩).val by omega0)
      have hSubJ : (⟨(m + 1) + (idx ⟨j.val - (m + 1), by have := j.isLt; omega0⟩).val - (m + 1),
          by omega0⟩ : Fin (m + 1)) = idx ⟨j.val - (m + 1), by have := j.isLt; omega0⟩ :=
        Fin.ext (show (m + 1) + (idx ⟨j.val - (m + 1), _⟩).val - (m + 1) =
          (idx ⟨j.val - (m + 1), _⟩).val by omega0)
      rw [hSubI, hSubJ]
  exact sylvesterInertia_congruent (hermitianBlock A B) (hermitianBlock (A.swap0 p) (B.swap0 p))
    (isSymmetric_hermitianBlock hSym hSkew) (isSymmetric_hermitianBlock hSymSwap hSkewSwap) P hInjP hCong

private theorem isSkewSymmetric_addBasis_h {k : Nat} (p q : Fin k) {B : IntMat k}
    (hSkew : IsSkewSymmetric B) : IsSkewSymmetric (B.addBasis p q) := fun i j => by
  unfold IntMat.addBasis; rw [IntMat.get_ofFn, IntMat.get_ofFn]; dsimp only
  rw [hSkew i j, hSkew q j, hSkew i q]
  by_cases hi : i.val = p.val <;> by_cases hj : j.val = p.val
  · have hij : i.val = p.val ∧ j.val = p.val := ⟨hi, hj⟩
    have hji : j.val = p.val ∧ i.val = p.val := ⟨hj, hi⟩
    repeat rw [ite_eq_left hi]
    repeat rw [ite_eq_left hj]
    repeat rw [ite_eq_left hij]
    repeat rw [ite_eq_left hji]
    rw [isSkewSymmetric_diag_zero hSkew q]
    clear hi hj hij hji; omega0
  · have h1 : ¬ (i.val = p.val ∧ j.val = p.val) := fun h => hj h.2
    have h2 : ¬ (j.val = p.val ∧ i.val = p.val) := fun h => hj h.1
    repeat rw [ite_eq_left hi]
    repeat rw [ite_eq_right hj]
    repeat rw [ite_eq_right h1]
    repeat rw [ite_eq_right h2]
    clear hi hj h1 h2; omega0
  · have h1 : ¬ (i.val = p.val ∧ j.val = p.val) := fun h => hi h.1
    have h2 : ¬ (j.val = p.val ∧ i.val = p.val) := fun h => hi h.2
    repeat rw [ite_eq_right hi]
    repeat rw [ite_eq_left hj]
    repeat rw [ite_eq_right h1]
    repeat rw [ite_eq_right h2]
    clear hi hj h1 h2; omega0
  · have h1 : ¬ (i.val = p.val ∧ j.val = p.val) := fun h => hi h.1
    have h2 : ¬ (j.val = p.val ∧ i.val = p.val) := fun h => hi h.2
    repeat rw [ite_eq_right hi]
    repeat rw [ite_eq_right hj]
    repeat rw [ite_eq_right h1]
    repeat rw [ite_eq_right h2]
    clear hi hj h1 h2; omega0

/-- Simultaneous basis addition `e_p ↦ e_p + e_q` (`p ≠ q`) in both `A` and `B` preserves
Sylvester inertia of `hermitianBlock A B`. -/
private theorem sylvesterInertia_hermitianBlock_addBasis {k : Nat} (p q : Fin k)
    (hpq : p.val ≠ q.val) (A B : IntMat k) (hSym : IsSymmetric A) (hSkew : IsSkewSymmetric B) :
    sylvesterInertia (hermitianBlock (A.addBasis p q) (B.addBasis p q)) =
      sylvesterInertia (hermitianBlock A B) := by
  have hSymAdd : IsSymmetric (A.addBasis p q) := isSymmetric_addBasis p q hSym
  have hSkewAdd : IsSkewSymmetric (B.addBasis p q) := isSkewSymmetric_addBasis_h p q hSkew
  let pL : Fin (k + k) := ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)⟩
  let qL : Fin (k + k) := ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩
  let pR : Fin (k + k) := ⟨k + p.val, Nat.add_lt_add_left p.isLt k⟩
  let qR : Fin (k + k) := ⟨k + q.val, Nat.add_lt_add_left q.isLt k⟩
  let P : Fin (k + k) → Fin (k + k) → Int := fun i r =>
    (if r.val = i.val then 1 else 0) +
    (if i.val = pL.val ∧ r.val = qL.val then 1 else 0) +
    (if i.val = pR.val ∧ r.val = qR.val then 1 else 0)
  have hSumRow : ∀ (i : Fin (k + k)) (f : Fin (k + k) → Int),
      sumFinInt (fun r => P i r * f r) =
        f i + (if i.val = pL.val then f qL else 0) + (if i.val = pR.val then f qR else 0) := by
    intro i f
    have h1 : sumFinInt (fun r => P i r * f r) =
        sumFinInt (fun r => (if r.val = i.val then f i else 0) +
          ((if i.val = pL.val ∧ r.val = qL.val then f qL else 0) +
           (if i.val = pR.val ∧ r.val = qR.val then f qR else 0))) :=
      sumFinInt_congr (fun r => by
        change ((if r.val = i.val then (1 : Int) else 0) +
          (if i.val = pL.val ∧ r.val = qL.val then 1 else 0) +
          (if i.val = pR.val ∧ r.val = qR.val then 1 else 0)) * f r = _
        rw [Arithmetic.add_mul, Arithmetic.add_mul]
        have ha : (if r.val = i.val then (1 : Int) else 0) * f r = if r.val = i.val then f i else 0 := by
          cases decEq r.val i.val with
          | isTrue h => rw [ite_eq_left h, ite_eq_left h, Fin.ext h, Int.one_mul]
          | isFalse h => rw [ite_eq_right h, ite_eq_right h, Arithmetic.zero_mul]
        have hb : (if i.val = pL.val ∧ r.val = qL.val then (1 : Int) else 0) * f r =
            if i.val = pL.val ∧ r.val = qL.val then f qL else 0 := by
          by_cases h : i.val = pL.val ∧ r.val = qL.val
          · rw [ite_eq_left h, ite_eq_left h, Fin.ext h.2, Int.one_mul]
          · rw [ite_eq_right h, ite_eq_right h, Arithmetic.zero_mul]
        have hc : (if i.val = pR.val ∧ r.val = qR.val then (1 : Int) else 0) * f r =
            if i.val = pR.val ∧ r.val = qR.val then f qR else 0 := by
          by_cases h : i.val = pR.val ∧ r.val = qR.val
          · rw [ite_eq_left h, ite_eq_left h, Fin.ext h.2, Int.one_mul]
          · rw [ite_eq_right h, ite_eq_right h, Arithmetic.zero_mul]
        rw [ha, hb, hc]; omega0)
    rw [h1, sumFinInt_add, sumFinInt_add, sumFinInt_single i]
    have hL : sumFinInt (fun r : Fin (k + k) => if i.val = pL.val ∧ r.val = qL.val then f qL else 0) =
        if i.val = pL.val then f qL else 0 := by
      cases decEq i.val pL.val with
      | isTrue h =>
          rw [ite_eq_left h]
          have hS := sumFinInt_congr (fun r : Fin (k + k) => show
              (if i.val = pL.val ∧ r.val = qL.val then f qL else 0) = if r.val = qL.val then f qL else 0 by
            cases decEq r.val qL.val with
            | isTrue hr => rw [ite_eq_left ⟨h, hr⟩, ite_eq_left hr]
            | isFalse hr => rw [ite_eq_right (fun z => hr z.2), ite_eq_right hr])
          exact hS.trans (sumFinInt_single qL _)
      | isFalse h =>
          rw [ite_eq_right h]
          exact (sumFinInt_congr (fun r => ite_eq_right (fun z => h z.1))).trans sumFinInt_zero
    have hR : sumFinInt (fun r : Fin (k + k) => if i.val = pR.val ∧ r.val = qR.val then f qR else 0) =
        if i.val = pR.val then f qR else 0 := by
      cases decEq i.val pR.val with
      | isTrue h =>
          rw [ite_eq_left h]
          have hS := sumFinInt_congr (fun r : Fin (k + k) => show
              (if i.val = pR.val ∧ r.val = qR.val then f qR else 0) = if r.val = qR.val then f qR else 0 by
            cases decEq r.val qR.val with
            | isTrue hr => rw [ite_eq_left ⟨h, hr⟩, ite_eq_left hr]
            | isFalse hr => rw [ite_eq_right (fun z => hr z.2), ite_eq_right hr])
          exact hS.trans (sumFinInt_single qR _)
      | isFalse h =>
          rw [ite_eq_right h]
          exact (sumFinInt_congr (fun r => ite_eq_right (fun z => h z.1))).trans sumFinInt_zero
    rw [hL, hR]; omega0
  have hSumCol : ∀ (r : Fin (k + k)) (x : Fin (k + k) → Int),
      sumFinInt (fun j => P j r * x j) =
        x r + (if r.val = qL.val then x pL else 0) + (if r.val = qR.val then x pR else 0) := by
    intro r x
    have h1 : sumFinInt (fun j => P j r * x j) =
        sumFinInt (fun j => (if j.val = r.val then x r else 0) +
          ((if j.val = pL.val ∧ r.val = qL.val then x pL else 0) +
           (if j.val = pR.val ∧ r.val = qR.val then x pR else 0))) :=
      sumFinInt_congr (fun j => by
        change ((if r.val = j.val then (1 : Int) else 0) +
          (if j.val = pL.val ∧ r.val = qL.val then 1 else 0) +
          (if j.val = pR.val ∧ r.val = qR.val then 1 else 0)) * x j = _
        rw [Arithmetic.add_mul, Arithmetic.add_mul]
        have ha : (if r.val = j.val then (1 : Int) else 0) * x j = if j.val = r.val then x r else 0 := by
          cases decEq j.val r.val with
          | isTrue h => rw [ite_eq_left h.symm, ite_eq_left h, Fin.ext h, Int.one_mul]
          | isFalse h => rw [ite_eq_right (fun z => h z.symm), ite_eq_right h, Arithmetic.zero_mul]
        have hb : (if j.val = pL.val ∧ r.val = qL.val then (1 : Int) else 0) * x j =
            if j.val = pL.val ∧ r.val = qL.val then x pL else 0 := by
          by_cases h : j.val = pL.val ∧ r.val = qL.val
          · rw [ite_eq_left h, ite_eq_left h, Fin.ext h.1, Int.one_mul]
          · rw [ite_eq_right h, ite_eq_right h, Arithmetic.zero_mul]
        have hc : (if j.val = pR.val ∧ r.val = qR.val then (1 : Int) else 0) * x j =
            if j.val = pR.val ∧ r.val = qR.val then x pR else 0 := by
          by_cases h : j.val = pR.val ∧ r.val = qR.val
          · rw [ite_eq_left h, ite_eq_left h, Fin.ext h.1, Int.one_mul]
          · rw [ite_eq_right h, ite_eq_right h, Arithmetic.zero_mul]
        rw [ha, hb, hc]; omega0)
    rw [h1, sumFinInt_add, sumFinInt_add, sumFinInt_single r]
    have hL : sumFinInt (fun j : Fin (k + k) => if j.val = pL.val ∧ r.val = qL.val then x pL else 0) =
        if r.val = qL.val then x pL else 0 := by
      cases decEq r.val qL.val with
      | isTrue h =>
          rw [ite_eq_left h]
          have hS := sumFinInt_congr (fun j : Fin (k + k) => show
              (if j.val = pL.val ∧ r.val = qL.val then x pL else 0) = if j.val = pL.val then x pL else 0 by
            cases decEq j.val pL.val with
            | isTrue hj => rw [ite_eq_left ⟨hj, h⟩, ite_eq_left hj]
            | isFalse hj => rw [ite_eq_right (fun z => hj z.1), ite_eq_right hj])
          exact hS.trans (sumFinInt_single pL _)
      | isFalse h =>
          rw [ite_eq_right h]
          exact (sumFinInt_congr (fun j => ite_eq_right (fun z => h z.2))).trans sumFinInt_zero
    have hR : sumFinInt (fun j : Fin (k + k) => if j.val = pR.val ∧ r.val = qR.val then x pR else 0) =
        if r.val = qR.val then x pR else 0 := by
      cases decEq r.val qR.val with
      | isTrue h =>
          rw [ite_eq_left h]
          have hS := sumFinInt_congr (fun j : Fin (k + k) => show
              (if j.val = pR.val ∧ r.val = qR.val then x pR else 0) = if j.val = pR.val then x pR else 0 by
            cases decEq j.val pR.val with
            | isTrue hj => rw [ite_eq_left ⟨hj, h⟩, ite_eq_left hj]
            | isFalse hj => rw [ite_eq_right (fun z => hj z.1), ite_eq_right hj])
          exact hS.trans (sumFinInt_single pR _)
      | isFalse h =>
          rw [ite_eq_right h]
          exact (sumFinInt_congr (fun j => ite_eq_right (fun z => h z.2))).trans sumFinInt_zero
    rw [hL, hR]; omega0
  have hInjP : ∀ x : Fin (k + k) → Int,
      (∀ r, sumFinInt (fun j => P j r * x j) = 0) → ∀ j, x j = 0 := by
    intro x hZero
    have hxpL : x pL = 0 := by
      have hp1 : pL.val ≠ qL.val := hpq
      have hp2 : pL.val ≠ qR.val := by change p.val ≠ k + q.val; have := p.isLt; omega0
      have h := hZero pL
      rw [hSumCol, ite_eq_right hp1, ite_eq_right hp2] at h; omega0
    have hxpR : x pR = 0 := by
      have hp1 : pR.val ≠ qL.val := by change k + p.val ≠ q.val; have := q.isLt; omega0
      have hp2 : pR.val ≠ qR.val := by change k + p.val ≠ k + q.val; omega0
      have h := hZero pR
      rw [hSumCol, ite_eq_right hp1, ite_eq_right hp2] at h; omega0
    intro j
    have h := hZero j
    rw [hSumCol, hxpL, hxpR] at h
    cases decEq j.val qL.val with
    | isTrue h1 =>
        have h2 : j.val ≠ qR.val := by
          have h1' : j.val = q.val := h1
          change j.val ≠ k + q.val
          have := q.isLt; omega0
        rw [ite_eq_left h1, ite_eq_right h2] at h; omega0
    | isFalse h1 =>
        rw [ite_eq_right h1] at h
        cases decEq j.val qR.val with
        | isTrue h2 => rw [ite_eq_left h2] at h; omega0
        | isFalse h2 => rw [ite_eq_right h2] at h; omega0
  let M := hermitianBlock A B
  have hCong : ∀ i j : Fin (k + k),
      (hermitianBlock (A.addBasis p q) (B.addBasis p q)).get i j =
        sumFinInt (fun r => sumFinInt (fun c => P i r * M.get r c * P j c)) := by
    intro i j
    have hRewrite : sumFinInt (fun r => sumFinInt (fun c => P i r * M.get r c * P j c)) =
        sumFinInt (fun r => P i r * sumFinInt (fun c => P j c * M.get r c)) :=
      sumFinInt_congr (fun r => by
        rw [← sumFinInt_mul_left]
        exact sumFinInt_congr (fun c => by
          rw [Arithmetic.mul_assoc (P i r) (M.get r c) (P j c),
              Arithmetic.mul_comm (M.get r c) (P j c)]))
    rw [hRewrite, hSumRow i]
    have hC : ∀ r : Fin (k + k), sumFinInt (fun c => P j c * M.get r c) =
        M.get r j + (if j.val = pL.val then M.get r qL else 0) +
          (if j.val = pR.val then M.get r qR else 0) := fun r => hSumRow j (fun c => M.get r c)
    rw [hC i, hC qL, hC qR]
    -- Split into the 4 blocks (i < k / i ≥ k, j < k / j ≥ k).
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · let i' : Fin k := ⟨i.val, hi⟩
      let j' : Fin k := ⟨j.val, hj⟩
      have hiEq : i = ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right _ _)⟩ := rfl
      have hjEq : j = ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt (Nat.le_add_right _ _)⟩ := rfl
      have hiNotR : i.val ≠ pR.val := by change i.val ≠ k + p.val; omega0
      have hjNotR : j.val ≠ pR.val := by change j.val ≠ k + p.val; omega0
      rw [ite_eq_right hiNotR, ite_eq_right hjNotR, Int.add_zero, Int.add_zero]
      rw [hiEq, hjEq, get_hermitianBlock_ll (A.addBasis p q) (B.addBasis p q) i' j',
          get_hermitianBlock_ll A B i' j', get_hermitianBlock_ll A B i' q,
          get_hermitianBlock_ll A B q j', get_hermitianBlock_ll A B q q]
      unfold IntMat.addBasis; rw [IntMat.get_ofFn]; dsimp only [pL, pR]
      by_cases hip : i'.val = p.val <;> by_cases hjp : j'.val = p.val
      · repeat rw [ite_eq_left hip]
        repeat rw [ite_eq_left hjp]
        rw [ite_eq_left ⟨hip, hjp⟩]; clear hip hjp; omega0
      · have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hjp z.2
        repeat rw [ite_eq_left hip]
        repeat rw [ite_eq_right hjp]
        rw [ite_eq_right hNot]; clear hip hjp hNot; omega0
      · have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hip z.1
        repeat rw [ite_eq_right hip]
        repeat rw [ite_eq_left hjp]
        rw [ite_eq_right hNot]; clear hip hjp hNot; omega0
      · have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hip z.1
        repeat rw [ite_eq_right hip]
        repeat rw [ite_eq_right hjp]
        rw [ite_eq_right hNot]; clear hip hjp hNot; omega0
    · let i' : Fin k := ⟨i.val, hi⟩
      let j' : Fin k := ⟨j.val - k, by have := j.isLt; omega0⟩
      have hiEq : i = ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right _ _)⟩ := rfl
      have hjEq : j = ⟨k + j'.val, Nat.add_lt_add_left j'.isLt k⟩ :=
        Fin.ext (show j.val = k + (j.val - k) by omega0)
      have hiNotR : i.val ≠ pR.val := by change i.val ≠ k + p.val; omega0
      have hjNotL : j.val ≠ pL.val := by change j.val ≠ p.val; have := p.isLt; omega0
      rw [ite_eq_right hiNotR, ite_eq_right hjNotL, Int.add_zero, Int.add_zero]
      rw [hiEq, hjEq, get_hermitianBlock_lr (A.addBasis p q) (B.addBasis p q) i' j',
          get_hermitianBlock_lr A B i' j', get_hermitianBlock_lr A B i' q,
          get_hermitianBlock_lr A B q j', get_hermitianBlock_lr A B q q]
      unfold IntMat.addBasis; rw [IntMat.get_ofFn]; dsimp only [pL, pR]
      by_cases hip : i'.val = p.val <;> by_cases hjp : j'.val = p.val
      · have hjpR : k + j'.val = k + p.val := by omega0
        repeat rw [ite_eq_left hip]
        repeat rw [ite_eq_left hjp]
        repeat rw [ite_eq_left hjpR]
        rw [ite_eq_left ⟨hip, hjp⟩]
        clear hip hjp hjpR; omega0
      · have hjpR : k + j'.val ≠ k + p.val := by omega0
        have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hjp z.2
        repeat rw [ite_eq_left hip]
        repeat rw [ite_eq_right hjp]
        repeat rw [ite_eq_right hjpR]
        rw [ite_eq_right hNot]
        clear hip hjp hjpR hNot; omega0
      · have hjpR : k + j'.val = k + p.val := by omega0
        have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hip z.1
        repeat rw [ite_eq_right hip]
        repeat rw [ite_eq_left hjp]
        repeat rw [ite_eq_left hjpR]
        rw [ite_eq_right hNot]
        clear hip hjp hjpR hNot; omega0
      · have hjpR : k + j'.val ≠ k + p.val := by omega0
        have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hip z.1
        repeat rw [ite_eq_right hip]
        repeat rw [ite_eq_right hjp]
        repeat rw [ite_eq_right hjpR]
        rw [ite_eq_right hNot]
        clear hip hjp hjpR hNot; omega0
    · let i' : Fin k := ⟨i.val - k, by have := i.isLt; omega0⟩
      let j' : Fin k := ⟨j.val, hj⟩
      have hiEq : i = ⟨k + i'.val, Nat.add_lt_add_left i'.isLt k⟩ :=
        Fin.ext (show i.val = k + (i.val - k) by omega0)
      have hjEq : j = ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt (Nat.le_add_right _ _)⟩ := rfl
      have hiNotL : i.val ≠ pL.val := by change i.val ≠ p.val; have := p.isLt; omega0
      have hjNotR : j.val ≠ pR.val := by change j.val ≠ k + p.val; omega0
      rw [ite_eq_right hiNotL, ite_eq_right hjNotR, Int.add_zero, Int.add_zero]
      rw [hiEq, hjEq, get_hermitianBlock_rl (A.addBasis p q) (B.addBasis p q) i' j',
          get_hermitianBlock_rl A B i' j', get_hermitianBlock_rl A B i' q,
          get_hermitianBlock_rl A B q j', get_hermitianBlock_rl A B q q]
      unfold IntMat.addBasis; rw [IntMat.get_ofFn]; dsimp only [pL, pR]
      by_cases hip : i'.val = p.val <;> by_cases hjp : j'.val = p.val
      · have hipR : k + i'.val = k + p.val := by omega0
        repeat rw [ite_eq_left hip]
        repeat rw [ite_eq_left hipR]
        repeat rw [ite_eq_left hjp]
        rw [ite_eq_left ⟨hip, hjp⟩]
        clear hip hjp hipR; omega0
      · have hipR : k + i'.val = k + p.val := by omega0
        have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hjp z.2
        repeat rw [ite_eq_left hip]
        repeat rw [ite_eq_left hipR]
        repeat rw [ite_eq_right hjp]
        rw [ite_eq_right hNot]
        clear hip hjp hipR hNot; omega0
      · have hipR : k + i'.val ≠ k + p.val := by omega0
        have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hip z.1
        repeat rw [ite_eq_right hip]
        repeat rw [ite_eq_right hipR]
        repeat rw [ite_eq_left hjp]
        rw [ite_eq_right hNot]
        clear hip hjp hipR hNot; omega0
      · have hipR : k + i'.val ≠ k + p.val := by omega0
        have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hip z.1
        repeat rw [ite_eq_right hip]
        repeat rw [ite_eq_right hipR]
        repeat rw [ite_eq_right hjp]
        rw [ite_eq_right hNot]
        clear hip hjp hipR hNot; omega0
    · let i' : Fin k := ⟨i.val - k, by have := i.isLt; omega0⟩
      let j' : Fin k := ⟨j.val - k, by have := j.isLt; omega0⟩
      have hiEq : i = ⟨k + i'.val, Nat.add_lt_add_left i'.isLt k⟩ :=
        Fin.ext (show i.val = k + (i.val - k) by omega0)
      have hjEq : j = ⟨k + j'.val, Nat.add_lt_add_left j'.isLt k⟩ :=
        Fin.ext (show j.val = k + (j.val - k) by omega0)
      have hiNotL : i.val ≠ pL.val := by change i.val ≠ p.val; have := p.isLt; omega0
      have hjNotL : j.val ≠ pL.val := by change j.val ≠ p.val; have := p.isLt; omega0
      rw [ite_eq_right hiNotL, ite_eq_right hjNotL, Int.add_zero, Int.add_zero]
      rw [hiEq, hjEq, get_hermitianBlock_rr (A.addBasis p q) (B.addBasis p q) i' j',
          get_hermitianBlock_rr A B i' j', get_hermitianBlock_rr A B i' q,
          get_hermitianBlock_rr A B q j', get_hermitianBlock_rr A B q q]
      unfold IntMat.addBasis; rw [IntMat.get_ofFn]; dsimp only [pL, pR]
      by_cases hip : i'.val = p.val <;> by_cases hjp : j'.val = p.val
      · have hipR : k + i'.val = k + p.val := by omega0
        have hjpR : k + j'.val = k + p.val := by omega0
        repeat rw [ite_eq_left hip]
        repeat rw [ite_eq_left hipR]
        repeat rw [ite_eq_left hjp]
        repeat rw [ite_eq_left hjpR]
        rw [ite_eq_left ⟨hip, hjp⟩]
        clear hip hjp hipR hjpR; omega0
      · have hipR : k + i'.val = k + p.val := by omega0
        have hjpR : k + j'.val ≠ k + p.val := by omega0
        have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hjp z.2
        repeat rw [ite_eq_left hip]
        repeat rw [ite_eq_left hipR]
        repeat rw [ite_eq_right hjp]
        repeat rw [ite_eq_right hjpR]
        rw [ite_eq_right hNot]
        clear hip hjp hipR hjpR hNot; omega0
      · have hipR : k + i'.val ≠ k + p.val := by omega0
        have hjpR : k + j'.val = k + p.val := by omega0
        have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hip z.1
        repeat rw [ite_eq_right hip]
        repeat rw [ite_eq_right hipR]
        repeat rw [ite_eq_left hjp]
        repeat rw [ite_eq_left hjpR]
        rw [ite_eq_right hNot]
        clear hip hjp hipR hjpR hNot; omega0
      · have hipR : k + i'.val ≠ k + p.val := by omega0
        have hjpR : k + j'.val ≠ k + p.val := by omega0
        have hNot : ¬ (i'.val = p.val ∧ j'.val = p.val) := fun z => hip z.1
        repeat rw [ite_eq_right hip]
        repeat rw [ite_eq_right hipR]
        repeat rw [ite_eq_right hjp]
        repeat rw [ite_eq_right hjpR]
        rw [ite_eq_right hNot]
        clear hip hjp hipR hjpR hNot; omega0
  exact sylvesterInertia_congruent M (hermitianBlock (A.addBasis p q) (B.addBasis p q))
    (isSymmetric_hermitianBlock hSym hSkew) (isSymmetric_hermitianBlock hSymAdd hSkewAdd) P hInjP hCong

/-- Complex basis shift `e_p ↦ e_p + i e_q` (`p ≠ q`) on `hermitianBlock 0 B` produces
`hermitianBlock A' B` with symmetric `A'` satisfying `A'_{p, p} = 2 B_{q, p}` and identical
Sylvester inertia. -/
private theorem sylvesterInertia_hermitianBlock_complexShift {k : Nat} (p q : Fin k)
    (hpq : p.val ≠ q.val) (B : IntMat k) (hSkew : IsSkewSymmetric B) :
    let A' : IntMat k := IntMat.ofFn (fun i j =>
      (if i.val = p.val then B.get q j else 0) + (if j.val = p.val then B.get q i else 0))
    IsSymmetric A' ∧ A'.get p p = 2 * B.get q p ∧
      sylvesterInertia (hermitianBlock A' B) = sylvesterInertia (hermitianBlock (IntMat.zero k) B) := by
  let A' : IntMat k := IntMat.ofFn (fun i j =>
    (if i.val = p.val then B.get q j else 0) + (if j.val = p.val then B.get q i else 0))
  have hA'get : ∀ i j : Fin k, A'.get i j =
      (if i.val = p.val then B.get q j else 0) + (if j.val = p.val then B.get q i else 0) :=
    fun i j => IntMat.get_ofFn _ i j
  have hSymA' : IsSymmetric A' := fun i j => by
    rw [hA'get i j, hA'get j i]; omega0
  have hApp : A'.get p p = 2 * B.get q p := by
    rw [hA'get p p, ite_eq_left rfl]; omega0
  refine ⟨hSymA', hApp, ?_⟩
  let pL : Fin (k + k) := ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)⟩
  let qL : Fin (k + k) := ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩
  let pR : Fin (k + k) := ⟨k + p.val, Nat.add_lt_add_left p.isLt k⟩
  let qR : Fin (k + k) := ⟨k + q.val, Nat.add_lt_add_left q.isLt k⟩
  -- Row i of P: e_pL ↦ e_pL + e_qR, e_pR ↦ e_pR - e_qL, other basis vectors unchanged.
  let P : Fin (k + k) → Fin (k + k) → Int := fun i r =>
    (if r.val = i.val then 1 else 0) +
    (if i.val = pL.val ∧ r.val = qR.val then 1 else 0) +
    (if i.val = pR.val ∧ r.val = qL.val then -1 else 0)
  have hSumRow : ∀ (i : Fin (k + k)) (f : Fin (k + k) → Int),
      sumFinInt (fun r => P i r * f r) =
        f i + (if i.val = pL.val then f qR else 0) - (if i.val = pR.val then f qL else 0) := by
    intro i f
    have h1 : sumFinInt (fun r => P i r * f r) =
        sumFinInt (fun r => (if r.val = i.val then f i else 0) +
          ((if i.val = pL.val ∧ r.val = qR.val then f qR else 0) +
           (if i.val = pR.val ∧ r.val = qL.val then -f qL else 0))) :=
      sumFinInt_congr (fun r => by
        change ((if r.val = i.val then (1 : Int) else 0) +
          (if i.val = pL.val ∧ r.val = qR.val then 1 else 0) +
          (if i.val = pR.val ∧ r.val = qL.val then -1 else 0)) * f r = _
        rw [Arithmetic.add_mul, Arithmetic.add_mul]
        have ha : (if r.val = i.val then (1 : Int) else 0) * f r = if r.val = i.val then f i else 0 := by
          cases decEq r.val i.val with
          | isTrue h => rw [ite_eq_left h, ite_eq_left h, Fin.ext h, Int.one_mul]
          | isFalse h => rw [ite_eq_right h, ite_eq_right h, Arithmetic.zero_mul]
        have hb : (if i.val = pL.val ∧ r.val = qR.val then (1 : Int) else 0) * f r =
            if i.val = pL.val ∧ r.val = qR.val then f qR else 0 := by
          by_cases h : i.val = pL.val ∧ r.val = qR.val
          · rw [ite_eq_left h, ite_eq_left h, Fin.ext h.2, Int.one_mul]
          · rw [ite_eq_right h, ite_eq_right h, Arithmetic.zero_mul]
        have hc : (if i.val = pR.val ∧ r.val = qL.val then (-1 : Int) else 0) * f r =
            if i.val = pR.val ∧ r.val = qL.val then -f qL else 0 := by
          by_cases h : i.val = pR.val ∧ r.val = qL.val
          · rw [ite_eq_left h, ite_eq_left h, Fin.ext h.2, Arithmetic.neg_one_mul]
          · rw [ite_eq_right h, ite_eq_right h, Arithmetic.zero_mul]
        rw [ha, hb, hc]; omega0)
    rw [h1, sumFinInt_add, sumFinInt_add, sumFinInt_single i]
    have hL : sumFinInt (fun r : Fin (k + k) => if i.val = pL.val ∧ r.val = qR.val then f qR else 0) =
        if i.val = pL.val then f qR else 0 := by
      cases decEq i.val pL.val with
      | isTrue h =>
          rw [ite_eq_left h]
          have hS := sumFinInt_congr (fun r : Fin (k + k) => show
              (if i.val = pL.val ∧ r.val = qR.val then f qR else 0) = if r.val = qR.val then f qR else 0 by
            cases decEq r.val qR.val with
            | isTrue hr => rw [ite_eq_left ⟨h, hr⟩, ite_eq_left hr]
            | isFalse hr => rw [ite_eq_right (fun z => hr z.2), ite_eq_right hr])
          exact hS.trans (sumFinInt_single qR _)
      | isFalse h =>
          rw [ite_eq_right h]
          exact (sumFinInt_congr (fun r => ite_eq_right (fun z => h z.1))).trans sumFinInt_zero
    have hR : sumFinInt (fun r : Fin (k + k) => if i.val = pR.val ∧ r.val = qL.val then -f qL else 0) =
        -(if i.val = pR.val then f qL else 0) := by
      cases decEq i.val pR.val with
      | isTrue h =>
          rw [ite_eq_left h]
          have hS := sumFinInt_congr (fun r : Fin (k + k) => show
              (if i.val = pR.val ∧ r.val = qL.val then -f qL else 0) = if r.val = qL.val then -f qL else 0 by
            cases decEq r.val qL.val with
            | isTrue hr => rw [ite_eq_left ⟨h, hr⟩, ite_eq_left hr]
            | isFalse hr => rw [ite_eq_right (fun z => hr z.2), ite_eq_right hr])
          exact hS.trans (sumFinInt_single qL _)
      | isFalse h =>
          rw [ite_eq_right h]
          exact (sumFinInt_congr (fun r => ite_eq_right (fun z => h z.1))).trans sumFinInt_zero
    rw [hL, hR]; omega0
  have hSumCol : ∀ (r : Fin (k + k)) (x : Fin (k + k) → Int),
      sumFinInt (fun j => P j r * x j) =
        x r + (if r.val = qR.val then x pL else 0) - (if r.val = qL.val then x pR else 0) := by
    intro r x
    have h1 : sumFinInt (fun j => P j r * x j) =
        sumFinInt (fun j => (if j.val = r.val then x r else 0) +
          ((if j.val = pL.val ∧ r.val = qR.val then x pL else 0) +
           (if j.val = pR.val ∧ r.val = qL.val then -x pR else 0))) :=
      sumFinInt_congr (fun j => by
        change ((if r.val = j.val then (1 : Int) else 0) +
          (if j.val = pL.val ∧ r.val = qR.val then 1 else 0) +
          (if j.val = pR.val ∧ r.val = qL.val then -1 else 0)) * x j = _
        rw [Arithmetic.add_mul, Arithmetic.add_mul]
        have ha : (if r.val = j.val then (1 : Int) else 0) * x j = if j.val = r.val then x r else 0 := by
          cases decEq j.val r.val with
          | isTrue h => rw [ite_eq_left h.symm, ite_eq_left h, Fin.ext h, Int.one_mul]
          | isFalse h => rw [ite_eq_right (fun z => h z.symm), ite_eq_right h, Arithmetic.zero_mul]
        have hb : (if j.val = pL.val ∧ r.val = qR.val then (1 : Int) else 0) * x j =
            if j.val = pL.val ∧ r.val = qR.val then x pL else 0 := by
          by_cases h : j.val = pL.val ∧ r.val = qR.val
          · rw [ite_eq_left h, ite_eq_left h, Fin.ext h.1, Int.one_mul]
          · rw [ite_eq_right h, ite_eq_right h, Arithmetic.zero_mul]
        have hc : (if j.val = pR.val ∧ r.val = qL.val then (-1 : Int) else 0) * x j =
            if j.val = pR.val ∧ r.val = qL.val then -x pR else 0 := by
          by_cases h : j.val = pR.val ∧ r.val = qL.val
          · rw [ite_eq_left h, ite_eq_left h, Fin.ext h.1, Arithmetic.neg_one_mul]
          · rw [ite_eq_right h, ite_eq_right h, Arithmetic.zero_mul]
        rw [ha, hb, hc]; omega0)
    rw [h1, sumFinInt_add, sumFinInt_add, sumFinInt_single r]
    have hL : sumFinInt (fun j : Fin (k + k) => if j.val = pL.val ∧ r.val = qR.val then x pL else 0) =
        if r.val = qR.val then x pL else 0 := by
      cases decEq r.val qR.val with
      | isTrue h =>
          rw [ite_eq_left h]
          have hS := sumFinInt_congr (fun j : Fin (k + k) => show
              (if j.val = pL.val ∧ r.val = qR.val then x pL else 0) = if j.val = pL.val then x pL else 0 by
            cases decEq j.val pL.val with
            | isTrue hj => rw [ite_eq_left ⟨hj, h⟩, ite_eq_left hj]
            | isFalse hj => rw [ite_eq_right (fun z => hj z.1), ite_eq_right hj])
          exact hS.trans (sumFinInt_single pL _)
      | isFalse h =>
          rw [ite_eq_right h]
          exact (sumFinInt_congr (fun j => ite_eq_right (fun z => h z.2))).trans sumFinInt_zero
    have hR : sumFinInt (fun j : Fin (k + k) => if j.val = pR.val ∧ r.val = qL.val then -x pR else 0) =
        -(if r.val = qL.val then x pR else 0) := by
      cases decEq r.val qL.val with
      | isTrue h =>
          rw [ite_eq_left h]
          have hS := sumFinInt_congr (fun j : Fin (k + k) => show
              (if j.val = pR.val ∧ r.val = qL.val then -x pR else 0) = if j.val = pR.val then -x pR else 0 by
            cases decEq j.val pR.val with
            | isTrue hj => rw [ite_eq_left ⟨hj, h⟩, ite_eq_left hj]
            | isFalse hj => rw [ite_eq_right (fun z => hj z.1), ite_eq_right hj])
          exact hS.trans (sumFinInt_single pR _)
      | isFalse h =>
          rw [ite_eq_right h]
          exact (sumFinInt_congr (fun j => ite_eq_right (fun z => h z.2))).trans sumFinInt_zero
    rw [hL, hR]; omega0
  have hInjP : ∀ x : Fin (k + k) → Int,
      (∀ r, sumFinInt (fun j => P j r * x j) = 0) → ∀ j, x j = 0 := by
    intro x hZero
    have hxpL : x pL = 0 := by
      have hp1 : pL.val ≠ qR.val := by change p.val ≠ k + q.val; have := p.isLt; omega0
      have hp2 : pL.val ≠ qL.val := hpq
      have h := hZero pL
      rw [hSumCol, ite_eq_right hp1, ite_eq_right hp2] at h; omega0
    have hxpR : x pR = 0 := by
      have hp1 : pR.val ≠ qR.val := by change k + p.val ≠ k + q.val; omega0
      have hp2 : pR.val ≠ qL.val := by change k + p.val ≠ q.val; have := q.isLt; omega0
      have h := hZero pR
      rw [hSumCol, ite_eq_right hp1, ite_eq_right hp2] at h; omega0
    intro j
    have h := hZero j
    rw [hSumCol, hxpL, hxpR] at h
    cases decEq j.val qR.val with
    | isTrue h1 =>
        have h2 : j.val ≠ qL.val := by
          have h1' : j.val = k + q.val := h1
          change j.val ≠ q.val
          have := q.isLt; omega0
        rw [ite_eq_left h1, ite_eq_right h2] at h; omega0
    | isFalse h1 =>
        rw [ite_eq_right h1] at h
        cases decEq j.val qL.val with
        | isTrue h2 => rw [ite_eq_left h2] at h; omega0
        | isFalse h2 => rw [ite_eq_right h2] at h; omega0
  let M0 := hermitianBlock (IntMat.zero k) B
  have hCong : ∀ i j : Fin (k + k),
      (hermitianBlock A' B).get i j =
        sumFinInt (fun r => sumFinInt (fun c => P i r * M0.get r c * P j c)) := by
    intro i j
    have hRewrite : sumFinInt (fun r => sumFinInt (fun c => P i r * M0.get r c * P j c)) =
        sumFinInt (fun r => P i r * sumFinInt (fun c => P j c * M0.get r c)) :=
      sumFinInt_congr (fun r => by
        rw [← sumFinInt_mul_left]
        exact sumFinInt_congr (fun c => by
          rw [Arithmetic.mul_assoc (P i r) (M0.get r c) (P j c),
              Arithmetic.mul_comm (M0.get r c) (P j c)]))
    rw [hRewrite, hSumRow i]
    have hC : ∀ r : Fin (k + k), sumFinInt (fun c => P j c * M0.get r c) =
        M0.get r j + (if j.val = pL.val then M0.get r qR else 0) -
          (if j.val = pR.val then M0.get r qL else 0) := fun r => hSumRow j (fun c => M0.get r c)
    rw [hC i, hC qR, hC qL]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · let i' : Fin k := ⟨i.val, hi⟩
      let j' : Fin k := ⟨j.val, hj⟩
      have hiEq : i = ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right _ _)⟩ := rfl
      have hjEq : j = ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt (Nat.le_add_right _ _)⟩ := rfl
      have hiNotR : i.val ≠ pR.val := by change i.val ≠ k + p.val; omega0
      have hjNotR : j.val ≠ pR.val := by change j.val ≠ k + p.val; omega0
      rw [ite_eq_right hiNotR, ite_eq_right hjNotR]
      rw [hiEq, hjEq, get_hermitianBlock_ll A' B i' j', hA'get i' j',
          get_hermitianBlock_ll (IntMat.zero k) B i' j', IntMat.get_zero,
          get_hermitianBlock_lr (IntMat.zero k) B i' q,
          get_hermitianBlock_rl (IntMat.zero k) B q j',
          get_hermitianBlock_rr (IntMat.zero k) B q q, IntMat.get_zero]
      have hSq : -B.get i' q = B.get q i' := by have := hSkew i' q; omega0
      rw [hSq]
      dsimp only [pL, pR]
      by_cases hip : i'.val = p.val <;> by_cases hjp : j'.val = p.val
      · rw [ite_eq_left hip, ite_eq_left hjp]; omega0
      · rw [ite_eq_left hip, ite_eq_right hjp]; omega0
      · rw [ite_eq_right hip, ite_eq_left hjp]; omega0
      · rw [ite_eq_right hip, ite_eq_right hjp]; omega0
    · let i' : Fin k := ⟨i.val, hi⟩
      let j' : Fin k := ⟨j.val - k, by have := j.isLt; omega0⟩
      have hiEq : i = ⟨i'.val, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right _ _)⟩ := rfl
      have hjEq : j = ⟨k + j'.val, Nat.add_lt_add_left j'.isLt k⟩ :=
        Fin.ext (show j.val = k + (j.val - k) by omega0)
      have hiNotR : i.val ≠ pR.val := by change i.val ≠ k + p.val; omega0
      have hjNotL : j.val ≠ pL.val := by change j.val ≠ p.val; have := p.isLt; omega0
      rw [ite_eq_right hiNotR, ite_eq_right hjNotL]
      rw [hiEq, hjEq, get_hermitianBlock_lr A' B i' j',
          get_hermitianBlock_lr (IntMat.zero k) B i' j',
          get_hermitianBlock_ll (IntMat.zero k) B i' q, IntMat.get_zero,
          get_hermitianBlock_rr (IntMat.zero k) B q j', IntMat.get_zero,
          get_hermitianBlock_rl (IntMat.zero k) B q q, isSkewSymmetric_diag_zero hSkew q]
      by_cases hip : i'.val = p.val <;> by_cases hjp : k + j'.val = pR.val
      · rw [ite_eq_left hip, ite_eq_left hjp]; omega0
      · rw [ite_eq_left hip, ite_eq_right hjp]; omega0
      · rw [ite_eq_right hip, ite_eq_left hjp]; omega0
      · rw [ite_eq_right hip, ite_eq_right hjp]; omega0
    · let i' : Fin k := ⟨i.val - k, by have := i.isLt; omega0⟩
      let j' : Fin k := ⟨j.val, hj⟩
      have hiEq : i = ⟨k + i'.val, Nat.add_lt_add_left i'.isLt k⟩ :=
        Fin.ext (show i.val = k + (i.val - k) by omega0)
      have hjEq : j = ⟨j'.val, Nat.lt_of_lt_of_le j'.isLt (Nat.le_add_right _ _)⟩ := rfl
      have hiNotL : i.val ≠ pL.val := by change i.val ≠ p.val; have := p.isLt; omega0
      have hjNotR : j.val ≠ pR.val := by change j.val ≠ k + p.val; omega0
      rw [ite_eq_right hiNotL, ite_eq_right hjNotR]
      rw [hiEq, hjEq, get_hermitianBlock_rl A' B i' j',
          get_hermitianBlock_rl (IntMat.zero k) B i' j',
          get_hermitianBlock_rr (IntMat.zero k) B i' q, IntMat.get_zero,
          get_hermitianBlock_ll (IntMat.zero k) B q j', IntMat.get_zero,
          get_hermitianBlock_lr (IntMat.zero k) B q q, isSkewSymmetric_diag_zero hSkew q]
      by_cases hip : k + i'.val = pR.val <;> by_cases hjp : j'.val = p.val
      · rw [ite_eq_left hip, ite_eq_left hjp]; omega0
      · rw [ite_eq_left hip, ite_eq_right hjp]; omega0
      · rw [ite_eq_right hip, ite_eq_left hjp]; omega0
      · rw [ite_eq_right hip, ite_eq_right hjp]; omega0
    · let i' : Fin k := ⟨i.val - k, by have := i.isLt; omega0⟩
      let j' : Fin k := ⟨j.val - k, by have := j.isLt; omega0⟩
      have hiEq : i = ⟨k + i'.val, Nat.add_lt_add_left i'.isLt k⟩ :=
        Fin.ext (show i.val = k + (i.val - k) by omega0)
      have hjEq : j = ⟨k + j'.val, Nat.add_lt_add_left j'.isLt k⟩ :=
        Fin.ext (show j.val = k + (j.val - k) by omega0)
      have hiNotL : i.val ≠ pL.val := by change i.val ≠ p.val; have := p.isLt; omega0
      have hjNotL : j.val ≠ pL.val := by change j.val ≠ p.val; have := p.isLt; omega0
      rw [ite_eq_right hiNotL, ite_eq_right hjNotL]
      rw [hiEq, hjEq, get_hermitianBlock_rr A' B i' j', hA'get i' j',
          get_hermitianBlock_rr (IntMat.zero k) B i' j', IntMat.get_zero,
          get_hermitianBlock_rl (IntMat.zero k) B i' q,
          get_hermitianBlock_lr (IntMat.zero k) B q j',
          get_hermitianBlock_ll (IntMat.zero k) B q q, IntMat.get_zero]
      have hSq : -B.get i' q = B.get q i' := by have := hSkew i' q; omega0
      by_cases hip : i'.val = p.val <;> by_cases hjp : j'.val = p.val
      · have hipR : k + i'.val = pR.val := by change k + i'.val = k + p.val; omega0
        have hjpR : k + j'.val = pR.val := by change k + j'.val = k + p.val; omega0
        rw [ite_eq_left hip, ite_eq_left hipR, ite_eq_left hjp, ite_eq_left hjpR]; omega0
      · have hipR : k + i'.val = pR.val := by change k + i'.val = k + p.val; omega0
        have hjpR : k + j'.val ≠ pR.val := by change k + j'.val ≠ k + p.val; omega0
        rw [ite_eq_left hip, ite_eq_left hipR, ite_eq_right hjp, ite_eq_right hjpR]; omega0
      · have hipR : k + i'.val ≠ pR.val := by change k + i'.val ≠ k + p.val; omega0
        have hjpR : k + j'.val = pR.val := by change k + j'.val = k + p.val; omega0
        rw [ite_eq_right hip, ite_eq_right hipR, ite_eq_left hjp, ite_eq_left hjpR]; omega0
      · have hipR : k + i'.val ≠ pR.val := by change k + i'.val ≠ k + p.val; omega0
        have hjpR : k + j'.val ≠ pR.val := by change k + j'.val ≠ k + p.val; omega0
        rw [ite_eq_right hip, ite_eq_right hipR, ite_eq_right hjp, ite_eq_right hjpR]; omega0
  exact sylvesterInertia_congruent M0 (hermitianBlock A' B)
    (isSymmetric_hermitianBlock (isSymmetric_zero k) hSkew) (isSymmetric_hermitianBlock hSymA' hSkew)
    P hInjP hCong

/-- **Hermitian even-inertia theorem**: for every `k`, symmetric `A : IntMat k`, and
skew-symmetric `B : IntMat k`, all three Sylvester inertia components `(pos, neg, nullity)` of
the `2k × 2k` real-block matrix `hermitianBlock A B` are even. -/
theorem sylvesterInertia_hermitianBlock_even :
    ∀ {k : Nat} (A B : IntMat k), IsSymmetric A → IsSkewSymmetric B →
      (sylvesterInertia (hermitianBlock A B)).pos % 2 = 0 ∧
      (sylvesterInertia (hermitianBlock A B)).neg % 2 = 0 ∧
      (sylvesterInertia (hermitianBlock A B)).nullity % 2 = 0
  | 0, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | m + 1, A, B, hSym, hSkew => by
      have hFromDiag : ∀ (A1 B1 : IntMat (m + 1)), IsSymmetric A1 → IsSkewSymmetric B1 →
          ∀ p : Fin (m + 1), A1.get p p ≠ 0 →
            (sylvesterInertia (hermitianBlock A1 B1)).pos % 2 = 0 ∧
            (sylvesterInertia (hermitianBlock A1 B1)).neg % 2 = 0 ∧
            (sylvesterInertia (hermitianBlock A1 B1)).nullity % 2 = 0 := by
        intro A1 B1 hSym1 hSkew1 p hpNe
        have hSymS : IsSymmetric (A1.swap0 p) := fun i j => by
          unfold IntMat.swap0; rw [IntMat.get_ofFn, IntMat.get_ofFn]; exact hSym1 _ _
        have hSkewS : IsSkewSymmetric (B1.swap0 p) := fun i j => by
          unfold IntMat.swap0; rw [IntMat.get_ofFn, IntMat.get_ofFn]; exact hSkew1 _ _
        have h0Ne : (A1.swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 := by
          unfold IntMat.swap0; rw [IntMat.get_ofFn]; exact hpNe
        rcases hermitianBlock_pivot0 (A1.swap0 p) (B1.swap0 p) hSymS hSkewS h0Ne with
          ⟨A', B', hSym', hSkew', hStep⟩
        have ⟨hp, hn, hz⟩ := sylvesterInertia_hermitianBlock_even A' B' hSym' hSkew'
        rw [← sylvesterInertia_hermitianBlock_swap0 p A1 B1 hSym1 hSkew1, hStep]
        by_cases hPos : 0 < (A1.swap0 p).get ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩
        · rw [ite_eq_left hPos]; dsimp only; exact ⟨by omega0, hn, hz⟩
        · rw [ite_eq_right hPos]; dsimp only; exact ⟨hp, by omega0, hz⟩
      cases hDiagA : findDiagPivot A with
      | some p => exact hFromDiag A B hSym hSkew p (findDiagPivot_some_ne A p hDiagA)
      | none =>
          have hDiagZero : ∀ i : Fin (m + 1), A.get i i = 0 := findDiagPivot_none_allZero A hDiagA
          cases hOffA : findOffDiagPivot A with
          | some pq =>
              rcases pq with ⟨p, q⟩
              have ⟨hLt, hNe⟩ := findOffDiagPivot_some_spec A p q hOffA
              have hpq : p.val ≠ q.val := by omega0
              have hSymAdd : IsSymmetric (A.addBasis p q) := isSymmetric_addBasis p q hSym
              have hSkewAdd : IsSkewSymmetric (B.addBasis p q) := isSkewSymmetric_addBasis_h p q hSkew
              have hppNe : (A.addBasis p q).get p p ≠ 0 := by
                unfold IntMat.addBasis; rw [IntMat.get_ofFn]; dsimp only
                rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩,
                    hDiagZero p, hDiagZero q, hSym q p]
                omega0
              rw [← sylvesterInertia_hermitianBlock_addBasis p q hpq A B hSym hSkew]
              exact hFromDiag (A.addBasis p q) (B.addBasis p q) hSymAdd hSkewAdd p hppNe
          | none =>
              have hAZero : A = IntMat.zero (m + 1) := IntMat.ext (fun i j => by
                rw [IntMat.get_zero]
                cases Nat.decLt i.val j.val with
                | isTrue hLt => exact findOffDiagPivot_none_allZero A hOffA i j hLt
                | isFalse hGe =>
                    cases Nat.decLt j.val i.val with
                    | isTrue hGt => rw [hSym i j]; exact findOffDiagPivot_none_allZero A hOffA j i hGt
                    | isFalse hLe =>
                        have hEq : i = j := Fin.ext (by omega0)
                        rw [hEq]; exact hDiagZero j)
              cases hOffB : findOffDiagPivot B with
              | some pq =>
                  rcases pq with ⟨p, q⟩
                  have ⟨hLt, hNe⟩ := findOffDiagPivot_some_spec B p q hOffB
                  have hpq : p.val ≠ q.val := by omega0
                  have hShift := sylvesterInertia_hermitianBlock_complexShift p q hpq B hSkew
                  have hBqpNe : B.get q p ≠ 0 := by
                    have h := hSkew p q; omega0
                  have hppNe : (IntMat.ofFn (fun i j : Fin (m + 1) =>
                      (if i.val = p.val then B.get q j else 0) +
                      (if j.val = p.val then B.get q i else 0))).get p p ≠ 0 := by
                    rw [hShift.2.1]; omega0
                  rw [hAZero, ← hShift.2.2]
                  exact hFromDiag _ B hShift.1 hSkew p hppNe
              | none =>
                  have hBZero : B = IntMat.zero (m + 1) := IntMat.ext (fun i j => by
                    rw [IntMat.get_zero]
                    cases Nat.decLt i.val j.val with
                    | isTrue hLt => exact findOffDiagPivot_none_allZero B hOffB i j hLt
                    | isFalse hGe =>
                        cases Nat.decLt j.val i.val with
                        | isTrue hGt =>
                            rw [hSkew i j, findOffDiagPivot_none_allZero B hOffB j i hGt]; rfl
                        | isFalse hLe =>
                            have hEq : i = j := Fin.ext (by omega0)
                            rw [hEq]; exact isSkewSymmetric_diag_zero hSkew j)
                  have hAllZero : hermitianBlock A B = IntMat.zero ((m + 1) + (m + 1)) := by
                    rw [hAZero, hBZero]
                    refine IntMat.ext (fun i j => ?_)
                    unfold hermitianBlock
                    rw [IntMat.get_ofFn, IntMat.get_zero]
                    by_cases hi : i.val < m + 1 <;> by_cases hj : j.val < m + 1
                    · rw [dite_eq_left hi, dite_eq_left hj, IntMat.get_zero]
                    · rw [dite_eq_left hi, dite_eq_right hj, IntMat.get_zero]; rfl
                    · rw [dite_eq_right hi, dite_eq_left hj, IntMat.get_zero]
                    · rw [dite_eq_right hi, dite_eq_right hj, IntMat.get_zero]
                  rw [hAllZero, sylvesterInertia_zero]
                  exact ⟨rfl, rfl, show ((m + 1) + (m + 1)) % 2 = 0 by omega0⟩

end

end Purelib.LinearAlgebra.Matrix.Integral.Hermitian
