module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.NormalBasis
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Algebra.Radical.CharPoly
public import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Nat.Remainder
import Purelib.NumberTheory.Prime.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Quotient-free base change, rational Lagrange resolvents, and Kummer cyclic descent

Constructs the quotient-free base change `E ⊗_F B` (`baseChangeAlg`), proves the
multiplicativity of commutative-ring determinants (`det_mul`) over arbitrary
commutative rings with possible zero divisors, establishes the rational
circulant-determinant unit theorem for Lagrange resolvents `R_1(α)` using only
`∑_{j < p} ζ^j = 0`, and constructs the explicit `K`-algebra Kummer isomorphism
`E ⊗_F B ≃_K B[U]/(U^p - r)`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_zero sumFin_succ sumFin_congr sumFin_add sumFin_sub sumFin_neg
   sumFin_mul_left sumFin_mul_right sumFin_swap sumFin_ite_eq sumFin_split)
open Purelib.Algebra.Radical.CharPoly
  (Mat finSum finSum_congr finSum_zero finSum_add finSum_neg finSum_mul_left finSum_mul_right
   finSum_swap finSum_single altSign altSign_zero altSign_succ altSign_add altSign_mul_self
   skipIdx skipIdx_zero skipIdx_ne minor det det_congr updateCol updateCol_self
   det_updateCol_add det_swapAdjCols det_zero_of_eq_cols matMul)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Bool
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Nat
open Purelib.Data.Vector.Basic (vector_ext vectorOfFn vectorOfFn_apply)

/-! ### Finite products and commutative-ring determinant multiplicativity -/

section RingDet

private theorem comm_mul_pow {R : Type*} [CommRing R] (a b : R) :
    (n : Nat) → (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [pow_zero, pow_zero, pow_zero, mul_one]
  | n + 1 => by rw [pow_succ, pow_succ, pow_succ, comm_mul_pow a b n]; ring1

private theorem pred_lt_of_ne_zero {N n : Nat} (hLt : n < N + 1) (hNe : n ≠ 0) : n - 1 < N := by
  cases n with
  | zero => exact False.elim (hNe rfl)
  | succ m => exact Nat.lt_of_succ_lt_succ hLt

private theorem eq_pred_add_one {n : Nat} (hNe : n ≠ 0) : n = (n - 1) + 1 := by
  cases n with
  | zero => exact False.elim (hNe rfl)
  | succ m => rfl

private theorem pred_ge_of_gt {a b : Nat} (h : a < b) : ¬b - 1 < a := by
  cases b with
  | zero => exact False.elim (Nat.not_lt_zero a h)
  | succ m => exact Nat.not_lt_of_le (Nat.le_of_lt_succ h)

private theorem eq_succ_of_pred_eq {a b : Nat} (ha : a ≠ 0) (h : a - 1 = b) : a = b + 1 := by
  cases a with
  | zero => exact False.elim (ha rfl)
  | succ m => exact congrArg Nat.succ h

private theorem not_le_succ_of_not_le_of_ne {a k : Nat} (h1 : ¬a ≤ k) (h2 : a ≠ k + 1) : ¬a ≤ k + 1 :=
  fun h => h1 (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h h2))

/-- Finite product over `Fin N` in any commutative ring. -/
@[expose] def prodFin {S : Type*} [CommRing S] : {N : Nat} → (Fin N → S) → S
  | 0, _ => 1
  | _ + 1, f => f 0 * prodFin (fun i => f i.succ)

variable {S : Type*} [CommRing S]

theorem prodFin_congr : {N : Nat} → {f g : Fin N → S} →
    (∀ i, f i = g i) → prodFin f = prodFin g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => congrArg₂ (· * ·) (h 0) (prodFin_congr fun i => h i.succ)

theorem prodFin_one : (N : Nat) → prodFin (fun _ : Fin N => (1 : S)) = 1
  | 0 => rfl
  | N + 1 => by
      change (1 : S) * prodFin (fun _ : Fin N => (1 : S)) = 1
      rw [prodFin_one N, mul_one]

theorem prodFin_const (c : S) : (N : Nat) → prodFin (fun _ : Fin N => c) = c ^ N
  | 0 => (pow_zero c).symm
  | N + 1 => by
      change c * prodFin (fun _ : Fin N => c) = c ^ (N + 1)
      rw [prodFin_const c N, pow_succ, mul_comm]

theorem prodFin_mul : {N : Nat} → (f g : Fin N → S) →
    prodFin (fun i => f i * g i) = prodFin f * prodFin g
  | 0, _, _ => (mul_one (1 : S)).symm
  | _ + 1, f, g => by
      change (f 0 * g 0) * prodFin (fun i => f i.succ * g i.succ) =
        (f 0 * prodFin (fun i => f i.succ)) * (g 0 * prodFin (fun i => g i.succ))
      rw [prodFin_mul (fun i => f i.succ) (fun i => g i.succ)]; ring1

/-- An algebra homomorphism preserves finite products `prodFin`. -/
theorem prodFin_hom {K : Type*} [CommRing K] {d1 d2 N : Nat}
    {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2}
    (φ : AlgHom A1 A2) (f : Fin N → AlgElem A1) :
    φ.toFun (prodFin f) = prodFin (fun i => φ.toFun (f i)) := by
  induction N with
  | zero => exact φ.map_one
  | succ N ih =>
      unfold prodFin
      rw [φ.map_mul, ih (fun i => f i.succ)]

/-- Pull out factor `k` from a finite product over `Fin N`. -/
theorem prodFin_split_at : {N : Nat} → (k : Fin N) → (f : Fin N → S) →
    prodFin f = f k * prodFin (fun i : Fin N => if i = k then 1 else f i)
  | 0, k, _ => Fin.elim0 k
  | N + 1, k, f => by
      refine Fin.cases ?_ ?_ k
      · change f 0 * prodFin (fun i => f i.succ) =
          f 0 * ((if (0 : Fin (N + 1)) = 0 then (1 : S) else f 0) *
            prodFin (fun i : Fin N => if i.succ = 0 then 1 else f i.succ))
        rw [ite_eq_left rfl, one_mul]
        apply congrArg (f 0 * ·)
        apply prodFin_congr; intro i
        have hNe : i.succ ≠ 0 := fun h => Nat.noConfusion (congrArg Fin.val h)
        rw [ite_eq_right hNe]
      · intro k'
        change f 0 * prodFin (fun i => f i.succ) =
          f k'.succ * ((if (0 : Fin (N + 1)) = k'.succ then (1 : S) else f 0) *
            prodFin (fun i : Fin N => if i.succ = k'.succ then 1 else f i.succ))
        have hNe0 : (0 : Fin (N + 1)) ≠ k'.succ := fun h => Nat.noConfusion (congrArg Fin.val h)
        rw [ite_eq_right hNe0]
        have hRec := prodFin_split_at k' (fun i : Fin N => f i.succ)
        have hEqTail : prodFin (fun i : Fin N => if i = k' then 1 else f i.succ) =
            prodFin (fun i : Fin N => if i.succ = k'.succ then 1 else f i.succ) := by
          apply prodFin_congr; intro i
          by_cases hEq : i = k'
          · subst hEq; rw [ite_eq_left rfl, ite_eq_left rfl]
          · have hNeS : i.succ ≠ k'.succ := fun h => hEq (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
            rw [ite_eq_right hEq, ite_eq_right hNeS]
        rw [hRec, hEqTail]; ring1

/-- Bridge between `CharPoly.finSum` and `FiniteSum.Fin.sumFin`. -/
theorem finSum_eq_sumFin : {N : Nat} → (f : Fin N → S) → finSum f = sumFin f
  | 0, _ => rfl
  | _ + 1, f => by
      rw [sumFin_succ]
      exact congrArg (f 0 + ·) (finSum_eq_sumFin (fun i => f i.succ))

/-- Identity matrix of size `N` over `S`. -/
@[expose] def idMat (N : Nat) : Mat S N := fun i j => if i = j then 1 else 0

theorem matMul_id_right {N : Nat} (A : Mat S N) (i j : Fin N) :
    matMul A (idMat N) i j = A i j := by
  unfold matMul idMat
  calc
    finSum (fun k : Fin N => A i k * (if k = j then (1 : S) else 0))
        = finSum (fun k : Fin N => if k = j then A i j else 0) := by
          apply finSum_congr; intro k
          by_cases hk : k = j
          · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
          · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
    _ = A i j := finSum_single j (A i j)

theorem matMul_id_left {N : Nat} (A : Mat S N) (i j : Fin N) :
    matMul (idMat N) A i j = A i j := by
  unfold matMul idMat
  calc
    finSum (fun k : Fin N => (if i = k then (1 : S) else 0) * A k j)
        = finSum (fun k : Fin N => if k = i then A i j else 0) := by
          apply finSum_congr; intro k
          by_cases hk : k = i
          · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
          · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk), zero_mul]
    _ = A i j := finSum_single i (A i j)

/-- Ring homomorphisms commute with `CharPoly.det`. -/
theorem det_hom {R : Type*} [CommRing R] (f : R → S)
    (h0 : f 0 = 0) (h1 : f 1 = 1) (hAdd : ∀ a b, f (a + b) = f a + f b)
    (hNeg : ∀ a, f (-a) = -f a) (hMul : ∀ a b, f (a * b) = f a * f b) :
    {N : Nat} → (A : Mat R N) → det (fun i j => f (A i j)) = f (det A)
  | 0, _ => h1.symm
  | N + 1, A => by
      have hAlt : ∀ k : Nat, f (altSign k) = altSign k := by
        intro k
        induction k with
        | zero => exact h1
        | succ k ih => rw [altSign_succ, hNeg, ih, altSign_succ]
      have hFinSum : ∀ {M : Nat} (g : Fin M → R), f (finSum g) = finSum (fun i => f (g i)) := by
        intro M
        induction M with
        | zero => intro _; exact h0
        | succ M ih =>
            intro g
            change f (g 0 + finSum (fun i => g i.succ)) = f (g 0) + finSum (fun i => f (g i.succ))
            rw [hAdd, ih]
      unfold det
      rw [hFinSum]
      apply finSum_congr; intro i
      rw [hMul, hMul, hAlt i.val, ← det_hom f h0 h1 hAdd hNeg hMul (minor A i 0)]
      rfl

/-- Determinant is homogeneous in any column `col`. -/
theorem det_updateCol_smul : {N : Nat} → (A : Mat S N) → (col : Fin N) → (c : S) → (u : Fin N → S) →
    det (updateCol A col (fun i => c * u i)) = c * det (updateCol A col u)
  | 0, _, col, _, _ => Fin.elim0 col
  | N + 1, A, col, c, u => by
      refine Fin.cases ?_ ?_ col
      · unfold det
        rw [← finSum_mul_left]
        apply finSum_congr; intro i
        have hCol1 : updateCol A 0 (fun r => c * u r) i 0 = c * u i := by
          unfold updateCol; rw [ite_eq_left rfl]
        have hCol2 : updateCol A 0 u i 0 = u i := by
          unfold updateCol; rw [ite_eq_left rfl]
        have hMin : det (minor (updateCol A 0 (fun r => c * u r)) i 0) =
            det (minor (updateCol A 0 u) i 0) := by
          apply det_congr; intro r j
          unfold minor updateCol
          rw [skipIdx_zero]
          have hNe : j.succ ≠ (0 : Fin (N + 1)) := fun h => Nat.noConfusion (congrArg Fin.val h)
          rw [ite_eq_right hNe, ite_eq_right hNe]
        rw [hCol1, hCol2, hMin]; ring1
      · intro col'
        unfold det
        rw [← finSum_mul_left]
        apply finSum_congr; intro i
        have hNe0 : (0 : Fin (N + 1)) ≠ col'.succ := fun h => Nat.noConfusion (congrArg Fin.val h)
        have hCol1 : updateCol A col'.succ (fun r => c * u r) i 0 = A i 0 := by
          unfold updateCol; rw [ite_eq_right hNe0]
        have hCol2 : updateCol A col'.succ u i 0 = A i 0 := by
          unfold updateCol; rw [ite_eq_right hNe0]
        have hD1 : det (minor (updateCol A col'.succ (fun r => c * u r)) i 0) =
            det (updateCol (minor A i 0) col' (fun r => c * u (skipIdx i r))) := by
          apply det_congr; intro r j
          unfold minor updateCol; rw [skipIdx_zero]
          by_cases hj : j = col'
          · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
          · have hjS : j.succ ≠ col'.succ := fun h => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
            rw [ite_eq_right hj, ite_eq_right hjS]; dsimp only; rw [skipIdx_zero]
        have hD2 : det (minor (updateCol A col'.succ u) i 0) =
            det (updateCol (minor A i 0) col' (fun r => u (skipIdx i r))) := by
          apply det_congr; intro r j
          unfold minor updateCol; rw [skipIdx_zero]
          by_cases hj : j = col'
          · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
          · have hjS : j.succ ≠ col'.succ := fun h => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
            rw [ite_eq_right hj, ite_eq_right hjS]; dsimp only; rw [skipIdx_zero]
        rw [hCol1, hCol2, hD1, hD2, det_updateCol_smul (minor A i 0) col' c (fun r => u (skipIdx i r))]
        ring1

/-- Determinant of a diagonal matrix equals the product of its diagonal entries. -/
theorem det_diag : {N : Nat} → (d : Fin N → S) →
    det (fun i j : Fin N => if i = j then d i else 0) = prodFin d
  | 0, _ => rfl
  | N + 1, d => by
      unfold det
      have hTerm : ∀ i : Fin (N + 1),
          altSign i.val * (if i = (0 : Fin (N + 1)) then d i else 0) *
            det (minor (fun r c : Fin (N + 1) => if r = c then d r else 0) i 0) =
          if i = 0 then d 0 * prodFin (fun j : Fin N => d j.succ) else 0 := by
        intro i
        by_cases hi : i = 0
        · subst hi
          rw [ite_eq_left rfl, ite_eq_left rfl]
          change altSign 0 * d 0 * _ = _
          rw [altSign_zero, one_mul]
          apply congrArg (d 0 * ·)
          have hMin : det (minor (fun r c : Fin (N + 1) => if r = c then d r else 0) 0 0) =
              det (fun r c : Fin N => if r = c then d r.succ else 0) := by
            apply det_congr; intro r c
            unfold minor; rw [skipIdx_zero, skipIdx_zero]; dsimp only
            by_cases hrc : r = c
            · subst hrc; rw [ite_eq_left rfl, ite_eq_left rfl]
            · have hNe : r.succ ≠ c.succ := fun h => hrc (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
              rw [ite_eq_right hrc, ite_eq_right hNe]
          rw [hMin, det_diag (fun j : Fin N => d j.succ)]
        · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, zero_mul]
      rw [finSum_congr hTerm, finSum_single 0 _]
      rfl

theorem det_id (N : Nat) : det (idMat (S := S) N) = 1 :=
  (det_diag (fun _ : Fin N => (1 : S))).trans (prodFin_one N)

set_option genInjectivity false in
/-- An alternating multilinear form on columns of `N × N` matrices over a commutative ring `S`. -/
structure AltColForm (S : Type*) [CommRing S] (N : Nat) where
  /-- Scalar value on an `N × N` matrix. -/
  fn : Mat S N → S
  /-- Entrywise equal matrices have equal values. -/
  congr : ∀ {A B : Mat S N}, (∀ i j, A i j = B i j) → fn A = fn B
  /-- Additivity in any column. -/
  add_col : ∀ (A : Mat S N) (col : Fin N) (u v : Fin N → S),
    fn (updateCol A col (fun i => u i + v i)) = fn (updateCol A col u) + fn (updateCol A col v)
  /-- Homogeneity in any column. -/
  smul_col : ∀ (A : Mat S N) (col : Fin N) (c : S) (u : Fin N → S),
    fn (updateCol A col (fun i => c * u i)) = c * fn (updateCol A col u)
  /-- Vanishes when two distinct columns coincide. -/
  zero_eq_cols : ∀ (A : Mat S N) {c d : Fin N}, c ≠ d → (∀ i, A i c = A i d) → fn A = 0
  /-- Negates when swapping adjacent columns `k` and `k + 1`. -/
  swap_adj_cols : ∀ (A : Mat S N) (k : Nat) (hk : k + 1 < N),
    fn (fun i j =>
      if j.val = k then A i ⟨k + 1, hk⟩
      else if j.val = k + 1 then A i ⟨k, Nat.lt_of_succ_lt hk⟩
      else A i j) = -fn A

private theorem altColForm_zero_col {N : Nat} (φ : AltColForm S N) (A : Mat S N) (col : Fin N) :
    φ.fn (updateCol A col (fun _ => 0)) = 0 := by
  have h := φ.smul_col A col 0 (fun _ => 0)
  have hC : φ.fn (updateCol A col (fun i => (0 : S) * 0)) = φ.fn (updateCol A col (fun _ => 0)) :=
    φ.congr fun i j => by
      unfold updateCol
      by_cases hj : j = col
      · rw [ite_eq_left hj, ite_eq_left hj, zero_mul]
      · rw [ite_eq_right hj, ite_eq_right hj]
  rw [hC, zero_mul] at h
  exact h

private theorem altColForm_finSum_col {N : Nat} (φ : AltColForm S N) (A : Mat S N) (col : Fin N) :
    {M : Nat} → (vs : Fin M → Fin N → S) →
    φ.fn (updateCol A col (fun i => finSum fun k => vs k i)) =
      finSum (fun k => φ.fn (updateCol A col (vs k)))
  | 0, _ => altColForm_zero_col φ A col
  | M + 1, vs => by
      change φ.fn (updateCol A col (fun i => vs 0 i + finSum fun k : Fin M => vs k.succ i)) =
        φ.fn (updateCol A col (vs 0)) + finSum (fun k : Fin M => φ.fn (updateCol A col (vs k.succ)))
      rw [φ.add_col, altColForm_finSum_col φ A col (fun k => vs k.succ)]

/-- Adding a scalar multiple of one column to a different column preserves an `AltColForm`. -/
private theorem altColForm_add_mul_col {N : Nat} (φ : AltColForm S N) (A : Mat S N)
    {src dst : Fin N} (hNe : dst ≠ src) (c : S) :
    φ.fn (updateCol A dst (fun i => A i dst + c * A i src)) = φ.fn A := by
  rw [φ.add_col, φ.smul_col]
  have h1 : φ.fn (updateCol A dst (fun i => A i dst)) = φ.fn A :=
    φ.congr fun i j => updateCol_self A dst i j
  have h2 : φ.fn (updateCol A dst (fun i => A i src)) = 0 :=
    φ.zero_eq_cols _ hNe (fun i => by
      unfold updateCol
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hNe)])
  rw [h1, h2, mul_zero, add_zero]

/-- Embed an `N × N` matrix into an `(N + 1) × (N + 1)` matrix with `e_row` in column `0` and `0` in row `row`. -/
@[expose] def borderMat {N : Nat} (row : Fin (N + 1)) (M : Mat S N) : Mat S (N + 1) :=
  fun r c =>
    if hc : c.val = 0 then (if r = row then 1 else 0)
    else if hr : r.val < row.val then M ⟨r.val, Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ row.isLt)⟩
      ⟨c.val - 1, by have := c.isLt; omega0⟩
    else if hr2 : r.val = row.val then 0
    else M ⟨r.val - 1, by have := r.isLt; omega0⟩ ⟨c.val - 1, by have := c.isLt; omega0⟩

private theorem borderMat_col0 {N : Nat} (row : Fin (N + 1)) (M : Mat S N) (r : Fin (N + 1)) :
    borderMat row M r 0 = if r = row then 1 else 0 := by
  unfold borderMat
  have hc : (0 : Fin (N + 1)).val = 0 := rfl
  rw [dite_eq_left hc]

private theorem borderMat_row_succ {N : Nat} (row : Fin (N + 1)) (M : Mat S N) (j : Fin N) :
    borderMat row M row j.succ = 0 := by
  unfold borderMat
  have hc : ¬j.succ.val = 0 := Nat.succ_ne_zero j.val
  rw [dite_eq_right hc, dite_eq_right (Nat.lt_irrefl row.val), dite_eq_left rfl]

private theorem borderMat_skip_succ {N : Nat} (row : Fin (N + 1)) (M : Mat S N) (i j : Fin N) :
    borderMat row M (skipIdx row i) j.succ = M i j := by
  unfold borderMat skipIdx
  have hc : ¬j.succ.val = 0 := Nat.succ_ne_zero j.val
  rw [dite_eq_right hc]
  by_cases hi : i.val < row.val
  · rw [dite_eq_left hi]
    have hLt : (⟨i.val, Nat.lt_trans hi row.isLt⟩ : Fin (N + 1)).val < row.val := hi
    rw [dite_eq_left hLt]
    have hI : (⟨i.val, Nat.lt_of_lt_of_le hLt (Nat.le_of_lt_succ row.isLt)⟩ : Fin N) = i := Fin.ext rfl
    have hJ : (⟨j.succ.val - 1, by have := j.succ.isLt; omega0⟩ : Fin N) = j :=
      Fin.ext (Nat.add_sub_cancel j.val 1)
    rw [hI, hJ]
  · rw [dite_eq_right hi]
    have hNotLt : ¬(⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (N + 1)).val < row.val := by
      change ¬i.val + 1 < row.val; omega0
    have hNotEq : ¬(⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (N + 1)).val = row.val := by
      change ¬i.val + 1 = row.val; omega0
    rw [dite_eq_right hNotLt, dite_eq_right hNotEq]
    have hI : (⟨i.val + 1 - 1, by have := Nat.succ_lt_succ i.isLt; omega0⟩ : Fin N) = i :=
      Fin.ext (Nat.add_sub_cancel i.val 1)
    have hJ : (⟨j.succ.val - 1, by have := j.succ.isLt; omega0⟩ : Fin N) = j :=
      Fin.ext (Nat.add_sub_cancel j.val 1)
    rw [hI, hJ]

private theorem borderMat_id_eq_shift {N : Nat} (row : Fin (N + 1)) (φ : AltColForm S (N + 1)) :
    φ.fn (borderMat row (idMat N)) = altSign row.val * φ.fn (idMat (N + 1)) := by
  let shifted (t : Nat) (ht : t ≤ row.val) : Mat S (N + 1) :=
    fun r c =>
      if c.val < t then (if r.val = c.val then 1 else 0)
      else if c.val = t then (if r = row then 1 else 0)
      else if c.val ≤ row.val then (if r.val = c.val - 1 then 1 else 0)
      else (if r.val = c.val then 1 else 0)
  have hStep : ∀ (t : Nat) (ht : t + 1 ≤ row.val),
      φ.fn (shifted t (Nat.le_of_lt ht)) = -φ.fn (shifted (t + 1) ht) := by
    intro t ht
    have htLt : t + 1 < N + 1 := Nat.lt_of_le_of_lt ht row.isLt
    have hSwap := φ.swap_adj_cols (shifted (t + 1) ht) t htLt
    rw [← hSwap]
    apply φ.congr; intro r c
    dsimp only [shifted]
    by_cases hcT : c.val = t
    · have h1 : c.val < t + 1 := by omega0
      have hNotT : ¬c.val < t := by omega0
      rw [ite_eq_left hcT, ite_eq_right hNotT, ite_eq_left hcT,
        ite_eq_right (Nat.lt_irrefl (t + 1)), ite_eq_left rfl]
    · by_cases hcT1 : c.val = t + 1
      · have hNotT : ¬c.val < t := by omega0
        have hLe : c.val ≤ row.val := by omega0
        rw [ite_eq_right hcT, ite_eq_left hcT1, ite_eq_right hNotT, ite_eq_right hcT,
          ite_eq_left hLe, ite_eq_left (Nat.lt_succ_self t)]
        have hSub : c.val - 1 = t := by omega0
        rw [hSub]
      · rw [ite_eq_right hcT, ite_eq_right hcT1]
        by_cases hLt : c.val < t
        · have hLt1 : c.val < t + 1 := by omega0
          rw [ite_eq_left hLt, ite_eq_right hcT, ite_eq_left hLt1]
        · have hNotLt1 : ¬c.val < t + 1 := by omega0
          rw [ite_eq_right hLt, ite_eq_right hcT, ite_eq_right hNotLt1, ite_eq_right hcT1]
  have hRec : ∀ (t : Nat) (ht : t ≤ row.val),
      φ.fn (shifted 0 (Nat.zero_le row.val)) = altSign t * φ.fn (shifted t ht) := by
    intro t
    induction t with
    | zero => intro _; rw [altSign_zero, one_mul]
    | succ t ih =>
        intro ht
        rw [ih (Nat.le_of_lt ht), hStep t ht, altSign_succ]; ring1
  have hStart : φ.fn (borderMat row (idMat N)) = φ.fn (shifted 0 (Nat.zero_le row.val)) := by
    apply φ.congr; intro r c
    dsimp only [shifted]
    rw [ite_eq_right (Nat.not_lt_zero c.val)]
    by_cases hc0 : c.val = 0
    · have hC : c = 0 := Fin.ext hc0
      rw [ite_eq_left hc0, hC, borderMat_col0]
    · rw [ite_eq_right hc0]
      unfold borderMat idMat
      rw [dite_eq_right hc0]
      by_cases hcLe : c.val ≤ row.val
      · rw [ite_eq_left hcLe]
        by_cases hrLt : r.val < row.val
        · rw [dite_eq_left hrLt]
          by_cases hEq : r.val = c.val - 1
          · have hFin : (⟨r.val, Nat.lt_of_lt_of_le hrLt (Nat.le_of_lt_succ row.isLt)⟩ : Fin N) =
                ⟨c.val - 1, by have := c.isLt; omega0⟩ := Fin.ext hEq
            rw [ite_eq_left hFin, ite_eq_left hEq]
          · have hFin : (⟨r.val, Nat.lt_of_lt_of_le hrLt (Nat.le_of_lt_succ row.isLt)⟩ : Fin N) ≠
                ⟨c.val - 1, by have := c.isLt; omega0⟩ := fun h => hEq (congrArg Fin.val h)
            rw [ite_eq_right hFin, ite_eq_right hEq]
        · rw [dite_eq_right hrLt]
          have hNe : r.val ≠ c.val - 1 := by omega0
          rw [ite_eq_right hNe]
          by_cases hrEq : r.val = row.val
          · rw [dite_eq_left hrEq]
          · rw [dite_eq_right hrEq]
            have hFin : (⟨r.val - 1, by have := r.isLt; omega0⟩ : Fin N) ≠
                ⟨c.val - 1, by have := c.isLt; omega0⟩ := by
              intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega0
            rw [ite_eq_right hFin]
      · rw [ite_eq_right hcLe]
        by_cases hrLt : r.val < row.val
        · rw [dite_eq_left hrLt]
          have hNe : r.val ≠ c.val := by omega0
          have hFin : (⟨r.val, Nat.lt_of_lt_of_le hrLt (Nat.le_of_lt_succ row.isLt)⟩ : Fin N) ≠
              ⟨c.val - 1, by have := c.isLt; omega0⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega0
          rw [ite_eq_right hFin, ite_eq_right hNe]
        · rw [dite_eq_right hrLt]
          by_cases hrEq : r.val = row.val
          · rw [dite_eq_left hrEq, ite_eq_right (by omega0 : r.val ≠ c.val)]
          · rw [dite_eq_right hrEq]
            by_cases hEq : r.val = c.val
            · have hFin : (⟨r.val - 1, by have := r.isLt; omega0⟩ : Fin N) =
                  ⟨c.val - 1, by have := c.isLt; omega0⟩ := Fin.ext (by change r.val - 1 = c.val - 1; omega0)
              rw [ite_eq_left hFin, ite_eq_left hEq]
            · have hFin : (⟨r.val - 1, by have := r.isLt; omega0⟩ : Fin N) ≠
                  ⟨c.val - 1, by have := c.isLt; omega0⟩ := by
                intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega0
              rw [ite_eq_right hFin, ite_eq_right hEq]
  have hEnd : φ.fn (shifted row.val (Nat.le_refl row.val)) = φ.fn (idMat (N + 1)) := by
    apply φ.congr; intro r c
    dsimp only [shifted, idMat]
    by_cases hLt : c.val < row.val
    · rw [ite_eq_left hLt]
      by_cases hEq : r = c
      · subst hEq; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hEq, ite_eq_right (fun h => hEq (Fin.ext h))]
    · rw [ite_eq_right hLt]
      by_cases hEq : c.val = row.val
      · have hC : c = row := Fin.ext hEq
        rw [ite_eq_left hEq, hC]
      · have hNotLe : ¬c.val ≤ row.val := by omega0
        rw [ite_eq_right hEq, ite_eq_right hNotLe]
        by_cases hRC : r = c
        · subst hRC; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hRC, ite_eq_right (fun h => hRC (Fin.ext h))]
  rw [hStart, hRec row.val (Nat.le_refl row.val), hEnd]

/-- Every alternating multilinear column form on `Mat S N` is `φ(I) * det`. -/
theorem altColForm_eq_det : {N : Nat} → (φ : AltColForm S N) → (B : Mat S N) →
    φ.fn B = φ.fn (idMat N) * det B
  | 0, φ, B => by
      have hEq : φ.fn B = φ.fn (idMat 0) := φ.congr fun i _ => Fin.elim0 i
      change φ.fn B = φ.fn (idMat 0) * 1
      rw [hEq, mul_one]
  | N + 1, φ, B => by
      let eVec (row : Fin (N + 1)) : Fin (N + 1) → S := fun r => if r = row then 1 else 0
      have hCol0 : φ.fn B = φ.fn (updateCol B 0 (fun r => finSum fun row : Fin (N + 1) => B row 0 * eVec row r)) := by
        apply φ.congr; intro r c
        unfold updateCol
        by_cases hc : c = 0
        · subst hc; rw [ite_eq_left rfl]
          symm
          calc
            finSum (fun row : Fin (N + 1) => B row 0 * (if r = row then (1 : S) else 0))
                = finSum (fun row : Fin (N + 1) => if row = r then B r 0 else 0) := by
                  apply finSum_congr; intro row
                  by_cases hr : row = r
                  · subst hr; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
                  · rw [ite_eq_right hr, ite_eq_right (Ne.symm hr), mul_zero]
            _ = B r 0 := finSum_single r (B r 0)
        · rw [ite_eq_right hc]
      rw [hCol0, altColForm_finSum_col]
      unfold det
      rw [← finSum_mul_left]
      apply finSum_congr; intro row
      rw [φ.smul_col]
      have hClear : φ.fn (updateCol B 0 (eVec row)) = φ.fn (borderMat row (minor B row 0)) := by
        let stage (k : Nat) : Mat S (N + 1) :=
          fun r c =>
            if c.val = 0 then eVec row r
            else if c.val ≤ k then (if r = row then 0 else B r c)
            else B r c
        have hStage : ∀ k : Nat, k ≤ N → φ.fn (stage k) = φ.fn (stage 0) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
              intro hk
              let dst : Fin (N + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
              have hNe : dst ≠ (0 : Fin (N + 1)) := fun h => Nat.noConfusion (congrArg Fin.val h)
              have hAdd := altColForm_add_mul_col φ (stage k) hNe (-(B row dst))
              have hEqNext : φ.fn (stage (k + 1)) =
                  φ.fn (updateCol (stage k) dst (fun r => stage k r dst + -(B row dst) * stage k r 0)) := by
                apply φ.congr; intro r c
                dsimp only [stage, updateCol, eVec]
                by_cases hcDst : c = dst
                · subst hcDst
                  have hc0 : ¬dst.val = 0 := Nat.succ_ne_zero k
                  have hLe1 : dst.val ≤ k + 1 := Nat.le_refl _
                  have hNotLe : ¬dst.val ≤ k := Nat.not_succ_le_self k
                  have h0 : (0 : Fin (N + 1)).val = 0 := rfl
                  rw [ite_eq_left rfl, ite_eq_right hc0, ite_eq_left hLe1,
                    ite_eq_right hc0, ite_eq_right hNotLe, ite_eq_left h0]
                  by_cases hr : r = row
                  · subst hr; rw [ite_eq_left rfl, ite_eq_left rfl]; ring1
                  · rw [ite_eq_right hr, ite_eq_right hr]; ring1
                · rw [ite_eq_right hcDst]
                  by_cases hc0 : c.val = 0
                  · rw [ite_eq_left hc0, ite_eq_left hc0]
                  · rw [ite_eq_right hc0, ite_eq_right hc0]
                    have hcNe : c.val ≠ k + 1 := fun h => hcDst (Fin.ext h)
                    by_cases hLe : c.val ≤ k
                    · rw [ite_eq_left (Nat.le_succ_of_le hLe), ite_eq_left hLe]
                    · have hNotLe1 : ¬c.val ≤ k + 1 := not_le_succ_of_not_le_of_ne hLe hcNe
                      rw [ite_eq_right hNotLe1, ite_eq_right hLe]
              rw [hEqNext, hAdd, ih (Nat.le_of_lt hk)]
        have hS0 : φ.fn (updateCol B 0 (eVec row)) = φ.fn (stage 0) := by
          apply φ.congr; intro r c
          dsimp only [stage, updateCol]
          by_cases hc0 : c.val = 0
          · have hC : c = 0 := Fin.ext hc0
            have h0 : (0 : Fin (N + 1)).val = 0 := rfl
            rw [hC, ite_eq_left rfl, ite_eq_left h0]
          · have hC : c ≠ 0 := fun h => hc0 (congrArg Fin.val h)
            have hNotLe0 : ¬c.val ≤ 0 := fun h => hc0 (Nat.eq_zero_of_le_zero h)
            rw [ite_eq_right hC, ite_eq_right hc0, ite_eq_right hNotLe0]
        have hSN : φ.fn (stage N) = φ.fn (borderMat row (minor B row 0)) := by
          apply φ.congr; intro r c
          dsimp only [stage]
          by_cases hc0 : c.val = 0
          · have hC : c = 0 := Fin.ext hc0
            rw [ite_eq_left hc0, hC, borderMat_col0]
          · have hcLe : c.val ≤ N := Nat.le_of_lt_succ c.isLt
            rw [ite_eq_right hc0, ite_eq_left hcLe]
            let j : Fin N := ⟨c.val - 1, pred_lt_of_ne_zero c.isLt hc0⟩
            have hcEq : c = j.succ := Fin.ext (eq_pred_add_one hc0)
            rw [hcEq]
            by_cases hr : r = row
            · subst hr; rw [ite_eq_left rfl, borderMat_row_succ]
            · rw [ite_eq_right hr]
              by_cases hrLt : r.val < row.val
              · let i : Fin N := ⟨r.val, Nat.lt_of_lt_of_le hrLt (Nat.le_of_lt_succ row.isLt)⟩
                have hrEq : r = skipIdx row i := by
                  unfold skipIdx; rw [dite_eq_left hrLt]
                rw [hrEq, borderMat_skip_succ]; unfold minor; rw [skipIdx_zero]
              · have hrGt : row.val < r.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hrLt)
                  (fun h => hr (Fin.ext h.symm))
                have hrNe0 : r.val ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hrGt)
                let i : Fin N := ⟨r.val - 1, pred_lt_of_ne_zero r.isLt hrNe0⟩
                have hrEq : r = skipIdx row i := by
                  unfold skipIdx
                  have hNotLt : ¬i.val < row.val := pred_ge_of_gt hrGt
                  rw [dite_eq_right hNotLt]
                  exact Fin.ext (eq_pred_add_one hrNe0)
                rw [hrEq, borderMat_skip_succ]; unfold minor; rw [skipIdx_zero]
        rw [hS0, ← hStage N (Nat.le_refl N), hSN]
      let ψ : AltColForm S N :=
        { fn := fun M => φ.fn (borderMat row M)
          congr := fun h => φ.congr fun r c => by
            by_cases hc0 : c.val = 0
            · have hC : c = 0 := Fin.ext hc0; rw [hC, borderMat_col0, borderMat_col0]
            · let j : Fin N := ⟨c.val - 1, pred_lt_of_ne_zero c.isLt hc0⟩
              have hcEq : c = j.succ := Fin.ext (eq_pred_add_one hc0)
              rw [hcEq]
              by_cases hr : r = row
              · subst hr; rw [borderMat_row_succ, borderMat_row_succ]
              · by_cases hrLt : r.val < row.val
                · let i : Fin N := ⟨r.val, Nat.lt_of_lt_of_le hrLt (Nat.le_of_lt_succ row.isLt)⟩
                  have hrEq : r = skipIdx row i := by unfold skipIdx; rw [dite_eq_left hrLt]
                  rw [hrEq, borderMat_skip_succ, borderMat_skip_succ, h i j]
                · have hrGt : row.val < r.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hrLt)
                    (fun hEq => hr (Fin.ext hEq.symm))
                  have hrNe0 : r.val ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hrGt)
                  let i : Fin N := ⟨r.val - 1, pred_lt_of_ne_zero r.isLt hrNe0⟩
                  have hrEq : r = skipIdx row i := by
                    unfold skipIdx
                    rw [dite_eq_right (pred_ge_of_gt hrGt)]
                    exact Fin.ext (eq_pred_add_one hrNe0)
                  rw [hrEq, borderMat_skip_succ, borderMat_skip_succ, h i j]
          add_col := fun M col u v => by
            let u' : Fin (N + 1) → S := fun r =>
              if hr : r.val < row.val then u ⟨r.val, Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ row.isLt)⟩
              else if hrEq : r.val = row.val then 0
              else u ⟨r.val - 1, pred_lt_of_ne_zero r.isLt
                (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _)
                  (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hr) (Ne.symm hrEq))))⟩
            let v' : Fin (N + 1) → S := fun r =>
              if hr : r.val < row.val then v ⟨r.val, Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ row.isLt)⟩
              else if hrEq : r.val = row.val then 0
              else v ⟨r.val - 1, pred_lt_of_ne_zero r.isLt
                (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _)
                  (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hr) (Ne.symm hrEq))))⟩
            have hL : φ.fn (borderMat row (updateCol M col (fun i => u i + v i))) =
                φ.fn (updateCol (borderMat row M) col.succ (fun r => u' r + v' r)) := by
              apply φ.congr; intro r c
              unfold borderMat updateCol; dsimp only [u', v']
              by_cases hc0 : c.val = 0
              · have hNe : c ≠ col.succ := fun h => Nat.noConfusion (hc0.symm.trans (congrArg Fin.val h))
                rw [dite_eq_left hc0, ite_eq_right hNe, dite_eq_left hc0]
              · rw [dite_eq_right hc0]
                by_cases hcCol : c = col.succ
                · subst hcCol
                  have hJ : (⟨col.succ.val - 1, pred_lt_of_ne_zero col.succ.isLt hc0⟩ : Fin N) = col :=
                    Fin.ext (Nat.add_sub_cancel col.val 1)
                  rw [ite_eq_left rfl]
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt, dite_eq_left hrLt, hJ, ite_eq_left rfl]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq, dite_eq_left hrEq, add_zero]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq, dite_eq_right hrEq, hJ, ite_eq_left rfl]
                · rw [ite_eq_right hcCol, dite_eq_right hc0]
                  have hJNe : (⟨c.val - 1, pred_lt_of_ne_zero c.isLt hc0⟩ : Fin N) ≠ col := by
                    intro h; apply hcCol; apply Fin.ext
                    exact eq_succ_of_pred_eq hc0 (congrArg Fin.val h)
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt, ite_eq_right hJNe]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq, ite_eq_right hJNe]
            have hR1 : φ.fn (borderMat row (updateCol M col u)) =
                φ.fn (updateCol (borderMat row M) col.succ u') := by
              apply φ.congr; intro r c
              unfold borderMat updateCol; dsimp only [u']
              by_cases hc0 : c.val = 0
              · have hNe : c ≠ col.succ := fun h => Nat.noConfusion (hc0.symm.trans (congrArg Fin.val h))
                rw [dite_eq_left hc0, ite_eq_right hNe, dite_eq_left hc0]
              · rw [dite_eq_right hc0]
                by_cases hcCol : c = col.succ
                · subst hcCol
                  have hJ : (⟨col.succ.val - 1, pred_lt_of_ne_zero col.succ.isLt hc0⟩ : Fin N) = col :=
                    Fin.ext (Nat.add_sub_cancel col.val 1)
                  rw [ite_eq_left rfl]
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt, hJ, ite_eq_left rfl]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq, hJ, ite_eq_left rfl]
                · rw [ite_eq_right hcCol, dite_eq_right hc0]
                  have hJNe : (⟨c.val - 1, pred_lt_of_ne_zero c.isLt hc0⟩ : Fin N) ≠ col := by
                    intro h; apply hcCol; apply Fin.ext
                    exact eq_succ_of_pred_eq hc0 (congrArg Fin.val h)
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt, ite_eq_right hJNe]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq, ite_eq_right hJNe]
            have hR2 : φ.fn (borderMat row (updateCol M col v)) =
                φ.fn (updateCol (borderMat row M) col.succ v') := by
              apply φ.congr; intro r c
              unfold borderMat updateCol; dsimp only [v']
              by_cases hc0 : c.val = 0
              · have hNe : c ≠ col.succ := fun h => Nat.noConfusion (hc0.symm.trans (congrArg Fin.val h))
                rw [dite_eq_left hc0, ite_eq_right hNe, dite_eq_left hc0]
              · rw [dite_eq_right hc0]
                by_cases hcCol : c = col.succ
                · subst hcCol
                  have hJ : (⟨col.succ.val - 1, pred_lt_of_ne_zero col.succ.isLt hc0⟩ : Fin N) = col :=
                    Fin.ext (Nat.add_sub_cancel col.val 1)
                  rw [ite_eq_left rfl]
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt, hJ, ite_eq_left rfl]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq, hJ, ite_eq_left rfl]
                · rw [ite_eq_right hcCol, dite_eq_right hc0]
                  have hJNe : (⟨c.val - 1, pred_lt_of_ne_zero c.isLt hc0⟩ : Fin N) ≠ col := by
                    intro h; apply hcCol; apply Fin.ext
                    exact eq_succ_of_pred_eq hc0 (congrArg Fin.val h)
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt, ite_eq_right hJNe]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq, ite_eq_right hJNe]
            rw [hL, hR1, hR2, φ.add_col]
          smul_col := fun M col s u => by
            let u' : Fin (N + 1) → S := fun r =>
              if hr : r.val < row.val then u ⟨r.val, Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ row.isLt)⟩
              else if hrEq : r.val = row.val then 0
              else u ⟨r.val - 1, pred_lt_of_ne_zero r.isLt
                (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _)
                  (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hr) (Ne.symm hrEq))))⟩
            have hL : φ.fn (borderMat row (updateCol M col (fun i => s * u i))) =
                φ.fn (updateCol (borderMat row M) col.succ (fun r => s * u' r)) := by
              apply φ.congr; intro r c
              unfold borderMat updateCol; dsimp only [u']
              by_cases hc0 : c.val = 0
              · have hNe : c ≠ col.succ := fun h => Nat.noConfusion (hc0.symm.trans (congrArg Fin.val h))
                rw [dite_eq_left hc0, ite_eq_right hNe, dite_eq_left hc0]
              · rw [dite_eq_right hc0]
                by_cases hcCol : c = col.succ
                · subst hcCol
                  have hJ : (⟨col.succ.val - 1, pred_lt_of_ne_zero col.succ.isLt hc0⟩ : Fin N) = col :=
                    Fin.ext (Nat.add_sub_cancel col.val 1)
                  rw [ite_eq_left rfl]
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt, hJ, ite_eq_left rfl]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq, mul_zero]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq, hJ, ite_eq_left rfl]
                · rw [ite_eq_right hcCol, dite_eq_right hc0]
                  have hJNe : (⟨c.val - 1, pred_lt_of_ne_zero c.isLt hc0⟩ : Fin N) ≠ col := by
                    intro h; apply hcCol; apply Fin.ext
                    exact eq_succ_of_pred_eq hc0 (congrArg Fin.val h)
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt, ite_eq_right hJNe]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq, ite_eq_right hJNe]
            have hR : φ.fn (borderMat row (updateCol M col u)) =
                φ.fn (updateCol (borderMat row M) col.succ u') := by
              apply φ.congr; intro r c
              unfold borderMat updateCol; dsimp only [u']
              by_cases hc0 : c.val = 0
              · have hNe : c ≠ col.succ := fun h => Nat.noConfusion (hc0.symm.trans (congrArg Fin.val h))
                rw [dite_eq_left hc0, ite_eq_right hNe, dite_eq_left hc0]
              · rw [dite_eq_right hc0]
                by_cases hcCol : c = col.succ
                · subst hcCol
                  have hJ : (⟨col.succ.val - 1, pred_lt_of_ne_zero col.succ.isLt hc0⟩ : Fin N) = col :=
                    Fin.ext (Nat.add_sub_cancel col.val 1)
                  rw [ite_eq_left rfl]
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt, hJ, ite_eq_left rfl]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq, hJ, ite_eq_left rfl]
                · rw [ite_eq_right hcCol, dite_eq_right hc0]
                  have hJNe : (⟨c.val - 1, pred_lt_of_ne_zero c.isLt hc0⟩ : Fin N) ≠ col := by
                    intro h; apply hcCol; apply Fin.ext
                    exact eq_succ_of_pred_eq hc0 (congrArg Fin.val h)
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt, ite_eq_right hJNe]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq, ite_eq_right hJNe]
            rw [hL, hR, φ.smul_col]
          zero_eq_cols := fun M {c d} hcd hEq => by
            have hNeS : c.succ ≠ d.succ := fun h => hcd (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
            apply φ.zero_eq_cols (borderMat row M) hNeS
            intro r
            by_cases hr : r = row
            · subst hr; rw [borderMat_row_succ, borderMat_row_succ]
            · by_cases hrLt : r.val < row.val
              · let i : Fin N := ⟨r.val, Nat.lt_of_lt_of_le hrLt (Nat.le_of_lt_succ row.isLt)⟩
                have hrEq : r = skipIdx row i := by unfold skipIdx; rw [dite_eq_left hrLt]
                rw [hrEq, borderMat_skip_succ, borderMat_skip_succ, hEq i]
              · have hrGt : row.val < r.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hrLt)
                  (fun h => hr (Fin.ext h.symm))
                have hrNe0 : r.val ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hrGt)
                let i : Fin N := ⟨r.val - 1, pred_lt_of_ne_zero r.isLt hrNe0⟩
                have hrEq : r = skipIdx row i := by
                  unfold skipIdx
                  rw [dite_eq_right (pred_ge_of_gt hrGt)]
                  exact Fin.ext (eq_pred_add_one hrNe0)
                rw [hrEq, borderMat_skip_succ, borderMat_skip_succ, hEq i]
          swap_adj_cols := fun M k hk => by
            have hSw := φ.swap_adj_cols (borderMat row M) (k + 1) (Nat.succ_lt_succ hk)
            rw [← hSw]
            apply φ.congr; intro r c
            unfold borderMat
            by_cases hc0 : c.val = 0
            · have hNe1 : c.val ≠ k + 1 := fun h => Nat.noConfusion (hc0.symm.trans h)
              have hNe2 : c.val ≠ k + 2 := fun h => Nat.noConfusion (hc0.symm.trans h)
              rw [dite_eq_left hc0, ite_eq_right hNe1, ite_eq_right hNe2, dite_eq_left hc0]
            · rw [dite_eq_right hc0]
              by_cases hc1 : c.val = k + 1
              · have hSub : c.val - 1 = k := by rw [hc1]; exact Nat.add_sub_cancel k 1
                rw [ite_eq_left hc1, dite_eq_right (Nat.succ_ne_zero (k + 1))]
                by_cases hrLt : r.val < row.val
                · rw [dite_eq_left hrLt, dite_eq_left hrLt]; dsimp only; rw [ite_eq_left hSub]; rfl
                · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                  by_cases hrEq : r.val = row.val
                  · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                  · rw [dite_eq_right hrEq, dite_eq_right hrEq]; dsimp only; rw [ite_eq_left hSub]; rfl
              · rw [ite_eq_right hc1]
                by_cases hc2 : c.val = k + 2
                · have hSub : c.val - 1 = k + 1 := by rw [hc2]; exact Nat.add_sub_cancel (k + 1) 1
                  have hSubNe : c.val - 1 ≠ k := by rw [hSub]; exact Nat.ne_of_gt (Nat.lt_succ_self k)
                  rw [ite_eq_left hc2, dite_eq_right (Nat.succ_ne_zero k)]
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt]; dsimp only
                    rw [ite_eq_right hSubNe, ite_eq_left hSub]; rfl
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq]; dsimp only
                      rw [ite_eq_right hSubNe, ite_eq_left hSub]; rfl
                · have hSub1 : c.val - 1 ≠ k := fun h => hc1 (eq_succ_of_pred_eq hc0 h)
                  have hSub2 : c.val - 1 ≠ k + 1 := fun h => hc2 (eq_succ_of_pred_eq hc0 h)
                  rw [ite_eq_right hc2, dite_eq_right hc0]
                  by_cases hrLt : r.val < row.val
                  · rw [dite_eq_left hrLt, dite_eq_left hrLt]; dsimp only
                    rw [ite_eq_right hSub1, ite_eq_right hSub2]
                  · rw [dite_eq_right hrLt, dite_eq_right hrLt]
                    by_cases hrEq : r.val = row.val
                    · rw [dite_eq_left hrEq, dite_eq_left hrEq]
                    · rw [dite_eq_right hrEq, dite_eq_right hrEq]; dsimp only
                      rw [ite_eq_right hSub1, ite_eq_right hSub2] }
      have hRec := altColForm_eq_det ψ (minor B row 0)
      have hPsiId : ψ.fn (idMat N) = altSign row.val * φ.fn (idMat (N + 1)) :=
        borderMat_id_eq_shift row φ
      rw [hClear]
      change B row 0 * ψ.fn (minor B row 0) = _
      rw [hRec, hPsiId]; ring1

/-- Multiplicativity of determinants over any commutative ring `S`: `det (A * B) = det A * det B`. -/
theorem det_mul {N : Nat} (A B : Mat S N) :
    det (matMul A B) = det A * det B := by
  let φ : AltColForm S N :=
    { fn := fun M => det (matMul A M)
      congr := fun h => det_congr fun i j => finSum_congr fun k => congrArg (A i k * ·) (h k j)
      add_col := fun M col u v => by
        have hL : det (matMul A (updateCol M col (fun r => u r + v r))) =
            det (updateCol (matMul A M) col
              (fun i => finSum (fun k => A i k * u k) + finSum (fun k => A i k * v k))) := by
          apply det_congr; intro i j
          unfold matMul updateCol
          by_cases hj : j = col
          · subst hj; rw [ite_eq_left rfl]; dsimp only; rw [← finSum_add]
            apply finSum_congr; intro k; rw [ite_eq_left rfl]; ring1
          · rw [ite_eq_right hj]; apply finSum_congr; intro k; rw [ite_eq_right hj]
        have hR1 : det (matMul A (updateCol M col u)) =
            det (updateCol (matMul A M) col (fun i => finSum fun k => A i k * u k)) := by
          apply det_congr; intro i j
          unfold matMul updateCol
          by_cases hj : j = col
          · subst hj; rw [ite_eq_left rfl]; apply finSum_congr; intro k; rw [ite_eq_left rfl]
          · rw [ite_eq_right hj]; apply finSum_congr; intro k; rw [ite_eq_right hj]
        have hR2 : det (matMul A (updateCol M col v)) =
            det (updateCol (matMul A M) col (fun i => finSum fun k => A i k * v k)) := by
          apply det_congr; intro i j
          unfold matMul updateCol
          by_cases hj : j = col
          · subst hj; rw [ite_eq_left rfl]; apply finSum_congr; intro k; rw [ite_eq_left rfl]
          · rw [ite_eq_right hj]; apply finSum_congr; intro k; rw [ite_eq_right hj]
        rw [hL, hR1, hR2, det_updateCol_add]
      smul_col := fun M col c u => by
        have hL : det (matMul A (updateCol M col (fun r => c * u r))) =
            det (updateCol (matMul A M) col (fun i => c * finSum fun k => A i k * u k)) := by
          apply det_congr; intro i j
          unfold matMul updateCol
          by_cases hj : j = col
          · subst hj; rw [ite_eq_left rfl]; dsimp only; rw [← finSum_mul_left]
            apply finSum_congr; intro k; rw [ite_eq_left rfl]; ring1
          · rw [ite_eq_right hj]; apply finSum_congr; intro k; rw [ite_eq_right hj]
        have hR : det (matMul A (updateCol M col u)) =
            det (updateCol (matMul A M) col (fun i => finSum fun k => A i k * u k)) := by
          apply det_congr; intro i j
          unfold matMul updateCol
          by_cases hj : j = col
          · subst hj; rw [ite_eq_left rfl]; apply finSum_congr; intro k; rw [ite_eq_left rfl]
          · rw [ite_eq_right hj]; apply finSum_congr; intro k; rw [ite_eq_right hj]
        rw [hL, hR, det_updateCol_smul]
      zero_eq_cols := fun M {c d} hcd hEq =>
        det_zero_of_eq_cols (matMul A M) hcd (fun i => finSum_congr fun k => congrArg (A i k * ·) (hEq k))
      swap_adj_cols := fun M k hk => by
        have hEq : det (matMul A (fun i j =>
            if j.val = k then M i ⟨k + 1, hk⟩
            else if j.val = k + 1 then M i ⟨k, Nat.lt_of_succ_lt hk⟩
            else M i j)) =
            det (fun i j =>
              if j.val = k then matMul A M i ⟨k + 1, hk⟩
              else if j.val = k + 1 then matMul A M i ⟨k, Nat.lt_of_succ_lt hk⟩
              else matMul A M i j) := by
          apply det_congr; intro i j
          unfold matMul
          by_cases h1 : j.val = k
          · rw [ite_eq_left h1]; apply finSum_congr; intro r; dsimp only; rw [ite_eq_left h1]
          · rw [ite_eq_right h1]
            by_cases h2 : j.val = k + 1
            · rw [ite_eq_left h2]; apply finSum_congr; intro r; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]
            · rw [ite_eq_right h2]; apply finSum_congr; intro r; dsimp only; rw [ite_eq_right h1, ite_eq_right h2]
        exact hEq.trans (det_swapAdjCols (matMul A M) k hk) }
  have hMain := altColForm_eq_det φ B
  have hId : φ.fn (idMat N) = det A := det_congr (matMul_id_right A)
  rw [hId] at hMain
  exact hMain

/-- A matrix whose transpose is conjugate to itself by an involution permutation has `det(C^T) = det(C)`. -/
theorem det_transpose_of_involution {N : Nat} (inv : Fin N → Fin N)
    (hInv : ∀ i, inv (inv i) = i) (C : Mat S N) (hSym : ∀ i j, C j i = C (inv i) (inv j)) :
    det (fun i j => C j i) = det C := by
  let P : Mat S N := fun i j => if j = inv i then 1 else 0
  have hP2 : det (matMul P P) = 1 := by
    have hEq : ∀ i j : Fin N, matMul P P i j = idMat N i j := by
      intro i j
      unfold matMul idMat; dsimp only [P]
      calc
        finSum (fun k : Fin N => (if k = inv i then (1 : S) else 0) * (if j = inv k then 1 else 0))
            = finSum (fun k : Fin N => if k = inv i then (if j = inv (inv i) then (1 : S) else 0) else 0) := by
              apply finSum_congr; intro k
              by_cases hk : k = inv i
              · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
              · rw [ite_eq_right hk, ite_eq_right hk, zero_mul]
        _ = if j = inv (inv i) then 1 else 0 := finSum_single (inv i) _
        _ = if i = j then 1 else 0 := by
              rw [hInv i]
              by_cases hij : i = j
              · subst hij; rfl
              · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    exact (det_congr hEq).trans (det_id N)
  have hDetP2 : det P * det P = 1 := by rw [← det_mul]; exact hP2
  have hPCP : ∀ i j : Fin N, matMul (matMul P C) P i j = C j i := by
    intro i j
    unfold matMul; dsimp only [P]
    have hLeft : ∀ r : Fin N,
        finSum (fun k : Fin N => (if k = inv i then (1 : S) else 0) * C k r) = C (inv i) r := by
      intro r
      calc
        finSum (fun k : Fin N => (if k = inv i then (1 : S) else 0) * C k r)
            = finSum (fun k : Fin N => if k = inv i then C (inv i) r else 0) := by
              apply finSum_congr; intro k
              by_cases hk : k = inv i
              · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
              · rw [ite_eq_right hk, ite_eq_right hk, zero_mul]
        _ = C (inv i) r := finSum_single (inv i) _
    calc
      finSum (fun r : Fin N =>
          (finSum fun k : Fin N => (if k = inv i then (1 : S) else 0) * C k r) *
            (if j = inv r then 1 else 0))
          = finSum (fun r : Fin N => if r = inv j then C (inv i) (inv j) else 0) := by
            apply finSum_congr; intro r
            rw [hLeft r]
            by_cases hr : r = inv j
            · subst hr; rw [hInv j, ite_eq_left rfl, ite_eq_left rfl, mul_one]
            · have hNe : j ≠ inv r := fun h => hr (by rw [h, hInv r])
              rw [ite_eq_right hr, ite_eq_right hNe, mul_zero]
      _ = C (inv i) (inv j) := finSum_single (inv j) _
      _ = C j i := (hSym i j).symm
  calc
    det (fun i j => C j i) = det (matMul (matMul P C) P) := det_congr (fun i j => (hPCP i j).symm)
    _ = (det P * det C) * det P := by rw [det_mul, det_mul]
    _ = (det P * det P) * det C := by ring1
    _ = det C := by rw [hDetP2, one_mul]

end RingDet

/-! ### Quotient-free base change `E ⊗_F B` (`baseChangeAlg`) -/

section BaseChange

variable {K : Type*} [ExplicitField K]
variable {dF p dB : Nat} {F : FinFieldExt K dF}

/-- Slice multiplication for the quotient-free base change `E ⊗_F B`. -/
@[expose] def baseChangeSliceMul (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B)
    (x y : Vec K (p * dB)) (k : Fin p) : AlgElem B :=
  sumFin fun i : Fin p => sumFin fun j : Fin p =>
    φ.toFun (E.mul (unitVec i) (unitVec j) k) * ((⟨rowSlice x i⟩ : AlgElem B) * ⟨rowSlice y j⟩)

private theorem baseChangeSliceMul_comm (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B)
    (x y : Vec K (p * dB)) (k : Fin p) :
    baseChangeSliceMul E φ x y k = baseChangeSliceMul E φ y x k := by
  unfold baseChangeSliceMul
  rw [sumFin_swap]
  apply sumFin_congr; intro j
  apply sumFin_congr; intro i
  rw [E.mul_comm (unitVec i) (unitVec j), mul_comm (⟨rowSlice x i⟩ : AlgElem B)]

private theorem baseChangeSliceMul_add_left (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B)
    (x y z : Vec K (p * dB)) (k : Fin p) :
    baseChangeSliceMul E φ x (vecAdd y z) k =
      baseChangeSliceMul E φ x y k + baseChangeSliceMul E φ x z k := by
  unfold baseChangeSliceMul
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  rw [← sumFin_add]
  apply sumFin_congr; intro j
  have hSl : (⟨rowSlice (vecAdd y z) j⟩ : AlgElem B) = (⟨rowSlice y j⟩ : AlgElem B) + ⟨rowSlice z j⟩ := by
    apply AlgElem.ext; intro r
    rw [rowSlice_apply, vecAdd_apply, AlgElem.add_val, vecAdd_apply, rowSlice_apply, rowSlice_apply]
  rw [hSl]; ring1

private theorem baseChangeSliceMul_smul_left (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B)
    (c : K) (x y : Vec K (p * dB)) (k : Fin p) :
    baseChangeSliceMul E φ (vecSmul c x) y k = AlgElem.smul c (baseChangeSliceMul E φ x y k) := by
  unfold baseChangeSliceMul
  rw [AlgElem.smul_sumFin]
  apply sumFin_congr; intro i
  rw [AlgElem.smul_sumFin]
  apply sumFin_congr; intro j
  have hSl : (⟨rowSlice (vecSmul c x) i⟩ : AlgElem B) = AlgElem.smul c (⟨rowSlice x i⟩ : AlgElem B) := by
    apply AlgElem.ext; intro r
    rw [rowSlice_apply, vecSmul_apply, AlgElem.smul_val, vecSmul_apply, rowSlice_apply]
  rw [hSl, AlgElem.smul_mul_left, AlgElem.smul_mul_right]

private theorem baseChangeSliceMul_one (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B)
    (x : Vec K (p * dB)) (k : Fin p) :
    baseChangeSliceMul E φ (unflattenVec fun i : Fin p => (φ.toFun (E.one i)).val) x k =
      ⟨rowSlice x k⟩ := by
  unfold baseChangeSliceMul
  rw [sumFin_swap]
  calc
    sumFin (fun j : Fin p => sumFin fun i : Fin p =>
        φ.toFun (E.mul (unitVec i) (unitVec j) k) *
          ((⟨rowSlice (unflattenVec fun m : Fin p => (φ.toFun (E.one m)).val) i⟩ : AlgElem B) *
            ⟨rowSlice x j⟩))
        = sumFin (fun j : Fin p =>
            (sumFin fun i : Fin p => φ.toFun (E.one i * E.mul (unitVec i) (unitVec j) k)) *
              ⟨rowSlice x j⟩) := by
          apply sumFin_congr; intro j
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro i
          rw [rowSlice_unflattenVec, φ.map_mul]; ring1
    _ = sumFin (fun j : Fin p => φ.toFun (E.mul E.one (unitVec j) k) * ⟨rowSlice x j⟩) := by
          apply sumFin_congr; intro j
          congr 1
          rw [← φ.map_sumFin]
          apply congrArg φ.toFun
          have hExp : E.mul E.one (unitVec j) k =
              sumFin fun i : Fin p => E.one i * E.mul (unitVec i) (unitVec j) k := by
            conv_lhs => rw [vec_eq_vecSumFin_unitVec E.one, E.mul_sumFin_left]
            apply sumFin_congr; intro i
            rw [E.mul_smul_left, vecSmul_apply]
          exact hExp.symm
    _ = sumFin (fun j : Fin p => if j = k then (⟨rowSlice x k⟩ : AlgElem B) else 0) := by
          apply sumFin_congr; intro j
          rw [E.one_mul, unitVec_apply]
          by_cases hjk : j = k
          · subst hjk; rw [ite_eq_left rfl, ite_eq_left rfl, φ.map_one, one_mul]
          · rw [ite_eq_right hjk, ite_eq_right (Ne.symm hjk), φ.map_zero, zero_mul]
    _ = ⟨rowSlice x k⟩ := sumFin_ite_eq k (fun _ => (⟨rowSlice x k⟩ : AlgElem B))

private theorem baseChangeSliceMul_assoc (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B)
    (x y z : Vec K (p * dB)) (k : Fin p) :
    baseChangeSliceMul E φ (unflattenVec fun m => (baseChangeSliceMul E φ x y m).val) z k =
      baseChangeSliceMul E φ x (unflattenVec fun m => (baseChangeSliceMul E φ y z m).val) k := by
  let xB : Fin p → AlgElem B := fun i => ⟨rowSlice x i⟩
  let yB : Fin p → AlgElem B := fun j => ⟨rowSlice y j⟩
  let zB : Fin p → AlgElem B := fun l => ⟨rowSlice z l⟩
  have hLHS : baseChangeSliceMul E φ (unflattenVec fun m => (baseChangeSliceMul E φ x y m).val) z k =
      sumFin fun i : Fin p => sumFin fun j : Fin p => sumFin fun l : Fin p =>
        φ.toFun (E.mul (E.mul (unitVec i) (unitVec j)) (unitVec l) k) * (xB i * yB j * zB l) := by
    unfold baseChangeSliceMul
    calc
      sumFin (fun m : Fin p => sumFin fun l : Fin p =>
          φ.toFun (E.mul (unitVec m) (unitVec l) k) *
            ((⟨rowSlice (unflattenVec fun m' => (sumFin fun i : Fin p => sumFin fun j : Fin p =>
              φ.toFun (E.mul (unitVec i) (unitVec j) m') * (xB i * yB j)).val) m⟩ : AlgElem B) * zB l))
          = sumFin (fun m : Fin p => sumFin fun l : Fin p => sumFin fun i : Fin p => sumFin fun j : Fin p =>
              φ.toFun (E.mul (unitVec i) (unitVec j) m * E.mul (unitVec m) (unitVec l) k) *
                (xB i * yB j * zB l)) := by
            apply sumFin_congr; intro m; apply sumFin_congr; intro l
            rw [rowSlice_unflattenVec, ← sumFin_mul_right, ← sumFin_mul_left]
            apply sumFin_congr; intro i
            rw [← sumFin_mul_right, ← sumFin_mul_left]
            apply sumFin_congr; intro j
            rw [φ.map_mul]; ring1
      _ = sumFin (fun i : Fin p => sumFin fun j : Fin p => sumFin fun l : Fin p =>
            (sumFin fun m : Fin p =>
              φ.toFun (E.mul (unitVec i) (unitVec j) m * E.mul (unitVec m) (unitVec l) k)) *
              (xB i * yB j * zB l)) := by
            rw [sumFin_swap]
            trans (sumFin fun l : Fin p => sumFin fun i : Fin p => sumFin fun j : Fin p => sumFin fun m : Fin p =>
                φ.toFun (E.mul (unitVec i) (unitVec j) m * E.mul (unitVec m) (unitVec l) k) *
                  (xB i * yB j * zB l))
            · apply sumFin_congr; intro l
              rw [sumFin_swap]
              apply sumFin_congr; intro i
              rw [sumFin_swap]
            · rw [sumFin_swap]
              apply sumFin_congr; intro i
              rw [sumFin_swap]
              apply sumFin_congr; intro j
              apply sumFin_congr; intro l
              rw [← sumFin_mul_right]
      _ = _ := by
            apply sumFin_congr; intro i; apply sumFin_congr; intro j; apply sumFin_congr; intro l
            congr 1
            rw [← φ.map_sumFin]
            apply congrArg φ.toFun
            conv_rhs => rw [vec_eq_vecSumFin_unitVec (E.mul (unitVec i) (unitVec j)), E.mul_sumFin_left]
            apply sumFin_congr; intro m
            rw [E.mul_smul_left, vecSmul_apply]
  have hRHS : baseChangeSliceMul E φ x (unflattenVec fun m => (baseChangeSliceMul E φ y z m).val) k =
      sumFin fun i : Fin p => sumFin fun j : Fin p => sumFin fun l : Fin p =>
        φ.toFun (E.mul (unitVec i) (E.mul (unitVec j) (unitVec l)) k) * (xB i * yB j * zB l) := by
    unfold baseChangeSliceMul
    calc
      sumFin (fun i : Fin p => sumFin fun m : Fin p =>
          φ.toFun (E.mul (unitVec i) (unitVec m) k) *
            (xB i * ⟨rowSlice (unflattenVec fun m' => (sumFin fun j : Fin p => sumFin fun l : Fin p =>
              φ.toFun (E.mul (unitVec j) (unitVec l) m') * (yB j * zB l)).val) m⟩))
          = sumFin (fun i : Fin p => sumFin fun m : Fin p => sumFin fun j : Fin p => sumFin fun l : Fin p =>
              φ.toFun (E.mul (unitVec j) (unitVec l) m * E.mul (unitVec i) (unitVec m) k) *
                (xB i * yB j * zB l)) := by
            apply sumFin_congr; intro i; apply sumFin_congr; intro m
            rw [rowSlice_unflattenVec, ← sumFin_mul_left, ← sumFin_mul_left]
            apply sumFin_congr; intro j
            rw [← sumFin_mul_left, ← sumFin_mul_left]
            apply sumFin_congr; intro l
            rw [φ.map_mul]; ring1
      _ = sumFin (fun i : Fin p => sumFin fun j : Fin p => sumFin fun l : Fin p =>
            (sumFin fun m : Fin p =>
              φ.toFun (E.mul (unitVec j) (unitVec l) m * E.mul (unitVec i) (unitVec m) k)) *
              (xB i * yB j * zB l)) := by
            apply sumFin_congr; intro i
            rw [sumFin_swap]
            apply sumFin_congr; intro j
            rw [sumFin_swap]
            apply sumFin_congr; intro l
            rw [← sumFin_mul_right]
      _ = _ := by
            apply sumFin_congr; intro i; apply sumFin_congr; intro j; apply sumFin_congr; intro l
            congr 1
            rw [← φ.map_sumFin]
            apply congrArg φ.toFun
            conv_rhs => rw [vec_eq_vecSumFin_unitVec (E.mul (unitVec j) (unitVec l)), E.mul_sumFin_right]
            apply sumFin_congr; intro m
            rw [E.mul_smul_right, vecSmul_apply]
  rw [hLHS, hRHS]
  apply sumFin_congr; intro i; apply sumFin_congr; intro j; apply sumFin_congr; intro l
  rw [E.mul_assoc]

/-- Quotient-free base change `E ⊗_F B` as an explicit rank-`(p * dB)` commutative `K`-algebra. -/
def baseChangeAlg (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B) : FinAlgebra K (p * dB) where
  one := unflattenVec fun i : Fin p => (φ.toFun (E.one i)).val
  mul x y := unflattenVec fun k : Fin p => (baseChangeSliceMul E φ x y k).val
  mul_comm x y := vector_ext fun idx => by
    rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx, unflattenVec_pairIdx,
      baseChangeSliceMul_comm]
  mul_assoc x y z := vector_ext fun idx => by
    rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx, unflattenVec_pairIdx,
      baseChangeSliceMul_assoc]
  one_mul x := vector_ext fun idx => by
    rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx, baseChangeSliceMul_one, rowSlice_apply]
  mul_add_left x y z := vector_ext fun idx => by
    rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx, vecAdd_apply,
      unflattenVec_pairIdx, unflattenVec_pairIdx, baseChangeSliceMul_add_left,
      AlgElem.add_val, vecAdd_apply]
  mul_smul_left c x y := vector_ext fun idx => by
    rw [← pairIdx_fst_snd idx, unflattenVec_pairIdx, vecSmul_apply, unflattenVec_pairIdx,
      baseChangeSliceMul_smul_left, AlgElem.smul_val, vecSmul_apply]

/-- Pure tensor `e ⊗_F b` in `baseChangeAlg E φ`. -/
@[expose] def baseChangePure {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (e : AlgElem E) (b : AlgElem B) : AlgElem (baseChangeAlg E φ) :=
  ⟨unflattenVec fun i : Fin p => (φ.toFun (e.val i) * b).val⟩

theorem baseChangePure_rowSlice {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (e : AlgElem E) (b : AlgElem B) (i : Fin p) :
    (⟨rowSlice (baseChangePure (φ := φ) e b).val i⟩ : AlgElem B) = φ.toFun (e.val i) * b := by
  apply AlgElem.ext_val
  dsimp only [baseChangePure]
  exact rowSlice_unflattenVec _ i

theorem baseChangePure_mul {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (e1 e2 : AlgElem E) (b1 b2 : AlgElem B) :
    baseChangePure (φ := φ) e1 b1 * baseChangePure (φ := φ) e2 b2 =
      baseChangePure (φ := φ) (e1 * e2) (b1 * b2) := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx]
  change (unflattenVec fun k : Fin p => (baseChangeSliceMul E φ (baseChangePure (φ := φ) e1 b1).val
    (baseChangePure (φ := φ) e2 b2).val k).val) (pairIdx (fstIdx idx) (sndIdx idx)) =
    (unflattenVec fun k : Fin p => (φ.toFun ((e1 * e2).val k) * (b1 * b2)).val)
      (pairIdx (fstIdx idx) (sndIdx idx))
  rw [unflattenVec_pairIdx, unflattenVec_pairIdx]
  apply congrArg (fun v : AlgElem B => v.val (sndIdx idx))
  unfold baseChangeSliceMul
  calc
    sumFin (fun i : Fin p => sumFin fun j : Fin p =>
        φ.toFun (E.mul (unitVec i) (unitVec j) (fstIdx idx)) *
          ((⟨rowSlice (baseChangePure (φ := φ) e1 b1).val i⟩ : AlgElem B) *
            ⟨rowSlice (baseChangePure (φ := φ) e2 b2).val j⟩))
        = (sumFin fun i : Fin p => sumFin fun j : Fin p =>
            φ.toFun (e1.val i * e2.val j * E.mul (unitVec i) (unitVec j) (fstIdx idx))) * (b1 * b2) := by
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro i
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro j
          rw [baseChangePure_rowSlice, baseChangePure_rowSlice, φ.map_mul, φ.map_mul]; ring1
    _ = φ.toFun ((e1 * e2).val (fstIdx idx)) * (b1 * b2) := by
          congr 1
          have hExp : (e1 * e2).val (fstIdx idx) =
              sumFin fun i : Fin p => sumFin fun j : Fin p =>
                e1.val i * e2.val j * E.mul (unitVec i) (unitVec j) (fstIdx idx) :=
            E.mul_expand e1.val e2.val (fstIdx idx)
          rw [hExp, φ.map_sumFin]
          apply sumFin_congr; intro i
          exact (φ.map_sumFin _).symm

theorem baseChangePure_add_left {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (e1 e2 : AlgElem E) (b : AlgElem B) :
    baseChangePure (φ := φ) (e1 + e2) b =
      baseChangePure (φ := φ) e1 b + baseChangePure (φ := φ) e2 b := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx, AlgElem.add_val, vecAdd_apply]
  dsimp only [baseChangePure]
  rw [unflattenVec_pairIdx, unflattenVec_pairIdx, unflattenVec_pairIdx]
  have hB : φ.toFun ((e1 + e2).val (fstIdx idx)) * b =
      φ.toFun (e1.val (fstIdx idx)) * b + φ.toFun (e2.val (fstIdx idx)) * b := by
    rw [AlgElem.add_val, vecAdd_apply, φ.map_add]; ring1
  exact (congrArg (fun v : AlgElem B => v.val (sndIdx idx)) hB).trans
    (by rw [AlgElem.add_val, vecAdd_apply])

theorem baseChangePure_add_right {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (e : AlgElem E) (b1 b2 : AlgElem B) :
    baseChangePure (φ := φ) e (b1 + b2) =
      baseChangePure (φ := φ) e b1 + baseChangePure (φ := φ) e b2 := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx, AlgElem.add_val, vecAdd_apply]
  dsimp only [baseChangePure]
  rw [unflattenVec_pairIdx, unflattenVec_pairIdx, unflattenVec_pairIdx]
  have hB : φ.toFun (e.val (fstIdx idx)) * (b1 + b2) =
      φ.toFun (e.val (fstIdx idx)) * b1 + φ.toFun (e.val (fstIdx idx)) * b2 := by ring1
  exact (congrArg (fun v : AlgElem B => v.val (sndIdx idx)) hB).trans
    (by rw [AlgElem.add_val, vecAdd_apply])

theorem baseChangePure_smul_mid {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (c : AlgElem F.toFinAlgebra) (e : AlgElem E) (b : AlgElem B) :
    baseChangePure (φ := φ) (AlgElem.smul c e) b =
      baseChangePure (φ := φ) e (φ.toFun c * b) := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx]
  dsimp only [baseChangePure]
  rw [unflattenVec_pairIdx, unflattenVec_pairIdx]
  have hB : φ.toFun ((AlgElem.smul c e).val (fstIdx idx)) * b =
      φ.toFun (e.val (fstIdx idx)) * (φ.toFun c * b) := by
    rw [AlgElem.smul_val, vecSmul_apply, φ.map_mul]; ring1
  exact congrArg (fun v : AlgElem B => v.val (sndIdx idx)) hB

theorem baseChangePure_smul_K {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (c : K) (e : AlgElem E) (b : AlgElem B) :
    AlgElem.smul c (baseChangePure (φ := φ) e b) =
      baseChangePure (φ := φ) e (AlgElem.smul c b) := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx, AlgElem.smul_val, vecSmul_apply]
  dsimp only [baseChangePure]
  rw [unflattenVec_pairIdx, unflattenVec_pairIdx]
  have hB : AlgElem.smul c (φ.toFun (e.val (fstIdx idx)) * b) =
      φ.toFun (e.val (fstIdx idx)) * AlgElem.smul c b := (AlgElem.smul_mul_right c _ _).symm
  have hL : c * (φ.toFun (e.val (fstIdx idx)) * b).val (sndIdx idx) =
      (AlgElem.smul c (φ.toFun (e.val (fstIdx idx)) * b)).val (sndIdx idx) := by
    rw [AlgElem.smul_val, vecSmul_apply]
  exact hL.trans (congrArg (fun v : AlgElem B => v.val (sndIdx idx)) hB)

theorem baseChangePure_zero_right {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B} (e : AlgElem E) :
    baseChangePure (φ := φ) e 0 = 0 := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx]
  dsimp only [baseChangePure]
  rw [unflattenVec_pairIdx, mul_zero]
  change (vecZero dB).get (sndIdx idx) = (vecZero (p * dB)).get (pairIdx (fstIdx idx) (sndIdx idx))
  rw [vecZero_apply, vecZero_apply]

theorem baseChangePure_sumFin_left {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B} {m : Nat}
    (es : Fin m → AlgElem E) (b : AlgElem B) :
    baseChangePure (φ := φ) (sumFin es) b = sumFin (fun i => baseChangePure (φ := φ) (es i) b) := by
  induction m with
  | zero =>
      apply AlgElem.ext; intro idx
      rw [← pairIdx_fst_snd idx]
      change (baseChangePure (φ := φ) 0 b).val (pairIdx (fstIdx idx) (sndIdx idx)) =
        (0 : AlgElem (baseChangeAlg E φ)).val (pairIdx (fstIdx idx) (sndIdx idx))
      dsimp only [baseChangePure]
      rw [unflattenVec_pairIdx]
      have h0 : φ.toFun ((0 : AlgElem E).val (fstIdx idx)) * b = 0 := by
        change φ.toFun (vecZero p (fstIdx idx)) * b = 0
        rw [vecZero_apply, φ.map_zero, zero_mul]
      rw [h0]
      change (vecZero dB).get (sndIdx idx) = (vecZero (p * dB)).get (pairIdx (fstIdx idx) (sndIdx idx))
      rw [vecZero_apply, vecZero_apply]
  | succ m ih =>
      rw [sumFin_succ, baseChangePure_add_left, ih, sumFin_succ]

theorem baseChangePure_sumFin_right {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B} {m : Nat}
    (e : AlgElem E) (bs : Fin m → AlgElem B) :
    baseChangePure (φ := φ) e (sumFin bs) = sumFin (fun i => baseChangePure (φ := φ) e (bs i)) := by
  induction m with
  | zero => exact baseChangePure_zero_right e
  | succ m ih =>
      rw [sumFin_succ, baseChangePure_add_right, ih, sumFin_succ]

/-- Every element of `baseChangeAlg E φ` expands as `∑_i (basisVec i) ⊗_F (rowSlice z i)`. -/
theorem baseChange_eq_sumFin {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (z : AlgElem (baseChangeAlg E φ)) :
    z = sumFin fun i : Fin p => baseChangePure (φ := φ) (AlgElem.basisVec i) ⟨rowSlice z.val i⟩ := by
  apply AlgElem.ext; intro idx
  rw [← pairIdx_fst_snd idx, AlgElem.sumFin_val]
  calc
    z.val (pairIdx (fstIdx idx) (sndIdx idx)) = rowSlice z.val (fstIdx idx) (sndIdx idx) :=
      (rowSlice_apply z.val (fstIdx idx) (sndIdx idx)).symm
    _ = sumFin (fun i : Fin p => if i = fstIdx idx then rowSlice z.val (fstIdx idx) (sndIdx idx) else 0) :=
      (sumFin_ite_eq (fstIdx idx) (fun _ => rowSlice z.val (fstIdx idx) (sndIdx idx))).symm
    _ = sumFin (fun i : Fin p => (baseChangePure (φ := φ) (AlgElem.basisVec i) ⟨rowSlice z.val i⟩).val
          (pairIdx (fstIdx idx) (sndIdx idx))) := by
      apply sumFin_congr; intro i
      change _ = (unflattenVec fun m : Fin p => (φ.toFun (unitVec i m) * ⟨rowSlice z.val i⟩).val)
        (pairIdx (fstIdx idx) (sndIdx idx))
      rw [unflattenVec_pairIdx, unitVec_apply]
      by_cases hi : i = fstIdx idx
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, φ.map_one, one_mul]
      · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi), φ.map_zero, zero_mul]
        change (0 : K) = (vecZero dB).get (sndIdx idx)
        exact (vecZero_apply (sndIdx idx)).symm

/-- Right inclusion `B → baseChangeAlg E φ` sending `b ↦ 1 ⊗ b`. -/
def baseChangeInr (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B) :
    AlgHom B (baseChangeAlg E φ) where
  toFun b := baseChangePure (φ := φ) 1 b
  map_one := by
    apply AlgElem.ext; intro idx
    rw [← pairIdx_fst_snd idx]
    dsimp only [baseChangePure]
    change (unflattenVec fun i : Fin p => (φ.toFun ((1 : AlgElem E).val i) * 1).val)
        (pairIdx (fstIdx idx) (sndIdx idx)) =
      (unflattenVec fun i : Fin p => (φ.toFun (E.one i)).val)
        (pairIdx (fstIdx idx) (sndIdx idx))
    rw [unflattenVec_pairIdx, unflattenVec_pairIdx, mul_one]; rfl
  map_add b1 b2 := baseChangePure_add_right 1 b1 b2
  map_mul b1 b2 := by rw [baseChangePure_mul, one_mul]
  map_smul c b := (baseChangePure_smul_K c 1 b).symm

/-- Left inclusion `restrictK E → baseChangeAlg E φ` sending `e ↦ e ⊗ 1`. -/
def baseChangeInl (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B) :
    AlgHom (restrictK E) (baseChangeAlg E φ) where
  toFun x := baseChangePure (φ := φ) (restrictKUnpack x) 1
  map_one := by
    have h1 : restrictKUnpack (1 : AlgElem (restrictK E)) = (1 : AlgElem E) := by
      rw [← restrictKPack_one, restrictK_unpack_pack]
    rw [h1]
    exact (baseChangeInr E φ).map_one
  map_add x y := by
    have hU : restrictKUnpack (x + y) = restrictKUnpack x + restrictKUnpack y := by
      conv_lhs => rw [← restrictK_pack_unpack x, ← restrictK_pack_unpack y, ← restrictKPack_add,
        restrictK_unpack_pack]
    rw [hU, baseChangePure_add_left]
  map_mul x y := by
    have hU : restrictKUnpack (x * y) = restrictKUnpack x * restrictKUnpack y := by
      conv_lhs => rw [← restrictK_pack_unpack x, ← restrictK_pack_unpack y, ← restrictKPack_mul,
        restrictK_unpack_pack]
    rw [hU, baseChangePure_mul, mul_one]
  map_smul c x := by
    have hU : restrictKUnpack (AlgElem.smul c x) =
        AlgElem.smul (AlgElem.scalar c) (restrictKUnpack x) := by
      conv_lhs => rw [← restrictK_pack_unpack x, ← restrictKPack_smul, restrictK_unpack_pack]
    rw [hU, baseChangePure_smul_mid, φ.map_scalar, AlgElem.scalar_mul_eq_smul, baseChangePure_smul_K]

theorem baseChangeInr_apply (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B) (b : AlgElem B) :
    (baseChangeInr E φ).toFun b = baseChangePure (φ := φ) 1 b := by
  rfl

theorem baseChangeInl_apply (E : FinAlgebra (AlgElem F.toFinAlgebra) p)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B) (x : AlgElem (restrictK E)) :
    (baseChangeInl E φ).toFun x = baseChangePure (φ := φ) (restrictKUnpack x) 1 := by
  rfl

/-- Endomorphism `σ ⊗_F id_B` of `baseChangeAlg E φ` induced by `σ : AlgHom E E`. -/
def baseChangeMapLeft {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B) (σ : AlgHom E E) :
    AlgHom (baseChangeAlg E φ) (baseChangeAlg E φ) where
  toFun z := sumFin fun i : Fin p =>
    baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i)) ⟨rowSlice z.val i⟩
  map_one := by
    calc
      sumFin (fun i : Fin p =>
          baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i))
            ⟨rowSlice (baseChangeAlg E φ).one i⟩)
          = sumFin (fun i : Fin p =>
              baseChangePure (φ := φ) (AlgElem.smul (E.one i) (σ.toFun (AlgElem.basisVec i))) 1) := by
            apply sumFin_congr; intro i
            change baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i))
              ⟨rowSlice (unflattenVec fun m => (φ.toFun (E.one m)).val) i⟩ = _
            rw [rowSlice_unflattenVec, baseChangePure_smul_mid, mul_one]
      _ = baseChangePure (φ := φ)
            (sumFin fun i : Fin p => AlgElem.smul (E.one i) (σ.toFun (AlgElem.basisVec i))) 1 :=
            (baseChangePure_sumFin_left _ 1).symm
      _ = baseChangePure (φ := φ) (σ.toFun 1) 1 := by
            congr 1
            conv_rhs => rw [AlgElem.eq_sumFin_basisVec (1 : AlgElem E), σ.map_sumFin]
            apply sumFin_congr; intro i; exact (σ.map_smul (E.one i) (AlgElem.basisVec i)).symm
      _ = 1 := by rw [σ.map_one]; exact (baseChangeInr E φ).map_one
  map_add x y := by
    rw [← sumFin_add]
    apply sumFin_congr; intro i
    have hSl : (⟨rowSlice (x + y).val i⟩ : AlgElem B) = (⟨rowSlice x.val i⟩ : AlgElem B) + ⟨rowSlice y.val i⟩ := by
      apply AlgElem.ext; intro r
      rw [rowSlice_apply, AlgElem.add_val, vecAdd_apply, AlgElem.add_val, vecAdd_apply,
        rowSlice_apply, rowSlice_apply]
    rw [hSl, baseChangePure_add_right]
  map_mul x y := by
    have hPure : ∀ (e : AlgElem E) (b : AlgElem B),
        sumFin (fun i : Fin p => baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i))
          ⟨rowSlice (baseChangePure (φ := φ) e b).val i⟩) =
        baseChangePure (φ := φ) (σ.toFun e) b := by
      intro e b
      calc
        sumFin (fun i : Fin p => baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i))
            ⟨rowSlice (baseChangePure (φ := φ) e b).val i⟩)
            = sumFin (fun i : Fin p =>
                baseChangePure (φ := φ) (AlgElem.smul (e.val i) (σ.toFun (AlgElem.basisVec i))) b) := by
              apply sumFin_congr; intro i
              rw [baseChangePure_rowSlice, baseChangePure_smul_mid]
        _ = baseChangePure (φ := φ)
              (sumFin fun i : Fin p => AlgElem.smul (e.val i) (σ.toFun (AlgElem.basisVec i))) b :=
              (baseChangePure_sumFin_left _ b).symm
        _ = baseChangePure (φ := φ) (σ.toFun e) b := by
              congr 1
              conv_rhs => rw [AlgElem.eq_sumFin_basisVec e, σ.map_sumFin]
              apply sumFin_congr; intro i; exact (σ.map_smul (e.val i) (AlgElem.basisVec i)).symm
    have hAdd : ∀ u v : AlgElem (baseChangeAlg E φ),
        sumFin (fun i : Fin p => baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i))
          ⟨rowSlice (u + v).val i⟩) =
        sumFin (fun i : Fin p => baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i)) ⟨rowSlice u.val i⟩) +
        sumFin (fun i : Fin p => baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i)) ⟨rowSlice v.val i⟩) := by
      intro u v; rw [← sumFin_add]; apply sumFin_congr; intro i
      have hSl : (⟨rowSlice (u + v).val i⟩ : AlgElem B) = (⟨rowSlice u.val i⟩ : AlgElem B) + ⟨rowSlice v.val i⟩ := by
        apply AlgElem.ext; intro r
        rw [rowSlice_apply, AlgElem.add_val, vecAdd_apply, AlgElem.add_val, vecAdd_apply,
          rowSlice_apply, rowSlice_apply]
      rw [hSl, baseChangePure_add_right]
    have hSum : ∀ {m : Nat} (g : Fin m → AlgElem (baseChangeAlg E φ)),
        sumFin (fun i : Fin p => baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i))
          ⟨rowSlice (sumFin g).val i⟩) =
        sumFin (fun k : Fin m => sumFin fun i : Fin p =>
          baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i)) ⟨rowSlice (g k).val i⟩) := by
      intro m
      induction m with
      | zero =>
          intro _
          calc
            sumFin (fun i : Fin p => baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i))
                ⟨rowSlice (0 : AlgElem (baseChangeAlg E φ)).val i⟩)
                = sumFin (fun _ : Fin p => (0 : AlgElem (baseChangeAlg E φ))) := by
                  apply sumFin_congr; intro i
                  have hSl : (⟨rowSlice (0 : AlgElem (baseChangeAlg E φ)).val i⟩ : AlgElem B) = 0 := by
                    apply AlgElem.ext; intro r; rw [rowSlice_apply]
                    change (vecZero (p * dB)).get (pairIdx i r) = (vecZero dB).get r
                    rw [vecZero_apply, vecZero_apply]
                  rw [hSl, baseChangePure_zero_right]
            _ = 0 := sumFin_zero
      | succ m ih =>
          intro g; rw [sumFin_succ, hAdd, ih, sumFin_succ]
    conv_lhs => rw [baseChange_eq_sumFin x, baseChange_eq_sumFin y]
    rw [← sumFin_mul_right]
    trans (sumFin fun i : Fin p => sumFin fun j : Fin p =>
        baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i * AlgElem.basisVec j))
          ((⟨rowSlice x.val i⟩ : AlgElem B) * ⟨rowSlice y.val j⟩))
    · rw [hSum]
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left, hSum]
      apply sumFin_congr; intro j
      rw [baseChangePure_mul, hPure]
    · rw [← sumFin_mul_right]
      apply sumFin_congr; intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j
      rw [σ.map_mul, baseChangePure_mul]
  map_smul c x := by
    rw [AlgElem.smul_sumFin]
    apply sumFin_congr; intro i
    have hSl : (⟨rowSlice (AlgElem.smul c x).val i⟩ : AlgElem B) =
        AlgElem.smul c (⟨rowSlice x.val i⟩ : AlgElem B) := by
      apply AlgElem.ext; intro r
      rw [rowSlice_apply, AlgElem.smul_val, vecSmul_apply, AlgElem.smul_val, vecSmul_apply, rowSlice_apply]
    rw [hSl, baseChangePure_smul_K]

theorem baseChangeMapLeft_pure {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B) (σ : AlgHom E E)
    (e : AlgElem E) (b : AlgElem B) :
    (baseChangeMapLeft φ σ).toFun (baseChangePure (φ := φ) e b) =
      baseChangePure (φ := φ) (σ.toFun e) b := by
  change sumFin (fun i : Fin p => baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i))
    ⟨rowSlice (baseChangePure (φ := φ) e b).val i⟩) = _
  calc
    sumFin (fun i : Fin p => baseChangePure (φ := φ) (σ.toFun (AlgElem.basisVec i))
        ⟨rowSlice (baseChangePure (φ := φ) e b).val i⟩)
        = sumFin (fun i : Fin p =>
            baseChangePure (φ := φ) (AlgElem.smul (e.val i) (σ.toFun (AlgElem.basisVec i))) b) := by
          apply sumFin_congr; intro i
          rw [baseChangePure_rowSlice, baseChangePure_smul_mid]
    _ = baseChangePure (φ := φ)
          (sumFin fun i : Fin p => AlgElem.smul (e.val i) (σ.toFun (AlgElem.basisVec i))) b :=
          (baseChangePure_sumFin_left _ b).symm
    _ = baseChangePure (φ := φ) (σ.toFun e) b := by
          congr 1
          conv_rhs => rw [AlgElem.eq_sumFin_basisVec e, σ.map_sumFin]
          apply sumFin_congr; intro i; exact (σ.map_smul (e.val i) (AlgElem.basisVec i)).symm

theorem iterateHom_baseChangeMapLeft_pure {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B) (σ : AlgHom E E) :
    (k : Nat) → (e : AlgElem E) → (b : AlgElem B) →
      iterateHom (baseChangeMapLeft φ σ) k (baseChangePure (φ := φ) e b) =
        baseChangePure (φ := φ) (iterateHom σ k e) b
  | 0, _, _ => rfl
  | k + 1, e, b => by
      rw [iterateHom_succ, iterateHom_baseChangeMapLeft_pure φ σ k e b,
        baseChangeMapLeft_pure, iterateHom_succ]

theorem baseChangeMapLeft_inr {E : FinAlgebra (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B) (σ : AlgHom E E) (b : AlgElem B) :
    (baseChangeMapLeft φ σ).toFun ((baseChangeInr E φ).toFun b) = (baseChangeInr E φ).toFun b := by
  change (baseChangeMapLeft φ σ).toFun (baseChangePure (φ := φ) 1 b) = baseChangePure (φ := φ) 1 b
  rw [baseChangeMapLeft_pure, σ.map_one]

section NormalCoord

variable [DecidableEq K]

/-- Normal-basis coordinate extraction `normalCoordBase nb z j ∈ B` in `E ⊗_F B`. -/
@[expose] def normalCoordBase {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) (j : Fin p) : AlgElem B :=
  sumFin fun i : Fin p => φ.toFun (nb.coords (AlgElem.basisVec i) j) * ⟨rowSlice z.val i⟩

theorem baseChange_normal_expand {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    z = sumFin fun j : Fin p =>
      baseChangePure (φ := φ) (iterateHom ext.sigma j.val nb.gen) (normalCoordBase nb z j) := by
  calc
    z = sumFin fun i : Fin p => baseChangePure (φ := φ) (AlgElem.basisVec i) ⟨rowSlice z.val i⟩ :=
        baseChange_eq_sumFin z
    _ = sumFin fun i : Fin p => sumFin fun j : Fin p =>
          baseChangePure (φ := φ) (iterateHom ext.sigma j.val nb.gen)
            (φ.toFun (nb.coords (AlgElem.basisVec i) j) * ⟨rowSlice z.val i⟩) := by
        apply sumFin_congr; intro i
        conv_lhs => rw [nb.laws.span_eq (AlgElem.basisVec i)]
        rw [baseChangePure_sumFin_left]
        apply sumFin_congr; intro j
        rw [baseChangePure_smul_mid]
    _ = sumFin fun j : Fin p =>
          baseChangePure (φ := φ) (iterateHom ext.sigma j.val nb.gen) (normalCoordBase nb z j) := by
        rw [sumFin_swap]
        apply sumFin_congr; intro j
        exact (baseChangePure_sumFin_right _ _).symm

theorem normalCoordBase_pure {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (e : AlgElem ext.E.toFinAlgebra) (b : AlgElem B) (j : Fin p) :
    normalCoordBase (φ := φ) nb (baseChangePure (φ := φ) e b) j = φ.toFun (nb.coords e j) * b := by
  unfold normalCoordBase
  have hCoordsSum : ∀ {m : Nat} (g : Fin m → AlgElem ext.E.toFinAlgebra),
      nb.coords (sumFin g) j = sumFin (fun i => nb.coords (g i) j) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hZ : nb.coords 0 j = 0 := by
          have h := nb.laws.coords_smul 0 0 j
          rw [AlgElem.zero_smul, zero_mul] at h; exact h
        exact hZ
    | succ m ih =>
        intro g; rw [sumFin_succ, nb.laws.coords_add, ih, sumFin_succ]
  calc
    sumFin (fun i : Fin p => φ.toFun (nb.coords (AlgElem.basisVec i) j) *
        ⟨rowSlice (baseChangePure (φ := φ) e b).val i⟩)
        = (sumFin fun i : Fin p => φ.toFun (e.val i * nb.coords (AlgElem.basisVec i) j)) * b := by
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro i
          rw [baseChangePure_rowSlice, φ.map_mul]; ring1
    _ = φ.toFun (nb.coords e j) * b := by
          congr 1
          rw [← φ.map_sumFin]
          apply congrArg φ.toFun
          conv_rhs => rw [AlgElem.eq_sumFin_basisVec e, hCoordsSum]
          apply sumFin_congr; intro i
          exact (nb.laws.coords_smul (e.val i) (AlgElem.basisVec i) j).symm

theorem normalCoordBase_add {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (x y : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) (j : Fin p) :
    normalCoordBase nb (x + y) j = normalCoordBase nb x j + normalCoordBase nb y j := by
  unfold normalCoordBase
  rw [← sumFin_add]
  apply sumFin_congr; intro i
  have hSl : (⟨rowSlice (x + y).val i⟩ : AlgElem B) = (⟨rowSlice x.val i⟩ : AlgElem B) + ⟨rowSlice y.val i⟩ := by
    apply AlgElem.ext; intro r
    rw [rowSlice_apply, AlgElem.add_val, vecAdd_apply, AlgElem.add_val, vecAdd_apply,
      rowSlice_apply, rowSlice_apply]
  rw [hSl]; ring1

theorem normalCoordBase_sumFin {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B} {m : Nat}
    (g : Fin m → AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) (j : Fin p) :
    normalCoordBase nb (sumFin g) j = sumFin (fun i => normalCoordBase nb (g i) j) := by
  induction m with
  | zero =>
      unfold normalCoordBase
      calc
        sumFin (fun i : Fin p => φ.toFun (nb.coords (AlgElem.basisVec i) j) *
            ⟨rowSlice (0 : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)).val i⟩)
            = sumFin (fun _ : Fin p => (0 : AlgElem B)) := by
              apply sumFin_congr; intro i
              have hSl : (⟨rowSlice (0 : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)).val i⟩ : AlgElem B) = 0 := by
                apply AlgElem.ext; intro r; rw [rowSlice_apply]
                change (vecZero (p * dB)).get (pairIdx i r) = (vecZero dB).get r
                rw [vecZero_apply, vecZero_apply]
              rw [hSl, mul_zero]
        _ = 0 := sumFin_zero
  | succ m ih =>
      rw [sumFin_succ, normalCoordBase_add, ih, sumFin_succ]

theorem normalCoordBase_sigma {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) (j : Fin p) :
    normalCoordBase nb ((baseChangeMapLeft φ ext.sigma).toFun z) j =
      normalCoordBase nb z ⟨(j.val + p - 1) % p, Nat.mod_lt _ ext.pPrime.pos⟩ := by
  conv_lhs => rw [baseChange_normal_expand nb z, (baseChangeMapLeft φ ext.sigma).map_sumFin]
  rw [normalCoordBase_sumFin]
  have hp := ext.pPrime.pos
  calc
    sumFin (fun k : Fin p => normalCoordBase nb
        ((baseChangeMapLeft φ ext.sigma).toFun
          (baseChangePure (φ := φ) (iterateHom ext.sigma k.val nb.gen) (normalCoordBase nb z k))) j)
        = sumFin (fun k : Fin p =>
            if k = ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩ then normalCoordBase nb z k else 0) := by
          apply sumFin_congr; intro k
          rw [baseChangeMapLeft_pure, ← iterateHom_succ]
          have hMod : iterateHom ext.sigma (k.val + 1) nb.gen =
              iterateHom ext.sigma ((k.val + 1) % p) nb.gen := by
            by_cases hLt : k.val + 1 < p
            · rw [Remainder.mod_eq_of_lt hLt]
            · have hEq : k.val + 1 = p := by have := k.isLt; omega0
              rw [hEq, Nat.mod_self, ext.sigma_pow_p]; rfl
          rw [hMod, normalCoordBase_pure,
            nb.laws.coords_basis j ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩]
          by_cases hEq : j = ⟨(k.val + 1) % p, Nat.mod_lt _ hp⟩
          · have hkEq : k = ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩ := by
              have hJ : j.val = (k.val + 1) % p := congrArg Fin.val hEq
              apply Fin.ext; dsimp only
              by_cases hLt : k.val + 1 < p
              · rw [Remainder.mod_eq_of_lt hLt] at hJ
                have hVal : j.val + p - 1 = p * 1 + k.val := by omega0
                rw [hVal, Remainder.mul_add_mod, Remainder.mod_eq_of_lt k.isLt]
              · have hK : k.val + 1 = p := by have := k.isLt; omega0
                rw [hK, Nat.mod_self] at hJ
                have hVal : j.val + p - 1 = k.val := by omega0
                rw [hVal, Remainder.mod_eq_of_lt k.isLt]
            rw [ite_eq_left hEq, ite_eq_left hkEq, φ.map_one, one_mul]
          · have hkNe : k ≠ ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩ := by
              intro hkEq; apply hEq; apply Fin.ext; dsimp only
              have hK : k.val = (j.val + p - 1) % p := congrArg Fin.val hkEq
              by_cases hj0 : j.val = 0
              · have hVal : j.val + p - 1 = p - 1 := by omega0
                rw [hVal, Remainder.mod_eq_of_lt (by omega0 : p - 1 < p)] at hK
                have hK1 : k.val + 1 = p := by omega0
                rw [hK1, Nat.mod_self, hj0]
              · have hVal : j.val + p - 1 = p * 1 + (j.val - 1) := by omega0
                rw [hVal, Remainder.mul_add_mod, Remainder.mod_eq_of_lt (by have := j.isLt; omega0)] at hK
                have hK1 : k.val + 1 = j.val := by omega0
                rw [hK1, Remainder.mod_eq_of_lt j.isLt]
            rw [ite_eq_right hEq, ite_eq_right hkNe, φ.map_zero, zero_mul]
    _ = normalCoordBase nb z ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩ :=
          sumFin_ite_eq ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩ (fun k => normalCoordBase nb z k)

/-- Closed-form fixed-point extraction `E ⊗_F B → B` using `Tr_{E/F}(α)`. -/
@[expose] def extractBase {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) : AlgElem B :=
  φ.toFun (traceScalar ext nb.gen) * normalCoordBase nb z ⟨0, ext.pPrime.pos⟩

/-- Every `(σ ⊗ id)`-fixed element of `E ⊗_F B` equals `baseChangeInr (extractBase nb z)`. -/
theorem baseChangeInr_extractBase_of_fixed {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ))
    (hFix : (baseChangeMapLeft φ ext.sigma).toFun z = z) :
    (baseChangeInr ext.E.toFinAlgebra φ).toFun (extractBase nb z) = z := by
  have hp := ext.pPrime.pos
  have hConst : ∀ (k : Nat) (hk : k < p),
      normalCoordBase nb z ⟨k, hk⟩ = normalCoordBase nb z ⟨0, hp⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hShift := normalCoordBase_sigma nb z ⟨k + 1, hk⟩
        rw [hFix] at hShift
        have hIdx : (⟨(k + 1 + p - 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
          apply Fin.ext; dsimp only
          have hVal : k + 1 + p - 1 = p * 1 + k := by omega0
          rw [hVal, Remainder.mul_add_mod, Remainder.mod_eq_of_lt (Nat.lt_of_succ_lt hk)]
        rw [hIdx] at hShift
        exact hShift.trans (ih (Nat.lt_of_succ_lt hk))
  calc
    (baseChangeInr ext.E.toFinAlgebra φ).toFun (extractBase nb z)
        = baseChangePure (φ := φ) 1 (φ.toFun (traceScalar ext nb.gen) * normalCoordBase nb z ⟨0, hp⟩) := rfl
    _ = baseChangePure (φ := φ) (AlgElem.scalar (traceScalar ext nb.gen)) (normalCoordBase nb z ⟨0, hp⟩) :=
        (baseChangePure_smul_mid (traceScalar ext nb.gen) 1 _).symm
    _ = baseChangePure (φ := φ) (traceElem ext nb.gen) (normalCoordBase nb z ⟨0, hp⟩) := by
        rw [scalar_traceScalar]
    _ = sumFin (fun j : Fin p =>
          baseChangePure (φ := φ) (iterateHom ext.sigma j.val nb.gen) (normalCoordBase nb z ⟨0, hp⟩)) :=
        baseChangePure_sumFin_left _ _
    _ = sumFin (fun j : Fin p =>
          baseChangePure (φ := φ) (iterateHom ext.sigma j.val nb.gen) (normalCoordBase nb z j)) :=
        sumFin_congr fun j => congrArg (baseChangePure (φ := φ) _) (hConst j.val j.isLt).symm
    _ = z := (baseChange_normal_expand nb z).symm

/-- `extractBase` is a left inverse to `baseChangeInr` (even when `B` has zero divisors!). -/
theorem extractBase_baseChangeInr {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (b : AlgElem B) :
    extractBase nb ((baseChangeInr ext.E.toFinAlgebra φ).toFun b) = b := by
  have hp := ext.pPrime.pos
  have hCoord1 : nb.coords 1 ⟨0, hp⟩ = (traceScalar ext nb.gen)⁻¹ := by
    have hAllEq : ∀ (k : Nat) (hk : k < p), nb.coords 1 ⟨k, hk⟩ = nb.coords 1 ⟨0, hp⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          have hSig : ext.sigma.toFun (1 : AlgElem ext.E.toFinAlgebra) = 1 := ext.sigma.map_one
          have hExp : (1 : AlgElem ext.E.toFinAlgebra) =
              sumFin fun j : Fin p =>
                AlgElem.smul (nb.coords 1 ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩)
                  (iterateHom ext.sigma j.val nb.gen) := by
            conv_lhs => rw [← hSig, nb.laws.span_eq 1, ext.sigma.map_sumFin]
            let fwd : Fin p → Fin p := fun j => ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩
            let bwd : Fin p → Fin p := fun j => ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩
            have hBF : ∀ j : Fin p, bwd (fwd j) = j := fun j => Fin.ext (by
              dsimp only [fwd, bwd]
              by_cases hLt : j.val + 1 < p
              · rw [Remainder.mod_eq_of_lt hLt]
                have hV : j.val + 1 + p - 1 = p * 1 + j.val := by omega0
                rw [hV, Remainder.mul_add_mod, Remainder.mod_eq_of_lt j.isLt]
              · have hJ : j.val + 1 = p := by have := j.isLt; omega0
                rw [hJ, Nat.mod_self]
                have hV : 0 + p - 1 = j.val := by omega0
                rw [hV, Remainder.mod_eq_of_lt j.isLt])
            have hFB : ∀ j : Fin p, fwd (bwd j) = j := fun j => Fin.ext (by
              dsimp only [fwd, bwd]
              by_cases hj0 : j.val = 0
              · have hV : j.val + p - 1 = p - 1 := by omega0
                rw [hV, Remainder.mod_eq_of_lt (by omega0 : p - 1 < p)]
                have hV2 : p - 1 + 1 = p := by omega0
                rw [hV2, Nat.mod_self, hj0]
              · have hV : j.val + p - 1 = p * 1 + (j.val - 1) := by omega0
                have hLt1 : j.val - 1 < p := by have := j.isLt; omega0
                rw [hV, Remainder.mul_add_mod, Remainder.mod_eq_of_lt hLt1]
                have hV2 : j.val - 1 + 1 = j.val := by omega0
                rw [hV2, Remainder.mod_eq_of_lt j.isLt])
            let bij : Bijection p p := ⟨fwd, bwd, hBF, hFB⟩
            calc
              sumFin (fun j : Fin p => ext.sigma.toFun (AlgElem.smul (nb.coords 1 j)
                  (iterateHom ext.sigma j.val nb.gen)))
                  = sumFin (fun j : Fin p => AlgElem.smul (nb.coords 1 (bij.backward (bij.forward j)))
                      (iterateHom ext.sigma (bij.forward j).val nb.gen)) := by
                    apply sumFin_congr; intro j
                    rw [bij.backward_forward, ext.sigma.map_smul, ← iterateHom_succ]
                    change AlgElem.smul (nb.coords 1 j) (iterateHom ext.sigma (j.val + 1) nb.gen) =
                      AlgElem.smul (nb.coords 1 j) (iterateHom ext.sigma ((j.val + 1) % p) nb.gen)
                    by_cases hLt : j.val + 1 < p
                    · rw [Remainder.mod_eq_of_lt hLt]
                    · have hJ : j.val + 1 = p := by have := j.isLt; omega0
                      rw [hJ, Nat.mod_self, ext.sigma_pow_p]; rfl
              _ = sumFin (fun j : Fin p => AlgElem.smul (nb.coords 1 (bij.backward j))
                    (iterateHom ext.sigma j.val nb.gen)) :=
                    sumFin_bijection bij (fun j => AlgElem.smul (nb.coords 1 (bij.backward j))
                      (iterateHom ext.sigma j.val nb.gen))
          have hDiff : sumFin (fun j : Fin p =>
              AlgElem.smul (nb.coords 1 j - nb.coords 1 ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩)
                (iterateHom ext.sigma j.val nb.gen)) = 0 := by
            calc
              sumFin (fun j : Fin p => AlgElem.smul
                  (nb.coords 1 j - nb.coords 1 ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩)
                  (iterateHom ext.sigma j.val nb.gen))
                  = sumFin (fun j : Fin p => AlgElem.smul (nb.coords 1 j) (iterateHom ext.sigma j.val nb.gen)) -
                    sumFin (fun j : Fin p => AlgElem.smul (nb.coords 1 ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩)
                      (iterateHom ext.sigma j.val nb.gen)) := by
                    rw [← sumFin_sub]; apply sumFin_congr; intro j
                    apply AlgElem.ext; intro r
                    rw [AlgElem.smul_val, vecSmul_apply, AlgElem.sub_val, vecSub_apply,
                      AlgElem.smul_val, vecSmul_apply, AlgElem.smul_val, vecSmul_apply]; ring1
              _ = 1 - 1 := by rw [← nb.laws.span_eq 1, ← hExp]
              _ = 0 := by ring1
          have hZ := nb.laws.indep _ hDiff ⟨k + 1, hk⟩
          have hIdx : (⟨(k + 1 + p - 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
            apply Fin.ext; dsimp only
            have hV : k + 1 + p - 1 = p * 1 + k := by omega0
            rw [hV, Remainder.mul_add_mod, Remainder.mod_eq_of_lt (Nat.lt_of_succ_lt hk)]
          rw [hIdx] at hZ
          have hEqK : nb.coords 1 ⟨k + 1, hk⟩ = nb.coords 1 ⟨k, Nat.lt_of_succ_lt hk⟩ := by
            calc nb.coords 1 ⟨k + 1, hk⟩ =
                (nb.coords 1 ⟨k + 1, hk⟩ - nb.coords 1 ⟨k, Nat.lt_of_succ_lt hk⟩) +
                  nb.coords 1 ⟨k, Nat.lt_of_succ_lt hk⟩ := by ring1
            _ = nb.coords 1 ⟨k, Nat.lt_of_succ_lt hk⟩ := by rw [hZ, zero_add]
          exact hEqK.trans (ih (Nat.lt_of_succ_lt hk))
    have hProd1 : nb.coords 1 ⟨0, hp⟩ * traceScalar ext nb.gen = 1 := by
      apply ext.E.scalar_injective
      rw [AlgElem.scalar_mul, AlgElem.scalar_one, scalar_traceScalar]
      unfold traceElem
      rw [AlgElem.scalar_mul_eq_smul, AlgElem.smul_sumFin]
      calc
        sumFin (fun j : Fin p => AlgElem.smul (nb.coords 1 ⟨0, hp⟩) (iterateHom ext.sigma j.val nb.gen))
            = sumFin (fun j : Fin p => AlgElem.smul (nb.coords 1 j) (iterateHom ext.sigma j.val nb.gen)) :=
              sumFin_congr fun j => congrArg (fun c => AlgElem.smul c _) (hAllEq j.val j.isLt).symm
        _ = 1 := (nb.laws.span_eq 1).symm
    have hInv := congrArg (· * (traceScalar ext nb.gen)⁻¹) hProd1
    rw [one_mul, mul_assoc, ExplicitField.mul_inv_cancel _ nb.laws.traceGen_ne_zero, mul_one] at hInv
    exact hInv
  unfold extractBase
  change φ.toFun (traceScalar ext nb.gen) * normalCoordBase nb (baseChangePure (φ := φ) 1 b) ⟨0, hp⟩ = b
  rw [normalCoordBase_pure, hCoord1, ← mul_assoc, ← φ.map_mul,
    ExplicitField.mul_inv_cancel _ nb.laws.traceGen_ne_zero, φ.map_one, one_mul]

theorem extractBase_add {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (x y : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    extractBase nb (x + y) = extractBase nb x + extractBase nb y := by
  unfold extractBase; rw [normalCoordBase_add]; ring1

theorem extractBase_smul_K {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext) {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (c : K) (x : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    extractBase nb (AlgElem.smul c x) = AlgElem.smul c (extractBase nb x) := by
  unfold extractBase normalCoordBase
  rw [← AlgElem.smul_mul_right, AlgElem.smul_sumFin]
  apply congrArg (φ.toFun (traceScalar ext nb.gen) * ·)
  apply sumFin_congr; intro i
  have hSl : (⟨rowSlice (AlgElem.smul c x).val i⟩ : AlgElem B) =
      AlgElem.smul c (⟨rowSlice x.val i⟩ : AlgElem B) := by
    apply AlgElem.ext; intro r
    rw [rowSlice_apply, AlgElem.smul_val, vecSmul_apply, AlgElem.smul_val, vecSmul_apply, rowSlice_apply]
  rw [hSl, AlgElem.smul_mul_right]

end NormalCoord

end BaseChange

/-! ### Rational Fourier orthogonality, Lagrange resolvents, and Kummer descent -/

section KummerStep

variable {K : Type*} [ExplicitField K] [DecidableEq K]
variable {dF p dB : Nat} {F : FinFieldExt K dF}

/-- Purely `Nat`-based modular inverse modulo a prime `p` via Bézout + `findFin?`. -/
def primeModInv {p : Nat} (hp : NumberTheory.Prime p) (m : Nat) (hm1 : 0 < m) (hm2 : m < p) :
    { k : Fin p // (m * k.val) % p = 1 } := by
  let res := GCD.Extended.compute m p
  have hSpec := GCD.Extended.compute_spec m p
  have hG1 : res.gcd = 1 := by
    rcases hp.eq_one_or_self_of_dvd res.gcd hSpec.2.2 with h1 | hP
    · exact h1
    · exfalso
      obtain ⟨q, hq⟩ := hSpec.2.1
      rw [hP] at hq
      cases q with
      | zero => rw [Nat.mul_zero] at hq; omega0
      | succ q' =>
          have hGe : p ≤ p * (q' + 1) := by
            rw [Nat.mul_succ]; exact Nat.le_add_left p (p * q')
          omega0
  have hBez : res.left * (m : Int) + res.right * (p : Int) = 1 := by
    have h := hSpec.1.symm; rw [hG1] at h; exact h
  have h1Mod : 1 % p = 1 := Remainder.mod_eq_of_lt hp.one_lt
  have hEx : ∃ k : Fin p, (m * k.val) % p = 1 := by
    cases hL : res.left with
    | ofNat a =>
        rw [hL] at hBez
        refine ⟨⟨a % p, Nat.mod_lt a hp.pos⟩, ?_⟩
        have hD := Division.mod_add_div a p
        have hAM : a * m = p * ((a / p) * m) + m * (a % p) := by
          calc
            a * m = (a % p + p * (a / p)) * m := by rw [hD]
            _ = p * ((a / p) * m) + m * (a % p) := by ring1
        cases hR : res.right with
        | ofNat b =>
            rw [hR] at hBez
            have hNat : a * m + b * p = 1 := Int.ofNat.inj (by
              have : ((a * m + b * p : Nat) : Int) = Int.ofNat a * ↑m + Int.ofNat b * ↑p := by
                change ((a * m + b * p : Nat) : Int) = (a : Int) * (m : Int) + (b : Int) * (p : Int)
                rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
              exact this.trans hBez)
            have hEq : p * ((a / p) * m + b) + m * (a % p) = 1 := by
              calc p * ((a / p) * m + b) + m * (a % p) = (p * ((a / p) * m) + m * (a % p)) + b * p := by ring1
              _ = a * m + b * p := by rw [← hAM]
              _ = 1 := hNat
            have hMod := congrArg (· % p) hEq
            rw [Remainder.mul_add_mod, h1Mod] at hMod
            exact hMod
        | negSucc b =>
            rw [hR] at hBez
            have hNat : a * m = 1 + (b + 1) * p := Int.ofNat.inj (by
              have hNeg : Int.negSucc b = -((b + 1 : Nat) : Int) := rfl
              rw [hNeg] at hBez
              change ((a * m : Nat) : Int) = ((1 + (b + 1) * p : Nat) : Int)
              rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
              calc
                (a : Int) * (m : Int) = (Int.ofNat a * (m : Int) + -((b + 1 : Nat) : Int) * (p : Int)) +
                    ((b + 1 : Nat) : Int) * (p : Int) := by change _ = ((a : Int) * _ + _) + _; ring1
                _ = 1 + ((b + 1 : Nat) : Int) * (p : Int) := by rw [hBez])
            have hMod := congrArg (· % p) hNat
            have hRHS : 1 + (b + 1) * p = p * (b + 1) + 1 := by ring1
            rw [hAM, Remainder.mul_add_mod, hRHS, Remainder.mul_add_mod, h1Mod] at hMod
            exact hMod
    | negSucc a =>
        rw [hL] at hBez
        cases hR : res.right with
        | negSucc b =>
            rw [hR] at hBez
            exfalso
            have hZero : ((a + 1) * m + (b + 1) * p + 1 : Nat) = 0 := Int.ofNat.inj (by
              have hNL : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
              have hNR : Int.negSucc b = -((b + 1 : Nat) : Int) := rfl
              rw [hNL, hNR] at hBez
              change (((a + 1) * m + (b + 1) * p + 1 : Nat) : Int) = (0 : Int)
              rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
              change ((a + 1 : Nat) : Int) * (m : Int) + ((b + 1 : Nat) : Int) * (p : Int) + 1 = 0
              calc
                ((a + 1 : Nat) : Int) * (m : Int) + ((b + 1 : Nat) : Int) * (p : Int) + 1
                    = ((a + 1 : Nat) : Int) * (m : Int) + ((b + 1 : Nat) : Int) * (p : Int) +
                        (-((a + 1 : Nat) : Int) * (m : Int) + -((b + 1 : Nat) : Int) * (p : Int)) := by rw [hBez]
                _ = 0 := by ring1)
            exact Nat.noConfusion hZero
        | ofNat b =>
            rw [hR] at hBez
            have hNat : b * p = (a + 1) * m + 1 := Int.ofNat.inj (by
              have hNL : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
              rw [hNL] at hBez
              change ((b * p : Nat) : Int) = (((a + 1) * m + 1 : Nat) : Int)
              rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
              change (b : Int) * (p : Int) = ((a + 1 : Nat) : Int) * (m : Int) + 1
              calc
                (b : Int) * (p : Int) = ((a + 1 : Nat) : Int) * (m : Int) +
                    (-((a + 1 : Nat) : Int) * (m : Int) + Int.ofNat b * (p : Int)) := by
                      change _ = _ + (_ + (b : Int) * _); ring1
                _ = ((a + 1 : Nat) : Int) * (m : Int) + 1 := by rw [hBez])
            let r := (a + 1) % p
            have hrLt : r < p := Nat.mod_lt (a + 1) hp.pos
            have hD := Division.mod_add_div (a + 1) p
            by_cases hr0 : r = 0
            · exfalso
              let q := (a + 1) / p
              have hA1 : a + 1 = p * q := by
                have h := hD.symm; change a + 1 = r + p * q at h; rw [hr0, Nat.zero_add] at h; exact h
              have hMod := congrArg (· % p) hNat
              have hLHS : b * p = p * b + 0 := by ring1
              have hRHS : (a + 1) * m + 1 = p * (q * m) + 1 := by rw [hA1]; ring1
              rw [hLHS, Remainder.mul_add_mod, Nat.zero_mod, hRHS, Remainder.mul_add_mod, h1Mod] at hMod
              exact Nat.noConfusion hMod
            · have hkLt : p - r < p := by omega0
              refine ⟨⟨p - r, hkLt⟩, ?_⟩
              let q := (a + 1) / p
              have hSum : p - r + (a + 1) = p * (1 + q) := by
                have h := hD.symm; change a + 1 = r + p * q at h
                have hSub : p - r + r = p := Nat.sub_add_cancel (Nat.le_of_lt hrLt)
                calc
                  p - r + (a + 1) = p - r + (r + p * q) := by rw [h]
                  _ = (p - r + r) + p * q := (Nat.add_assoc _ _ _).symm
                  _ = p + p * q := by rw [hSub]
                  _ = p * (1 + q) := by ring1
              have hEq : p * b + m * (p - r) = p * (m * (1 + q)) + 1 := by
                calc
                  p * b + m * (p - r) = b * p + m * (p - r) := by ring1
                  _ = ((a + 1) * m + 1) + m * (p - r) := by rw [hNat]
                  _ = m * (p - r + (a + 1)) + 1 := by ring1
                  _ = m * (p * (1 + q)) + 1 := by rw [hSum]
                  _ = p * (m * (1 + q)) + 1 := by ring1
              have hMod := congrArg (· % p) hEq
              rw [Remainder.mul_add_mod, Remainder.mul_add_mod, h1Mod] at hMod
              exact hMod
  cases hF : findFin? (fun k : Fin p => decide ((m * k.val) % p = 1)) with
  | some k => exact ⟨k, of_decide_eq_true (findFin?_eq_some hF)⟩
  | none =>
      exfalso
      obtain ⟨k, hk⟩ := hEx
      have hNo := findFin?_eq_none hF k
      rw [decide_eq_true hk] at hNo
      exact Bool.noConfusion hNo

/-- If `∑_{j < p} ζ^j = 0` in a commutative ring `R`, then `ζ^p = 1`. -/
theorem pow_eq_one_of_cyclotomic_sum {R : Type*} [CommRing R] {p : Nat} (_hp : 1 ≤ p)
    {ζ : R} (hSum : sumFin (fun j : Fin p => ζ ^ j.val) = 0) : ζ ^ p = 1 := by
  have hTele : ∀ k : Nat, (ζ - 1) * sumFin (fun j : Fin k => ζ ^ j.val) = ζ ^ k - 1 := by
    intro k
    induction k with
    | zero =>
        change (ζ - 1) * 0 = ζ ^ 0 - 1
        rw [mul_zero, pow_zero]; ring1
    | succ k ih =>
        rw [sumFin_split (left := k) (right := 1), sumFin_succ]
        have hZ0 : sumFin (fun i : Fin 0 => ζ ^ (Fin.natAdd k i.succ).val) = 0 := rfl
        rw [hZ0, add_zero]
        have hLast : (Fin.natAdd k (0 : Fin 1)).val = k := Nat.add_zero k
        rw [hLast, mul_add]
        have hLeft : sumFin (fun j : Fin k => ζ ^ (Fin.castAdd 1 j).val) =
            sumFin (fun j : Fin k => ζ ^ j.val) := rfl
        rw [hLeft, ih, pow_succ]; ring1
  have h0 := hTele p
  rw [hSum, mul_zero] at h0
  calc ζ ^ p = (ζ ^ p - 1) + 1 := by ring1
  _ = 0 + 1 := by rw [← h0]
  _ = 1 := zero_add 1

theorem pow_mod_of_pow_eq_one {R : Type*} [CommRing R] {p : Nat} {ζ : R}
    (hPow : ζ ^ p = 1) (n : Nat) : ζ ^ (n % p) = ζ ^ n := by
  have hD := Division.mod_add_div n p
  conv_rhs => rw [← hD, pow_add, pow_mul, hPow, one_pow, mul_one]

/-- Rational Fourier orthogonality for any prime `p` and any `ζ` with `∑_{j < p} ζ^j = 0`. -/
theorem fourier_orthogonality {R : Type*} [CommRing R] {p : Nat} (hp : NumberTheory.Prime p)
    {ζ : R} (hSum : sumFin (fun j : Fin p => ζ ^ j.val) = 0) (m : Fin p) :
    sumFin (fun j : Fin p => ζ ^ ((m.val * j.val) % p)) = if m.val = 0 then (p : R) else 0 := by
  by_cases hm0 : m.val = 0
  · rw [ite_eq_left hm0]
    have hAll1 : ∀ j : Fin p, ζ ^ ((m.val * j.val) % p) = 1 := fun j => by
      rw [hm0, Nat.zero_mul, Nat.zero_mod, pow_zero]
    rw [sumFin_congr hAll1]
    have hOnes : ∀ k : Nat, sumFin (fun _ : Fin k => (1 : R)) = (k : R) := by
      intro k
      induction k with
      | zero => exact (AddMonoidWithOne.natCast_zero (R := R)).symm
      | succ k ih =>
          rw [sumFin_succ, ih]
          exact (add_comm 1 (k : R)).trans (AddMonoidWithOne.natCast_succ (R := R) k).symm
    exact hOnes p
  · rw [ite_eq_right hm0]
    have hmPos : 0 < m.val := Nat.pos_of_ne_zero hm0
    let inv := primeModInv hp m.val hmPos m.isLt
    let fwd : Fin p → Fin p := fun j => ⟨(m.val * j.val) % p, Nat.mod_lt _ hp.pos⟩
    let bwd : Fin p → Fin p := fun j => ⟨(inv.val.val * j.val) % p, Nat.mod_lt _ hp.pos⟩
    have hModMul : ∀ a b c : Nat, (a * (b % p)) % p = (a * b) % p := by
      intro a b _
      have hD := Division.mod_add_div b p
      have hEq : a * b = p * (a * (b / p)) + a * (b % p) := by
        calc
          a * b = a * (b % p + p * (b / p)) := congrArg (a * ·) hD.symm
          _ = p * (a * (b / p)) + a * (b % p) := by ring1
      rw [hEq, Remainder.mul_add_mod]
    have hBF : ∀ j : Fin p, bwd (fwd j) = j := fun j => Fin.ext (by
      dsimp only [fwd, bwd]
      rw [hModMul inv.val.val (m.val * j.val) p]
      have hEq : inv.val.val * (m.val * j.val) = (m.val * inv.val.val) * j.val := by ring1
      rw [hEq, Nat.mul_comm (m.val * inv.val.val) j.val, ← hModMul j.val (m.val * inv.val.val) p,
        inv.property, Nat.mul_one, Remainder.mod_eq_of_lt j.isLt])
    have hFB : ∀ j : Fin p, fwd (bwd j) = j := fun j => Fin.ext (by
      dsimp only [fwd, bwd]
      rw [hModMul m.val (inv.val.val * j.val) p, ← Nat.mul_assoc,
        Nat.mul_comm (m.val * inv.val.val) j.val, ← hModMul j.val (m.val * inv.val.val) p,
        inv.property, Nat.mul_one, Remainder.mod_eq_of_lt j.isLt])
    let bij : Bijection p p := ⟨fwd, bwd, hBF, hFB⟩
    calc
      sumFin (fun j : Fin p => ζ ^ ((m.val * j.val) % p))
          = sumFin (fun j : Fin p => ζ ^ (bij.forward j).val) := rfl
      _ = sumFin (fun j : Fin p => ζ ^ j.val) := sumFin_bijection bij (fun j => ζ ^ j.val)
      _ = 0 := hSum

/-- Lagrange resolvent `R_k(z) = ∑_{j < p} (1 ⊗ ζ^{k j mod p}) * (σ ⊗ id)^j(z)` in `E ⊗_F B`. -/
@[expose] def resolvent {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (ζ : AlgElem B) (k : Fin p) (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    AlgElem (baseChangeAlg ext.E.toFinAlgebra φ) :=
  sumFin fun j : Fin p =>
    (baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((k.val * j.val) % p)) *
      iterateHom (baseChangeMapLeft φ ext.sigma) j.val z

theorem resolvent_add {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (ζ : AlgElem B) (k : Fin p) (x y : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    resolvent ζ k (x + y) = resolvent ζ k x + resolvent ζ k y := by
  unfold resolvent
  rw [← sumFin_add]
  apply sumFin_congr; intro j
  rw [iterateHom_add_elem]; ring1

theorem resolvent_smul_base {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (ζ : AlgElem B) (k : Fin p) (b : AlgElem B)
    (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    resolvent ζ k ((baseChangeInr ext.E.toFinAlgebra φ).toFun b * z) =
      (baseChangeInr ext.E.toFinAlgebra φ).toFun b * resolvent ζ k z := by
  unfold resolvent
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro j
  have hFix : ∀ t : Nat, iterateHom (baseChangeMapLeft φ ext.sigma) t
      ((baseChangeInr ext.E.toFinAlgebra φ).toFun b) = (baseChangeInr ext.E.toFinAlgebra φ).toFun b := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [iterateHom_succ, ih, baseChangeMapLeft_inr]
  rw [iterateHom_mul_elem, hFix j.val]; ring1

theorem resolvent_sumFin {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B} {m : Nat}
    (ζ : AlgElem B) (k : Fin p) (g : Fin m → AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    resolvent ζ k (sumFin g) = sumFin (fun i => resolvent ζ k (g i)) := by
  induction m with
  | zero =>
      unfold resolvent
      calc
        sumFin (fun j : Fin p => (baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((k.val * j.val) % p)) *
            iterateHom (baseChangeMapLeft φ ext.sigma) j.val 0)
            = sumFin (fun _ : Fin p => (0 : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ))) :=
              sumFin_congr fun j => by rw [iterateHom_zero_elem, mul_zero]
        _ = 0 := sumFin_zero
  | succ m ih =>
      rw [sumFin_succ, resolvent_add, ih, sumFin_succ]

theorem iterateHom_baseChangeMapLeft_pow_p {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    iterateHom (baseChangeMapLeft φ ext.sigma) p z = z := by
  conv_lhs => rw [baseChange_eq_sumFin z, iterateHom_sumFin]
  conv_rhs => rw [baseChange_eq_sumFin z]
  apply sumFin_congr; intro i
  rw [iterateHom_baseChangeMapLeft_pure, ext.sigma_pow_p]

/-- Eigenvector law: `(σ ⊗ id)(R_k(z)) = (1 ⊗ ζ^{p - k}) * R_k(z)`. -/
theorem sigma_resolvent {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    {ζ : AlgElem B} (hZeta : sumFin (fun j : Fin p => ζ ^ j.val) = 0)
    (k : Fin p) (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    (baseChangeMapLeft φ ext.sigma).toFun (resolvent ζ k z) =
      (baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((p - k.val) % p)) * resolvent ζ k z := by
  have hPow1 : ζ ^ p = 1 := pow_eq_one_of_cyclotomic_sum ext.pPrime.pos hZeta
  have hp := ext.pPrime.pos
  unfold resolvent
  rw [(baseChangeMapLeft φ ext.sigma).map_sumFin, ← sumFin_mul_left]
  let fwd : Fin p → Fin p := fun j => ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩
  let bwd : Fin p → Fin p := fun j => ⟨(j.val + p - 1) % p, Nat.mod_lt _ hp⟩
  have hBF : ∀ j : Fin p, bwd (fwd j) = j := fun j => Fin.ext (by
    dsimp only [fwd, bwd]
    by_cases hLt : j.val + 1 < p
    · rw [Remainder.mod_eq_of_lt hLt]
      have hV : j.val + 1 + p - 1 = p * 1 + j.val := by omega0
      rw [hV, Remainder.mul_add_mod, Remainder.mod_eq_of_lt j.isLt]
    · have hJ : j.val + 1 = p := by have := j.isLt; omega0
      rw [hJ, Nat.mod_self]
      have hV : 0 + p - 1 = j.val := by omega0
      rw [hV, Remainder.mod_eq_of_lt j.isLt])
  have hFB : ∀ j : Fin p, fwd (bwd j) = j := fun j => Fin.ext (by
    dsimp only [fwd, bwd]
    by_cases hj0 : j.val = 0
    · have hV : j.val + p - 1 = p - 1 := by omega0
      rw [hV, Remainder.mod_eq_of_lt (by omega0 : p - 1 < p)]
      have hV2 : p - 1 + 1 = p := by omega0
      rw [hV2, Nat.mod_self, hj0]
    · have hV : j.val + p - 1 = p * 1 + (j.val - 1) := by omega0
      have hLt1 : j.val - 1 < p := by have := j.isLt; omega0
      rw [hV, Remainder.mul_add_mod, Remainder.mod_eq_of_lt hLt1]
      have hV2 : j.val - 1 + 1 = j.val := by omega0
      rw [hV2, Remainder.mod_eq_of_lt j.isLt])
  let bij : Bijection p p := ⟨fwd, bwd, hBF, hFB⟩
  calc
    sumFin (fun j : Fin p => (baseChangeMapLeft φ ext.sigma).toFun
        ((baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((k.val * j.val) % p)) *
          iterateHom (baseChangeMapLeft φ ext.sigma) j.val z))
        = sumFin (fun j : Fin p =>
            (baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((p - k.val) % p)) *
              ((baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((k.val * (bij.forward j).val) % p)) *
                iterateHom (baseChangeMapLeft φ ext.sigma) (bij.forward j).val z)) := by
          apply sumFin_congr; intro j
          rw [(baseChangeMapLeft φ ext.sigma).map_mul, baseChangeMapLeft_inr,
            ← iterateHom_succ, ← mul_assoc, ← (baseChangeInr ext.E.toFinAlgebra φ).map_mul]
          have hIter : iterateHom (baseChangeMapLeft φ ext.sigma) (j.val + 1) z =
              iterateHom (baseChangeMapLeft φ ext.sigma) (bij.forward j).val z := by
            change _ = iterateHom (baseChangeMapLeft φ ext.sigma) ((j.val + 1) % p) z
            by_cases hLt : j.val + 1 < p
            · rw [Remainder.mod_eq_of_lt hLt]
            · have hJ : j.val + 1 = p := by have := j.isLt; omega0
              rw [hJ, Nat.mod_self, iterateHom_baseChangeMapLeft_pow_p]; rfl
          rw [hIter]
          congr 2
          rw [pow_mod_of_pow_eq_one hPow1, pow_mod_of_pow_eq_one hPow1, pow_mod_of_pow_eq_one hPow1,
            ← pow_add]
          have hExp : (p - k.val) + k.val * (bij.forward j).val =
              (p - k.val) + k.val * ((j.val + 1) % p) := rfl
          rw [hExp]
          by_cases hLt : j.val + 1 < p
          · rw [Remainder.mod_eq_of_lt hLt]
            have hA : (p - k.val) + k.val * (j.val + 1) = p + k.val * j.val := by
              have := k.isLt; rw [Nat.mul_succ]; omega0
            rw [hA, pow_add, hPow1, one_mul]
          · have hJ : j.val + 1 = p := by have := j.isLt; omega0
            rw [hJ, Nat.mod_self, Nat.mul_zero, Nat.add_zero]
            have hA : k.val * j.val = k.val * (p - 1) := by congr 1; omega0
            have hB : (p - k.val) + k.val * p = p + k.val * j.val := by
              rw [hA]
              have h1 : k.val * (p - 1) + k.val = k.val * p := by
                have := Nat.sub_add_cancel hp
                calc k.val * (p - 1) + k.val = k.val * (p - 1 + 1) := by ring1
                _ = k.val * p := by rw [this]
              have := k.isLt; omega0
            calc
              ζ ^ (k.val * j.val) = 1 * ζ ^ (k.val * j.val) := (one_mul _).symm
              _ = ζ ^ (p + k.val * j.val) := by rw [pow_add, hPow1]
              _ = ζ ^ ((p - k.val) + k.val * p) := by rw [hB]
              _ = ζ ^ (p - k.val) * (ζ ^ p) ^ k.val := by rw [pow_add, Nat.mul_comm k.val p, pow_mul]
              _ = ζ ^ (p - k.val) := by rw [hPow1, one_pow, mul_one]
    _ = sumFin (fun j : Fin p =>
          (baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((p - k.val) % p)) *
            ((baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((k.val * j.val) % p)) *
              iterateHom (baseChangeMapLeft φ ext.sigma) j.val z)) :=
          sumFin_bijection bij (fun j =>
            (baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((p - k.val) % p)) *
              ((baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((k.val * j.val) % p)) *
                iterateHom (baseChangeMapLeft φ ext.sigma) j.val z))

/-- Fourier inversion: `∑_{k < p} R_k(z) = p • z`. -/
theorem sumFin_resolvent {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    {ζ : AlgElem B} (hZeta : sumFin (fun j : Fin p => ζ ^ j.val) = 0)
    (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    sumFin (fun k : Fin p => resolvent ζ k z) = AlgElem.smul (p : K) z := by
  unfold resolvent
  rw [sumFin_swap]
  calc
    sumFin (fun j : Fin p => sumFin fun k : Fin p =>
        (baseChangeInr ext.E.toFinAlgebra φ).toFun (ζ ^ ((k.val * j.val) % p)) *
          iterateHom (baseChangeMapLeft φ ext.sigma) j.val z)
        = sumFin (fun j : Fin p =>
            (baseChangeInr ext.E.toFinAlgebra φ).toFun (sumFin fun k : Fin p => ζ ^ ((j.val * k.val) % p)) *
              iterateHom (baseChangeMapLeft φ ext.sigma) j.val z) := by
          apply sumFin_congr; intro j
          rw [(baseChangeInr ext.E.toFinAlgebra φ).map_sumFin, ← sumFin_mul_right]
          apply sumFin_congr; intro k; rw [Nat.mul_comm k.val j.val]
    _ = sumFin (fun j : Fin p =>
          if j = ⟨0, ext.pPrime.pos⟩ then AlgElem.smul (p : K) z else 0) := by
          apply sumFin_congr; intro j
          rw [fourier_orthogonality ext.pPrime hZeta j]
          by_cases hj : j = ⟨0, ext.pPrime.pos⟩
          · subst hj
            rw [ite_eq_left rfl, ite_eq_left rfl]
            change (baseChangeInr ext.E.toFinAlgebra φ).toFun (p : AlgElem B) * z = AlgElem.smul (p : K) z
            rw [AlgElem.natCast_eq_scalar, (baseChangeInr ext.E.toFinAlgebra φ).map_scalar,
              AlgElem.scalar_mul_eq_smul]
          · have hjNe : j.val ≠ 0 := fun h => hj (Fin.ext h)
            rw [ite_eq_right hj, ite_eq_right hjNe, (baseChangeInr ext.E.toFinAlgebra φ).map_zero, zero_mul]
    _ = AlgElem.smul (p : K) z := sumFin_ite_eq ⟨0, ext.pPrime.pos⟩ (fun _ => AlgElem.smul (p : K) z)

/-- The `p`-th power of any Lagrange resolvent is fixed by `σ ⊗ id`. -/
theorem sigma_resolvent_pow_p {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    {ζ : AlgElem B} (hZeta : sumFin (fun j : Fin p => ζ ^ j.val) = 0)
    (k : Fin p) (z : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)) :
    (baseChangeMapLeft φ ext.sigma).toFun ((resolvent ζ k z) ^ p) = (resolvent ζ k z) ^ p := by
  have hPow1 : ζ ^ p = 1 := pow_eq_one_of_cyclotomic_sum ext.pPrime.pos hZeta
  rw [(baseChangeMapLeft φ ext.sigma).map_pow, sigma_resolvent hZeta k z, comm_mul_pow,
    ← (baseChangeInr ext.E.toFinAlgebra φ).map_pow, ← pow_mul, Nat.mul_comm _ p, pow_mul,
    hPow1, one_pow, (baseChangeInr ext.E.toFinAlgebra φ).map_one, one_mul]

private theorem sub_add_mod_ne_zero {p a b : Nat} (ha : a < p) (hb : b < p) (hNe : a ≠ b) :
    (b + p - a) % p ≠ 0 := by
  intro h0
  by_cases hLt : a < b
  · have hV : b + p - a = p * 1 + (b - a) := by omega0
    rw [hV, Remainder.mul_add_mod, Remainder.mod_eq_of_lt (by omega0 : b - a < p)] at h0
    omega0
  · rw [Remainder.mod_eq_of_lt (by omega0 : b + p - a < p)] at h0
    omega0

/-- Circulant-determinant unit theorem: for a normal basis generator `α`, the first resolvent
`u = R_1(α ⊗ 1)` is a unit in `E ⊗_F B` with explicit inverse `uInv` (even if `B` has zero divisors!). -/
def resolventUnitInverse (hK : CharZeroField K)
    {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext)
    {B : FinAlgebra K dB} {φ : AlgHom F.toFinAlgebra B}
    {ζ : AlgElem B} (hZeta : sumFin (fun j : Fin p => ζ ^ j.val) = 0) :
    { uInv : AlgElem (baseChangeAlg ext.E.toFinAlgebra φ) //
      resolvent ζ ⟨1, ext.pPrime.one_lt⟩ (baseChangePure (φ := φ) nb.gen 1) * uInv = 1 } := by
  have hp := ext.pPrime.pos
  have hPow1 : ζ ^ p = 1 := pow_eq_one_of_cyclotomic_sum hp hZeta
  let S := AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)
  let inr := baseChangeInr ext.E.toFinAlgebra φ
  let α1 : S := baseChangePure (φ := φ) nb.gen 1
  let R : Fin p → S := fun k => resolvent ζ k α1
  let C : Mat S p := fun i j =>
    baseChangePure (φ := φ) (iterateHom ext.sigma ((j.val + p - i.val) % p) nb.gen) 1
  let V : Mat S p := fun j k => inr.toFun (ζ ^ ((j.val * k.val) % p))
  let VStar : Mat S p := fun k i => inr.toFun (ζ ^ (((p - k.val) * i.val) % p))
  have hModAdd : ∀ a b : Nat, (a % p + b) % p = (a + b) % p := fun a b => by
    have hD := Division.mod_add_div a p
    have hEq : a + b = p * (a / p) + (a % p + b) := by omega0
    rw [hEq, Remainder.mul_add_mod]
  -- 1. V* * V = p * I
  have hVStarV : ∀ a b : Fin p, matMul VStar V a b = if a = b then AlgElem.scalar (p : K) else 0 := by
    intro a b
    unfold matMul; rw [finSum_eq_sumFin]
    dsimp only [VStar, V]
    let m : Fin p := ⟨(b.val + p - a.val) % p, Nat.mod_lt _ hp⟩
    calc
      sumFin (fun j : Fin p => inr.toFun (ζ ^ (((p - a.val) * j.val) % p)) *
          inr.toFun (ζ ^ ((j.val * b.val) % p)))
          = inr.toFun (sumFin fun j : Fin p => ζ ^ ((m.val * j.val) % p)) := by
            rw [inr.map_sumFin]
            apply sumFin_congr; intro j
            rw [← inr.map_mul]
            apply congrArg inr.toFun
            rw [pow_mod_of_pow_eq_one hPow1, pow_mod_of_pow_eq_one hPow1,
              pow_mod_of_pow_eq_one hPow1, ← pow_add]
            have hD := Division.mod_add_div (b.val + p - a.val) p
            have hEq : (p - a.val) * j.val + j.val * b.val = (b.val + p - a.val) * j.val := by
              have := a.isLt
              calc
                (p - a.val) * j.val + j.val * b.val = ((p - a.val) + b.val) * j.val := by ring1
                _ = (b.val + p - a.val) * j.val := by congr 1; omega0
            rw [hEq]
            have hMulD : (b.val + p - a.val) * j.val =
                m.val * j.val + p * (((b.val + p - a.val) / p) * j.val) := by
              dsimp only [m]
              calc
                (b.val + p - a.val) * j.val = ((b.val + p - a.val) % p + p * ((b.val + p - a.val) / p)) * j.val := by
                  rw [hD]
                _ = _ := by ring1
            rw [hMulD, pow_add, pow_mul ζ p, hPow1, one_pow, mul_one]
      _ = if a = b then AlgElem.scalar (p : K) else 0 := by
            rw [fourier_orthogonality ext.pPrime hZeta m]
            by_cases hab : a = b
            · subst hab
              have hm0 : m.val = 0 := by
                dsimp only [m]
                have hV : a.val + p - a.val = p := by have := a.isLt; omega0
                rw [hV, Nat.mod_self]
              rw [ite_eq_left rfl, ite_eq_left hm0, AlgElem.natCast_eq_scalar, inr.map_scalar]
            · have hmNe : m.val ≠ 0 :=
                sub_add_mod_ne_zero a.isLt b.isLt (fun h => hab (Fin.ext h))
              rw [ite_eq_right hab, ite_eq_right hmNe, inr.map_zero]
  -- 2. C * V = V * diag(R)
  have hCV : ∀ i k : Fin p, matMul C V i k = V i k * R k := by
    intro i k
    unfold matMul; rw [finSum_eq_sumFin]
    dsimp only [C, V, R, α1, resolvent]
    rw [← sumFin_mul_left]
    let fwd : Fin p → Fin p := fun j => ⟨(j.val + p - i.val) % p, Nat.mod_lt _ hp⟩
    let bwd : Fin p → Fin p := fun j => ⟨(j.val + i.val) % p, Nat.mod_lt _ hp⟩
    have hBF : ∀ j : Fin p, bwd (fwd j) = j := fun j => Fin.ext (by
      dsimp only [fwd, bwd]
      rw [hModAdd (j.val + p - i.val) i.val]
      have hV : j.val + p - i.val + i.val = p * 1 + j.val := by have := i.isLt; omega0
      rw [hV, Remainder.mul_add_mod, Remainder.mod_eq_of_lt j.isLt])
    have hFB : ∀ j : Fin p, fwd (bwd j) = j := fun j => Fin.ext (by
      dsimp only [fwd, bwd]
      have hV1 : (j.val + i.val) % p + p - i.val = (j.val + i.val) % p + (p - i.val) := by
        have := i.isLt; omega0
      rw [hV1, hModAdd (j.val + i.val) (p - i.val)]
      have hV2 : j.val + i.val + (p - i.val) = p * 1 + j.val := by have := i.isLt; omega0
      rw [hV2, Remainder.mul_add_mod, Remainder.mod_eq_of_lt j.isLt])
    let bij : Bijection p p := ⟨fwd, bwd, hBF, hFB⟩
    calc
      sumFin (fun j : Fin p =>
          baseChangePure (φ := φ) (iterateHom ext.sigma ((j.val + p - i.val) % p) nb.gen) 1 *
            inr.toFun (ζ ^ ((j.val * k.val) % p)))
          = sumFin (fun j : Fin p =>
              inr.toFun (ζ ^ ((i.val * k.val) % p)) *
                (inr.toFun (ζ ^ ((k.val * (bij.forward j).val) % p)) *
                  iterateHom (baseChangeMapLeft φ ext.sigma) (bij.forward j).val
                    (baseChangePure (φ := φ) nb.gen 1))) := by
            apply sumFin_congr; intro j
            rw [iterateHom_baseChangeMapLeft_pure, ← mul_assoc, ← inr.map_mul, mul_comm (inr.toFun _)]
            congr 2
            rw [pow_mod_of_pow_eq_one hPow1, pow_mod_of_pow_eq_one hPow1, pow_mod_of_pow_eq_one hPow1,
              ← pow_add]
            have hD := Division.mod_add_div (j.val + p - i.val) p
            have hExp : i.val * k.val + k.val * ((j.val + p - i.val) % p) +
                p * (k.val * ((j.val + p - i.val) / p)) = j.val * k.val + p * k.val := by
              have h1 : (j.val + p - i.val) % p + p * ((j.val + p - i.val) / p) = j.val + p - i.val := hD
              have hiLt := i.isLt
              calc
                i.val * k.val + k.val * ((j.val + p - i.val) % p) +
                    p * (k.val * ((j.val + p - i.val) / p))
                    = i.val * k.val + k.val * ((j.val + p - i.val) % p + p * ((j.val + p - i.val) / p)) := by
                      ring1
                _ = i.val * k.val + k.val * (j.val + p - i.val) := by rw [h1]
                _ = k.val * (i.val + (j.val + p - i.val)) := by ring1
                _ = k.val * (j.val + p) := by congr 1; omega0
                _ = j.val * k.val + p * k.val := by ring1
            calc
              ζ ^ (j.val * k.val) = ζ ^ (j.val * k.val) * (ζ ^ p) ^ k.val := by rw [hPow1, one_pow, mul_one]
              _ = ζ ^ (j.val * k.val + p * k.val) := by rw [pow_add, pow_mul ζ p]
              _ = ζ ^ (i.val * k.val + k.val * ((j.val + p - i.val) % p) +
                    p * (k.val * ((j.val + p - i.val) / p))) := by rw [hExp]
              _ = ζ ^ (i.val * k.val + k.val * ((j.val + p - i.val) % p)) *
                    (ζ ^ p) ^ (k.val * ((j.val + p - i.val) / p)) := by rw [pow_add, pow_mul ζ p]
              _ = ζ ^ (i.val * k.val + k.val * (bij.forward j).val) := by rw [hPow1, one_pow, mul_one]
      _ = sumFin (fun j : Fin p =>
            inr.toFun (ζ ^ ((i.val * k.val) % p)) *
              (inr.toFun (ζ ^ ((k.val * j.val) % p)) *
                iterateHom (baseChangeMapLeft φ ext.sigma) j.val
                  (baseChangePure (φ := φ) nb.gen 1))) :=
            sumFin_bijection bij (fun j =>
              inr.toFun (ζ ^ ((i.val * k.val) % p)) *
                (inr.toFun (ζ ^ ((k.val * j.val) % p)) *
                  iterateHom (baseChangeMapLeft φ ext.sigma) j.val
                    (baseChangePure (φ := φ) nb.gen 1)))
  -- 3. V* * C * V = diag(p * R_k), so det C = ∏ R_k
  have hDetC_eq_prod : det C = prodFin R := by
    have hVStarCV : ∀ a b : Fin p, matMul VStar (matMul C V) a b =
        if a = b then AlgElem.scalar (p : K) * R a else 0 := by
      intro a b
      unfold matMul
      calc
        finSum (fun i : Fin p => VStar a i * matMul C V i b)
            = finSum (fun i : Fin p => VStar a i * (V i b * R b)) :=
              finSum_congr fun i => congrArg (VStar a i * ·) (hCV i b)
        _ = (finSum fun i : Fin p => VStar a i * V i b) * R b := by
              rw [← finSum_mul_right]; exact finSum_congr fun i => (mul_assoc _ _ _).symm
        _ = (if a = b then AlgElem.scalar (p : K) else 0) * R b := congrArg (· * R b) (hVStarV a b)
        _ = if a = b then AlgElem.scalar (p : K) * R a else 0 := by
              by_cases hab : a = b
              · subst hab; rw [ite_eq_left rfl, ite_eq_left rfl]
              · rw [ite_eq_right hab, ite_eq_right hab, zero_mul]
    have hDet1 : det VStar * (det C * det V) = (AlgElem.scalar (p : K)) ^ p * prodFin R := by
      calc
        det VStar * (det C * det V) = det (matMul VStar (matMul C V)) := by rw [det_mul, det_mul]
        _ = det (fun a b => if a = b then AlgElem.scalar (p : K) * R a else 0) := det_congr hVStarCV
        _ = prodFin (fun a : Fin p => AlgElem.scalar (p : K) * R a) := det_diag _
        _ = (AlgElem.scalar (p : K)) ^ p * prodFin R := by rw [prodFin_mul, prodFin_const]
    have hDet2 : det VStar * det V = (AlgElem.scalar (p : K)) ^ p := by
      calc
        det VStar * det V = det (matMul VStar V) := (det_mul VStar V).symm
        _ = det (fun a b => if a = b then AlgElem.scalar (p : K) else 0) := det_congr hVStarV
        _ = (AlgElem.scalar (p : K)) ^ p := (det_diag _).trans (prodFin_const _ p)
    have hEqP : (AlgElem.scalar (p : K)) ^ p * det C = (AlgElem.scalar (p : K)) ^ p * prodFin R := by
      calc
        (AlgElem.scalar (p : K)) ^ p * det C = (det VStar * det V) * det C := by rw [hDet2]
        _ = det VStar * (det C * det V) := by ring1
        _ = (AlgElem.scalar (p : K)) ^ p * prodFin R := hDet1
    have hpNe : (p : K) ≠ 0 := hK p hp
    have hInvP : AlgElem.scalar (((p : K)⁻¹) ^ p) * (AlgElem.scalar (p : K)) ^ p = (1 : S) := by
      rw [← AlgElem.scalar_pow, ← AlgElem.scalar_mul, ← comm_mul_pow,
        mul_comm (p : K)⁻¹, ExplicitField.mul_inv_cancel _ hpNe, one_pow, AlgElem.scalar_one]
    have hCancel := congrArg (AlgElem.scalar (((p : K)⁻¹) ^ p) * ·) hEqP
    rw [← mul_assoc, ← mul_assoc, hInvP, one_mul, one_mul] at hCancel
    exact hCancel
  -- 4. det(C^T) = det(C) via involution i ↦ (p - i) % p
  have hDetCT : det (fun i j => C j i) = det C := by
    let inv : Fin p → Fin p := fun i => ⟨(p - i.val) % p, Nat.mod_lt _ hp⟩
    have hInv : ∀ i : Fin p, inv (inv i) = i := fun i => Fin.ext (by
      dsimp only [inv]
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · have h1 : p - i.val < p := by omega0
        rw [Remainder.mod_eq_of_lt h1]
        have h2 : p - (p - i.val) = i.val := by have := i.isLt; omega0
        rw [h2, Remainder.mod_eq_of_lt i.isLt])
    apply det_transpose_of_involution inv hInv C
    intro i j
    dsimp only [C, inv]
    congr 2
    have hMod : (i.val + p - j.val) % p = ((p - j.val) % p + p - (p - i.val) % p) % p := by
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.zero_add]
        have hEq : (p - j.val) % p + p = p * 1 + (p - j.val) % p := by ring1
        rw [hEq, Remainder.mul_add_mod]
        exact (Remainder.mod_eq_of_lt (Nat.mod_lt (p - j.val) hp)).symm
      · by_cases hj0 : j.val = 0
        · rw [hj0, Nat.sub_zero, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
          rw [Remainder.mod_eq_of_lt (by omega0 : p - i.val < p)]
          have h1 : p - (p - i.val) = i.val := by have := i.isLt; omega0
          have h2 : i.val + p = p * 1 + i.val := by ring1
          rw [h1, h2, Remainder.mul_add_mod, Remainder.mod_eq_of_lt i.isLt]
        · rw [Remainder.mod_eq_of_lt (by omega0 : p - j.val < p),
            Remainder.mod_eq_of_lt (by omega0 : p - i.val < p)]
          have hEq : (p - j.val) + p - (p - i.val) = i.val + p - j.val := by
            have := i.isLt; have := j.isLt; omega0
          rw [hEq]
    rw [hMod]
  -- 5. C^T * C = inr ∘ φ ∘ traceGram
  have hCTC : ∀ a b : Fin p, matMul (fun i j => C j i) C a b = inr.toFun (φ.toFun (nb.gram.matrix a b)) := by
    intro a b
    unfold matMul; rw [finSum_eq_sumFin]
    dsimp only [C]
    rw [nb.gram.matrix_def a b]
    let inv : Fin p → Fin p := fun i => ⟨(p - i.val) % p, Nat.mod_lt _ hp⟩
    have hInv : ∀ i : Fin p, inv (inv i) = i := fun i => Fin.ext (by
      dsimp only [inv]
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · rw [Remainder.mod_eq_of_lt (by omega0 : p - i.val < p)]
        have h2 : p - (p - i.val) = i.val := by have := i.isLt; omega0
        rw [h2, Remainder.mod_eq_of_lt i.isLt])
    let bij : Bijection p p := ⟨inv, inv, hInv, hInv⟩
    have hPowMod : ∀ (n : Nat) (x : AlgElem ext.E.toFinAlgebra),
        iterateHom ext.sigma (n % p) x = iterateHom ext.sigma n x := by
      intro n x
      have hD := Division.mod_add_div n p
      have hMulP : ∀ (q : Nat) (y : AlgElem ext.E.toFinAlgebra), iterateHom ext.sigma (p * q) y = y := by
        intro q y
        induction q with
        | zero => rw [Nat.mul_zero]; rfl
        | succ q ih => rw [Nat.mul_succ, iterateHom_add, ih, ext.sigma_pow_p]
      conv_rhs => rw [← hD, iterateHom_add, hMulP]
    calc
      sumFin (fun i : Fin p =>
          baseChangePure (φ := φ) (iterateHom ext.sigma ((a.val + p - i.val) % p) nb.gen) 1 *
            baseChangePure (φ := φ) (iterateHom ext.sigma ((b.val + p - i.val) % p) nb.gen) 1)
          = baseChangePure (φ := φ) (sumFin fun i : Fin p =>
              iterateHom ext.sigma (bij.forward i).val
                (iterateHom ext.sigma a.val nb.gen * iterateHom ext.sigma b.val nb.gen)) 1 := by
            rw [baseChangePure_sumFin_left]
            apply sumFin_congr; intro i
            rw [baseChangePure_mul, mul_one, iterateHom_mul_elem, ← iterateHom_add, ← iterateHom_add]
            congr 1; apply congrArg₂ (· * ·)
            · rw [← hPowMod (a.val + (bij.forward i).val)]
              congr 1; dsimp only [bij, inv]
              by_cases hi0 : i.val = 0
              · rw [hi0, Nat.sub_zero, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
                have hV : a.val + p = p * 1 + a.val := by ring1
                rw [hV, Remainder.mul_add_mod]
              · rw [Remainder.mod_eq_of_lt (by omega0 : p - i.val < p)]
                have hV : a.val + p - i.val = a.val + (p - i.val) := by have := i.isLt; omega0
                rw [hV]
            · rw [← hPowMod (b.val + (bij.forward i).val)]
              congr 1; dsimp only [bij, inv]
              by_cases hi0 : i.val = 0
              · rw [hi0, Nat.sub_zero, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
                have hV : b.val + p = p * 1 + b.val := by ring1
                rw [hV, Remainder.mul_add_mod]
              · rw [Remainder.mod_eq_of_lt (by omega0 : p - i.val < p)]
                have hV : b.val + p - i.val = b.val + (p - i.val) := by have := i.isLt; omega0
                rw [hV]
      _ = baseChangePure (φ := φ) (traceElem ext (iterateHom ext.sigma a.val nb.gen *
            iterateHom ext.sigma b.val nb.gen)) 1 := by
            congr 1; unfold traceElem
            exact sumFin_bijection bij (fun j => iterateHom ext.sigma j.val
              (iterateHom ext.sigma a.val nb.gen * iterateHom ext.sigma b.val nb.gen))
      _ = inr.toFun (φ.toFun (traceScalar ext (iterateHom ext.sigma a.val nb.gen *
            iterateHom ext.sigma b.val nb.gen))) := by
            rw [← scalar_traceScalar]
            change baseChangePure (φ := φ) (AlgElem.smul _ 1) 1 = baseChangePure (φ := φ) 1 _
            rw [baseChangePure_smul_mid, mul_one]
  -- 6. det(traceGram) * det(traceGramInv) = 1
  have hDetTInv : det nb.gram.matrix * det nb.gram.inv = 1 := by
    calc
      det nb.gram.matrix * det nb.gram.inv = det (matMul nb.gram.matrix nb.gram.inv) :=
        (det_mul _ _).symm
      _ = det (idMat p) := det_congr fun i j => by
            unfold matMul idMat; rw [finSum_eq_sumFin]; exact nb.gram.mul_inv i j
      _ = 1 := det_id p
  -- 7. Assemble explicit inverse uInv
  let detTInv : S := inr.toFun (φ.toFun (det nb.gram.inv))
  let otherProd : S := prodFin fun m : Fin p => if m = ⟨1, ext.pPrime.one_lt⟩ then 1 else R m
  let uInv : S := detTInv * det C * otherProd
  refine ⟨uInv, ?_⟩
  have hDetC2 : det C * det C = inr.toFun (φ.toFun (det nb.gram.matrix)) := by
    calc
      det C * det C = det (fun i j => C j i) * det C := by rw [hDetCT]
      _ = det (matMul (fun i j => C j i) C) := (det_mul _ _).symm
      _ = det (fun a b => inr.toFun (φ.toFun (nb.gram.matrix a b))) := det_congr hCTC
      _ = inr.toFun (φ.toFun (det nb.gram.matrix)) :=
            det_hom (fun c => inr.toFun (φ.toFun c))
              (by rw [φ.map_zero, inr.map_zero])
              (by rw [φ.map_one, inr.map_one])
              (fun a b => by rw [φ.map_add, inr.map_add])
              (fun a => by rw [φ.map_neg, inr.map_neg])
              (fun a b => by rw [φ.map_mul, inr.map_mul]) nb.gram.matrix
  have hSplit : det C = R ⟨1, ext.pPrime.one_lt⟩ * otherProd :=
    hDetC_eq_prod.trans (prodFin_split_at ⟨1, ext.pPrime.one_lt⟩ R)
  calc
    R ⟨1, ext.pPrime.one_lt⟩ * uInv
        = detTInv * (det C * (R ⟨1, ext.pPrime.one_lt⟩ * otherProd)) := by dsimp only [uInv]; ring1
    _ = detTInv * (det C * det C) := by rw [← hSplit]
    _ = inr.toFun (φ.toFun (det nb.gram.matrix * det nb.gram.inv)) := by
          rw [hDetC2]; dsimp only [detTInv]; rw [φ.map_mul, inr.map_mul]; ring1
    _ = 1 := by rw [hDetTInv, φ.map_one, inr.map_one]

/-- Constructive Kummer step isomorphism: for any prime-cyclic extension `E / F` with normal
basis `nb`, any `K`-algebra `B` with `φ : F → B` and a `p`-th root of unity `ζ ∈ B` satisfying
`∑_{j < p} ζ^j = 0`, computes an explicit radicand `r ∈ B` and a `K`-algebra isomorphism
`E ⊗_F B ≃_K B[U]/(U^p - r)` extending `baseChangeInr` to `radicalBaseIncl`. -/
def kummerStepIso (hK : CharZeroField K)
    {ext : CyclicPrimeExt (AlgElem F.toFinAlgebra) p}
    (nb : CyclicNormalBasis ext)
    {B : FinAlgebra K dB} (φ : AlgHom F.toFinAlgebra B)
    {ζ : AlgElem B} (hZeta : sumFin (fun j : Fin p => ζ ^ j.val) = 0) :
    Σ (r : AlgElem B),
      { iso : AlgIso (baseChangeAlg ext.E.toFinAlgebra φ)
          (radicalStepAlg B p (Nat.le_trans (Nat.le_succ 1) ext.pPrime.two_le) r) //
        ∀ b : AlgElem B,
          iso.toHom.toFun ((baseChangeInr ext.E.toFinAlgebra φ).toFun b) =
            (radicalBaseIncl B p (Nat.le_trans (Nat.le_succ 1) ext.pPrime.two_le) r).toFun b } := by
  have hp := ext.pPrime.pos
  have hp2 : 2 ≤ p := ext.pPrime.two_le
  have hp1 : 1 ≤ p := Nat.le_trans (Nat.le_succ 1) hp2
  have hpNe : (p : K) ≠ 0 := hK p hp
  have hPow1 : ζ ^ p = 1 := pow_eq_one_of_cyclotomic_sum hp hZeta
  let S := AlgElem (baseChangeAlg ext.E.toFinAlgebra φ)
  let inr := baseChangeInr ext.E.toFinAlgebra φ
  let σB := baseChangeMapLeft φ ext.sigma
  let u : S := resolvent ζ ⟨1, ext.pPrime.one_lt⟩ (baseChangePure (φ := φ) nb.gen 1)
  let uInvPair := resolventUnitInverse hK nb (φ := φ) hZeta
  let uInv : S := uInvPair.val
  have huInv : u * uInv = 1 := uInvPair.property
  let r : AlgElem B := extractBase nb (u ^ p)
  have huPow : u ^ p = inr.toFun r :=
    (baseChangeInr_extractBase_of_fixed nb (u ^ p) (sigma_resolvent_pow_p hZeta _ _)).symm
  -- Action of σB on u and uInv
  have hSigU : σB.toFun u = inr.toFun (ζ ^ (p - 1)) * u := by
    have h := sigma_resolvent hZeta ⟨1, ext.pPrime.one_lt⟩ (baseChangePure (φ := φ) nb.gen 1)
    rw [Remainder.mod_eq_of_lt (by omega0 : p - 1 < p)] at h
    exact h
  have hSigUInv : σB.toFun uInv = inr.toFun ζ * uInv := by
    have h1 : σB.toFun u * σB.toFun uInv = 1 := by rw [← σB.map_mul, huInv, σB.map_one]
    rw [hSigU] at h1
    have h2 := congrArg (fun v : S => (inr.toFun ζ * uInv) * v) h1
    rw [mul_one] at h2
    have hZetaP : inr.toFun ζ * inr.toFun (ζ ^ (p - 1)) = 1 := by
      rw [← inr.map_mul]
      have hE : ζ * ζ ^ (p - 1) = ζ ^ p := by
        have hSub : p - 1 + 1 = p := Nat.sub_add_cancel hp
        calc ζ * ζ ^ (p - 1) = ζ ^ (p - 1) * ζ := mul_comm _ _
        _ = ζ ^ (p - 1 + 1) := (pow_succ ζ (p - 1)).symm
        _ = ζ ^ p := by rw [hSub]
      rw [hE, hPow1, inr.map_one]
    have hSimp : (inr.toFun ζ * uInv) * (inr.toFun (ζ ^ (p - 1)) * u * σB.toFun uInv) = σB.toFun uInv := by
      calc
        (inr.toFun ζ * uInv) * (inr.toFun (ζ ^ (p - 1)) * u * σB.toFun uInv)
            = (inr.toFun ζ * inr.toFun (ζ ^ (p - 1))) * (u * uInv) * σB.toFun uInv := by ring1
        _ = σB.toFun uInv := by rw [hZetaP, huInv, one_mul, one_mul]
    rw [hSimp] at h2
    exact h2
  -- For every z and k, R_k(z) * uInv^k is σB-fixed
  have hQuotFixed : ∀ (z : S) (k : Fin p), σB.toFun (resolvent ζ k z * uInv ^ k.val) =
      resolvent ζ k z * uInv ^ k.val := by
    intro z k
    rw [σB.map_mul, sigma_resolvent hZeta k z, σB.map_pow, hSigUInv, comm_mul_pow, ← inr.map_pow]
    have hZ1 : inr.toFun (ζ ^ ((p - k.val) % p)) * inr.toFun (ζ ^ k.val) = 1 := by
      rw [← inr.map_mul, pow_mod_of_pow_eq_one hPow1, ← pow_add,
        Nat.sub_add_cancel (Nat.le_of_lt k.isLt), hPow1, inr.map_one]
    calc
      inr.toFun (ζ ^ ((p - k.val) % p)) * resolvent ζ k z * (inr.toFun (ζ ^ k.val) * uInv ^ k.val)
          = (inr.toFun (ζ ^ ((p - k.val) % p)) * inr.toFun (ζ ^ k.val)) *
              (resolvent ζ k z * uInv ^ k.val) := by ring1
      _ = resolvent ζ k z * uInv ^ k.val := by rw [hZ1, one_mul]
  let coeff (z : S) (k : Fin p) : AlgElem B :=
    AlgElem.smul ((p : K)⁻¹) (extractBase nb (resolvent ζ k z * uInv ^ k.val))
  have hExpand : ∀ z : S, sumFin (fun k : Fin p => inr.toFun (coeff z k) * u ^ k.val) = z := by
    intro z
    calc
      sumFin (fun k : Fin p => inr.toFun (coeff z k) * u ^ k.val)
          = AlgElem.smul ((p : K)⁻¹) (sumFin fun k : Fin p =>
              inr.toFun (extractBase nb (resolvent ζ k z * uInv ^ k.val)) * u ^ k.val) := by
            rw [AlgElem.smul_sumFin]
            apply sumFin_congr; intro k
            dsimp only [coeff]; rw [inr.map_smul, AlgElem.smul_mul_left]
      _ = AlgElem.smul ((p : K)⁻¹) (sumFin fun k : Fin p => resolvent ζ k z) := by
            congr 1; apply sumFin_congr; intro k
            rw [baseChangeInr_extractBase_of_fixed nb _ (hQuotFixed z k), mul_assoc,
              ← comm_mul_pow, mul_comm uInv u, huInv, one_pow, mul_one]
      _ = AlgElem.smul ((p : K)⁻¹) (AlgElem.smul (p : K) z) := by rw [sumFin_resolvent hZeta z]
      _ = z := by
            rw [AlgElem.smul_smul, mul_comm (p : K)⁻¹, ExplicitField.mul_inv_cancel _ hpNe,
              AlgElem.one_smul]
  -- Forward map from radicalStepAlg to baseChangeAlg
  let fromRad : AlgHom (radicalStepAlg B p hp1 r) (baseChangeAlg ext.E.toFinAlgebra φ) :=
    radicalStepLift hp2 inr u huPow
  have hFromRad_eq : ∀ w : AlgElem (radicalStepAlg B p hp1 r),
      fromRad.toFun w = sumFin fun m : Fin p => inr.toFun (radicalSlot w m) * u ^ m.val := by
    intro w
    conv_lhs => rw [radicalStep_eq_sumFin B p hp2 r w, fromRad.map_sumFin]
    apply sumFin_congr; intro m
    rw [fromRad.map_mul, fromRad.map_pow]
    have hB : fromRad.toFun ((radicalBaseIncl B p hp1 r).toFun (radicalSlot w m)) = inr.toFun (radicalSlot w m) :=
      radicalStepLift_baseIncl hp2 inr u huPow (radicalSlot w m)
    have hG : fromRad.toFun (radicalGen B p hp2 r) = u := radicalStepLift_gen hp2 inr u huPow
    rw [hB, hG]
  -- Compute resolvent on u^m
  have hIterU : ∀ (m j : Nat), iterateHom σB j (u ^ m) =
      inr.toFun (ζ ^ (((p - 1) * m * j) % p)) * u ^ m := by
    intro m j
    induction j with
    | zero => rw [Nat.mul_zero, Nat.zero_mod, pow_zero, inr.map_one, one_mul]; rfl
    | succ j ih =>
        rw [iterateHom_succ, ih, σB.map_mul, baseChangeMapLeft_inr, σB.map_pow, hSigU,
          comm_mul_pow, ← inr.map_pow, ← mul_assoc, ← inr.map_mul]
        congr 2
        rw [pow_mod_of_pow_eq_one hPow1, pow_mod_of_pow_eq_one hPow1, ← pow_mul, ← pow_add]
        congr 1
  have hResolventMonom : ∀ (k m : Fin p),
      resolvent ζ k (u ^ m.val) = if k = m then AlgElem.smul (p : K) (u ^ m.val) else 0 := by
    intro k m
    unfold resolvent
    let diff : Fin p := ⟨(k.val + (p - 1) * m.val) % p, Nat.mod_lt _ hp⟩
    calc
      sumFin (fun j : Fin p => inr.toFun (ζ ^ ((k.val * j.val) % p)) * iterateHom σB j.val (u ^ m.val))
          = inr.toFun (sumFin fun j : Fin p => ζ ^ ((diff.val * j.val) % p)) * u ^ m.val := by
            rw [inr.map_sumFin, ← sumFin_mul_right]
            apply sumFin_congr; intro j
            rw [hIterU m.val j.val, ← mul_assoc, ← inr.map_mul]
            congr 2
            rw [pow_mod_of_pow_eq_one hPow1, pow_mod_of_pow_eq_one hPow1, pow_mod_of_pow_eq_one hPow1,
              ← pow_add]
            have hD := Division.mod_add_div (k.val + (p - 1) * m.val) p
            have hE : k.val * j.val + (p - 1) * m.val * j.val =
                diff.val * j.val + p * (((k.val + (p - 1) * m.val) / p) * j.val) := by
              dsimp only [diff]
              calc
                k.val * j.val + (p - 1) * m.val * j.val = (k.val + (p - 1) * m.val) * j.val := by ring1
                _ = ((k.val + (p - 1) * m.val) % p + p * ((k.val + (p - 1) * m.val) / p)) * j.val := by
                    rw [hD]
                _ = _ := by ring1
            rw [hE, pow_add, pow_mul ζ p, hPow1, one_pow, mul_one]
      _ = if k = m then AlgElem.smul (p : K) (u ^ m.val) else 0 := by
            rw [fourier_orthogonality ext.pPrime hZeta diff]
            have hDiffEq : diff.val = 0 ↔ k = m := by
              dsimp only [diff]
              have hMod : (k.val + (p - 1) * m.val) % p = (k.val + p - m.val) % p := by
                cases hm0 : m.val with
                | zero =>
                    rw [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]
                    have hV : k.val + p = p * 1 + k.val := by ring1
                    rw [hV, Remainder.mul_add_mod]
                | succ m' =>
                    have hM1 : m' + 1 < p := hm0 ▸ m.isLt
                    have h1 : (p - 1) * (m' + 1) + (m' + 1) = p * (m' + 1) := by
                      calc (p - 1) * (m' + 1) + (m' + 1) = (p - 1 + 1) * (m' + 1) := by ring1
                      _ = p * (m' + 1) := by rw [Nat.sub_add_cancel hp]
                    have h2 : (p - 1) * (m' + 1) = p * m' + (p - (m' + 1)) := by
                      rw [Nat.mul_succ] at h1
                      have hLe : m' + 1 ≤ p := Nat.le_of_lt hM1
                      have h3 : p * m' + (p - (m' + 1)) + (m' + 1) = p * m' + p := by
                        rw [Nat.add_assoc, Nat.sub_add_cancel hLe]
                      exact Nat.add_right_cancel (h1.trans h3.symm)
                    have hC' : k.val + (p - 1) * (m' + 1) = p * m' + (k.val + p - (m' + 1)) := by
                      rw [h2]
                      have hLe : m' + 1 ≤ p := Nat.le_of_lt hM1
                      calc
                        k.val + (p * m' + (p - (m' + 1))) = p * m' + (k.val + (p - (m' + 1))) := by ring1
                        _ = p * m' + (k.val + p - (m' + 1)) := by rw [Nat.add_sub_assoc hLe]
                    rw [hC', Remainder.mul_add_mod]
              rw [hMod]
              constructor
              · intro h0
                by_cases hEq : k = m
                · exact hEq
                · exact False.elim (sub_add_mod_ne_zero m.isLt k.isLt (fun h => hEq (Fin.ext h.symm)) h0)
              · intro hEq; subst hEq
                have hV : k.val + p - k.val = p := by have := k.isLt; omega0
                rw [hV, Nat.mod_self]
            by_cases hkm : k = m
            · rw [ite_eq_left hkm, ite_eq_left (hDiffEq.mpr hkm),
                AlgElem.natCast_eq_scalar, inr.map_scalar, AlgElem.scalar_mul_eq_smul]
            · have hNe0 : diff.val ≠ 0 := fun h => hkm (hDiffEq.mp h)
              rw [ite_eq_right hkm, ite_eq_right hNe0, inr.map_zero, zero_mul]
  -- Left inverse: coeff (fromRad w) k = radicalSlot w k
  have hCoeffFromRad : ∀ (w : AlgElem (radicalStepAlg B p hp1 r)) (k : Fin p),
      coeff (fromRad.toFun w) k = radicalSlot w k := by
    intro w k
    dsimp only [coeff]
    rw [hFromRad_eq w, resolvent_sumFin]
    have hRes : sumFin (fun m : Fin p => resolvent ζ k (inr.toFun (radicalSlot w m) * u ^ m.val)) =
        AlgElem.smul (p : K) (inr.toFun (radicalSlot w k) * u ^ k.val) := by
      calc
        sumFin (fun m : Fin p => resolvent ζ k (inr.toFun (radicalSlot w m) * u ^ m.val))
            = sumFin (fun m : Fin p =>
                if m = k then AlgElem.smul (p : K) (inr.toFun (radicalSlot w k) * u ^ k.val) else 0) := by
              apply sumFin_congr; intro m
              rw [resolvent_smul_base, hResolventMonom k m]
              by_cases hmk : m = k
              · subst hmk; rw [ite_eq_left rfl, ite_eq_left rfl, AlgElem.smul_mul_right]
              · rw [ite_eq_right hmk, ite_eq_right (Ne.symm hmk), mul_zero]
        _ = AlgElem.smul (p : K) (inr.toFun (radicalSlot w k) * u ^ k.val) :=
              sumFin_ite_eq k _
    rw [hRes, AlgElem.smul_mul_left, mul_assoc, ← comm_mul_pow, huInv, one_pow, mul_one,
      extractBase_smul_K, extractBase_baseChangeInr, AlgElem.smul_smul, mul_comm (p : K)⁻¹,
      ExplicitField.mul_inv_cancel _ hpNe, AlgElem.one_smul]
  -- Define inverse map toRad : baseChangeAlg → radicalStepAlg
  let toRadFun (z : S) : AlgElem (radicalStepAlg B p hp1 r) :=
    ⟨unflattenVec fun k : Fin p => (coeff z k).val⟩
  have hFromTo : ∀ z : S, fromRad.toFun (toRadFun z) = z := by
    intro z
    rw [hFromRad_eq (toRadFun z)]
    have hSl : ∀ k : Fin p, radicalSlot (toRadFun z) k = coeff z k := fun k => by
      apply AlgElem.ext_val; unfold radicalSlot; dsimp only [toRadFun]
      exact rowSlice_unflattenVec _ k
    exact (sumFin_congr fun k => congrArg (· * u ^ k.val) (congrArg inr.toFun (hSl k))).trans
      (hExpand z)
  have hToFrom : ∀ w : AlgElem (radicalStepAlg B p hp1 r), toRadFun (fromRad.toFun w) = w := by
    intro w
    apply AlgElem.ext; intro idx
    rw [← pairIdx_fst_snd idx]
    change (unflattenVec fun k : Fin p => (coeff (fromRad.toFun w) k).val) (pairIdx (fstIdx idx) (sndIdx idx)) = _
    rw [unflattenVec_pairIdx, hCoeffFromRad w (fstIdx idx)]
    exact rowSlice_apply w.val (fstIdx idx) (sndIdx idx)
  have hFromInj : ∀ {w1 w2}, fromRad.toFun w1 = fromRad.toFun w2 → w1 = w2 := fun {w1 w2} h => by
    have h1 := congrArg toRadFun h
    rw [hToFrom, hToFrom] at h1; exact h1
  let toRad : AlgHom (baseChangeAlg ext.E.toFinAlgebra φ) (radicalStepAlg B p hp1 r) :=
    { toFun := toRadFun
      map_one := hFromInj (by rw [hFromTo, fromRad.map_one])
      map_add := fun x y => hFromInj (by rw [hFromTo, fromRad.map_add, hFromTo, hFromTo])
      map_mul := fun x y => hFromInj (by rw [hFromTo, fromRad.map_mul, hFromTo, hFromTo])
      map_smul := fun c x => hFromInj (by rw [hFromTo, fromRad.map_smul, hFromTo]) }
  let iso : AlgIso (baseChangeAlg ext.E.toFinAlgebra φ) (radicalStepAlg B p hp1 r) :=
    { toHom := toRad
      invHom := fromRad
      left_inv := hFromTo
      right_inv := hToFrom }
  refine ⟨r, ⟨iso, fun b => ?_⟩⟩
  apply hFromInj
  change fromRad.toFun (toRadFun (inr.toFun b)) =
    fromRad.toFun ((radicalBaseIncl B p hp1 r).toFun b)
  rw [hFromTo]
  exact (radicalStepLift_baseIncl hp2 inr u huPow b).symm

end KummerStep

end Purelib.Algebra.Galois

end
