module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Fin
public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Commutative-ring Laplace determinant and Newton-basis companion theorem

Develops first-column Laplace determinants over an arbitrary `[CommRing R]`
(matching `scalarDeterminant` over explicit fields), row/column shear
invariance, unit upper-triangular conjugation invariance, and the Newton-basis
companion-matrix determinant formula `det(Q(C_P)) = ∏ Q(r_j)`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_succ sumFin_congr sumFin_add sumFin_mul_left sumFin_mul_right sumFin_ite_eq)
open Purelib.Data.Fin (skipIndex)
open Purelib.Data.List.OfFn.Basic (ofFn_succ)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Minor (scalarFirstColumnMinor)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant scalarDeterminant_congr)

/-! ## Section 1: Ring matrices, Laplace determinant, and triangular matrices -/

/-- Finite product over `Fin n` in a commutative ring. -/
@[expose] def ringProdFin {R : Type*} [CommRing R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 1
  | _ + 1, f => f 0 * ringProdFin (fun i => f i.succ)

theorem ringProdFin_congr {R : Type*} [CommRing R] :
    {n : Nat} → (f g : Fin n → R) → (∀ i, f i = g i) → ringProdFin f = ringProdFin g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, hfg => by
      change f 0 * ringProdFin (fun i => f i.succ) = g 0 * ringProdFin (fun i => g i.succ)
      rw [hfg 0, ringProdFin_congr (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ)]

theorem ringProdFin_mul {R : Type*} [CommRing R] :
    {n : Nat} → (f g : Fin n → R) → ringProdFin (fun i => f i * g i) = ringProdFin f * ringProdFin g
  | 0, _, _ => (one_mul 1).symm
  | _ + 1, f, g => by
      change (f 0 * g 0) * ringProdFin (fun i => f i.succ * g i.succ) =
        (f 0 * ringProdFin fun i => f i.succ) * (g 0 * ringProdFin fun i => g i.succ)
      rw [ringProdFin_mul (fun i => f i.succ) (fun i => g i.succ)]; ring1

theorem sumFin_zero' {R : Type*} [CommRing R] :
    {n : Nat} → (f : Fin n → R) → (∀ i, f i = 0) → sumFin f = 0
  | 0, _, _ => rfl
  | _ + 1, f, hf => by
      rw [sumFin_succ, hf 0, sumFin_zero' (fun i => f i.succ) (fun i => hf i.succ), add_zero]

private theorem sumFin_swap {R : Type*} [CommRing R] :
    {m n : Nat} → (f : Fin m → Fin n → R) →
      sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j))
  | 0, n, _ => by
      change (0 : R) = sumFin (fun _ : Fin n => (0 : R))
      exact (sumFin_zero' _ fun _ => rfl).symm
  | _ + 1, n, f => by
      rw [sumFin_succ, sumFin_swap (fun i j => f i.succ j), ← sumFin_add]
      apply sumFin_congr; intro j
      rw [sumFin_succ]

/-- Matrix multiplication over an arbitrary `[CommRing R]`. -/
@[expose] def ringMatMul {R : Type*} [CommRing R] {n : Nat}
    (A B : Fin n → Fin n → R) : Fin n → Fin n → R :=
  fun i j => sumFin fun k : Fin n => A i k * B k j

/-- Identity matrix over `[CommRing R]`. -/
@[expose] def ringMatId {R : Type*} [CommRing R] {n : Nat} : Fin n → Fin n → R :=
  fun i j => if i = j then 1 else 0

/-- Matrix addition over `[CommRing R]`. -/
@[expose] def ringMatAdd {R : Type*} [CommRing R] {n : Nat}
    (A B : Fin n → Fin n → R) : Fin n → Fin n → R :=
  fun i j => A i j + B i j

/-- Scalar multiplication of a matrix over `[CommRing R]`. -/
@[expose] def ringMatSmul {R : Type*} [CommRing R] {n : Nat}
    (c : R) (A : Fin n → Fin n → R) : Fin n → Fin n → R :=
  fun i j => c * A i j

/-- Matrix power `A ^ k` over `[CommRing R]`. -/
@[expose] def ringMatPow {R : Type*} [CommRing R] {n : Nat}
    (A : Fin n → Fin n → R) : Nat → Fin n → Fin n → R
  | 0 => ringMatId
  | k + 1 => ringMatMul (ringMatPow A k) A

theorem ringMatMul_assoc {R : Type*} [CommRing R] {n : Nat}
    (A B C : Fin n → Fin n → R) (i j : Fin n) :
    ringMatMul (ringMatMul A B) C i j = ringMatMul A (ringMatMul B C) i j := by
  unfold ringMatMul
  have hL : sumFin (fun k : Fin n => sumFin (fun r : Fin n => A i r * B r k) * C k j) =
      sumFin (fun k : Fin n => sumFin (fun r : Fin n => A i r * B r k * C k j)) := by
    apply sumFin_congr; intro k; exact (sumFin_mul_right _ _).symm
  have hR : sumFin (fun r : Fin n => A i r * sumFin (fun k : Fin n => B r k * C k j)) =
      sumFin (fun r : Fin n => sumFin (fun k : Fin n => A i r * (B r k * C k j))) := by
    apply sumFin_congr; intro r; exact (sumFin_mul_left _ _).symm
  rw [hL, hR, sumFin_swap]
  apply sumFin_congr; intro r; apply sumFin_congr; intro k; ring1

theorem ringMatMul_id_left {R : Type*} [CommRing R] {n : Nat}
    (A : Fin n → Fin n → R) (i j : Fin n) :
    ringMatMul ringMatId A i j = A i j := by
  unfold ringMatMul ringMatId
  calc sumFin (fun k : Fin n => (if i = k then (1 : R) else 0) * A k j)
      = sumFin (fun k : Fin n => if k = i then A i j else 0) := by
        apply sumFin_congr; intro k
        by_cases hk : k = i
        · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
        · have hk' : i ≠ k := fun h => hk h.symm
          rw [ite_eq_right hk', ite_eq_right hk, zero_mul]
    _ = A i j := sumFin_ite_eq i (fun _ => A i j)

theorem ringMatMul_id_right {R : Type*} [CommRing R] {n : Nat}
    (A : Fin n → Fin n → R) (i j : Fin n) :
    ringMatMul A ringMatId i j = A i j := by
  unfold ringMatMul ringMatId
  calc sumFin (fun k : Fin n => A i k * (if k = j then (1 : R) else 0))
      = sumFin (fun k : Fin n => if k = j then A i j else 0) := by
        apply sumFin_congr; intro k
        by_cases hk : k = j
        · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
        · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
    _ = A i j := sumFin_ite_eq j (fun _ => A i j)

/-- First-column minor obtained by deleting row `removed` and column `0`. -/
@[expose] def ringFirstColMinor {R : Type*} {n : Nat}
    (M : Fin (n + 1) → Fin (n + 1) → R) (removed : Fin (n + 1)) : Fin n → Fin n → R :=
  fun i j => M (skipIndex removed i) j.succ

/-- First-column Laplace determinant over an arbitrary `[CommRing R]`. -/
@[expose] def ringDet {R : Type*} [CommRing R] : {n : Nat} → (Fin n → Fin n → R) → R
  | 0, _ => 1
  | _ + 1, M =>
      sumFin fun row : Fin (_ + 1) =>
        (-1 : R) ^ row.val * M row 0 * ringDet (ringFirstColMinor M row)

theorem ringDet_congr {R : Type*} [CommRing R] :
    {n : Nat} → (A B : Fin n → Fin n → R) → (∀ i j, A i j = B i j) → ringDet A = ringDet B
  | 0, _, _, _ => rfl
  | _ + 1, A, B, hAB => by
      change sumFin _ = sumFin _
      apply sumFin_congr; intro row
      rw [hAB row 0, ringDet_congr (ringFirstColMinor A row) (ringFirstColMinor B row)
        (fun i j => hAB (skipIndex row i) j.succ)]

/-- Any ring homomorphism preserves `ringDet`. -/
theorem ringDet_map {R S : Type*} [CommRing R] [CommRing S] (φ : R → S)
    (hZero : φ 0 = 0) (hOne : φ 1 = 1) (hAdd : ∀ a b, φ (a + b) = φ a + φ b)
    (hNeg : ∀ a, φ (-a) = -φ a) (hMul : ∀ a b, φ (a * b) = φ a * φ b) :
    {n : Nat} → (M : Fin n → Fin n → R) → φ (ringDet M) = ringDet (fun i j => φ (M i j))
  | 0, _ => hOne
  | _ + 1, M => by
      have hSum : ∀ {m : Nat} (f : Fin m → R), φ (sumFin f) = sumFin (fun i => φ (f i)) := by
        intro m f
        induction m with
        | zero => exact hZero
        | succ m ih => rw [sumFin_succ, sumFin_succ, hAdd, ih]
      have hPow : ∀ (k : Nat), φ ((-1 : R) ^ k) = (-1 : S) ^ k := by
        intro k
        induction k with
        | zero => rw [pow_zero, pow_zero, hOne]
        | succ k ih => rw [pow_succ, pow_succ, hMul, ih, hNeg, hOne]
      change φ (sumFin _) = sumFin _
      rw [hSum]
      apply sumFin_congr; intro row
      rw [hMul, hMul, hPow row.val,
        ringDet_map φ hZero hOne hAdd hNeg hMul (ringFirstColMinor M row)]
      rfl

/-- Over an explicit field `K`, `ringDet` agrees with `scalarDeterminant`. -/
theorem ringDet_eq_scalarDeterminant {K : Type*} [ExplicitField K] [DecidableEq K] :
    {n : Nat} → (M : Fin n → Fin n → K) →
      ringDet M = scalarDeterminant n (matrixOfFn M)
  | 0, _ => rfl
  | n + 1, M => by
      have hFold : ∀ {m : Nat} (f : Fin m → K) (acc : K),
          (List.ofFn f).foldl (fun a b => a + b) acc = acc + sumFin f := by
        intro m
        induction m with
        | zero => intro _ acc; change acc = acc + 0; rw [add_zero]
        | succ m ih =>
            intro f acc
            rw [ofFn_succ, sumFin_succ]
            change (List.ofFn fun i => f i.succ).foldl (fun a b => a + b) (acc + f 0) = _
            rw [ih _ (acc + f 0), add_assoc]
      change sumFin _ = (List.ofFn _).foldl (fun a b => a + b) 0
      rw [hFold, zero_add]
      apply sumFin_congr; intro row
      rw [ringDet_eq_scalarDeterminant (ringFirstColMinor M row)]
      have hEntry : M row 0 = matrixOfFn M row 0 := (matrixOfFn_apply M row 0).symm
      have hMin : scalarDeterminant n (matrixOfFn (ringFirstColMinor M row)) =
          scalarDeterminant n (scalarFirstColumnMinor (matrixOfFn M) row) := by
        apply scalarDeterminant_congr
        intro i j
        unfold scalarFirstColumnMinor
        rw [matrixOfFn_apply, matrixOfFn_apply, matrixOfFn_apply]
        rfl
      rw [hMin, hEntry]

/-- A lower-triangular matrix over `[CommRing R]` has determinant equal to its diagonal product. -/
theorem ringDet_lowerTriangular {R : Type*} [CommRing R] :
    {n : Nat} → (M : Fin n → Fin n → R) →
      (∀ i j : Fin n, i.val < j.val → M i j = 0) →
      ringDet M = ringProdFin (fun i => M i i)
  | 0, _, _ => rfl
  | n + 1, M, hLow => by
      -- For `row = 0`: minor is `n × n` lower-triangular; for `row = r.succ`, row `0` of `minor` is all zero!
      have hZeroMinor : ∀ r : Fin n, ringDet (ringFirstColMinor M r.succ) = 0 := by
        intro r
        -- Actually prove `ringDet_zeroFirstRow` by induction!
        have hZeroRow0 : ∀ {m : Nat} (A : Fin (m + 1) → Fin (m + 1) → R),
            (∀ j : Fin (m + 1), A 0 j = 0) → ringDet A = 0 := by
          intro m
          induction m with
          | zero =>
              intro A hA0
              change sumFin (fun row : Fin 1 => (-1 : R) ^ row.val * A row 0 * 1) = 0
              rw [sumFin_succ, hA0 0]; change (-1 : R) ^ 0 * 0 * 1 + 0 = 0; ring1
          | succ m ihm =>
              intro A hA0
              change sumFin _ = 0
              rw [sumFin_succ, hA0 0]
              have hHead : (-1 : R) ^ (0 : Fin (m + 2)).val * 0 * ringDet (ringFirstColMinor A 0) = 0 := by ring1
              rw [hHead, zero_add]
              apply sumFin_zero'; intro row
              have hM0 : ringDet (ringFirstColMinor A row.succ) = 0 := by
                apply ihm
                intro j
                unfold ringFirstColMinor
                have hSk : skipIndex row.succ 0 = 0 := by
                  unfold skipIndex
                  have hLt : (0 : Fin (m + 1)).val < row.succ.val := Nat.zero_lt_succ row.val
                  rw [ite_eq_left hLt]; rfl
                rw [hSk]; exact hA0 j.succ
              rw [hM0, mul_zero]
        cases n with
        | zero => exact Fin.elim0 r
        | succ n' =>
            apply hZeroRow0
            intro j
            unfold ringFirstColMinor
            have hSk : skipIndex r.succ 0 = 0 := by
              unfold skipIndex
              have hLt : (0 : Fin (n' + 1)).val < r.succ.val := Nat.zero_lt_succ r.val
              rw [ite_eq_left hLt]; rfl
            rw [hSk]
            exact hLow 0 j.succ (Nat.zero_lt_succ j.val)
      change sumFin _ = M 0 0 * ringProdFin (fun i => M i.succ i.succ)
      rw [sumFin_succ]
      have hTail0 : sumFin (fun r : Fin n =>
          (-1 : R) ^ r.succ.val * M r.succ 0 * ringDet (ringFirstColMinor M r.succ)) = 0 := by
        apply sumFin_zero'; intro r; rw [hZeroMinor r, mul_zero]
      rw [hTail0, add_zero]
      have hPow0 : (-1 : R) ^ (0 : Fin (n + 1)).val = 1 := pow_zero _
      rw [hPow0, one_mul]
      have hSub : ringDet (ringFirstColMinor M 0) = ringProdFin (fun i : Fin n => M i.succ i.succ) := by
        have hEq : ringDet (ringFirstColMinor M 0) = ringDet (fun i j : Fin n => M i.succ j.succ) := by
          apply ringDet_congr; intro i j
          unfold ringFirstColMinor skipIndex
          have hNot : ¬(i.val < (0 : Fin (n + 1)).val) := Nat.not_lt_zero i.val
          rw [ite_eq_right hNot]; rfl
        rw [hEq]
        exact ringDet_lowerTriangular (fun i j : Fin n => M i.succ j.succ)
          (fun i j hij => hLow i.succ j.succ (Nat.succ_lt_succ hij))
      rw [hSub]

/-! ## Section 2: Row and column shear invariance over `[CommRing R]` -/

/-- Replace row `target` of `M` by vector `v`. -/
private def setRow {R : Type*} {n : Nat} (M : Fin n → Fin n → R) (target : Fin n) (v : Fin n → R) :
    Fin n → Fin n → R :=
  fun i j => if i = target then v j else M i j

/-- Replace column `target` of `M` by vector `v`. -/
private def setCol {R : Type*} {n : Nat} (M : Fin n → Fin n → R) (target : Fin n) (v : Fin n → R) :
    Fin n → Fin n → R :=
  fun i j => if j = target then v i else M i j

private theorem skipIndex_injective {n : Nat} (removed : Fin (n + 1)) {i j : Fin n}
    (h : skipIndex removed i = skipIndex removed j) : i = j := by
  unfold skipIndex at h
  by_cases hi : i.val < removed.val
  · rw [ite_eq_left hi] at h
    by_cases hj : j.val < removed.val
    · rw [ite_eq_left hj] at h
      have hv := congrArg Fin.val h
      exact Fin.ext hv
    · rw [ite_eq_right hj] at h
      have hv := congrArg Fin.val h
      change i.val = j.val + 1 at hv; omega0
  · rw [ite_eq_right hi] at h
    by_cases hj : j.val < removed.val
    · rw [ite_eq_left hj] at h
      have hv := congrArg Fin.val h
      change i.val + 1 = j.val at hv; omega0
    · rw [ite_eq_right hj] at h
      have hv := congrArg Fin.val h
      change i.val + 1 = j.val + 1 at hv
      exact Fin.ext (Nat.succ.inj hv)

private theorem exists_skipIndex_of_ne {n : Nat} {a b : Fin (n + 1)} (hne : b ≠ a) :
    ∃ idx : Fin n, skipIndex a idx = b := by
  by_cases hlt : b.val < a.val
  · refine ⟨⟨b.val, by omega0⟩, ?_⟩
    unfold skipIndex; rw [ite_eq_left hlt]
  · have hgt : a.val < b.val := by
      have hneV : b.val ≠ a.val := fun h => hne (Fin.ext h)
      omega0
    refine ⟨⟨b.val - 1, by omega0⟩, ?_⟩
    unfold skipIndex
    have hNot : ¬(b.val - 1 < a.val) := by omega0
    rw [ite_eq_right hNot]
    apply Fin.ext; change b.val - 1 + 1 = b.val; omega0

private theorem ringDet_row_add {R : Type*} [CommRing R] :
    {n : Nat} → (M : Fin n → Fin n → R) → (target : Fin n) → (u v : Fin n → R) →
      ringDet (setRow M target fun j => u j + v j) =
        ringDet (setRow M target u) + ringDet (setRow M target v)
  | 0, _, target, _, _ => Fin.elim0 target
  | n + 1, M, target, u, v => by
      change sumFin _ = sumFin _ + sumFin _
      rw [← sumFin_add]
      apply sumFin_congr; intro row
      by_cases hEq : row = target
      · subst hEq
        have hMinEq1 : ringDet (ringFirstColMinor (setRow M row fun j => u j + v j) row) =
            ringDet (ringFirstColMinor M row) := by
          apply ringDet_congr; intro i j
          unfold ringFirstColMinor setRow
          rw [ite_eq_right (Purelib.Data.Fin.skipIndex_ne row i)]
        have hMinEq2 : ringDet (ringFirstColMinor (setRow M row u) row) =
            ringDet (ringFirstColMinor M row) := by
          apply ringDet_congr; intro i j
          unfold ringFirstColMinor setRow
          rw [ite_eq_right (Purelib.Data.Fin.skipIndex_ne row i)]
        have hMinEq3 : ringDet (ringFirstColMinor (setRow M row v) row) =
            ringDet (ringFirstColMinor M row) := by
          apply ringDet_congr; intro i j
          unfold ringFirstColMinor setRow
          rw [ite_eq_right (Purelib.Data.Fin.skipIndex_ne row i)]
        rw [hMinEq1, hMinEq2, hMinEq3]
        unfold setRow
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; ring1
      · obtain ⟨tIdx, htIdx⟩ := exists_skipIndex_of_ne (a := row) (b := target) (fun h => hEq h.symm)
        have hMinEq : ∀ w : Fin (n + 1) → R,
            ringDet (ringFirstColMinor (setRow M target w) row) =
              ringDet (setRow (ringFirstColMinor M row) tIdx fun j => w j.succ) := fun w => by
          apply ringDet_congr; intro i j
          unfold ringFirstColMinor setRow
          by_cases hi : i = tIdx
          · subst hi; rw [ite_eq_left rfl, htIdx, ite_eq_left rfl]
          · have hNe : skipIndex row i ≠ target := fun h => hi (skipIndex_injective row (h.trans htIdx.symm))
            rw [ite_eq_right hNe, ite_eq_right hi]
        rw [hMinEq (fun j => u j + v j), hMinEq u, hMinEq v,
          ringDet_row_add (ringFirstColMinor M row) tIdx (fun j => u j.succ) (fun j => v j.succ)]
        unfold setRow
        rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq]; ring1

private theorem ringDet_row_scale {R : Type*} [CommRing R] :
    {n : Nat} → (M : Fin n → Fin n → R) → (target : Fin n) → (c : R) → (u : Fin n → R) →
      ringDet (setRow M target fun j => c * u j) = c * ringDet (setRow M target u)
  | 0, _, target, _, _ => Fin.elim0 target
  | n + 1, M, target, c, u => by
      change sumFin _ = c * sumFin _
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro row
      by_cases hEq : row = target
      · subst hEq
        have hMinEq : ∀ w : Fin (n + 1) → R,
            ringDet (ringFirstColMinor (setRow M row w) row) = ringDet (ringFirstColMinor M row) := fun w => by
          apply ringDet_congr; intro i j
          unfold ringFirstColMinor setRow
          rw [ite_eq_right (Purelib.Data.Fin.skipIndex_ne row i)]
        rw [hMinEq (fun j => c * u j), hMinEq u]
        unfold setRow; rw [ite_eq_left rfl, ite_eq_left rfl]; ring1
      · obtain ⟨tIdx, htIdx⟩ := exists_skipIndex_of_ne (a := row) (b := target) (fun h => hEq h.symm)
        have hMinEq : ∀ w : Fin (n + 1) → R,
            ringDet (ringFirstColMinor (setRow M target w) row) =
              ringDet (setRow (ringFirstColMinor M row) tIdx fun j => w j.succ) := fun w => by
          apply ringDet_congr; intro i j
          unfold ringFirstColMinor setRow
          by_cases hi : i = tIdx
          · subst hi; rw [ite_eq_left rfl, htIdx, ite_eq_left rfl]
          · have hNe : skipIndex row i ≠ target := fun h => hi (skipIndex_injective row (h.trans htIdx.symm))
            rw [ite_eq_right hNe, ite_eq_right hi]
        rw [hMinEq (fun j => c * u j), hMinEq u,
          ringDet_row_scale (ringFirstColMinor M row) tIdx c (fun j => u j.succ)]
        unfold setRow; rw [ite_eq_right hEq, ite_eq_right hEq]; ring1

private theorem sumFin_cancel_adj {R : Type*} [CommRing R] :
    {m : Nat} → (f : Fin (m + 2) → R) → (k : Fin (m + 1)) →
      (f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + f k.succ = 0) →
      (∀ r : Fin (m + 2), r.val ≠ k.val → r.val ≠ k.val + 1 → f r = 0) →
      sumFin f = 0
  | 0, f, k, hCancel, _ => by
      have hk : k.val = 0 := by omega0
      rw [sumFin_succ, sumFin_succ]
      change f 0 + (f 1 + 0) = 0
      have h0 : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin 2) = 0 := Fin.ext hk
      have h1 : k.succ = 1 := Fin.ext (by change k.val + 1 = 1; omega0)
      rw [h0, h1] at hCancel
      rw [add_zero, hCancel]
  | m + 1, f, k, hCancel, hOther => by
      cases hk : k.val with
      | zero =>
          rw [sumFin_succ, sumFin_succ]
          have hRest : sumFin (fun r : Fin (m + 1) => f r.succ.succ) = 0 := by
            apply sumFin_zero'; intro r
            apply hOther r.succ.succ
            · change r.val + 2 ≠ k.val; omega0
            · change r.val + 2 ≠ k.val + 1; omega0
          rw [hRest, add_zero]
          have h0 : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 3)) = 0 := Fin.ext hk
          have h1 : k.succ = (0 : Fin (m + 2)).succ := Fin.ext (by change k.val + 1 = 1; omega0)
          rw [h0, h1] at hCancel
          exact hCancel
      | succ k' =>
          rw [sumFin_succ]
          have hF0 : f 0 = 0 := hOther 0 (by change 0 ≠ k.val; omega0) (by change 0 ≠ k.val + 1; omega0)
          rw [hF0, zero_add]
          apply sumFin_cancel_adj (fun r => f r.succ) ⟨k', by omega0⟩
          · have hA : (⟨k', Nat.lt_succ_of_lt (by omega0 : k' < m + 1)⟩ : Fin (m + 2)).succ =
                ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext (by change k' + 1 = k.val; omega0)
            have hB : (⟨k', by omega0⟩ : Fin (m + 1)).succ.succ = k.succ :=
              Fin.ext (by change k' + 1 + 1 = k.val + 1; omega0)
            rw [hA, hB]; exact hCancel
          · intro r hr1 hr2
            have hr1' : r.val ≠ k' := hr1
            have hr2' : r.val ≠ k' + 1 := hr2
            exact hOther r.succ (by change r.val + 1 ≠ k.val; omega0)
              (by change r.val + 1 ≠ k.val + 1; omega0)

private theorem ringDet_adjRows_zero {R : Type*} [CommRing R] :
    {n : Nat} → (M : Fin (n + 2) → Fin (n + 2) → R) → (k : Fin (n + 1)) →
      (∀ j : Fin (n + 2), M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ j = M k.succ j) →
      ringDet M = 0
  | 0, M, k, hEqRow => by
      change sumFin _ = 0
      apply sumFin_cancel_adj _ k
      · have hMinSame : ringDet (ringFirstColMinor M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
            ringDet (ringFirstColMinor M k.succ) := by
          apply ringDet_congr; intro i j
          unfold ringFirstColMinor skipIndex
          have hi0 : i.val = 0 := by omega0
          have hk0 : k.val = 0 := by omega0
          have hNot1 : ¬(i.val < (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin 2).val) := by
            change ¬(i.val < k.val); omega0
          have hLt : i.val < k.succ.val := by change i.val < k.val + 1; omega0
          rw [ite_eq_right hNot1, ite_eq_left hLt]
          have h1 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin 2) = k.succ :=
            Fin.ext (by change i.val + 1 = k.val + 1; omega0)
          have h2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin 2) = ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ :=
            Fin.ext (by change i.val = k.val; omega0)
          rw [h1, h2]; exact (hEqRow j.succ).symm
        rw [hMinSame, ← hEqRow 0]
        change (-1 : R) ^ k.val * M ⟨k.val, _⟩ 0 * _ + (-1 : R) ^ (k.val + 1) * M ⟨k.val, _⟩ 0 * _ = 0
        rw [pow_succ]; ring1
      · intro r hr1 hr2; exact False.elim (by omega0)
  | n' + 1, M, k, hEqRow => by
      change sumFin _ = 0
      apply sumFin_cancel_adj _ k
      · have hMinSame : ringDet (ringFirstColMinor M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
            ringDet (ringFirstColMinor M k.succ) := by
          apply ringDet_congr; intro i j
          unfold ringFirstColMinor skipIndex
          by_cases hi : i.val < k.val
          · have hi1 : i.val < (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n' + 3)).val := hi
            have hi2 : i.val < k.succ.val := Nat.lt_succ_of_lt hi
            rw [ite_eq_left hi1, ite_eq_left hi2]
          · by_cases hiEq : i.val = k.val
            · have hNot1 : ¬(i.val < (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n' + 3)).val) := hi
              have hLt : i.val < k.succ.val := by change i.val < k.val + 1; omega0
              rw [ite_eq_right hNot1, ite_eq_left hLt]
              have h1 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n' + 3)) = k.succ :=
                Fin.ext (by change i.val + 1 = k.val + 1; omega0)
              have h2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n' + 3)) =
                  ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext hiEq
              rw [h1, h2]; exact (hEqRow j.succ).symm
            · have hNot1 : ¬(i.val < (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n' + 3)).val) := hi
              have hNot : ¬(i.val < k.succ.val) := by change ¬(i.val < k.val + 1); omega0
              rw [ite_eq_right hNot1, ite_eq_right hNot]
        rw [hMinSame, ← hEqRow 0]
        change (-1 : R) ^ k.val * M ⟨k.val, _⟩ 0 * _ + (-1 : R) ^ (k.val + 1) * M ⟨k.val, _⟩ 0 * _ = 0
        rw [pow_succ]; ring1
      · intro r hr1 hr2
        have hSub : ringDet (ringFirstColMinor M r) = 0 := by
          by_cases hrl : r.val < k.val
          · apply ringDet_adjRows_zero _ ⟨k.val - 1, by omega0⟩
            intro j
            unfold ringFirstColMinor skipIndex
            have hN1 : ¬((⟨k.val - 1, by omega0⟩ : Fin (n' + 2)).val < r.val) := by
              change ¬(k.val - 1 < r.val); omega0
            have hN2 : ¬((⟨k.val - 1, by omega0⟩ : Fin (n' + 1)).succ.val < r.val) := by
              change ¬(k.val - 1 + 1 < r.val); omega0
            rw [ite_eq_right hN1, ite_eq_right hN2]
            have h1 : (⟨k.val - 1 + 1, by omega0⟩ : Fin (n' + 3)) = ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ :=
              Fin.ext (by change k.val - 1 + 1 = k.val; omega0)
            have h2 : (⟨k.val - 1 + 1 + 1, by omega0⟩ : Fin (n' + 3)) = k.succ :=
              Fin.ext (by change k.val - 1 + 1 + 1 = k.val + 1; omega0)
            change M ⟨k.val - 1 + 1, by omega0⟩ j.succ = M ⟨k.val - 1 + 1 + 1, by omega0⟩ j.succ
            rw [h1, h2]; exact hEqRow j.succ
          · have hrg : k.val + 1 < r.val := by omega0
            apply ringDet_adjRows_zero _ ⟨k.val, by omega0⟩
            intro j
            unfold ringFirstColMinor skipIndex
            have hL1 : (⟨k.val, by omega0⟩ : Fin (n' + 2)).val < r.val := by
              change k.val < r.val; omega0
            have hL2 : (⟨k.val, by omega0⟩ : Fin (n' + 1)).succ.val < r.val := hrg
            rw [ite_eq_left hL1, ite_eq_left hL2]
            exact hEqRow j.succ
        rw [hSub, mul_zero]

private theorem ringDet_adjRows_swap {R : Type*} [CommRing R] {n : Nat}
    (M : Fin (n + 2) → Fin (n + 2) → R) (k : Fin (n + 1)) :
    ringDet (fun i j =>
        if i.val = k.val then M k.succ j
        else if i.val = k.val + 1 then M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ j
        else M i j) = -ringDet M := by
  let a : Fin (n + 2) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  let b : Fin (n + 2) := k.succ
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; change k.val = k.val + 1 at this; omega0
  let sumV : Fin (n + 2) → R := fun j => M a j + M b j
  let M1 := setRow (setRow M a sumV) b sumV
  have hM1Zero : ringDet M1 = 0 := by
    apply ringDet_adjRows_zero M1 k
    intro j
    change setRow (setRow M a sumV) b sumV a j = setRow (setRow M a sumV) b sumV b j
    unfold setRow
    rw [ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl]
  have hExp : ringDet M1 = ringDet (setRow (setRow M a (M a)) b (M a)) +
      ringDet (setRow (setRow M a (M a)) b (M b)) +
      (ringDet (setRow (setRow M a (M b)) b (M a)) +
      ringDet (setRow (setRow M a (M b)) b (M b))) := by
    change ringDet (setRow (setRow M a sumV) b sumV) = _
    rw [ringDet_row_add _ b (M a) (M b)]
    have hSwapSet : ∀ w : Fin (n + 2) → R,
        ringDet (setRow (setRow M a sumV) b w) = ringDet (setRow (setRow M b w) a sumV) := fun w => by
      apply ringDet_congr; intro i j; unfold setRow
      by_cases hib : i = b
      · subst hib; rw [ite_eq_left rfl, ite_eq_right (fun h => hab h.symm), ite_eq_left rfl]
      · rw [ite_eq_right hib]
        by_cases hia : i = a
        · subst hia; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hia, ite_eq_right hia, ite_eq_right hib]
    rw [hSwapSet (M a), hSwapSet (M b), ringDet_row_add _ a (M a) (M b), ringDet_row_add _ a (M a) (M b)]
    have hBack : ∀ u v : Fin (n + 2) → R,
        ringDet (setRow (setRow M b v) a u) = ringDet (setRow (setRow M a u) b v) := fun u v => by
      apply ringDet_congr; intro i j; unfold setRow
      by_cases hib : i = b
      · subst hib; rw [ite_eq_right (fun h => hab h.symm), ite_eq_left rfl, ite_eq_left rfl]
      · by_cases hia : i = a
        · subst hia; rw [ite_eq_left rfl, ite_eq_right hib, ite_eq_left rfl]
        · rw [ite_eq_right hia, ite_eq_right hib, ite_eq_right hib, ite_eq_right hia]
    rw [hBack (M a) (M a), hBack (M b) (M a), hBack (M a) (M b), hBack (M b) (M b)]; ring1
  have hAA : ringDet (setRow (setRow M a (M a)) b (M a)) = 0 := by
    apply ringDet_adjRows_zero _ k; intro j
    unfold setRow; rw [ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl]
  have hBB : ringDet (setRow (setRow M a (M b)) b (M b)) = 0 := by
    apply ringDet_adjRows_zero _ k; intro j
    unfold setRow; rw [ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl]
  have hOrig : ringDet (setRow (setRow M a (M a)) b (M b)) = ringDet M := by
    apply ringDet_congr; intro i j; unfold setRow
    by_cases hib : i = b
    · subst hib; rw [ite_eq_left rfl]
    · rw [ite_eq_right hib]
      by_cases hia : i = a
      · subst hia; rw [ite_eq_left rfl]
      · rw [ite_eq_right hia]
  have hSw : ringDet (setRow (setRow M a (M b)) b (M a)) =
      ringDet (fun i j =>
        if i.val = k.val then M k.succ j
        else if i.val = k.val + 1 then M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ j
        else M i j) := by
    apply ringDet_congr; intro i j; unfold setRow
    by_cases h1 : i.val = k.val
    · have hia : i = a := Fin.ext h1
      have hib : i ≠ b := fun h => hab (hia.symm.trans h)
      rw [ite_eq_left h1, ite_eq_right hib, ite_eq_left hia]
    · rw [ite_eq_right h1]
      by_cases h2 : i.val = k.val + 1
      · have hib : i = b := Fin.ext h2
        rw [ite_eq_left h2, ite_eq_left hib]
      · have hia : i ≠ a := fun h => h1 (congrArg Fin.val h)
        have hib : i ≠ b := fun h => h2 (congrArg Fin.val h)
        rw [ite_eq_right h2, ite_eq_right hib, ite_eq_right hia]
  rw [hM1Zero, hAA, hBB, hOrig, hSw] at hExp
  calc _ = (0 + ringDet M + (ringDet (fun i j =>
            if i.val = k.val then M k.succ j
            else if i.val = k.val + 1 then M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ j
            else M i j) + 0)) - ringDet M := by ring1
    _ = 0 - ringDet M := by rw [← hExp]
    _ = -ringDet M := by ring1

private theorem ringDet_repeatedRows_zero_dist {R : Type*} [CommRing R] {n : Nat} :
    (d : Nat) → (M : Fin (n + 2) → Fin (n + 2) → R) → (a b : Fin (n + 2)) →
      b.val = a.val + d + 1 → (∀ j, M a j = M b j) → ringDet M = 0
  | 0, M, a, b, hDist, hEq => by
      have haLt : a.val < n + 1 := by omega0
      apply ringDet_adjRows_zero M ⟨a.val, haLt⟩
      intro j
      have h1 : (⟨a.val, Nat.lt_succ_of_lt haLt⟩ : Fin (n + 2)) = a := Fin.ext rfl
      have h2 : (⟨a.val, haLt⟩ : Fin (n + 1)).succ = b := Fin.ext (by change a.val + 1 = b.val; omega0)
      rw [h1, h2]; exact hEq j
  | d + 1, M, a, b, hDist, hEq => by
      have haLt : a.val < n + 1 := by omega0
      let k : Fin (n + 1) := ⟨a.val, haLt⟩
      let M' : Fin (n + 2) → Fin (n + 2) → R := fun i j =>
        if i.val = k.val then M k.succ j
        else if i.val = k.val + 1 then M ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ j
        else M i j
      have hSw := ringDet_adjRows_swap M k
      have hZero' : ringDet M' = 0 := by
        apply ringDet_repeatedRows_zero_dist d M' k.succ b (by change b.val = a.val + 1 + d + 1; omega0)
        intro j
        dsimp only [M']
        have hNe1 : k.succ.val ≠ k.val := by change a.val + 1 ≠ a.val; omega0
        have hEq1 : k.succ.val = k.val + 1 := rfl
        have hNe2 : b.val ≠ k.val := by change b.val ≠ a.val; omega0
        have hNe3 : b.val ≠ k.val + 1 := by change b.val ≠ a.val + 1; omega0
        rw [ite_eq_right hNe1, ite_eq_left hEq1, ite_eq_right hNe2, ite_eq_right hNe3]
        have haEq : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 2)) = a := Fin.ext rfl
        rw [haEq]; exact hEq j
      have hNeg0 : -ringDet M = 0 := hSw.symm.trans hZero'
      calc ringDet M = -(-ringDet M) := by ring1
        _ = -0 := by rw [hNeg0]
        _ = 0 := by ring1

private theorem ringDet_repeatedRows_zero {R : Type*} [CommRing R] {n : Nat}
    (M : Fin n → Fin n → R) {a b : Fin n} (hne : a ≠ b) (hEq : ∀ j, M a j = M b j) :
    ringDet M = 0 := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ m =>
      cases m with
      | zero =>
          exfalso; exact hne (Fin.ext (by omega0))
      | succ m' =>
          have hneV : a.val ≠ b.val := fun h => hne (Fin.ext h)
          by_cases hlt : a.val < b.val
          · exact ringDet_repeatedRows_zero_dist (b.val - a.val - 1) M a b (by omega0) hEq
          · exact ringDet_repeatedRows_zero_dist (a.val - b.val - 1) M b a (by omega0) (fun j => (hEq j).symm)

/-- Elementary shear matrix `I + c * E_{a, b}` (`a ≠ b`). -/
@[expose] def ringShear {R : Type*} [CommRing R] {n : Nat} (a b : Fin n) (c : R) : Fin n → Fin n → R :=
  fun i j => (if i = j then 1 else 0) + (if i = a ∧ j = b then c else 0)

/-- Left multiplication by an elementary shear (`a ≠ b`) preserves `ringDet`. -/
theorem ringDet_shear_mul {R : Type*} [CommRing R] {n : Nat}
    (M : Fin n → Fin n → R) {a b : Fin n} (hne : a ≠ b) (c : R) :
    ringDet (ringMatMul (ringShear a b c) M) = ringDet M := by
  have hEq : ringDet (ringMatMul (ringShear a b c) M) =
      ringDet (setRow M a fun j => M a j + c * M b j) := by
    apply ringDet_congr; intro i j
    unfold ringMatMul ringShear setRow
    calc sumFin (fun k : Fin n => ((if i = k then (1 : R) else 0) + (if i = a ∧ k = b then c else 0)) * M k j)
        = sumFin (fun k : Fin n => (if i = k then (1 : R) else 0) * M k j) +
            sumFin (fun k : Fin n => (if i = a ∧ k = b then c else 0) * M k j) := by
          rw [← sumFin_add]; apply sumFin_congr; intro k; ring1
      _ = M i j + (if i = a then c * M b j else 0) := by
          congr 1
          · calc sumFin (fun k : Fin n => (if i = k then (1 : R) else 0) * M k j)
                = sumFin (fun k : Fin n => if k = i then M i j else 0) := by
                  apply sumFin_congr; intro k
                  by_cases hk : k = i
                  · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
                  · rw [ite_eq_right (fun h => hk h.symm), ite_eq_right hk, zero_mul]
              _ = M i j := sumFin_ite_eq i (fun _ => M i j)
          · by_cases hia : i = a
            · subst hia
              rw [ite_eq_left rfl]
              calc sumFin (fun k : Fin n => (if i = i ∧ k = b then c else 0) * M k j)
                  = sumFin (fun k : Fin n => if k = b then c * M b j else 0) := by
                    apply sumFin_congr; intro k
                    by_cases hk : k = b
                    · subst hk; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
                    · rw [ite_eq_right (fun h => hk h.2), ite_eq_right hk, zero_mul]
                _ = c * M b j := sumFin_ite_eq b (fun _ => c * M b j)
            · rw [ite_eq_right hia]
              apply sumFin_zero'; intro k
              rw [ite_eq_right (fun h => hia h.1), zero_mul]
      _ = if i = a then M a j + c * M b j else M i j := by
          by_cases hia : i = a
          · subst hia; rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right hia, ite_eq_right hia, add_zero]
  rw [hEq, ringDet_row_add M a (M a) (fun j => c * M b j), ringDet_row_scale M a c (M b)]
  have hOrig : ringDet (setRow M a (M a)) = ringDet M := by
    apply ringDet_congr; intro i j; unfold setRow
    by_cases h : i = a
    · subst h; rw [ite_eq_left rfl]
    · rw [ite_eq_right h]
  have hRep : ringDet (setRow M a (M b)) = 0 := by
    apply ringDet_repeatedRows_zero _ hne
    intro j; unfold setRow; rw [ite_eq_left rfl, ite_eq_right (fun h => hne h.symm)]
  rw [hOrig, hRep, mul_zero, add_zero]

/-! Column operations for right multiplication by elementary shears. -/

private theorem ringDet_col_add {R : Type*} [CommRing R] :
    {n : Nat} → (M : Fin n → Fin n → R) → (target : Fin n) → (u v : Fin n → R) →
      ringDet (setCol M target fun i => u i + v i) =
        ringDet (setCol M target u) + ringDet (setCol M target v)
  | 0, _, target, _, _ => Fin.elim0 target
  | n + 1, M, target, u, v => by
      change sumFin _ = sumFin _ + sumFin _
      rw [← sumFin_add]
      apply sumFin_congr; intro row
      rcases target with ⟨tv, htv⟩
      cases tv with
      | zero =>
          have ht0 : (⟨0, htv⟩ : Fin (n + 1)) = 0 := rfl
          have hMin : ∀ w : Fin (n + 1) → R,
              ringDet (ringFirstColMinor (setCol M 0 w) row) = ringDet (ringFirstColMinor M row) := fun w => by
            apply ringDet_congr; intro i j
            unfold ringFirstColMinor setCol
            rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]
          rw [ht0, hMin (fun i => u i + v i), hMin u, hMin v]
          unfold setCol; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; ring1
      | succ tv' =>
          let t' : Fin n := ⟨tv', Nat.lt_of_succ_lt_succ htv⟩
          have htNe0 : (0 : Fin (n + 1)) ≠ ⟨tv' + 1, htv⟩ := fun h => Nat.noConfusion (congrArg Fin.val h)
          have hMin : ∀ w : Fin (n + 1) → R,
              ringDet (ringFirstColMinor (setCol M ⟨tv' + 1, htv⟩ w) row) =
                ringDet (setCol (ringFirstColMinor M row) t' fun i => w (skipIndex row i)) := fun w => by
            apply ringDet_congr; intro i j
            unfold ringFirstColMinor setCol
            by_cases hj : j = t'
            · subst hj
              have hEq : t'.succ = ⟨tv' + 1, htv⟩ := rfl
              rw [ite_eq_left hEq, ite_eq_left rfl]
            · have hNe : j.succ ≠ ⟨tv' + 1, htv⟩ := fun h => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
              rw [ite_eq_right hNe, ite_eq_right hj]
          rw [hMin (fun i => u i + v i), hMin u, hMin v,
            ringDet_col_add (ringFirstColMinor M row) t' (fun i => u (skipIndex row i))
              (fun i => v (skipIndex row i))]
          unfold setCol; rw [ite_eq_right htNe0, ite_eq_right htNe0, ite_eq_right htNe0]; ring1

private theorem ringDet_col_scale {R : Type*} [CommRing R] :
    {n : Nat} → (M : Fin n → Fin n → R) → (target : Fin n) → (c : R) → (u : Fin n → R) →
      ringDet (setCol M target fun i => c * u i) = c * ringDet (setCol M target u)
  | 0, _, target, _, _ => Fin.elim0 target
  | n + 1, M, target, c, u => by
      change sumFin _ = c * sumFin _
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro row
      rcases target with ⟨tv, htv⟩
      cases tv with
      | zero =>
          have ht0 : (⟨0, htv⟩ : Fin (n + 1)) = 0 := rfl
          have hMin : ∀ w : Fin (n + 1) → R,
              ringDet (ringFirstColMinor (setCol M 0 w) row) = ringDet (ringFirstColMinor M row) := fun w => by
            apply ringDet_congr; intro i j
            unfold ringFirstColMinor setCol
            rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]
          rw [ht0, hMin (fun i => c * u i), hMin u]
          unfold setCol; rw [ite_eq_left rfl, ite_eq_left rfl]; ring1
      | succ tv' =>
          let t' : Fin n := ⟨tv', Nat.lt_of_succ_lt_succ htv⟩
          have htNe0 : (0 : Fin (n + 1)) ≠ ⟨tv' + 1, htv⟩ := fun h => Nat.noConfusion (congrArg Fin.val h)
          have hMin : ∀ w : Fin (n + 1) → R,
              ringDet (ringFirstColMinor (setCol M ⟨tv' + 1, htv⟩ w) row) =
                ringDet (setCol (ringFirstColMinor M row) t' fun i => w (skipIndex row i)) := fun w => by
            apply ringDet_congr; intro i j
            unfold ringFirstColMinor setCol
            by_cases hj : j = t'
            · subst hj
              have hEq : t'.succ = ⟨tv' + 1, htv⟩ := rfl
              rw [ite_eq_left hEq, ite_eq_left rfl]
            · have hNe : j.succ ≠ ⟨tv' + 1, htv⟩ := fun h => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
              rw [ite_eq_right hNe, ite_eq_right hj]
          rw [hMin (fun i => c * u i), hMin u,
            ringDet_col_scale (ringFirstColMinor M row) t' c (fun i => u (skipIndex row i))]
          unfold setCol; rw [ite_eq_right htNe0, ite_eq_right htNe0]; ring1

private theorem sumFin_skew_pairs {R : Type*} [CommRing R] :
    {m : Nat} → (F : Fin (m + 1) → Fin m → R) →
      (∀ (i : Fin (m + 1)) (j : Fin m) (h : i.val ≤ j.val),
        F i j + F j.succ ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩ = 0) →
      sumFin (fun i : Fin (m + 1) => sumFin (fun j : Fin m => F i j)) = 0
  | 0, _, _ => by
      rw [sumFin_succ]; change (0 : R) + 0 = 0; rw [add_zero]
  | m + 1, F, hSkew => by
      rw [sumFin_succ]
      have hSplit : sumFin (fun i : Fin (m + 1) => sumFin (fun j : Fin (m + 1) => F i.succ j)) =
          sumFin (fun i : Fin (m + 1) => F i.succ 0) +
            sumFin (fun i : Fin (m + 1) => sumFin (fun j : Fin m => F i.succ j.succ)) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro i; rw [sumFin_succ]
      rw [hSplit, ← add_assoc, ← sumFin_add]
      have hFirst0 : sumFin (fun j : Fin (m + 1) => F 0 j + F j.succ 0) = 0 := by
        apply sumFin_zero'; intro j
        exact hSkew 0 j (Nat.zero_le _)
      have hRest0 : sumFin (fun i : Fin (m + 1) => sumFin (fun j : Fin m => F i.succ j.succ)) = 0 := by
        apply sumFin_skew_pairs (fun i j => F i.succ j.succ)
        intro i j hij
        have h := hSkew i.succ j.succ (Nat.succ_le_succ hij)
        exact h
      rw [hFirst0, hRest0, zero_add]

private theorem skipIndex_skipIndex_swap {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1))
    (hle : i.val ≤ j.val) (r : Fin n) :
    skipIndex i (skipIndex j r) = skipIndex j.succ (skipIndex ⟨i.val, Nat.lt_of_le_of_lt hle j.isLt⟩ r) := by
  apply Fin.ext
  unfold skipIndex
  by_cases h1 : r.val < i.val
  · have h2 : r.val < j.val := Nat.lt_of_lt_of_le h1 hle
    have h1' : r.val < (⟨i.val, Nat.lt_of_le_of_lt hle j.isLt⟩ : Fin (n + 1)).val := h1
    have h2' : (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (n + 1)).val < j.succ.val := Nat.lt_succ_of_lt h2
    have h1'' : (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (n + 1)).val < i.val := h1
    rw [ite_eq_left h2, ite_eq_left h1'', ite_eq_left h1', ite_eq_left h2']
  · have h1' : ¬(r.val < (⟨i.val, Nat.lt_of_le_of_lt hle j.isLt⟩ : Fin (n + 1)).val) := h1
    rw [ite_eq_right h1']
    by_cases h2 : r.val < j.val
    · have h1'' : ¬((⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (n + 1)).val < i.val) := h1
      have h2' : (⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ : Fin (n + 1)).val < j.succ.val := Nat.succ_lt_succ h2
      rw [ite_eq_left h2, ite_eq_right h1'', ite_eq_left h2']
    · have h1'' : ¬((⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ : Fin (n + 1)).val < i.val) := by
        change ¬(r.val + 1 < i.val); omega0
      have h2' : ¬((⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ : Fin (n + 1)).val < j.succ.val) := by
        change ¬(r.val + 1 < j.val + 1); omega0
      rw [ite_eq_right h2, ite_eq_right h1'', ite_eq_right h2']

private theorem ringDet_firstTwoCols_zero {R : Type*} [CommRing R] {n : Nat}
    (M : Fin (n + 2) → Fin (n + 2) → R) (hCol : ∀ i, M i 0 = M i (0 : Fin (n + 1)).succ) :
    ringDet M = 0 := by
  change sumFin (fun i : Fin (n + 2) =>
    (-1 : R) ^ i.val * M i 0 *
      sumFin (fun j : Fin (n + 1) =>
        (-1 : R) ^ j.val * M (skipIndex i j) (0 : Fin (n + 1)).succ *
          ringDet (ringFirstColMinor (ringFirstColMinor M i) j))) = 0
  have hPush : sumFin (fun i : Fin (n + 2) =>
      (-1 : R) ^ i.val * M i 0 *
        sumFin (fun j : Fin (n + 1) =>
          (-1 : R) ^ j.val * M (skipIndex i j) (0 : Fin (n + 1)).succ *
            ringDet (ringFirstColMinor (ringFirstColMinor M i) j))) =
      sumFin (fun i : Fin (n + 2) => sumFin (fun j : Fin (n + 1) =>
        (-1 : R) ^ i.val * M i 0 *
          ((-1 : R) ^ j.val * M (skipIndex i j) (0 : Fin (n + 1)).succ *
            ringDet (ringFirstColMinor (ringFirstColMinor M i) j)))) := by
    apply sumFin_congr; intro i; exact (sumFin_mul_left _ _).symm
  rw [hPush]
  apply sumFin_skew_pairs
  intro i j hij
  have hSk1 : skipIndex i j = j.succ := by
    unfold skipIndex; rw [ite_eq_right (by omega0 : ¬j.val < i.val)]; rfl
  have hSk2 : skipIndex j.succ ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩ = i := by
    unfold skipIndex
    rw [ite_eq_left (by change i.val < j.val + 1; omega0)]
  have hMinEq : ringDet (ringFirstColMinor (ringFirstColMinor M i) j) =
      ringDet (ringFirstColMinor (ringFirstColMinor M j.succ) ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩) := by
    apply ringDet_congr; intro r c
    unfold ringFirstColMinor
    rw [skipIndex_skipIndex_swap i j hij r]
  rw [hSk1, hSk2, hMinEq, ← hCol j.succ, ← hCol i]
  change (-1 : R) ^ i.val * M i 0 * ((-1 : R) ^ j.val * M j.succ 0 * _) +
    (-1 : R) ^ (j.val + 1) * M j.succ 0 * ((-1 : R) ^ i.val * M i 0 * _) = 0
  rw [pow_succ]; ring1

private theorem ringDet_adjCols_zero {R : Type*} [CommRing R] :
    {n : Nat} → (M : Fin (n + 2) → Fin (n + 2) → R) → (k : Fin (n + 1)) →
      (∀ i, M i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = M i k.succ) → ringDet M = 0
  | 0, M, k, hEqCol => by
      apply ringDet_firstTwoCols_zero M
      intro i
      have h1 : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin 2) = 0 := Fin.ext (by change k.val = 0; omega0)
      have h2 : k.succ = (0 : Fin 1).succ := Fin.ext (by change k.val + 1 = 1; omega0)
      rw [← h1, ← h2]; exact hEqCol i
  | n' + 1, M, k, hEqCol => by
      cases hk : k.val with
      | zero =>
          apply ringDet_firstTwoCols_zero M
          intro i
          have h1 : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n' + 3)) = 0 := Fin.ext hk
          have h2 : k.succ = (0 : Fin (n' + 2)).succ := Fin.ext (by change k.val + 1 = 1; omega0)
          rw [← h1, ← h2]; exact hEqCol i
      | succ k' =>
          change sumFin _ = 0
          apply sumFin_zero'; intro row
          have hMin0 : ringDet (ringFirstColMinor M row) = 0 := by
            apply ringDet_adjCols_zero (ringFirstColMinor M row) ⟨k', by omega0⟩
            intro i
            unfold ringFirstColMinor
            have h1 : (⟨k', Nat.lt_succ_of_lt (by omega0 : k' < n' + 1)⟩ : Fin (n' + 2)).succ =
                ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext (by change k' + 1 = k.val; omega0)
            have h2 : (⟨k', by omega0⟩ : Fin (n' + 1)).succ.succ = k.succ :=
              Fin.ext (by change k' + 1 + 1 = k.val + 1; omega0)
            rw [h1, h2]; exact hEqCol (skipIndex row i)
          rw [hMin0, mul_zero]

private theorem ringDet_adjCols_swap {R : Type*} [CommRing R] {n : Nat}
    (M : Fin (n + 2) → Fin (n + 2) → R) (k : Fin (n + 1)) :
    ringDet (fun i j =>
        if j.val = k.val then M i k.succ
        else if j.val = k.val + 1 then M i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
        else M i j) = -ringDet M := by
  let a : Fin (n + 2) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  let b : Fin (n + 2) := k.succ
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; change k.val = k.val + 1 at this; omega0
  let colA : Fin (n + 2) → R := fun i => M i a
  let colB : Fin (n + 2) → R := fun i => M i b
  let sumV : Fin (n + 2) → R := fun i => colA i + colB i
  let M1 := setCol (setCol M a sumV) b sumV
  have hM1Zero : ringDet M1 = 0 := by
    apply ringDet_adjCols_zero M1 k
    intro i; unfold M1 setCol; rw [ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl]
  have hExp : ringDet M1 = ringDet (setCol (setCol M a colA) b colA) +
      ringDet (setCol (setCol M a colA) b colB) +
      (ringDet (setCol (setCol M a colB) b colA) +
      ringDet (setCol (setCol M a colB) b colB)) := by
    change ringDet (setCol (setCol M a sumV) b sumV) = _
    rw [ringDet_col_add _ b colA colB]
    have hSwapSet : ∀ w : Fin (n + 2) → R,
        ringDet (setCol (setCol M a sumV) b w) = ringDet (setCol (setCol M b w) a sumV) := fun w => by
      apply ringDet_congr; intro i j; unfold setCol
      by_cases hjb : j = b
      · subst hjb; rw [ite_eq_left rfl, ite_eq_right (fun h => hab h.symm), ite_eq_left rfl]
      · rw [ite_eq_right hjb]
        by_cases hja : j = a
        · subst hja; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right hja, ite_eq_right hja, ite_eq_right hjb]
    rw [hSwapSet colA, hSwapSet colB, ringDet_col_add _ a colA colB, ringDet_col_add _ a colA colB]
    have hBack : ∀ u v : Fin (n + 2) → R,
        ringDet (setCol (setCol M b v) a u) = ringDet (setCol (setCol M a u) b v) := fun u v => by
      apply ringDet_congr; intro i j; unfold setCol
      by_cases hjb : j = b
      · subst hjb; rw [ite_eq_right (fun h => hab h.symm), ite_eq_left rfl, ite_eq_left rfl]
      · by_cases hja : j = a
        · subst hja; rw [ite_eq_left rfl, ite_eq_right hjb, ite_eq_left rfl]
        · rw [ite_eq_right hja, ite_eq_right hjb, ite_eq_right hjb, ite_eq_right hja]
    rw [hBack colA colA, hBack colB colA, hBack colA colB, hBack colB colB]; ring1
  have hAA : ringDet (setCol (setCol M a colA) b colA) = 0 := by
    apply ringDet_adjCols_zero _ k; intro i
    unfold setCol; rw [ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl]
  have hBB : ringDet (setCol (setCol M a colB) b colB) = 0 := by
    apply ringDet_adjCols_zero _ k; intro i
    unfold setCol; rw [ite_eq_right hab, ite_eq_left rfl, ite_eq_left rfl]
  have hOrig : ringDet (setCol (setCol M a colA) b colB) = ringDet M := by
    apply ringDet_congr; intro i j; unfold setCol colA colB
    by_cases hjb : j = b
    · subst hjb; rw [ite_eq_left rfl]
    · rw [ite_eq_right hjb]
      by_cases hja : j = a
      · subst hja; rw [ite_eq_left rfl]
      · rw [ite_eq_right hja]
  have hSw : ringDet (setCol (setCol M a colB) b colA) =
      ringDet (fun i j =>
        if j.val = k.val then M i k.succ
        else if j.val = k.val + 1 then M i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
        else M i j) := by
    apply ringDet_congr; intro i j; unfold setCol colA colB
    by_cases h1 : j.val = k.val
    · have hja : j = a := Fin.ext h1
      have hjb : j ≠ b := fun h => hab (hja.symm.trans h)
      rw [ite_eq_left h1, ite_eq_right hjb, ite_eq_left hja]
    · rw [ite_eq_right h1]
      by_cases h2 : j.val = k.val + 1
      · have hjb : j = b := Fin.ext h2
        rw [ite_eq_left h2, ite_eq_left hjb]
      · have hja : j ≠ a := fun h => h1 (congrArg Fin.val h)
        have hjb : j ≠ b := fun h => h2 (congrArg Fin.val h)
        rw [ite_eq_right h2, ite_eq_right hjb, ite_eq_right hja]
  rw [hM1Zero, hAA, hBB, hOrig, hSw] at hExp
  calc _ = (0 + ringDet M + (ringDet (fun i j =>
            if j.val = k.val then M i k.succ
            else if j.val = k.val + 1 then M i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
            else M i j) + 0)) - ringDet M := by ring1
    _ = 0 - ringDet M := by rw [← hExp]
    _ = -ringDet M := by ring1

private theorem ringDet_repeatedCols_zero_dist {R : Type*} [CommRing R] {n : Nat} :
    (d : Nat) → (M : Fin (n + 2) → Fin (n + 2) → R) → (a b : Fin (n + 2)) →
      b.val = a.val + d + 1 → (∀ i, M i a = M i b) → ringDet M = 0
  | 0, M, a, b, hDist, hEq => by
      have haLt : a.val < n + 1 := by omega0
      apply ringDet_adjCols_zero M ⟨a.val, haLt⟩
      intro i
      have h1 : (⟨a.val, Nat.lt_succ_of_lt haLt⟩ : Fin (n + 2)) = a := Fin.ext rfl
      have h2 : (⟨a.val, haLt⟩ : Fin (n + 1)).succ = b := Fin.ext (by change a.val + 1 = b.val; omega0)
      rw [h1, h2]; exact hEq i
  | d + 1, M, a, b, hDist, hEq => by
      have haLt : a.val < n + 1 := by omega0
      let k : Fin (n + 1) := ⟨a.val, haLt⟩
      let M' : Fin (n + 2) → Fin (n + 2) → R := fun i j =>
        if j.val = k.val then M i k.succ
        else if j.val = k.val + 1 then M i ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
        else M i j
      have hSw := ringDet_adjCols_swap M k
      have hZero' : ringDet M' = 0 := by
        apply ringDet_repeatedCols_zero_dist d M' k.succ b (by change b.val = a.val + 1 + d + 1; omega0)
        intro i
        dsimp only [M']
        have hNe1 : k.succ.val ≠ k.val := by change a.val + 1 ≠ a.val; omega0
        have hEq1 : k.succ.val = k.val + 1 := rfl
        have hNe2 : b.val ≠ k.val := by change b.val ≠ a.val; omega0
        have hNe3 : b.val ≠ k.val + 1 := by change b.val ≠ a.val + 1; omega0
        rw [ite_eq_right hNe1, ite_eq_left hEq1, ite_eq_right hNe2, ite_eq_right hNe3]
        have haEq : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 2)) = a := Fin.ext rfl
        rw [haEq]; exact hEq i
      have hNeg0 : -ringDet M = 0 := hSw.symm.trans hZero'
      calc ringDet M = -(-ringDet M) := by ring1
        _ = -0 := by rw [hNeg0]
        _ = 0 := by ring1

private theorem ringDet_repeatedCols_zero {R : Type*} [CommRing R] {n : Nat}
    (M : Fin n → Fin n → R) {a b : Fin n} (hne : a ≠ b) (hEq : ∀ i, M i a = M i b) :
    ringDet M = 0 := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ m =>
      cases m with
      | zero => exfalso; exact hne (Fin.ext (by omega0))
      | succ m' =>
          have hneV : a.val ≠ b.val := fun h => hne (Fin.ext h)
          by_cases hlt : a.val < b.val
          · exact ringDet_repeatedCols_zero_dist (b.val - a.val - 1) M a b (by omega0) hEq
          · exact ringDet_repeatedCols_zero_dist (a.val - b.val - 1) M b a (by omega0) (fun i => (hEq i).symm)

/-- Right multiplication by an elementary shear (`a ≠ b`) preserves `ringDet`. -/
theorem ringDet_mul_shear {R : Type*} [CommRing R] {n : Nat}
    (M : Fin n → Fin n → R) {a b : Fin n} (hne : a ≠ b) (c : R) :
    ringDet (ringMatMul M (ringShear a b c)) = ringDet M := by
  have hEq : ringDet (ringMatMul M (ringShear a b c)) =
      ringDet (setCol M b fun i => M i b + c * M i a) := by
    apply ringDet_congr; intro i j
    unfold ringMatMul ringShear setCol
    calc sumFin (fun k : Fin n => M i k * ((if k = j then (1 : R) else 0) + (if k = a ∧ j = b then c else 0)))
        = sumFin (fun k : Fin n => M i k * (if k = j then (1 : R) else 0)) +
            sumFin (fun k : Fin n => M i k * (if k = a ∧ j = b then c else 0)) := by
          rw [← sumFin_add]; apply sumFin_congr; intro k; ring1
      _ = M i j + (if j = b then c * M i a else 0) := by
          congr 1
          · calc sumFin (fun k : Fin n => M i k * (if k = j then (1 : R) else 0))
                = sumFin (fun k : Fin n => if k = j then M i j else 0) := by
                  apply sumFin_congr; intro k
                  by_cases hk : k = j
                  · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
                  · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
              _ = M i j := sumFin_ite_eq j (fun _ => M i j)
          · by_cases hjb : j = b
            · subst hjb
              rw [ite_eq_left rfl]
              calc sumFin (fun k : Fin n => M i k * (if k = a ∧ j = j then c else 0))
                  = sumFin (fun k : Fin n => if k = a then c * M i a else 0) := by
                    apply sumFin_congr; intro k
                    by_cases hk : k = a
                    · subst hk; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, mul_comm]
                    · rw [ite_eq_right (fun h => hk h.1), ite_eq_right hk, mul_zero]
                _ = c * M i a := sumFin_ite_eq a (fun _ => c * M i a)
            · rw [ite_eq_right hjb]
              apply sumFin_zero'; intro k
              rw [ite_eq_right (fun h => hjb h.2), mul_zero]
      _ = if j = b then M i b + c * M i a else M i j := by
          by_cases hjb : j = b
          · subst hjb; rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right hjb, ite_eq_right hjb, add_zero]
  rw [hEq, ringDet_col_add M b (fun i => M i b) (fun i => c * M i a),
    ringDet_col_scale M b c (fun i => M i a)]
  have hOrig : ringDet (setCol M b (fun i => M i b)) = ringDet M := by
    apply ringDet_congr; intro i j; unfold setCol
    by_cases h : j = b
    · subst h; rw [ite_eq_left rfl]
    · rw [ite_eq_right h]
  have hRep : ringDet (setCol M b (fun i => M i a)) = 0 := by
    apply ringDet_repeatedCols_zero _ hne
    intro i; unfold setCol; rw [ite_eq_right hne, ite_eq_left rfl]
  rw [hOrig, hRep, mul_zero, add_zero]

/-! ## Section 3: Unit upper-triangular conjugation invariance -/

/-- Product of a list of elementary shear matrices `(a, b, c)` with `a ≠ b`. -/
private def prodShears {R : Type*} [CommRing R] {n : Nat} :
    List { s : Fin n × Fin n × R // s.1 ≠ s.2.1 } → Fin n → Fin n → R
  | [] => ringMatId
  | ⟨(a, b, c), _⟩ :: rest => ringMatMul (ringShear a b c) (prodShears rest)

private theorem ringDet_mul_prodShears {R : Type*} [CommRing R] {n : Nat}
    (M : Fin n → Fin n → R) (ss : List { s : Fin n × Fin n × R // s.1 ≠ s.2.1 }) :
    ringDet (ringMatMul M (prodShears ss)) = ringDet M := by
  induction ss generalizing M with
  | nil =>
      apply ringDet_congr; intro i j; exact ringMatMul_id_right M i j
  | cons s rest ih =>
      rcases s with ⟨⟨a, b, c⟩, hne⟩
      have hAssoc : ringDet (ringMatMul M (ringMatMul (ringShear a b c) (prodShears rest))) =
          ringDet (ringMatMul (ringMatMul M (ringShear a b c)) (prodShears rest)) := by
        apply ringDet_congr; intro i j; exact (ringMatMul_assoc M _ _ i j).symm
      change ringDet (ringMatMul M (ringMatMul (ringShear a b c) (prodShears rest))) = ringDet M
      rw [hAssoc, ih (ringMatMul M (ringShear a b c)), ringDet_mul_shear M hne c]

private theorem ringDet_prodShears_mul {R : Type*} [CommRing R] {n : Nat}
    (ss : List { s : Fin n × Fin n × R // s.1 ≠ s.2.1 }) (M : Fin n → Fin n → R) :
    ringDet (ringMatMul (prodShears ss) M) = ringDet M := by
  induction ss generalizing M with
  | nil =>
      apply ringDet_congr; intro i j; exact ringMatMul_id_left M i j
  | cons s rest ih =>
      rcases s with ⟨⟨a, b, c⟩, hne⟩
      have hAssoc : ringDet (ringMatMul (ringMatMul (ringShear a b c) (prodShears rest)) M) =
          ringDet (ringMatMul (ringShear a b c) (ringMatMul (prodShears rest) M)) := by
        apply ringDet_congr; intro i j; exact ringMatMul_assoc _ _ M i j
      change ringDet (ringMatMul (ringMatMul (ringShear a b c) (prodShears rest)) M) = ringDet M
      rw [hAssoc, ringDet_shear_mul _ hne c, ih M]

private theorem prodShears_append {R : Type*} [CommRing R] {n : Nat}
    (s1 s2 : List { s : Fin n × Fin n × R // s.1 ≠ s.2.1 }) (i j : Fin n) :
    prodShears (s1 ++ s2) i j = ringMatMul (prodShears s1) (prodShears s2) i j := by
  induction s1 generalizing i j with
  | nil => exact (ringMatMul_id_left (prodShears s2) i j).symm
  | cons s rest ih =>
      rcases s with ⟨⟨a, b, c⟩, hne⟩
      change ringMatMul (ringShear a b c) (prodShears (rest ++ s2)) i j =
        ringMatMul (ringMatMul (ringShear a b c) (prodShears rest)) (prodShears s2) i j
      rw [ringMatMul_assoc]
      unfold ringMatMul
      apply sumFin_congr; intro k; rw [ih k j]; rfl

private def topRowShears {R : Type*} [CommRing R] {n : Nat} (U : Fin (n + 1) → Fin (n + 1) → R) :
    (m : Nat) → m ≤ n → List { s : Fin (n + 1) × Fin (n + 1) × R // s.1 ≠ s.2.1 }
  | 0, _ => []
  | m + 1, hm =>
      let b : Fin (n + 1) := ⟨m + 1, Nat.succ_lt_succ hm⟩
      ⟨(0, b, U 0 b), fun h => Nat.noConfusion (congrArg Fin.val h)⟩ ::
        topRowShears U m (Nat.le_of_succ_le hm)

private theorem unitUpper_eq_prodShears {R : Type*} [CommRing R] :
    {n : Nat} → (U : Fin n → Fin n → R) →
      (∀ i j : Fin n, j.val < i.val → U i j = 0) →
      (∀ i : Fin n, U i i = 1) →
      ∃ ss : List { s : Fin n × Fin n × R // s.1 ≠ s.2.1 }, ∀ i j, prodShears ss i j = U i j
  | 0, _, _, _ => ⟨[], fun i => Fin.elim0 i⟩
  | n + 1, U, hUp, hDiag => by
      -- Factor `U = [[1, 0], [0, U']] * [[1, r], [0, I]]`!
      let U' : Fin n → Fin n → R := fun i j => U i.succ j.succ
      obtain ⟨ss', hss'⟩ := unitUpper_eq_prodShears U'
        (fun i j hij => hUp i.succ j.succ (Nat.succ_lt_succ hij))
        (fun i => hDiag i.succ)
      let liftS : { s : Fin n × Fin n × R // s.1 ≠ s.2.1 } →
          { s : Fin (n + 1) × Fin (n + 1) × R // s.1 ≠ s.2.1 } :=
        fun ⟨(a, b, c), hne⟩ => ⟨(a.succ, b.succ, c), fun h => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))⟩
      let ssBot := ss'.map liftS
      have hBot : ∀ (i j : Fin (n + 1)),
          prodShears ssBot i j =
            match i.val, j.val with
            | 0, 0 => 1
            | 0, _ + 1 => 0
            | _ + 1, 0 => 0
            | i' + 1, j' + 1 =>
                if hi : i' < n then if hj : j' < n then U' ⟨i', hi⟩ ⟨j', hj⟩ else 0 else 0 := by
        -- Prove by induction on `ss'` for arbitrary list!
        have hGen : ∀ (l : List { s : Fin n × Fin n × R // s.1 ≠ s.2.1 }) (i j : Fin (n + 1)),
            prodShears (l.map liftS) i j =
              match i, j with
              | ⟨0, _⟩, ⟨0, _⟩ => 1
              | ⟨0, _⟩, ⟨_ + 1, _⟩ => 0
              | ⟨_ + 1, _⟩, ⟨0, _⟩ => 0
              | ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩ =>
                  prodShears l ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ := by
          intro l
          induction l with
          | nil =>
              intro i j
              rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
              cases iv with
              | zero =>
                  cases jv with
                  | zero =>
                      change ringMatId (⟨0, hiv⟩ : Fin (n + 1)) ⟨0, hjv⟩ = 1
                      unfold ringMatId; rw [ite_eq_left rfl]
                  | succ jv' =>
                      change ringMatId (⟨0, hiv⟩ : Fin (n + 1)) ⟨jv' + 1, hjv⟩ = 0
                      unfold ringMatId
                      rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]
              | succ iv' =>
                  cases jv with
                  | zero =>
                      change ringMatId (⟨iv' + 1, hiv⟩ : Fin (n + 1)) ⟨0, hjv⟩ = 0
                      unfold ringMatId
                      rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h))]
                  | succ jv' =>
                      change ringMatId (⟨iv' + 1, hiv⟩ : Fin (n + 1)) ⟨jv' + 1, hjv⟩ =
                        ringMatId (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin n) ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩
                      unfold ringMatId
                      by_cases h : iv' = jv'
                      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
                      · rw [ite_eq_right (fun he => h (Nat.succ.inj (congrArg Fin.val he))),
                          ite_eq_right (fun he => h (congrArg Fin.val he))]
          | cons s rest ih =>
              rcases s with ⟨⟨a, b, c⟩, hne⟩
              intro i j
              change ringMatMul (ringShear a.succ b.succ c) (prodShears (rest.map liftS)) i j = _
              unfold ringMatMul
              rw [sumFin_succ]
              rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
              cases iv with
              | zero =>
                  cases jv with
                  | zero =>
                      have h00 : ringShear a.succ b.succ c ⟨0, hiv⟩ 0 = 1 := by
                        have hEq0 : (⟨0, hiv⟩ : Fin (n + 1)) = 0 := rfl
                        unfold ringShear; rw [hEq0, ite_eq_left rfl,
                          ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h.1)), add_zero]
                      have hR0 : prodShears (rest.map liftS) 0 ⟨0, hjv⟩ = 1 := ih 0 0
                      have hT : sumFin (fun k : Fin n =>
                          ringShear a.succ b.succ c ⟨0, hiv⟩ k.succ *
                            prodShears (rest.map liftS) k.succ ⟨0, hjv⟩) = 0 := by
                        apply sumFin_zero'; intro k
                        have hP0 : prodShears (rest.map liftS) k.succ ⟨0, hjv⟩ = 0 := ih k.succ 0
                        rw [hP0, mul_zero]
                      rw [h00, hR0, hT, mul_one, add_zero]
                  | succ jv' =>
                      have hR0 : prodShears (rest.map liftS) 0 ⟨jv' + 1, hjv⟩ = 0 := ih 0 ⟨jv' + 1, hjv⟩
                      have hT : sumFin (fun k : Fin n =>
                          ringShear a.succ b.succ c ⟨0, hiv⟩ k.succ *
                            prodShears (rest.map liftS) k.succ ⟨jv' + 1, hjv⟩) = 0 := by
                        apply sumFin_zero'; intro k
                        have hS0 : ringShear a.succ b.succ c ⟨0, hiv⟩ k.succ = 0 := by
                          unfold ringShear
                          rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h)),
                            ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h.1)), add_zero]
                        rw [hS0, zero_mul]
                      rw [hR0, mul_zero, hT, add_zero]
              | succ iv' =>
                  cases jv with
                  | zero =>
                      have hS0 : ringShear a.succ b.succ c ⟨iv' + 1, hiv⟩ 0 = 0 := by
                        unfold ringShear
                        rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h)),
                          ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h.2)), add_zero]
                      have hT : sumFin (fun k : Fin n =>
                          ringShear a.succ b.succ c ⟨iv' + 1, hiv⟩ k.succ *
                            prodShears (rest.map liftS) k.succ ⟨0, hjv⟩) = 0 := by
                        apply sumFin_zero'; intro k
                        have hP0 : prodShears (rest.map liftS) k.succ ⟨0, hjv⟩ = 0 := ih k.succ 0
                        rw [hP0, mul_zero]
                      rw [hS0, zero_mul, hT, add_zero]
                  | succ jv' =>
                      have hS0 : ringShear a.succ b.succ c ⟨iv' + 1, hiv⟩ 0 = 0 := by
                        unfold ringShear
                        rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h)),
                          ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h.2)), add_zero]
                      rw [hS0, zero_mul, zero_add]
                      change sumFin _ = sumFin _
                      apply sumFin_congr; intro k
                      have hRec := ih k.succ ⟨jv' + 1, hjv⟩
                      rw [hRec]
                      congr 1
                      unfold ringShear
                      have hI1 : ((⟨iv' + 1, hiv⟩ : Fin (n + 1)) = k.succ) ↔
                          (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin n) = k :=
                        ⟨fun h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)),
                         fun h => Fin.ext (congrArg (· + 1) (congrArg Fin.val h))⟩
                      have hI2 : ((⟨iv' + 1, hiv⟩ : Fin (n + 1)) = a.succ ∧ k.succ = b.succ) ↔
                          ((⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin n) = a ∧ k = b) :=
                        ⟨fun h => ⟨Fin.ext (Nat.succ.inj (congrArg Fin.val h.1)),
                                   Fin.ext (Nat.succ.inj (congrArg Fin.val h.2))⟩,
                         fun h => ⟨Fin.ext (congrArg (· + 1) (congrArg Fin.val h.1)),
                                   Fin.ext (congrArg (· + 1) (congrArg Fin.val h.2))⟩⟩
                      congr 1
                      · by_cases hk : (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin n) = k
                        · rw [ite_eq_left (hI1.mpr hk), ite_eq_left hk]
                        · rw [ite_eq_right (fun h => hk (hI1.mp h)), ite_eq_right hk]
                      · by_cases hab : (⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ : Fin n) = a ∧ k = b
                        · rw [ite_eq_left (hI2.mpr hab), ite_eq_left hab]
                        · rw [ite_eq_right (fun h => hab (hI2.mp h)), ite_eq_right hab]
        intro i j
        have h := hGen ss' i j
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        cases iv with
        | zero => cases jv <;> exact h
        | succ iv' =>
            cases jv with
            | zero => exact h
            | succ jv' =>
                dsimp only []
                rw [dite_eq_left (Nat.lt_of_succ_lt_succ hiv), dite_eq_left (Nat.lt_of_succ_lt_succ hjv)]
                exact h.trans (hss' ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩)
      -- Build top-row shear product `∏_{k < n} (I + U_{0, k+1} E_{0, k+1})`!
      have hTop : ∀ (m : Nat) (hm : m ≤ n) (i j : Fin (n + 1)),
          prodShears (topRowShears U m hm) i j =
            if i = j then 1 else if i.val = 0 ∧ j.val ≤ m then U 0 j else 0 := by
        intro m
        induction m with
        | zero =>
            intro _ i j
            unfold topRowShears prodShears ringMatId
            by_cases hij : i = j
            · rw [ite_eq_left hij, ite_eq_left hij]
            · rw [ite_eq_right hij, ite_eq_right hij]
              have hNot : ¬(i.val = 0 ∧ j.val ≤ 0) := fun h =>
                hij (Fin.ext (by omega0))
              rw [ite_eq_right hNot]
        | succ m ih =>
            intro hm i j
            unfold topRowShears prodShears
            let b : Fin (n + 1) := ⟨m + 1, Nat.succ_lt_succ hm⟩
            change ringMatMul (ringShear 0 b (U 0 b))
                (prodShears (topRowShears U m (Nat.le_of_succ_le hm))) i j = _
            unfold ringMatMul
            have hT := ih (Nat.le_of_succ_le hm)
            calc sumFin (fun k : Fin (n + 1) =>
                  ((if i = k then (1 : R) else 0) + (if i = 0 ∧ k = b then U 0 b else 0)) *
                    prodShears (topRowShears U m (Nat.le_of_succ_le hm)) k j)
                = sumFin (fun k : Fin (n + 1) =>
                    (if i = k then (1 : R) else 0) * prodShears (topRowShears U m (Nat.le_of_succ_le hm)) k j) +
                  sumFin (fun k : Fin (n + 1) =>
                    (if i = 0 ∧ k = b then U 0 b else 0) *
                      prodShears (topRowShears U m (Nat.le_of_succ_le hm)) k j) := by
                  rw [← sumFin_add]; apply sumFin_congr; intro k; ring1
              _ = prodShears (topRowShears U m (Nat.le_of_succ_le hm)) i j +
                  (if i = 0 then U 0 b * prodShears (topRowShears U m (Nat.le_of_succ_le hm)) b j else 0) := by
                  congr 1
                  · calc sumFin (fun k : Fin (n + 1) =>
                          (if i = k then (1 : R) else 0) * prodShears (topRowShears U m (Nat.le_of_succ_le hm)) k j)
                        = sumFin (fun k : Fin (n + 1) =>
                            if k = i then prodShears (topRowShears U m (Nat.le_of_succ_le hm)) i j else 0) := by
                          apply sumFin_congr; intro k
                          by_cases hk : k = i
                          · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
                          · rw [ite_eq_right (fun h => hk h.symm), ite_eq_right hk, zero_mul]
                      _ = _ := sumFin_ite_eq i (fun _ => _)
                  · by_cases hi0 : i = 0
                    · subst hi0; rw [ite_eq_left rfl]
                      calc sumFin (fun k : Fin (n + 1) =>
                            (if (0 : Fin (n + 1)) = 0 ∧ k = b then U 0 b else 0) *
                              prodShears (topRowShears U m (Nat.le_of_succ_le hm)) k j)
                          = sumFin (fun k : Fin (n + 1) =>
                              if k = b then
                                U 0 b * prodShears (topRowShears U m (Nat.le_of_succ_le hm)) b j
                              else 0) := by
                            apply sumFin_congr; intro k
                            by_cases hk : k = b
                            · subst hk; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl]
                            · rw [ite_eq_right (fun h => hk h.2), ite_eq_right hk, zero_mul]
                        _ = _ := sumFin_ite_eq b (fun _ => _)
                    · rw [ite_eq_right hi0]
                      apply sumFin_zero'; intro k
                      rw [ite_eq_right (fun h => hi0 h.1), zero_mul]
              _ = if i = j then 1 else if i.val = 0 ∧ j.val ≤ m + 1 then U 0 j else 0 := by
                  rw [hT i j, hT b j]
                  have hbNot0 : ¬(b.val = 0 ∧ j.val ≤ m) := fun h => by
                    have h1 := h.1; change m + 1 = 0 at h1; omega0
                  rw [ite_eq_right hbNot0]
                  by_cases hij : i = j
                  · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
                    by_cases hi0 : i = 0
                    · subst hi0; rw [ite_eq_left rfl,
                        ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h)), mul_zero, add_zero]
                    · rw [ite_eq_right hi0, add_zero]
                  · rw [ite_eq_right hij, ite_eq_right hij]
                    by_cases hi0 : i = 0
                    · subst hi0
                      rw [ite_eq_left rfl]
                      by_cases hjb : b = j
                      · subst hjb
                        have hNotLe : ¬((0 : Fin (n + 1)).val = 0 ∧ b.val ≤ m) := fun h => by
                          have := h.2; change m + 1 ≤ m at this; omega0
                        have hLe : (0 : Fin (n + 1)).val = 0 ∧ b.val ≤ m + 1 := ⟨rfl, Nat.le_refl _⟩
                        rw [ite_eq_right hNotLe, ite_eq_left rfl, ite_eq_left hLe, mul_one, zero_add]
                      · rw [ite_eq_right hjb, mul_zero, add_zero]
                        by_cases hjm : j.val ≤ m
                        · rw [ite_eq_left ⟨rfl, hjm⟩, ite_eq_left ⟨rfl, Nat.le_succ_of_le hjm⟩]
                        · have hNot : ¬((0 : Fin (n + 1)).val = 0 ∧ j.val ≤ m + 1) := fun h => by
                            have hNe : j.val ≠ m + 1 := fun heq => hjb (Fin.ext heq.symm)
                            have := h.2; omega0
                          rw [ite_eq_right (fun h => hjm h.2), ite_eq_right hNot]
                    · have hiNot0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                      rw [ite_eq_right hi0, ite_eq_right (fun h => hiNot0 h.1),
                        ite_eq_right (fun h => hiNot0 h.1), add_zero]
      refine ⟨ssBot ++ topRowShears U n (Nat.le_refl n), fun i j => ?_⟩
      rw [prodShears_append]
      unfold ringMatMul
      rw [sumFin_succ]
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      cases iv with
      | zero =>
          have hB0 : prodShears ssBot ⟨0, hiv⟩ 0 = 1 := hBot 0 0
          have hT0 : sumFin (fun k : Fin n =>
              prodShears ssBot ⟨0, hiv⟩ k.succ *
                prodShears (topRowShears U n (Nat.le_refl n)) k.succ ⟨jv, hjv⟩) = 0 := by
            apply sumFin_zero'; intro k
            have hBk : prodShears ssBot ⟨0, hiv⟩ k.succ = 0 := hBot 0 k.succ
            rw [hBk, zero_mul]
          rw [hB0, one_mul, hT0, add_zero, hTop n (Nat.le_refl n) 0 ⟨jv, hjv⟩]
          cases jv with
          | zero =>
              have hEq0 : (0 : Fin (n + 1)) = ⟨0, hjv⟩ := rfl
              rw [ite_eq_left hEq0]; exact (hDiag 0).symm
          | succ jv' =>
              rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h)),
                ite_eq_left ⟨rfl, Nat.le_of_lt_succ hjv⟩]; rfl
      | succ iv' =>
          have hB0 : prodShears ssBot ⟨iv' + 1, hiv⟩ 0 = 0 := hBot ⟨iv' + 1, hiv⟩ 0
          rw [hB0, zero_mul, zero_add]
          cases jv with
          | zero =>
              have hZ : sumFin (fun k : Fin n =>
                  prodShears ssBot ⟨iv' + 1, hiv⟩ k.succ *
                    prodShears (topRowShears U n (Nat.le_refl n)) k.succ ⟨0, hjv⟩) = 0 := by
                apply sumFin_zero'; intro k
                rw [hTop n (Nat.le_refl n) k.succ ⟨0, hjv⟩,
                  ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h)),
                  ite_eq_right (fun h => Nat.noConfusion h.1), mul_zero]
              rw [hZ]; exact (hUp ⟨iv' + 1, hiv⟩ 0 (Nat.zero_lt_succ iv')).symm
          | succ jv' =>
              calc sumFin (fun k : Fin n =>
                    prodShears ssBot ⟨iv' + 1, hiv⟩ k.succ *
                      prodShears (topRowShears U n (Nat.le_refl n)) k.succ ⟨jv' + 1, hjv⟩)
                  = sumFin (fun k : Fin n =>
                      if k = ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩ then U ⟨iv' + 1, hiv⟩ ⟨jv' + 1, hjv⟩ else 0) := by
                    apply sumFin_congr; intro k
                    rw [hTop n (Nat.le_refl n) k.succ ⟨jv' + 1, hjv⟩]
                    by_cases hk : k = ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩
                    · subst hk
                      have hEq : (⟨jv', Nat.lt_of_succ_lt_succ hjv⟩ : Fin n).succ = ⟨jv' + 1, hjv⟩ := rfl
                      rw [ite_eq_left hEq, ite_eq_left rfl, mul_one, hEq]
                      have hBk := hBot ⟨iv' + 1, hiv⟩ ⟨jv' + 1, hjv⟩
                      dsimp only [] at hBk
                      rw [dite_eq_left (Nat.lt_of_succ_lt_succ hiv), dite_eq_left (Nat.lt_of_succ_lt_succ hjv)] at hBk
                      exact hBk
                    · have hNe : k.succ ≠ ⟨jv' + 1, hjv⟩ := fun h => hk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
                      have hNot0 : ¬(k.succ.val = 0 ∧ (⟨jv' + 1, hjv⟩ : Fin (n + 1)).val ≤ n) :=
                        fun h => Nat.noConfusion h.1
                      rw [ite_eq_right hNe, ite_eq_right hNot0, ite_eq_right hk, mul_zero]
                _ = U ⟨iv' + 1, hiv⟩ ⟨jv' + 1, hjv⟩ := sumFin_ite_eq ⟨jv', Nat.lt_of_succ_lt_succ hjv⟩ (fun _ => _)

/-- If `A * U = U * B` where `U` is unit upper-triangular over `[CommRing R]`, then `ringDet A = ringDet B`. -/
theorem ringDet_of_unitUpper_conj {R : Type*} [CommRing R] {n : Nat}
    (A B U : Fin n → Fin n → R)
    (hUp : ∀ i j : Fin n, j.val < i.val → U i j = 0)
    (hDiag : ∀ i : Fin n, U i i = 1)
    (hConj : ∀ i j, ringMatMul A U i j = ringMatMul U B i j) :
    ringDet A = ringDet B := by
  obtain ⟨ss, hss⟩ := unitUpper_eq_prodShears U hUp hDiag
  have h1 : ringDet (ringMatMul A (prodShears ss)) = ringDet (ringMatMul (prodShears ss) B) := by
    apply ringDet_congr; intro i j
    have hL : ringMatMul A (prodShears ss) i j = ringMatMul A U i j := by
      unfold ringMatMul; apply sumFin_congr; intro k; rw [hss k j]
    have hR : ringMatMul (prodShears ss) B i j = ringMatMul U B i j := by
      unfold ringMatMul; apply sumFin_congr; intro k; rw [hss i k]
    rw [hL, hR, hConj i j]
  rw [ringDet_mul_prodShears A ss, ringDet_prodShears_mul ss B] at h1
  exact h1

/-! ## Section 4: Companion matrix & Newton-basis determinant theorem -/

/-- Evaluate an ascending coefficient list `q` at `x : R`. -/
@[expose] def evalAscRing {R : Type*} [CommRing R] : List R → R → R
  | [], _ => 0
  | c :: cs, x => c + x * evalAscRing cs x

/-- Evaluate an ascending coefficient list `q` at a square matrix `M`. -/
@[expose] def evalAscMatrix {R : Type*} [CommRing R] {n : Nat} :
    List R → (Fin n → Fin n → R) → Fin n → Fin n → R
  | [], _ => fun _ _ => 0
  | c :: cs, M => ringMatAdd (ringMatSmul c ringMatId) (ringMatMul M (evalAscMatrix cs M))

/-- Companion matrix of a monic degree-`n` polynomial `X^n + ∑_{i < n} c_i X^i`. -/
@[expose] def companionMatrix {R : Type*} [CommRing R] {n : Nat} (c : Fin n → R) :
    Fin n → Fin n → R :=
  fun i j =>
    if j.val + 1 = n then -c i
    else if i.val = j.val + 1 then 1
    else 0

/-- Ascending coefficient `k` of the monic linear product `∏_{s < m} (X - r s)`. -/
@[expose] def newtonCoeff {R : Type*} [CommRing R] {n : Nat} (r : Fin n → R) :
    (m : Nat) → m ≤ n → Nat → R
  | 0, _, k => if k = 0 then 1 else 0
  | m + 1, hm, 0 => -(r ⟨m, hm⟩) * newtonCoeff r m (Nat.le_of_succ_le hm) 0
  | m + 1, hm, k + 1 =>
      newtonCoeff r m (Nat.le_of_succ_le hm) k - r ⟨m, hm⟩ * newtonCoeff r m (Nat.le_of_succ_le hm) (k + 1)

theorem newtonCoeff_diag {R : Type*} [CommRing R] {n : Nat} (r : Fin n → R) :
    (m : Nat) → (hm : m ≤ n) → newtonCoeff r m hm m = 1
  | 0, _ => rfl
  | m + 1, hm => by
      have hGt : ∀ (t : Nat) (ht : t ≤ n) (k : Nat), t < k → newtonCoeff r t ht k = 0 := by
        intro t
        induction t with
        | zero =>
            intro _ k hk; unfold newtonCoeff; rw [ite_eq_right (by omega0 : k ≠ 0)]
        | succ t iht =>
            intro ht k hk
            cases k with
            | zero => exact False.elim (Nat.not_lt_zero _ hk)
            | succ k' =>
                unfold newtonCoeff
                rw [iht (Nat.le_of_succ_le ht) k' (by omega0),
                  iht (Nat.le_of_succ_le ht) (k' + 1) (by omega0)]; ring1
      unfold newtonCoeff
      rw [newtonCoeff_diag r m (Nat.le_of_succ_le hm),
        hGt m (Nat.le_of_succ_le hm) (m + 1) (Nat.lt_succ_self m)]; ring1

theorem newtonCoeff_gt {R : Type*} [CommRing R] {n : Nat} (r : Fin n → R) :
    (m : Nat) → (hm : m ≤ n) → (k : Nat) → m < k → newtonCoeff r m hm k = 0 := by
  intro m
  induction m with
  | zero =>
      intro _ k hk
      unfold newtonCoeff; rw [ite_eq_right (by omega0 : k ≠ 0)]
  | succ m ih =>
      intro hm k hk
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ hk)
      | succ k' =>
          unfold newtonCoeff
          rw [ih (Nat.le_of_succ_le hm) k' (by omega0),
            ih (Nat.le_of_succ_le hm) (k' + 1) (by omega0)]; ring1

/-- Evaluation of the monic linear product `∏_{s < m} (X - r s)` matches `newtonCoeff`. -/
theorem eval_newtonCoeff {R : Type*} [CommRing R] {n : Nat} (r : Fin n → R) :
    (m : Nat) → (hm : m ≤ n) → (x : R) →
      sumFin (fun i : Fin (m + 1) => newtonCoeff r m hm i.val * x ^ i.val) =
        ringProdFin (fun s : Fin m => x - r ⟨s.val, Nat.lt_of_lt_of_le s.isLt hm⟩)
  | 0, _, x => by
      rw [sumFin_succ]; change (1 : R) * x ^ 0 + 0 = 1; rw [pow_zero]; ring1
  | m + 1, hm, x => by
      have ih := eval_newtonCoeff r m (Nat.le_of_succ_le hm) x
      have hProdSplit : ∀ {t : Nat} (f : Fin (t + 1) → R),
          ringProdFin f =
            ringProdFin (fun i : Fin t => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
              f ⟨t, Nat.lt_succ_self t⟩ := by
        intro t
        induction t with
        | zero => intro f; change f 0 * 1 = 1 * f 0; ring1
        | succ t iht =>
            intro f
            change f 0 * ringProdFin (fun i : Fin (t + 1) => f i.succ) =
              (f 0 * ringProdFin (fun i : Fin t => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩)) *
                f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩
            rw [iht (fun i => f i.succ), mul_assoc]; rfl
      rw [hProdSplit, ← ih]
      change sumFin (fun i : Fin (m + 2) => newtonCoeff r (m + 1) hm i.val * x ^ i.val) =
        sumFin (fun i : Fin (m + 1) => newtonCoeff r m (Nat.le_of_succ_le hm) i.val * x ^ i.val) * (x - r ⟨m, hm⟩)
      rw [sumFin_succ]
      have hTerm0 : newtonCoeff r (m + 1) hm 0 * x ^ 0 =
          -(r ⟨m, hm⟩) * (newtonCoeff r m (Nat.le_of_succ_le hm) 0 * x ^ 0) := by
        change (-(r ⟨m, hm⟩) * newtonCoeff r m (Nat.le_of_succ_le hm) 0) * x ^ 0 = _
        rw [pow_zero]; ring1
      have hTail : sumFin (fun i : Fin (m + 1) => newtonCoeff r (m + 1) hm (i.val + 1) * x ^ (i.val + 1)) =
          sumFin (fun i : Fin (m + 1) => newtonCoeff r m (Nat.le_of_succ_le hm) i.val * x ^ i.val * x) -
            r ⟨m, hm⟩ * sumFin (fun i : Fin (m + 1) =>
              newtonCoeff r m (Nat.le_of_succ_le hm) (i.val + 1) * x ^ (i.val + 1)) := by
        rw [← sumFin_mul_left]
        have hSub : ∀ {t : Nat} (a b : Fin t → R), sumFin (fun i => a i - b i) = sumFin a - sumFin b := by
          intro t a b
          induction t with
          | zero => change (0 : R) = 0 - 0; ring1
          | succ t iht => rw [sumFin_succ, sumFin_succ, sumFin_succ, iht]; ring1
        rw [← hSub]
        apply sumFin_congr; intro i
        change (newtonCoeff r m (Nat.le_of_succ_le hm) i.val -
            r ⟨m, hm⟩ * newtonCoeff r m (Nat.le_of_succ_le hm) (i.val + 1)) * x ^ (i.val + 1) = _
        rw [pow_succ]; ring1
      have hTailShift : sumFin (fun i : Fin (m + 1) =>
            newtonCoeff r m (Nat.le_of_succ_le hm) (i.val + 1) * x ^ (i.val + 1)) =
          sumFin (fun i : Fin (m + 1) => newtonCoeff r m (Nat.le_of_succ_le hm) i.val * x ^ i.val) -
            newtonCoeff r m (Nat.le_of_succ_le hm) 0 * x ^ 0 := by
        have hTop0 : newtonCoeff r m (Nat.le_of_succ_le hm) (m + 1) * x ^ (m + 1) = 0 := by
          rw [newtonCoeff_gt r m (Nat.le_of_succ_le hm) (m + 1) (Nat.lt_succ_self m), zero_mul]
        have hSplitLast : ∀ {t : Nat} (f : Fin (t + 1) → R),
            sumFin f = sumFin (fun i : Fin t => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨t, Nat.lt_succ_self t⟩ := by
          intro t
          induction t with
          | zero => intro f; rw [sumFin_succ]; change f 0 + 0 = 0 + f 0; ring1
          | succ t iht =>
              intro f
              rw [sumFin_succ, iht (fun i => f i.succ),
                sumFin_succ (fun i : Fin (t + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
              change f 0 + (sumFin (fun i : Fin t => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) +
                  f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩) =
                (f 0 + sumFin (fun i : Fin t => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩)) +
                  f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩
              ring1
        rw [hSplitLast (fun i : Fin (m + 1) => newtonCoeff r m (Nat.le_of_succ_le hm) (i.val + 1) * x ^ (i.val + 1)),
          hTop0, add_zero]
        rw [sumFin_succ (fun i : Fin (m + 1) => newtonCoeff r m (Nat.le_of_succ_le hm) i.val * x ^ i.val)]
        change sumFin (fun i : Fin m => newtonCoeff r m (Nat.le_of_succ_le hm) (i.val + 1) * x ^ (i.val + 1)) =
          newtonCoeff r m (Nat.le_of_succ_le hm) 0 * x ^ 0 +
            sumFin (fun i : Fin m => newtonCoeff r m (Nat.le_of_succ_le hm) (i.val + 1) * x ^ (i.val + 1)) -
            newtonCoeff r m (Nat.le_of_succ_le hm) 0 * x ^ 0
        ring1
      change newtonCoeff r (m + 1) hm 0 * x ^ 0 +
          sumFin (fun i : Fin (m + 1) => newtonCoeff r (m + 1) hm (i.val + 1) * x ^ (i.val + 1)) = _
      rw [hTerm0, hTail, hTailShift, sumFin_mul_right]; ring1

/-- **Newton-basis companion-matrix determinant theorem** over any `[CommRing R]`:
if a monic polynomial `X^n + ∑ c_i X^i` splits as `∏_{j : Fin n} (X - r j)` (i.e., `c i = newtonCoeff r n le i`),
then `ringDet (evalAscMatrix q (companionMatrix c)) = ∏_{j : Fin n} evalAscRing q (r j)`. -/
theorem ringDet_evalAsc_companion {R : Type*} [CommRing R] {n : Nat}
    (r : Fin n → R) (c : Fin n → R)
    (hSplit : ∀ i : Fin n, c i = newtonCoeff r n (Nat.le_refl n) i.val)
    (q : List R) :
    ringDet (evalAscMatrix q (companionMatrix c)) = ringProdFin (fun j : Fin n => evalAscRing q (r j)) := by
  let U : Fin n → Fin n → R := fun i j => newtonCoeff r j.val (Nat.le_of_lt j.isLt) i.val
  let T : Fin n → Fin n → R := fun i j =>
    if i = j then r j
    else if i.val = j.val + 1 then 1
    else 0
  have hUpU : ∀ i j : Fin n, j.val < i.val → U i j = 0 := fun i j hij =>
    newtonCoeff_gt r j.val (Nat.le_of_lt j.isLt) i.val hij
  have hDiagU : ∀ i : Fin n, U i i = 1 := fun i =>
    newtonCoeff_diag r i.val (Nat.le_of_lt i.isLt)
  -- Core intertwining identity: `C * U = U * T`!
  have hInter : ∀ i j : Fin n, ringMatMul (companionMatrix c) U i j = ringMatMul U T i j := by
    intro i j
    have hnPos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    -- Compute LHS `(C * U)_{i, j}`:
    have hLHS : ringMatMul (companionMatrix c) U i j =
        (if i.val = 0 then 0 else U ⟨i.val - 1, by omega0⟩ j) - c i * U ⟨n - 1, by omega0⟩ j := by
      unfold ringMatMul companionMatrix
      have hSplitTerm : ∀ k : Fin n,
          (if k.val + 1 = n then -c i else if i.val = k.val + 1 then (1 : R) else 0) * U k j =
            (if k.val + 1 = n then -(c i * U ⟨n - 1, by omega0⟩ j) else 0) +
            (if k.val + 1 ≠ n ∧ i.val = k.val + 1 then U k j else 0) := by
        intro k
        by_cases hkLast : k.val + 1 = n
        · have hkEq : k = ⟨n - 1, by omega0⟩ := Fin.ext (by change k.val = n - 1; omega0)
          rw [ite_eq_left hkLast, ite_eq_left hkLast, ite_eq_right (fun h => h.1 hkLast), hkEq]; ring1
        · rw [ite_eq_right hkLast, ite_eq_right hkLast, zero_add]
          by_cases hki : i.val = k.val + 1
          · rw [ite_eq_left hki, ite_eq_left ⟨hkLast, hki⟩, one_mul]
          · rw [ite_eq_right hki, ite_eq_right (fun h => hki h.2), zero_mul]
      calc sumFin (fun k : Fin n =>
            (if k.val + 1 = n then -c i else if i.val = k.val + 1 then (1 : R) else 0) * U k j)
          = sumFin (fun k : Fin n =>
              (if k.val + 1 = n then -(c i * U ⟨n - 1, by omega0⟩ j) else 0) +
              (if k.val + 1 ≠ n ∧ i.val = k.val + 1 then U k j else 0)) := by
            apply sumFin_congr; exact hSplitTerm
        _ = sumFin (fun k : Fin n => if k = ⟨n - 1, by omega0⟩ then -(c i * U ⟨n - 1, by omega0⟩ j) else 0) +
            sumFin (fun k : Fin n => if k.val + 1 ≠ n ∧ i.val = k.val + 1 then U k j else 0) := by
            rw [sumFin_add]; congr 1
            apply sumFin_congr; intro k
            by_cases hk : k = ⟨n - 1, by omega0⟩
            · have hkL : k.val + 1 = n := by have := congrArg Fin.val hk; change k.val = n - 1 at this; omega0
              rw [ite_eq_left hkL, ite_eq_left hk]
            · have hkL : k.val + 1 ≠ n := fun h => hk (Fin.ext (by change k.val = n - 1; omega0))
              rw [ite_eq_right hkL, ite_eq_right hk]
        _ = -(c i * U ⟨n - 1, by omega0⟩ j) +
            (if i.val = 0 then 0 else U ⟨i.val - 1, by omega0⟩ j) := by
            rw [sumFin_ite_eq ⟨n - 1, by omega0⟩ (fun _ => _)]
            congr 1
            by_cases hi0 : i.val = 0
            · rw [ite_eq_left hi0]
              apply sumFin_zero'; intro k
              rw [ite_eq_right (fun h => by have := h.2; omega0)]
            · rw [ite_eq_right hi0]
              calc sumFin (fun k : Fin n => if k.val + 1 ≠ n ∧ i.val = k.val + 1 then U k j else 0)
                  = sumFin (fun k : Fin n => if k = ⟨i.val - 1, by omega0⟩ then U ⟨i.val - 1, by omega0⟩ j else 0) := by
                    apply sumFin_congr; intro k
                    by_cases hk : k = ⟨i.val - 1, by omega0⟩
                    · subst hk
                      have hPair : (⟨i.val - 1, by omega0⟩ : Fin n).val + 1 ≠ n ∧
                          i.val = (⟨i.val - 1, by omega0⟩ : Fin n).val + 1 := by
                        constructor
                        · change i.val - 1 + 1 ≠ n; omega0
                        · change i.val = i.val - 1 + 1; omega0
                      rw [ite_eq_left rfl, ite_eq_left hPair]
                    · have hNot : ¬(k.val + 1 ≠ n ∧ i.val = k.val + 1) := fun h =>
                        hk (Fin.ext (by change k.val = i.val - 1; have := h.2; omega0))
                      rw [ite_eq_right hNot, ite_eq_right hk]
                _ = U ⟨i.val - 1, by omega0⟩ j := sumFin_ite_eq ⟨i.val - 1, by omega0⟩ (fun _ => _)
        _ = (if i.val = 0 then 0 else U ⟨i.val - 1, by omega0⟩ j) - c i * U ⟨n - 1, by omega0⟩ j := by ring1
    -- Compute RHS `(U * T)_{i, j}`:
    have hRHS : ringMatMul U T i j =
        U i j * r j + if hjLast : j.val + 1 < n then U i ⟨j.val + 1, hjLast⟩ else 0 := by
      unfold ringMatMul
      have hSplitT : ∀ k : Fin n,
          U i k * T k j =
            (if k = j then U i j * r j else 0) +
            (if k.val = j.val + 1 then U i k else 0) := by
        intro k
        dsimp only [T]
        by_cases hkj : k = j
        · subst hkj; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega0 : k.val ≠ k.val + 1), add_zero]
        · rw [ite_eq_right hkj, ite_eq_right hkj, zero_add]
          by_cases hk1 : k.val = j.val + 1
          · rw [ite_eq_left hk1, ite_eq_left hk1, mul_one]
          · rw [ite_eq_right hk1, ite_eq_right hk1, mul_zero]
      calc sumFin (fun k : Fin n => U i k * T k j)
          = sumFin (fun k : Fin n => if k = j then U i j * r j else 0) +
            sumFin (fun k : Fin n => if k.val = j.val + 1 then U i k else 0) := by
            rw [← sumFin_add]; apply sumFin_congr; exact hSplitT
        _ = U i j * r j + if hjLast : j.val + 1 < n then U i ⟨j.val + 1, hjLast⟩ else 0 := by
            rw [sumFin_ite_eq j (fun _ => _)]
            congr 1
            by_cases hjL : j.val + 1 < n
            · rw [dite_eq_left hjL]
              calc sumFin (fun k : Fin n => if k.val = j.val + 1 then U i k else 0)
                  = sumFin (fun k : Fin n => if k = ⟨j.val + 1, hjL⟩ then U i ⟨j.val + 1, hjL⟩ else 0) := by
                    apply sumFin_congr; intro k
                    by_cases hk : k = ⟨j.val + 1, hjL⟩
                    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl]
                    · have hNe : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
                      rw [ite_eq_right hNe, ite_eq_right hk]
                _ = U i ⟨j.val + 1, hjL⟩ := sumFin_ite_eq ⟨j.val + 1, hjL⟩ (fun _ => _)
            · rw [dite_eq_right hjL]
              apply sumFin_zero'; intro k
              rw [ite_eq_right (by omega0 : k.val ≠ j.val + 1)]
    rw [hLHS, hRHS]
    by_cases hjL : j.val + 1 < n
    · rw [dite_eq_left hjL]
      have hULast0 : U ⟨n - 1, by omega0⟩ j = 0 := hUpU ⟨n - 1, by omega0⟩ j (by change j.val < n - 1; omega0)
      have hSub0 : ∀ a : R, a - 0 = a := fun a => by ring1
      rw [hULast0, mul_zero, hSub0]
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
          rw [ite_eq_left rfl]
          change (0 : R) = newtonCoeff r j.val _ 0 * r j +
            (-(r j) * newtonCoeff r j.val _ 0)
          ring1
      | succ iv' =>
          rw [ite_eq_right (Nat.succ_ne_zero iv')]
          change newtonCoeff r j.val _ iv' = newtonCoeff r j.val _ (iv' + 1) * r j +
            (newtonCoeff r j.val _ iv' - r j * newtonCoeff r j.val _ (iv' + 1))
          ring1
    · rw [dite_eq_right hjL, add_zero]
      have hjEq : j = ⟨n - 1, by omega0⟩ := Fin.ext (by change j.val = n - 1; omega0)
      have hULast1 : U ⟨n - 1, by omega0⟩ j = 1 := by rw [← hjEq]; exact hDiagU j
      rw [hULast1, mul_one, hSplit i]
      have hRec : ∀ (m : Nat) (hm : m ≤ n), m = j.val + 1 →
          newtonCoeff r m hm i.val = newtonCoeff r (j.val + 1) (by omega0) i.val := by
        intro m hm hEq; subst hEq; rfl
      rw [hRec n (Nat.le_refl n) (by omega0)]
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
          rw [ite_eq_left rfl]
          change (0 : R) - (-(r j) * newtonCoeff r j.val _ 0) = newtonCoeff r j.val _ 0 * r j
          ring1
      | succ iv' =>
          rw [ite_eq_right (Nat.succ_ne_zero iv')]
          change newtonCoeff r j.val _ iv' -
            (newtonCoeff r j.val _ iv' - r j * newtonCoeff r j.val _ (iv' + 1)) =
            newtonCoeff r j.val _ (iv' + 1) * r j
          ring1
  -- Lift `C * U = U * T` to `evalAscMatrix q C * U = U * evalAscMatrix q T`!
  have hEvalConj : ∀ (ls : List R) (i j : Fin n),
      ringMatMul (evalAscMatrix ls (companionMatrix c)) U i j =
        ringMatMul U (evalAscMatrix ls T) i j := by
    intro ls
    induction ls with
    | nil =>
        intro i j
        unfold evalAscMatrix ringMatMul
        rw [sumFin_zero' _ fun _ => zero_mul _, sumFin_zero' _ fun _ => mul_zero _]
    | cons a as ih =>
        intro i j
        unfold evalAscMatrix ringMatAdd ringMatSmul
        have hL : ringMatMul (fun r s => a * ringMatId r s +
            ringMatMul (companionMatrix c) (evalAscMatrix as (companionMatrix c)) r s) U i j =
            a * U i j + ringMatMul (companionMatrix c)
              (ringMatMul (evalAscMatrix as (companionMatrix c)) U) i j := by
          calc ringMatMul (fun r s => a * ringMatId r s +
                ringMatMul (companionMatrix c) (evalAscMatrix as (companionMatrix c)) r s) U i j
              = sumFin (fun k : Fin n => a * (ringMatId i k * U k j)) +
                sumFin (fun k : Fin n =>
                  ringMatMul (companionMatrix c) (evalAscMatrix as (companionMatrix c)) i k * U k j) := by
                unfold ringMatMul; rw [← sumFin_add]; apply sumFin_congr; intro k; ring1
            _ = a * ringMatMul ringMatId U i j +
                ringMatMul (ringMatMul (companionMatrix c) (evalAscMatrix as (companionMatrix c))) U i j := by
                rw [sumFin_mul_left]; rfl
            _ = a * U i j + ringMatMul (companionMatrix c)
                (ringMatMul (evalAscMatrix as (companionMatrix c)) U) i j := by
                rw [ringMatMul_id_left, ringMatMul_assoc]
        have hR : ringMatMul U (fun r s => a * ringMatId r s + ringMatMul T (evalAscMatrix as T) r s) i j =
            a * U i j + ringMatMul (ringMatMul U T) (evalAscMatrix as T) i j := by
          calc ringMatMul U (fun r s => a * ringMatId r s + ringMatMul T (evalAscMatrix as T) r s) i j
              = sumFin (fun k : Fin n => a * (U i k * ringMatId k j)) +
                sumFin (fun k : Fin n => U i k * ringMatMul T (evalAscMatrix as T) k j) := by
                unfold ringMatMul; rw [← sumFin_add]; apply sumFin_congr; intro k; ring1
            _ = a * ringMatMul U ringMatId i j + ringMatMul U (ringMatMul T (evalAscMatrix as T)) i j := by
                rw [sumFin_mul_left]; rfl
            _ = a * U i j + ringMatMul (ringMatMul U T) (evalAscMatrix as T) i j := by
                rw [ringMatMul_id_right, ← ringMatMul_assoc]
        rw [hL, hR]
        congr 1
        have h1 : ringMatMul (companionMatrix c)
            (ringMatMul (evalAscMatrix as (companionMatrix c)) U) i j =
            ringMatMul (companionMatrix c) (ringMatMul U (evalAscMatrix as T)) i j := by
          change sumFin (fun k : Fin n => companionMatrix c i k *
              ringMatMul (evalAscMatrix as (companionMatrix c)) U k j) =
            sumFin (fun k : Fin n => companionMatrix c i k * ringMatMul U (evalAscMatrix as T) k j)
          apply sumFin_congr; intro k; rw [ih k j]
        rw [h1, ← ringMatMul_assoc]
        change sumFin (fun k : Fin n => ringMatMul (companionMatrix c) U i k * evalAscMatrix as T k j) =
          sumFin (fun k : Fin n => ringMatMul U T i k * evalAscMatrix as T k j)
        apply sumFin_congr; intro k; rw [hInter i k]
  -- Show `evalAscMatrix q T` is lower-triangular with diagonal `evalAscRing q (r j)`!
  have hEvalLow : ∀ (ls : List R),
      (∀ i j : Fin n, i.val < j.val → evalAscMatrix ls T i j = 0) ∧
      (∀ j : Fin n, evalAscMatrix ls T j j = evalAscRing ls (r j)) := by
    intro ls
    induction ls with
    | nil => exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
    | cons a as ih =>
        obtain ⟨ihLow, ihDiag⟩ := ih
        have hTLow : ∀ i j : Fin n, i.val < j.val → T i j = 0 := fun i j hij => by
          dsimp only [T]
          rw [ite_eq_right (fun h => by have := congrArg Fin.val h; omega0),
            ite_eq_right (by omega0 : i.val ≠ j.val + 1)]
        have hTDiag : ∀ j : Fin n, T j j = r j := fun j => by
          dsimp only [T]; rw [ite_eq_left rfl]
        constructor
        · intro i j hij
          unfold evalAscMatrix ringMatAdd ringMatSmul ringMatId ringMatMul
          rw [ite_eq_right (fun h => by have := congrArg Fin.val h; omega0), mul_zero, zero_add]
          apply sumFin_zero'; intro k
          by_cases hki : i.val < k.val
          · rw [hTLow i k hki, zero_mul]
          · rw [ihLow k j (by omega0), mul_zero]
        · intro j
          unfold evalAscMatrix ringMatAdd ringMatSmul ringMatId ringMatMul evalAscRing
          rw [ite_eq_left rfl, mul_one]
          congr 1
          calc sumFin (fun k : Fin n => T j k * evalAscMatrix as T k j)
              = sumFin (fun k : Fin n => if k = j then r j * evalAscRing as (r j) else 0) := by
                apply sumFin_congr; intro k
                by_cases hkj : k = j
                · subst hkj; rw [ite_eq_left rfl, hTDiag, ihDiag]
                · rw [ite_eq_right hkj]
                  have hneV : k.val ≠ j.val := fun h => hkj (Fin.ext h)
                  by_cases hlt : j.val < k.val
                  · rw [hTLow j k hlt, zero_mul]
                  · rw [ihLow k j (by omega0), mul_zero]
            _ = r j * evalAscRing as (r j) := sumFin_ite_eq j (fun _ => _)
  rw [ringDet_of_unitUpper_conj _ (evalAscMatrix q T) U hUpU hDiagU (hEvalConj q),
    ringDet_lowerTriangular _ (hEvalLow q).1]
  exact ringProdFin_congr _ _ (hEvalLow q).2

end Purelib.Algebra.Galois

end
