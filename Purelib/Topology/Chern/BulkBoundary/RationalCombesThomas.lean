module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Arithmetic
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.Topology.Chern.BulkBoundary.HalfPlaneFlow
public import Purelib.Topology.Chern.BulkBoundary.StripModel
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Gaussian.Norm.Weighted
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Purely rational Combes–Thomas geometric decay for banded operators and Roberts sign iterates

Proves exact off-diagonal geometric decay `r^{|x - y|}` (with rational `r = α⁻¹ ∈ (0, 1)`)
for resolvents `(A - E I)⁻¹` and Roberts rational matrix-sign iterates / approximate spectral
projections `P_k = ½ (I - S_k)` of block-banded matrices `A` using rational exponential-weight
conjugation `D_α A D_α⁻¹` (`(D_α A D_α⁻¹)_{(x,a),(y,b)} = α^{x - y} A_{(x,a),(y,b)}`)—with
**zero** exponentials, **zero** logarithms, and **zero** square roots.
-/

namespace Purelib.Topology.Chern.BulkBoundary.RationalCombesThomas

open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_congr sumFin_add sumFin_zero sumFin_succ sumFin_mul_left sumFin_mul_right
    sumFin_ite_eq sumFin_swap)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_nonneg normSq_zero normSq_mul normSq_one)
open Purelib.Data.Gaussian.Norm.Weighted (normSq_add_le_parameter)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm
  (vector vector_nonnegative coordinate_le_vector matrix matrix_nonnegative matrixVector_le)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.LinearAlgebra.Matrix.Arithmetic (add neg scale scale_apply)
open Purelib.LinearAlgebra.Matrix.Arithmetic renaming
  add_apply → matAdd_apply, neg_apply → matNeg_apply
open Purelib.LinearAlgebra.Matrix.Multiplication
  (mul scaleIdentity scaleIdentity_apply matrixVector matrixVector_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication renaming mul_apply → matMul_apply
open Purelib.Topology.Chern.BulkBoundary.HalfPlaneFlow
open Purelib.Topology.Chern.BulkBoundary.StripModel

public section

/-! ## Section 1: Exact rational integer powers `ratIntPow` and lattice distance -/

/-- Exact rational integer power `α^k` (`k : Int`) with zero exponentials:
`ofNat m ↦ α^m`, `negSucc m ↦ (α⁻¹)^(m + 1)`. -/
@[expose] def ratIntPow (α : Rational) : Int → Rational
  | .ofNat m => α ^ m
  | .negSucc m => (α⁻¹) ^ (m + 1)

/-- Symmetric natural distance `|x - y|` between two lattice sites `x, y : Nat`. -/
@[expose] def natDist (x y : Nat) : Nat :=
  if y ≤ x then x - y else y - x

private theorem rat_pow_add (α : Rational) (a b : Nat) : α ^ (a + b) = α ^ a * α ^ b := by
  induction b with
  | zero => change α ^ a = α ^ a * 1; ring0
  | succ k ih =>
      change α ^ (a + k) * α = α ^ a * (α ^ k * α)
      rw [ih]; ring0

private theorem rat_pow_mul_inv_pow {α : Rational} (hα : α ≠ 0) :
    ∀ k : Nat, α ^ k * (α⁻¹) ^ k = 1
  | 0 => by change (1 : Rational) * 1 = 1; ring0
  | k + 1 => by
      change (α ^ k * α) * ((α⁻¹) ^ k * α⁻¹) = 1
      let a := α ^ k
      let b := (α⁻¹) ^ k
      have ih : a * b = 1 := rat_pow_mul_inv_pow hα k
      have hMul : (a * α) * (b * α⁻¹) = (a * b) * (α * α⁻¹) := by ring0
      rw [hMul, ih, Rat.Fraction.Field.mul_inv_cancel α hα]; ring0

private theorem rat_inv_inv {α : Rational} (hα : α ≠ 0) : (α⁻¹)⁻¹ = α := by
  have hInvNe : α⁻¹ ≠ 0 := by
    intro h0
    have h1 := Rat.Fraction.Field.mul_inv_cancel α hα
    rw [h0, mul_zero] at h1
    exact (by decide +kernel : (0 : Rational) ≠ 1) h1
  apply Rat.Fraction.Field.mul_right_cancel_of_ne hInvNe
  rw [Rat.Fraction.Field.inv_mul_cancel α⁻¹ hInvNe, Rat.Fraction.Field.mul_inv_cancel α hα]

private theorem rat_pow_sub_cancel {α : Rational} (hα : α ≠ 0) (a b : Nat) :
    α ^ a * (α⁻¹) ^ b =
      if b ≤ a then α ^ (a - b) else (α⁻¹) ^ (b - a) := by
  by_cases h : b ≤ a
  · rw [ite_eq_left h]
    have heq : a = (a - b) + b := by omega0
    rw [heq, rat_pow_add]
    have hSub : (a - b) + b - b = a - b := by omega0
    rw [hSub]
    let p := α ^ (a - b)
    let q := α ^ b
    let qi := (α⁻¹) ^ b
    have hr : p * q * qi = p * (q * qi) := by ring0
    rw [hr, rat_pow_mul_inv_pow hα b]; ring0
  · rw [ite_eq_right h]
    have heq : b = (b - a) + a := by omega0
    rw [heq, rat_pow_add]
    have hSub : (b - a) + a - a = b - a := by omega0
    rw [hSub]
    let p := α ^ a
    let q := (α⁻¹) ^ (b - a)
    let r := (α⁻¹) ^ a
    have hr : p * (q * r) = q * (p * r) := by ring0
    rw [hr, rat_pow_mul_inv_pow hα a]; ring0

/-- `ratIntPow α 0 = 1`. -/
theorem ratIntPow_zero (α : Rational) : ratIntPow α 0 = 1 := rfl

/-- Negating the exponent inverts the base: `ratIntPow α (-k) = ratIntPow α⁻¹ k` for `α ≠ 0`. -/
theorem ratIntPow_neg {α : Rational} (hα : α ≠ 0) :
    ∀ k : Int, ratIntPow α (-k) = ratIntPow α⁻¹ k
  | .ofNat 0 => rfl
  | .ofNat (m + 1) => rfl
  | .negSucc m => by
      change α ^ (m + 1) = ((α⁻¹)⁻¹) ^ (m + 1)
      rw [rat_inv_inv hα]

/-- Exact group homomorphism law: `ratIntPow α (a + b) = ratIntPow α a * ratIntPow α b` (`α ≠ 0`). -/
theorem ratIntPow_add {α : Rational} (hα : α ≠ 0) (a b : Int) :
    ratIntPow α (a + b) = ratIntPow α a * ratIntPow α b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat k =>
          change α ^ (m + k) = α ^ m * α ^ k
          exact rat_pow_add α m k
      | negSucc k =>
          change ratIntPow α ((m : Int) + Int.negSucc k) = α ^ m * (α⁻¹) ^ (k + 1)
          rw [rat_pow_sub_cancel hα m (k + 1)]
          by_cases h : k + 1 ≤ m
          · rw [ite_eq_left h]
            have heq : (m : Int) + Int.negSucc k = Int.ofNat (m - (k + 1)) := by
              change (m : Int) + Int.negSucc k = ((m - (k + 1) : Nat) : Int)
              omega0
            rw [heq]; rfl
          · rw [ite_eq_right h]
            have heq : (m : Int) + Int.negSucc k = Int.negSucc (k - m) := by omega0
            have hSub : k + 1 - m = (k - m) + 1 := by omega0
            rw [heq, hSub]; rfl
  | negSucc m =>
      cases b with
      | ofNat k =>
          change ratIntPow α (Int.negSucc m + (k : Int)) = (α⁻¹) ^ (m + 1) * α ^ k
          have hComm : (α⁻¹) ^ (m + 1) * α ^ k = α ^ k * (α⁻¹) ^ (m + 1) := mul_comm _ _
          rw [hComm, rat_pow_sub_cancel hα k (m + 1)]
          by_cases h : m + 1 ≤ k
          · rw [ite_eq_left h]
            have heq : Int.negSucc m + (k : Int) = Int.ofNat (k - (m + 1)) := by
              change Int.negSucc m + (k : Int) = ((k - (m + 1) : Nat) : Int)
              omega0
            rw [heq]; rfl
          · rw [ite_eq_right h]
            have heq : Int.negSucc m + (k : Int) = Int.negSucc (m - k) := by omega0
            have hSub : m + 1 - k = (m - k) + 1 := by omega0
            rw [heq, hSub]; rfl
      | negSucc k =>
          have heq : Int.negSucc m + Int.negSucc k = Int.negSucc (m + k + 1) := by omega0
          rw [heq]
          change (α⁻¹) ^ (m + k + 1 + 1) = (α⁻¹) ^ (m + 1) * (α⁻¹) ^ (k + 1)
          have hAdd : m + k + 1 + 1 = (m + 1) + (k + 1) := by omega0
          rw [hAdd]
          exact rat_pow_add α⁻¹ (m + 1) (k + 1)

/-- Elementary squared-difference bound for `1 ≤ α` and `|d| ≤ R`:
`(ratIntPow α d - 1) ^ 2 ≤ (α ^ R - 1) ^ 2` and `(ratIntPow α⁻¹ d - 1) ^ 2 ≤ (α ^ R - 1) ^ 2`. -/
theorem ratIntPow_sub_one_sq_le {α : Rational} (hα : 1 ≤ α) {R : Nat} {d : Int}
    (hd : d.natAbs ≤ R) :
    (ratIntPow α d - 1) ^ 2 ≤ (α ^ R - 1) ^ 2 := by
  have hαPos : 0 < α := (by decide +kernel : (0 : Rational) < 1).trans_le hα
  have hPowGe1 : ∀ m : Nat, 1 ≤ α ^ m := by
    intro m
    induction m with
    | zero => exact Basic.le_refl 1
    | succ k ih =>
        change 1 ≤ α ^ k * α
        have hm := mul_le_mul_direct ih hα (by decide +kernel : (0 : Rational) ≤ 1)
          ((by decide +kernel : (0 : Rational) ≤ 1).trans ih)
        rw [one_mul] at hm; exact hm
  have hPowMono : ∀ {a b : Nat}, a ≤ b → α ^ a ≤ α ^ b := by
    intro a b hab
    have hAux : ∀ k : Nat, α ^ a ≤ α ^ (a + k) := by
      intro k
      induction k with
      | zero => exact Basic.le_refl (α ^ a)
      | succ j ih =>
          change α ^ a ≤ α ^ (a + j) * α
          have hNn : 0 ≤ α ^ (a + j) := (by decide +kernel : (0 : Rational) ≤ 1).trans (hPowGe1 _)
          have hm := mul_le_mul_of_nonneg_left_direct hα hNn
          rw [mul_one] at hm
          exact ih.trans hm
    have heq : b = a + (b - a) := by omega0
    rw [heq]; exact hAux (b - a)
  have hInvLe1 : α⁻¹ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right_direct hα (inv_pos_direct hαPos).le
    rw [one_mul, Rat.Fraction.Field.mul_inv_cancel α hαPos.ne'] at h1
    exact h1
  have hInvNn : 0 ≤ α⁻¹ := (inv_pos_direct hαPos).le
  have hInvPowLe1 : ∀ m : Nat, 0 ≤ (α⁻¹) ^ m ∧ (α⁻¹) ^ m ≤ 1 := by
    intro m
    induction m with
    | zero => exact ⟨by change (0 : Rational) ≤ 1; decide +kernel, Basic.le_refl 1⟩
    | succ k ih =>
        constructor
        · exact mul_nonneg_direct ih.1 hInvNn
        · have hm := mul_le_mul_direct ih.2 hInvLe1 hInvNn (by decide +kernel)
          rw [one_mul] at hm; exact hm
  cases d with
  | ofNat m =>
      have hmLe : m ≤ R := hd
      have h1 : α ^ m - 1 ≤ α ^ R - 1 :=
        add_le_add_right_direct (hPowMono hmLe) (-1)
      have hNn : 0 ≤ α ^ m - 1 := sub_nonneg_direct (hPowGe1 m)
      have hSq := mul_le_mul_direct h1 h1 hNn (hNn.trans h1)
      have hL : (α ^ m - 1) ^ 2 = (α ^ m - 1) * (α ^ m - 1) := by ring0
      have hR : (α ^ R - 1) ^ 2 = (α ^ R - 1) * (α ^ R - 1) := by ring0
      change (α ^ m - 1) ^ 2 ≤ (α ^ R - 1) ^ 2
      rw [hL, hR]; exact hSq
  | negSucc m =>
      have hmLe : m + 1 ≤ R := hd
      let p := (α⁻¹) ^ (m + 1)
      let q := α ^ (m + 1)
      have hpq : q * p = 1 := rat_pow_mul_inv_pow hαPos.ne' (m + 1)
      have hpLe1 : p ≤ 1 := (hInvPowLe1 (m + 1)).2
      have hpNn : 0 ≤ p := (hInvPowLe1 (m + 1)).1
      have h1mpNn : 0 ≤ 1 - p := sub_nonneg_direct hpLe1
      have h1mpLe : 1 - p ≤ q - 1 := by
        have hSub : (q - 1) - (1 - p) = (q - 1) * (1 - p) := by
          have hr : (q - 1) * (1 - p) = q - 1 - q * p + p := by ring0
          rw [hr, hpq]; ring0
        have hProdNn : 0 ≤ (q - 1) * (1 - p) :=
          mul_nonneg_direct (sub_nonneg_direct (hPowGe1 (m + 1))) h1mpNn
        rw [← hSub] at hProdNn
        have hAdd := add_le_add_right_direct hProdNn (1 - p)
        have hL0 : (0 : Rational) + (1 - p) = 1 - p := by ring0
        have hR0 : (q - 1) - (1 - p) + (1 - p) = q - 1 := by ring0
        rw [hL0, hR0] at hAdd; exact hAdd
      have hqLeR : q - 1 ≤ α ^ R - 1 := add_le_add_right_direct (hPowMono hmLe) (-1)
      have hBound : 1 - p ≤ α ^ R - 1 := h1mpLe.trans hqLeR
      have hSq := mul_le_mul_direct hBound hBound h1mpNn (h1mpNn.trans hBound)
      have hL : (p - 1) ^ 2 = (1 - p) * (1 - p) := by ring0
      have hR : (α ^ R - 1) ^ 2 = (α ^ R - 1) * (α ^ R - 1) := by ring0
      change (p - 1) ^ 2 ≤ (α ^ R - 1) ^ 2
      rw [hL, hR]; exact hSq

/-! ## Section 2: Rational exponential-weight conjugation `weightConjugate` -/

/-- Exact rational exponential-weight similarity transform `D_α A D_α⁻¹`:
scales block `(x, y)` of an `(L * n) × (L * n)` matrix `A` by `α^{x - y}`. -/
@[expose] def weightConjugate (L n : Nat) (α : Rational)
    (A : SquareMatrix Canonical (L * n)) : SquareMatrix Canonical (L * n) :=
  matrixOfFn fun i j =>
    (⟨ratIntPow α ((siteOf i).val - (siteOf j).val), 0⟩ : Canonical) * A i j

/-- Block entry lookup for `weightConjugate`. -/
theorem weightConjugate_apply {L n : Nat} (α : Rational) (A : SquareMatrix Canonical (L * n))
    (x y : Fin L) (a b : Fin n) :
    weightConjugate L n α A (blockIdx n x a) (blockIdx n y b) =
      (⟨ratIntPow α ((x.val : Int) - (y.val : Int)), 0⟩ : Canonical) *
        A (blockIdx n x a) (blockIdx n y b) := by
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  unfold weightConjugate
  rw [matrixOfFn_apply, siteOf_blockIdx hn x a, siteOf_blockIdx hn y b]

/-- `weightConjugate` preserves scalar multiples of the identity (`D_α (c I) D_α⁻¹ = c I`). -/
theorem weightConjugate_scaleIdentity {L n : Nat} (α : Rational) (c : Canonical) :
    weightConjugate L n α (scaleIdentity c) = scaleIdentity c := by
  apply matrix_ext
  intro i j
  unfold weightConjugate
  rw [matrixOfFn_apply, scaleIdentity_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl]
    have h0 : ((siteOf i).val : Int) - ((siteOf i).val : Int) = 0 := by omega0
    rw [h0, ratIntPow_zero]; change (1 : Canonical) * c = c; ring0
  · rw [ite_eq_right h]; ring0

/-- `weightConjugate` preserves matrix addition. -/
theorem weightConjugate_add {L n : Nat} (α : Rational) (A B : SquareMatrix Canonical (L * n)) :
    weightConjugate L n α (add A B) =
      add (weightConjugate L n α A) (weightConjugate L n α B) := by
  apply matrix_ext
  intro i j
  unfold weightConjugate
  rw [matAdd_apply, matrixOfFn_apply, matrixOfFn_apply, matrixOfFn_apply, matAdd_apply]; ring0

/-- `weightConjugate` preserves scalar matrix multiplication. -/
theorem weightConjugate_scale {L n : Nat} (α : Rational) (c : Canonical)
    (A : SquareMatrix Canonical (L * n)) :
    weightConjugate L n α (scale c A) = scale c (weightConjugate L n α A) := by
  apply matrix_ext
  intro i j
  unfold weightConjugate
  rw [scale_apply, matrixOfFn_apply, matrixOfFn_apply, scale_apply]; ring0

/-- Exact algebra-homomorphism law: `D_α (A B) D_α⁻¹ = (D_α A D_α⁻¹)(D_α B D_α⁻¹)` for `α ≠ 0`. -/
theorem weightConjugate_mul {L n : Nat} {α : Rational} (hα : α ≠ 0)
    (A B : SquareMatrix Canonical (L * n)) :
    weightConjugate L n α (mul A B) =
      mul (weightConjugate L n α A) (weightConjugate L n α B) := by
  apply matrix_ext
  intro i j
  unfold weightConjugate
  rw [matrixOfFn_apply, matMul_apply, matMul_apply, ← sumFin_mul_left]
  apply sumFin_congr
  intro k
  rw [matrixOfFn_apply, matrixOfFn_apply]
  have hExp : ((siteOf i).val : Int) - ((siteOf j).val : Int) =
      (((siteOf i).val : Int) - ((siteOf k).val : Int)) +
      (((siteOf k).val : Int) - ((siteOf j).val : Int)) := by omega0
  have hPow := ratIntPow_add hα (((siteOf i).val : Int) - ((siteOf k).val : Int))
    (((siteOf k).val : Int) - ((siteOf j).val : Int))
  rw [← hExp] at hPow
  have hRealMul : (⟨ratIntPow α (((siteOf i).val : Int) - ((siteOf j).val : Int)), 0⟩ : Canonical) =
      (⟨ratIntPow α (((siteOf i).val : Int) - ((siteOf k).val : Int)), 0⟩ : Canonical) *
      (⟨ratIntPow α (((siteOf k).val : Int) - ((siteOf j).val : Int)), 0⟩ : Canonical) := by
    apply Gaussian.Basic.ext
    · change ratIntPow α _ = ratIntPow α _ * ratIntPow α _ - 0 * 0
      rw [hPow]; ring0
    · change (0 : Rational) = ratIntPow α _ * 0 + 0 * ratIntPow α _
      ring0
  rw [hRealMul]; ring0

/-- Exact inverse preservation: if `A R = I`, then `(D_α A D_α⁻¹)(D_α R D_α⁻¹) = I`. -/
theorem weightConjugate_inv {L n : Nat} {α : Rational} (hα : α ≠ 0)
    {A R : SquareMatrix Canonical (L * n)} (hInv : mul A R = scaleIdentity 1) :
    mul (weightConjugate L n α A) (weightConjugate L n α R) = scaleIdentity 1 := by
  rw [← weightConjugate_mul hα A R, hInv, weightConjugate_scaleIdentity]

/-! ## Section 3: Purely rational Combes–Thomas resolvent geometric decay theorem -/

/-- Block-bandedness predicate of hopping range `R` for an `(L * n) × (L * n)` matrix `A`. -/
@[expose] def IsBlockBanded (L n R : Nat) (A : SquareMatrix Canonical (L * n)) : Prop :=
  ∀ i j : Fin (L * n), R < (((siteOf j).val : Int) - ((siteOf i).val : Int)).natAbs → A i j = 0

private theorem natAbs_neg_direct : ∀ d : Int, (-d).natAbs = d.natAbs
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc _ => rfl
/-- Every finite-width strip Hamiltonian `stripMatrix H L z₂` is `IsBlockBanded` with range
`hoppingRange H`. -/
theorem stripMatrix_isBlockBanded {n : Nat} (H : Purelib.Topology.Chern.BlochSymbol.Symbol n)
    (L : Nat) (z₂ : Canonical) :
    IsBlockBanded L n (hoppingRange H) (stripMatrix H L z₂) := by
  intro i j hFar
  by_cases hn : 0 < n
  · have hi := (blockIdx_site_band hn i).symm
    have hj := (blockIdx_site_band hn j).symm
    rw [hi, hj]
    exact stripMatrix_banded H L z₂ (siteOf i) (siteOf j) (bandOf hn i) (bandOf hn j) hFar
  · have h0 : n = 0 := by omega0
    have hlt : i.val < L * 0 := h0 ▸ i.isLt
    rw [Nat.mul_zero] at hlt
    exact False.elim (Nat.not_lt_zero _ hlt)

/-- **Banded conjugation perturbation bound:** for any `R`-banded matrix `A` and any `1 ≤ α`,
both `D_α A D_α⁻¹ - A` and `D_{α⁻¹} A D_{α⁻¹}⁻¹ - A` have squared Frobenius norm at most
`(α ^ R - 1) ^ 2 * Norm.matrix A`! -/
theorem weightConjugate_diff_matrix_le {L n R : Nat} {α : Rational} (hα : 1 ≤ α)
    {A : SquareMatrix Canonical (L * n)} (hBand : IsBlockBanded L n R A) :
    matrix (add (weightConjugate L n α A) (neg A)) ≤ (α ^ R - 1) ^ 2 * matrix A ∧
    matrix (add (weightConjugate L n α⁻¹ A) (neg A)) ≤ (α ^ R - 1) ^ 2 * matrix A := by
  have hαPos : 0 < α := (by decide +kernel : (0 : Rational) < 1).trans_le hα
  have hCore : ∀ (β : Rational),
      (∀ d : Int, d.natAbs ≤ R → (ratIntPow β d - 1) ^ 2 ≤ (α ^ R - 1) ^ 2) →
      matrix (add (weightConjugate L n β A) (neg A)) ≤ (α ^ R - 1) ^ 2 * matrix A := by
    intro β hβ
    unfold matrix
    rw [← sumFin_mul_left]
    apply sumFin_le
    intro i
    unfold vector
    rw [← sumFin_mul_left]
    apply sumFin_le
    intro j
    rw [matAdd_apply, matNeg_apply]
    unfold weightConjugate
    rw [matrixOfFn_apply]
    have hFactor :
        (⟨ratIntPow β (((siteOf i).val : Int) - ((siteOf j).val : Int)), 0⟩ : Canonical) * A i j +
          -(A i j) =
        (⟨ratIntPow β (((siteOf i).val : Int) - ((siteOf j).val : Int)) - 1, 0⟩ : Canonical) *
          A i j := by
      apply Gaussian.Basic.ext
      · change (ratIntPow β _ * (A i j).re - 0 * (A i j).im) + -(A i j).re =
          (ratIntPow β _ - 1) * (A i j).re - 0 * (A i j).im
        ring0
      · change (ratIntPow β _ * (A i j).im + 0 * (A i j).re) + -(A i j).im =
          (ratIntPow β _ - 1) * (A i j).im + 0 * (A i j).re
        ring0
    rw [hFactor, normSq_mul]
    have hRealSq : normSq (⟨ratIntPow β (((siteOf i).val : Int) - ((siteOf j).val : Int)) - 1, 0⟩ :
        Canonical) =
        (ratIntPow β (((siteOf i).val : Int) - ((siteOf j).val : Int)) - 1) ^ 2 := by
      rw [normSq_eq_canonical]
      unfold Canonical.normSq
      change (ratIntPow β _ - 1) * (ratIntPow β _ - 1) + 0 * 0 = (ratIntPow β _ - 1) ^ 2
      ring0
    rw [hRealSq]
    by_cases hNear : (((siteOf j).val : Int) - ((siteOf i).val : Int)).natAbs ≤ R
    · have hSymDist : (((siteOf i).val : Int) - ((siteOf j).val : Int)).natAbs ≤ R := by
        have hEqAbs : (((siteOf i).val : Int) - ((siteOf j).val : Int)).natAbs =
            (((siteOf j).val : Int) - ((siteOf i).val : Int)).natAbs := by
          have hNeg : ((siteOf i).val : Int) - ((siteOf j).val : Int) =
              -(((siteOf j).val : Int) - ((siteOf i).val : Int)) := by omega0
          rw [hNeg, natAbs_neg_direct]
        rw [hEqAbs]; exact hNear
      exact mul_le_mul_of_nonneg_right_direct (hβ _ hSymDist) (normSq_nonneg _)
    · have hFar : R < (((siteOf j).val : Int) - ((siteOf i).val : Int)).natAbs :=
        Nat.lt_of_not_ge hNear
      rw [hBand i j hFar, normSq_zero, mul_zero, mul_zero]
  constructor
  · exact hCore α (fun d hd => ratIntPow_sub_one_sq_le hα hd)
  · refine hCore α⁻¹ (fun d hd => ?_)
    have hNeg := ratIntPow_neg hαPos.ne' d
    rw [← hNeg]
    have hAbs : (-d).natAbs ≤ R := by rw [natAbs_neg_direct]; exact hd
    exact ratIntPow_sub_one_sq_le hα hAbs

private theorem vector_sub_lower {m : Nat} (a b : Vec Canonical m) :
    vector a ≤ 2 * vector (vectorOfFn fun i => a i + b i) + 2 * vector b := by
  have hPt : ∀ i : Fin m, normSq (a i) ≤ 2 * normSq (a i + b i) + 2 * normSq (b i) := by
    intro i
    have hSplit : a i = (a i + b i) + (-b i) := by ring0
    have hW := normSq_add_le_parameter (weight := (1 : Rational)) (by decide +kernel)
      (a i + b i) (-b i)
    rw [← hSplit] at hW
    have hc1 : (1 : Rational) + 1 = 2 := by decide +kernel
    have hc2 : (2 : Rational) / 1 = 2 := by decide +kernel
    have hNegNorm : normSq (-b i) = normSq (b i) := by
      rw [normSq_eq_canonical, normSq_eq_canonical]
      unfold Canonical.normSq
      change (-(b i).re) * (-(b i).re) + (-(b i).im) * (-(b i).im) =
        (b i).re * (b i).re + (b i).im * (b i).im
      ring0
    rw [hc1, hc2, hNegNorm] at hW
    exact hW
  unfold vector
  have hS := sumFin_le hPt
  rw [sumFin_add, sumFin_mul_left, sumFin_mul_left] at hS
  have hCong : sumFin (fun i : Fin m => normSq (a i + b i)) =
      sumFin (fun i : Fin m => normSq (vectorOfFn (fun k => a k + b k) i)) :=
    sumFin_congr fun i => by rw [vectorOfFn_apply]
  rw [hCong] at hS
  exact hS

/-- **Weighted action-gap preservation (`weightConjugate_action_gap`):**
if `A` has squared action gap `g > 0` (`∀ v, g * ‖v‖² ≤ ‖A v‖²`) and the perturbation
`B := D_α A D_α⁻¹ - A` satisfies `∀ v, ‖B v‖² ≤ (g / 4) * ‖v‖²`, then `D_α A D_α⁻¹` retains
squared action gap `g / 4`! -/
theorem weightConjugate_action_gap {L n : Nat} {α g : Rational}
    {A : SquareMatrix Canonical (L * n)}
    (hGap : ∀ v : Vec Canonical (L * n), g * vector v ≤ vector (matrixVector A v))
    (hPert : ∀ v : Vec Canonical (L * n),
      vector (matrixVector (add (weightConjugate L n α A) (neg A)) v) ≤ (g / 4) * vector v) :
    ∀ v : Vec Canonical (L * n),
      (g / 4) * vector v ≤ vector (matrixVector (weightConjugate L n α A) v) := by
  intro v
  let B := add (weightConjugate L n α A) (neg A)
  have hSumVec : vectorOfFn (fun i => matrixVector A v i + matrixVector B v i) =
      matrixVector (weightConjugate L n α A) v := by
    apply vector_ext
    intro i
    rw [vectorOfFn_apply, matrixVector_apply, matrixVector_apply, matrixVector_apply, ← sumFin_add]
    apply sumFin_congr
    intro j
    dsimp only [B]
    rw [matAdd_apply, matNeg_apply]; ring0
  have hTri := vector_sub_lower (matrixVector A v) (matrixVector B v)
  rw [hSumVec] at hTri
  have h1 := (hGap v).trans hTri
  have h2 := add_le_add_direct (Basic.le_refl (2 * vector (matrixVector (weightConjugate L n α A) v)))
    (mul_le_mul_of_nonneg_left_direct (hPert v) (by decide +kernel : (0 : Rational) ≤ 2))
  have hComb := h1.trans h2
  have hSub := add_le_add_right_direct hComb (-(2 * ((g / 4) * vector v)))
  have hL : g * vector v + -(2 * ((g / 4) * vector v)) = 2 * ((g / 4) * vector v) := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    have h4 : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
    calc
      g * vector v + -(2 * (g * (4 : Rational)⁻¹ * vector v))
          = (4 * (4 : Rational)⁻¹) * (g * vector v) - 2 * (g * (4 : Rational)⁻¹ * vector v) := by
            rw [h4]; ring0
      _ = 2 * (g * (4 : Rational)⁻¹ * vector v) := by ring0
  have hR : 2 * vector (matrixVector (weightConjugate L n α A) v) +
      2 * ((g / 4) * vector v) + -(2 * ((g / 4) * vector v)) =
      2 * vector (matrixVector (weightConjugate L n α A) v) := by ring0
  rw [hL, hR] at hSub
  have hDiv := mul_le_mul_of_nonneg_left_direct hSub (by decide +kernel : (0 : Rational) ≤ 1 / 2)
  have h2c : ((1 : Rational) / 2) * 2 = 1 := by decide +kernel
  have hL2 : (1 / 2 : Rational) * (2 * ((g / 4) * vector v)) =
      (((1 : Rational) / 2) * 2) * ((g / 4) * vector v) := by ring0
  have hR2 : (1 / 2 : Rational) * (2 * vector (matrixVector (weightConjugate L n α A) v)) =
      (((1 : Rational) / 2) * 2) * vector (matrixVector (weightConjugate L n α A) v) := by ring0
  rw [hL2, hR2, h2c, one_mul, one_mul] at hDiv
  exact hDiv

/-- **Core weighted resolvent norm bound:** if `D_α A D_α⁻¹` retains action gap `g / 4 > 0`
and `A R = I`, then `‖(D_α R D_α⁻¹) v‖² ≤ (4 / g) * ‖v‖²` for every vector `v`! -/
theorem weightConjugate_resolvent_bound {L n : Nat} {α g : Rational} (hα : α ≠ 0) (hg : 0 < g)
    {A R : SquareMatrix Canonical (L * n)} (hInv : mul A R = scaleIdentity 1)
    (hWGap : ∀ v : Vec Canonical (L * n),
      (g / 4) * vector v ≤ vector (matrixVector (weightConjugate L n α A) v)) :
    ∀ v : Vec Canonical (L * n),
      vector (matrixVector (weightConjugate L n α R) v) ≤ (4 / g) * vector v := by
  intro v
  have hWInv := weightConjugate_inv hα hInv
  have hIdAct : matrixVector (weightConjugate L n α A)
      (matrixVector (weightConjugate L n α R) v) = v := by
    rw [← Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector_mul, hWInv]
    apply vector_ext
    intro i
    rw [Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector_scaleIdentity,
      vectorOfFn_apply, one_mul]
  have hStep := hWGap (matrixVector (weightConjugate L n α R) v)
  rw [hIdAct] at hStep
  have h4gPos : 0 < 4 / g := div_pos_direct (by decide +kernel) hg
  have hMul := mul_le_mul_of_nonneg_left_direct hStep h4gPos.le
  have hCancel : (4 / g) * (g / 4) = 1 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have h4c : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
    have hgc := Rat.Fraction.Field.mul_inv_cancel g hg.ne'
    calc
      4 * g⁻¹ * (g * (4 : Rational)⁻¹) = (4 * (4 : Rational)⁻¹) * (g * g⁻¹) := by ring0
      _ = 1 * 1 := by rw [h4c, hgc]
      _ = 1 := by ring0
  have hL : (4 / g) * ((g / 4) * vector (matrixVector (weightConjugate L n α R) v)) =
      ((4 / g) * (g / 4)) * vector (matrixVector (weightConjugate L n α R) v) := by ring0
  rw [hL, hCancel, one_mul] at hMul
  exact hMul

/-- Extract off-diagonal geometric entry decay from symmetric `α` and `α⁻¹` weighted operator
bounds `‖(D_β M D_β⁻¹) v‖² ≤ B * ‖v‖²`:
`normSq (M (blockIdx n x a) (blockIdx n y b)) ≤ B * (α⁻¹) ^ (2 * natDist x.val y.val)`! -/
theorem entry_geometric_decay_of_weighted_bounds {L n : Nat} {α B : Rational} (hα : 1 ≤ α)
    {M : SquareMatrix Canonical (L * n)}
    (hPos : ∀ v : Vec Canonical (L * n), vector (matrixVector (weightConjugate L n α M) v) ≤ B * vector v)
    (hNeg : ∀ v : Vec Canonical (L * n), vector (matrixVector (weightConjugate L n α⁻¹ M) v) ≤ B * vector v)
    (x y : Fin L) (a b : Fin n) :
    normSq (M (blockIdx n x a) (blockIdx n y b)) ≤
      B * (α⁻¹) ^ (2 * natDist x.val y.val) := by
  have hαPos : 0 < α := (by decide +kernel : (0 : Rational) < 1).trans_le hα
  let jIdx := blockIdx n y b
  let iIdx := blockIdx n x a
  let ej : Vec Canonical (L * n) := vectorOfFn fun k => if k = jIdx then 1 else 0
  have hEjNorm : vector ej = 1 := by
    unfold vector
    have hEq : sumFin (fun k : Fin (L * n) => normSq (ej k)) =
        sumFin (fun k : Fin (L * n) => if k = jIdx then (1 : Rational) else 0) := by
      apply sumFin_congr
      intro k
      dsimp only [ej]
      rw [vectorOfFn_apply]
      by_cases hk : k = jIdx
      · rw [ite_eq_left hk, ite_eq_left hk, normSq_one]
      · rw [ite_eq_right hk, ite_eq_right hk, normSq_zero]
    rw [hEq, sumFin_ite_eq jIdx (fun _ => (1 : Rational))]
  have hColEntry : ∀ (β : Rational),
      matrixVector (weightConjugate L n β M) ej iIdx =
        weightConjugate L n β M iIdx jIdx := by
    intro β
    rw [matrixVector_apply]
    have hEq : sumFin (fun k : Fin (L * n) => weightConjugate L n β M iIdx k * ej k) =
        sumFin (fun k : Fin (L * n) => if k = jIdx then weightConjugate L n β M iIdx k else 0) := by
      apply sumFin_congr
      intro k
      dsimp only [ej]
      rw [vectorOfFn_apply]
      by_cases hk : k = jIdx
      · rw [ite_eq_left hk, ite_eq_left hk, mul_one]
      · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
    rw [hEq, sumFin_ite_eq jIdx (fun k => weightConjugate L n β M iIdx k)]
  have hEntryBound : ∀ (β : Rational),
      (∀ v, vector (matrixVector (weightConjugate L n β M) v) ≤ B * vector v) →
      (ratIntPow β ((x.val : Int) - (y.val : Int))) ^ 2 * normSq (M iIdx jIdx) ≤ B := by
    intro β hB
    have hCoord := (coordinate_le_vector (matrixVector (weightConjugate L n β M) ej) iIdx).trans
      (hB ej)
    rw [hEjNorm, mul_one, hColEntry β] at hCoord
    dsimp only [iIdx, jIdx] at hCoord ⊢
    rw [weightConjugate_apply, normSq_mul] at hCoord
    have hSq : normSq (⟨ratIntPow β ((x.val : Int) - (y.val : Int)), 0⟩ : Canonical) =
        (ratIntPow β ((x.val : Int) - (y.val : Int))) ^ 2 := by
      rw [normSq_eq_canonical]
      unfold Canonical.normSq
      change ratIntPow β _ * ratIntPow β _ + 0 * 0 = (ratIntPow β _) ^ 2
      ring0
    rw [hSq] at hCoord
    exact hCoord
  have hInvPowNn : ∀ k : Nat, 0 ≤ (α⁻¹) ^ k := by
    intro k
    induction k with
    | zero => change (0 : Rational) ≤ 1; decide +kernel
    | succ m ih => exact mul_nonneg_direct ih (inv_pos_direct hαPos).le
  have hPow2 : ∀ d : Nat, (α ^ d) ^ 2 * (α⁻¹) ^ (2 * d) = 1 := by
    intro d
    have h2d : 2 * d = d + d := by omega0
    rw [h2d, rat_pow_add]
    let a := α ^ d
    let b := (α⁻¹) ^ d
    have hab : a * b = 1 := rat_pow_mul_inv_pow hαPos.ne' d
    calc
      a ^ 2 * (b * b) = (a * b) * (a * b) := by ring0
      _ = 1 * 1 := by rw [hab]
      _ = 1 := by ring0
  unfold natDist
  by_cases hxy : y.val ≤ x.val
  · rw [ite_eq_left hxy]
    have hB := hEntryBound α hPos
    have hDiff : (x.val : Int) - (y.val : Int) = Int.ofNat (x.val - y.val) := by
      change (x.val : Int) - (y.val : Int) = ((x.val - y.val : Nat) : Int); omega0
    rw [hDiff] at hB
    change (α ^ (x.val - y.val)) ^ 2 * normSq (M iIdx jIdx) ≤ B at hB
    have hMul := mul_le_mul_of_nonneg_right_direct hB (hInvPowNn (2 * (x.val - y.val)))
    let c := (α ^ (x.val - y.val)) ^ 2
    let ci := (α⁻¹) ^ (2 * (x.val - y.val))
    have hL : c * normSq (M iIdx jIdx) * ci = (c * ci) * normSq (M iIdx jIdx) := by ring0
    rw [hL, hPow2 (x.val - y.val), one_mul] at hMul
    exact hMul
  · rw [ite_eq_right hxy]
    have hB := hEntryBound α⁻¹ hNeg
    have hDiff : (x.val : Int) - (y.val : Int) = Int.negSucc (y.val - x.val - 1) := by omega0
    rw [hDiff] at hB
    change ((α⁻¹)⁻¹ ^ ((y.val - x.val - 1) + 1)) ^ 2 * normSq (M iIdx jIdx) ≤ B at hB
    have hSub1 : (y.val - x.val - 1) + 1 = y.val - x.val := by omega0
    rw [rat_inv_inv hαPos.ne', hSub1] at hB
    have hMul := mul_le_mul_of_nonneg_right_direct hB (hInvPowNn (2 * (y.val - x.val)))
    let c := (α ^ (y.val - x.val)) ^ 2
    let ci := (α⁻¹) ^ (2 * (y.val - x.val))
    have hL : c * normSq (M iIdx jIdx) * ci = (c * ci) * normSq (M iIdx jIdx) := by ring0
    rw [hL, hPow2 (y.val - x.val), one_mul] at hMul
    exact hMul

/-! ## Section 4: Explicit rational Combes–Thomas decay parameter `combesThomasAlpha` -/

/-- Elementary rational binomial upper bound: for `0 ≤ η ≤ 1` and any `R : Nat`,
`(1 + η) ^ R - 1 ≤ (((2 ^ R : Nat) : Rational) - 1) * η`! -/
theorem one_add_pow_sub_one_le {η : Rational} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∀ R : Nat, (1 + η) ^ R - 1 ≤ (((2 ^ R : Nat) : Rational) - 1) * η
  | 0 => by
      change (1 : Rational) - 1 ≤ (((1 : Nat) : Rational) - 1) * η
      have h1 : ((1 : Nat) : Rational) = 1 := by decide +kernel
      rw [h1]
      have hL : (1 : Rational) - 1 = 0 := by ring0
      rw [hL, zero_mul]
  | R + 1 => by
      have ih := one_add_pow_sub_one_le hη0 hη1 R
      have h1ηLe2 : 1 + η ≤ 2 := by
        have h := add_le_add_direct (Basic.le_refl (1 : Rational)) hη1
        have h2 : (1 : Rational) + 1 = 2 := by decide +kernel
        rw [h2] at h; exact h
      have h1ηNn : 0 ≤ 1 + η := by
        have h := add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1) hη0
        have h0 : (0 : Rational) + 0 = 0 := by ring0
        rw [h0] at h; exact h
      have hPowNn : 0 ≤ (1 + η) ^ R - 1 := by
        have hGe1 : 1 ≤ (1 + η) ^ R := by
          clear ih
          induction R with
          | zero => exact Basic.le_refl 1
          | succ k ihk =>
              have h1ηGe1 : 1 ≤ 1 + η := by
                have h := add_le_add_direct (Basic.le_refl (1 : Rational)) hη0
                have hL : (1 : Rational) + 0 = 1 := by ring0
                rw [hL] at h; exact h
              have hm := mul_le_mul_direct ihk h1ηGe1 (by decide +kernel : (0 : Rational) ≤ 1)
                ((by decide +kernel : (0 : Rational) ≤ 1).trans ihk)
              rw [one_mul] at hm; exact hm
        exact sub_nonneg_direct hGe1
      have hSplit : (1 + η) ^ (R + 1) - 1 = ((1 + η) ^ R - 1) * (1 + η) + η := by
        have hAlg : ∀ p : Rational, p * (1 + η) - 1 = (p - 1) * (1 + η) + η := fun p => by ring0
        exact hAlg ((1 + η) ^ R)
      rw [hSplit]
      have h1 := mul_le_mul_direct ih h1ηLe2 h1ηNn (hPowNn.trans ih)
      have h2 := add_le_add_right_direct h1 η
      have hPow2 : ((2 ^ (R + 1) : Nat) : Rational) = 2 * ((2 ^ R : Nat) : Rational) := by
        have hNat : 2 ^ (R + 1) = 2 ^ R + 2 ^ R := by
          change 2 ^ R * 2 = 2 ^ R + 2 ^ R
          rw [Nat.mul_succ, Nat.mul_one]
        rw [hNat, Rat.Fraction.Cast.natCast_add_direct]; ring0
      have hEq : (((2 ^ R : Nat) : Rational) - 1) * η * 2 + η =
          (((2 ^ (R + 1) : Nat) : Rational) - 1) * η := by
        rw [hPow2]; ring0
      rw [hEq] at h2
      exact h2

/-- Explicit positive rational Combes–Thomas increment `η ∈ (0, 1]` chosen directly from
strip size `L * n`, hopping range `R`, squared gap `g > 0`, and matrix norm `M ≥ 0`. -/
@[expose] def combesThomasEta (L n R : Nat) (g M : Rational) : Rational :=
  let c : Rational := ((2 ^ R : Nat) : Rational)
  let scaleDen : Rational := 4 * ((L * n : Nat) : Rational) * M * (c * c) + 4 + g
  g / scaleDen

/-- Explicit rational Combes–Thomas weight `α = 1 + η > 1` with zero `exp` and zero `√`. -/
@[expose] def combesThomasAlpha (L n R : Nat) (g M : Rational) : Rational :=
  1 + combesThomasEta L n R g M

/-- `0 < combesThomasEta L n R g M ≤ 1` whenever `0 < g` and `0 ≤ M`. -/
theorem combesThomasEta_bounds (L n R : Nat) {g M : Rational} (hg : 0 < g) (hM : 0 ≤ M) :
    0 < combesThomasEta L n R g M ∧ combesThomasEta L n R g M ≤ 1 := by
  let c : Rational := ((2 ^ R : Nat) : Rational)
  have hLnNn : (0 : Rational) ≤ ((L * n : Nat) : Rational) := by
    cases h : L * n with
    | zero => decide +kernel
    | succ m => exact (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos m)).le
  have hcSqNn : 0 ≤ c * c := by
    have h := sq_nonneg_direct c
    have heq : c ^ 2 = c * c := by ring0
    rw [heq] at h; exact h
  have hTermNn : 0 ≤ 4 * ((L * n : Nat) : Rational) * M * (c * c) :=
    mul_nonneg_direct (mul_nonneg_direct (mul_nonneg_direct (by decide +kernel) hLnNn) hM) hcSqNn
  have hDenGeG : g < 4 * ((L * n : Nat) : Rational) * M * (c * c) + 4 + g := by
    have h4Pos : (0 : Rational) < 4 := by decide +kernel
    have hPos : 0 < 4 * ((L * n : Nat) : Rational) * M * (c * c) + 4 :=
      add_pos_of_nonneg_of_pos_direct hTermNn h4Pos
    have h := add_lt_add_right_direct hPos g
    have hL : (0 : Rational) + g = g := by ring0
    rw [hL] at h; exact h
  have hDenPos : 0 < 4 * ((L * n : Nat) : Rational) * M * (c * c) + 4 + g :=
    hg.trans hDenGeG
  constructor
  · exact div_pos_direct hg hDenPos
  · unfold combesThomasEta
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hm := mul_le_mul_of_nonneg_right_direct hDenGeG.le (inv_pos_direct hDenPos).le
    rw [Rat.Fraction.Field.mul_inv_cancel _ hDenPos.ne'] at hm
    exact hm

/-- `1 < combesThomasAlpha L n R g M` whenever `0 < g` and `0 ≤ M`. -/
theorem one_lt_combesThomasAlpha (L n R : Nat) {g M : Rational} (hg : 0 < g) (hM : 0 ≤ M) :
    1 < combesThomasAlpha L n R g M := by
  have hηPos := (combesThomasEta_bounds L n R hg hM).1
  unfold combesThomasAlpha
  have h := add_lt_add_right_direct hηPos 1
  have hL : (0 : Rational) + 1 = 1 := by ring0
  have hR : combesThomasEta L n R g M + 1 = 1 + combesThomasEta L n R g M := by ring0
  rw [hL, hR] at h
  exact h

/-- **Purely rational Combes–Thomas resolvent decay theorem:**
for any `R`-banded `(L * n) × (L * n)` matrix `A` with squared spectral gap `g > 0`
(`∀ v, g * ‖v‖² ≤ ‖A v‖²`) and exact rational inverse `S` (`A S = I`), setting the explicit
rational weight `α := combesThomasAlpha L n R g (Norm.matrix A) > 1` (zero `exp`, zero `√`),
every matrix entry of `S` satisfies the exact geometric decay law:
`normSq (S (blockIdx n x a) (blockIdx n y b)) ≤ (4 / g) * (α⁻¹) ^ (2 * natDist x.val y.val)`. -/
theorem combesThomas_resolvent_decay {L n R : Nat} {g : Rational} (hg : 0 < g)
    {A S : SquareMatrix Canonical (L * n)} (hBand : IsBlockBanded L n R A)
    (hGap : ∀ v : Vec Canonical (L * n), g * vector v ≤ vector (matrixVector A v))
    (hInv : mul A S = scaleIdentity 1) :
    let α := combesThomasAlpha L n R g (matrix A)
    1 < α ∧
    (∀ v : Vec Canonical (L * n),
      vector (matrixVector (weightConjugate L n α S) v) ≤ (4 / g) * vector v) ∧
    (∀ v : Vec Canonical (L * n),
      vector (matrixVector (weightConjugate L n α⁻¹ S) v) ≤ (4 / g) * vector v) ∧
    (∀ (x y : Fin L) (a b : Fin n),
      normSq (S (blockIdx n x a) (blockIdx n y b)) ≤
        (4 / g) * (α⁻¹) ^ (2 * natDist x.val y.val)) := by
  intro α
  let M := matrix A
  have hM : 0 ≤ M := matrix_nonnegative A
  have ⟨hηPos, hηLe1⟩ := combesThomasEta_bounds L n R hg hM
  have hαGt1 : 1 < α := one_lt_combesThomasAlpha L n R hg hM
  have hαPos : 0 < α := (by decide +kernel : (0 : Rational) < 1).trans hαGt1
  have hαInvNe : α⁻¹ ≠ 0 := (inv_pos_direct hαPos).ne'
  let c : Rational := ((2 ^ R : Nat) : Rational)
  let η := combesThomasEta L n R g M
  have hAlphaDiffLe : (α ^ R - 1) ^ 2 ≤ (c * c) * η := by
    have h1 := one_add_pow_sub_one_le hηPos.le hηLe1 R
    have hCSubLe : c - 1 ≤ c := by
      have h := add_le_add_direct (Basic.le_refl c) (by decide +kernel : (-1 : Rational) ≤ 0)
      have hL : c + (-1 : Rational) = c - 1 := by ring0
      have hR : c + 0 = c := by ring0
      rw [hL, hR] at h; exact h
    have hPowNn : 0 ≤ α ^ R - 1 := by
      have hGe1 : ∀ m : Nat, 1 ≤ α ^ m := by
        intro m
        induction m with
        | zero => exact Basic.le_refl 1
        | succ k ih =>
            have hm := mul_le_mul_direct ih hαGt1.le (by decide +kernel : (0 : Rational) ≤ 1)
              ((by decide +kernel : (0 : Rational) ≤ 1).trans ih)
            rw [one_mul] at hm; exact hm
      exact sub_nonneg_direct (hGe1 R)
    have hBound : α ^ R - 1 ≤ c * η :=
      h1.trans (mul_le_mul_of_nonneg_right_direct hCSubLe hηPos.le)
    have hSq := mul_le_mul_direct hBound hBound hPowNn (hPowNn.trans hBound)
    have hηSqLe : η * η ≤ η := by
      have hm := mul_le_mul_of_nonneg_left_direct hηLe1 hηPos.le
      rw [mul_one] at hm; exact hm
    have hcSqNn : 0 ≤ c * c := by
      have h := sq_nonneg_direct c
      have heq : c ^ 2 = c * c := by ring0
      rw [heq] at h; exact h
    have hEqL : (α ^ R - 1) ^ 2 = (α ^ R - 1) * (α ^ R - 1) := by ring0
    have hEqM : (c * η) * (c * η) = (c * c) * (η * η) := by ring0
    rw [hEqL]
    exact hSq.trans (by rw [hEqM]; exact mul_le_mul_of_nonneg_left_direct hηSqLe hcSqNn)
  have hOpCoeffLe : ((L * n : Nat) : Rational) * ((α ^ R - 1) ^ 2 * M) ≤ g / 4 := by
    have hLnNn : (0 : Rational) ≤ ((L * n : Nat) : Rational) := by
      cases h : L * n with
      | zero => decide +kernel
      | succ m => exact (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos m)).le
    have hStep1 : ((L * n : Nat) : Rational) * ((α ^ R - 1) ^ 2 * M) ≤
        ((L * n : Nat) : Rational) * (((c * c) * η) * M) :=
      mul_le_mul_of_nonneg_left_direct (mul_le_mul_of_nonneg_right_direct hAlphaDiffLe hM) hLnNn
    let den : Rational := 4 * ((L * n : Nat) : Rational) * M * (c * c) + 4 + g
    have hDenPos : 0 < den := by
      have hcSqNn : 0 ≤ c * c := by
        have h := sq_nonneg_direct c
        have heq : c ^ 2 = c * c := by ring0
        rw [heq] at h; exact h
      have hTermNn : 0 ≤ 4 * ((L * n : Nat) : Rational) * M * (c * c) :=
        mul_nonneg_direct (mul_nonneg_direct (mul_nonneg_direct (by decide +kernel) hLnNn) hM) hcSqNn
      exact hg.trans (by
        have hP := add_pos_of_nonneg_of_pos_direct hTermNn (by decide +kernel : (0 : Rational) < 4)
        have h := add_lt_add_right_direct hP g
        have hL : (0 : Rational) + g = g := by ring0
        rw [hL] at h; exact h)
    have h4KLeDen : 4 * ((L * n : Nat) : Rational) * M * (c * c) ≤ den := by
      have hPos : 0 ≤ 4 + g := (add_pos_of_pos_of_nonneg_direct (by decide +kernel : (0 : Rational) < 4) hg.le).le
      have h := add_le_add_direct (Basic.le_refl (4 * ((L * n : Nat) : Rational) * M * (c * c))) hPos
      have hL : 4 * ((L * n : Nat) : Rational) * M * (c * c) + 0 =
          4 * ((L * n : Nat) : Rational) * M * (c * c) := by ring0
      have hR : 4 * ((L * n : Nat) : Rational) * M * (c * c) + (4 + g) = den := by ring0
      rw [hL, hR] at h; exact h
    have hDivDen := mul_le_mul_of_nonneg_right_direct h4KLeDen (inv_pos_direct hDenPos).le
    rw [Rat.Fraction.Field.mul_inv_cancel _ hDenPos.ne'] at hDivDen
    have hMulG := mul_le_mul_of_nonneg_right_direct hDivDen
      (div_pos_direct hg (by decide +kernel : (0 : Rational) < 4)).le
    rw [one_mul] at hMulG
    have hRew : ((L * n : Nat) : Rational) * (((c * c) * η) * M) =
        4 * ((L * n : Nat) : Rational) * M * (c * c) * den⁻¹ * (g / 4) := by
      dsimp only [η, combesThomasEta]
      change ((L * n : Nat) : Rational) * (((c * c) * (g / den)) * M) = _
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h4c : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
      calc
        ((L * n : Nat) : Rational) * ((c * c * (g * den⁻¹)) * M)
            = (4 * (4 : Rational)⁻¹) * (((L * n : Nat) : Rational) * (c * c * (g * den⁻¹) * M)) := by
              rw [h4c]; ring0
        _ = 4 * ((L * n : Nat) : Rational) * M * (c * c) * den⁻¹ * (g * (4 : Rational)⁻¹) := by ring0
    rw [hRew] at hStep1
    exact hStep1.trans hMulG
  have ⟨hMatPos, hMatNeg⟩ := weightConjugate_diff_matrix_le hαGt1.le hBand
  have hPertPos : ∀ v : Vec Canonical (L * n),
      vector (matrixVector (add (weightConjugate L n α A) (neg A)) v) ≤ (g / 4) * vector v := by
    intro v
    have hMV := matrixVector_le (add (weightConjugate L n α A) (neg A)) v
    have hLnNn : (0 : Rational) ≤ ((L * n : Nat) : Rational) := by
      cases h : L * n with
      | zero => decide +kernel
      | succ m => exact (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos m)).le
    have hC1 := (mul_le_mul_of_nonneg_left_direct hMatPos hLnNn).trans hOpCoeffLe
    exact hMV.trans (mul_le_mul_of_nonneg_right_direct hC1 (vector_nonnegative v))
  have hPertNeg : ∀ v : Vec Canonical (L * n),
      vector (matrixVector (add (weightConjugate L n α⁻¹ A) (neg A)) v) ≤ (g / 4) * vector v := by
    intro v
    have hMV := matrixVector_le (add (weightConjugate L n α⁻¹ A) (neg A)) v
    have hLnNn : (0 : Rational) ≤ ((L * n : Nat) : Rational) := by
      cases h : L * n with
      | zero => decide +kernel
      | succ m => exact (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos m)).le
    have hC1 := (mul_le_mul_of_nonneg_left_direct hMatNeg hLnNn).trans hOpCoeffLe
    exact hMV.trans (mul_le_mul_of_nonneg_right_direct hC1 (vector_nonnegative v))
  have hWPos := weightConjugate_resolvent_bound hαPos.ne' hg hInv
    (weightConjugate_action_gap hGap hPertPos)
  have hWNeg := weightConjugate_resolvent_bound hαInvNe hg hInv
    (weightConjugate_action_gap hGap hPertNeg)
  exact ⟨hαGt1, hWPos, hWNeg,
    entry_geometric_decay_of_weighted_bounds hαGt1.le hWPos hWNeg⟩

/-! ## Section 5: Roberts matrix-sign iterates, spectral projections, and rational strip width -/

/-- Exact rational Roberts sign step `½ (S + S⁻¹)`. -/
@[expose] def robertsStepMat {m : Nat} (S SInv : SquareMatrix Canonical m) :
    SquareMatrix Canonical m :=
  scale ⟨1 / 2, 0⟩ (add S SInv)

/-- Exact rational approximate spectral projection `P = ½ (I - S)`. -/
@[expose] def approxProjMat {m : Nat} (S : SquareMatrix Canonical m) :
    SquareMatrix Canonical m :=
  scale ⟨1 / 2, 0⟩ (add (scaleIdentity 1) (neg S))

/-- `weightConjugate` commutes with the Roberts sign step:
`D_α (½ (S + S⁻¹)) D_α⁻¹ = ½ (D_α S D_α⁻¹ + D_α S⁻¹ D_α⁻¹)`. -/
theorem robertsStep_weightConjugate {L n : Nat} (α : Rational)
    (S SInv : SquareMatrix Canonical (L * n)) :
    weightConjugate L n α (robertsStepMat S SInv) =
      robertsStepMat (weightConjugate L n α S) (weightConjugate L n α SInv) := by
  unfold robertsStepMat
  rw [weightConjugate_scale, weightConjugate_add]

/-- `weightConjugate` commutes with the spectral projection `P = ½ (I - S)`. -/
theorem approxProj_weightConjugate {L n : Nat} (α : Rational)
    (S : SquareMatrix Canonical (L * n)) :
    weightConjugate L n α (approxProjMat S) =
      approxProjMat (weightConjugate L n α S) := by
  unfold approxProjMat
  rw [weightConjugate_scale, weightConjugate_add, weightConjugate_scaleIdentity]
  have hNeg : weightConjugate L n α (neg S) = neg (weightConjugate L n α S) := by
    apply matrix_ext
    intro i j
    unfold weightConjugate
    rw [matNeg_apply, matrixOfFn_apply, matrixOfFn_apply, matNeg_apply]; ring0
  rw [hNeg]

private theorem normSq_half_add_le (a b : Canonical) :
    normSq (⟨1 / 2, 0⟩ * (a + b)) ≤ (normSq a + normSq b) / 2 := by
  rw [normSq_mul]
  have hHalf : normSq (⟨1 / 2, 0⟩ : Canonical) = 1 / 4 := by decide +kernel
  rw [hHalf]
  have hW := normSq_add_le_parameter (weight := (1 : Rational)) (by decide +kernel) a b
  have hc1 : (1 : Rational) + 1 = 2 := by decide +kernel
  have hc2 : (2 : Rational) / 1 = 2 := by decide +kernel
  rw [hc1, hc2] at hW
  have hMul := mul_le_mul_of_nonneg_left_direct hW (by decide +kernel : (0 : Rational) ≤ 1 / 4)
  have hR : (1 / 4 : Rational) * (2 * normSq a + 2 * normSq b) = (normSq a + normSq b) / 2 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    have h42 : (1 / 4 : Rational) * 2 = (2 : Rational)⁻¹ := by decide +kernel
    calc
      (1 / 4 : Rational) * (2 * normSq a + 2 * normSq b)
          = ((1 / 4 : Rational) * 2) * (normSq a + normSq b) := by ring0
      _ = (2 : Rational)⁻¹ * (normSq a + normSq b) := by rw [h42]
      _ = (normSq a + normSq b) * (2 : Rational)⁻¹ := by ring0
  rw [hR] at hMul
  exact hMul

/-- Weighted operator bound propagation across one Roberts matrix-sign step:
if `‖(D_β S D_β⁻¹) v‖² ≤ B ‖v‖²` and `‖(D_β S⁻¹ D_β⁻¹) v‖² ≤ B' ‖v‖²`, then
`‖(D_β (robertsStepMat S SInv) D_β⁻¹) v‖² ≤ ((B + B') / 2) ‖v‖²`! -/
theorem robertsStep_weighted_bound {L n : Nat} {β B B' : Rational}
    {S SInv : SquareMatrix Canonical (L * n)}
    (hS : ∀ v : Vec Canonical (L * n), vector (matrixVector (weightConjugate L n β S) v) ≤ B * vector v)
    (hSInv : ∀ v : Vec Canonical (L * n), vector (matrixVector (weightConjugate L n β SInv) v) ≤ B' * vector v) :
    ∀ v : Vec Canonical (L * n),
      vector (matrixVector (weightConjugate L n β (robertsStepMat S SInv)) v) ≤
        ((B + B') / 2) * vector v := by
  intro v
  rw [robertsStep_weightConjugate]
  have hPt : ∀ i : Fin (L * n),
      normSq (matrixVector (robertsStepMat (weightConjugate L n β S) (weightConjugate L n β SInv)) v i) ≤
        (normSq (matrixVector (weightConjugate L n β S) v i) +
          normSq (matrixVector (weightConjugate L n β SInv) v i)) / 2 := by
    intro i
    have hEntry : matrixVector (robertsStepMat (weightConjugate L n β S) (weightConjugate L n β SInv)) v i =
        ⟨1 / 2, 0⟩ * (matrixVector (weightConjugate L n β S) v i +
          matrixVector (weightConjugate L n β SInv) v i) := by
      unfold robertsStepMat
      rw [matrixVector_apply, matrixVector_apply, matrixVector_apply, ← sumFin_add, ← sumFin_mul_left]
      apply sumFin_congr
      intro j
      rw [scale_apply, matAdd_apply]; ring0
    rw [hEntry]
    exact normSq_half_add_le _ _
  unfold vector
  have hSum := sumFin_le hPt
  have hDivSum : sumFin (fun i : Fin (L * n) =>
      (normSq (matrixVector (weightConjugate L n β S) v i) +
        normSq (matrixVector (weightConjugate L n β SInv) v i)) / 2) =
      (vector (matrixVector (weightConjugate L n β S) v) +
        vector (matrixVector (weightConjugate L n β SInv) v)) / 2 := by
    unfold vector
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, ← sumFin_add,
      ← Purelib.Algebra.FiniteSum.Fin.sumFin_mul_right]
    apply sumFin_congr
    intro i
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
  rw [hDivSum] at hSum
  have hAdd := add_le_add_direct (hS v) (hSInv v)
  have hDiv := mul_le_mul_of_nonneg_right_direct hAdd (by decide +kernel : (0 : Rational) ≤ (2 : Rational)⁻¹)
  rw [← Rat.Fraction.Field.div_eq_mul_inv_direct] at hDiv
  have hR : (B * vector v + B' * vector v) * (2 : Rational)⁻¹ = ((B + B') / 2) * vector v := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; ring0
  rw [hR] at hDiv
  exact hSum.trans hDiv

/-- **Purely rational Roberts spectral-projection geometric decay:**
if a Roberts sign iterate `S` satisfies symmetric weighted operator bounds `B` at `α` and `α⁻¹`
(`1 ≤ α`), then the approximate spectral projection `P = ½ (I - S)` satisfies the exact purely
rational off-diagonal geometric decay law:
`normSq (approxProjMat S (blockIdx n x a) (blockIdx n y b)) ≤ ((1 + B) / 2) * (α⁻¹) ^ (2 * natDist x.val y.val)`. -/
theorem approxProj_geometric_decay {L n : Nat} {α B : Rational} (hα : 1 ≤ α)
    {S : SquareMatrix Canonical (L * n)}
    (hPos : ∀ v : Vec Canonical (L * n), vector (matrixVector (weightConjugate L n α S) v) ≤ B * vector v)
    (hNeg : ∀ v : Vec Canonical (L * n), vector (matrixVector (weightConjugate L n α⁻¹ S) v) ≤ B * vector v)
    (x y : Fin L) (a b : Fin n) :
    normSq (approxProjMat S (blockIdx n x a) (blockIdx n y b)) ≤
      ((1 + B) / 2) * (α⁻¹) ^ (2 * natDist x.val y.val) := by
  have hIdNeg : ∀ (β : Rational),
      (∀ v, vector (matrixVector (weightConjugate L n β S) v) ≤ B * vector v) →
      ∀ v, vector (matrixVector (weightConjugate L n β (approxProjMat S)) v) ≤
        ((1 + B) / 2) * vector v := by
    intro β hB v
    have hNegBound : ∀ w, vector (matrixVector (weightConjugate L n β (neg S)) w) ≤ B * vector w := by
      intro w
      have hNegEq : weightConjugate L n β (neg S) = neg (weightConjugate L n β S) := by
        apply matrix_ext
        intro i j
        unfold weightConjugate
        rw [matNeg_apply, matrixOfFn_apply, matrixOfFn_apply, matNeg_apply]; ring0
      rw [hNegEq]
      have hVecEq : vector (matrixVector (neg (weightConjugate L n β S)) w) =
          vector (matrixVector (weightConjugate L n β S) w) := by
        unfold vector
        apply sumFin_congr
        intro i
        have hEntry : matrixVector (neg (weightConjugate L n β S)) w i =
            -(matrixVector (weightConjugate L n β S) w i) := by
          rw [matrixVector_apply, matrixVector_apply, ← Purelib.Algebra.FiniteSum.Fin.sumFin_neg]
          apply sumFin_congr
          intro j
          rw [matNeg_apply]; ring0
        rw [hEntry, normSq_eq_canonical, normSq_eq_canonical]
        unfold Canonical.normSq
        change (-(matrixVector _ w i).re) * (-(matrixVector _ w i).re) +
            (-(matrixVector _ w i).im) * (-(matrixVector _ w i).im) = _
        ring0
      rw [hVecEq]; exact hB w
    have hIdBound : ∀ w, vector (matrixVector (weightConjugate L n β (scaleIdentity 1)) w) ≤ 1 * vector w := by
      intro w
      rw [weightConjugate_scaleIdentity, one_mul]
      have hEq : matrixVector (scaleIdentity (1 : Canonical)) w = w := by
        apply vector_ext
        intro i
        rw [Purelib.LinearAlgebra.Matrix.Multiplication.matrixVector_scaleIdentity,
          vectorOfFn_apply, one_mul]
      rw [hEq]
    exact robertsStep_weighted_bound hIdBound hNegBound v
  exact entry_geometric_decay_of_weighted_bounds hα (hIdNeg α hPos) (hIdNeg α⁻¹ hNeg) x y a b

/-- **Purely rational certified strip width from Combes–Thomas decay:**
feeds the exact rational decay rate `r = (α⁻¹) ^ 2 ∈ (0, 1)` directly into
`HalfPlaneFlow.certifiedStripWidth` (zero `log`, zero `exp`). -/
@[expose] def combesThomasStripWidth (α : Rational) (R : Nat) (C ε : Rational) : Nat :=
  certifiedStripWidth ((α⁻¹) ^ 2) R C ε

/-- Tail localization guarantee for `combesThomasStripWidth`: for any `1 < α`, `ε > 0`, and
`L ≥ combesThomasStripWidth α R C ε`, `C * ((α⁻¹) ^ 2) ^ (L / 2) / (1 - (α⁻¹) ^ 2) ≤ ε`. -/
theorem combesThomasStripWidth_tail_le {α C ε : Rational} (hα : 1 < α) (hε : 0 < ε)
    (R L : Nat) (hL : combesThomasStripWidth α R C ε ≤ L) :
    C * ((α⁻¹) ^ 2) ^ (L / 2) / (1 - (α⁻¹) ^ 2) ≤ ε := by
  have hαPos : 0 < α := (by decide +kernel : (0 : Rational) < 1).trans hα
  have hInvPos : 0 < α⁻¹ := inv_pos_direct hαPos
  have hInvLt1 : α⁻¹ < 1 := by
    have hm := mul_lt_mul_of_pos_right_direct hα hInvPos
    rw [one_mul, Rat.Fraction.Field.mul_inv_cancel α hαPos.ne'] at hm
    exact hm
  have hSqNn : 0 ≤ (α⁻¹) ^ 2 := sq_nonneg_direct α⁻¹
  have hSqLt1 : (α⁻¹) ^ 2 < 1 := by
    have hEq : (α⁻¹) ^ 2 = α⁻¹ * α⁻¹ := by ring0
    rw [hEq]
    have hm := mul_lt_mul_of_pos_left_direct hInvPos hInvLt1
    rw [mul_one] at hm
    exact hm.trans hInvLt1
  exact certifiedStripWidth_tail_le hSqNn hSqLt1 hε R L hL

/-! ## Section 6: Uniform-in-`L` Combes–Thomas decay and direct Roberts projection decay -/

/-- Uniform block squared-Frobenius norm bound `B` for an `(L * n) × (L * n)` operator `A`:
every `n × n` site-to-site block `(x, y)` has `∑_{a,b} normSq (A_{(x,a),(y,b)}) ≤ B`. -/
@[expose] def HasBlockNormBound (L n : Nat) (B : Rational)
    (A : SquareMatrix Canonical (L * n)) : Prop :=
  ∀ x y : Fin L,
    sumFin (fun a : Fin n => sumFin (fun b : Fin n =>
      normSq (A (blockIdx n x a) (blockIdx n y b)))) ≤ B

private theorem sumFin_snoc_rat : ∀ {m : Nat} (f : Fin (m + 1) → Rational),
    sumFin f = sumFin (fun j : Fin m => f j.castSucc) + f (Fin.last m)
  | 0, f => by
      rw [sumFin_succ]
      change f 0 + 0 = 0 + f 0; ring0
  | k + 1, f => by
      rw [sumFin_succ, sumFin_snoc_rat (fun j : Fin (k + 1) => f j.succ), sumFin_succ]
      have hS : sumFin (fun j : Fin k => f j.castSucc.succ) =
          sumFin (fun j : Fin k => f j.succ.castSucc) :=
        sumFin_congr fun j => congrArg f (Fin.ext rfl)
      have h0 : (Fin.castSucc (0 : Fin (k + 1))) = (0 : Fin (k + 1 + 1)) := Fin.ext rfl
      have hL : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
      rw [hS, h0, hL]; ring0

private theorem sumFin_shift_down_le : ∀ (L d : Nat) (f : Fin L → Rational),
    (∀ y, 0 ≤ f y) →
    sumFin (fun x : Fin L => if h : d ≤ x.val then f ⟨x.val - d, by omega0⟩ else 0) ≤ sumFin f
  | 0, _, _, _ => Basic.le_refl 0
  | m + 1, 0, f, _ => by
      have hEq : sumFin (fun x : Fin (m + 1) => if h : 0 ≤ x.val then f ⟨x.val - 0, by omega0⟩ else 0) =
          sumFin f := by
        apply sumFin_congr
        intro x
        rw [dite_eq_left (Nat.zero_le x.val)]
        exact congrArg f (Fin.ext (Nat.sub_zero x.val))
      rw [hEq]
  | m + 1, d + 1, f, hf => by
      rw [sumFin_succ]
      have h0Not : ¬ (d + 1 ≤ (0 : Fin (m + 1)).val) := by
        change ¬ (d + 1 ≤ 0); omega0
      rw [dite_eq_right h0Not, zero_add]
      have hCong : sumFin (fun j : Fin m =>
            if h : d + 1 ≤ j.succ.val then f ⟨j.succ.val - (d + 1), by omega0⟩ else 0) =
          sumFin (fun j : Fin m =>
            if h : d ≤ j.val then f (⟨j.val - d, by omega0⟩ : Fin m).castSucc else 0) := by
        apply sumFin_congr
        intro j
        by_cases hj : d ≤ j.val
        · have hj' : d + 1 ≤ j.succ.val := by change d + 1 ≤ j.val + 1; omega0
          rw [dite_eq_left hj', dite_eq_left hj]
          exact congrArg f (Fin.ext (by change (j.val + 1) - (d + 1) = j.val - d; omega0))
        · have hj' : ¬ (d + 1 ≤ j.succ.val) := by change ¬ (d + 1 ≤ j.val + 1); omega0
          rw [dite_eq_right hj', dite_eq_right hj]
      rw [hCong]
      have hIH := sumFin_shift_down_le m d (fun j : Fin m => f j.castSucc) (fun j => hf j.castSucc)
      have hSnoc : sumFin (fun j : Fin m => f j.castSucc) ≤ sumFin f := by
        rw [sumFin_snoc_rat f]
        have hAdd := add_le_add_direct (Basic.le_refl (sumFin (fun j : Fin m => f j.castSucc)))
          (hf (Fin.last m))
        have hL : sumFin (fun j : Fin m => f j.castSucc) + 0 =
            sumFin (fun j : Fin m => f j.castSucc) := by ring0
        rw [hL] at hAdd; exact hAdd
      exact hIH.trans hSnoc

private theorem sumFin_shift_up_le : ∀ (L d : Nat) (f : Fin L → Rational),
    (∀ y, 0 ≤ f y) →
    sumFin (fun x : Fin L => if h : x.val + d < L then f ⟨x.val + d, h⟩ else 0) ≤ sumFin f
  | 0, _, _, _ => Basic.le_refl 0
  | m + 1, 0, f, _ => by
      have hEq : sumFin (fun x : Fin (m + 1) => if h : x.val + 0 < m + 1 then f ⟨x.val + 0, h⟩ else 0) =
          sumFin f := by
        apply sumFin_congr
        intro x
        rw [dite_eq_left (by omega0)]
        exact congrArg f (Fin.ext (Nat.add_zero x.val))
      rw [hEq]
  | m + 1, d + 1, f, hf => by
      rw [sumFin_snoc_rat (fun x : Fin (m + 1) => if h : x.val + (d + 1) < m + 1 then f ⟨x.val + (d + 1), h⟩ else 0)]
      have hLastNot : ¬ ((Fin.last m).val + (d + 1) < m + 1) := by
        change ¬ (m + (d + 1) < m + 1); omega0
      rw [dite_eq_right hLastNot, add_zero]
      have hCong : sumFin (fun j : Fin m =>
            if h : j.castSucc.val + (d + 1) < m + 1 then f ⟨j.castSucc.val + (d + 1), h⟩ else 0) =
          sumFin (fun j : Fin m =>
            if h : j.val + d < m then f (⟨j.val + d, h⟩ : Fin m).succ else 0) := by
        apply sumFin_congr
        intro j
        by_cases hj : j.val + d < m
        · have hj' : j.castSucc.val + (d + 1) < m + 1 := by change j.val + (d + 1) < m + 1; omega0
          rw [dite_eq_left hj', dite_eq_left hj]
          exact congrArg f (Fin.ext (by change j.val + (d + 1) = (j.val + d) + 1; omega0))
        · have hj' : ¬ (j.castSucc.val + (d + 1) < m + 1) := by change ¬ (j.val + (d + 1) < m + 1); omega0
          rw [dite_eq_right hj', dite_eq_right hj]
      rw [hCong]
      have hIH := sumFin_shift_up_le m d (fun j : Fin m => f j.succ) (fun j => hf j.succ)
      have hSucc : sumFin (fun j : Fin m => f j.succ) ≤ sumFin f := by
        rw [sumFin_succ]
        have hAdd := add_le_add_right_direct (hf 0) (sumFin (fun j : Fin m => f j.succ))
        have hL : (0 : Rational) + sumFin (fun j : Fin m => f j.succ) =
            sumFin (fun j : Fin m => f j.succ) := by ring0
        rw [hL] at hAdd; exact hAdd
      exact hIH.trans hSucc

private theorem sumFin_shifted_le (L k R : Nat) (f : Fin L → Rational) (hf : ∀ y, 0 ≤ f y) :
    sumFin (fun x : Fin L =>
      if h : R ≤ x.val + k ∧ x.val + k - R < L then f ⟨x.val + k - R, h.2⟩ else 0) ≤
      sumFin f := by
  by_cases hkR : k ≤ R
  · have hEq : sumFin (fun x : Fin L =>
        if h : R ≤ x.val + k ∧ x.val + k - R < L then f ⟨x.val + k - R, h.2⟩ else 0) =
        sumFin (fun x : Fin L =>
          if h : R - k ≤ x.val then f ⟨x.val - (R - k), by omega0⟩ else 0) := by
      apply sumFin_congr
      intro x
      by_cases h1 : R - k ≤ x.val
      · have h2 : R ≤ x.val + k ∧ x.val + k - R < L := ⟨by omega0, by omega0⟩
        rw [dite_eq_left h2, dite_eq_left h1]
        exact congrArg f (Fin.ext (by change x.val + k - R = x.val - (R - k); omega0))
      · have h2 : ¬ (R ≤ x.val + k ∧ x.val + k - R < L) := by omega0
        rw [dite_eq_right h2, dite_eq_right h1]
    rw [hEq]
    exact sumFin_shift_down_le L (R - k) f hf
  · have hEq : sumFin (fun x : Fin L =>
        if h : R ≤ x.val + k ∧ x.val + k - R < L then f ⟨x.val + k - R, h.2⟩ else 0) =
        sumFin (fun x : Fin L =>
          if h : x.val + (k - R) < L then f ⟨x.val + (k - R), h⟩ else 0) := by
      apply sumFin_congr
      intro x
      by_cases h1 : x.val + (k - R) < L
      · have h2 : R ≤ x.val + k ∧ x.val + k - R < L := ⟨by omega0, by omega0⟩
        rw [dite_eq_left h2, dite_eq_left h1]
        exact congrArg f (Fin.ext (by change x.val + k - R = x.val + (k - R); omega0))
      · have h2 : ¬ (R ≤ x.val + k ∧ x.val + k - R < L) := by omega0
        rw [dite_eq_right h2, dite_eq_right h1]
    rw [hEq]
    exact sumFin_shift_up_le L (k - R) f hf

private theorem sumFin_banded_window {L R : Nat} (x : Fin L) (g : Fin L → Canonical)
    (hZero : ∀ y : Fin L, R < (((y.val : Int) - (x.val : Int))).natAbs → g y = 0) :
    sumFin g =
      sumFin (fun k : Fin (2 * R + 1) =>
        if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then g ⟨x.val + k.val - R, h.2⟩ else 0) := by
  have hLHS : sumFin g =
      sumFin (fun y : Fin L => sumFin (fun k : Fin (2 * R + 1) =>
        if y.val + R = x.val + k.val then g y else 0)) := by
    apply sumFin_congr
    intro y
    by_cases h1 : y.val ≤ x.val + R
    · by_cases h2 : x.val ≤ y.val + R
      · let k₀ : Fin (2 * R + 1) := ⟨y.val + R - x.val, by omega0⟩
        have hMatch : sumFin (fun k : Fin (2 * R + 1) =>
              if y.val + R = x.val + k.val then g y else 0) =
            sumFin (fun k : Fin (2 * R + 1) => if k = k₀ then g y else 0) := by
          apply sumFin_congr
          intro k
          by_cases hk : k = k₀
          · have heq : y.val + R = x.val + k.val := by
              rw [hk]; change y.val + R = x.val + (y.val + R - x.val); omega0
            rw [ite_eq_left heq, ite_eq_left hk]
          · have hne : y.val + R ≠ x.val + k.val := fun heq =>
              hk (Fin.ext (by clear hk; change k.val = y.val + R - x.val; omega0))
            rw [ite_eq_right hne, ite_eq_right hk]
        rw [hMatch, sumFin_ite_eq k₀ (fun _ => g y)]
      · have hLt : y.val + R < x.val := Nat.lt_of_not_ge h2
        have hFar : R < ((y.val : Int) - (x.val : Int)).natAbs := by
          cases hDiff : (y.val : Int) - (x.val : Int) with
          | ofNat m =>
              have hm : (m : Int) = (y.val : Int) - (x.val : Int) := hDiff.symm
              omega0
          | negSucc m =>
              change R < m + 1
              have hm : Int.negSucc m = (y.val : Int) - (x.val : Int) := hDiff.symm
              omega0
        rw [hZero y hFar]
        symm
        refine (sumFin_congr fun k => ?_).trans sumFin_zero
        by_cases heq : y.val + R = x.val + k.val
        · rw [ite_eq_left heq]
        · rw [ite_eq_right heq]
    · have hLt : x.val + R < y.val := Nat.lt_of_not_ge h1
      have hFar : R < ((y.val : Int) - (x.val : Int)).natAbs := by
        cases hDiff : (y.val : Int) - (x.val : Int) with
        | ofNat m =>
            change R < m
            have hm : (m : Int) = (y.val : Int) - (x.val : Int) := hDiff.symm
            omega0
        | negSucc m =>
            have hm : Int.negSucc m = (y.val : Int) - (x.val : Int) := hDiff.symm
            omega0
      rw [hZero y hFar]
      symm
      refine (sumFin_congr fun k => ?_).trans sumFin_zero
      by_cases heq : y.val + R = x.val + k.val
      · rw [ite_eq_left heq]
      · rw [ite_eq_right heq]
  have hRHS : sumFin (fun k : Fin (2 * R + 1) =>
        if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then g ⟨x.val + k.val - R, h.2⟩ else 0) =
      sumFin (fun k : Fin (2 * R + 1) => sumFin (fun y : Fin L =>
        if y.val + R = x.val + k.val then g y else 0)) := by
    apply sumFin_congr
    intro k
    by_cases hIn : R ≤ x.val + k.val ∧ x.val + k.val - R < L
    · rw [dite_eq_left hIn]
      let y₀ : Fin L := ⟨x.val + k.val - R, hIn.2⟩
      have hMatch : sumFin (fun y : Fin L => if y.val + R = x.val + k.val then g y else 0) =
          sumFin (fun y : Fin L => if y = y₀ then g y else 0) := by
        apply sumFin_congr
        intro y
        by_cases hy : y = y₀
        · have heq : y.val + R = x.val + k.val := by rw [hy]; change (x.val + k.val - R) + R = x.val + k.val; omega0
          rw [ite_eq_left heq, ite_eq_left hy]
        · have hne : y.val + R ≠ x.val + k.val := fun heq =>
            hy (Fin.ext (by clear hy; change y.val = x.val + k.val - R; omega0))
          rw [ite_eq_right hne, ite_eq_right hy]
      rw [hMatch, sumFin_ite_eq y₀ g]
    · rw [dite_eq_right hIn]
      symm
      refine (sumFin_congr fun y => ?_).trans sumFin_zero
      have hne : y.val + R ≠ x.val + k.val := fun heq =>
        hIn ⟨by omega0, by have := y.isLt; omega0⟩
      rw [ite_eq_right hne]
  rw [hLHS, hRHS, sumFin_swap]

/-- **Uniform-in-`L` banded operator norm bound (`banded_op_norm_le`):**
for ANY `R`-banded `(L * n) × (L * n)` matrix `M` with uniform block squared-Frobenius bound `B ≥ 0`,
`‖M v‖² ≤ ((2 * R + 1)² * n * B) * ‖v‖²`—completely independent of strip width `L`! -/
theorem banded_op_norm_le {L n R : Nat} {B : Rational} (hB : 0 ≤ B)
    {M : SquareMatrix Canonical (L * n)}
    (hBand : IsBlockBanded L n R M) (hBlock : HasBlockNormBound L n B M)
    (v : Vec Canonical (L * n)) :
    vector (matrixVector M v) ≤
      (((2 * R + 1 : Nat) : Rational) * ((2 * R + 1 : Nat) : Rational)) *
        (n : Rational) * B * vector v := by
  by_cases hn : 0 < n
  · have hWPos : (0 : Rational) ≤ ((2 * R + 1 : Nat) : Rational) :=
      (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos (2 * R))).le
    have hNPos : (0 : Rational) ≤ (n : Rational) :=
      (Rat.Fraction.Cast.Order.natCast_pos_direct hn).le
    rw [normVector_eq_sumSites]
    have hSiteBound : ∀ x : Fin L,
        siteNormSq (matrixVector M v) x ≤
          ((2 * R + 1 : Nat) : Rational) * (n : Rational) * B *
            sumFin (fun k : Fin (2 * R + 1) =>
              if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
                siteNormSq v ⟨x.val + k.val - R, h.2⟩
              else 0) := by
      intro x
      unfold siteNormSq vector
      have hBandBound : ∀ a : Fin n,
          normSq (siteSlice (matrixVector M v) x a) ≤
            ((2 * R + 1 : Nat) : Rational) * (n : Rational) *
              sumFin (fun k : Fin (2 * R + 1) =>
                if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
                  sumFin (fun b : Fin n =>
                    normSq (M (blockIdx n x a) (blockIdx n ⟨x.val + k.val - R, h.2⟩ b))) *
                    siteNormSq v ⟨x.val + k.val - R, h.2⟩
                else 0) := by
        intro a
        rw [siteSlice_apply, matrixVector_apply, sumFin_mul_block L n]
        let g : Fin L → Canonical := fun y =>
          sumFin (fun b : Fin n => M (blockIdx n x a) (blockIdx n y b) * v (blockIdx n y b))
        have hgZero : ∀ y : Fin L, R < ((y.val : Int) - (x.val : Int)).natAbs → g y = 0 := by
          intro y hFar
          dsimp only [g]
          refine (sumFin_congr fun b => ?_).trans sumFin_zero
          have hFarIdx : R < (((siteOf (blockIdx n y b)).val : Int) -
              ((siteOf (blockIdx n x a)).val : Int)).natAbs := by
            rw [siteOf_blockIdx hn y b, siteOf_blockIdx hn x a]; exact hFar
          rw [hBand (blockIdx n x a) (blockIdx n y b) hFarIdx, zero_mul]
        change normSq (sumFin g) ≤ _
        rw [sumFin_banded_window x g hgZero]
        have hInner : ∀ k : Fin (2 * R + 1),
            normSq (if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
                g ⟨x.val + k.val - R, h.2⟩ else 0) ≤
              (n : Rational) * (if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
                sumFin (fun b : Fin n =>
                  normSq (M (blockIdx n x a) (blockIdx n ⟨x.val + k.val - R, h.2⟩ b))) *
                  siteNormSq v ⟨x.val + k.val - R, h.2⟩
              else 0) := by
          intro k
          by_cases hk : R ≤ x.val + k.val ∧ x.val + k.val - R < L
          · rw [dite_eq_left hk, dite_eq_left hk]
            let y : Fin L := ⟨x.val + k.val - R, hk.2⟩
            have hTermB : ∀ b : Fin n,
                normSq (M (blockIdx n x a) (blockIdx n y b) * v (blockIdx n y b)) ≤
                  normSq (M (blockIdx n x a) (blockIdx n y b)) * siteNormSq v y := by
              intro b
              rw [normSq_mul]
              have hCoord : normSq (v (blockIdx n y b)) ≤ siteNormSq v y := by
                have h := coordinate_le_vector (siteSlice v y) b
                rw [siteSlice_apply] at h; exact h
              exact mul_le_mul_of_nonneg_left_direct hCoord (normSq_nonneg _)
            have hCS := Purelib.Data.Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
              (fun b : Fin n => M (blockIdx n x a) (blockIdx n y b) * v (blockIdx n y b))
              (fun b : Fin n => normSq (M (blockIdx n x a) (blockIdx n y b)) * siteNormSq v y)
              hTermB
            rw [sumFin_mul_right] at hCS
            exact hCS
          · rw [dite_eq_right hk, dite_eq_right hk, normSq_zero, mul_zero]
        have hOuter := Purelib.Data.Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
          (fun k : Fin (2 * R + 1) =>
            if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then g ⟨x.val + k.val - R, h.2⟩ else 0)
          (fun k : Fin (2 * R + 1) =>
            (n : Rational) * (if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
              sumFin (fun b : Fin n =>
                normSq (M (blockIdx n x a) (blockIdx n ⟨x.val + k.val - R, h.2⟩ b))) *
                siteNormSq v ⟨x.val + k.val - R, h.2⟩
            else 0))
          hInner
        rw [sumFin_mul_left] at hOuter
        have hAssoc : ((2 * R + 1 : Nat) : Rational) * ((n : Rational) *
            sumFin (fun k : Fin (2 * R + 1) =>
              if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
                sumFin (fun b : Fin n =>
                  normSq (M (blockIdx n x a) (blockIdx n ⟨x.val + k.val - R, h.2⟩ b))) *
                  siteNormSq v ⟨x.val + k.val - R, h.2⟩
              else 0)) =
            ((2 * R + 1 : Nat) : Rational) * (n : Rational) *
            sumFin (fun k : Fin (2 * R + 1) =>
              if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
                sumFin (fun b : Fin n =>
                  normSq (M (blockIdx n x a) (blockIdx n ⟨x.val + k.val - R, h.2⟩ b))) *
                  siteNormSq v ⟨x.val + k.val - R, h.2⟩
              else 0) := by ring0
        rw [hAssoc] at hOuter
        exact hOuter
      have hSumA := sumFin_le hBandBound
      rw [sumFin_mul_left, sumFin_swap] at hSumA
      have hPerK : ∀ k : Fin (2 * R + 1),
          sumFin (fun a : Fin n =>
            if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
              sumFin (fun b : Fin n =>
                normSq (M (blockIdx n x a) (blockIdx n ⟨x.val + k.val - R, h.2⟩ b))) *
                siteNormSq v ⟨x.val + k.val - R, h.2⟩
            else 0) ≤
          B * (if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
            siteNormSq v ⟨x.val + k.val - R, h.2⟩ else 0) := by
        intro k
        by_cases hk : R ≤ x.val + k.val ∧ x.val + k.val - R < L
        · rw [dite_eq_left hk]
          have hEq : sumFin (fun a : Fin n =>
                if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
                  sumFin (fun b : Fin n =>
                    normSq (M (blockIdx n x a) (blockIdx n ⟨x.val + k.val - R, h.2⟩ b))) *
                    siteNormSq v ⟨x.val + k.val - R, h.2⟩
                else 0) =
              sumFin (fun a : Fin n =>
                sumFin (fun b : Fin n =>
                  normSq (M (blockIdx n x a) (blockIdx n ⟨x.val + k.val - R, hk.2⟩ b)))) *
                siteNormSq v ⟨x.val + k.val - R, hk.2⟩ := by
            rw [← sumFin_mul_right]
            exact sumFin_congr fun a => by rw [dite_eq_left hk]
          rw [hEq]
          exact mul_le_mul_of_nonneg_right_direct (hBlock x ⟨x.val + k.val - R, hk.2⟩)
            (vector_nonnegative _)
        · rw [dite_eq_right hk, mul_zero]
          have hEq : sumFin (fun a : Fin n =>
                if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
                  sumFin (fun b : Fin n =>
                    normSq (M (blockIdx n x a) (blockIdx n ⟨x.val + k.val - R, h.2⟩ b))) *
                    siteNormSq v ⟨x.val + k.val - R, h.2⟩
                else 0) = 0 :=
            (sumFin_congr fun a => by rw [dite_eq_right hk]).trans sumFin_zero
          rw [hEq]
      have hSumK := sumFin_le hPerK
      rw [sumFin_mul_left] at hSumK
      have hMul := mul_le_mul_of_nonneg_left_direct hSumK (mul_nonneg_direct hWPos hNPos)
      have hAssoc : ((2 * R + 1 : Nat) : Rational) * (n : Rational) * (B *
          sumFin (fun k : Fin (2 * R + 1) =>
            if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
              siteNormSq v ⟨x.val + k.val - R, h.2⟩ else 0)) =
          ((2 * R + 1 : Nat) : Rational) * (n : Rational) * B *
          sumFin (fun k : Fin (2 * R + 1) =>
            if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
              siteNormSq v ⟨x.val + k.val - R, h.2⟩ else 0) := by ring0
      rw [hAssoc] at hMul
      exact hSumA.trans hMul
    have hTotal := sumFin_le hSiteBound
    rw [sumFin_mul_left, sumFin_swap] at hTotal
    have hShiftK : ∀ k : Fin (2 * R + 1),
        sumFin (fun x : Fin L =>
          if h : R ≤ x.val + k.val ∧ x.val + k.val - R < L then
            siteNormSq v ⟨x.val + k.val - R, h.2⟩ else 0) ≤ vector v := by
      intro k
      rw [normVector_eq_sumSites v]
      exact sumFin_shifted_le L k.val R (fun y => siteNormSq v y) (fun y => vector_nonnegative _)
    have hSumShift := sumFin_le hShiftK
    have hConstSum : ∀ (m : Nat) (q : Rational), sumFin (fun _ : Fin m => q) = (m : Rational) * q := by
      intro m q
      induction m with
      | zero =>
          change (0 : Rational) = ((0 : Nat) : Rational) * q
          have h0 : ((0 : Nat) : Rational) = 0 := by decide +kernel
          rw [h0]; ring0
      | succ j ih =>
          rw [sumFin_succ, ih, Rat.Fraction.Cast.natCast_add_direct]
          have h1 : ((1 : Nat) : Rational) = 1 := by decide +kernel
          rw [h1]; ring0
    rw [hConstSum (2 * R + 1) (vector v)] at hSumShift
    have hFinal := mul_le_mul_of_nonneg_left_direct hSumShift
      (mul_nonneg_direct (mul_nonneg_direct hWPos hNPos) hB)
    have hRew : ((2 * R + 1 : Nat) : Rational) * (n : Rational) * B *
        (((2 * R + 1 : Nat) : Rational) * vector v) =
        (((2 * R + 1 : Nat) : Rational) * ((2 * R + 1 : Nat) : Rational)) *
          (n : Rational) * B * vector v := by ring0
    rw [hRew] at hFinal
    exact hTotal.trans hFinal
  · have h0 : n = 0 := by omega0
    subst h0
    have hVec0 : ∀ u : Vec Canonical (L * 0), vector u = 0 := by
      intro u
      unfold vector
      exact (sumFin_congr fun i => False.elim (Nat.not_lt_zero i.val i.isLt)).trans sumFin_zero
    rw [hVec0, hVec0, mul_zero]

private theorem mul_self_nonneg (x : Rational) : 0 ≤ x * x := by
  have h := sq_nonneg_direct x
  have heq : x ^ 2 = x * x := by ring0
  rw [heq] at h
  exact h

/-- Explicit **uniform-in-`L`** rational Combes–Thomas increment `η ∈ (0, 1]`, depending ONLY on
hopping range `R`, band count `n`, squared spectral gap `g > 0`, and uniform block norm `B ≥ 0`
(completely independent of strip width `L`!). -/
@[expose] def combesThomasEtaUniform (R n : Nat) (g B : Rational) : Rational :=
  let w : Rational := ((2 * R + 1 : Nat) : Rational)
  let c : Rational := ((2 ^ R : Nat) : Rational)
  let scaleDen : Rational := 4 * (w * w) * (n : Rational) * B * (c * c) + 4 + g
  g / scaleDen

/-- Explicit **uniform-in-`L`** rational Combes–Thomas weight `α = 1 + η > 1`, completely
independent of strip width `L`! -/
@[expose] def combesThomasAlphaUniform (R n : Nat) (g B : Rational) : Rational :=
  1 + combesThomasEtaUniform R n g B

/-- `0 < combesThomasEtaUniform R n g B ≤ 1` whenever `0 < g` and `0 ≤ B`. -/
theorem combesThomasEtaUniform_bounds (R n : Nat) {g B : Rational} (hg : 0 < g) (hB : 0 ≤ B) :
    0 < combesThomasEtaUniform R n g B ∧ combesThomasEtaUniform R n g B ≤ 1 := by
  let w : Rational := ((2 * R + 1 : Nat) : Rational)
  let c : Rational := ((2 ^ R : Nat) : Rational)
  have hwNn : 0 ≤ w * w := mul_self_nonneg w
  have hcNn : 0 ≤ c * c := mul_self_nonneg c
  have hnNn : (0 : Rational) ≤ (n : Rational) := by
    cases n with
    | zero => decide +kernel
    | succ m => exact (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos m)).le
  have hTermNn : 0 ≤ 4 * (w * w) * (n : Rational) * B * (c * c) :=
    mul_nonneg_direct (mul_nonneg_direct (mul_nonneg_direct
      (mul_nonneg_direct (by decide +kernel) hwNn) hnNn) hB) hcNn
  have hDenGeG : g < 4 * (w * w) * (n : Rational) * B * (c * c) + 4 + g := by
    have hP := add_pos_of_nonneg_of_pos_direct hTermNn (by decide +kernel : (0 : Rational) < 4)
    have h := add_lt_add_right_direct hP g
    have hL : (0 : Rational) + g = g := by ring0
    rw [hL] at h; exact h
  have hDenPos : 0 < 4 * (w * w) * (n : Rational) * B * (c * c) + 4 + g := hg.trans hDenGeG
  constructor
  · exact div_pos_direct hg hDenPos
  · unfold combesThomasEtaUniform
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hm := mul_le_mul_of_nonneg_right_direct hDenGeG.le (inv_pos_direct hDenPos).le
    rw [Rat.Fraction.Field.mul_inv_cancel _ hDenPos.ne'] at hm
    exact hm

private theorem uniform_perturbation_bound {L n R : Nat} {g B : Rational}
    (hg : 0 < g) (hB : 0 ≤ B)
    {A : SquareMatrix Canonical (L * n)}
    (hBand : IsBlockBanded L n R A) (hBlock : HasBlockNormBound L n B A) :
    let α := combesThomasAlphaUniform R n g B
    1 < α ∧
    (∀ v : Vec Canonical (L * n),
      vector (matrixVector (add (weightConjugate L n α A) (neg A)) v) ≤ (g / 4) * vector v) ∧
    (∀ v : Vec Canonical (L * n),
      vector (matrixVector (add (weightConjugate L n α⁻¹ A) (neg A)) v) ≤ (g / 4) * vector v) := by
  intro α
  have ⟨hηPos, hηLe1⟩ := combesThomasEtaUniform_bounds R n hg hB
  have hαGt1 : 1 < α := by
    dsimp only [α, combesThomasAlphaUniform]
    have h := add_lt_add_right_direct hηPos 1
    have hL : (0 : Rational) + 1 = 1 := by ring0
    have hR : combesThomasEtaUniform R n g B + 1 = 1 + combesThomasEtaUniform R n g B := by ring0
    rw [hL, hR] at h; exact h
  have hαPos : 0 < α := (by decide +kernel : (0 : Rational) < 1).trans hαGt1
  let w : Rational := ((2 * R + 1 : Nat) : Rational)
  let c : Rational := ((2 ^ R : Nat) : Rational)
  let η := combesThomasEtaUniform R n g B
  have hAlphaDiffLe : (α ^ R - 1) ^ 2 ≤ (c * c) * η := by
    have h1 := one_add_pow_sub_one_le hηPos.le hηLe1 R
    have hCSubLe : c - 1 ≤ c := by
      have h := add_le_add_direct (Basic.le_refl c) (by decide +kernel : (-1 : Rational) ≤ 0)
      have hL : c + (-1 : Rational) = c - 1 := by ring0
      have hR : c + 0 = c := by ring0
      rw [hL, hR] at h; exact h
    have hPowNn : 0 ≤ α ^ R - 1 := by
      have hGe1 : ∀ m : Nat, 1 ≤ α ^ m := by
        intro m
        induction m with
        | zero => exact Basic.le_refl 1
        | succ k ih =>
            have hm := mul_le_mul_direct ih hαGt1.le (by decide +kernel : (0 : Rational) ≤ 1)
              ((by decide +kernel : (0 : Rational) ≤ 1).trans ih)
            rw [one_mul] at hm; exact hm
      exact sub_nonneg_direct (hGe1 R)
    have hBound : α ^ R - 1 ≤ c * η :=
      h1.trans (mul_le_mul_of_nonneg_right_direct hCSubLe hηPos.le)
    have hSq := mul_le_mul_direct hBound hBound hPowNn (hPowNn.trans hBound)
    have hηSqLe : η * η ≤ η := by
      have hm := mul_le_mul_of_nonneg_left_direct hηLe1 hηPos.le
      rw [mul_one] at hm; exact hm
    have hcSqNn : 0 ≤ c * c := mul_self_nonneg c
    have hEqL : (α ^ R - 1) ^ 2 = (α ^ R - 1) * (α ^ R - 1) := by ring0
    have hEqM : (c * η) * (c * η) = (c * c) * (η * η) := by ring0
    rw [hEqL]
    exact hSq.trans (by rw [hEqM]; exact mul_le_mul_of_nonneg_left_direct hηSqLe hcSqNn)
  have hDiffBand : ∀ β : Rational, IsBlockBanded L n R (add (weightConjugate L n β A) (neg A)) := by
    intro β i j hFar
    rw [matAdd_apply, matNeg_apply]
    unfold weightConjugate
    rw [matrixOfFn_apply, hBand i j hFar, mul_zero]; ring0
  have hDiffBlock : ∀ β : Rational,
      (∀ d : Int, d.natAbs ≤ R → (ratIntPow β d - 1) ^ 2 ≤ (α ^ R - 1) ^ 2) →
      HasBlockNormBound L n ((α ^ R - 1) ^ 2 * B) (add (weightConjugate L n β A) (neg A)) := by
    intro β hβ x y
    have hnPosOrZero : n = 0 ∨ 0 < n := by
      cases n with | zero => exact Or.inl rfl | succ m => exact Or.inr (Nat.succ_pos m)
    cases hnPosOrZero with
    | inl hn0 =>
        subst hn0
        change (0 : Rational) ≤ (α ^ R - 1) ^ 2 * B
        exact mul_nonneg_direct (sq_nonneg_direct _) hB
    | inr hn =>
        have hEntry : ∀ a b : Fin n,
            normSq (add (weightConjugate L n β A) (neg A) (blockIdx n x a) (blockIdx n y b)) ≤
              (α ^ R - 1) ^ 2 * normSq (A (blockIdx n x a) (blockIdx n y b)) := by
          intro a b
          rw [matAdd_apply, matNeg_apply]
          unfold weightConjugate
          rw [matrixOfFn_apply, siteOf_blockIdx hn x a, siteOf_blockIdx hn y b]
          have hFactor :
              (⟨ratIntPow β ((x.val : Int) - (y.val : Int)), 0⟩ : Canonical) *
                A (blockIdx n x a) (blockIdx n y b) + -(A (blockIdx n x a) (blockIdx n y b)) =
              (⟨ratIntPow β ((x.val : Int) - (y.val : Int)) - 1, 0⟩ : Canonical) *
                A (blockIdx n x a) (blockIdx n y b) := by
            apply Gaussian.Basic.ext
            · change (ratIntPow β _ * _ - 0 * _) + -_ = (ratIntPow β _ - 1) * _ - 0 * _; ring0
            · change (ratIntPow β _ * _ + 0 * _) + -_ = (ratIntPow β _ - 1) * _ + 0 * _; ring0
          rw [hFactor, normSq_mul]
          have hRealSq : normSq (⟨ratIntPow β ((x.val : Int) - (y.val : Int)) - 1, 0⟩ : Canonical) =
              (ratIntPow β ((x.val : Int) - (y.val : Int)) - 1) ^ 2 := by
            rw [normSq_eq_canonical]
            unfold Canonical.normSq
            change (ratIntPow β _ - 1) * (ratIntPow β _ - 1) + 0 * 0 = (ratIntPow β _ - 1) ^ 2
            ring0
          rw [hRealSq]
          by_cases hNear : (((y.val : Int) - (x.val : Int))).natAbs ≤ R
          · have hSym : (((x.val : Int) - (y.val : Int))).natAbs ≤ R := by
              have hNeg : (x.val : Int) - (y.val : Int) = -((y.val : Int) - (x.val : Int)) := by omega0
              rw [hNeg, natAbs_neg_direct]; exact hNear
            exact mul_le_mul_of_nonneg_right_direct (hβ _ hSym) (normSq_nonneg _)
          · have hFar : R < (((siteOf (blockIdx n y b)).val : Int) -
                ((siteOf (blockIdx n x a)).val : Int)).natAbs := by
              rw [siteOf_blockIdx hn y b, siteOf_blockIdx hn x a]
              exact Nat.lt_of_not_ge hNear
            rw [hBand (blockIdx n x a) (blockIdx n y b) hFar, normSq_zero, mul_zero, mul_zero]
        have hSum := sumFin_le (fun a : Fin n => sumFin_le (hEntry a))
        have hPull : sumFin (fun a : Fin n => sumFin (fun b : Fin n =>
              (α ^ R - 1) ^ 2 * normSq (A (blockIdx n x a) (blockIdx n y b)))) =
            (α ^ R - 1) ^ 2 * sumFin (fun a : Fin n => sumFin (fun b : Fin n =>
              normSq (A (blockIdx n x a) (blockIdx n y b)))) := by
          rw [← sumFin_mul_left]
          exact sumFin_congr fun a => sumFin_mul_left _ _
        rw [hPull] at hSum
        exact hSum.trans (mul_le_mul_of_nonneg_left_direct (hBlock x y) (sq_nonneg_direct _))
  have hCoeffLe : (w * w) * (n : Rational) * ((α ^ R - 1) ^ 2 * B) ≤ g / 4 := by
    have hwNn : 0 ≤ w * w := mul_self_nonneg w
    have hnNn : (0 : Rational) ≤ (n : Rational) := by
      cases n with
      | zero => decide +kernel
      | succ m => exact (Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos m)).le
    have hStep1 : (w * w) * (n : Rational) * ((α ^ R - 1) ^ 2 * B) ≤
        (w * w) * (n : Rational) * (((c * c) * η) * B) :=
      mul_le_mul_of_nonneg_left_direct (mul_le_mul_of_nonneg_right_direct hAlphaDiffLe hB)
        (mul_nonneg_direct hwNn hnNn)
    let den : Rational := 4 * (w * w) * (n : Rational) * B * (c * c) + 4 + g
    have hcSqNn : 0 ≤ c * c := mul_self_nonneg c
    have hTermNn : 0 ≤ 4 * (w * w) * (n : Rational) * B * (c * c) :=
      mul_nonneg_direct (mul_nonneg_direct (mul_nonneg_direct
        (mul_nonneg_direct (by decide +kernel) hwNn) hnNn) hB) hcSqNn
    have hDenPos : 0 < den := hg.trans (by
      have hP := add_pos_of_nonneg_of_pos_direct hTermNn (by decide +kernel : (0 : Rational) < 4)
      have h := add_lt_add_right_direct hP g
      have hL : (0 : Rational) + g = g := by ring0
      rw [hL] at h; exact h)
    have h4KLeDen : 4 * (w * w) * (n : Rational) * B * (c * c) ≤ den := by
      have hPos : 0 ≤ 4 + g := (add_pos_of_pos_of_nonneg_direct (by decide +kernel : (0 : Rational) < 4) hg.le).le
      have h := add_le_add_direct (Basic.le_refl (4 * (w * w) * (n : Rational) * B * (c * c))) hPos
      have hL : 4 * (w * w) * (n : Rational) * B * (c * c) + 0 =
          4 * (w * w) * (n : Rational) * B * (c * c) := by ring0
      have hR : 4 * (w * w) * (n : Rational) * B * (c * c) + (4 + g) = den := by ring0
      rw [hL, hR] at h; exact h
    have hDivDen := mul_le_mul_of_nonneg_right_direct h4KLeDen (inv_pos_direct hDenPos).le
    rw [Rat.Fraction.Field.mul_inv_cancel _ hDenPos.ne'] at hDivDen
    have hMulG := mul_le_mul_of_nonneg_right_direct hDivDen
      (div_pos_direct hg (by decide +kernel : (0 : Rational) < 4)).le
    rw [one_mul] at hMulG
    have hRew : (w * w) * (n : Rational) * (((c * c) * η) * B) =
        4 * (w * w) * (n : Rational) * B * (c * c) * den⁻¹ * (g / 4) := by
      dsimp only [η, combesThomasEtaUniform]
      change (w * w) * (n : Rational) * (((c * c) * (g / den)) * B) = _
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h4c : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
      calc
        (w * w) * (n : Rational) * ((c * c * (g * den⁻¹)) * B)
            = (4 * (4 : Rational)⁻¹) * ((w * w) * (n : Rational) * (c * c * (g * den⁻¹) * B)) := by
              rw [h4c]; ring0
        _ = 4 * (w * w) * (n : Rational) * B * (c * c) * den⁻¹ * (g * (4 : Rational)⁻¹) := by ring0
    rw [hRew] at hStep1
    exact hStep1.trans hMulG
  refine ⟨hαGt1, ?_, ?_⟩
  · intro v
    have hOp := banded_op_norm_le (mul_nonneg_direct (sq_nonneg_direct _) hB) (hDiffBand α)
      (hDiffBlock α (fun d hd => ratIntPow_sub_one_sq_le hαGt1.le hd)) v
    exact hOp.trans (mul_le_mul_of_nonneg_right_direct hCoeffLe (vector_nonnegative v))
  · intro v
    have hOp := banded_op_norm_le (mul_nonneg_direct (sq_nonneg_direct _) hB) (hDiffBand α⁻¹)
      (hDiffBlock α⁻¹ (fun d hd => by
        rw [← ratIntPow_neg hαPos.ne' d]
        exact ratIntPow_sub_one_sq_le hαGt1.le (by rw [natAbs_neg_direct]; exact hd))) v
    exact hOp.trans (mul_le_mul_of_nonneg_right_direct hCoeffLe (vector_nonnegative v))

/-- **Uniform-in-`L` Purely Rational Combes–Thomas Resolvent Decay Theorem:**
for ANY `R`-banded `(L * n) × (L * n)` matrix `A` with uniform block-Frobenius bound `B ≥ 0`,
squared spectral gap `g > 0`, and exact rational inverse `S` (`A S = I`), the explicit rational
weight `α := combesThomasAlphaUniform R n g B > 1` is **strictly independent of strip width `L`**,
and every entry of `S` decays geometrically as `(4 / g) * (α⁻¹) ^ (2 * natDist x y)`! -/
theorem combesThomas_resolvent_decay_uniform {L n R : Nat} {g B : Rational}
    (hg : 0 < g) (hB : 0 ≤ B)
    {A S : SquareMatrix Canonical (L * n)}
    (hBand : IsBlockBanded L n R A) (hBlock : HasBlockNormBound L n B A)
    (hGap : ∀ v : Vec Canonical (L * n), g * vector v ≤ vector (matrixVector A v))
    (hInv : mul A S = scaleIdentity 1) :
    let α := combesThomasAlphaUniform R n g B
    1 < α ∧
    (∀ v : Vec Canonical (L * n),
      vector (matrixVector (weightConjugate L n α S) v) ≤ (4 / g) * vector v) ∧
    (∀ v : Vec Canonical (L * n),
      vector (matrixVector (weightConjugate L n α⁻¹ S) v) ≤ (4 / g) * vector v) ∧
    (∀ (x y : Fin L) (a b : Fin n),
      normSq (S (blockIdx n x a) (blockIdx n y b)) ≤
        (4 / g) * (α⁻¹) ^ (2 * natDist x.val y.val)) := by
  intro α
  have ⟨hαGt1, hPertPos, hPertNeg⟩ := uniform_perturbation_bound hg hB hBand hBlock
  have hαPos : 0 < α := (by decide +kernel : (0 : Rational) < 1).trans hαGt1
  have hαInvNe : α⁻¹ ≠ 0 := (inv_pos_direct hαPos).ne'
  have hWPos := weightConjugate_resolvent_bound hαPos.ne' hg hInv
    (weightConjugate_action_gap hGap hPertPos)
  have hWNeg := weightConjugate_resolvent_bound hαInvNe hg hInv
    (weightConjugate_action_gap hGap hPertNeg)
  exact ⟨hαGt1, hWPos, hWNeg,
    entry_geometric_decay_of_weighted_bounds hαGt1.le hWPos hWNeg⟩

/-- **Direct uniform-in-`L` Roberts 1-step spectral-projection decay (`robertsStep1_approxProj_decay_uniform`):**
starting directly from ANY `R`-banded gapped operator `A` (`HasBlockNormBound L n B A`, squared
gap `g > 0`, exact inverse `AInv`), proves uniform-in-`L` geometric off-diagonal decay of the
1-step Roberts approximate spectral projection `P₁ = ½ (I - ½ (A + AInv))` with ZERO manual
weighted-bound hypotheses on `S₁`! -/
theorem robertsStep1_approxProj_decay_uniform {L n R : Nat} {g B : Rational}
    (hg : 0 < g) (hB : 0 ≤ B)
    {A AInv : SquareMatrix Canonical (L * n)}
    (hBand : IsBlockBanded L n R A) (hBlock : HasBlockNormBound L n B A)
    (hGap : ∀ v : Vec Canonical (L * n), g * vector v ≤ vector (matrixVector A v))
    (hInv : mul A AInv = scaleIdentity 1) :
    let α := combesThomasAlphaUniform R n g B
    let w : Rational := ((2 * R + 1 : Nat) : Rational)
    let opA : Rational := (w * w) * (n : Rational) * B
    let B1 : Rational := ((2 * opA + g / 2) + 4 / g) / 2
    1 < α ∧
    ∀ (x y : Fin L) (a b : Fin n),
      normSq (approxProjMat (robertsStepMat A AInv) (blockIdx n x a) (blockIdx n y b)) ≤
        ((1 + B1) / 2) * (α⁻¹) ^ (2 * natDist x.val y.val) := by
  intro α w opA B1
  have ⟨hαGt1, hPertPos, hPertNeg⟩ := uniform_perturbation_bound hg hB hBand hBlock
  have ⟨_, hInvPos, hInvNeg, _⟩ :=
    combesThomas_resolvent_decay_uniform hg hB hBand hBlock hGap hInv
  have hWeightedA : ∀ β : Rational,
      (∀ v, vector (matrixVector (add (weightConjugate L n β A) (neg A)) v) ≤ (g / 4) * vector v) →
      ∀ v, vector (matrixVector (weightConjugate L n β A) v) ≤ (2 * opA + g / 2) * vector v := by
    intro β hPert v
    have hSplit : ∀ i : Fin (L * n),
        matrixVector (weightConjugate L n β A) v i =
          matrixVector A v i + matrixVector (add (weightConjugate L n β A) (neg A)) v i := by
      intro i
      rw [matrixVector_apply, matrixVector_apply, matrixVector_apply, ← sumFin_add]
      exact sumFin_congr fun j => by rw [matAdd_apply, matNeg_apply]; ring0
    have hPt : ∀ i : Fin (L * n),
        normSq (matrixVector (weightConjugate L n β A) v i) ≤
          2 * normSq (matrixVector A v i) +
            2 * normSq (matrixVector (add (weightConjugate L n β A) (neg A)) v i) := by
      intro i
      rw [hSplit i]
      have hW := normSq_add_le_parameter (weight := (1 : Rational)) (by decide +kernel)
        (matrixVector A v i) (matrixVector (add (weightConjugate L n β A) (neg A)) v i)
      have hc1 : (1 : Rational) + 1 = 2 := by decide +kernel
      have hc2 : (2 : Rational) / 1 = 2 := by decide +kernel
      rw [hc1, hc2] at hW; exact hW
    have hSum : vector (matrixVector (weightConjugate L n β A) v) ≤
        2 * vector (matrixVector A v) +
          2 * vector (matrixVector (add (weightConjugate L n β A) (neg A)) v) := by
      unfold vector
      have h := sumFin_le hPt
      rw [sumFin_add, sumFin_mul_left, sumFin_mul_left] at h
      exact h
    have hOpA := banded_op_norm_le hB hBand hBlock v
    have hComb := add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct hOpA (by decide +kernel : (0 : Rational) ≤ 2))
      (mul_le_mul_of_nonneg_left_direct (hPert v) (by decide +kernel : (0 : Rational) ≤ 2))
    have hR : 2 * (opA * vector v) + 2 * ((g / 4) * vector v) = (2 * opA + g / 2) * vector v := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h24 : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
      calc
        2 * (opA * vector v) + 2 * ((g * (4 : Rational)⁻¹) * vector v)
            = 2 * opA * vector v + (2 * (4 : Rational)⁻¹) * g * vector v := by ring0
        _ = 2 * opA * vector v + (2 : Rational)⁻¹ * g * vector v := by rw [h24]
        _ = (2 * opA + g * (2 : Rational)⁻¹) * vector v := by ring0
    rw [hR] at hComb
    exact hSum.trans hComb
  have hS1Pos := robertsStep_weighted_bound (hWeightedA α hPertPos) hInvPos
  have hS1Neg := robertsStep_weighted_bound (hWeightedA α⁻¹ hPertNeg) hInvNeg
  exact ⟨hαGt1, approxProj_geometric_decay hαGt1.le hS1Pos hS1Neg⟩

end

end Purelib.Topology.Chern.BulkBoundary.RationalCombesThomas

