module

public import Purelib.LinearAlgebra.SpectralFlow.Suspension.Loop
public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
import Purelib.LinearAlgebra.Matrix.Hermitian.Reduction
import Purelib.LinearAlgebra.Matrix.Hermitian.Pivot
import Purelib.LinearAlgebra.Matrix.Permutation
import Purelib.LinearAlgebra.Matrix.Triangular
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Tactic.Ring

/-! Uniform-gap Hermitian endpoint deformations and canonicalization to sign-diagonal matrices. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Suspension

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_sub sumFin_mul_left
  sumFin_mul_right sumFin_ite_eq sumFin_succ sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative weight_le_sum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Multiplication (mul matrixVector matrixVector_apply
  matrixVector_mul scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization (ClearInverse)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Gaussian.Components (realPart imagPart eval_realPart eval_imagPart)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic (cauchyIndex2_reverse cauchyIndex2_eq_of_eval_eq)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic.Sturm (cauchyIndex2)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine (cauchyIndex2_affine)
open Purelib.Polynomial.Dense.Rational.Substitution.Affine (subst_eval)
open Purelib.Polynomial.Winding.Path

/-! ## Sign-diagonal matrices -/

/-- `0 : Fin (n + 1)` is never equal to `i.succ`. -/
private theorem finZeroNeSucc {n : Nat} (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ :=
  fun h => Nat.noConfusion (congrArg Fin.val h)

/-- `Fin.succ` is injective. -/
private theorem finSuccInj {n : Nat} {i j : Fin n} (h : i.succ = j.succ) : i = j :=
  Fin.ext (Nat.succ.inj (congrArg Fin.val h))

/-- Sign-diagonal matrix with `-1` at `true` slots and `+1` at `false` slots. -/
@[expose] def signMatrix {n : Nat} (signs : Fin n → Bool) : SquareMatrix Canonical n :=
  matrixOfFn fun r c => if r = c then (if signs r then (-1 : Canonical) else 1) else 0

/-- Every sign-diagonal matrix is Hermitian. -/
theorem signMatrix_hermitian {n : Nat} (signs : Fin n → Bool) : IsHermitian (signMatrix signs) := by
  intro r c
  unfold signMatrix
  rw [matrixOfFn_apply, matrixOfFn_apply]
  by_cases h : r = c
  · subst h
    rw [ite_eq_left rfl]
    cases signs r
    · exact (by decide +kernel : (1 : Canonical) = conj 1)
    · exact (by decide +kernel : (-1 : Canonical) = conj (-1))
  · have hNe : c ≠ r := Ne.symm h
    rw [ite_eq_right h, ite_eq_right hNe, Gaussian.Basic.conj_zero]

/-- Action of a sign-diagonal matrix multiplies each coordinate by `±1`. -/
theorem matrixVector_signMatrix {n : Nat} (signs : Fin n → Bool) (v : Data.Vector Canonical n) (r : Fin n) :
    matrixVector (signMatrix signs) v r = (if signs r then (-1 : Canonical) else 1) * v r := by
  rw [matrixVector_apply]
  have eqSum : sumFin (fun c : Fin n => signMatrix signs r c * v c) =
      sumFin (fun c : Fin n => if c = r then (if signs r then (-1 : Canonical) else 1) * v c else 0) := by
    apply sumFin_congr
    intro c
    unfold signMatrix
    rw [matrixOfFn_apply]
    by_cases h : c = r
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul]
  rw [eqSum, sumFin_ite_eq]

/-- Every sign-diagonal matrix preserves vector quadrance, giving action gap `1`. -/
theorem signMatrix_gap {n : Nat} (signs : Fin n → Bool) (v : Data.Vector Canonical n) :
    (1 : Rational) * Norm.vector v ≤ Norm.vector (matrixVector (signMatrix signs) v) := by
  rw [one_mul]
  have eqNorm : Norm.vector (matrixVector (signMatrix signs) v) = Norm.vector v := by
    unfold Norm.vector
    apply sumFin_congr
    intro r
    rw [matrixVector_signMatrix, Gaussian.Norm.Basic.normSq_mul]
    cases signs r
    · rw [ite_eq_right (by decide : ¬false = true), Gaussian.Norm.Basic.normSq_one, one_mul]
    · rw [ite_eq_left rfl, show normSq (-1 : Canonical) = 1 by decide +kernel, one_mul]
  rw [eqNorm]

/-- Sign vector extracted from a retained Hermitian diagonalization (`true` iff diagonal entry `< 0`). -/
@[expose] def diagSigns {n : Nat} {H : SquareMatrix Canonical n} (result : Diagonalization H) : Fin n → Bool :=
  fun i => decide ((result.diagonal i i).re < 0)

/-! ## Uniform-gap Hermitian endpoint homotopy -/

/-- One uniform-gap, uniformly bounded, uniformly Lipschitz Hermitian deformation on `u ∈ [0, 1]`. -/
structure GapPath {n : Nat} (A B : SquareMatrix Canonical n) : Prop where
  /-- Existence of an explicit family with uniform gap, entry bound, and Lipschitz constant. -/
  exists_path :
    ∃ (H : Rational → SquareMatrix Canonical n) (g val lip : Rational),
      H 0 = A ∧ H 1 = B ∧ 0 < g ∧ 0 ≤ val ∧ 0 ≤ lip ∧
      (∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → IsHermitian (H u)) ∧
      (∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (H u) v)) ∧
      (∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → ∀ r c, normSq (H u r c) ≤ val) ∧
      (∀ u1 u2, (0 : Rational) ≤ u1 ∧ u1 ≤ 1 → (0 : Rational) ≤ u2 ∧ u2 ≤ 1 →
        ∀ r c, normSq (H u2 r c - H u1 r c) ≤ lip * (u2 - u1) ^ 2)

/-- Reflexive-transitive closure of uniform-gap Hermitian deformations. -/
inductive GapHomotopic {n : Nat} : SquareMatrix Canonical n → SquareMatrix Canonical n → Prop where
  /-- Identity homotopy. -/
  | refl (A : SquareMatrix Canonical n) : GapHomotopic A A
  /-- Single uniform-gap Hermitian deformation step. -/
  | step {A B : SquareMatrix Canonical n} (path : GapPath A B) : GapHomotopic A B
  /-- Transitive composition of uniform-gap Hermitian deformations. -/
  | trans {A B C : SquareMatrix Canonical n} : GapHomotopic A B → GapHomotopic B C → GapHomotopic A C

/-- `affineLoop` winding does not depend on the choice of positive action-gap witnesses. -/
theorem affineLoop_winding_irrel_gaps {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B)
    (gA1 gB1 gA2 gB2 : Rational) (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1)
    (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gapA1 : ∀ v, gA1 * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB1 : ∀ v, gB1 * Norm.vector v ≤ Norm.vector (matrixVector B v))
    (gapA2 : ∀ v, gA2 * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB2 : ∀ v, gB2 * Norm.vector v ≤ Norm.vector (matrixVector B v)) :
    (affineLoop A B hA hB gA1 gB1 gA1Pos gB1Pos gapA1 gapB1).winding =
      (affineLoop A B hA hB gA2 gB2 gA2Pos gB2Pos gapA2 gapB2).winding := by
  unfold affineLoop
  apply ClosedLoop.evalEq_winding
    (syncScaledAffineLoop A B A B hA hB hA hB gA1 gB1 gA2 gB2 gA1Pos gB1Pos gA2Pos gB2Pos
      gapA1 gapB1 gapA2 gapB2 1 1 (by decide) (by decide))
  unfold syncScaledAffineLoop
  apply SyncChains.evalEq_rect4
  · intro _; unfold scaledAffineBotEdge; rw [detClearEdge_realPart, detClearEdge_imagPart]; exact ⟨rfl, rfl⟩
  · intro _; unfold scaledAffineRightEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
      detClearEdge_imagPart, detClearEdge_imagPart]; exact ⟨rfl, rfl⟩
  · intro _; unfold scaledAffineTopEdge; rw [detClearEdge_realPart, detClearEdge_imagPart]; exact ⟨rfl, rfl⟩
  · intro _; unfold scaledAffineLeftEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
      detClearEdge_imagPart, detClearEdge_imagPart]; exact ⟨rfl, rfl⟩

/-- Clamp a rational to `[0, 1]`. -/
private def clamp01 (u : Rational) : Rational := max 0 (min 1 u)

private theorem clamp01_mem (u : Rational) : (0 : Rational) ≤ clamp01 u ∧ clamp01 u ≤ 1 := by
  unfold clamp01
  exact ⟨Basic.le_max_left 0 (min 1 u), Basic.max_le (by decide : (0 : Rational) ≤ 1) (Basic.min_le_left 1 u)⟩

private theorem clamp01_self {u : Rational} (hu : (0 : Rational) ≤ u ∧ u ≤ 1) : clamp01 u = u := by
  unfold clamp01
  rw [Basic.min_eq_right hu.2, Basic.max_eq_right hu.1]

/-- Helper bounding `normSq (shifted M ⟨0, -s⟩ r c)` when `normSq (M r c) ≤ M0` and `s^2 ≤ 1`. -/
private theorem shifted_entry_bound {n : Nat} (M : SquareMatrix Canonical n) {M0 : Rational}
    (hM0 : 0 ≤ M0) (hM : ∀ r c, normSq (M r c) ≤ M0) {s : Rational} (hS : s ^ 2 ≤ 1) (r c : Fin n) :
    normSq (shifted M ⟨0, -s⟩ r c) ≤ 2 * M0 + 2 := by
  unfold shifted
  rw [SquareMatrix.add_apply, scaleIdentity_apply]
  by_cases hrc : r = c
  · rw [ite_eq_left hrc]
    have h2 := normSq_add_le_two (M r c) (-(⟨0, -s⟩ : Canonical))
    have hNegS : normSq (-(⟨0, -s⟩ : Canonical)) = s ^ 2 := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change (-0) * (-0) + (-(-s)) * (-(-s)) = s ^ 2; ring1
    rw [hNegS] at h2
    have h3 := add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct (hM r c) (by decide : (0 : Rational) ≤ 2))
      (mul_le_mul_of_nonneg_left_direct hS (by decide : (0 : Rational) ≤ 2))
    exact (h2.trans h3).trans_eq (by ring1)
  · rw [ite_eq_right hrc, add_zero]
    have hExtra : 0 ≤ M0 + 2 := addNonneg hM0 (by decide : (0 : Rational) ≤ 2)
    have h1 := add_le_add_direct (Basic.le_refl M0) hExtra
    rw [add_zero] at h1
    exact (hM r c).trans (h1.trans_eq (by ring1))

/-- Helper bounding `normSq (shifted M2 ⟨0, -s⟩ r c - shifted M1 ⟨0, -s⟩ r c)` by `normSq (M2 r c - M1 r c)`. -/
private theorem shifted_diff_eq {n : Nat} (M1 M2 : SquareMatrix Canonical n) (s : Rational) (r c : Fin n) :
    shifted M2 ⟨0, -s⟩ r c - shifted M1 ⟨0, -s⟩ r c = M2 r c - M1 r c := by
  unfold shifted
  rw [SquareMatrix.add_apply, SquareMatrix.add_apply]
  ring1

/-- Helper bounding `σ^2 ≤ 1` for `σ ∈ [-1, 1]`. -/
private theorem unitSym_sq_le_one {σ : Rational} (hσ : (-1 : Rational) ≤ σ ∧ σ ≤ 1) : σ ^ 2 ≤ 1 := by
  cases Basic.le_total 0 σ with
  | inl h0 =>
      rw [pow_two]; exact (mul_le_mul_direct hσ.2 hσ.2 h0 (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
  | inr h0 =>
      have hn : 0 ≤ -σ := by have := neg_le_neg_direct h0; rwa [_root_.neg_zero] at this
      have hl : -σ ≤ 1 := by have := neg_le_neg_direct hσ.1; rwa [neg_neg] at this
      exact (by ring1 : σ ^ 2 = (-σ) * (-σ)).trans_le
        ((mul_le_mul_direct hl hl hn (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1))

/-- Helper bounding `(1 - τ)^2 ≤ 1` and `τ^2 ≤ 1` for `τ ∈ [0, 1]`. -/
private theorem unit_coeff_normSq_le_one {τ : Rational} (hτ : (0 : Rational) ≤ τ ∧ τ ≤ 1) :
    normSq (⟨1 - τ, 0⟩ : Canonical) ≤ 1 ∧ normSq (⟨τ, 0⟩ : Canonical) ≤ 1 := by
  constructor
  · rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    have hLe1 : 1 - τ ≤ 1 := by
      have h := add_le_add_direct (Basic.le_refl (1 - τ)) hτ.1
      rw [add_zero] at h; exact h.trans_eq (by ring1)
    change (1 - τ) * (1 - τ) + 0 * 0 ≤ 1
    rw [mul_zero, add_zero]
    exact (mul_le_mul_direct hLe1 hLe1 (sub_nonneg_direct hτ.2) (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
  · rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change τ * τ + 0 * 0 ≤ 1
    rw [mul_zero, add_zero]
    exact (mul_le_mul_direct hτ.2 hτ.2 hτ.1 (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)

/-- One uniform-gap Hermitian deformation of the left endpoint preserves `affineLoop` winding. -/
theorem affineLoop_deform_left_step {n : Nat} {A1 A2 B : SquareMatrix Canonical n}
    (path : GapPath A1 A2) (hA1 : IsHermitian A1) (hA2 : IsHermitian A2) (hB : IsHermitian B)
    (gA1 gA2 gB : Rational) (gA1Pos : 0 < gA1) (gA2Pos : 0 < gA2) (gBPos : 0 < gB)
    (gapA1 : ∀ v, gA1 * Norm.vector v ≤ Norm.vector (matrixVector A1 v))
    (gapA2 : ∀ v, gA2 * Norm.vector v ≤ Norm.vector (matrixVector A2 v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v)) :
    (affineLoop A1 B hA1 hB gA1 gB gA1Pos gBPos gapA1 gapB).winding =
      (affineLoop A2 B hA2 hB gA2 gB gA2Pos gBPos gapA2 gapB).winding := by
  obtain ⟨H, g, val, lip, h0, h1, gPos, valNonneg, lipNonneg, hHerm, hGap, hVal, hLip⟩ := path.exists_path
  let family (u : Rational) : ClosedLoop :=
    affineLoop (H (clamp01 u)) B (hHerm _ (clamp01_mem u)) hB g gB gPos gBPos (hGap _ (clamp01_mem u)) gapB
  let sync (u1 u2 : Rational) : SyncChains (family u1).chain (family u2).chain :=
    syncScaledAffineLoop (H (clamp01 u1)) B (H (clamp01 u2)) B
      (hHerm _ (clamp01_mem u1)) hB (hHerm _ (clamp01_mem u2)) hB
      g gB g gB gPos gBPos gPos gBPos (hGap _ (clamp01_mem u1)) gapB (hGap _ (clamp01_mem u2)) gapB
      1 1 (by decide) (by decide)
  let floor : Rational := min 1 (g ^ n)
  have floorPos : 0 < floor := by
    unfold floor
    cases Basic.le_total (1 : Rational) (g ^ n) with
    | inl h => rw [Basic.min_eq_left h]; exact (by decide : (0 : Rational) < 1)
    | inr h => rw [Basic.min_eq_right h]; exact pow_pos_direct gPos n
  let M0 : Rational := 2 * val + 2 * Norm.matrix B
  have M0Nonneg : 0 ≤ M0 := addNonneg
    (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) valNonneg)
    (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (Norm.matrix_nonnegative B))
  let entryBound : Rational := 2 * M0 + 2
  have entryBoundNonneg : 0 ≤ entryBound :=
    addNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) M0Nonneg) (by decide : (0 : Rational) ≤ 2)
  let totalLip : Rational := detDiffBound n entryBound * lip
  have totalLipNonneg : 0 ≤ totalLip := mul_nonneg_direct (detDiffBound_nonneg n entryBoundNonneg) lipNonneg
  have matBLe (r c : Fin n) : normSq (B r c) ≤ Norm.matrix B :=
    (Norm.coordinate_le_vector (B r) c).trans
      (weight_le_sum (fun i => Norm.vector (B i)) (fun i => Norm.vector_nonnegative (B i)) r)
  have affBound (u τ : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) (hτ : (0 : Rational) ≤ τ ∧ τ ≤ 1)
      (r c : Fin n) : normSq (Evaluation.evalMatrix ⟨τ, 0⟩ (unitAffinePolyMatrix (H u) B) r c) ≤ M0 := by
    rw [eval_unitAffinePolyMatrix]
    have eq1 : H u r c + (⟨τ, 0⟩ : Canonical) * (B r c - H u r c) = ⟨1 - τ, 0⟩ * H u r c + ⟨τ, 0⟩ * B r c := by
      have hSub : (⟨1 - τ, 0⟩ : Canonical) = 1 - ⟨τ, 0⟩ := by
        apply Gaussian.Basic.ext <;> [rfl; exact (sub_self 0).symm]
      rw [hSub]; ring1
    rw [eq1]
    have h2 := normSq_add_le_two (⟨1 - τ, 0⟩ * H u r c) (⟨τ, 0⟩ * B r c)
    have ⟨hc1, hc2⟩ := unit_coeff_normSq_le_one hτ
    have t1 : normSq (⟨1 - τ, 0⟩ * H u r c) ≤ val := by
      rw [Gaussian.Norm.Basic.normSq_mul]
      exact (mul_le_mul_direct hc1 (hVal u hu r c) (Gaussian.Norm.Basic.normSq_nonneg _)
        (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
    have t2 : normSq (⟨τ, 0⟩ * B r c) ≤ Norm.matrix B := by
      rw [Gaussian.Norm.Basic.normSq_mul]
      exact (mul_le_mul_direct hc2 (matBLe r c) (Gaussian.Norm.Basic.normSq_nonneg _)
        (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
    exact h2.trans (add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct t1 (by decide : (0 : Rational) ≤ 2))
      (mul_le_mul_of_nonneg_left_direct t2 (by decide : (0 : Rational) ≤ 2)))
  have hDeform := ClosedLoop.uniform_deformation_winding family sync floor totalLip floorPos totalLipNonneg (by
    intro u1 u2 hu1 hu2 hStep
    have c1 : clamp01 u1 = u1 := clamp01_self hu1
    have c2 : clamp01 u2 = u2 := clamp01_self hu2
    dsimp only [sync]
    unfold syncScaledAffineLoop
    apply SyncChains.normDom_rect4
    · intro τ hτ
      unfold scaledAffineBotEdge at hτ ⊢
      rw [detClearEdge_lower, detClearEdge_upper] at hτ
      rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_shiftPolyMatrix, eval_shiftPolyMatrix, c1, c2]
      have hDiff := scalarDeterminant_diff_normSq_le n _ _ entryBoundNonneg
        (mul_nonneg_direct lipNonneg (sq_nonneg_direct (u2 - u1)))
        (shifted_entry_bound _ M0Nonneg (affBound u1 τ hu1 hτ) (by decide : (-1 : Rational) ^ 2 ≤ 1))
        (shifted_entry_bound _ M0Nonneg (affBound u2 τ hu2 hτ) (by decide : (-1 : Rational) ^ 2 ≤ 1))
        (fun r c => by
          rw [shifted_diff_eq, eval_unitAffinePolyMatrix, eval_unitAffinePolyMatrix]
          have hSub : (H u2 r c + (⟨τ, 0⟩ : Canonical) * (B r c - H u2 r c)) -
              (H u1 r c + (⟨τ, 0⟩ : Canonical) * (B r c - H u1 r c)) =
              ⟨1 - τ, 0⟩ * (H u2 r c - H u1 r c) := by
            have eqS : (⟨1 - τ, 0⟩ : Canonical) = 1 - ⟨τ, 0⟩ := by
              apply Gaussian.Basic.ext <;> [rfl; exact (sub_self 0).symm]
            rw [eqS]; ring1
          rw [hSub, Gaussian.Norm.Basic.normSq_mul]
          exact (mul_le_mul_direct (unit_coeff_normSq_le_one hτ).1 (hLip u1 u2 hu1 hu2 r c)
            (Gaussian.Norm.Basic.normSq_nonneg _) (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _))
      have hLow : floor ≤ normSq (scalarDeterminant n
          (shifted (Evaluation.evalMatrix ⟨τ, 0⟩ (unitAffinePolyMatrix (H u1) B)) ⟨0, -(-1)⟩)) :=
        (Basic.min_le_left 1 (g ^ n)).trans (by
          have h := horizontal_det_lower (eval_unitAffinePolyMatrix_hermitian (hHerm u1 hu1) hB τ) (-1)
          rwa [show ((-1 : Rational) ^ 2) ^ n = 1 by rw [show (-1 : Rational) ^ 2 = 1 by decide, one_pow]] at h)
      exact ((hDiff.trans_eq (by unfold totalLip; ring1)).trans_lt hStep).trans_le hLow
    · intro σ _
      unfold scaledAffineRightEdge
      rw [detClearEdge_evalAt, eval_scaledVerticalPolyMatrix, sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact (pow_pos_direct gBPos n).trans_le (verticalCap_det_lower hB gBPos gapB (1 * σ))
    · intro τ hτ
      unfold scaledAffineTopEdge at hτ ⊢
      rw [detClearEdge_lower, detClearEdge_upper] at hτ
      rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_shiftPolyMatrix, eval_shiftPolyMatrix, c1, c2]
      have hDiff := scalarDeterminant_diff_normSq_le n _ _ entryBoundNonneg
        (mul_nonneg_direct lipNonneg (sq_nonneg_direct (u2 - u1)))
        (shifted_entry_bound _ M0Nonneg (affBound u1 τ hu1 hτ) (by decide : (1 : Rational) ^ 2 ≤ 1))
        (shifted_entry_bound _ M0Nonneg (affBound u2 τ hu2 hτ) (by decide : (1 : Rational) ^ 2 ≤ 1))
        (fun r c => by
          rw [shifted_diff_eq, eval_unitAffinePolyMatrix, eval_unitAffinePolyMatrix]
          have hSub : (H u2 r c + (⟨τ, 0⟩ : Canonical) * (B r c - H u2 r c)) -
              (H u1 r c + (⟨τ, 0⟩ : Canonical) * (B r c - H u1 r c)) =
              ⟨1 - τ, 0⟩ * (H u2 r c - H u1 r c) := by
            have eqS : (⟨1 - τ, 0⟩ : Canonical) = 1 - ⟨τ, 0⟩ := by
              apply Gaussian.Basic.ext <;> [rfl; exact (sub_self 0).symm]
            rw [eqS]; ring1
          rw [hSub, Gaussian.Norm.Basic.normSq_mul]
          exact (mul_le_mul_direct (unit_coeff_normSq_le_one hτ).1 (hLip u1 u2 hu1 hu2 r c)
            (Gaussian.Norm.Basic.normSq_nonneg _) (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _))
      have hLow : floor ≤ normSq (scalarDeterminant n
          (shifted (Evaluation.evalMatrix ⟨τ, 0⟩ (unitAffinePolyMatrix (H u1) B)) ⟨0, -1⟩)) :=
        (Basic.min_le_left 1 (g ^ n)).trans (by
          have h := horizontal_det_lower (eval_unitAffinePolyMatrix_hermitian (hHerm u1 hu1) hB τ) 1
          rwa [show ((1 : Rational) ^ 2) ^ n = 1 by rw [show (1 : Rational) ^ 2 = 1 by decide, one_pow]] at h)
      exact ((hDiff.trans_eq (by unfold totalLip; ring1)).trans_lt hStep).trans_le hLow
    · intro σ hσ
      unfold scaledAffineLeftEdge at hσ ⊢
      rw [detClearEdge_lower, detClearEdge_upper] at hσ
      rw [detClearEdge_evalAt, detClearEdge_evalAt, eval_scaledVerticalPolyMatrix,
        eval_scaledVerticalPolyMatrix, c1, c2, one_mul]
      have hValLeM0 (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) (r c : Fin n) : normSq (H u r c) ≤ M0 := by
        have h1 : val ≤ M0 := by
          unfold M0
          have hExtra : 0 ≤ val + 2 * Norm.matrix B :=
            addNonneg valNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (Norm.matrix_nonnegative B))
          have h := add_le_add_direct (Basic.le_refl val) hExtra
          rw [add_zero] at h; exact h.trans_eq (by ring1)
        exact (hVal u hu r c).trans h1
      have hDiff := scalarDeterminant_diff_normSq_le n _ _ entryBoundNonneg
        (mul_nonneg_direct lipNonneg (sq_nonneg_direct (u2 - u1)))
        (shifted_entry_bound _ M0Nonneg (hValLeM0 u1 hu1) (unitSym_sq_le_one hσ))
        (shifted_entry_bound _ M0Nonneg (hValLeM0 u2 hu2) (unitSym_sq_le_one hσ))
        (fun r c => by rw [shifted_diff_eq]; exact hLip u1 u2 hu1 hu2 r c)
      have hLow : floor ≤ normSq (scalarDeterminant n (shifted (H u1) ⟨0, -σ⟩)) :=
        (Basic.min_le_right 1 (g ^ n)).trans (verticalCap_det_lower (hHerm u1 hu1) gPos (hGap u1 hu1) σ)
      exact ((hDiff.trans_eq (by unfold totalLip; ring1)).trans_lt hStep).trans_le hLow)
  have hF0 : (family 0).winding = (affineLoop A1 B hA1 hB gA1 gB gA1Pos gBPos gapA1 gapB).winding := by
    have hEq0 : H (clamp01 0) = A1 := by rw [clamp01_self ⟨Basic.le_refl 0, by decide⟩, h0]
    have hBase : (family 0).winding = (affineLoop A1 B hA1 hB g gB gPos gBPos
        (fun v => by rw [← hEq0]; exact hGap _ (clamp01_mem 0) v) gapB).winding := by
      unfold family affineLoop
      apply ClosedLoop.evalEq_winding
        (syncScaledAffineLoop _ B A1 B _ hB hA1 hB g gB g gB gPos gBPos gPos gBPos _ gapB _ gapB
          1 1 (by decide) (by decide))
      unfold syncScaledAffineLoop
      apply SyncChains.evalEq_rect4
      · intro _; unfold scaledAffineBotEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
          detClearEdge_imagPart, detClearEdge_imagPart, hEq0]; exact ⟨rfl, rfl⟩
      · intro _; unfold scaledAffineRightEdge; rw [detClearEdge_realPart, detClearEdge_imagPart]; exact ⟨rfl, rfl⟩
      · intro _; unfold scaledAffineTopEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
          detClearEdge_imagPart, detClearEdge_imagPart, hEq0]; exact ⟨rfl, rfl⟩
      · intro _; unfold scaledAffineLeftEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
          detClearEdge_imagPart, detClearEdge_imagPart, hEq0]; exact ⟨rfl, rfl⟩
    exact hBase.trans (affineLoop_winding_irrel_gaps A1 B hA1 hB g gB gA1 gB gPos gBPos gA1Pos gBPos _ gapB gapA1 gapB)
  have hF1 : (family 1).winding = (affineLoop A2 B hA2 hB gA2 gB gA2Pos gBPos gapA2 gapB).winding := by
    have hEq1 : H (clamp01 1) = A2 := by rw [clamp01_self ⟨by decide, Basic.le_refl 1⟩, h1]
    have hBase : (family 1).winding = (affineLoop A2 B hA2 hB g gB gPos gBPos
        (fun v => by rw [← hEq1]; exact hGap _ (clamp01_mem 1) v) gapB).winding := by
      unfold family affineLoop
      apply ClosedLoop.evalEq_winding
        (syncScaledAffineLoop _ B A2 B _ hB hA2 hB g gB g gB gPos gBPos gPos gBPos _ gapB _ gapB
          1 1 (by decide) (by decide))
      unfold syncScaledAffineLoop
      apply SyncChains.evalEq_rect4
      · intro _; unfold scaledAffineBotEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
          detClearEdge_imagPart, detClearEdge_imagPart, hEq1]; exact ⟨rfl, rfl⟩
      · intro _; unfold scaledAffineRightEdge; rw [detClearEdge_realPart, detClearEdge_imagPart]; exact ⟨rfl, rfl⟩
      · intro _; unfold scaledAffineTopEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
          detClearEdge_imagPart, detClearEdge_imagPart, hEq1]; exact ⟨rfl, rfl⟩
      · intro _; unfold scaledAffineLeftEdge; rw [detClearEdge_realPart, detClearEdge_realPart,
          detClearEdge_imagPart, detClearEdge_imagPart, hEq1]; exact ⟨rfl, rfl⟩
    exact hBase.trans (affineLoop_winding_irrel_gaps A2 B hA2 hB g gB gA2 gB gPos gBPos gA2Pos gBPos _ gapB gapA2 gapB)
  exact hF0.symm.trans (hDeform.symm.trans hF1)

/-- Reversing `affineLoop A B` gives `-affineLoop B A` winding (by `τ ↦ 1 - τ` and `s ↦ -s`). -/
theorem affineLoop_swap_winding {n : Nat} (A B : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hB : IsHermitian B)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v)) :
    (affineLoop A B hA hB gA gB gAPos gBPos gapA gapB).winding =
      -(affineLoop B A hB hA gB gA gBPos gAPos gapB gapA).winding := by
  apply Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0)
  rw [← (affineLoop A B hA hB gA gB gAPos gBPos gapA gapB).rawWinding_eq_four_mul_winding]
  have hNeg : 4 * -(affineLoop B A hB hA gB gA gBPos gAPos gapB gapA).winding =
      -(affineLoop B A hB hA gB gA gBPos gAPos gapB gapA).rawWinding := by
    rw [(affineLoop B A hB hA gB gA gBPos gAPos gapB gapA).rawWinding_eq_four_mul_winding]; ring1
  rw [hNeg]
  unfold affineLoop scaledAffineLoop
  rw [ClosedLoop.rect4_rawWinding, ClosedLoop.rect4_rawWinding]
  have horizSwap (s : Rational) :
      cauchyIndex2
        (realPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix A B) ⟨0, s⟩)))
        (imagPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix A B) ⟨0, s⟩)))
        0 1 =
      -cauchyIndex2
        (realPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix B A) ⟨0, s⟩)))
        (imagPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix B A) ⟨0, s⟩)))
        0 1 := by
    rw [← cauchyIndex2_reverse _ _ 0 1]
    have hAff := cauchyIndex2_affine
      (realPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix B A) ⟨0, s⟩)))
      (imagPart (Determinant.determinant n (shiftPolyMatrix (unitAffinePolyMatrix B A) ⟨0, s⟩)))
      1 (-1) 0 1 (by decide : (-1 : Rational) ≠ 0)
    rw [show (1 : Rational) + (-1) * 0 = 1 by decide, show (1 : Rational) + (-1) * 1 = 0 by decide] at hAff
    rw [← hAff]
    apply cauchyIndex2_eq_of_eval_eq
    · intro τ
      rw [subst_eval, eval_realPart, eval_realPart, Determinant.eval_determinant, Determinant.eval_determinant]
      change (scalarDeterminant n (Evaluation.evalMatrix (⟨τ, 0⟩ : Canonical) _)).re =
        (scalarDeterminant n (Evaluation.evalMatrix (⟨1 + (-1) * τ, 0⟩ : Canonical) _)).re
      rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
      apply congrArg Canonical.re; apply congrArg (scalarDeterminant n)
      apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
      rw [eval_unitAffinePolyMatrix, eval_unitAffinePolyMatrix]
      have h1 : (⟨1 + (-1) * τ, 0⟩ : Canonical) = 1 - ⟨τ, 0⟩ := by
        apply Gaussian.Basic.ext
        · change 1 + (-1) * τ = 1 - τ; ring1
        · change (0 : Rational) = 0 - 0; ring1
      rw [h1]; ring1
    · intro τ
      rw [subst_eval, eval_imagPart, eval_imagPart, Determinant.eval_determinant, Determinant.eval_determinant]
      change (scalarDeterminant n (Evaluation.evalMatrix (⟨τ, 0⟩ : Canonical) _)).im =
        (scalarDeterminant n (Evaluation.evalMatrix (⟨1 + (-1) * τ, 0⟩ : Canonical) _)).im
      rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
      apply congrArg Canonical.im; apply congrArg (scalarDeterminant n)
      apply congrArg (fun M => shifted M ⟨0, -s⟩); apply SquareMatrix.matrix_ext; intro r c
      rw [eval_unitAffinePolyMatrix, eval_unitAffinePolyMatrix]
      have h1 : (⟨1 + (-1) * τ, 0⟩ : Canonical) = 1 - ⟨τ, 0⟩ := by
        apply Gaussian.Basic.ext
        · change 1 + (-1) * τ = 1 - τ; ring1
        · change (0 : Rational) = 0 - 0; ring1
      rw [h1]; ring1
  have e1 : (scaledAffineBotEdge A B hA hB 1 (by decide)).rawIndex =
      -(scaledAffineBotEdge B A hB hA 1 (by decide)).rawIndex := by
    unfold scaledAffineBotEdge ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
    rw [detClearEdge_lower, detClearEdge_upper, detClearEdge_forward, detClearEdge_realPart, detClearEdge_imagPart,
      detClearEdge_lower, detClearEdge_upper, detClearEdge_forward, detClearEdge_realPart, detClearEdge_imagPart,
      ite_eq_left rfl, ite_eq_left rfl]
    exact horizSwap (-1)
  have e3 : (scaledAffineTopEdge A B hA hB 1 (by decide)).rawIndex =
      -(scaledAffineTopEdge B A hB hA 1 (by decide)).rawIndex := by
    unfold scaledAffineTopEdge ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
    rw [detClearEdge_lower, detClearEdge_upper, detClearEdge_forward, detClearEdge_realPart, detClearEdge_imagPart,
      detClearEdge_lower, detClearEdge_upper, detClearEdge_forward, detClearEdge_realPart, detClearEdge_imagPart,
      ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true),
      cauchyIndex2_reverse _ _ 0 1, cauchyIndex2_reverse _ _ 0 1, horizSwap 1]
  have e2 : (scaledAffineRightEdge B hB gB gBPos gapB 1).rawIndex =
      -(scaledAffineLeftEdge B hB gB gBPos gapB 1).rawIndex := by
    unfold scaledAffineRightEdge scaledAffineLeftEdge ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
    rw [detClearEdge_lower, detClearEdge_upper, detClearEdge_forward, detClearEdge_realPart, detClearEdge_imagPart,
      detClearEdge_lower, detClearEdge_upper, detClearEdge_forward, detClearEdge_realPart, detClearEdge_imagPart,
      ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide : ¬false = true),
      ite_eq_right (by decide : ¬false = true)]
    rw [cauchyIndex2_reverse _ _ (-1) 1, neg_neg]
  have e4 : (scaledAffineLeftEdge A hA gA gAPos gapA 1).rawIndex =
      -(scaledAffineRightEdge A hA gA gAPos gapA 1).rawIndex := by
    unfold scaledAffineLeftEdge scaledAffineRightEdge ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
    rw [detClearEdge_lower, detClearEdge_upper, detClearEdge_forward, detClearEdge_realPart, detClearEdge_imagPart,
      detClearEdge_lower, detClearEdge_upper, detClearEdge_forward, detClearEdge_realPart, detClearEdge_imagPart,
      ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true),
      ite_eq_left rfl, ite_eq_left rfl]
    exact cauchyIndex2_reverse _ _ (-1) 1
  rw [e1, e2, e3, e4]
  ring1

/-- Extract Hermitian property and a positive action gap at the right endpoint of any `GapHomotopic` chain. -/
private theorem gapHomotopic_right_data {n : Nat} {P Q : SquareMatrix Canonical n}
    (hPQ : GapHomotopic P Q) (hP : IsHermitian P)
    (hG : ∃ gP, 0 < gP ∧ ∀ v, gP * Norm.vector v ≤ Norm.vector (matrixVector P v)) :
    IsHermitian Q ∧ (∃ gQ, 0 < gQ ∧ ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector Q v)) := by
  induction hPQ with
  | refl _ => exact ⟨hP, hG⟩
  | step p =>
      obtain ⟨F, g, _, _, _, h1, gPos, _, _, hFh, hFg, _, _⟩ := p.exists_path
      exact ⟨h1 ▸ hFh 1 ⟨by decide, Basic.le_refl 1⟩,
        ⟨g, gPos, fun v => by rw [← h1]; exact hFg 1 ⟨by decide, Basic.le_refl 1⟩ v⟩⟩
  | trans _ _ ih1 ih2 =>
      obtain ⟨hM, hGM⟩ := ih1 hP hG
      exact ih2 hM hGM

/-- Any `GapHomotopic` chain on the left endpoint preserves `affineLoop` winding. -/
theorem affineLoop_homotopic_left {n : Nat} {A1 A2 B : SquareMatrix Canonical n}
    (hom : GapHomotopic A1 A2) (hA1 : IsHermitian A1) (hA2 : IsHermitian A2) (hB : IsHermitian B)
    (gA1 gA2 gB : Rational) (gA1Pos : 0 < gA1) (gA2Pos : 0 < gA2) (gBPos : 0 < gB)
    (gapA1 : ∀ v, gA1 * Norm.vector v ≤ Norm.vector (matrixVector A1 v))
    (gapA2 : ∀ v, gA2 * Norm.vector v ≤ Norm.vector (matrixVector A2 v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector B v)) :
    (affineLoop A1 B hA1 hB gA1 gB gA1Pos gBPos gapA1 gapB).winding =
      (affineLoop A2 B hA2 hB gA2 gB gA2Pos gBPos gapA2 gapB).winding := by
  induction hom generalizing gA1 gA2 with
  | refl A =>
      exact affineLoop_winding_irrel_gaps A B hA1 hB gA1 gB gA2 gB gA1Pos gBPos gA2Pos gBPos gapA1 gapB gapA2 gapB
  | step path =>
      exact affineLoop_deform_left_step path hA1 hA2 hB gA1 gA2 gB gA1Pos gA2Pos gBPos gapA1 gapA2 gapB
  | @trans X Y Z hXY hYZ ihXY ihYZ =>
      obtain ⟨hY, gY, gYPos, gapY⟩ := gapHomotopic_right_data hXY hA1 ⟨gA1, gA1Pos, gapA1⟩
      exact (ihXY hA1 hY gA1 gY gA1Pos gYPos gapA1 gapY).trans (ihYZ hY hA2 gY gA2 gYPos gA2Pos gapY gapA2)

/-- Any `GapHomotopic` chain on the right endpoint preserves `affineLoop` winding. -/
theorem affineLoop_homotopic_right {n : Nat} {A B1 B2 : SquareMatrix Canonical n}
    (hom : GapHomotopic B1 B2) (hA : IsHermitian A) (hB1 : IsHermitian B1) (hB2 : IsHermitian B2)
    (gA gB1 gB2 : Rational) (gAPos : 0 < gA) (gB1Pos : 0 < gB1) (gB2Pos : 0 < gB2)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector A v))
    (gapB1 : ∀ v, gB1 * Norm.vector v ≤ Norm.vector (matrixVector B1 v))
    (gapB2 : ∀ v, gB2 * Norm.vector v ≤ Norm.vector (matrixVector B2 v)) :
    (affineLoop A B1 hA hB1 gA gB1 gAPos gB1Pos gapA gapB1).winding =
      (affineLoop A B2 hA hB2 gA gB2 gAPos gB2Pos gapA gapB2).winding := by
  rw [affineLoop_swap_winding A B1, affineLoop_swap_winding A B2]
  exact congrArg Neg.neg (affineLoop_homotopic_left hom hB1 hB2 hA gB1 gB2 gA gB1Pos gB2Pos gAPos gapB1 gapB2 gapA)

/-! ## Elementary uniform-gap Hermitian paths -/

/-- Entrywise bound for matrix product `mul A B` from entry bounds `MA, MB ≥ 0`. -/
private theorem mul_entry_normSq_le {n : Nat} (A B : SquareMatrix Canonical n) {MA MB : Rational}
    (hMA : 0 ≤ MA) (_hMB : 0 ≤ MB) (hA : ∀ r c, normSq (A r c) ≤ MA) (hB : ∀ r c, normSq (B r c) ≤ MB)
    (r c : Fin n) :
    normSq (mul A B r c) ≤ ((n : Rational) * (n : Rational)) * (MA * MB) := by
  rw [Multiplication.mul_apply]
  have hTerms (k : Fin n) : normSq (A r k * B k c) ≤ MA * MB := by
    rw [Gaussian.Norm.Basic.normSq_mul]
    exact mul_le_mul_direct (hA r k) (hB k c) (Gaussian.Norm.Basic.normSq_nonneg _) hMA
  have hSum := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
    (fun k : Fin n => A r k * B k c) (fun _ => MA * MB) hTerms
  rw [sumFin_const_rat] at hSum
  exact hSum.trans_eq (by ring1)

/-- Entrywise bound for `adjoint A` equals entrywise bound for `A`. -/
private theorem adjoint_entry_normSq {n : Nat} (A : SquareMatrix Canonical n) (r c : Fin n) :
    normSq (adjoint A r c) = normSq (A c r) := by
  rw [adjoint_apply, Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
  change (A c r).re * (A c r).re + (-(A c r).im) * (-(A c r).im) =
    (A c r).re * (A c r).re + (A c r).im * (A c r).im
  ring1

/-- Congruence path `u ↦ P(u)* H P(u)` produces a `GapPath` when `P(u)` and `P(u)*` have uniform gaps,
entry bounds, and Lipschitz bounds. -/
theorem gapPath_of_congruence {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H)
    {gH : Rational} (gHPos : 0 < gH) (gapH : ∀ v, gH * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (P : Rational → SquareMatrix Canonical n) (P0 : P 0 = scaleIdentity 1)
    {cP valP lipP : Rational} (cPPos : 0 < cP) (valPNonneg : 0 ≤ valP) (lipPNonneg : 0 ≤ lipP)
    (gapP : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → ∀ v, cP * Norm.vector v ≤ Norm.vector (matrixVector (P u) v))
    (gapPAdj : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 →
      ∀ v, cP * Norm.vector v ≤ Norm.vector (matrixVector (adjoint (P u)) v))
    (valPLe : ∀ u, (0 : Rational) ≤ u ∧ u ≤ 1 → ∀ r c, normSq (P u r c) ≤ valP)
    (lipPLe : ∀ u1 u2, (0 : Rational) ≤ u1 ∧ u1 ≤ 1 → (0 : Rational) ≤ u2 ∧ u2 ≤ 1 →
      ∀ r c, normSq (P u2 r c - P u1 r c) ≤ lipP * (u2 - u1) ^ 2) :
    GapPath H (mul (mul (adjoint (P 1)) H) (P 1)) := by
  let valH : Rational := Norm.matrix H
  have valHNonneg : 0 ≤ valH := Norm.matrix_nonnegative H
  have hHVal (r c : Fin n) : normSq (H r c) ≤ valH :=
    (Norm.coordinate_le_vector (H r) c).trans
      (weight_le_sum (fun i => Norm.vector (H i)) (fun i => Norm.vector_nonnegative (H i)) r)
  let nn : Rational := (n : Rational) * (n : Rational)
  have nnNonneg : 0 ≤ nn := mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n))
    (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n))
  let totalVal : Rational := nn * (nn * (valP * valH) * valP)
  have totalValNonneg : 0 ≤ totalVal :=
    mul_nonneg_direct nnNonneg (mul_nonneg_direct (mul_nonneg_direct nnNonneg (mul_nonneg_direct valPNonneg valHNonneg))
      valPNonneg)
  let totalLip : Rational := 4 * (nn * (nn * (valP * valH) * lipP))
  have totalLipNonneg : 0 ≤ totalLip :=
    mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
      (mul_nonneg_direct nnNonneg
        (mul_nonneg_direct (mul_nonneg_direct nnNonneg (mul_nonneg_direct valPNonneg valHNonneg)) lipPNonneg))
  refine ⟨⟨fun u => mul (mul (adjoint (P u)) H) (P u), cP * gH * cP, totalVal, totalLip, ?_, rfl,
    mul_pos_direct (mul_pos_direct cPPos gHPos) cPPos, totalValNonneg, totalLipNonneg, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only; rw [P0]
    have hAdj1 : adjoint (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n) = scaleIdentity 1 := by
      apply SquareMatrix.matrix_ext; intro r c
      rw [adjoint_apply, scaleIdentity_apply, scaleIdentity_apply]
      by_cases h : r = c
      · rw [ite_eq_left h.symm, ite_eq_left h]; exact (by decide +kernel : conj (1 : Canonical) = 1)
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Gaussian.Basic.conj_zero]
    rw [hAdj1]
    apply SquareMatrix.matrix_ext; intro r c
    rw [Multiplication.mul_apply]
    have h1 : sumFin (fun k : Fin n => mul (scaleIdentity (1 : Canonical)) H r k * scaleIdentity 1 k c) =
        sumFin (fun k : Fin n => if k = c then mul (scaleIdentity (1 : Canonical)) H r k else 0) := by
      apply sumFin_congr; intro k; rw [scaleIdentity_apply]
      by_cases h : k = c
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [h1, sumFin_ite_eq, Multiplication.mul_apply]
    have h2 : sumFin (fun j : Fin n => scaleIdentity (1 : Canonical) r j * H j c) =
        sumFin (fun j : Fin n => if j = r then H j c else 0) := by
      apply sumFin_congr; intro j; rw [scaleIdentity_apply]
      by_cases h : j = r
      · rw [ite_eq_left h.symm, ite_eq_left h, one_mul]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
    rw [h2, sumFin_ite_eq]
  · intro u _; exact congruence (P u) hH
  · intro u hu v
    rw [matrixVector_mul, matrixVector_mul]
    have h1 := gapPAdj u hu (matrixVector H (matrixVector (P u) v))
    have h2 := mul_le_mul_of_nonneg_left_direct (gapH (matrixVector (P u) v)) cPPos.le
    have h3 := mul_le_mul_of_nonneg_left_direct (gapP u hu v) (mul_nonneg_direct cPPos.le gHPos.le)
    exact ((by ring1 : cP * gH * cP * Norm.vector v = cP * gH * (cP * Norm.vector v)).trans_le
      (h3.trans ((by ring1 : cP * gH * Norm.vector _ = cP * (gH * Norm.vector _)).trans_le (h2.trans h1))))
  · intro u hu r c
    have hLeft : ∀ r' c', normSq (mul (adjoint (P u)) H r' c') ≤ nn * (valP * valH) :=
      mul_entry_normSq_le (adjoint (P u)) H valPNonneg valHNonneg
        (fun i j => by rw [adjoint_entry_normSq]; exact valPLe u hu j i) hHVal
    exact mul_entry_normSq_le _ (P u)
      (mul_nonneg_direct nnNonneg (mul_nonneg_direct valPNonneg valHNonneg)) valPNonneg hLeft (valPLe u hu) r c
  · intro u1 u2 hu1 hu2 r c
    let D := matrixOfFn fun i j => P u2 i j - P u1 i j
    let DA := matrixOfFn fun i j => adjoint (P u2) i j - adjoint (P u1) i j
    have hSplit : mul (mul (adjoint (P u2)) H) (P u2) r c - mul (mul (adjoint (P u1)) H) (P u1) r c =
        mul (mul DA H) (P u2) r c + mul (mul (adjoint (P u1)) H) D r c := by
      rw [Multiplication.mul_apply, Multiplication.mul_apply, Multiplication.mul_apply, Multiplication.mul_apply,
        ← sumFin_sub, ← sumFin_add]
      apply sumFin_congr; intro k
      dsimp only [D, DA]
      rw [Multiplication.mul_apply, Multiplication.mul_apply, Multiplication.mul_apply, matrixOfFn_apply,
        ← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_mul_right,
        ← sumFin_sub, ← sumFin_add]
      apply sumFin_congr; intro j
      rw [matrixOfFn_apply]
      ring1
    rw [hSplit]
    have hDLe (i j : Fin n) : normSq (D i j) ≤ lipP * (u2 - u1) ^ 2 := by
      dsimp only [D]; rw [matrixOfFn_apply]; exact lipPLe u1 u2 hu1 hu2 i j
    have hDALe (i j : Fin n) : normSq (DA i j) ≤ lipP * (u2 - u1) ^ 2 := by
      dsimp only [DA]; rw [matrixOfFn_apply, adjoint_apply, adjoint_apply, ← conjSub]
      let z := P u2 j i - P u1 j i
      have hConj : normSq (conj z) = normSq z := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
        change z.re * z.re + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im; ring1
      rw [hConj]; exact lipPLe u1 u2 hu1 hu2 j i
    have dNonneg : 0 ≤ lipP * (u2 - u1) ^ 2 := mul_nonneg_direct lipPNonneg (sq_nonneg_direct (u2 - u1))
    have hT1 : normSq (mul (mul DA H) (P u2) r c) ≤
        nn * (nn * (lipP * (u2 - u1) ^ 2 * valH) * valP) :=
      mul_entry_normSq_le (mul DA H) (P u2)
        (mul_nonneg_direct nnNonneg (mul_nonneg_direct dNonneg valHNonneg)) valPNonneg
        (mul_entry_normSq_le DA H dNonneg valHNonneg hDALe hHVal) (valPLe u2 hu2) r c
    have hT2 : normSq (mul (mul (adjoint (P u1)) H) D r c) ≤
        nn * (nn * (valP * valH) * (lipP * (u2 - u1) ^ 2)) :=
      mul_entry_normSq_le (mul (adjoint (P u1)) H) D
        (mul_nonneg_direct nnNonneg (mul_nonneg_direct valPNonneg valHNonneg)) dNonneg
        (mul_entry_normSq_le (adjoint (P u1)) H valPNonneg valHNonneg
          (fun i j => by rw [adjoint_entry_normSq]; exact valPLe u1 hu1 j i) hHVal) hDLe r c
    have hSum := normSq_add_le_two (mul (mul DA H) (P u2) r c) (mul (mul (adjoint (P u1)) H) D r c)
    exact (hSum.trans (add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct hT1 (by decide : (0 : Rational) ≤ 2))
      (mul_le_mul_of_nonneg_left_direct hT2 (by decide : (0 : Rational) ≤ 2)))).trans_eq
      (by unfold totalLip; ring1)

/-- Action gap from a two-sided unit-scaled inverse `Q` with bounded entries `normSq (Q r c) ≤ M`. -/
private theorem gap_of_unit_inverse {n : Nat} (P Q : SquareMatrix Canonical n)
    (hQP : mul Q P = scaleIdentity 1) {M : Rational} (hM : 0 ≤ M) (hQ : ∀ r c, normSq (Q r c) ≤ M)
    (v : Data.Vector Canonical n) :
    (1 / ((n : Rational) * ((n : Rational) * (n : Rational) * M) + 1)) * Norm.vector v ≤
      Norm.vector (matrixVector P v) := by
  have hQMat : Norm.matrix Q ≤ (n : Rational) * ((n : Rational) * M) := by
    unfold Norm.matrix
    have rowLe (r : Fin n) : Norm.vector (Q r) ≤ (n : Rational) * M := by
      unfold Norm.vector
      have h := sumFin_le (fun c : Fin n => hQ r c)
      rwa [sumFin_const_rat] at h
    have h := sumFin_le rowLe
    rwa [sumFin_const_rat] at h
  have hAct := Norm.matrixVector_le Q (matrixVector P v)
  rw [← matrixVector_mul, hQP, Multiplication.matrixVector_scaleIdentity] at hAct
  have hIdV : Norm.vector (Data.Vector.Basic.vectorOfFn fun i : Fin n => (1 : Canonical) * v i) = Norm.vector v := by
    rw [Norm.vector_ofFn]
    unfold Norm.vector
    apply sumFin_congr; intro i; rw [one_mul]
  rw [hIdV] at hAct
  have nNonneg : (0 : Rational) ≤ (n : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  have cPos : 0 < (n : Rational) * ((n : Rational) * (n : Rational) * M) + 1 := by
    have hNN := mul_nonneg_direct nNonneg (mul_nonneg_direct (mul_nonneg_direct nNonneg nNonneg) hM)
    have h := add_le_add_direct hNN (Basic.le_refl (1 : Rational))
    rw [zero_add] at h
    exact (by decide : (0 : Rational) < 1).trans_le h
  have hStep : Norm.vector v ≤ ((n : Rational) * ((n : Rational) * (n : Rational) * M) + 1) *
      Norm.vector (matrixVector P v) := by
    have hLe : (n : Rational) * Norm.matrix Q ≤ (n : Rational) * ((n : Rational) * (n : Rational) * M) + 1 := by
      have h1 := mul_le_mul_of_nonneg_left_direct hQMat nNonneg
      have h2 := add_le_add_direct (Basic.le_refl ((n : Rational) * ((n : Rational) * (n : Rational) * M)))
        (by decide : (0 : Rational) ≤ 1)
      rw [add_zero] at h2
      exact (h1.trans_eq (by ring1)).trans h2
    exact hAct.trans (mul_le_mul_of_nonneg_right_direct hLe (Norm.vector_nonnegative _))
  let denom : Rational := (n : Rational) * ((n : Rational) * (n : Rational) * M) + 1
  have hStep' : Norm.vector v ≤ denom * Norm.vector (matrixVector P v) := hStep
  have hDiv := mul_le_mul_of_nonneg_left_direct hStep' (inv_pos_direct cPos).le
  have hCancel : denom⁻¹ * (denom * Norm.vector (matrixVector P v)) = Norm.vector (matrixVector P v) := by
    rw [← mul_assoc, Rat.Fraction.Field.inv_mul_cancel denom cPos.ne.symm, one_mul]
  rw [hCancel] at hDiv
  have h1Div : (1 : Rational) / denom = denom⁻¹ := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, one_mul]
  change (1 / denom) * Norm.vector v ≤ Norm.vector (matrixVector P v)
  rw [h1Div]
  exact hDiv

/-- Elementary shear congruence `H ⇝ (shear i j c)* H (shear i j c)` (`i ≠ j`) is a `GapPath`. -/
theorem gapPath_shear {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H)
    {gH : Rational} (gHPos : 0 < gH) (gapH : ∀ v, gH * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (first last : Fin n) (distinct : first ≠ last) (coeff : Canonical) :
    GapPath H (mul (mul (adjoint (shear first last coeff)) H) (shear first last coeff)) := by
  let P (u : Rational) : SquareMatrix Canonical n := shear first last (⟨u, 0⟩ * coeff)
  let Q (u : Rational) : SquareMatrix Canonical n := shear first last (-(⟨u, 0⟩ * coeff))
  have hP0 : P 0 = scaleIdentity 1 := by
    apply SquareMatrix.matrix_ext; intro r c
    unfold P; rw [shear_apply, scaleIdentity_apply]
    have h0 : (⟨0, 0⟩ : Canonical) * coeff = 0 := zero_mul coeff
    rw [h0]; by_cases h : r = last ∧ c = first <;> [rw [ite_eq_left h, add_zero]; rw [ite_eq_right h, add_zero]]
  have hP1 : P 1 = shear first last coeff := by
    unfold P; rw [show (⟨1, 0⟩ : Canonical) * coeff = coeff from one_mul coeff]
  let valP : Rational := 2 + 2 * normSq coeff
  have valPNonneg : 0 ≤ valP := addNonneg (by decide : (0 : Rational) ≤ 2)
    (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (Gaussian.Norm.Basic.normSq_nonneg coeff))
  have hPQVal (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) (sgn : Canonical) (hSgn : normSq sgn = 1)
      (r c : Fin n) : normSq (shear first last (sgn * (⟨u, 0⟩ * coeff)) r c) ≤ valP := by
    rw [shear_apply]
    have h2 := normSq_add_le_two (if r = c then (1 : Canonical) else 0)
      (if r = last ∧ c = first then sgn * (⟨u, 0⟩ * coeff) else 0)
    have hA : normSq (if r = c then (1 : Canonical) else 0) ≤ 1 := by
      by_cases h : r = c
      · rw [ite_eq_left h, Gaussian.Norm.Basic.normSq_one]
      · rw [ite_eq_right h, Gaussian.Norm.Basic.normSq_zero]; exact (by decide : (0 : Rational) ≤ 1)
    have hB : normSq (if r = last ∧ c = first then sgn * (⟨u, 0⟩ * coeff) else 0) ≤ normSq coeff := by
      by_cases h : r = last ∧ c = first
      · rw [ite_eq_left h, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul, hSgn, one_mul]
        exact (mul_le_mul_of_nonneg_right_direct (unit_coeff_normSq_le_one hu).2
          (Gaussian.Norm.Basic.normSq_nonneg coeff)).trans_eq (one_mul _)
      · rw [ite_eq_right h, Gaussian.Norm.Basic.normSq_zero]; exact Gaussian.Norm.Basic.normSq_nonneg coeff
    exact (h2.trans (add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct hA (by decide : (0 : Rational) ≤ 2))
      (mul_le_mul_of_nonneg_left_direct hB (by decide : (0 : Rational) ≤ 2)))).trans_eq (by unfold valP; ring1)
  have hPVal (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) (r c : Fin n) : normSq (P u r c) ≤ valP := by
    have h := hPQVal u hu 1 Gaussian.Norm.Basic.normSq_one r c
    rwa [one_mul] at h
  have hQVal (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) (r c : Fin n) : normSq (Q u r c) ≤ valP := by
    have h := hPQVal u hu (-1) (by decide +kernel) r c
    rwa [show (-1 : Canonical) * (⟨u, 0⟩ * coeff) = -(⟨u, 0⟩ * coeff) by ring1] at h
  have hPLip (u1 u2 : Rational) (_ : (0 : Rational) ≤ u1 ∧ u1 ≤ 1) (_ : (0 : Rational) ≤ u2 ∧ u2 ≤ 1)
      (r c : Fin n) : normSq (P u2 r c - P u1 r c) ≤ normSq coeff * (u2 - u1) ^ 2 := by
    unfold P; rw [shear_apply, shear_apply]
    by_cases h : r = last ∧ c = first
    · rw [ite_eq_left h, ite_eq_left h]
      have hSub : ((if r = c then (1 : Canonical) else 0) + ⟨u2, 0⟩ * coeff) -
          ((if r = c then (1 : Canonical) else 0) + ⟨u1, 0⟩ * coeff) = ⟨u2 - u1, 0⟩ * coeff := by
        have eq1 : (⟨u2 - u1, 0⟩ : Canonical) = ⟨u2, 0⟩ - ⟨u1, 0⟩ := by
          apply Gaussian.Basic.ext <;> [rfl; exact (sub_self 0).symm]
        rw [eq1]; ring1
      rw [hSub, Gaussian.Norm.Basic.normSq_mul]
      have hDU : normSq (⟨u2 - u1, 0⟩ : Canonical) = (u2 - u1) ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change (u2 - u1) * (u2 - u1) + 0 * 0 = (u2 - u1) ^ 2; ring1
      rw [hDU]; exact (by ring1 : (u2 - u1) ^ 2 * normSq coeff = normSq coeff * (u2 - u1) ^ 2).le
    · rw [ite_eq_right h, ite_eq_right h, sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg coeff) (sq_nonneg_direct (u2 - u1))
  let cP : Rational := 1 / ((n : Rational) * ((n : Rational) * (n : Rational) * valP) + 1)
  have cPPos : 0 < cP := by
    have nNonneg : (0 : Rational) ≤ (n : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
    have hNN := mul_nonneg_direct nNonneg (mul_nonneg_direct (mul_nonneg_direct nNonneg nNonneg) valPNonneg)
    have hGe1 := add_le_add_direct hNN (Basic.le_refl (1 : Rational))
    rw [zero_add] at hGe1
    exact div_pos_direct (by decide : (0 : Rational) < 1) ((by decide : (0 : Rational) < 1).trans_le hGe1)
  have hQP (u : Rational) : mul (Q u) (P u) = scaleIdentity 1 ∧ mul (P u) (Q u) = scaleIdentity 1 := by
    have hMul (a b : Canonical) (hSum : a + b = 0) :
        mul (shear first last a) (shear first last b) = scaleIdentity 1 := by
      apply SquareMatrix.matrix_ext; intro r c
      rw [shear_mul_apply, shear_apply, shear_apply, scaleIdentity_apply]
      by_cases hrl : r = last
      · rw [ite_eq_left hrl]
        by_cases hcf : c = first
        · rw [ite_eq_left (show r = last ∧ c = first from ⟨hrl, hcf⟩),
            ite_eq_left (show first = c from hcf.symm),
            ite_eq_right (show ¬(first = last ∧ c = first) from fun h => distinct h.1),
            add_zero, mul_one, add_assoc, add_comm b a, hSum, add_zero]
        · rw [ite_eq_right (show ¬(r = last ∧ c = first) from fun h => hcf h.2),
            ite_eq_right (show ¬(first = last ∧ c = first) from fun h => hcf h.2),
            ite_eq_right (show first ≠ c from fun eq => hcf eq.symm),
            add_zero, add_zero, mul_zero, add_zero]
      · rw [ite_eq_right hrl, ite_eq_right (show ¬(r = last ∧ c = first) from fun h => hrl h.1), add_zero, add_zero]
    exact ⟨hMul _ _ (by ring1), hMul _ _ (by ring1)⟩
  have hAdjQP (u : Rational) : mul (adjoint (Q u)) (adjoint (P u)) = scaleIdentity 1 := by
    rw [← adjoint_mul, (hQP u).2]
    apply SquareMatrix.matrix_ext; intro r c
    rw [adjoint_apply, scaleIdentity_apply, scaleIdentity_apply]
    by_cases h : r = c
    · rw [ite_eq_left h.symm, ite_eq_left h]; exact (by decide +kernel : conj (1 : Canonical) = 1)
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Gaussian.Basic.conj_zero]
  have hRes := gapPath_of_congruence H hH gHPos gapH P hP0 cPPos valPNonneg
    (Gaussian.Norm.Basic.normSq_nonneg coeff)
    (fun u hu v => gap_of_unit_inverse (P u) (Q u) (hQP u).1 valPNonneg (hQVal u hu) v)
    (fun u hu v => gap_of_unit_inverse (adjoint (P u)) (adjoint (Q u)) (hAdjQP u)
      valPNonneg (fun r c => by rw [adjoint_entry_normSq]; exact hQVal u hu c r) v)
    hPVal hPLip
  rwa [hP1] at hRes

/-- Elementary upper-triangular clearing congruence `H ⇝ (clearingBasis)* H (clearingBasis)` is a `GapPath`. -/
theorem gapPath_clearing {n : Nat} (H : SquareMatrix Canonical (n + 1)) (hH : IsHermitian H)
    {gH : Rational} (gHPos : 0 < gH) (gapH : ∀ v, gH * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (col : Data.Vector Canonical n) :
    GapPath H (mul (mul (adjoint (Rectangular.transpose (Triangular.lower 1 col 1))) H)
      (Rectangular.transpose (Triangular.lower 1 col 1))) := by
  let scaleCol (u : Rational) (sgn : Canonical) : Data.Vector Canonical n :=
    Data.Vector.Basic.vectorOfFn fun i => sgn * (⟨u, 0⟩ * col i)
  let P (u : Rational) : SquareMatrix Canonical (n + 1) :=
    Rectangular.transpose (Triangular.lower 1 (scaleCol u 1) 1)
  let Q (u : Rational) : SquareMatrix Canonical (n + 1) :=
    Rectangular.transpose (Triangular.lower 1 (scaleCol u (-1)) 1)
  have hP0 : P 0 = scaleIdentity 1 := by
    apply Blocks.ext
    · dsimp only [P]; rw [Rectangular.transpose_apply, Triangular.lower_zero_zero, scaleIdentity_apply, ite_eq_left rfl]
    · intro j
      dsimp only [P, scaleCol]
      rw [Rectangular.transpose_apply, Triangular.lower_succ_zero, Data.Vector.Basic.vectorOfFn_apply,
        scaleIdentity_apply, ite_eq_right (finZeroNeSucc j)]
      change (1 : Canonical) * (0 * col j) = 0; ring1
    · intro i
      dsimp only [P]
      rw [Rectangular.transpose_apply, Triangular.lower_zero_succ, scaleIdentity_apply,
        ite_eq_right (Ne.symm (finZeroNeSucc i))]
    · intro i j
      dsimp only [P]
      rw [Rectangular.transpose_apply, Triangular.lower_succ_succ, scaleIdentity_apply, scaleIdentity_apply]
      by_cases h : i = j
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hS : i.succ ≠ j.succ := fun eq => h (finSuccInj eq)
        rw [ite_eq_right (Ne.symm h), ite_eq_right hS]
  have hP1 : P 1 = Rectangular.transpose (Triangular.lower 1 col 1) := by
    have hCol : scaleCol 1 1 = col := by
      apply Data.Vector.Basic.vector_ext; intro i
      dsimp only [scaleCol]; rw [Data.Vector.Basic.vectorOfFn_apply]
      have h1 : (⟨1, 0⟩ : Canonical) = 1 := rfl
      rw [h1, one_mul, one_mul]
    dsimp only [P]; rw [hCol]
  have hQP (u : Rational) : mul (Q u) (P u) = scaleIdentity 1 ∧ mul (P u) (Q u) = scaleIdentity 1 := by
    have hMul (a b : Data.Vector Canonical n) (hSum : ∀ i, a i + b i = 0) :
        mul (Rectangular.transpose (Triangular.lower 1 a 1))
            (Rectangular.transpose (Triangular.lower 1 b 1)) = scaleIdentity 1 := by
      apply Blocks.ext
      · rw [Multiplication.mul_apply, sumFin_succ, Rectangular.transpose_apply, Rectangular.transpose_apply,
          Triangular.lower_zero_zero, Triangular.lower_zero_zero, one_mul, scaleIdentity_apply, ite_eq_left rfl]
        have hZ : sumFin (fun k : Fin n =>
            Rectangular.transpose (Triangular.lower 1 a 1) 0 k.succ *
            Rectangular.transpose (Triangular.lower 1 b 1) k.succ 0) = 0 := by
          rw [sumFin_congr (fun k => by
            rw [Rectangular.transpose_apply, Rectangular.transpose_apply, Triangular.lower_zero_succ, mul_zero])]
          exact sumFin_zero
        rw [hZ, add_zero]
      · intro j
        rw [Multiplication.mul_apply, sumFin_succ, Rectangular.transpose_apply, Rectangular.transpose_apply,
          Triangular.lower_zero_zero, Triangular.lower_succ_zero, one_mul,
          scaleIdentity_apply, ite_eq_right (finZeroNeSucc j)]
        have hTail : sumFin (fun k : Fin n =>
            Rectangular.transpose (Triangular.lower 1 a 1) 0 k.succ *
            Rectangular.transpose (Triangular.lower 1 b 1) k.succ j.succ) = a j := by
          have hEq : sumFin (fun k : Fin n =>
              Rectangular.transpose (Triangular.lower 1 a 1) 0 k.succ *
              Rectangular.transpose (Triangular.lower 1 b 1) k.succ j.succ) =
              sumFin (fun k : Fin n => if k = j then a k else 0) := by
            apply sumFin_congr; intro k
            rw [Rectangular.transpose_apply, Rectangular.transpose_apply,
              Triangular.lower_succ_zero, Triangular.lower_succ_succ, scaleIdentity_apply]
            by_cases h : k = j
            · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
            · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
          rw [hEq, sumFin_ite_eq]
        rw [hTail, add_comm, hSum j]
      · intro i
        rw [Multiplication.mul_apply, sumFin_succ, Rectangular.transpose_apply, Rectangular.transpose_apply,
          Triangular.lower_zero_succ, zero_mul, zero_add, scaleIdentity_apply, ite_eq_right (Ne.symm (finZeroNeSucc i))]
        have hZ : sumFin (fun k : Fin n =>
            Rectangular.transpose (Triangular.lower 1 a 1) i.succ k.succ *
            Rectangular.transpose (Triangular.lower 1 b 1) k.succ 0) = 0 := by
          rw [sumFin_congr (fun k => by
            rw [Rectangular.transpose_apply, Rectangular.transpose_apply, Triangular.lower_zero_succ, mul_zero])]
          exact sumFin_zero
        exact hZ
      · intro i j
        rw [Multiplication.mul_apply, sumFin_succ, Rectangular.transpose_apply,
          Triangular.lower_zero_succ,
          zero_mul, zero_add, scaleIdentity_apply]
        have hEq : sumFin (fun k : Fin n =>
            Rectangular.transpose (Triangular.lower 1 a 1) i.succ k.succ *
            Rectangular.transpose (Triangular.lower 1 b 1) k.succ j.succ) =
            sumFin (fun k : Fin n => if k = i then (if j = k then (1 : Canonical) else 0) else 0) := by
          apply sumFin_congr; intro k
          rw [Rectangular.transpose_apply, Rectangular.transpose_apply,
            Triangular.lower_succ_succ, Triangular.lower_succ_succ, scaleIdentity_apply, scaleIdentity_apply]
          by_cases h : k = i
          · rw [ite_eq_left h, ite_eq_left h, one_mul]
          · rw [ite_eq_right h, ite_eq_right h, zero_mul]
        rw [hEq, sumFin_ite_eq]
        by_cases h : i = j
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right (fun eq => h (finSuccInj eq))]
    exact ⟨hMul _ _ (fun i => by dsimp only [scaleCol]; rw [Data.Vector.Basic.vectorOfFn_apply,
        Data.Vector.Basic.vectorOfFn_apply]; ring1),
      hMul _ _ (fun i => by dsimp only [scaleCol]; rw [Data.Vector.Basic.vectorOfFn_apply,
        Data.Vector.Basic.vectorOfFn_apply]; ring1)⟩
  let colBound : Rational := Norm.vector col
  have colBoundNonneg : 0 ≤ colBound := Norm.vector_nonnegative col
  let valP : Rational := 1 + colBound
  have valPNonneg : 0 ≤ valP := addNonneg (by decide : (0 : Rational) ≤ 1) colBoundNonneg
  have hPQVal (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) (sgn : Canonical) (hSgn : normSq sgn = 1)
      (r c : Fin (n + 1)) :
      normSq (Rectangular.transpose (Triangular.lower 1 (scaleCol u sgn) 1) r c) ≤ valP := by
    refine _root_.Fin.cases ?_ (fun i => ?_) r <;> refine _root_.Fin.cases ?_ (fun j => ?_) c
    · rw [Rectangular.transpose_apply, Triangular.lower_zero_zero, Gaussian.Norm.Basic.normSq_one]
      have h := add_le_add_direct (Basic.le_refl (1 : Rational)) colBoundNonneg
      rwa [add_zero] at h
    · rw [Rectangular.transpose_apply, Triangular.lower_succ_zero]
      dsimp only [scaleCol]
      rw [Data.Vector.Basic.vectorOfFn_apply, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul,
        hSgn, one_mul]
      have h1 : normSq (⟨u, 0⟩ : Canonical) * normSq (col j) ≤ colBound :=
        (mul_le_mul_direct (unit_coeff_normSq_le_one hu).2 (Norm.coordinate_le_vector col j)
          (Gaussian.Norm.Basic.normSq_nonneg _) (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
      have h2 := add_le_add_direct (by decide : (0 : Rational) ≤ 1) h1
      rwa [zero_add] at h2
    · rw [Rectangular.transpose_apply, Triangular.lower_zero_succ, Gaussian.Norm.Basic.normSq_zero]
      exact valPNonneg
    · rw [Rectangular.transpose_apply, Triangular.lower_succ_succ, scaleIdentity_apply]
      by_cases h : j = i
      · rw [ite_eq_left h, Gaussian.Norm.Basic.normSq_one]
        have h1 := add_le_add_direct (Basic.le_refl (1 : Rational)) colBoundNonneg
        rwa [add_zero] at h1
      · rw [ite_eq_right h, Gaussian.Norm.Basic.normSq_zero]; exact valPNonneg
  have hPLip (u1 u2 : Rational) (_ : (0 : Rational) ≤ u1 ∧ u1 ≤ 1) (_ : (0 : Rational) ≤ u2 ∧ u2 ≤ 1)
      (r c : Fin (n + 1)) : normSq (P u2 r c - P u1 r c) ≤ colBound * (u2 - u1) ^ 2 := by
    refine _root_.Fin.cases ?_ (fun i => ?_) r <;> refine _root_.Fin.cases ?_ (fun j => ?_) c
    · dsimp only [P]; rw [Rectangular.transpose_apply, Rectangular.transpose_apply,
        Triangular.lower_zero_zero, Triangular.lower_zero_zero, sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact mul_nonneg_direct colBoundNonneg (sq_nonneg_direct (u2 - u1))
    · dsimp only [P, scaleCol]; rw [Rectangular.transpose_apply, Rectangular.transpose_apply,
        Triangular.lower_succ_zero, Triangular.lower_succ_zero, Data.Vector.Basic.vectorOfFn_apply,
        Data.Vector.Basic.vectorOfFn_apply]
      have hSub : (1 : Canonical) * (⟨u2, 0⟩ * col j) - 1 * (⟨u1, 0⟩ * col j) = ⟨u2 - u1, 0⟩ * col j := by
        have eq1 : (⟨u2 - u1, 0⟩ : Canonical) = ⟨u2, 0⟩ - ⟨u1, 0⟩ := by
          apply Gaussian.Basic.ext <;> [rfl; exact (sub_self 0).symm]
        rw [eq1]; ring1
      rw [hSub, Gaussian.Norm.Basic.normSq_mul]
      have hDU : normSq (⟨u2 - u1, 0⟩ : Canonical) = (u2 - u1) ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change (u2 - u1) * (u2 - u1) + 0 * 0 = (u2 - u1) ^ 2; ring1
      rw [hDU]
      exact (mul_le_mul_of_nonneg_left_direct (Norm.coordinate_le_vector col j)
        (sq_nonneg_direct (u2 - u1))).trans_eq (by ring1)
    · dsimp only [P]; rw [Rectangular.transpose_apply, Rectangular.transpose_apply,
        Triangular.lower_zero_succ, Triangular.lower_zero_succ, sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact mul_nonneg_direct colBoundNonneg (sq_nonneg_direct (u2 - u1))
    · dsimp only [P]; rw [Rectangular.transpose_apply, Rectangular.transpose_apply,
        Triangular.lower_succ_succ, Triangular.lower_succ_succ, sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact mul_nonneg_direct colBoundNonneg (sq_nonneg_direct (u2 - u1))
  let m : Rational := ((n + 1 : Nat) : Rational)
  let cP : Rational := 1 / (m * (m * m * valP) + 1)
  have cPPos : 0 < cP := by
    have mNonneg : 0 ≤ m := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
    have hNN := mul_nonneg_direct mNonneg (mul_nonneg_direct (mul_nonneg_direct mNonneg mNonneg) valPNonneg)
    have hGe1 := add_le_add_direct hNN (Basic.le_refl (1 : Rational))
    rw [zero_add] at hGe1
    exact div_pos_direct (by decide : (0 : Rational) < 1) ((by decide : (0 : Rational) < 1).trans_le hGe1)
  have hRes := gapPath_of_congruence H hH gHPos gapH P hP0 cPPos valPNonneg colBoundNonneg
    (fun u hu v => gap_of_unit_inverse (P u) (Q u) (hQP u).1 valPNonneg
      (hPQVal u hu (-1) (by decide +kernel)) v)
    (fun u hu v => gap_of_unit_inverse (adjoint (P u)) (adjoint (Q u))
      (by rw [← adjoint_mul, (hQP u).2, adjoint_unit]) valPNonneg
      (fun r c => by rw [adjoint_entry_normSq]; exact hPQVal u hu (-1) (by decide +kernel) c r) v)
    (fun u hu => hPQVal u hu 1 Gaussian.Norm.Basic.normSq_one) hPLip
  rwa [hP1] at hRes

/-- Unitary-scaled transposition matrix `U(u)` on `{0, pivot}` (`pivot ≠ 0`):
`[[1 - u^2, 2 i u], [2 i u, 1 - u^2]]` on `{0, pivot}` and `1` elsewhere. -/
private def swapRot {n : Nat} (pivot : Fin (n + 1)) (u : Rational) : SquareMatrix Canonical (n + 1) :=
  matrixOfFn fun r c =>
    if r = 0 ∧ c = 0 then ⟨1 - u ^ 2, 0⟩
    else if r = pivot ∧ c = pivot then ⟨1 - u ^ 2, 0⟩
    else if r = 0 ∧ c = pivot then ⟨0, 2 * u⟩
    else if r = pivot ∧ c = 0 then ⟨0, 2 * u⟩
    else if r = c then 1 else 0

/-- Diagonal phase matrix `D(u)` scaling `{0, pivot}` by `(1 - u) (2 i) + u` and fixing all other coordinates. -/
private def swapPhase {n : Nat} (pivot : Fin (n + 1)) (u : Rational) : SquareMatrix Canonical (n + 1) :=
  matrixOfFn fun r c =>
    if r = c then (if r = 0 ∨ r = pivot then ⟨u, 2 * (1 - u)⟩ else 1) else 0

/-- Elementary 2×2 unitary-scaled rotation quadrance identity. -/
private theorem swapRot_pair_normSq (u sgn a b c d : Rational) (hSgn : sgn ^ 2 = 1) :
    ((1 - u ^ 2) * a - 0 * b + (0 * c - 2 * sgn * u * d)) *
        ((1 - u ^ 2) * a - 0 * b + (0 * c - 2 * sgn * u * d)) +
      ((1 - u ^ 2) * b + 0 * a + (0 * d + 2 * sgn * u * c)) *
        ((1 - u ^ 2) * b + 0 * a + (0 * d + 2 * sgn * u * c)) +
      ((0 * a - 2 * sgn * u * b + ((1 - u ^ 2) * c - 0 * d)) *
        (0 * a - 2 * sgn * u * b + ((1 - u ^ 2) * c - 0 * d)) +
      (0 * b + 2 * sgn * u * a + ((1 - u ^ 2) * d + 0 * c)) *
        (0 * b + 2 * sgn * u * a + ((1 - u ^ 2) * d + 0 * c))) =
      (1 + u ^ 2) ^ 2 * (a * a + b * b + (c * c + d * d)) := by
  have h1 : (1 - u ^ 2) ^ 2 + (2 * sgn * u) ^ 2 = (1 + u ^ 2) ^ 2 := by
    calc
      (1 - u ^ 2) ^ 2 + (2 * sgn * u) ^ 2 = (1 - u ^ 2) ^ 2 + 4 * sgn ^ 2 * u ^ 2 := by ring1
      _ = (1 - u ^ 2) ^ 2 + 4 * 1 * u ^ 2 := by rw [hSgn]
      _ = (1 + u ^ 2) ^ 2 := by ring1
  calc
    _ = ((1 - u ^ 2) ^ 2 + (2 * sgn * u) ^ 2) * (a * a + b * b + (c * c + d * d)) := by ring1
    _ = (1 + u ^ 2) ^ 2 * (a * a + b * b + (c * c + d * d)) := by rw [h1]

/-- Simultaneous coordinate transposition `H ⇝ Permutation.pivotMatrix H pivot pivot` is `GapHomotopic`. -/
theorem gapHomotopic_permute {n : Nat} (H : SquareMatrix Canonical (n + 1)) (hH : IsHermitian H)
    {gH : Rational} (gHPos : 0 < gH) (gapH : ∀ v, gH * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (pivot : Fin (n + 1)) :
    GapHomotopic H (Permutation.pivotMatrix H pivot pivot) := by
  by_cases hZero : pivot = 0
  · subst hZero
    have hEq : Permutation.pivotMatrix H 0 0 = H := by
      apply SquareMatrix.matrix_ext; intro r c
      unfold Permutation.pivotMatrix
      rw [Permutation.swapColumns_apply, Permutation.swapRows_apply]
      have hFix (i : Fin (n + 1)) : Fin.swapZero (0 : Fin (n + 1)) i = i := by
        unfold Fin.swapZero
        by_cases h0 : i = 0
        · rw [ite_eq_left h0, h0]
        · rw [ite_eq_right h0, ite_eq_right h0]
      rw [hFix, hFix]
    rw [hEq]; exact .refl H
  · -- Step 1: `H ⇝ (swapRot pivot 1)* H (swapRot pivot 1)` via `u ↦ swapRot pivot u`.
    have hP0 : swapRot pivot 0 = scaleIdentity 1 := by
      apply SquareMatrix.matrix_ext; intro r c
      unfold swapRot; rw [matrixOfFn_apply, scaleIdentity_apply]
      have h10 : (⟨1 - (0 : Rational) ^ 2, 0⟩ : Canonical) = 1 := by decide +kernel
      have h20 : (⟨0, 2 * (0 : Rational)⟩ : Canonical) = 0 := by decide +kernel
      by_cases h1 : r = 0 ∧ c = 0
      · rw [ite_eq_left h1, h10, ite_eq_left (h1.1.trans h1.2.symm)]
      · rw [ite_eq_right h1]
        by_cases h2 : r = pivot ∧ c = pivot
        · rw [ite_eq_left h2, h10, ite_eq_left (h2.1.trans h2.2.symm)]
        · rw [ite_eq_right h2]
          by_cases h3 : r = 0 ∧ c = pivot
          · rw [ite_eq_left h3, h20, ite_eq_right (fun eq => hZero (h3.2.symm.trans (eq.symm.trans h3.1)))]
          · rw [ite_eq_right h3]
            by_cases h4 : r = pivot ∧ c = 0
            · rw [ite_eq_left h4, h20, ite_eq_right (fun eq => hZero (h4.1.symm.trans (eq.trans h4.2)))]
            · rw [ite_eq_right h4]
    have swapRot_mul_vec (u : Rational) (sgn : Rational) (hSgn : sgn ^ 2 = 1) (v : Data.Vector Canonical (n + 1)) :
        Norm.vector v ≤ Norm.vector (matrixVector (matrixOfFn fun r c =>
          if r = 0 ∧ c = 0 then ⟨1 - u ^ 2, 0⟩
          else if r = pivot ∧ c = pivot then ⟨1 - u ^ 2, 0⟩
          else if r = 0 ∧ c = pivot then ⟨0, 2 * sgn * u⟩
          else if r = pivot ∧ c = 0 then ⟨0, 2 * sgn * u⟩
          else if r = c then 1 else 0) v) := by
      let M : SquareMatrix Canonical (n + 1) := matrixOfFn fun r c =>
        if r = 0 ∧ c = 0 then ⟨1 - u ^ 2, 0⟩
        else if r = pivot ∧ c = pivot then ⟨1 - u ^ 2, 0⟩
        else if r = 0 ∧ c = pivot then ⟨0, 2 * sgn * u⟩
        else if r = pivot ∧ c = 0 then ⟨0, 2 * sgn * u⟩
        else if r = c then 1 else 0
      have evalRow0 : matrixVector M v 0 = ⟨1 - u ^ 2, 0⟩ * v 0 + ⟨0, 2 * sgn * u⟩ * v pivot := by
        rw [matrixVector_apply]
        have hSplit : sumFin (fun c : Fin (n + 1) => M 0 c * v c) =
            sumFin (fun c : Fin (n + 1) => (if c = 0 then ⟨1 - u ^ 2, 0⟩ * v c else 0) +
              (if c = pivot then ⟨0, 2 * sgn * u⟩ * v c else 0)) := by
          apply sumFin_congr; intro c
          dsimp only [M]; rw [matrixOfFn_apply]
          by_cases hc0 : c = 0
          · have hcp : c ≠ pivot := fun eq => hZero (eq.symm.trans hc0)
            rw [ite_eq_left ⟨rfl, hc0⟩, ite_eq_left hc0, ite_eq_right hcp, add_zero]
          · rw [ite_eq_right (fun h => hc0 h.2), ite_eq_right (fun h => hZero h.1.symm)]
            by_cases hcp : c = pivot
            · rw [ite_eq_left ⟨rfl, hcp⟩, ite_eq_right hc0, ite_eq_left hcp, zero_add]
            · rw [ite_eq_right (fun h => hcp h.2), ite_eq_right (fun h => hZero h.1.symm), ite_eq_right (Ne.symm hc0),
                zero_mul, ite_eq_right hc0, ite_eq_right hcp, add_zero]
        rw [hSplit, sumFin_add, sumFin_ite_eq, sumFin_ite_eq]
      have evalRowP : matrixVector M v pivot = ⟨0, 2 * sgn * u⟩ * v 0 + ⟨1 - u ^ 2, 0⟩ * v pivot := by
        rw [matrixVector_apply]
        have hSplit : sumFin (fun c : Fin (n + 1) => M pivot c * v c) =
            sumFin (fun c : Fin (n + 1) => (if c = 0 then ⟨0, 2 * sgn * u⟩ * v c else 0) +
              (if c = pivot then ⟨1 - u ^ 2, 0⟩ * v c else 0)) := by
          apply sumFin_congr; intro c
          dsimp only [M]; rw [matrixOfFn_apply]
          rw [ite_eq_right (fun h => hZero h.1)]
          by_cases hcp : c = pivot
          · have hc0 : c ≠ 0 := fun eq => hZero (hcp.symm.trans eq)
            rw [ite_eq_left ⟨rfl, hcp⟩, ite_eq_right hc0, ite_eq_left hcp, zero_add]
          · rw [ite_eq_right (fun h => hcp h.2), ite_eq_right (fun h => hZero h.1)]
            by_cases hc0 : c = 0
            · rw [ite_eq_left ⟨rfl, hc0⟩, ite_eq_left hc0, ite_eq_right hcp, add_zero]
            · rw [ite_eq_right (fun h => hc0 h.2), ite_eq_right (Ne.symm hcp), zero_mul,
              ite_eq_right hc0, ite_eq_right hcp, add_zero]
        rw [hSplit, sumFin_add, sumFin_ite_eq, sumFin_ite_eq]
      have evalOther (r : Fin (n + 1)) (hr0 : r ≠ 0) (hrp : r ≠ pivot) : matrixVector M v r = v r := by
        rw [matrixVector_apply]
        have hEq : sumFin (fun c : Fin (n + 1) => M r c * v c) =
            sumFin (fun c : Fin (n + 1) => if c = r then v c else 0) := by
          apply sumFin_congr; intro c
          dsimp only [M]; rw [matrixOfFn_apply]
          rw [ite_eq_right (fun h => hr0 h.1), ite_eq_right (fun h => hrp h.1), ite_eq_right (fun h => hr0 h.1),
            ite_eq_right (fun h => hrp h.1)]
          by_cases h : c = r
          · rw [ite_eq_left h.symm, ite_eq_left h, one_mul]
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
        rw [hEq, sumFin_ite_eq]
      have pairEq : normSq (matrixVector M v 0) + normSq (matrixVector M v pivot) =
          (1 + u ^ 2) ^ 2 * (normSq (v 0) + normSq (v pivot)) := by
        rw [evalRow0, evalRowP, Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical,
          Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
        exact swapRot_pair_normSq u sgn (v 0).re (v 0).im (v pivot).re (v pivot).im hSgn
      have pairGe : normSq (v 0) + normSq (v pivot) ≤
          normSq (matrixVector M v 0) + normSq (matrixVector M v pivot) := by
        rw [pairEq]
        have hGe1 : (1 : Rational) ≤ (1 + u ^ 2) ^ 2 := by
          have h1 : (1 : Rational) ≤ 1 + u ^ 2 := by
            have := add_le_add_direct (Basic.le_refl (1 : Rational)) (sq_nonneg_direct u)
            rwa [add_zero] at this
          rw [pow_two]; exact (one_mul 1).symm.trans_le
            (mul_le_mul_direct h1 h1 (by decide : (0 : Rational) ≤ 1) ((by decide : (0 : Rational) ≤ 1).trans h1))
        exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right_direct hGe1
          (addNonneg (Gaussian.Norm.Basic.normSq_nonneg _) (Gaussian.Norm.Basic.normSq_nonneg _)))
      -- Compare the full vector norms by separating indices `{0, pivot}` from the rest.
      have splitSum (f : Fin (n + 1) → Rational) :
          sumFin f = f 0 + f pivot + sumFin (fun r => if r = 0 ∨ r = pivot then 0 else f r) := by
        have hEq : sumFin f = sumFin (fun r => (if r = 0 then f r else 0) +
            ((if r = pivot then f r else 0) + (if r = 0 ∨ r = pivot then 0 else f r))) := by
          apply sumFin_congr; intro r
          by_cases hr0 : r = 0
          · have hrp : r ≠ pivot := fun eq => hZero (eq.symm.trans hr0)
            rw [ite_eq_left hr0, ite_eq_right hrp, ite_eq_left (Or.inl hr0), add_zero, add_zero]
          · by_cases hrp : r = pivot
            · rw [ite_eq_right hr0, ite_eq_left hrp, ite_eq_left (Or.inr hrp), zero_add, add_zero]
            · rw [ite_eq_right hr0, ite_eq_right hrp, ite_eq_right (fun h => h.elim hr0 hrp), zero_add, zero_add]
        rw [hEq, sumFin_add, sumFin_add, sumFin_ite_eq, sumFin_ite_eq]
        ring1
      unfold Norm.vector
      rw [splitSum (fun r => normSq (v r)), splitSum (fun r => normSq (matrixVector M v r))]
      have hRestEq : sumFin (fun r => if r = 0 ∨ r = pivot then 0 else normSq (v r)) =
          sumFin (fun r => if r = 0 ∨ r = pivot then 0 else normSq (matrixVector M v r)) := by
        apply sumFin_congr; intro r
        by_cases h : r = 0 ∨ r = pivot
        · rw [ite_eq_left h, ite_eq_left h]
        · have hr0 : r ≠ 0 := fun e => h (Or.inl e)
          have hrp : r ≠ pivot := fun e => h (Or.inr e)
          rw [ite_eq_right h, ite_eq_right h, evalOther r hr0 hrp]
      rw [hRestEq]
      exact add_le_add_direct pairGe (Basic.le_refl _)
    have swapRot_adj (u : Rational) : adjoint (swapRot pivot u) = matrixOfFn fun r c =>
        if r = 0 ∧ c = 0 then ⟨1 - u ^ 2, 0⟩
        else if r = pivot ∧ c = pivot then ⟨1 - u ^ 2, 0⟩
        else if r = 0 ∧ c = pivot then ⟨0, 2 * (-1) * u⟩
        else if r = pivot ∧ c = 0 then ⟨0, 2 * (-1) * u⟩
        else if r = c then 1 else 0 := by
      apply SquareMatrix.matrix_ext; intro r c
      rw [adjoint_apply, swapRot, matrixOfFn_apply, matrixOfFn_apply]
      have hC1 : conj (⟨1 - u ^ 2, 0⟩ : Canonical) = ⟨1 - u ^ 2, 0⟩ := by
        apply Gaussian.Basic.ext
        · rfl
        · exact (by decide : -(0 : Rational) = 0)
      have hC2 : conj (⟨0, 2 * u⟩ : Canonical) = ⟨0, 2 * (-1) * u⟩ := by
        apply Gaussian.Basic.ext
        · rfl
        · change -(2 * u) = 2 * (-1) * u; ring1
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hc0 : c = 0
        · subst hc0; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, hC1]
        · by_cases hcp : c = pivot
          · rw [ite_eq_right (show ¬(c = 0 ∧ (0 : Fin (n + 1)) = 0) from fun h => hc0 h.1),
              ite_eq_right (show ¬(c = pivot ∧ (0 : Fin (n + 1)) = pivot) from fun h => hZero h.2.symm),
              ite_eq_right (show ¬(c = 0 ∧ (0 : Fin (n + 1)) = pivot) from fun h => hc0 h.1),
              ite_eq_left (show c = pivot ∧ (0 : Fin (n + 1)) = 0 from ⟨hcp, rfl⟩),
              ite_eq_right (show ¬((0 : Fin (n + 1)) = 0 ∧ c = 0) from fun h => hc0 h.2),
              ite_eq_right (show ¬((0 : Fin (n + 1)) = pivot ∧ c = pivot) from fun h => hZero h.1.symm),
              ite_eq_left (show (0 : Fin (n + 1)) = 0 ∧ c = pivot from ⟨rfl, hcp⟩), hC2]
          · rw [ite_eq_right (show ¬(c = 0 ∧ (0 : Fin (n + 1)) = 0) from fun h => hc0 h.1),
              ite_eq_right (show ¬(c = pivot ∧ (0 : Fin (n + 1)) = pivot) from fun h => hcp h.1),
              ite_eq_right (show ¬(c = 0 ∧ (0 : Fin (n + 1)) = pivot) from fun h => hc0 h.1),
              ite_eq_right (show ¬(c = pivot ∧ (0 : Fin (n + 1)) = 0) from fun h => hcp h.1),
              ite_eq_right (show ¬((0 : Fin (n + 1)) = 0 ∧ c = 0) from fun h => hc0 h.2),
              ite_eq_right (show ¬((0 : Fin (n + 1)) = pivot ∧ c = pivot) from fun h => hZero h.1.symm),
              ite_eq_right (show ¬((0 : Fin (n + 1)) = 0 ∧ c = pivot) from fun h => hcp h.2),
              ite_eq_right (show ¬((0 : Fin (n + 1)) = pivot ∧ c = 0) from fun h => hZero h.1.symm),
              ite_eq_right hc0, ite_eq_right (Ne.symm hc0), Gaussian.Basic.conj_zero]
      · by_cases hrp : r = pivot
        · by_cases hc0 : c = 0
          · subst hc0
            rw [ite_eq_right (show ¬((0 : Fin (n + 1)) = 0 ∧ r = 0) from fun h => hr0 h.2),
              ite_eq_right (show ¬((0 : Fin (n + 1)) = pivot ∧ r = pivot) from fun h => hZero h.1.symm),
              ite_eq_left (show (0 : Fin (n + 1)) = 0 ∧ r = pivot from ⟨rfl, hrp⟩),
              ite_eq_right (show ¬(r = 0 ∧ (0 : Fin (n + 1)) = 0) from fun h => hr0 h.1),
              ite_eq_right (show ¬(r = pivot ∧ (0 : Fin (n + 1)) = pivot) from fun h => hZero h.2.symm),
              ite_eq_right (show ¬(r = 0 ∧ (0 : Fin (n + 1)) = pivot) from fun h => hr0 h.1),
              ite_eq_left (show r = pivot ∧ (0 : Fin (n + 1)) = 0 from ⟨hrp, rfl⟩), hC2]
          · by_cases hcp : c = pivot
            · rw [ite_eq_right (show ¬(c = 0 ∧ r = 0) from fun h => hc0 h.1),
                ite_eq_left (show c = pivot ∧ r = pivot from ⟨hcp, hrp⟩),
                ite_eq_right (show ¬(r = 0 ∧ c = 0) from fun h => hr0 h.1),
                ite_eq_left (show r = pivot ∧ c = pivot from ⟨hrp, hcp⟩), hC1]
            · rw [ite_eq_right (show ¬(c = 0 ∧ r = 0) from fun h => hc0 h.1),
                ite_eq_right (show ¬(c = pivot ∧ r = pivot) from fun h => hcp h.1),
                ite_eq_right (show ¬(c = 0 ∧ r = pivot) from fun h => hc0 h.1),
                ite_eq_right (show ¬(c = pivot ∧ r = 0) from fun h => hcp h.1),
                ite_eq_right (show ¬(r = 0 ∧ c = 0) from fun h => hr0 h.1),
                ite_eq_right (show ¬(r = pivot ∧ c = pivot) from fun h => hcp h.2),
                ite_eq_right (show ¬(r = 0 ∧ c = pivot) from fun h => hr0 h.1),
                ite_eq_right (show ¬(r = pivot ∧ c = 0) from fun h => hc0 h.2),
                ite_eq_right (show c ≠ r from fun eq => hcp (eq.trans hrp)),
                ite_eq_right (show r ≠ c from fun eq => hcp (eq.symm.trans hrp)),
                Gaussian.Basic.conj_zero]
        · rw [ite_eq_right (show ¬(c = 0 ∧ r = 0) from fun h => hr0 h.2),
            ite_eq_right (show ¬(c = pivot ∧ r = pivot) from fun h => hrp h.2),
            ite_eq_right (show ¬(c = 0 ∧ r = pivot) from fun h => hrp h.2),
            ite_eq_right (show ¬(c = pivot ∧ r = 0) from fun h => hr0 h.2),
            ite_eq_right (show ¬(r = 0 ∧ c = 0) from fun h => hr0 h.1),
            ite_eq_right (show ¬(r = pivot ∧ c = pivot) from fun h => hrp h.1),
            ite_eq_right (show ¬(r = 0 ∧ c = pivot) from fun h => hr0 h.1),
            ite_eq_right (show ¬(r = pivot ∧ c = 0) from fun h => hrp h.1)]
          by_cases h5 : r = c
          · rw [ite_eq_left h5.symm, ite_eq_left h5]; exact (by decide +kernel : conj (1 : Canonical) = 1)
          · rw [ite_eq_right (Ne.symm h5), ite_eq_right h5, Gaussian.Basic.conj_zero]
    have step1 : GapPath H (mul (mul (adjoint (swapRot pivot 1)) H) (swapRot pivot 1)) := by
      apply gapPath_of_congruence H hH gHPos gapH (swapRot pivot) hP0
        (by decide : (0 : Rational) < 1) (by decide : (0 : Rational) ≤ 4) (by decide : (0 : Rational) ≤ 4)
      · intro u _ v
        rw [one_mul]
        have h := swapRot_mul_vec u 1 (by decide) v
        have hEq : swapRot pivot u = matrixOfFn fun r c =>
            if r = 0 ∧ c = 0 then ⟨1 - u ^ 2, 0⟩
            else if r = pivot ∧ c = pivot then ⟨1 - u ^ 2, 0⟩
            else if r = 0 ∧ c = pivot then ⟨0, 2 * 1 * u⟩
            else if r = pivot ∧ c = 0 then ⟨0, 2 * 1 * u⟩
            else if r = c then 1 else 0 := by
          apply SquareMatrix.matrix_ext; intro r c; unfold swapRot
          rw [matrixOfFn_apply, matrixOfFn_apply, mul_one]
        rwa [← hEq] at h
      · intro u _ v
        rw [one_mul, swapRot_adj]
        exact swapRot_mul_vec u (-1) (by decide) v
      · intro u hu r c
        unfold swapRot; rw [matrixOfFn_apply]
        have huSq : u ^ 2 ≤ 1 := by
          rw [pow_two]; exact (mul_le_mul_direct hu.2 hu.2 hu.1 (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
        have h1u : normSq (⟨1 - u ^ 2, 0⟩ : Canonical) ≤ 4 := by
          rw [Gaussian.Norm.Basic.normSq_eq_canonical]
          have hNN : 0 ≤ 1 - u ^ 2 := sub_nonneg_direct huSq
          have hLe1 : 1 - u ^ 2 ≤ 1 := by
            have h := add_le_add_direct (Basic.le_refl (1 - u ^ 2)) (sq_nonneg_direct u)
            rw [add_zero] at h; exact h.trans_eq (by ring1)
          change (1 - u ^ 2) * (1 - u ^ 2) + 0 * 0 ≤ 4
          rw [mul_zero, add_zero]
          exact ((mul_le_mul_direct hLe1 hLe1 hNN (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)).trans
            (by decide : (1 : Rational) ≤ 4)
        have h2u : normSq (⟨0, 2 * u⟩ : Canonical) ≤ 4 := by
          rw [Gaussian.Norm.Basic.normSq_eq_canonical]
          change 0 * 0 + (2 * u) * (2 * u) ≤ 4
          have hEq : (0 : Rational) * 0 + (2 * u) * (2 * u) = 4 * u ^ 2 := by ring1
          rw [hEq]
          exact (mul_le_mul_of_nonneg_left_direct huSq (by decide : (0 : Rational) ≤ 4)).trans_eq (mul_one 4)
        by_cases h1 : r = 0 ∧ c = 0
        · rw [ite_eq_left h1]; exact h1u
        · rw [ite_eq_right h1]; by_cases h2 : r = pivot ∧ c = pivot
          · rw [ite_eq_left h2]; exact h1u
          · rw [ite_eq_right h2]; by_cases h3 : r = 0 ∧ c = pivot
            · rw [ite_eq_left h3]; exact h2u
            · rw [ite_eq_right h3]; by_cases h4 : r = pivot ∧ c = 0
              · rw [ite_eq_left h4]; exact h2u
              · rw [ite_eq_right h4]; by_cases h5 : r = c
                · rw [ite_eq_left h5, Gaussian.Norm.Basic.normSq_one]; exact (by decide : (1 : Rational) ≤ 4)
                · rw [ite_eq_right h5, Gaussian.Norm.Basic.normSq_zero]; exact (by decide : (0 : Rational) ≤ 4)
      · intro u1 u2 hu1 hu2 r c
        unfold swapRot; rw [matrixOfFn_apply, matrixOfFn_apply]
        have hSumLe2 : (u2 + u1) ^ 2 ≤ 4 := by
          have hSum : u2 + u1 ≤ 2 := (add_le_add_direct hu2.2 hu1.2).trans_eq (by decide)
          have hNN : 0 ≤ u2 + u1 := addNonneg hu2.1 hu1.1
          rw [pow_two]; exact (mul_le_mul_direct hSum hSum hNN (by decide : (0 : Rational) ≤ 2)).trans_eq (by decide)
        have hDiffSq : normSq ((⟨1 - u2 ^ 2, 0⟩ : Canonical) - ⟨1 - u1 ^ 2, 0⟩) ≤ 4 * (u2 - u1) ^ 2 := by
          rw [Gaussian.Norm.Basic.normSq_eq_canonical]
          change ((1 - u2 ^ 2) - (1 - u1 ^ 2)) * ((1 - u2 ^ 2) - (1 - u1 ^ 2)) + (0 - 0) * (0 - 0) ≤ _
          rw [show ((1 - u2 ^ 2) - (1 - u1 ^ 2)) * ((1 - u2 ^ 2) - (1 - u1 ^ 2)) + (0 - 0) * (0 - 0) =
            (u2 + u1) ^ 2 * (u2 - u1) ^ 2 by ring1]
          exact mul_le_mul_of_nonneg_right_direct hSumLe2 (sq_nonneg_direct (u2 - u1))
        have hDiff2 : normSq ((⟨0, 2 * u2⟩ : Canonical) - ⟨0, 2 * u1⟩) ≤ 4 * (u2 - u1) ^ 2 := by
          rw [Gaussian.Norm.Basic.normSq_eq_canonical]
          change (0 - 0) * (0 - 0) + (2 * u2 - 2 * u1) * (2 * u2 - 2 * u1) ≤ _
          exact (by ring1 : (0 - 0) * (0 - 0) + (2 * u2 - 2 * u1) * (2 * u2 - 2 * u1) = 4 * (u2 - u1) ^ 2).le
        have hZeroLe : (0 : Rational) ≤ 4 * (u2 - u1) ^ 2 :=
          mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (sq_nonneg_direct (u2 - u1))
        by_cases h1 : r = 0 ∧ c = 0
        · rw [ite_eq_left h1, ite_eq_left h1]; exact hDiffSq
        · rw [ite_eq_right h1, ite_eq_right h1]; by_cases h2 : r = pivot ∧ c = pivot
          · rw [ite_eq_left h2, ite_eq_left h2]; exact hDiffSq
          · rw [ite_eq_right h2, ite_eq_right h2]; by_cases h3 : r = 0 ∧ c = pivot
            · rw [ite_eq_left h3, ite_eq_left h3]; exact hDiff2
            · rw [ite_eq_right h3, ite_eq_right h3]; by_cases h4 : r = pivot ∧ c = 0
              · rw [ite_eq_left h4, ite_eq_left h4]; exact hDiff2
              · rw [ite_eq_right h4, ite_eq_right h4, sub_self, Gaussian.Norm.Basic.normSq_zero]; exact hZeroLe
    -- Step 2: `swapRot pivot 1 = mul (Permutation.matrix pivot) (swapPhase pivot 0)`, so
    -- `u ↦ (swapPhase pivot u)* (Permutation.pivotMatrix H pivot pivot) (swapPhase pivot u)` connects
    -- `(swapRot pivot 1)* H (swapRot pivot 1)` to `Permutation.pivotMatrix H pivot pivot`!
    have hFactor : swapRot pivot 1 = mul (Permutation.matrix pivot) (swapPhase pivot 0) := by
      apply SquareMatrix.matrix_ext; intro r c
      rw [swapRot, matrixOfFn_apply, Multiplication.mul_apply]
      have hPermRow (k : Fin (n + 1)) :
          Permutation.matrix (K := Canonical) pivot r k = if k = Fin.swapZero pivot r then 1 else 0 := by
        unfold Permutation.matrix
        rw [Permutation.swapRows_apply, scaleIdentity_apply]
        by_cases h : k = Fin.swapZero pivot r
        · rw [ite_eq_left h.symm, ite_eq_left h]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
      have hSum : sumFin (fun k : Fin (n + 1) => Permutation.matrix pivot r k * swapPhase pivot 0 k c) =
          swapPhase pivot 0 (Fin.swapZero pivot r) c := by
        have eq1 : sumFin (fun k : Fin (n + 1) => Permutation.matrix pivot r k * swapPhase pivot 0 k c) =
            sumFin (fun k : Fin (n + 1) => if k = Fin.swapZero pivot r then swapPhase pivot 0 k c else 0) := by
          apply sumFin_congr; intro k; rw [hPermRow]
          by_cases h : k = Fin.swapZero pivot r
          · rw [ite_eq_left h, ite_eq_left h, one_mul]
          · rw [ite_eq_right h, ite_eq_right h, zero_mul]
        rw [eq1, sumFin_ite_eq]
      rw [hSum, swapPhase, matrixOfFn_apply]
      have h0 : (⟨1 - (1 : Rational) ^ 2, 0⟩ : Canonical) = 0 := by decide +kernel
      have h2 : (⟨0, 2 * (1 : Rational)⟩ : Canonical) = ⟨0, 2 * (1 - 0)⟩ := by decide +kernel
      by_cases hr0 : r = 0
      · subst hr0
        rw [Fin.swapZero_zero]
        by_cases hc0 : c = 0
        · subst hc0; rw [ite_eq_left ⟨rfl, rfl⟩, h0, ite_eq_right hZero]
        · rw [ite_eq_right (fun h => hc0 h.2), ite_eq_right (fun h => hZero h.1.symm)]
          by_cases hcp : c = pivot
          · subst hcp; rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, ite_eq_left (Or.inr rfl), h2]
          · rw [ite_eq_right (fun h => hcp h.2), ite_eq_right (fun h => hZero h.1.symm), ite_eq_right (Ne.symm hc0),
              ite_eq_right (Ne.symm hcp)]
      · by_cases hrp : r = pivot
        · have hSw : Fin.swapZero pivot r = 0 := by
            rw [hrp]; unfold Fin.swapZero; rw [ite_eq_right hZero, ite_eq_left rfl]
          rw [hSw, ite_eq_right (fun h => hr0 h.1)]
          by_cases hcp : c = pivot
          · rw [ite_eq_left ⟨hrp, hcp⟩, h0, ite_eq_right (fun eq => hZero (hcp.symm.trans eq.symm))]
          · rw [ite_eq_right (fun h => hcp h.2), ite_eq_right (fun h => hr0 h.1)]
            by_cases hc0 : c = 0
            · subst hc0; rw [ite_eq_left ⟨hrp, rfl⟩, ite_eq_left rfl, ite_eq_left (Or.inl rfl), h2]
            · rw [ite_eq_right (fun h => hc0 h.2), ite_eq_right (fun eq => hcp (eq.symm.trans hrp)),
              ite_eq_right (Ne.symm hc0)]
        · have hSw : Fin.swapZero pivot r = r := by
            unfold Fin.swapZero; rw [ite_eq_right hr0, ite_eq_right hrp]
          rw [hSw, ite_eq_right (fun h => hr0 h.1), ite_eq_right (fun h => hrp h.1), ite_eq_right (fun h => hr0 h.1),
            ite_eq_right (fun h => hrp h.1)]
          by_cases hrc : r = c
          · rw [ite_eq_left hrc, ite_eq_left hrc, ite_eq_right (fun h => h.elim hr0 hrp)]
          · rw [ite_eq_right hrc, ite_eq_right hrc]
    let HPerm := Permutation.pivotMatrix H pivot pivot
    have hHPerm : IsHermitian HPerm := permuted_hermitian H hH pivot
    have gapHPerm (v : Data.Vector Canonical (n + 1)) : gH * Norm.vector v ≤ Norm.vector (matrixVector HPerm v) := by
      have hPermCong : HPerm = mul (mul (adjoint (Permutation.matrix pivot)) H) (Permutation.matrix pivot) :=
        (permuted_congruence H pivot).symm
      rw [hPermCong, matrixVector_mul, matrixVector_mul, permutation_adjoint]
      have permNorm (w : Data.Vector Canonical (n + 1)) :
          Norm.vector (matrixVector (Permutation.matrix pivot) w) = Norm.vector w := by
        have hRow (r : Fin (n + 1)) : matrixVector (Permutation.matrix pivot) w r = w (Fin.swapZero pivot r) := by
          rw [matrixVector_apply]
          have hEq : sumFin (fun k : Fin (n + 1) => Permutation.matrix pivot r k * w k) =
              sumFin (fun k : Fin (n + 1) => if k = Fin.swapZero pivot r then w k else 0) := by
            apply sumFin_congr; intro k
            unfold Permutation.matrix; rw [Permutation.swapRows_apply, scaleIdentity_apply]
            by_cases h : k = Fin.swapZero pivot r
            · rw [ite_eq_left h.symm, ite_eq_left h, one_mul]
            · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
          rw [hEq, sumFin_ite_eq]
        unfold Norm.vector
        rw [sumFin_congr (fun r => congrArg normSq (hRow r))]
        exact Fin.sumFin_swapZero pivot (fun i => normSq (w i))
      rw [permNorm, ← permNorm v]
      exact gapH (matrixVector (Permutation.matrix pivot) v)
    have hPhaseGap (u : Rational) (sgn : Rational) (hSgn : sgn ^ 2 = 1) (v : Data.Vector Canonical (n + 1)) :
        (4 / 5 : Rational) * Norm.vector v ≤ Norm.vector (matrixVector (matrixOfFn fun r c =>
          if r = c then (if r = 0 ∨ r = pivot then ⟨u, sgn * (2 * (1 - u))⟩ else 1) else 0) v) := by
      have hQuad : (4 / 5 : Rational) ≤ normSq (⟨u, sgn * (2 * (1 - u))⟩ : Canonical) := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        have h5Eq : 5 * (u * u + (sgn * (2 * (1 - u))) * (sgn * (2 * (1 - u)))) =
            4 + (5 * u - 4) ^ 2 + 20 * (sgn ^ 2 - 1) * (1 - u) ^ 2 := by ring1
        have h5Ge : (4 : Rational) ≤ 5 * (u * u + (sgn * (2 * (1 - u))) * (sgn * (2 * (1 - u)))) := by
          rw [h5Eq, hSgn, sub_self, mul_zero, zero_mul, add_zero]
          have h := add_le_add_direct (Basic.le_refl (4 : Rational)) (sq_nonneg_direct (5 * u - 4))
          rwa [add_zero] at h
        have hDiv := mul_le_mul_of_nonneg_left_direct h5Ge (by decide : (0 : Rational) ≤ 1 / 5)
        have hL : (1 / 5 : Rational) * 4 = 4 / 5 := by decide
        have hR : (1 / 5 : Rational) * (5 * (u * u + (sgn * (2 * (1 - u))) * (sgn * (2 * (1 - u))))) =
            u * u + (sgn * (2 * (1 - u))) * (sgn * (2 * (1 - u))) := by
          rw [← mul_assoc, show (1 / 5 : Rational) * 5 = 1 by decide, one_mul]
        rw [hL, hR] at hDiv
        exact hDiv
      have hRow (r : Fin (n + 1)) :
          matrixVector (matrixOfFn fun r c =>
            if r = c then (if r = 0 ∨ r = pivot then ⟨u, sgn * (2 * (1 - u))⟩ else 1) else 0) v r =
          (if r = 0 ∨ r = pivot then ⟨u, sgn * (2 * (1 - u))⟩ else 1) * v r := by
        rw [matrixVector_apply]
        have hEq : sumFin (fun c : Fin (n + 1) =>
            (matrixOfFn (fun r c =>
              if r = c then (if r = 0 ∨ r = pivot then ⟨u, sgn * (2 * (1 - u))⟩ else 1) else 0) r c) * v c) =
            sumFin (fun c : Fin (n + 1) =>
              if c = r then (if r = 0 ∨ r = pivot then ⟨u, sgn * (2 * (1 - u))⟩ else 1) * v c else 0) := by
          apply sumFin_congr; intro c; rw [matrixOfFn_apply]
          by_cases h : c = r
          · rw [ite_eq_left h.symm, ite_eq_left h]
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
        rw [hEq, sumFin_ite_eq]
      unfold Norm.vector
      rw [← sumFin_mul_left]
      apply sumFin_le
      intro r
      rw [hRow, Gaussian.Norm.Basic.normSq_mul]
      apply mul_le_mul_of_nonneg_right_direct _ (Gaussian.Norm.Basic.normSq_nonneg _)
      by_cases h : r = 0 ∨ r = pivot
      · rw [ite_eq_left h]; exact hQuad
      · rw [ite_eq_right h, Gaussian.Norm.Basic.normSq_one]; exact (by decide : (4 / 5 : Rational) ≤ 1)
    have hPhaseAdj (u : Rational) : adjoint (swapPhase pivot u) = matrixOfFn fun r c =>
        if r = c then (if r = 0 ∨ r = pivot then ⟨u, (-1) * (2 * (1 - u))⟩ else 1) else 0 := by
      apply SquareMatrix.matrix_ext; intro r c
      rw [adjoint_apply, swapPhase, matrixOfFn_apply, matrixOfFn_apply]
      by_cases h : r = c
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        by_cases hp : r = 0 ∨ r = pivot
        · rw [ite_eq_left hp, ite_eq_left hp]
          apply Gaussian.Basic.ext
          · rfl
          · change -(2 * (1 - u)) = (-1) * (2 * (1 - u)); ring1
        · rw [ite_eq_right hp, ite_eq_right hp]; exact (by decide +kernel : conj (1 : Canonical) = 1)
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Gaussian.Basic.conj_zero]
    have hEnd0 : mul (mul (adjoint (swapPhase pivot 0)) HPerm) (swapPhase pivot 0) =
        mul (mul (adjoint (swapRot pivot 1)) H) (swapRot pivot 1) := by
      dsimp only [HPerm]
      rw [hFactor, congruence_mul, ← permuted_congruence H pivot]
    have hEnd1 : mul (mul (adjoint (swapPhase pivot 1)) HPerm) (swapPhase pivot 1) = HPerm := by
      have hId : swapPhase pivot 1 = scaleIdentity 1 := by
        apply SquareMatrix.matrix_ext; intro r c
        rw [swapPhase, matrixOfFn_apply, scaleIdentity_apply]
        by_cases h : r = c
        · rw [ite_eq_left h, ite_eq_left h]
          by_cases hp : r = 0 ∨ r = pivot
          · rw [ite_eq_left hp]; exact (by decide +kernel : (⟨1, 2 * (1 - 1)⟩ : Canonical) = 1)
          · rw [ite_eq_right hp]
        · rw [ite_eq_right h, ite_eq_right h]
      rw [hId, adjoint_unit, Multiplication.unit_mul, Multiplication.mul_unit]
    -- Use `gapPath_of_congruence` on `P'(u) = swapPhase pivot (1 - u)` and reverse via `u ↦ 1 - u`!
    have step2Rev : GapPath HPerm (mul (mul (adjoint (swapPhase pivot 0)) HPerm) (swapPhase pivot 0)) := by
      let P' (u : Rational) : SquareMatrix Canonical (n + 1) := swapPhase pivot (1 - u)
      have hP'0 : P' 0 = scaleIdentity 1 := by
        apply SquareMatrix.matrix_ext; intro r c
        dsimp only [P']; rw [swapPhase, matrixOfFn_apply, scaleIdentity_apply]
        by_cases h : r = c
        · rw [ite_eq_left h, ite_eq_left h]
          by_cases hp : r = 0 ∨ r = pivot
          · rw [ite_eq_left hp]; exact (by decide +kernel : (⟨1 - 0, 2 * (1 - (1 - 0))⟩ : Canonical) = 1)
          · rw [ite_eq_right hp]
        · rw [ite_eq_right h, ite_eq_right h]
      have hP'1 : P' 1 = swapPhase pivot 0 := by
        dsimp only [P']; rw [sub_self]
      have hRes := gapPath_of_congruence HPerm hHPerm gHPos gapHPerm P' hP'0
        (by decide : (0 : Rational) < 4 / 5) (by decide : (0 : Rational) ≤ 5) (by decide : (0 : Rational) ≤ 5)
        (fun u _ v => by
          have h := hPhaseGap (1 - u) 1 (by decide) v
          have hEq : P' u = matrixOfFn fun r c =>
              if r = c then (if r = 0 ∨ r = pivot then ⟨1 - u, 1 * (2 * (1 - (1 - u)))⟩ else 1) else 0 := by
            apply SquareMatrix.matrix_ext; intro r c; dsimp only [P']
            rw [swapPhase, matrixOfFn_apply, matrixOfFn_apply, one_mul]
          rwa [← hEq] at h)
        (fun u _ v => by
          dsimp only [P']; rw [hPhaseAdj]
          exact hPhaseGap (1 - u) (-1) (by decide) v)
        (fun u hu r c => by
          dsimp only [P']; rw [swapPhase, matrixOfFn_apply]
          by_cases h : r = c
          · rw [ite_eq_left h]
            by_cases hp : r = 0 ∨ r = pivot
            · rw [ite_eq_left hp, Gaussian.Norm.Basic.normSq_eq_canonical]
              have h1u : (1 - u) ^ 2 ≤ 1 := by
                have hLe : 1 - u ≤ 1 := by
                  have h := add_le_add_direct (Basic.le_refl (1 - u)) hu.1
                  rw [add_zero] at h; exact h.trans_eq (by ring1)
                rw [pow_two]
                exact (mul_le_mul_direct hLe hLe (sub_nonneg_direct hu.2)
                  (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
              have huSq : u ^ 2 ≤ 1 := by
                rw [pow_two]
                exact (mul_le_mul_direct hu.2 hu.2 hu.1 (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
              change (1 - u) * (1 - u) + (2 * (1 - (1 - u))) * (2 * (1 - (1 - u))) ≤ 5
              rw [show (1 - u) * (1 - u) + (2 * (1 - (1 - u))) * (2 * (1 - (1 - u))) =
                (1 - u) ^ 2 + 4 * u ^ 2 by ring1]
              exact (add_le_add_direct h1u
                (mul_le_mul_of_nonneg_left_direct huSq (by decide : (0 : Rational) ≤ 4))).trans_eq (by decide)
            · rw [ite_eq_right hp, Gaussian.Norm.Basic.normSq_one]; exact (by decide : (1 : Rational) ≤ 5)
          · rw [ite_eq_right h, Gaussian.Norm.Basic.normSq_zero]; exact (by decide : (0 : Rational) ≤ 5))
        (fun u1 u2 _ _ r c => by
          dsimp only [P']; rw [swapPhase, swapPhase, matrixOfFn_apply, matrixOfFn_apply]
          by_cases h : r = c
          · rw [ite_eq_left h, ite_eq_left h]
            by_cases hp : r = 0 ∨ r = pivot
            · rw [ite_eq_left hp, ite_eq_left hp, Gaussian.Norm.Basic.normSq_eq_canonical]
              change ((1 - u2) - (1 - u1)) * ((1 - u2) - (1 - u1)) +
                (2 * (1 - (1 - u2)) - 2 * (1 - (1 - u1))) * (2 * (1 - (1 - u2)) - 2 * (1 - (1 - u1))) ≤ _
              exact (by ring1 : ((1 - u2) - (1 - u1)) * ((1 - u2) - (1 - u1)) +
                (2 * (1 - (1 - u2)) - 2 * (1 - (1 - u1))) * (2 * (1 - (1 - u2)) - 2 * (1 - (1 - u1))) =
                5 * (u2 - u1) ^ 2).le
            · rw [ite_eq_right hp, ite_eq_right hp, sub_self, Gaussian.Norm.Basic.normSq_zero]
              exact mul_nonneg_direct (by decide : (0 : Rational) ≤ 5) (sq_nonneg_direct (u2 - u1))
          · rw [ite_eq_right h, ite_eq_right h, sub_self, Gaussian.Norm.Basic.normSq_zero]
            exact mul_nonneg_direct (by decide : (0 : Rational) ≤ 5) (sq_nonneg_direct (u2 - u1)))
      dsimp only [P'] at hRes
      rwa [sub_self] at hRes
    -- Reverse `step2Rev` via `u ↦ 1 - u`!
    have step2 : GapPath (mul (mul (adjoint (swapRot pivot 1)) H) (swapRot pivot 1)) HPerm := by
      obtain ⟨F, g, val, lip, hf0, hf1, gPos, valNN, lipNN, hFh, hFg, hFv, hFl⟩ := step2Rev.exists_path
      refine ⟨⟨fun u => F (1 - u), g, val, lip, ?_, ?_, gPos, valNN, lipNN, ?_, ?_, ?_, ?_⟩⟩
      · dsimp only; rw [show (1 : Rational) - 0 = 1 by decide, hf1, hEnd0]
      · dsimp only; rw [sub_self, hf0]
      · intro u hu
        have h1u : (0 : Rational) ≤ 1 - u ∧ 1 - u ≤ 1 := ⟨sub_nonneg_direct hu.2, by
          have h := add_le_add_direct (Basic.le_refl (1 - u)) hu.1; rw [add_zero] at h; exact h.trans_eq (by ring1)⟩
        exact hFh (1 - u) h1u
      · intro u hu v
        have h1u : (0 : Rational) ≤ 1 - u ∧ 1 - u ≤ 1 := ⟨sub_nonneg_direct hu.2, by
          have h := add_le_add_direct (Basic.le_refl (1 - u)) hu.1; rw [add_zero] at h; exact h.trans_eq (by ring1)⟩
        exact hFg (1 - u) h1u v
      · intro u hu r c
        have h1u : (0 : Rational) ≤ 1 - u ∧ 1 - u ≤ 1 := ⟨sub_nonneg_direct hu.2, by
          have h := add_le_add_direct (Basic.le_refl (1 - u)) hu.1; rw [add_zero] at h; exact h.trans_eq (by ring1)⟩
        exact hFv (1 - u) h1u r c
      · intro u1 u2 hu1 hu2 r c
        have h1u1 : (0 : Rational) ≤ 1 - u1 ∧ 1 - u1 ≤ 1 := ⟨sub_nonneg_direct hu1.2, by
          have h := add_le_add_direct (Basic.le_refl (1 - u1)) hu1.1; rw [add_zero] at h; exact h.trans_eq (by ring1)⟩
        have h1u2 : (0 : Rational) ≤ 1 - u2 ∧ 1 - u2 ≤ 1 := ⟨sub_nonneg_direct hu2.2, by
          have h := add_le_add_direct (Basic.le_refl (1 - u2)) hu2.1; rw [add_zero] at h; exact h.trans_eq (by ring1)⟩
        have h := hFl (1 - u1) (1 - u2) h1u1 h1u2 r c
        rwa [show ((1 - u2) - (1 - u1)) ^ 2 = (u2 - u1) ^ 2 by ring1] at h
    exact .trans (.step step1) (.step step2)

/-- Lift a `GapHomotopic` deformation on `Fin n` to `Blocks.diagonal pivot ·` on `Fin (n + 1)`
for any nonzero real `pivot`. -/
theorem gapHomotopic_diagonal {n : Nat} (pivot : Canonical) (pivotIm : pivot.im = 0) (pivotNe : pivot ≠ 0)
    {T1 T2 : SquareMatrix Canonical n} (hom : GapHomotopic T1 T2) :
    GapHomotopic (Blocks.diagonal pivot T1) (Blocks.diagonal pivot T2) := by
  induction hom with
  | refl _ => exact .refl _
  | @step A B path =>
      obtain ⟨F, g, val, lip, hf0, hf1, gPos, valNN, lipNN, hFh, hFg, hFv, hFl⟩ := path.exists_path
      have pivNormPos : 0 < normSq pivot := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        change 0 < pivot.re * pivot.re + pivot.im * pivot.im
        rw [pivotIm, mul_zero, add_zero]
        have pReNe : pivot.re ≠ 0 := fun h0 => pivotNe (by apply Gaussian.Basic.ext; exact h0; exact pivotIm)
        cases Basic.le_total 0 pivot.re with
        | inl h =>
            have hPos : 0 < pivot.re := ⟨h, fun hGe => pReNe (Basic.le_antisymm _ _ hGe h)⟩
            exact mul_pos_direct hPos hPos
        | inr h =>
            have hNeg : pivot.re < 0 := ⟨h, fun hGe => pReNe (Basic.le_antisymm _ _ h hGe)⟩
            have hPos : 0 < -pivot.re := by
              have h1 := neg_lt_neg_direct hNeg; rwa [_root_.neg_zero] at h1
            exact (by ring1 : (-pivot.re) * (-pivot.re) = pivot.re * pivot.re) ▸ mul_pos_direct hPos hPos
      let gAll : Rational := min (normSq pivot) g
      have gAllPos : 0 < gAll := by
        unfold gAll
        cases Basic.le_total (normSq pivot) g with
        | inl h => rw [Basic.min_eq_left h]; exact pivNormPos
        | inr h => rw [Basic.min_eq_right h]; exact gPos
      let valAll : Rational := normSq pivot + val
      have valAllNN : 0 ≤ valAll := addNonneg (Gaussian.Norm.Basic.normSq_nonneg pivot) valNN
      apply GapHomotopic.step
      refine ⟨⟨fun u => Blocks.diagonal pivot (F u), gAll, valAll, lip,
        by dsimp only; rw [hf0], by dsimp only; rw [hf1], gAllPos, valAllNN, lipNN, ?_, ?_, ?_, ?_⟩⟩
      · intro u hu r c
        refine _root_.Fin.cases ?_ (fun i => ?_) r <;> refine _root_.Fin.cases ?_ (fun j => ?_) c
        · rw [Blocks.diagonal_zero_zero]
          apply Gaussian.Basic.ext
          · rfl
          · change pivot.im = -pivot.im; rw [pivotIm]; exact (by decide : (0 : Rational) = -0)
        · rw [Blocks.diagonal_zero_succ, Blocks.diagonal_succ_zero, Gaussian.Basic.conj_zero]
        · rw [Blocks.diagonal_succ_zero, Blocks.diagonal_zero_succ, Gaussian.Basic.conj_zero]
        · rw [Blocks.diagonal_succ_succ, Blocks.diagonal_succ_succ]; exact hFh u hu i j
      · intro u hu v
        let vTail : Data.Vector Canonical n := Data.Vector.Basic.vectorOfFn fun i => v i.succ
        have hHead : matrixVector (Blocks.diagonal pivot (F u)) v 0 = pivot * v 0 := by
          rw [matrixVector_apply, sumFin_succ, Blocks.diagonal_zero_zero]
          have hZ : sumFin (fun j : Fin n => Blocks.diagonal pivot (F u) 0 j.succ * v j.succ) = 0 := by
            rw [sumFin_congr (fun j => by rw [Blocks.diagonal_zero_succ, zero_mul])]
            exact sumFin_zero
          rw [hZ, add_zero]
        have hTail (i : Fin n) : matrixVector (Blocks.diagonal pivot (F u)) v i.succ = matrixVector (F u) vTail i := by
          rw [matrixVector_apply, sumFin_succ, Blocks.diagonal_succ_zero,
            zero_mul, zero_add, matrixVector_apply]
          apply sumFin_congr; intro j
          rw [Blocks.diagonal_succ_succ, Data.Vector.Basic.vectorOfFn_apply]
        have hVecSplit : Norm.vector v = normSq (v 0) + Norm.vector vTail := by
          unfold Norm.vector
          rw [sumFin_succ]
          apply congrArg (normSq (v 0) + ·)
          apply sumFin_congr; intro i; rw [Data.Vector.Basic.vectorOfFn_apply]
        have hActSplit : Norm.vector (matrixVector (Blocks.diagonal pivot (F u)) v) =
            normSq pivot * normSq (v 0) + Norm.vector (matrixVector (F u) vTail) := by
          unfold Norm.vector
          rw [sumFin_succ, hHead, Gaussian.Norm.Basic.normSq_mul]
          apply congrArg (normSq pivot * normSq (v 0) + ·)
          apply sumFin_congr; intro i; rw [hTail]
        rw [hVecSplit, hActSplit, mul_add]
        exact add_le_add_direct
          (mul_le_mul_of_nonneg_right_direct (Basic.min_le_left _ _) (Gaussian.Norm.Basic.normSq_nonneg _))
          ((mul_le_mul_of_nonneg_right_direct (Basic.min_le_right _ _) (Norm.vector_nonnegative _)).trans
            (hFg u hu vTail))
      · intro u hu r c
        refine _root_.Fin.cases ?_ (fun i => ?_) r <;> refine _root_.Fin.cases ?_ (fun j => ?_) c
        · rw [Blocks.diagonal_zero_zero]
          have h := add_le_add_direct (Basic.le_refl (normSq pivot)) valNN; rwa [add_zero] at h
        · rw [Blocks.diagonal_zero_succ, Gaussian.Norm.Basic.normSq_zero]; exact valAllNN
        · rw [Blocks.diagonal_succ_zero, Gaussian.Norm.Basic.normSq_zero]; exact valAllNN
        · rw [Blocks.diagonal_succ_succ]
          have h := add_le_add_direct (Gaussian.Norm.Basic.normSq_nonneg pivot) (hFv u hu i j)
          rwa [zero_add] at h
      · intro u1 u2 hu1 hu2 r c
        dsimp only
        refine _root_.Fin.cases ?_ (fun i => ?_) r <;> refine _root_.Fin.cases ?_ (fun j => ?_) c
        · rw [Blocks.diagonal_zero_zero, Blocks.diagonal_zero_zero, sub_self, Gaussian.Norm.Basic.normSq_zero]
          exact mul_nonneg_direct lipNN (sq_nonneg_direct (u2 - u1))
        · rw [Blocks.diagonal_zero_succ, Blocks.diagonal_zero_succ, sub_self, Gaussian.Norm.Basic.normSq_zero]
          exact mul_nonneg_direct lipNN (sq_nonneg_direct (u2 - u1))
        · rw [Blocks.diagonal_succ_zero, Blocks.diagonal_succ_zero, sub_self, Gaussian.Norm.Basic.normSq_zero]
          exact mul_nonneg_direct lipNN (sq_nonneg_direct (u2 - u1))
        · rw [Blocks.diagonal_succ_succ, Blocks.diagonal_succ_succ]; exact hFl u1 u2 hu1 hu2 i j
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Scale the nonzero real leading corner of `Blocks.diagonal pivot (signMatrix tail)` linearly to `±1`. -/
theorem gapPath_scaleCorner {n : Nat} (pivot : Canonical) (pivotIm : pivot.im = 0) (pivotNe : pivot ≠ 0)
    (tailSigns : Fin n → Bool) :
    GapPath (Blocks.diagonal pivot (signMatrix tailSigns))
      (Blocks.diagonal (if pivot.re < 0 then (-1 : Canonical) else 1) (signMatrix tailSigns)) := by
  let sgn : Rational := if pivot.re < 0 then -1 else 1
  have hSignSame : 0 < pivot.re * sgn := by
    by_cases hNeg : pivot.re < 0
    · dsimp only [sgn]; rw [ite_eq_left hNeg]
      have h := mul_pos_of_neg_of_neg_direct hNeg (by decide : (-1 : Rational) < 0)
      exact h
    · dsimp only [sgn]; rw [ite_eq_right hNeg]
      have hGe : 0 ≤ pivot.re := le_of_not_gt_direct hNeg
      have hPos : 0 < pivot.re := ⟨hGe, fun hLe =>
        pivotNe (by apply Gaussian.Basic.ext; exact Basic.le_antisymm _ _ hLe hGe; exact pivotIm)⟩
      rwa [mul_one]
  let cMin : Rational := min (pivot.re ^ 2) 1
  have cMinPos : 0 < cMin := by
    have pReNe : pivot.re ≠ 0 := by
      intro h0
      exact pivotNe (by apply Gaussian.Basic.ext; exact h0; exact pivotIm)
    have pReSqPos : 0 < pivot.re ^ 2 := by
      rw [pow_two]
      cases Basic.le_total 0 pivot.re with
      | inl h =>
          have hPos : 0 < pivot.re := ⟨h, fun hGe => pReNe (Basic.le_antisymm _ _ hGe h)⟩
          exact mul_pos_direct hPos hPos
      | inr h =>
          have hNeg : pivot.re < 0 := ⟨h, fun hGe => pReNe (Basic.le_antisymm _ _ h hGe)⟩
          have hPos : 0 < -pivot.re := by
            have h1 := neg_lt_neg_direct hNeg; rwa [_root_.neg_zero] at h1
          exact (by ring1 : (-pivot.re) * (-pivot.re) = pivot.re * pivot.re) ▸ mul_pos_direct hPos hPos
    unfold cMin
    cases Basic.le_total (pivot.re ^ 2) 1 with
    | inl h => rw [Basic.min_eq_left h]; exact pReSqPos
    | inr h => rw [Basic.min_eq_right h]; exact (by decide : (0 : Rational) < 1)
  let corner (u : Rational) : Canonical := ⟨(1 - u) * pivot.re + u * sgn, 0⟩
  have cornerSqGe (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) : cMin ≤ normSq (corner u) := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change cMin ≤ ((1 - u) * pivot.re + u * sgn) * ((1 - u) * pivot.re + u * sgn) + 0 * 0
    rw [mul_zero, add_zero]
    have hCross : 0 ≤ 2 * (1 - u) * u * (pivot.re * sgn) :=
      mul_nonneg_direct (mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
        (sub_nonneg_direct hu.2)) hu.1) hSignSame.le
    have hSgnSq : sgn ^ 2 = 1 := by
      dsimp only [sgn]; by_cases h : pivot.re < 0 <;> [rw [ite_eq_left h]; rw [ite_eq_right h]] <;> decide
    have hMid : ((1 - u) * pivot.re + u * sgn) * ((1 - u) * pivot.re + u * sgn) =
        (1 - u) ^ 2 * pivot.re ^ 2 + u ^ 2 * sgn ^ 2 + 2 * (1 - u) * u * (pivot.re * sgn) := by ring1
    rw [hMid, hSgnSq, mul_one]
    have hLower : cMin * ((1 - u) ^ 2 + u ^ 2) ≤ (1 - u) ^ 2 * pivot.re ^ 2 + u ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_left (pivot.re ^ 2) 1) (sq_nonneg_direct (1 - u))
      have h2 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_right (pivot.re ^ 2) 1) (sq_nonneg_direct u)
      exact (by ring1 : cMin * ((1 - u) ^ 2 + u ^ 2) = (1 - u) ^ 2 * cMin + u ^ 2 * cMin).trans_le
        ((add_le_add_direct h1 h2).trans_eq (by ring1))
    -- Wait: `(1 - u)^2 + u^2 = 1/2 + 2(u - 1/2)^2 ≥ 1/2`! Use `cMin / 2` below instead.
    -- Actually even simpler: `(1 - u) * |pivot.re| + u * 1 ≥ min |pivot.re| 1`!
    -- Wait: let's just prove `(1 - u)^2 * pivot.re^2 + u^2 + 2*(1-u)*u*(pivot.re*sgn) ≥ cMin` directly via
    -- `pivot.re * sgn ≥ cMin`? No, `(1 - u)^2 + u^2 + 2(1-u)u = 1`! Check if `cMin ≤ pivot.re * sgn`:
    -- If `|pivot.re| ≥ 1`, `cMin = 1 ≤ |pivot.re| = pivot.re * sgn`.
    -- If `|pivot.re| ≤ 1`, `cMin = pivot.re^2 ≤ |pivot.re| = pivot.re * sgn`!
    have hCrossGe : cMin ≤ pivot.re * sgn := by
      have hSqEq : (pivot.re * sgn) ^ 2 = pivot.re ^ 2 := by
        calc
          (pivot.re * sgn) ^ 2 = pivot.re ^ 2 * sgn ^ 2 := by ring1
          _ = pivot.re ^ 2 * 1 := by rw [hSgnSq]
          _ = pivot.re ^ 2 := mul_one _
      cases Basic.le_total 1 (pivot.re * sgn) with
      | inl hGe1 => exact (Basic.min_le_right _ _).trans hGe1
      | inr hLe1 =>
          have hSqLe : (pivot.re * sgn) ^ 2 ≤ pivot.re * sgn := by
            rw [pow_two]
            exact (mul_le_mul_of_nonneg_left_direct hLe1 hSignSame.le).trans_eq (mul_one _)
          rw [hSqEq] at hSqLe
          exact (Basic.min_le_left _ _).trans hSqLe
    have h1 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_left (pivot.re ^ 2) 1) (sq_nonneg_direct (1 - u))
    have h2 := mul_le_mul_of_nonneg_left_direct (Basic.min_le_right (pivot.re ^ 2) 1) (sq_nonneg_direct u)
    have h3 := mul_le_mul_of_nonneg_left_direct hCrossGe
      (mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sub_nonneg_direct hu.2)) hu.1)
    have hAll := add_le_add_direct (add_le_add_direct h1 h2) h3
    exact (by ring1 : cMin = (1 - u) ^ 2 * cMin + u ^ 2 * cMin + 2 * (1 - u) * u * cMin).trans_le
      (hAll.trans_eq (by ring1))
  let valC : Rational := 2 * pivot.re ^ 2 + 2
  have valCNN : 0 ≤ valC := addNonneg (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct pivot.re))
    (by decide : (0 : Rational) ≤ 2)
  let lipC : Rational := (sgn - pivot.re) ^ 2
  refine ⟨⟨fun u => Blocks.diagonal (corner u) (signMatrix tailSigns), cMin, valC, lipC, ?_, ?_, cMinPos,
    valCNN, sq_nonneg_direct _, ?_, ?_, ?_, ?_⟩⟩
  · apply congrArg (Blocks.diagonal · (signMatrix tailSigns))
    apply Gaussian.Basic.ext
    · change (1 - 0) * pivot.re + 0 * sgn = pivot.re; ring1
    · exact pivotIm.symm
  · apply congrArg (Blocks.diagonal · (signMatrix tailSigns))
    apply Gaussian.Basic.ext
    · dsimp only [corner, sgn]
      by_cases h : pivot.re < 0
      · rw [ite_eq_left h, ite_eq_left h]; change (1 - 1) * pivot.re + 1 * (-1) = -1; ring1
      · rw [ite_eq_right h, ite_eq_right h]; change (1 - 1) * pivot.re + 1 * 1 = 1; ring1
    · by_cases h : pivot.re < 0 <;> [rw [ite_eq_left h]; rw [ite_eq_right h]] <;> rfl
  · intro u _ r c
    refine _root_.Fin.cases ?_ (fun i => ?_) r <;> refine _root_.Fin.cases ?_ (fun j => ?_) c
    · rw [Blocks.diagonal_zero_zero]
      apply Gaussian.Basic.ext
      · rfl
      · exact (by decide : (0 : Rational) = -0)
    · rw [Blocks.diagonal_zero_succ, Blocks.diagonal_succ_zero, Gaussian.Basic.conj_zero]
    · rw [Blocks.diagonal_succ_zero, Blocks.diagonal_zero_succ, Gaussian.Basic.conj_zero]
    · rw [Blocks.diagonal_succ_succ, Blocks.diagonal_succ_succ]; exact signMatrix_hermitian tailSigns i j
  · intro u hu v
    let vTail : Data.Vector Canonical n := Data.Vector.Basic.vectorOfFn fun i => v i.succ
    have hHead : matrixVector (Blocks.diagonal (corner u) (signMatrix tailSigns)) v 0 = corner u * v 0 := by
      rw [matrixVector_apply, sumFin_succ, Blocks.diagonal_zero_zero]
      have hZ : sumFin (fun j : Fin n =>
          Blocks.diagonal (corner u) (signMatrix tailSigns) 0 j.succ * v j.succ) = 0 := by
        rw [sumFin_congr (fun j => by rw [Blocks.diagonal_zero_succ, zero_mul])]
        exact sumFin_zero
      rw [hZ, add_zero]
    have hTail (i : Fin n) : matrixVector (Blocks.diagonal (corner u) (signMatrix tailSigns)) v i.succ =
        matrixVector (signMatrix tailSigns) vTail i := by
      rw [matrixVector_apply, sumFin_succ, Blocks.diagonal_succ_zero,
        zero_mul, zero_add, matrixVector_apply]
      apply sumFin_congr; intro j; rw [Blocks.diagonal_succ_succ, Data.Vector.Basic.vectorOfFn_apply]
    have hVecSplit : Norm.vector v = normSq (v 0) + Norm.vector vTail := by
      unfold Norm.vector; rw [sumFin_succ]
      apply congrArg (normSq (v 0) + ·)
      apply sumFin_congr; intro i; rw [Data.Vector.Basic.vectorOfFn_apply]
    have hActSplit : Norm.vector (matrixVector (Blocks.diagonal (corner u) (signMatrix tailSigns)) v) =
        normSq (corner u) * normSq (v 0) + Norm.vector (matrixVector (signMatrix tailSigns) vTail) := by
      unfold Norm.vector; rw [sumFin_succ, hHead, Gaussian.Norm.Basic.normSq_mul]
      apply congrArg (normSq (corner u) * normSq (v 0) + ·)
      apply sumFin_congr; intro i; rw [hTail]
    rw [hVecSplit, hActSplit, mul_add]
    have hTailGe : cMin * Norm.vector vTail ≤ Norm.vector (matrixVector (signMatrix tailSigns) vTail) := by
      have h1 := signMatrix_gap tailSigns vTail
      rw [one_mul] at h1
      exact ((mul_le_mul_of_nonneg_right_direct (Basic.min_le_right _ _)
        (Norm.vector_nonnegative vTail)).trans_eq (one_mul _)).trans h1
    exact add_le_add_direct
      (mul_le_mul_of_nonneg_right_direct (cornerSqGe u hu) (Gaussian.Norm.Basic.normSq_nonneg _)) hTailGe
  · intro u hu r c
    refine _root_.Fin.cases ?_ (fun i => ?_) r <;> refine _root_.Fin.cases ?_ (fun j => ?_) c
    · rw [Blocks.diagonal_zero_zero]
      have h2 := normSq_add_le_two (⟨(1 - u) * pivot.re, 0⟩ : Canonical) (⟨u * sgn, 0⟩ : Canonical)
      have hCornerEq : corner u = (⟨(1 - u) * pivot.re, 0⟩ : Canonical) + ⟨u * sgn, 0⟩ := by
        apply Gaussian.Basic.ext <;> [rfl; exact (add_zero 0).symm]
      rw [hCornerEq]
      have ⟨hc1, hc2⟩ := unit_coeff_normSq_le_one hu
      have hA : normSq (⟨(1 - u) * pivot.re, 0⟩ : Canonical) ≤ pivot.re ^ 2 := by
        rw [show (⟨(1 - u) * pivot.re, 0⟩ : Canonical) = ⟨1 - u, 0⟩ * ⟨pivot.re, 0⟩ by
          apply Gaussian.Basic.ext <;> [change _ = _ * _ - 0 * 0; change _ = _ * 0 + 0 * _] <;> ring1,
          Gaussian.Norm.Basic.normSq_mul]
        have hP : normSq (⟨pivot.re, 0⟩ : Canonical) = pivot.re ^ 2 := by
          rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change pivot.re * pivot.re + 0 * 0 = pivot.re ^ 2; ring1
        rw [hP]
        exact (mul_le_mul_of_nonneg_right_direct hc1 (sq_nonneg_direct pivot.re)).trans_eq (one_mul _)
      have hB : normSq (⟨u * sgn, 0⟩ : Canonical) ≤ 1 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        have hSgnSq : sgn ^ 2 = 1 := by
          dsimp only [sgn]; by_cases h : pivot.re < 0 <;> [rw [ite_eq_left h]; rw [ite_eq_right h]] <;> decide
        change (u * sgn) * (u * sgn) + 0 * 0 ≤ 1
        rw [show (u * sgn) * (u * sgn) + 0 * 0 = u ^ 2 * sgn ^ 2 by ring1, hSgnSq, mul_one]
        rw [pow_two]; exact (mul_le_mul_direct hu.2 hu.2 hu.1 (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul 1)
      exact (h2.trans (add_le_add_direct
        (mul_le_mul_of_nonneg_left_direct hA (by decide : (0 : Rational) ≤ 2))
        (mul_le_mul_of_nonneg_left_direct hB (by decide : (0 : Rational) ≤ 2)))).trans_eq (by unfold valC; ring1)
    · rw [Blocks.diagonal_zero_succ, Gaussian.Norm.Basic.normSq_zero]; exact valCNN
    · rw [Blocks.diagonal_succ_zero, Gaussian.Norm.Basic.normSq_zero]; exact valCNN
    · rw [Blocks.diagonal_succ_succ, signMatrix, matrixOfFn_apply]
      have hLe1 : (1 : Rational) ≤ valC := by
        have h := add_le_add_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (sq_nonneg_direct pivot.re))
          (by decide : (1 : Rational) ≤ 2)
        rwa [zero_add] at h
      by_cases h : i = j
      · rw [ite_eq_left h]; cases tailSigns i
        · rw [ite_eq_right (by decide : ¬false = true), Gaussian.Norm.Basic.normSq_one]; exact hLe1
        · rw [ite_eq_left rfl, show normSq (-1 : Canonical) = 1 by decide +kernel]; exact hLe1
      · rw [ite_eq_right h, Gaussian.Norm.Basic.normSq_zero]; exact valCNN
  · intro u1 u2 _ _ r c
    dsimp only
    refine _root_.Fin.cases ?_ (fun i => ?_) r <;> refine _root_.Fin.cases ?_ (fun j => ?_) c
    · rw [Blocks.diagonal_zero_zero, Blocks.diagonal_zero_zero, Gaussian.Norm.Basic.normSq_eq_canonical]
      change (((1 - u2) * pivot.re + u2 * sgn) - ((1 - u1) * pivot.re + u1 * sgn)) *
        (((1 - u2) * pivot.re + u2 * sgn) - ((1 - u1) * pivot.re + u1 * sgn)) + (0 - 0) * (0 - 0) ≤ _
      exact (by unfold lipC; ring1 :
        (((1 - u2) * pivot.re + u2 * sgn) - ((1 - u1) * pivot.re + u1 * sgn)) *
        (((1 - u2) * pivot.re + u2 * sgn) - ((1 - u1) * pivot.re + u1 * sgn)) + (0 - 0) * (0 - 0) =
        lipC * (u2 - u1) ^ 2).le
    · rw [Blocks.diagonal_zero_succ, Blocks.diagonal_zero_succ, sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact mul_nonneg_direct (sq_nonneg_direct _) (sq_nonneg_direct _)
    · rw [Blocks.diagonal_succ_zero, Blocks.diagonal_succ_zero, sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact mul_nonneg_direct (sq_nonneg_direct _) (sq_nonneg_direct _)
    · rw [Blocks.diagonal_succ_succ, Blocks.diagonal_succ_succ, sub_self, Gaussian.Norm.Basic.normSq_zero]
      exact mul_nonneg_direct (sq_nonneg_direct _) (sq_nonneg_direct _)

/-! ## Canonicalization of any invertible Hermitian matrix to its `signMatrix` -/

/-- Action gap of a clear diagonalized matrix's Schur tail after one reduction step. -/
private def clearTail_of_extend {n : Nat} {H : SquareMatrix Canonical (n + 1)}
    (red : Reduction H) (tailDiag : Diagonalization red.leading.tail)
    (clear : ClearInverse (Diagonalization.extend red tailDiag)) :
    ClearInverse tailDiag :=
  Diagonalization.prepareClear tailDiag (fun i => by
    have h := clear.nonzero i.succ
    change Blocks.diagonal (red.prepared 0 0) tailDiag.diagonal i.succ i.succ ≠ 0 at h
    rwa [Blocks.diagonal_succ_succ] at h)

/-- Extract a positive action gap at the right endpoint of any `GapHomotopic` chain. -/
private theorem gapHomotopic_right_gap {n : Nat} {P Q : SquareMatrix Canonical n}
    (hPQ : GapHomotopic P Q)
    (hP : ∃ gP, 0 < gP ∧ ∀ v, gP * Norm.vector v ≤ Norm.vector (matrixVector P v)) :
    ∃ gQ, 0 < gQ ∧ ∀ v, gQ * Norm.vector v ≤ Norm.vector (matrixVector Q v) := by
  induction hPQ with
  | refl _ => exact hP
  | step p =>
      obtain ⟨F, g, _, _, _, h1, gPos, _, _, _, hFg, _, _⟩ := p.exists_path
      exact ⟨g, gPos, fun v => by rw [← h1]; exact hFg 1 ⟨by decide, Basic.le_refl 1⟩ v⟩
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hP)

/-- Worker: any `ClearInverse`-certified Hermitian matrix is `GapHomotopic` to its diagonal sign matrix. -/
private theorem gapHomotopic_to_signMatrix_of_clear : ∀ {n : Nat} (H : SquareMatrix Canonical n)
    (hH : IsHermitian H), ClearInverse (Diagonalization.build H hH) →
    GapHomotopic H (signMatrix (diagSigns (Diagonalization.build H hH)))
  | 0, H, hH, _clear => by
      have hEq : H = signMatrix (diagSigns (Diagonalization.build H hH)) :=
        SquareMatrix.matrix_ext (fun r => Fin.elim0 r)
      rw [← hEq]; exact .refl H
  | n + 1, H, hH, clear => by
      have hBuild : Diagonalization.build H hH =
          match reduce H hH with
          | .zero allZero => Diagonalization.ofZero H allZero
          | .reduced red => Diagonalization.extend red
              (Diagonalization.build red.leading.tail (red.leading.tail_hermitian red.prepared_hermitian)) := rfl
      -- Split on `reduce H hH` (following `Pivot.scanRow` and `Pivot.scan`).
      unfold reduce at hBuild
      cases hRow : Matrix.Pivot.scanRow (fun index => H index index) with
      | found pivot nonzero =>
          rw [hRow] at hBuild
          dsimp only at hBuild
          let red := Reduction.ofDiagonal H hH pivot nonzero
          let tailDiag := Diagonalization.build red.leading.tail (red.leading.tail_hermitian red.prepared_hermitian)
          have clearExt : ClearInverse (Diagonalization.extend red tailDiag) := hBuild ▸ clear
          have clearTail := clearTail_of_extend red tailDiag clearExt
          have stepPerm : GapHomotopic H red.prepared :=
            gapHomotopic_permute H hH clear.actionGap_pos clear.actionGap_lower pivot
          obtain ⟨gP, gPPos, gapP⟩ :=
            gapHomotopic_right_gap stepPerm ⟨clear.actionGap, clear.actionGap_pos, clear.actionGap_lower⟩
          have stepClear : GapHomotopic red.prepared (Blocks.diagonal (red.prepared 0 0) red.leading.tail) := by
            have hC := gapPath_clearing red.prepared red.prepared_hermitian gPPos gapP red.leading.column
            rw [← red.leading.basis_eq, red.leading.congruence] at hC
            exact .step hC
          have ihTail : GapHomotopic red.leading.tail (signMatrix (diagSigns tailDiag)) :=
            gapHomotopic_to_signMatrix_of_clear red.leading.tail
              (red.leading.tail_hermitian red.prepared_hermitian) clearTail
          have pivIm : (red.prepared 0 0).im = 0 := by
            have h := red.prepared_hermitian 0 0
            have hIm := congrArg Canonical.im h
            change (red.prepared 0 0).im = -(red.prepared 0 0).im at hIm
            apply Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
            calc
              (red.prepared 0 0).im * 2 = (red.prepared 0 0).im + (red.prepared 0 0).im := by ring1
              _ = -(red.prepared 0 0).im + (red.prepared 0 0).im := congrArg (· + _) hIm
              _ = 0 * 2 := by ring1
          have pivNe : red.prepared 0 0 ≠ 0 := by
            have h := clearExt.nonzero 0
            change Blocks.diagonal (red.prepared 0 0) tailDiag.diagonal 0 0 ≠ 0 at h
            rwa [Blocks.diagonal_zero_zero] at h
          have stepTail := gapHomotopic_diagonal (red.prepared 0 0) pivIm pivNe ihTail
          have stepScale : GapHomotopic (Blocks.diagonal (red.prepared 0 0) (signMatrix (diagSigns tailDiag)))
              (Blocks.diagonal (if (red.prepared 0 0).re < 0 then (-1 : Canonical) else 1)
                (signMatrix (diagSigns tailDiag))) :=
            .step (gapPath_scaleCorner (red.prepared 0 0) pivIm pivNe (diagSigns tailDiag))
          have hTargetEq : Blocks.diagonal (if (red.prepared 0 0).re < 0 then (-1 : Canonical) else 1)
              (signMatrix (diagSigns tailDiag)) = signMatrix (diagSigns (Diagonalization.build H hH)) := by
            rw [hBuild]
            apply Blocks.ext
            · rw [Blocks.diagonal_zero_zero, signMatrix, matrixOfFn_apply, ite_eq_left rfl]
              unfold diagSigns Diagonalization.extend
              dsimp only
              rw [Blocks.diagonal_zero_zero]
              by_cases h : (red.prepared 0 0).re < 0
              · rw [ite_eq_left h, decide_eq_true h, ite_eq_left rfl]
              · rw [ite_eq_right h, decide_eq_false h, ite_eq_right (by decide : ¬false = true)]
            · intro j; rw [Blocks.diagonal_zero_succ, signMatrix, matrixOfFn_apply, ite_eq_right (finZeroNeSucc j)]
            · intro i; rw [Blocks.diagonal_succ_zero, signMatrix, matrixOfFn_apply,
                ite_eq_right (Ne.symm (finZeroNeSucc i))]
            · intro i j
              rw [Blocks.diagonal_succ_succ, signMatrix, signMatrix, matrixOfFn_apply, matrixOfFn_apply]
              by_cases h : i = j
              · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
                unfold diagSigns Diagonalization.extend
                dsimp only
                rw [Blocks.diagonal_succ_succ]
              · rw [ite_eq_right h, ite_eq_right (fun eq => h (finSuccInj eq))]
          rw [← hTargetEq]
          exact .trans stepPerm (.trans stepClear (.trans stepTail stepScale))
      | zero diagZero =>
          rw [hRow] at hBuild
          dsimp only at hBuild
          cases hScan : Matrix.Pivot.scan (fun row column => H row column) with
          | zero allZero =>
              rw [hScan] at hBuild
              have clearZ : ClearInverse (Diagonalization.ofZero H allZero) :=
                cast (congrArg ClearInverse hBuild) clear
              exact (clearZ.nonzero 0 (allZero 0 0)).elim
          | found first last nonzero =>
              rw [hScan] at hBuild
              dsimp only at hBuild
              let red := Reduction.ofOffDiagonal H hH first last (diagZero first) (diagZero last) nonzero
              let tailDiag := Diagonalization.build red.leading.tail
                (red.leading.tail_hermitian red.prepared_hermitian)
              have clearExt : ClearInverse (Diagonalization.extend red tailDiag) :=
                cast (congrArg ClearInverse hBuild) clear
              have clearTail := clearTail_of_extend red tailDiag clearExt
              have hDist : first ≠ last := by
                intro eq; subst eq; exact nonzero (diagZero first)
              let shearBasis := shear first last (conj (H first last))
              let moved := mul (mul (adjoint shearBasis) H) shearBasis
              have hMoved : IsHermitian moved := congruence shearBasis hH
              have stepShear : GapHomotopic H moved :=
                .step (gapPath_shear H hH clear.actionGap_pos clear.actionGap_lower
                  first last hDist (conj (H first last)))
              obtain ⟨gM, gMPos, gapM⟩ :=
                gapHomotopic_right_gap stepShear ⟨clear.actionGap, clear.actionGap_pos, clear.actionGap_lower⟩
              have stepPerm : GapHomotopic moved red.prepared :=
                gapHomotopic_permute moved hMoved gMPos gapM first
              obtain ⟨gP, gPPos, gapP⟩ := gapHomotopic_right_gap stepPerm ⟨gM, gMPos, gapM⟩
              have stepClear : GapHomotopic red.prepared (Blocks.diagonal (red.prepared 0 0) red.leading.tail) := by
                have hC := gapPath_clearing red.prepared red.prepared_hermitian gPPos gapP red.leading.column
                rw [← red.leading.basis_eq, red.leading.congruence] at hC
                exact .step hC
              have ihTail : GapHomotopic red.leading.tail (signMatrix (diagSigns tailDiag)) :=
                gapHomotopic_to_signMatrix_of_clear red.leading.tail
                  (red.leading.tail_hermitian red.prepared_hermitian) clearTail
              have pivIm : (red.prepared 0 0).im = 0 := by
                have h := red.prepared_hermitian 0 0
                have hIm := congrArg Canonical.im h
                change (red.prepared 0 0).im = -(red.prepared 0 0).im at hIm
                apply Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
                calc
                  (red.prepared 0 0).im * 2 = (red.prepared 0 0).im + (red.prepared 0 0).im := by ring1
                  _ = -(red.prepared 0 0).im + (red.prepared 0 0).im := congrArg (· + _) hIm
                  _ = 0 * 2 := by ring1
              have pivNe : red.prepared 0 0 ≠ 0 := by
                have h := clearExt.nonzero 0
                change Blocks.diagonal (red.prepared 0 0) tailDiag.diagonal 0 0 ≠ 0 at h
                rwa [Blocks.diagonal_zero_zero] at h
              have stepTail := gapHomotopic_diagonal (red.prepared 0 0) pivIm pivNe ihTail
              have stepScale : GapHomotopic (Blocks.diagonal (red.prepared 0 0) (signMatrix (diagSigns tailDiag)))
                  (Blocks.diagonal (if (red.prepared 0 0).re < 0 then (-1 : Canonical) else 1)
                    (signMatrix (diagSigns tailDiag))) :=
                .step (gapPath_scaleCorner (red.prepared 0 0) pivIm pivNe (diagSigns tailDiag))
              have hTargetEq : Blocks.diagonal (if (red.prepared 0 0).re < 0 then (-1 : Canonical) else 1)
                  (signMatrix (diagSigns tailDiag)) = signMatrix (diagSigns (Diagonalization.build H hH)) := by
                rw [hBuild]
                apply Blocks.ext
                · rw [Blocks.diagonal_zero_zero, signMatrix, matrixOfFn_apply, ite_eq_left rfl]
                  unfold diagSigns Diagonalization.extend
                  dsimp only
                  rw [Blocks.diagonal_zero_zero]
                  by_cases h : (red.prepared 0 0).re < 0
                  · rw [ite_eq_left h, decide_eq_true h, ite_eq_left rfl]
                  · rw [ite_eq_right h, decide_eq_false h, ite_eq_right (by decide : ¬false = true)]
                · intro j; rw [Blocks.diagonal_zero_succ, signMatrix, matrixOfFn_apply,
                    ite_eq_right (finZeroNeSucc j)]
                · intro i; rw [Blocks.diagonal_succ_zero, signMatrix, matrixOfFn_apply,
                    ite_eq_right (Ne.symm (finZeroNeSucc i))]
                · intro i j
                  rw [Blocks.diagonal_succ_succ, signMatrix, signMatrix, matrixOfFn_apply, matrixOfFn_apply]
                  by_cases h : i = j
                  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
                    unfold diagSigns Diagonalization.extend
                    dsimp only
                    rw [Blocks.diagonal_succ_succ]
                  · rw [ite_eq_right h, ite_eq_right (fun eq => h (finSuccInj eq))]
              rw [← hTargetEq]
              exact .trans stepShear (.trans stepPerm (.trans stepClear (.trans stepTail stepScale)))

/-- Any Hermitian matrix with a positive action gap is `GapHomotopic` to the sign-diagonal matrix
of its computed diagonalization (no separate `ClearInverse` argument required). -/
theorem gapHomotopic_to_signMatrix {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H)
    {g : Rational} (gPos : 0 < g)
    (gap : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector H v)) :
    GapHomotopic H (signMatrix (diagSigns (Diagonalization.build H hH))) :=
  gapHomotopic_to_signMatrix_of_clear H hH (Crossings.clearInverseOfActionGap _ g gPos gap)

end Purelib.LinearAlgebra.SpectralFlow.Suspension
