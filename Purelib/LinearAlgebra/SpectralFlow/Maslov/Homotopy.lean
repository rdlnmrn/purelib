module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Closed
import Purelib.LinearAlgebra.SpectralFlow.Suspension
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Symplectic homotopy invariance, transverse vanishing, lower-triangular symplectic shear
invariance, and vertical-reference identity for the constructive finite Maslov index. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_split sumFin_zero
  sumFin_succ sumFin_mul_left sumFin_ite_eq)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular)
open Purelib.LinearAlgebra.Matrix.Blocks (block_ll block_lr block_rl block_rr)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul matrixVector matrixVector_mul
  scaleIdentity dot_vectorMatrix_matrixVector)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.Symplectic
open Purelib.LinearAlgebra.SpectralFlow.Suspension hiding PolyMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
  (cauchyIndex2_constants cauchyIndex2_eq_of_eval_eq)
open Purelib.Polynomial.Winding.Path

/-! ## Shared helpers for path membership, ray difference bounds, and pointwise equality -/

/-- The last piece of any `LagrangianPath ps` belongs to `ps`. -/
theorem lastPiece_mem {n : Nat} : {ps : List (LagrangianPiece n)} → (ch : LagrangianPath ps) →
    ch.lastPiece ∈ ps
  | _, .single _ => List.Mem.head _
  | _, .cons _ _ _ _ _ rest => List.Mem.tail _ (lastPiece_mem rest)

/-- Quadrance difference bound for products `a2 * conj b2 - a1 * conj b1`. -/
theorem souriauRay_diff_bound {a1 b1 a2 b2 : Canonical} {M δ : Rational}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha1 : normSq a1 ≤ M) (hb2 : normSq b2 ≤ M)
    (hda : normSq (a2 - a1) ≤ δ) (hdb : normSq (b2 - b1) ≤ δ) :
    normSq (a2 * conj b2 - a1 * conj b1) ≤ 4 * M * δ := by
  have hSplit : a2 * conj b2 - a1 * conj b1 = (a2 - a1) * conj b2 + a1 * conj (b2 - b1) := by
    rw [conjSub]; ring1
  rw [hSplit]
  have h2 := normSq_add_le_two ((a2 - a1) * conj b2) (a1 * conj (b2 - b1))
  have hConjNorm (z : Canonical) : normSq (conj z) = normSq z := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
    change z.re * z.re + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im; ring1
  have hT1 : normSq ((a2 - a1) * conj b2) ≤ δ * M := by
    rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
    exact mul_le_mul_direct hda hb2 (Gaussian.Norm.Basic.normSq_nonneg _) hδ
  have hT2 : normSq (a1 * conj (b2 - b1)) ≤ M * δ := by
    rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
    exact mul_le_mul_direct ha1 hdb (Gaussian.Norm.Basic.normSq_nonneg _) hM
  have hSum := add_le_add_direct
    (mul_le_mul_of_nonneg_left_direct hT1 (by decide : (0 : Rational) ≤ 2))
    (mul_le_mul_of_nonneg_left_direct hT2 (by decide : (0 : Rational) ≤ 2))
  exact (h2.trans hSum).trans_eq (by ring1)

/-- Two same-mesh `LagrangianPath`s with identical pointwise `evalX`/`evalY` have equal `maslovIndex`. -/
theorem maslovIndex_eq_of_pointwise_eq {n : Nat}
    {p1 p2 : LagrangianPiece n} {t1 t2 : List (LagrangianPiece n)}
    (ch1 : LagrangianPath (p1 :: t1)) (ch2 : LagrangianPath (p2 :: t2))
    (hMesh : LagrangianPath.SameMesh ch1 ch2)
    (hPw : ∀ (k : Nat) (q1 q2 : LagrangianPiece n),
      (p1 :: t1)[k]? = some q1 → (p2 :: t2)[k]? = some q2 →
      ∀ t : Rational, q1.evalX t = q2.evalX t ∧ q1.evalY t = q2.evalY t)
    (hEnds : ch1.startX = ch2.startX ∧ ch1.startY = ch2.startY ∧
      ch1.stopX = ch2.stopX ∧ ch1.stopY = ch2.stopY)
    (gA1 gB1 gA2 gB2 : Rational)
    (gA1Pos : 0 < gA1) (gB1Pos : 0 < gB1) (gA2Pos : 0 < gA2) (gB2Pos : 0 < gB2)
    (gapA1 : ∀ v, gA1 * Norm.vector v ≤ Norm.vector (matrixVector ch1.startX v))
    (gapB1 : ∀ v, gB1 * Norm.vector v ≤ Norm.vector (matrixVector ch1.stopX v))
    (gapA2 : ∀ v, gA2 * Norm.vector v ≤ Norm.vector (matrixVector ch2.startX v))
    (gapB2 : ∀ v, gB2 * Norm.vector v ≤ Norm.vector (matrixVector ch2.stopX v)) :
    maslovIndex ch1 gA1 gB1 gA1Pos gB1Pos gapA1 gapB1 =
      maslovIndex ch2 gA2 gB2 gA2Pos gB2Pos gapA2 gapB2 := by
  have hConjNorm (z : Canonical) : normSq (conj z) = normSq z := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
    change z.re * z.re + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im; ring1
  have hBounds : ∀ {a b : List (LagrangianPiece n)} {x : LagrangianPath a} {y : LagrangianPath b},
      LagrangianPath.SameMesh x y →
      ∀ (m : Nat) (r1 r2 : LagrangianPiece n), a[m]? = some r1 → b[m]? = some r2 →
        r1.start = r2.start ∧ r1.stop = r2.stop := by
    intro a b x y hSM
    induction hSM with
    | single hS hE =>
        intro m r1 r2 hr1 hr2
        cases m with | zero => cases hr1; cases hr2; exact ⟨hS, hE⟩ | succ _ => cases hr1
    | cons hS hE _ ih =>
        intro m r1 r2 hr1 hr2
        cases m with | zero => cases hr1; cases hr2; exact ⟨hS, hE⟩ | succ m' => exact ih m' r1 r2 hr1 hr2
  have hPosDot := syncMaslovLoops_positiveDot hMesh gA1 gB1 gA1Pos gB1Pos gapA1 gapB1
    gA2 gB2 gA2Pos gB2Pos gapA2 gapB2
    (fun k q1 q2 h1 h2 t ht => by
      have ⟨hx, hy⟩ := hPw k q1 q2 h1 h2 t
      have ⟨hS, hE⟩ := hBounds hMesh k q1 q2 h1 h2
      rw [hx, hy, sub_self, Gaussian.Norm.Basic.normSq_zero]
      unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
      exact mul_pos_direct
        ((pow_pos_direct q2.gap_pos n).trans_le
          (det_minusImag_normSq_lower (q2.isotropic t) q2.gap_pos (q2.gap_lower t ⟨hS ▸ ht.1, hE ▸ ht.2⟩)))
        ((pow_pos_direct q2.gap_pos n).trans_le
          (det_plusImag_normSq_lower (q2.isotropic t) q2.gap_pos (q2.gap_lower t ⟨hS ▸ ht.1, hE ▸ ht.2⟩))))
    (fun s _ => by
      rw [hEnds.2.2.1, hEnds.2.2.2, sub_self, Gaussian.Norm.Basic.normSq_zero]
      unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
      have hG : ∀ v, gB2 * Norm.vector v ≤ Norm.vector (matrixVector ch2.stopX v) +
          Norm.vector (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ ch2.stopY) v) := fun v => by
        have h := add_le_add_direct (gapB2 v)
          (Norm.vector_nonnegative (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ ch2.stopY) v))
        rwa [add_zero] at h
      have hIso := isIsotropic_scale_real (stop_isotropic ch2) s
      exact mul_pos_direct
        ((pow_pos_direct gB2Pos n).trans_le (det_minusImag_normSq_lower hIso gB2Pos hG))
        ((pow_pos_direct gB2Pos n).trans_le (det_plusImag_normSq_lower hIso gB2Pos hG)))
    (fun s _ => by
      rw [hEnds.1, hEnds.2.1, sub_self, Gaussian.Norm.Basic.normSq_zero]
      unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
      have hG : ∀ v, gA2 * Norm.vector v ≤ Norm.vector (matrixVector ch2.startX v) +
          Norm.vector (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ ch2.startY) v) := fun v => by
        have h := add_le_add_direct (gapA2 v)
          (Norm.vector_nonnegative (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ ch2.startY) v))
        rwa [add_zero] at h
      have hIso := isIsotropic_scale_real (start_isotropic ch2) s
      exact mul_pos_direct
        ((pow_pos_direct gA2Pos n).trans_le (det_minusImag_normSq_lower hIso gA2Pos hG))
        ((pow_pos_direct gA2Pos n).trans_le (det_plusImag_normSq_lower hIso gA2Pos hG)))
  rw [maslovIndex_eq_winding, maslovIndex_eq_winding]
  exact (ClosedLoop.positiveDot_winding _ hPosDot).symm

/-! ## General 2D endpoint-transverse symplectic homotopy invariance -/

/-- Endpoint-transverse symplectic homotopy invariance: any 1-parameter family `u ∈ [0, 1] ↦ path u`
sharing one piece mesh with uniform floor `floor > 0` and Lipschitz parameter `lip ≥ 0` controlling
both the path `souriauRay` and the endpoint caps preserves `maslovIndex`. -/
theorem maslovIndex_homotopy_invariant {n : Nat}
    (headP : (u : Rational) → (0 : Rational) ≤ u ∧ u ≤ 1 → LagrangianPiece n)
    (tailP : (u : Rational) → (0 : Rational) ≤ u ∧ u ≤ 1 → List (LagrangianPiece n))
    (family : ∀ (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1),
      LagrangianPath (headP u hu :: tailP u hu))
    (mesh : ∀ (u1 : Rational) (hu1 : (0 : Rational) ≤ u1 ∧ u1 ≤ 1)
      (u2 : Rational) (hu2 : (0 : Rational) ≤ u2 ∧ u2 ≤ 1),
      LagrangianPath.SameMesh (family u1 hu1) (family u2 hu2))
    (gA gB : (u : Rational) → (0 : Rational) ≤ u ∧ u ≤ 1 → Rational)
    (gAPos : ∀ u hu, 0 < gA u hu) (gBPos : ∀ u hu, 0 < gB u hu)
    (gapA : ∀ u hu v, gA u hu * Norm.vector v ≤ Norm.vector (matrixVector (family u hu).startX v))
    (gapB : ∀ u hu v, gB u hu * Norm.vector v ≤ Norm.vector (matrixVector (family u hu).stopX v))
    (floor lip : Rational) (floorPos : 0 < floor) (lipNonneg : 0 ≤ lip)
    (pathDom : ∀ (u1 : Rational) (hu1 : (0 : Rational) ≤ u1 ∧ u1 ≤ 1)
      (u2 : Rational) (hu2 : (0 : Rational) ≤ u2 ∧ u2 ≤ 1),
      lip * (u2 - u1) ^ 2 < floor →
      ∀ (k : Nat) (q1 q2 : LagrangianPiece n),
        (headP u1 hu1 :: tailP u1 hu1)[k]? = some q1 →
        (headP u2 hu2 :: tailP u2 hu2)[k]? = some q2 →
        ∀ t : Rational, q1.start ≤ t ∧ t ≤ q1.stop →
          normSq (souriauRay (q2.evalX t) (q2.evalY t) - souriauRay (q1.evalX t) (q1.evalY t)) <
            normSq (souriauRay (q1.evalX t) (q1.evalY t)))
    (capStopDom : ∀ (u1 : Rational) (hu1 : (0 : Rational) ≤ u1 ∧ u1 ≤ 1)
      (u2 : Rational) (hu2 : (0 : Rational) ≤ u2 ∧ u2 ≤ 1),
      lip * (u2 - u1) ^ 2 < floor → ∀ s : Rational, (0 : Rational) ≤ s ∧ s ≤ 1 →
        normSq (souriauRay (family u2 hu2).stopX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (family u2 hu2).stopY) -
          souriauRay (family u1 hu1).stopX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (family u1 hu1).stopY)) <
        normSq (souriauRay (family u1 hu1).stopX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (family u1 hu1).stopY)))
    (capStartDom : ∀ (u1 : Rational) (hu1 : (0 : Rational) ≤ u1 ∧ u1 ≤ 1)
      (u2 : Rational) (hu2 : (0 : Rational) ≤ u2 ∧ u2 ≤ 1),
      lip * (u2 - u1) ^ 2 < floor → ∀ s : Rational, (0 : Rational) ≤ s ∧ s ≤ 1 →
        normSq (souriauRay (family u2 hu2).startX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (family u2 hu2).startY) -
          souriauRay (family u1 hu1).startX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (family u1 hu1).startY)) <
        normSq (souriauRay (family u1 hu1).startX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (family u1 hu1).startY)))
    (h0In : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 := ⟨Basic.le_refl 0, by decide⟩)
    (h1In : (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 := ⟨by decide, Basic.le_refl 1⟩) :
    maslovIndex (family 1 h1In) (gA 1 h1In) (gB 1 h1In) (gAPos 1 h1In) (gBPos 1 h1In)
        (gapA 1 h1In) (gapB 1 h1In) =
      maslovIndex (family 0 h0In) (gA 0 h0In) (gB 0 h0In) (gAPos 0 h0In) (gBPos 0 h0In)
        (gapA 0 h0In) (gapB 0 h0In) := by
  let loopFam (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) : ClosedLoop :=
    maslovLoop (family u hu) (gA u hu) (gB u hu) (gAPos u hu) (gBPos u hu) (gapA u hu) (gapB u hu)
  let syncFam (u1 : Rational) (hu1 : (0 : Rational) ≤ u1 ∧ u1 ≤ 1)
      (u2 : Rational) (hu2 : (0 : Rational) ≤ u2 ∧ u2 ≤ 1) :=
    syncMaslovLoops (mesh u1 hu1 u2 hu2)
      (gA u1 hu1) (gB u1 hu1) (gAPos u1 hu1) (gBPos u1 hu1) (gapA u1 hu1) (gapB u1 hu1)
      (gA u2 hu2) (gB u2 hu2) (gAPos u2 hu2) (gBPos u2 hu2) (gapA u2 hu2) (gapB u2 hu2)
  have hStep (u1 : Rational) (hu1 : (0 : Rational) ≤ u1 ∧ u1 ≤ 1)
      (u2 : Rational) (hu2 : (0 : Rational) ≤ u2 ∧ u2 ≤ 1)
      (hSmall : lip * (u2 - u1) ^ 2 < floor) :
      (syncFam u1 hu1 u2 hu2).PositiveDot :=
    syncMaslovLoops_positiveDot (mesh u1 hu1 u2 hu2)
      (gA u1 hu1) (gB u1 hu1) (gAPos u1 hu1) (gBPos u1 hu1) (gapA u1 hu1) (gapB u1 hu1)
      (gA u2 hu2) (gB u2 hu2) (gAPos u2 hu2) (gBPos u2 hu2) (gapA u2 hu2) (gapB u2 hu2)
      (pathDom u1 hu1 u2 hu2 hSmall) (capStopDom u1 hu1 u2 hu2 hSmall) (capStartDom u1 hu1 u2 hu2 hSmall)
  let ratio : Rational := lip / floor
  have ratioNonneg : 0 ≤ ratio := div_nonneg_direct lipNonneg floorPos.le
  let ceilN : Nat := Data.Rat.Rounding.Floor.ceilNat ratio
  let steps : Nat := ceilN + 1
  have stepsPos : 0 < steps := Nat.zero_lt_succ _
  have stepsRatPos : (0 : Rational) < (steps : Rational) := Rat.Fraction.Cast.Order.natCast_pos_direct stepsPos
  have ratioLtSteps : ratio < (steps : Rational) :=
    (Data.Rat.Rounding.Floor.le_natCast_ceilNat_of_nonneg ratioNonneg).trans_lt
      (Rat.Fraction.Cast.Order.natCast_lt_direct (Nat.lt_succ_self _))
  have stepsGe1 : (1 : Rational) ≤ (steps : Rational) := Rat.Fraction.Cast.Order.natCast_le_direct stepsPos
  have stepsLeSq : (steps : Rational) ≤ (steps : Rational) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left_direct stepsGe1 stepsRatPos.le
    rwa [mul_one, ← pow_two] at h
  have stepBound : lip * ((1 : Rational) / (steps : Rational)) ^ 2 < floor := by
    have mulFloor := mul_lt_mul_of_pos_right_direct (ratioLtSteps.trans_le stepsLeSq) floorPos
    have ratioCancel : ratio * floor = lip := by
      dsimp only [ratio]
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, mul_assoc,
        Rat.Fraction.Field.inv_mul_cancel floor floorPos.ne.symm, mul_one]
    rw [ratioCancel] at mulFloor
    have invSqEq : ((1 : Rational) / (steps : Rational)) ^ 2 * (steps : Rational) ^ 2 = 1 := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct, one_mul, pow_two, pow_two]
      calc
        ((steps : Rational)⁻¹ * (steps : Rational)⁻¹) * ((steps : Rational) * (steps : Rational)) =
            ((steps : Rational)⁻¹ * (steps : Rational)) * ((steps : Rational)⁻¹ * (steps : Rational)) := by ring1
        _ = 1 * 1 := by rw [Rat.Fraction.Field.inv_mul_cancel _ stepsRatPos.ne.symm]
        _ = 1 := one_mul 1
    have sqInvPos : 0 < ((1 : Rational) / (steps : Rational)) ^ 2 :=
      exact_rational_sq_pos (div_pos_direct (show (0 : Rational) < 1 by decide) stepsRatPos).ne.symm
    have scaled := mul_lt_mul_of_pos_right_direct mulFloor sqInvPos
    have rhsEq : (steps : Rational) ^ 2 * floor * ((1 : Rational) / (steps : Rational)) ^ 2 = floor := by
      calc
        (steps : Rational) ^ 2 * floor * ((1 : Rational) / (steps : Rational)) ^ 2 =
            (((1 : Rational) / (steps : Rational)) ^ 2 * (steps : Rational) ^ 2) * floor := by ring1
        _ = 1 * floor := by rw [invSqEq]
        _ = floor := one_mul floor
    rwa [rhsEq] at scaled
  have hInGrid (k : Nat) (hk : k ≤ steps) :
      (0 : Rational) ≤ (k : Rational) / (steps : Rational) ∧
        (k : Rational) / (steps : Rational) ≤ 1 := by
    refine ⟨div_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)) stepsRatPos.le, ?_⟩
    have h := mul_le_mul_of_nonneg_right_direct
      (Rat.Fraction.Cast.Order.natCast_le_direct hk) (inv_pos_direct stepsRatPos).le
    rwa [Rat.Fraction.Field.mul_inv_cancel _ stepsRatPos.ne.symm,
      ← Rat.Fraction.Field.div_eq_mul_inv_direct] at h
  have gridEq : ∀ (k : Nat) (hk : k ≤ steps),
      (loopFam ((k : Rational) / (steps : Rational)) (hInGrid k hk)).winding =
        (loopFam 0 h0In).winding := by
    intro k
    induction k with
    | zero =>
        intro hk
        have h0Eq : ((0 : Nat) : Rational) / (steps : Rational) = 0 := by
          change (0 : Rational) / (steps : Rational) = 0
          rw [Rat.Fraction.Field.div_eq_mul_inv_direct, zero_mul]
        exact ClosedLoop.positiveDot_winding (syncFam 0 h0In _ (hInGrid 0 hk))
          (hStep 0 h0In _ (hInGrid 0 hk) (by
            rw [h0Eq, show (0 : Rational) - 0 = 0 by ring1, show (0 : Rational) ^ 2 = 0 by decide, mul_zero]
            exact floorPos))
    | succ k ih =>
        intro hk
        have prevLe : k ≤ steps := Nat.le_of_succ_le hk
        have diffEq : ((k + 1 : Nat) : Rational) / (steps : Rational) -
            (k : Rational) / (steps : Rational) = (1 : Rational) / (steps : Rational) := by
          rw [Rat.Fraction.Cast.natCast_add_direct k 1, Rat.Fraction.Field.div_eq_mul_inv_direct,
            Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
          change ((k : Rational) + 1) * (steps : Rational)⁻¹ - (k : Rational) * (steps : Rational)⁻¹ =
            1 * (steps : Rational)⁻¹
          ring1
        exact (ClosedLoop.positiveDot_winding
          (syncFam _ (hInGrid k prevLe) _ (hInGrid (k + 1) hk))
          (hStep _ (hInGrid k prevLe) _ (hInGrid (k + 1) hk) (by rw [diffEq]; exact stepBound))).trans
          (ih prevLe)
  have h1Eq : (steps : Rational) / (steps : Rational) = 1 := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.mul_inv_cancel _ stepsRatPos.ne.symm]
  have hAt1 : (loopFam 1 h1In).winding =
      (loopFam ((steps : Rational) / (steps : Rational)) (hInGrid steps (Nat.le_refl steps))).winding :=
    ClosedLoop.positiveDot_winding
      (syncFam _ (hInGrid steps (Nat.le_refl steps)) 1 h1In)
      (hStep _ (hInGrid steps (Nat.le_refl steps)) 1 h1In (by
        rw [h1Eq, show (1 : Rational) - 1 = 0 by ring1, show (0 : Rational) ^ 2 = 0 by decide, mul_zero]
        exact floorPos))
  rw [maslovIndex_eq_winding, maslovIndex_eq_winding]
  exact hAt1.trans (gridEq steps (Nat.le_refl steps))

/-! ## Uniformly transverse zero-crossing law -/

/-- Scale the vertical block `Y(t)` of a transverse piece by `(1 - u)` while preserving gap `g`. -/
private def scalePieceY {n : Nat} (g : Rational) (gPos : 0 < g) (u : Rational) (p : LagrangianPiece n)
    (hGapP : ∀ t, p.start ≤ t ∧ t ≤ p.stop → ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (p.evalX t) v)) :
    LagrangianPiece n :=
  { start := p.start
    stop := p.stop
    ordered := p.ordered
    xEntries := p.xEntries
    yEntries := constMulPolyMatrix (scaleIdentity ⟨1 - u, 0⟩) p.yEntries
    isotropic := fun t => by
      rw [eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity]
      exact isIsotropic_scale_real (p.isotropic t) (1 - u)
    gap := g
    gap_pos := gPos
    gap_lower := fun t ht v => by
      have h := add_le_add_direct (hGapP t ht v)
        (Norm.vector_nonnegative (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩
          (constMulPolyMatrix (scaleIdentity ⟨1 - u, 0⟩) p.yEntries)) v))
      rwa [add_zero] at h }

/-- Head piece of a `Y`-scaled transverse `LagrangianPath`. -/
private def scalePathHead {n : Nat} (g : Rational) (gPos : 0 < g) (u : Rational)
    {p0 : LagrangianPiece n} {t0 : List (LagrangianPiece n)}
    (hG : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (q.evalX t) v)) : LagrangianPiece n :=
  scalePieceY g gPos u p0 (hG p0 (List.Mem.head _))

/-- Tail piece list of a `Y`-scaled transverse `LagrangianPath`. -/
private def scalePathTail {n : Nat} (g : Rational) (gPos : 0 < g) (u : Rational) :
    {ps : List (LagrangianPiece n)} →
    (∀ q ∈ ps, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (q.evalX t) v)) →
    List (LagrangianPiece n)
  | [], _ => []
  | p :: _, hG =>
      scalePieceY g gPos u p (hG p (List.Mem.head _)) ::
        scalePathTail g gPos u (fun q hq => hG q (List.Mem.tail _ hq))

/-- Scale the vertical block `Y(t)` of every piece in a transverse `LagrangianPath` by `(1 - u)`. -/
private def scalePathY {n : Nat} (g : Rational) (gPos : 0 < g) (u : Rational) :
    {p0 : LagrangianPiece n} → {t0 : List (LagrangianPiece n)} →
    (ch : LagrangianPath (p0 :: t0)) →
    (hG : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (q.evalX t) v)) →
    LagrangianPath (scalePathHead g gPos u hG :: scalePathTail g gPos u (fun q hq => hG q (List.Mem.tail _ hq)))
  | _, [], .single _, _ => .single _
  | p, nxt :: _, .cons _ _ hB hX hY tailCh, hG =>
      have hB' : (scalePieceY g gPos u p (hG p (List.Mem.head _))).stop =
          (scalePieceY g gPos u nxt (hG nxt (List.Mem.tail _ (List.Mem.head _)))).start := hB
      have hX' : (scalePieceY g gPos u p (hG p (List.Mem.head _))).evalX
            (scalePieceY g gPos u p (hG p (List.Mem.head _))).stop =
          (scalePieceY g gPos u nxt (hG nxt (List.Mem.tail _ (List.Mem.head _)))).evalX
            (scalePieceY g gPos u nxt (hG nxt (List.Mem.tail _ (List.Mem.head _)))).start := hX
      .cons _ _ hB' hX'
        (by
          change Evaluation.evalMatrix ⟨p.stop, 0⟩
            (constMulPolyMatrix (scaleIdentity ⟨1 - u, 0⟩) p.yEntries) =
            Evaluation.evalMatrix ⟨nxt.start, 0⟩
              (constMulPolyMatrix (scaleIdentity ⟨1 - u, 0⟩) nxt.yEntries)
          rw [eval_constMulPolyMatrix, eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity,
            ← scale_eq_mul_scaleIdentity]
          change SquareMatrix.Arithmetic.scale ⟨1 - u, 0⟩ (p.evalY p.stop) =
            SquareMatrix.Arithmetic.scale ⟨1 - u, 0⟩ (nxt.evalY nxt.start)
          rw [hY])
        (scalePathY g gPos u tailCh (fun q hq => hG q (List.Mem.tail _ hq)))

/-- Raw Cauchy index of `pathSouriauChain` on a `cons` step of `scalePathY`. -/
private theorem pathSouriauChain_scalePathY_cons_rawIndex {n : Nat}
    (g : Rational) (gPos : 0 < g) (u : Rational)
    (p nxt : LagrangianPiece n) {rest : List (LagrangianPiece n)}
    (hB : p.stop = nxt.start) (hX : p.evalX p.stop = nxt.evalX nxt.start)
    (hY : p.evalY p.stop = nxt.evalY nxt.start)
    (tailCh : LagrangianPath (nxt :: rest))
    (hG : ∀ q ∈ p :: nxt :: rest, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
      ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (q.evalX t) v)) :
    (pathSouriauChain (scalePathY g gPos u (.cons p nxt hB hX hY tailCh) hG)).rawIndex =
      (pieceSouriauEdge (scalePieceY g gPos u p (hG p (List.Mem.head _)))).rawIndex +
        (pathSouriauChain (scalePathY g gPos u tailCh (fun q hq => hG q (List.Mem.tail _ hq)))).rawIndex :=
  pathSouriauChain_cons_rawIndex _ _ _ _ _ _

/-- Uniformly transverse path law: if `X(t)` has uniform action gap `g > 0` across every piece of `path`
(so the path never intersects `Λ_vert`), then `maslovIndex path = 0`. -/
theorem maslovIndex_zero_of_transverse {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (g : Rational) (gPos : 0 < g)
    (gapAll : ∀ p ∈ piece :: tail, ∀ t : Rational, p.start ≤ t ∧ t ≤ p.stop →
      ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector (p.evalX t) v)) :
    maslovIndex path g g gPos gPos
      (gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
      (gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
        ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩) = 0 := by
  have hPieceBound (p : LagrangianPiece n) :
      ∃ M : Rational, 0 ≤ M ∧ ∀ t : Rational, p.start ≤ t ∧ t ≤ p.stop →
        ∀ r c : Fin n, normSq (p.evalX t r c) ≤ M ∧ normSq (p.evalY t r c) ≤ M := by
    let bound : Rational :=
      sumFin fun r : Fin n => sumFin fun c : Fin n =>
        polyNormBoundOn (p.xEntries r c) p.start p.stop + polyNormBoundOn (p.yEntries r c) p.start p.stop
    refine ⟨bound, ?_, ?_⟩
    · exact weight_sum_nonnegative _ (fun r => weight_sum_nonnegative _ (fun c =>
        addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _)))
    · intro t ht r c
      have hRow := weight_le_sum (fun i => sumFin fun j : Fin n =>
          polyNormBoundOn (p.xEntries i j) p.start p.stop + polyNormBoundOn (p.yEntries i j) p.start p.stop)
        (fun i => weight_sum_nonnegative _ (fun j =>
          addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _))) r
      have hEntry := weight_le_sum (fun j =>
          polyNormBoundOn (p.xEntries r j) p.start p.stop + polyNormBoundOn (p.yEntries r j) p.start p.stop)
        (fun j => addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _)) c
      have hBoth := hEntry.trans hRow
      constructor
      · have hX : normSq (p.evalX t r c) ≤ polyNormBoundOn (p.xEntries r c) p.start p.stop := by
          unfold LagrangianPiece.evalX; rw [Evaluation.evalMatrix_apply]
          exact eval_normSq_le_polyNormBoundOn (p.xEntries r c) ht.1 ht.2
        have h1 := add_le_add_direct hX (polyNormBoundOn_nonneg (p.yEntries r c) p.start p.stop)
        rw [add_zero] at h1
        exact h1.trans hBoth
      · have hY : normSq (p.evalY t r c) ≤ polyNormBoundOn (p.yEntries r c) p.start p.stop := by
          unfold LagrangianPiece.evalY; rw [Evaluation.evalMatrix_apply]
          exact eval_normSq_le_polyNormBoundOn (p.yEntries r c) ht.1 ht.2
        have h1 := add_le_add_direct (polyNormBoundOn_nonneg (p.xEntries r c) p.start p.stop) hY
        rw [zero_add] at h1
        exact h1.trans hBoth
  have hListBound : ∀ ps : List (LagrangianPiece n),
      ∃ M : Rational, 0 ≤ M ∧ ∀ p ∈ ps, ∀ t, p.start ≤ t ∧ t ≤ p.stop →
        ∀ r c : Fin n, normSq (p.evalX t r c) ≤ M ∧ normSq (p.evalY t r c) ≤ M := by
    intro ps
    induction ps with
    | nil => exact ⟨0, Basic.le_refl 0, fun _ h => nomatch h⟩
    | cons p rest ih =>
        obtain ⟨M1, hM1, hb1⟩ := hPieceBound p
        obtain ⟨M2, hM2, hb2⟩ := ih
        refine ⟨M1 + M2, addNonneg hM1 hM2, fun q hq t ht r c => ?_⟩
        cases hq with
        | head =>
            have ⟨h1, h2⟩ := hb1 t ht r c
            have h1' := add_le_add_direct h1 hM2; rw [add_zero] at h1'
            have h2' := add_le_add_direct h2 hM2; rw [add_zero] at h2'
            exact ⟨h1', h2'⟩
        | tail _ hMem =>
            have ⟨h1, h2⟩ := hb2 q hMem t ht r c
            have h1' := add_le_add_direct hM1 h1; rw [zero_add] at h1'
            have h2' := add_le_add_direct hM1 h2; rw [zero_add] at h2'
            exact ⟨h1', h2'⟩
  obtain ⟨M, hM, hMBound⟩ := hListBound (piece :: tail)
  let rec hStopYScaleAux (u : Rational) : {p0 : LagrangianPiece n} → {t0 : List (LagrangianPiece n)} →
      (ch : LagrangianPath (p0 :: t0)) →
      (hG : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
        ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (q.evalX t) v)) →
      (scalePathY g gPos u ch hG).stopY = SquareMatrix.Arithmetic.scale ⟨1 - u, 0⟩ ch.stopY ∧
      (scalePathY g gPos u ch hG).stopX = ch.stopX
    | p, [], .single _, _ => by
        refine ⟨?_, rfl⟩
        change Evaluation.evalMatrix ⟨p.stop, 0⟩ (constMulPolyMatrix (scaleIdentity ⟨1 - u, 0⟩) p.yEntries) = _
        rw [eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity]; rfl
    | _, _ :: _, .cons _ _ _ _ _ tailCh, hG =>
        hStopYScaleAux u tailCh (fun q hq => hG q (List.Mem.tail _ hq))
  have hStopYScale (u : Rational) :
      (scalePathY g gPos u path gapAll).stopY = SquareMatrix.Arithmetic.scale ⟨1 - u, 0⟩ path.stopY ∧
      (scalePathY g gPos u path gapAll).stopX = path.stopX :=
    hStopYScaleAux u path gapAll
  have hStartYScale (u : Rational) :
      (scalePathY g gPos u path gapAll).startY = SquareMatrix.Arithmetic.scale ⟨1 - u, 0⟩ path.startY ∧
      (scalePathY g gPos u path gapAll).startX = path.startX := by
    cases path with
    | single =>
        refine ⟨?_, rfl⟩
        change Evaluation.evalMatrix ⟨piece.start, 0⟩
          (constMulPolyMatrix (scaleIdentity ⟨1 - u, 0⟩) piece.yEntries) = _
        rw [eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity]; rfl
    | cons _ _ _ _ _ =>
        refine ⟨?_, rfl⟩
        change Evaluation.evalMatrix ⟨piece.start, 0⟩
          (constMulPolyMatrix (scaleIdentity ⟨1 - u, 0⟩) piece.yEntries) = _
        rw [eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity]; rfl
  let idxAt (u : Rational) : Int :=
    maslovIndex (scalePathY g gPos u path gapAll) g g gPos gPos
      (by rw [(hStartYScale u).2]; exact gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
      (by
        rw [(hStopYScale u).2]
        exact gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
          ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
  have hAt0 : idxAt 0 =
      maslovIndex path g g gPos gPos
        (gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
        (gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
          ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩) := by
    dsimp only [idxAt]
    have hL := maslovIndex_eq_winding (scalePathY g gPos 0 path gapAll) g g gPos gPos
      (by
        rw [(hStartYScale 0).2]
        exact gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
      (by
        rw [(hStopYScale 0).2]
        exact gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
          ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
    have hR := maslovIndex_eq_winding path g g gPos gPos
      (gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
      (gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
        ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
    rw [hL, hR]
    apply ClosedLoop.winding_eq_of_rawWinding_eq
    have hRawL := maslovLoop_rawWinding (scalePathY g gPos 0 path gapAll) g g gPos gPos
      (by
        rw [(hStartYScale 0).2]
        exact gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
      (by
        rw [(hStopYScale 0).2]
        exact gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
          ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
    have hRawR := maslovLoop_rawWinding path g g gPos gPos
      (gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
      (gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
        ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
    rw [hRawL, hRawR]
    have hOneY (p : LagrangianPiece n) (t : Rational) :
        Evaluation.evalMatrix ⟨t, 0⟩ (constMulPolyMatrix (scaleIdentity ⟨1 - 0, 0⟩) p.yEntries) = p.evalY t := by
      rw [eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity]
      apply SquareMatrix.matrix_ext; intro r c
      rw [SquareMatrix.Arithmetic.scale_apply]
      change (⟨1 - 0, 0⟩ : Canonical) * p.evalY t r c = p.evalY t r c
      have h1 : (⟨1 - 0, 0⟩ : Canonical) = 1 := by decide +kernel
      rw [h1, one_mul]
    have hPiece0 (p : LagrangianPiece n) (hGp : ∀ t, p.start ≤ t ∧ t ≤ p.stop →
        ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (p.evalX t) v)) :
        (pieceSouriauEdge (scalePieceY g gPos 0 p hGp)).rawIndex = (pieceSouriauEdge p).rawIndex :=
      rawIndex_eq_of_evalAt_eq _ _
        ((pieceSouriauEdge_lower (scalePieceY g gPos 0 p hGp)).trans (pieceSouriauEdge_lower p).symm)
        ((pieceSouriauEdge_upper (scalePieceY g gPos 0 p hGp)).trans (pieceSouriauEdge_upper p).symm)
        ((pieceSouriauEdge_forward (scalePieceY g gPos 0 p hGp)).trans (pieceSouriauEdge_forward p).symm)
        (fun t => by
          rw [pieceSouriauEdge_evalAt, pieceSouriauEdge_evalAt]
          change souriauRay (p.evalX t) (Evaluation.evalMatrix ⟨t, 0⟩
            (constMulPolyMatrix (scaleIdentity ⟨1 - 0, 0⟩) p.yEntries)) = _
          rw [hOneY])
    let rec hEvalSame : {p0 : LagrangianPiece n} → {t0 : List (LagrangianPiece n)} →
        (ch : LagrangianPath (p0 :: t0)) →
        (hG : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
          ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (q.evalX t) v)) →
        (pathSouriauChain (scalePathY g gPos 0 ch hG)).rawIndex = (pathSouriauChain ch).rawIndex ∧
        (scalePathY g gPos 0 ch hG).startX = ch.startX ∧ (scalePathY g gPos 0 ch hG).startY = ch.startY ∧
        (scalePathY g gPos 0 ch hG).stopX = ch.stopX ∧ (scalePathY g gPos 0 ch hG).stopY = ch.stopY
      | p, [], .single _, hG => by
          refine ⟨?_, rfl, hOneY p p.start, rfl, hOneY p p.stop⟩
          change (pathSouriauChain (.single (scalePieceY g gPos 0 p _))).rawIndex = _
          rw [pathSouriauChain_single_rawIndex, pathSouriauChain_single_rawIndex, hPiece0]
      | p, _ :: _, .cons _ _ _ _ _ tailCh, hG => by
          have ⟨hRaw, _, _, hStopX, hStopY⟩ := hEvalSame tailCh (fun q hq => hG q (List.Mem.tail _ hq))
          refine ⟨?_, rfl, hOneY p p.start, hStopX, hStopY⟩
          rw [pathSouriauChain_scalePathY_cons_rawIndex, pathSouriauChain_cons_rawIndex, hPiece0, hRaw]
    have ⟨hRaw, hSX, hSY, hEX, hEY⟩ := hEvalSame path gapAll
    have hGapB0 : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v) :=
      gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩
    have hGapA0 : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector path.startX v) :=
      gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩
    rw [hRaw,
      capSouriauEdge_rawIndex_eq hEX hEY
        (stop_isotropic (scalePathY g gPos 0 path gapAll)) (stop_isotropic path)
        g g gPos gPos _ hGapB0 false,
      capSouriauEdge_rawIndex_eq hSX hSY
        (start_isotropic (scalePathY g gPos 0 path gapAll)) (start_isotropic path)
        g g gPos gPos _ hGapA0 true]
  have hAt1 : idxAt 1 = 0 := by
    have hZeroEdgeRaw (e : ClearEdge)
        (hPos : ∀ t, e.lower ≤ t ∧ t ≤ e.upper → 0 < (e.evalAt t).re ∧ (e.evalAt t).im = 0) :
        e.rawIndex = 0 := by
      let cEdge : ClearEdge :=
        { realPart := DensePolynomial.constant 1
          imagPart := DensePolynomial.constant 0
          lower := e.lower
          upper := e.upper
          proper := e.proper
          forward := e.forward
          clearance :=
            { bound := 1
              positive := by decide
              lower := fun _ _ => by
                rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
                exact (by decide : (1 : Rational) ≤ 1 ^ 2 + 0 ^ 2) } }
      have hDot : ∀ t, e.lower ≤ t ∧ t ≤ e.upper →
          0 < cEdge.realPart.eval t * e.realPart.eval t + cEdge.imagPart.eval t * e.imagPart.eval t := by
        intro t ht
        change 0 < (DensePolynomial.constant (1 : Rational)).eval t * e.realPart.eval t +
          (DensePolynomial.constant (0 : Rational)).eval t * e.imagPart.eval t
        rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant, one_mul, zero_mul, add_zero]
        exact (hPos t ht).1
      have hComp := cEdge.positiveDot_rawIndex e rfl rfl rfl hDot
      have hCRaw : cEdge.rawIndex = 0 := by
        unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
        dsimp only [cEdge]
        cases e.forward <;> exact cauchyIndex2_constants 1 0 _ _
      have hStart : cEdge.startVal = ⟨1, 0⟩ := by
        unfold ClearEdge.startVal ClearEdge.evalAt; dsimp only [cEdge]
        rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
      have hStop : cEdge.stopVal = ⟨1, 0⟩ := by
        unfold ClearEdge.stopVal ClearEdge.evalAt; dsimp only [cEdge]
        rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
      have hCorr (z : Canonical) (hIm : z.im = 0) :
          Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2 ⟨1, 0⟩ z =
            (Data.Rat.Sign.Jump.signJump 1 0 : Int) + (Data.Rat.Sign.Jump.signJump 1 0 : Int) := by
        unfold Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2
        dsimp only; rw [hIm]
        have h1 : ((1 : Rational) * z.re + 0 * 0) * ((1 : Rational) * 0 - 0 * z.re) = 0 := by ring1
        have h2 : ((1 : Rational) * 0 - 0 * z.re) * (-(0 : Rational) * 0) = 0 := by ring1
        rw [h1, h2]
      have hStartIn : e.lower ≤ e.startParam ∧ e.startParam ≤ e.upper := by
        unfold ClearEdge.startParam; cases e.forward
        · exact ⟨e.proper.le, Basic.le_refl _⟩
        · exact ⟨Basic.le_refl _, e.proper.le⟩
      have hStopIn : e.lower ≤ e.stopParam ∧ e.stopParam ≤ e.upper := by
        unfold ClearEdge.stopParam; cases e.forward
        · exact ⟨Basic.le_refl _, e.proper.le⟩
        · exact ⟨e.proper.le, Basic.le_refl _⟩
      have hStartIm : e.startVal.im = 0 := (hPos e.startParam hStartIn).2
      have hStopIm : e.stopVal.im = 0 := (hPos e.stopParam hStopIn).2
      rw [hComp, hCRaw, hStart, hStop, hCorr e.startVal hStartIm, hCorr e.stopVal hStopIm]
      ring1
    dsimp only [idxAt]
    rw [maslovIndex_eq_winding]
    have hRawZero : (maslovLoop (scalePathY g gPos 1 path gapAll) g g gPos gPos
        (by
          rw [(hStartYScale 1).2]
          exact gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
        (by
          rw [(hStopYScale 1).2]
          exact gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
            ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)).rawWinding = 0 := by
      rw [maslovLoop_rawWinding]
      have hZeroY (p : LagrangianPiece n) (t : Rational) :
          Evaluation.evalMatrix ⟨t, 0⟩ (constMulPolyMatrix (scaleIdentity ⟨1 - 1, 0⟩) p.yEntries) =
            matrixOfFn fun _ _ => 0 := by
        rw [eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity]
        apply SquareMatrix.matrix_ext; intro r c
        rw [SquareMatrix.Arithmetic.scale_apply, matrixOfFn_apply]
        have h0 : (⟨1 - 1, 0⟩ : Canonical) = 0 :=
          Gaussian.Basic.ext (by change (1 : Rational) - 1 = 0; ring1) rfl
        rw [h0, zero_mul]
      have hPiece1 (p : LagrangianPiece n) (hGp : ∀ t, p.start ≤ t ∧ t ≤ p.stop →
          ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (p.evalX t) v)) :
          (pieceSouriauEdge (scalePieceY g gPos 1 p hGp)).rawIndex = 0 := by
        apply hZeroEdgeRaw
        intro t ht
        have htP : p.start ≤ t ∧ t ≤ p.stop :=
          ⟨Eq.mp (congrArg (· ≤ t) (pieceSouriauEdge_lower (scalePieceY g gPos 1 p hGp))) ht.1,
           Eq.mp (congrArg (t ≤ ·) (pieceSouriauEdge_upper (scalePieceY g gPos 1 p hGp))) ht.2⟩
        rw [pieceSouriauEdge_evalAt]
        change 0 < (souriauRay (p.evalX t) (Evaluation.evalMatrix ⟨t, 0⟩
          (constMulPolyMatrix (scaleIdentity ⟨1 - 1, 0⟩) p.yEntries))).re ∧
          (souriauRay (p.evalX t) (Evaluation.evalMatrix ⟨t, 0⟩
            (constMulPolyMatrix (scaleIdentity ⟨1 - 1, 0⟩) p.yEntries))).im = 0
        rw [hZeroY, souriauRay_zero_right]
        exact ⟨(pow_pos_direct gPos n).trans_le (det_normSq_lower_of_actionGap _ gPos (hGp t htP)), rfl⟩
      let rec hChain1 : {p0 : LagrangianPiece n} → {t0 : List (LagrangianPiece n)} →
          (ch : LagrangianPath (p0 :: t0)) →
          (hG : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
            ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (q.evalX t) v)) →
          (pathSouriauChain (scalePathY g gPos 1 ch hG)).rawIndex = 0 ∧
          (scalePathY g gPos 1 ch hG).startY = (matrixOfFn fun _ _ => 0) ∧
          (scalePathY g gPos 1 ch hG).stopY = (matrixOfFn fun _ _ => 0)
        | p, [], .single _, hG => by
            refine ⟨?_, hZeroY p p.start, hZeroY p p.stop⟩
            change (pathSouriauChain (.single (scalePieceY g gPos 1 p _))).rawIndex = 0
            rw [pathSouriauChain_single_rawIndex, hPiece1]
        | p, _ :: _, .cons _ _ _ _ _ tailCh, hG => by
            have ⟨hR, _, hEY⟩ := hChain1 tailCh (fun q hq => hG q (List.Mem.tail _ hq))
            refine ⟨?_, hZeroY p p.start, hEY⟩
            rw [pathSouriauChain_scalePathY_cons_rawIndex, hPiece1, hR, add_zero]
      have ⟨hCRaw, hSY0, hEY0⟩ := hChain1 path gapAll
      have hCapZ (X : SquareMatrix Canonical n) (iso : IsIsotropic X (matrixOfFn fun _ _ => 0))
          (gpX : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v)) (fwd : Bool) :
          (capSouriauEdge X (matrixOfFn fun _ _ => 0) iso g gPos gpX fwd).rawIndex = 0 := by
        apply hZeroEdgeRaw
        intro s _
        rw [capSouriauEdge_evalAt]
        have hSc0 : SquareMatrix.Arithmetic.scale (⟨s, 0⟩ : Canonical) (matrixOfFn fun _ _ : Fin n => (0 : Canonical)) =
            matrixOfFn fun _ _ : Fin n => (0 : Canonical) := by
          apply SquareMatrix.matrix_ext; intro r c
          rw [SquareMatrix.Arithmetic.scale_apply, matrixOfFn_apply, mul_zero]
        rw [hSc0, souriauRay_zero_right]
        exact ⟨(pow_pos_direct gPos n).trans_le (det_normSq_lower_of_actionGap _ gPos gpX), rfl⟩
      have hIsoB : IsIsotropic (scalePathY g gPos 1 path gapAll).stopX (matrixOfFn fun _ _ => 0) := by
        rw [← hEY0]; exact stop_isotropic (scalePathY g gPos 1 path gapAll)
      have hIsoA : IsIsotropic (scalePathY g gPos 1 path gapAll).startX (matrixOfFn fun _ _ => 0) := by
        rw [← hSY0]; exact start_isotropic (scalePathY g gPos 1 path gapAll)
      have hGapB1 : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (scalePathY g gPos 1 path gapAll).stopX v) := by
        rw [(hStopYScale 1).2]
        exact gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
          ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩
      have hGapA1 : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (scalePathY g gPos 1 path gapAll).startX v) := by
        rw [(hStartYScale 1).2]
        exact gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩
      have hCapB0 : (capSouriauEdge (scalePathY g gPos 1 path gapAll).stopX (scalePathY g gPos 1 path gapAll).stopY
          (stop_isotropic (scalePathY g gPos 1 path gapAll)) g gPos hGapB1 false).rawIndex = 0 := by
        rw [capSouriauEdge_rawIndex_eq rfl hEY0 (stop_isotropic (scalePathY g gPos 1 path gapAll)) hIsoB
          g g gPos gPos hGapB1 hGapB1 false, hCapZ]
      have hCapA0 : (capSouriauEdge (scalePathY g gPos 1 path gapAll).startX (scalePathY g gPos 1 path gapAll).startY
          (start_isotropic (scalePathY g gPos 1 path gapAll)) g gPos hGapA1 true).rawIndex = 0 := by
        rw [capSouriauEdge_rawIndex_eq rfl hSY0 (start_isotropic (scalePathY g gPos 1 path gapAll)) hIsoA
          g g gPos gPos hGapA1 hGapA1 true, hCapZ]
      rw [hCRaw, hCapB0, hCapA0]; ring1
    have h4 := (maslovLoop (scalePathY g gPos 1 path gapAll) g g gPos gPos
      (by
        rw [(hStartYScale 1).2]
        exact gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
      (by
        rw [(hStopYScale 1).2]
        exact gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
          ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)).rawWinding_eq_four_mul_winding
    rw [hRawZero] at h4
    omega0
  let Mcomb : Rational := 4 * M
  have hMcomb : 0 ≤ Mcomb := mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) hM
  let floorVal : Rational := (g ^ n) ^ 2
  have hFloorPos : 0 < floorVal := exact_rational_sq_pos (pow_pos_direct gPos n).ne.symm
  let lipVal : Rational := 4 * detValBound n Mcomb * (detDiffBound n Mcomb * M)
  have hLipNonneg : 0 ≤ lipVal :=
    mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (detValBound_nonneg n hMcomb))
      (mul_nonneg_direct (detDiffBound_nonneg n hMcomb) hM)
  have hRayBound (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
      (hGX : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v))
      (hXY : ∀ r c : Fin n, normSq (X r c) ≤ M ∧ normSq (Y r c) ≤ M)
      (a b : Rational) (ha : (0 : Rational) ≤ a ∧ a ≤ 1) (hb : (0 : Rational) ≤ b ∧ b ≤ 1)
      (hSmall : lipVal * (b - a) ^ 2 < floorVal) :
      normSq (souriauRay X (SquareMatrix.Arithmetic.scale ⟨b, 0⟩ Y) -
        souriauRay X (SquareMatrix.Arithmetic.scale ⟨a, 0⟩ Y)) <
      normSq (souriauRay X (SquareMatrix.Arithmetic.scale ⟨a, 0⟩ Y)) := by
    have hFloor : floorVal ≤ normSq (souriauRay X (SquareMatrix.Arithmetic.scale ⟨a, 0⟩ Y)) := by
      unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul]
      have hConjNorm (z : Canonical) : normSq (conj z) = normSq z := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
        change z.re * z.re + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im; ring1
      rw [hConjNorm]
      have hGapS (v : Data.Vector Canonical n) :
          g * Norm.vector v ≤ Norm.vector (matrixVector X v) +
            Norm.vector (matrixVector (SquareMatrix.Arithmetic.scale ⟨a, 0⟩ Y) v) := by
        have h := add_le_add_direct (hGX v)
          (Norm.vector_nonnegative (matrixVector (SquareMatrix.Arithmetic.scale ⟨a, 0⟩ Y) v))
        rwa [add_zero] at h
      have h1 := det_minusImag_normSq_lower (isIsotropic_scale_real iso a) gPos hGapS
      have h2 := det_plusImag_normSq_lower (isIsotropic_scale_real iso a) gPos hGapS
      dsimp only [floorVal]; rw [pow_two]
      exact mul_le_mul_direct h1 h2 (pow_pos_direct gPos n).le ((pow_pos_direct gPos n).le.trans h1)
    have hEntry (s : Rational) (hs : (0 : Rational) ≤ s ∧ s ≤ 1) (sgn : Rational) (hSgn : sgn ^ 2 = 1)
        (r c : Fin n) :
        normSq (X r c + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * Y r c)) ≤ Mcomb := by
      have h2 := normSq_add_le_two (X r c) ((⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * Y r c))
      have hSLe1 : s ^ 2 ≤ 1 := by
        rw [pow_two]; exact (mul_le_mul_direct hs.2 hs.2 hs.1 (hs.1.trans hs.2)).trans_eq (one_mul 1)
      have hNormI : normSq (⟨0, sgn⟩ : Canonical) = 1 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        calc (0 : Rational) * 0 + sgn * sgn = sgn ^ 2 := by ring1
          _ = 1 := hSgn
      have hNormS : normSq (⟨s, 0⟩ : Canonical) = s ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change s * s + 0 * 0 = s ^ 2; ring1
      have hYTerm : normSq ((⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * Y r c)) ≤ M := by
        rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul, hNormI, hNormS, one_mul]
        exact (mul_le_mul_direct hSLe1 (hXY r c).2 (Gaussian.Norm.Basic.normSq_nonneg _)
          (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul M)
      have hSum := add_le_add_direct
        (mul_le_mul_of_nonneg_left_direct (hXY r c).1 (by decide : (0 : Rational) ≤ 2))
        (mul_le_mul_of_nonneg_left_direct hYTerm (by decide : (0 : Rational) ≤ 2))
      exact (h2.trans hSum).trans_eq (by dsimp only [Mcomb]; ring1)
    have hDiffEntry (sgn : Rational) (hSgn : sgn ^ 2 = 1) (r c : Fin n) :
        normSq ((X r c + (⟨0, sgn⟩ : Canonical) * ((⟨b, 0⟩ : Canonical) * Y r c)) -
          (X r c + (⟨0, sgn⟩ : Canonical) * ((⟨a, 0⟩ : Canonical) * Y r c))) ≤ M * (b - a) ^ 2 := by
      have hFac : (X r c + (⟨0, sgn⟩ : Canonical) * ((⟨b, 0⟩ : Canonical) * Y r c)) -
          (X r c + (⟨0, sgn⟩ : Canonical) * ((⟨a, 0⟩ : Canonical) * Y r c)) =
          (⟨0, sgn⟩ : Canonical) * ((⟨b - a, 0⟩ : Canonical) * Y r c) := by
        have hSub : (⟨b, 0⟩ : Canonical) - ⟨a, 0⟩ = ⟨b - a, 0⟩ :=
          Gaussian.Basic.ext rfl (by change (0 : Rational) - 0 = 0; ring1)
        rw [← hSub]; ring1
      rw [hFac, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul]
      have hNormI : normSq (⟨0, sgn⟩ : Canonical) = 1 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        calc (0 : Rational) * 0 + sgn * sgn = sgn ^ 2 := by ring1
          _ = 1 := hSgn
      have hNormD : normSq (⟨b - a, 0⟩ : Canonical) = (b - a) ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change (b - a) * (b - a) + 0 * 0 = (b - a) ^ 2; ring1
      rw [hNormI, hNormD, one_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left_direct (hXY r c).2 (sq_nonneg_direct (b - a))
    have hDMinus := scalarDeterminant_diff_normSq_le n
      (minusImag X (SquareMatrix.Arithmetic.scale ⟨a, 0⟩ Y))
      (minusImag X (SquareMatrix.Arithmetic.scale ⟨b, 0⟩ Y)) hMcomb
      (mul_nonneg_direct hM (sq_nonneg_direct (b - a)))
      (fun r c => by rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry a ha (-1) (by decide) r c)
      (fun r c => by rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry b hb (-1) (by decide) r c)
      (fun r c => by
        rw [minusImag_apply, minusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        exact hDiffEntry (-1) (by decide) r c)
    have hDPlus := scalarDeterminant_diff_normSq_le n
      (plusImag X (SquareMatrix.Arithmetic.scale ⟨a, 0⟩ Y))
      (plusImag X (SquareMatrix.Arithmetic.scale ⟨b, 0⟩ Y)) hMcomb
      (mul_nonneg_direct hM (sq_nonneg_direct (b - a)))
      (fun r c => by rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry a ha 1 (by decide) r c)
      (fun r c => by rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry b hb 1 (by decide) r c)
      (fun r c => by
        rw [plusImag_apply, plusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        exact hDiffEntry 1 (by decide) r c)
    have hValA := scalarDeterminant_normSq_le n (minusImag X (SquareMatrix.Arithmetic.scale ⟨a, 0⟩ Y)) hMcomb
      (fun r c => by rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry a ha (-1) (by decide) r c)
    have hValB := scalarDeterminant_normSq_le n (plusImag X (SquareMatrix.Arithmetic.scale ⟨b, 0⟩ Y)) hMcomb
      (fun r c => by rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply]; exact hEntry b hb 1 (by decide) r c)
    have hRay := souriauRay_diff_bound (detValBound_nonneg n hMcomb)
      (mul_nonneg_direct (detDiffBound_nonneg n hMcomb) (mul_nonneg_direct hM (sq_nonneg_direct (b - a))))
      hValA hValB hDMinus hDPlus
    exact (hRay.trans_eq (by dsimp only [lipVal]; ring1)).trans_lt (hSmall.trans_le hFloor)
  have hMesh : ∀ u1 u2 : Rational,
      LagrangianPath.SameMesh (scalePathY g gPos u1 path gapAll) (scalePathY g gPos u2 path gapAll) := by
    intro u1 u2
    let rec hAux : {p0 : LagrangianPiece n} → {t0 : List (LagrangianPiece n)} →
        (ch : LagrangianPath (p0 :: t0)) →
        (hG : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
          ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (q.evalX t) v)) →
        LagrangianPath.SameMesh (scalePathY g gPos u1 ch hG) (scalePathY g gPos u2 ch hG)
      | _, [], .single _, _ => .single rfl rfl
      | _, _ :: _, .cons _ _ _ _ _ tailCh, hG =>
          .cons rfl rfl (hAux tailCh (fun q hq => hG q (List.Mem.tail _ hq)))
    exact hAux path gapAll
  let rec hPieceLookup : {p0 : LagrangianPiece n} → {t0 : List (LagrangianPiece n)} →
      (ch : LagrangianPath (p0 :: t0)) →
      (hG : ∀ q ∈ p0 :: t0, ∀ t, q.start ≤ t ∧ t ≤ q.stop →
        ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (q.evalX t) v)) →
      (u1 u2 : Rational) → (k : Nat) → (q1 q2 : LagrangianPiece n) →
      (scalePathHead g gPos u1 hG :: scalePathTail g gPos u1 (fun q hq => hG q (List.Mem.tail _ hq)))[k]? = some q1 →
      (scalePathHead g gPos u2 hG :: scalePathTail g gPos u2 (fun q hq => hG q (List.Mem.tail _ hq)))[k]? = some q2 →
      ∃ orig ∈ p0 :: t0, q1.start = orig.start ∧ q1.stop = orig.stop ∧
        (∀ t, q1.evalX t = orig.evalX t ∧ q2.evalX t = orig.evalX t ∧
          q1.evalY t = SquareMatrix.Arithmetic.scale ⟨1 - u1, 0⟩ (orig.evalY t) ∧
          q2.evalY t = SquareMatrix.Arithmetic.scale ⟨1 - u2, 0⟩ (orig.evalY t))
    | p, [], .single _, _, u1, u2, k, q1, q2, h1, h2 => by
        cases k with
        | zero =>
            cases h1; cases h2
            refine ⟨p, List.Mem.head _, rfl, rfl, fun t => ⟨rfl, rfl, ?_, ?_⟩⟩
            · change Evaluation.evalMatrix ⟨t, 0⟩ (constMulPolyMatrix (scaleIdentity ⟨1 - u1, 0⟩) p.yEntries) = _
              rw [eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity]; rfl
            · change Evaluation.evalMatrix ⟨t, 0⟩ (constMulPolyMatrix (scaleIdentity ⟨1 - u2, 0⟩) p.yEntries) = _
              rw [eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity]; rfl
        | succ _ => cases h1
    | p, _ :: _, .cons _ _ _ _ _ tailCh, hG, u1, u2, k, q1, q2, h1, h2 => by
        cases k with
        | zero =>
            cases h1; cases h2
            refine ⟨p, List.Mem.head _, rfl, rfl, fun t => ⟨rfl, rfl, ?_, ?_⟩⟩
            · change Evaluation.evalMatrix ⟨t, 0⟩ (constMulPolyMatrix (scaleIdentity ⟨1 - u1, 0⟩) p.yEntries) = _
              rw [eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity]; rfl
            · change Evaluation.evalMatrix ⟨t, 0⟩ (constMulPolyMatrix (scaleIdentity ⟨1 - u2, 0⟩) p.yEntries) = _
              rw [eval_constMulPolyMatrix, ← scale_eq_mul_scaleIdentity]; rfl
        | succ m =>
            have ⟨orig, hMem, hS, hE, hEv⟩ :=
              hPieceLookup tailCh (fun q hq => hG q (List.Mem.tail _ hq)) u1 u2 m q1 q2 h1 h2
            exact ⟨orig, List.Mem.tail _ hMem, hS, hE, hEv⟩
  have hOneSubIn (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) :
      (0 : Rational) ≤ 1 - u ∧ 1 - u ≤ 1 :=
    ⟨sub_nonneg_direct hu.2, by
      have h := add_le_add_direct (Basic.le_refl (1 : Rational)) (neg_le_neg_direct hu.1)
      have eq1 : (1 : Rational) + -u = 1 - u := by ring1
      have eq2 : (1 : Rational) + -0 = 1 := by ring1
      rwa [eq1, eq2] at h⟩
  have hScaleMul (s a : Rational) (Y : SquareMatrix Canonical n) :
      SquareMatrix.Arithmetic.scale (⟨s, 0⟩ : Canonical) (SquareMatrix.Arithmetic.scale (⟨a, 0⟩ : Canonical) Y) =
      SquareMatrix.Arithmetic.scale (⟨s * a, 0⟩ : Canonical) Y := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
    have hP : (⟨s, 0⟩ : Canonical) * ⟨a, 0⟩ = ⟨s * a, 0⟩ := by
      apply Gaussian.Basic.ext
      · change s * a - 0 * 0 = s * a; ring1
      · change s * 0 + 0 * a = 0; ring1
    rw [← _root_.mul_assoc, hP]
  have hHom : idxAt 1 = idxAt 0 :=
    maslovIndex_homotopy_invariant
      (fun u _ => scalePathHead g gPos u gapAll)
      (fun u _ => scalePathTail g gPos u (fun q hq => gapAll q (List.Mem.tail _ hq)))
      (fun u _ => scalePathY g gPos u path gapAll) (fun u1 _ u2 _ => hMesh u1 u2)
      (fun _ _ => g) (fun _ _ => g) (fun _ _ => gPos) (fun _ _ => gPos)
      (fun u _ => by
        rw [(hStartYScale u).2]
        exact gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
      (fun u _ => by
        rw [(hStopYScale u).2]
        exact gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop
          ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
      floorVal lipVal hFloorPos hLipNonneg
      (fun u1 hu1 u2 hu2 hSmall k q1 q2 h1 h2 t ht => by
        obtain ⟨orig, hMem, hS, hE, hEv⟩ := hPieceLookup path gapAll u1 u2 k q1 q2 h1 h2
        have ⟨hX1, hX2, hY1, hY2⟩ := hEv t
        rw [hX1, hX2, hY1, hY2]
        have hSubEq : ((1 - u2) - (1 - u1)) ^ 2 = (u2 - u1) ^ 2 := by ring1
        exact hRayBound (orig.evalX t) (orig.evalY t) (orig.isotropic t)
          (gapAll orig hMem t ⟨hS ▸ ht.1, hE ▸ ht.2⟩)
          (hMBound orig hMem t ⟨hS ▸ ht.1, hE ▸ ht.2⟩)
          (1 - u1) (1 - u2) (hOneSubIn u1 hu1) (hOneSubIn u2 hu2)
          (by rw [hSubEq]; exact hSmall))
      (fun u1 hu1 u2 hu2 hSmall s hs => by
        rw [(hStopYScale u1).1, (hStopYScale u1).2, (hStopYScale u2).1, (hStopYScale u2).2,
          hScaleMul, hScaleMul]
        have hDiffLe : (s * (1 - u2) - s * (1 - u1)) ^ 2 ≤ (u2 - u1) ^ 2 := by
          have hFac : (s * (1 - u2) - s * (1 - u1)) ^ 2 = s ^ 2 * (u2 - u1) ^ 2 := by ring1
          rw [hFac]
          have hSLe1 : s ^ 2 ≤ 1 := by
            rw [pow_two]; exact (mul_le_mul_direct hs.2 hs.2 hs.1 (hs.1.trans hs.2)).trans_eq (one_mul 1)
          exact (mul_le_mul_of_nonneg_right_direct hSLe1 (sq_nonneg_direct (u2 - u1))).trans_eq (one_mul _)
        have hSmallS : lipVal * (s * (1 - u2) - s * (1 - u1)) ^ 2 < floorVal :=
          (mul_le_mul_of_nonneg_left_direct hDiffLe hLipNonneg).trans_lt hSmall
        have hIn (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) : (0 : Rational) ≤ s * (1 - u) ∧ s * (1 - u) ≤ 1 :=
          ⟨mul_nonneg_direct hs.1 (hOneSubIn u hu).1,
           (mul_le_mul_direct hs.2 (hOneSubIn u hu).2 (hOneSubIn u hu).1 (hs.1.trans hs.2)).trans_eq (one_mul 1)⟩
        exact hRayBound path.stopX path.stopY (path.lastPiece.isotropic path.lastPiece.stop)
          (gapAll path.lastPiece (lastPiece_mem path) path.lastPiece.stop ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
          (hMBound path.lastPiece (lastPiece_mem path) path.lastPiece.stop ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
          (s * (1 - u1)) (s * (1 - u2)) (hIn u1 hu1) (hIn u2 hu2) hSmallS)
      (fun u1 hu1 u2 hu2 hSmall s hs => by
        rw [(hStartYScale u1).1, (hStartYScale u1).2, (hStartYScale u2).1, (hStartYScale u2).2,
          hScaleMul, hScaleMul]
        have hDiffLe : (s * (1 - u2) - s * (1 - u1)) ^ 2 ≤ (u2 - u1) ^ 2 := by
          have hFac : (s * (1 - u2) - s * (1 - u1)) ^ 2 = s ^ 2 * (u2 - u1) ^ 2 := by ring1
          rw [hFac]
          have hSLe1 : s ^ 2 ≤ 1 := by
            rw [pow_two]; exact (mul_le_mul_direct hs.2 hs.2 hs.1 (hs.1.trans hs.2)).trans_eq (one_mul 1)
          exact (mul_le_mul_of_nonneg_right_direct hSLe1 (sq_nonneg_direct (u2 - u1))).trans_eq (one_mul _)
        have hSmallS : lipVal * (s * (1 - u2) - s * (1 - u1)) ^ 2 < floorVal :=
          (mul_le_mul_of_nonneg_left_direct hDiffLe hLipNonneg).trans_lt hSmall
        have hIn (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) : (0 : Rational) ≤ s * (1 - u) ∧ s * (1 - u) ≤ 1 :=
          ⟨mul_nonneg_direct hs.1 (hOneSubIn u hu).1,
           (mul_le_mul_direct hs.2 (hOneSubIn u hu).2 (hOneSubIn u hu).1 (hs.1.trans hs.2)).trans_eq (one_mul 1)⟩
        exact hRayBound path.startX path.startY (piece.isotropic piece.start)
          (gapAll piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
          (hMBound piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
          (s * (1 - u1)) (s * (1 - u2)) (hIn u1 hu1) (hIn u2 hu2) hSmallS)
  exact hAt0.symm.trans (hHom.symm.trans hAt1)

/-! ## Symplectic shear congruence invariance and vertical reference law -/

/-- Applying a lower-triangular shear leaves `evalX` pointwise unchanged. -/
theorem evalX_applyLowerShear {n : Nat} (C : SquareMatrix Canonical n) (hC : IsHermitian C)
    (p : LagrangianPiece n) (t : Rational) :
    (p.applySymplectic (SymplecticBlock.lowerShear C hC)).evalX t = p.evalX t := by
  change Evaluation.evalMatrix ⟨t, 0⟩
    (addPolyMatrix (constMulPolyMatrix identity p.xEntries)
      (constMulPolyMatrix (matrixOfFn fun _ _ => 0) p.yEntries)) = p.evalX t
  rw [eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix, identity_mul]
  apply SquareMatrix.matrix_ext; intro r c
  rw [SquareMatrix.add_apply, SquareMatrix.Multiplication.mul_apply]
  have hZ : sumFin (fun k : Fin n => (matrixOfFn fun _ _ => (0 : Canonical)) r k *
      Evaluation.evalMatrix ⟨t, 0⟩ p.yEntries k c) = 0 :=
    (sumFin_congr (fun k => by rw [matrixOfFn_apply, zero_mul])).trans sumFin_zero
  rw [hZ, add_zero]; rfl

/-- Applying a lower-triangular shear leaves `path.startX` unchanged. -/
theorem startX_applyLowerShear {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail)) (C : SquareMatrix Canonical n) (hC : IsHermitian C) :
    (path.applySymplectic (SymplecticBlock.lowerShear C hC)).startX = path.startX := by
  cases path with
  | single => exact evalX_applyLowerShear C hC piece piece.start
  | cons _ _ _ _ _ => exact evalX_applyLowerShear C hC piece piece.start

/-- Applying a lower-triangular shear leaves `path.stopX` unchanged. -/
theorem stopX_applyLowerShear {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail)) (C : SquareMatrix Canonical n) (hC : IsHermitian C) :
    (path.applySymplectic (SymplecticBlock.lowerShear C hC)).stopX = path.stopX := by
  unfold LagrangianPath.stopX
  rw [path.applySymplectic_lastPiece]
  exact evalX_applyLowerShear C hC path.lastPiece path.lastPiece.stop

/-- A single rational shear deformation controls the closed rays and the transverse endpoint caps. -/
private theorem lowerShear_invariance {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (C : SquareMatrix Canonical n) (hC : IsHermitian C)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB) :
    (∀ closed : path.FrameClosure,
      closedMaslovIndex (path.applySymplectic (SymplecticBlock.lowerShear C hC))
          (souriauRay_of_frameClosure (closed.applySymplectic _)) =
        closedMaslovIndex path (souriauRay_of_frameClosure closed)) ∧
    (∀ (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)),
    maslovIndex (path.applySymplectic (SymplecticBlock.lowerShear C hC)) gA gB gAPos gBPos
      (by rw [startX_applyLowerShear]; exact gapA)
      (by rw [stopX_applyLowerShear]; exact gapB) =
      maslovIndex path gA gB gAPos gBPos gapA gapB) := by
  have hScaleHerm (u : Rational) : IsHermitian (SquareMatrix.Arithmetic.scale ⟨u, 0⟩ C) := by
    apply (isHermitian_iff_adjoint _).mpr
    have hCU : conj (⟨u, 0⟩ : Canonical) = ⟨u, 0⟩ :=
      Gaussian.Basic.ext rfl (by change -(0 : Rational) = 0; ring1)
    rw [adjoint_scale, hCU, (isHermitian_iff_adjoint C).mp hC]
  let shearU (u : Rational) : SymplecticBlock n :=
    SymplecticBlock.lowerShear (SquareMatrix.Arithmetic.scale ⟨u, 0⟩ C) (hScaleHerm u)
  let fam (u : Rational) := path.applySymplectic (shearU u)
  have hShearX (u : Rational) (p : LagrangianPiece n) (t : Rational) :
      (p.applySymplectic (shearU u)).evalX t = p.evalX t :=
    evalX_applyLowerShear (SquareMatrix.Arithmetic.scale ⟨u, 0⟩ C) (hScaleHerm u) p t
  have hShearY (u : Rational) (p : LagrangianPiece n) (t : Rational) :
      (p.applySymplectic (shearU u)).evalY t =
        SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u, 0⟩ (mul C (p.evalX t))) (p.evalY t) := by
    change Evaluation.evalMatrix ⟨t, 0⟩
      (addPolyMatrix (constMulPolyMatrix (SquareMatrix.Arithmetic.scale ⟨u, 0⟩ C) p.xEntries)
        (constMulPolyMatrix identity p.yEntries)) = _
    rw [eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix, mul_scale_left, identity_mul]
    rfl
  have hFamStartX (u : Rational) : (fam u).startX = path.startX :=
    startX_applyLowerShear path (SquareMatrix.Arithmetic.scale ⟨u, 0⟩ C) (hScaleHerm u)
  have hFamStopX (u : Rational) : (fam u).stopX = path.stopX :=
    stopX_applyLowerShear path (SquareMatrix.Arithmetic.scale ⟨u, 0⟩ C) (hScaleHerm u)
  have hPieceMinGap : ∀ ps : List (LagrangianPiece n),
      ∃ gMin : Rational, 0 < gMin ∧ ∀ p ∈ ps, gMin ≤ p.gap := by
    intro ps
    induction ps with
    | nil => exact ⟨1, by decide, fun _ h => nomatch h⟩
    | cons p rest ih =>
        obtain ⟨gR, gRPos, hR⟩ := ih
        refine ⟨min p.gap gR, Basic.lt_min p.gap_pos gRPos, fun q hq => ?_⟩
        cases hq with
        | head => exact Basic.min_le_left _ _
        | tail _ hm => exact (Basic.min_le_right _ _).trans (hR q hm)
  obtain ⟨gMin, gMinPos, hGMin⟩ := hPieceMinGap (piece :: tail)
  let cFrob : Rational := sumFin fun r : Fin n => sumFin fun c : Fin n => normSq (C r c)
  have hCFrobNonneg : 0 ≤ cFrob :=
    weight_sum_nonnegative _ (fun r => weight_sum_nonnegative _ (fun c => Gaussian.Norm.Basic.normSq_nonneg _))
  let scaleMax : Rational := ((n + n : Nat) : Rational) ^ 2 * (((n + n : Nat) : Rational) + cFrob) + 1
  have hScaleMaxPos : 0 < scaleMax := by
    dsimp only [scaleMax]
    have hN : (0 : Rational) ≤ ((n + n : Nat) : Rational) :=
      Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le (n + n))
    have h1 := mul_nonneg_direct (sq_nonneg_direct ((n + n : Nat) : Rational))
      (addNonneg hN hCFrobNonneg)
    have h2 := add_le_add_direct h1 (Basic.le_refl (1 : Rational))
    rw [zero_add] at h2
    exact (by decide : (0 : Rational) < 1).trans_le h2
  have hScaleLe (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) :
      LagrangianPiece.sympInvScale (shearU u) ≤ scaleMax := by
    unfold LagrangianPiece.sympInvScale; dsimp only [scaleMax]
    have hFrobLe : (sumFin fun r : Fin (n + n) => sumFin fun c : Fin (n + n) =>
        normSq ((shearU u).sympInvMatrix r c)) ≤ ((n + n : Nat) : Rational) + cFrob := by
      rw [sumFin_split]
      have hUSq : u ^ 2 ≤ 1 := by
        rw [pow_two]; exact (mul_le_mul_direct hu.2 hu.2 hu.1 (hu.1.trans hu.2)).trans_eq (one_mul 1)
      have hIdRow (i : Fin n) : (sumFin fun c : Fin n => normSq ((identity : SquareMatrix Canonical n) i c)) ≤ 1 := by
        have hEq : sumFin (fun c : Fin n => normSq ((identity : SquareMatrix Canonical n) i c)) =
            sumFin (fun c : Fin n => if c = i then (1 : Rational) else 0) := by
          apply sumFin_congr; intro c; unfold identity; rw [matrixOfFn_apply]
          by_cases h : c = i
          · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, Gaussian.Norm.Basic.normSq_one]
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Gaussian.Norm.Basic.normSq_zero]
        rw [hEq, sumFin_ite_eq]
      have hTop : (sumFin fun i : Fin n => sumFin fun c : Fin (n + n) =>
          normSq ((shearU u).sympInvMatrix (Fin.castAdd n i) c)) ≤ (n : Rational) := by
        have hRow (i : Fin n) : (sumFin fun c : Fin (n + n) =>
            normSq ((shearU u).sympInvMatrix (Fin.castAdd n i) c)) ≤ 1 := by
          rw [sumFin_split]
          have hR0 : sumFin (fun j : Fin n =>
              normSq ((shearU u).sympInvMatrix (Fin.castAdd n i) (Fin.natAdd n j))) = 0 := by
            have eq0 : sumFin (fun j : Fin n =>
                normSq ((shearU u).sympInvMatrix (Fin.castAdd n i) (Fin.natAdd n j))) =
                sumFin (fun _ : Fin n => (0 : Rational)) :=
              sumFin_congr (fun j => by
                unfold SymplecticBlock.sympInvMatrix block2 shearU SymplecticBlock.lowerShear
                rw [block_lr, Rectangular.ofFn_apply, SquareMatrix.Arithmetic.scale_apply, adjoint_apply,
                  matrixOfFn_apply, Gaussian.Basic.conj_zero, mul_zero, Gaussian.Norm.Basic.normSq_zero])
            rw [eq0, sumFin_zero]
          rw [hR0, add_zero]
          have hL : sumFin (fun j : Fin n =>
              normSq ((shearU u).sympInvMatrix (Fin.castAdd n i) (Fin.castAdd n j))) =
              sumFin (fun j : Fin n => normSq ((identity : SquareMatrix Canonical n) i j)) := by
            apply sumFin_congr; intro j
            unfold SymplecticBlock.sympInvMatrix block2 shearU SymplecticBlock.lowerShear
            rw [block_ll, adjoint_identity]
          rw [hL]; exact hIdRow i
        exact (sumFin_le hRow).trans_eq (by rw [sumFin_const_rat, mul_one])
      have hBot : (sumFin fun i : Fin n => sumFin fun c : Fin (n + n) =>
          normSq ((shearU u).sympInvMatrix (Fin.natAdd n i) c)) ≤ (n : Rational) + cFrob := by
        have hRow (i : Fin n) : (sumFin fun c : Fin (n + n) =>
            normSq ((shearU u).sympInvMatrix (Fin.natAdd n i) c)) ≤
            (sumFin fun j : Fin n => normSq (C i j)) + 1 := by
          rw [sumFin_split]
          have hL : sumFin (fun j : Fin n =>
              normSq ((shearU u).sympInvMatrix (Fin.natAdd n i) (Fin.castAdd n j))) ≤
              sumFin fun j : Fin n => normSq (C i j) := by
            apply sumFin_le; intro j
            unfold SymplecticBlock.sympInvMatrix block2 shearU SymplecticBlock.lowerShear
            rw [block_rl, Rectangular.ofFn_apply, SquareMatrix.Arithmetic.scale_apply, adjoint_scale,
              SquareMatrix.Arithmetic.scale_apply, (isHermitian_iff_adjoint C).mp hC,
              Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul,
              show normSq (-1 : Canonical) = 1 by decide +kernel, one_mul]
            have hCU : normSq (conj (⟨u, 0⟩ : Canonical)) = u ^ 2 := by
              rw [Gaussian.Norm.Basic.normSq_eq_canonical]
              change u * u + (-0) * (-0) = u ^ 2; ring1
            rw [hCU]
            exact (mul_le_mul_of_nonneg_right_direct hUSq (Gaussian.Norm.Basic.normSq_nonneg _)).trans_eq (one_mul _)
          have hR : sumFin (fun j : Fin n =>
              normSq ((shearU u).sympInvMatrix (Fin.natAdd n i) (Fin.natAdd n j))) ≤ 1 := by
            have hEq : sumFin (fun j : Fin n =>
                normSq ((shearU u).sympInvMatrix (Fin.natAdd n i) (Fin.natAdd n j))) =
                sumFin (fun j : Fin n => normSq ((identity : SquareMatrix Canonical n) i j)) := by
              apply sumFin_congr; intro j
              unfold SymplecticBlock.sympInvMatrix block2 shearU SymplecticBlock.lowerShear
              rw [block_rr, adjoint_identity]
            rw [hEq]; exact hIdRow i
          exact add_le_add_direct hL hR
        have hS := sumFin_le hRow
        rw [sumFin_add, sumFin_const_rat, mul_one] at hS
        exact hS.trans_eq (by dsimp only [cFrob]; ring1)
      exact (add_le_add_direct hTop hBot).trans_eq (by
        rw [Rat.Fraction.Cast.natCast_add_direct n n]; ring1)
    exact add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct hFrobLe (sq_nonneg_direct ((n + n : Nat) : Rational)))
      (Basic.le_refl 1)
  have hListBound : ∀ ps : List (LagrangianPiece n),
      ∃ M : Rational, 0 ≤ M ∧ ∀ p ∈ ps, ∀ t, p.start ≤ t ∧ t ≤ p.stop →
        ∀ r c : Fin n, normSq (p.evalX t r c) ≤ M ∧ normSq (p.evalY t r c) ≤ M ∧
          normSq (mul C (p.evalX t) r c) ≤ M := by
    intro ps
    induction ps with
    | nil => exact ⟨0, Basic.le_refl 0, fun _ h => nomatch h⟩
    | cons p rest ih =>
        let cxPoly := constMulPolyMatrix C p.xEntries
        let bP : Rational := sumFin fun r : Fin n => sumFin fun c : Fin n =>
          polyNormBoundOn (p.xEntries r c) p.start p.stop +
          polyNormBoundOn (p.yEntries r c) p.start p.stop +
          polyNormBoundOn (cxPoly r c) p.start p.stop
        have hbPNonneg : 0 ≤ bP :=
          weight_sum_nonnegative _ (fun r => weight_sum_nonnegative _ (fun c =>
            addNonneg (addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _))
              (polyNormBoundOn_nonneg _ _ _)))
        obtain ⟨MR, hMR, hbR⟩ := ih
        refine ⟨bP + MR, addNonneg hbPNonneg hMR, fun q hq t ht r c => ?_⟩
        cases hq with
        | head =>
            have hRow := weight_le_sum (fun i => sumFin fun j : Fin n =>
                polyNormBoundOn (p.xEntries i j) p.start p.stop +
                polyNormBoundOn (p.yEntries i j) p.start p.stop +
                polyNormBoundOn (cxPoly i j) p.start p.stop)
              (fun i => weight_sum_nonnegative _ (fun j =>
                addNonneg (addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _))
                  (polyNormBoundOn_nonneg _ _ _))) r
            have hEnt := weight_le_sum (fun j =>
                polyNormBoundOn (p.xEntries r j) p.start p.stop +
                polyNormBoundOn (p.yEntries r j) p.start p.stop +
                polyNormBoundOn (cxPoly r j) p.start p.stop)
              (fun j => addNonneg (addNonneg (polyNormBoundOn_nonneg _ _ _) (polyNormBoundOn_nonneg _ _ _))
                (polyNormBoundOn_nonneg _ _ _)) c
            have hB := hEnt.trans hRow
            have h1 : normSq (p.evalX t r c) ≤ polyNormBoundOn (p.xEntries r c) p.start p.stop := by
              unfold LagrangianPiece.evalX; rw [Evaluation.evalMatrix_apply]
              exact eval_normSq_le_polyNormBoundOn (p.xEntries r c) ht.1 ht.2
            have h2 : normSq (p.evalY t r c) ≤ polyNormBoundOn (p.yEntries r c) p.start p.stop := by
              unfold LagrangianPiece.evalY; rw [Evaluation.evalMatrix_apply]
              exact eval_normSq_le_polyNormBoundOn (p.yEntries r c) ht.1 ht.2
            have h3 : normSq (mul C (p.evalX t) r c) ≤ polyNormBoundOn (cxPoly r c) p.start p.stop := by
              have hEq : mul C (p.evalX t) = Evaluation.evalMatrix ⟨t, 0⟩ cxPoly :=
                (eval_constMulPolyMatrix C p.xEntries ⟨t, 0⟩).symm
              rw [hEq, Evaluation.evalMatrix_apply]
              exact eval_normSq_le_polyNormBoundOn (cxPoly r c) ht.1 ht.2
            have p1N := polyNormBoundOn_nonneg (p.xEntries r c) p.start p.stop
            have p2N := polyNormBoundOn_nonneg (p.yEntries r c) p.start p.stop
            have p3N := polyNormBoundOn_nonneg (cxPoly r c) p.start p.stop
            refine ⟨?_, ?_, ?_⟩
            · have s1 : normSq (p.evalX t r c) ≤ bP := by
                have a1 := add_le_add_direct (add_le_add_direct h1 p2N) p3N
                rw [add_zero, add_zero] at a1; exact a1.trans hB
              have a2 := add_le_add_direct s1 hMR; rwa [add_zero] at a2
            · have s2 : normSq (p.evalY t r c) ≤ bP := by
                have a1 := add_le_add_direct (add_le_add_direct p1N h2) p3N
                rw [zero_add, add_zero] at a1; exact a1.trans hB
              have a2 := add_le_add_direct s2 hMR; rwa [add_zero] at a2
            · have s3 : normSq (mul C (p.evalX t) r c) ≤ bP := by
                have a1 := add_le_add_direct (add_le_add_direct p1N p2N) h3
                rw [add_zero, zero_add] at a1; exact a1.trans hB
              have a2 := add_le_add_direct s3 hMR; rwa [add_zero] at a2
        | tail _ hMem =>
            have ⟨h1, h2, h3⟩ := hbR q hMem t ht r c
            have a1 := add_le_add_direct hbPNonneg h1; rw [zero_add] at a1
            have a2 := add_le_add_direct hbPNonneg h2; rw [zero_add] at a2
            have a3 := add_le_add_direct hbPNonneg h3; rw [zero_add] at a3
            exact ⟨a1, a2, a3⟩
  obtain ⟨M, hM, hMBound⟩ := hListBound (piece :: tail)
  let gFloor : Rational := min (gMin / scaleMax) (min gA gB)
  have hGFloorPos : 0 < gFloor :=
    Basic.lt_min (div_pos_direct gMinPos hScaleMaxPos) (Basic.lt_min gAPos gBPos)
  let floorVal : Rational := (gFloor ^ n) ^ 2
  have hFloorPos : 0 < floorVal := exact_rational_sq_pos (pow_pos_direct hGFloorPos n).ne.symm
  let Mcomb : Rational := 10 * M
  have hMcomb : 0 ≤ Mcomb := mul_nonneg_direct (by decide : (0 : Rational) ≤ 10) hM
  let lipVal : Rational := 4 * detValBound n Mcomb * (detDiffBound n Mcomb * M)
  have hLipNonneg : 0 ≤ lipVal :=
    mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (detValBound_nonneg n hMcomb))
      (mul_nonneg_direct (detDiffBound_nonneg n hMcomb) hM)
  have hShearRayDom (X Y : SquareMatrix Canonical n)
      (hB : ∀ r c : Fin n, normSq (X r c) ≤ M ∧ normSq (Y r c) ≤ M ∧ normSq (mul C X r c) ≤ M)
      (s u1 u2 : Rational) (hs : (0 : Rational) ≤ s ∧ s ≤ 1)
      (hu1 : (0 : Rational) ≤ u1 ∧ u1 ≤ 1) (hu2 : (0 : Rational) ≤ u2 ∧ u2 ≤ 1)
      (hFloorAt : floorVal ≤ normSq (souriauRay X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
        (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C X)) Y))))
      (hSmall : lipVal * (u2 - u1) ^ 2 < floorVal) :
      normSq (souriauRay X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
          (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u2, 0⟩ (mul C X)) Y)) -
        souriauRay X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
          (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C X)) Y))) <
      normSq (souriauRay X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
        (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C X)) Y))) := by
    have hSLe1 : s ^ 2 ≤ 1 := by
      rw [pow_two]; exact (mul_le_mul_direct hs.2 hs.2 hs.1 (hs.1.trans hs.2)).trans_eq (one_mul 1)
    have hEntry (u : Rational) (hu : (0 : Rational) ≤ u ∧ u ≤ 1) (sgn : Rational) (hSgn : sgn ^ 2 = 1)
        (r c : Fin n) :
        normSq (X r c + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) *
          ((⟨u, 0⟩ : Canonical) * mul C X r c + Y r c))) ≤ Mcomb := by
      have hULe1 : u ^ 2 ≤ 1 := by
        rw [pow_two]; exact (mul_le_mul_direct hu.2 hu.2 hu.1 (hu.1.trans hu.2)).trans_eq (one_mul 1)
      have hNormI : normSq (⟨0, sgn⟩ : Canonical) = 1 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        calc (0 : Rational) * 0 + sgn * sgn = sgn ^ 2 := by ring1
          _ = 1 := hSgn
      have hNormS : normSq (⟨s, 0⟩ : Canonical) = s ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change s * s + 0 * 0 = s ^ 2; ring1
      have hNormU : normSq (⟨u, 0⟩ : Canonical) = u ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change u * u + 0 * 0 = u ^ 2; ring1
      have hCX : normSq ((⟨u, 0⟩ : Canonical) * mul C X r c) ≤ M := by
        rw [Gaussian.Norm.Basic.normSq_mul, hNormU]
        exact (mul_le_mul_direct hULe1 (hB r c).2.2 (Gaussian.Norm.Basic.normSq_nonneg _)
          (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul M)
      have hInner : normSq ((⟨u, 0⟩ : Canonical) * mul C X r c + Y r c) ≤ 4 * M := by
        have h2 := normSq_add_le_two ((⟨u, 0⟩ : Canonical) * mul C X r c) (Y r c)
        exact (h2.trans (add_le_add_direct
          (mul_le_mul_of_nonneg_left_direct hCX (by decide : (0 : Rational) ≤ 2))
          (mul_le_mul_of_nonneg_left_direct (hB r c).2.1 (by decide : (0 : Rational) ≤ 2)))).trans_eq (by ring1)
      have hScaled : normSq ((⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) *
          ((⟨u, 0⟩ : Canonical) * mul C X r c + Y r c))) ≤ 4 * M := by
        rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul, hNormI, hNormS, one_mul]
        exact (mul_le_mul_direct hSLe1 hInner (Gaussian.Norm.Basic.normSq_nonneg _)
          (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
      have h2 := normSq_add_le_two (X r c) ((⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) *
          ((⟨u, 0⟩ : Canonical) * mul C X r c + Y r c)))
      have hXLe : 2 * normSq (X r c) ≤ 2 * M :=
        mul_le_mul_of_nonneg_left_direct (hB r c).1 (by decide : (0 : Rational) ≤ 2)
      have hYLe : 2 * normSq ((⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) *
          ((⟨u, 0⟩ : Canonical) * mul C X r c + Y r c))) ≤ 8 * M :=
        (mul_le_mul_of_nonneg_left_direct hScaled (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1)
      exact (h2.trans (add_le_add_direct hXLe hYLe)).trans_eq (by dsimp only [Mcomb]; ring1)
    have hDiffEntry (sgn : Rational) (hSgn : sgn ^ 2 = 1) (r c : Fin n) :
        normSq ((X r c + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) *
            ((⟨u2, 0⟩ : Canonical) * mul C X r c + Y r c))) -
          (X r c + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) *
            ((⟨u1, 0⟩ : Canonical) * mul C X r c + Y r c)))) ≤ M * (u2 - u1) ^ 2 := by
      have hFac : (X r c + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) *
            ((⟨u2, 0⟩ : Canonical) * mul C X r c + Y r c))) -
          (X r c + (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) *
            ((⟨u1, 0⟩ : Canonical) * mul C X r c + Y r c))) =
          (⟨0, sgn⟩ : Canonical) * ((⟨s, 0⟩ : Canonical) * ((⟨u2 - u1, 0⟩ : Canonical) * mul C X r c)) := by
        have hSub : (⟨u2, 0⟩ : Canonical) - ⟨u1, 0⟩ = ⟨u2 - u1, 0⟩ :=
          Gaussian.Basic.ext rfl (by change (0 : Rational) - 0 = 0; ring1)
        rw [← hSub]; ring1
      rw [hFac, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul]
      have hNormI : normSq (⟨0, sgn⟩ : Canonical) = 1 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]
        calc (0 : Rational) * 0 + sgn * sgn = sgn ^ 2 := by ring1
          _ = 1 := hSgn
      have hNormS : normSq (⟨s, 0⟩ : Canonical) = s ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change s * s + 0 * 0 = s ^ 2; ring1
      have hNormD : normSq (⟨u2 - u1, 0⟩ : Canonical) = (u2 - u1) ^ 2 := by
        rw [Gaussian.Norm.Basic.normSq_eq_canonical]; change (u2 - u1) * (u2 - u1) + 0 * 0 = (u2 - u1) ^ 2; ring1
      rw [hNormI, hNormS, hNormD, one_mul]
      have h1 : (u2 - u1) ^ 2 * normSq (mul C X r c) ≤ M * (u2 - u1) ^ 2 := by
        rw [mul_comm M]; exact mul_le_mul_of_nonneg_left_direct (hB r c).2.2 (sq_nonneg_direct (u2 - u1))
      exact (mul_le_mul_direct hSLe1 h1
        (mul_nonneg_direct (sq_nonneg_direct (u2 - u1)) (Gaussian.Norm.Basic.normSq_nonneg _))
        (by decide : (0 : Rational) ≤ 1)).trans_eq (one_mul _)
    let Y1 := SquareMatrix.Arithmetic.scale ⟨s, 0⟩
      (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C X)) Y)
    let Y2 := SquareMatrix.Arithmetic.scale ⟨s, 0⟩
      (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u2, 0⟩ (mul C X)) Y)
    have hDMinus := scalarDeterminant_diff_normSq_le n (minusImag X Y1) (minusImag X Y2) hMcomb
      (mul_nonneg_direct hM (sq_nonneg_direct (u2 - u1)))
      (fun r c => by
        rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.add_apply,
          SquareMatrix.Arithmetic.scale_apply]
        exact hEntry u1 hu1 (-1) (by decide) r c)
      (fun r c => by
        rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.add_apply,
          SquareMatrix.Arithmetic.scale_apply]
        exact hEntry u2 hu2 (-1) (by decide) r c)
      (fun r c => by
        rw [minusImag_apply, minusImag_apply, SquareMatrix.Arithmetic.scale_apply,
          SquareMatrix.Arithmetic.scale_apply, SquareMatrix.add_apply, SquareMatrix.add_apply,
          SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        exact hDiffEntry (-1) (by decide) r c)
    have hDPlus := scalarDeterminant_diff_normSq_le n (plusImag X Y1) (plusImag X Y2) hMcomb
      (mul_nonneg_direct hM (sq_nonneg_direct (u2 - u1)))
      (fun r c => by
        rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.add_apply,
          SquareMatrix.Arithmetic.scale_apply]
        exact hEntry u1 hu1 1 (by decide) r c)
      (fun r c => by
        rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.add_apply,
          SquareMatrix.Arithmetic.scale_apply]
        exact hEntry u2 hu2 1 (by decide) r c)
      (fun r c => by
        rw [plusImag_apply, plusImag_apply, SquareMatrix.Arithmetic.scale_apply,
          SquareMatrix.Arithmetic.scale_apply, SquareMatrix.add_apply, SquareMatrix.add_apply,
          SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]
        exact hDiffEntry 1 (by decide) r c)
    have hValA := scalarDeterminant_normSq_le n (minusImag X Y1) hMcomb
      (fun r c => by
        rw [minusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.add_apply,
          SquareMatrix.Arithmetic.scale_apply]
        exact hEntry u1 hu1 (-1) (by decide) r c)
    have hValB := scalarDeterminant_normSq_le n (plusImag X Y2) hMcomb
      (fun r c => by
        rw [plusImag_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.add_apply,
          SquareMatrix.Arithmetic.scale_apply]
        exact hEntry u2 hu2 1 (by decide) r c)
    have hRay := souriauRay_diff_bound (detValBound_nonneg n hMcomb)
      (mul_nonneg_direct (detDiffBound_nonneg n hMcomb) (mul_nonneg_direct hM (sq_nonneg_direct (u2 - u1))))
      hValA hValB hDMinus hDPlus
    exact (hRay.trans_eq (by dsimp only [lipVal]; ring1)).trans_lt (hSmall.trans_le hFloorAt)
  have hMesh : ∀ u1 u2 : Rational, LagrangianPath.SameMesh (fam u1) (fam u2) := by
    intro u1 u2
    have hAux : ∀ {ps : List (LagrangianPiece n)} (ch : LagrangianPath ps),
        LagrangianPath.SameMesh (ch.applySymplectic (shearU u1)) (ch.applySymplectic (shearU u2)) := by
      intro ps ch
      induction ch with
      | single _ => exact .single rfl rfl
      | cons _ _ _ _ _ _ ih => exact .cons rfl rfl ih
    exact hAux path
  have hPieceLookup : ∀ (u1 u2 : Rational) (k : Nat) (q1 q2 : LagrangianPiece n),
      ((piece.applySymplectic (shearU u1)) :: tail.map (LagrangianPiece.applySymplectic (shearU u1)))[k]? = some q1 →
      ((piece.applySymplectic (shearU u2)) :: tail.map (LagrangianPiece.applySymplectic (shearU u2)))[k]? = some q2 →
      ∃ orig ∈ piece :: tail,
        q1 = orig.applySymplectic (shearU u1) ∧ q2 = orig.applySymplectic (shearU u2) := by
    intro u1 u2
    have hAux : ∀ (ps : List (LagrangianPiece n)) (k : Nat) (q1 q2 : LagrangianPiece n),
        (ps.map (LagrangianPiece.applySymplectic (shearU u1)))[k]? = some q1 →
        (ps.map (LagrangianPiece.applySymplectic (shearU u2)))[k]? = some q2 →
        ∃ orig ∈ ps, q1 = orig.applySymplectic (shearU u1) ∧ q2 = orig.applySymplectic (shearU u2) := by
      intro ps
      induction ps with
      | nil => intro k _ _ h1; cases k <;> cases h1
      | cons p rest ih =>
          intro k q1 q2 h1 h2
          cases k with
          | zero => cases h1; cases h2; exact ⟨p, List.Mem.head _, rfl, rfl⟩
          | succ m =>
              obtain ⟨orig, hMem, r1, r2⟩ := ih m q1 q2 h1 h2
              exact ⟨orig, List.Mem.tail _ hMem, r1, r2⟩
    exact hAux (piece :: tail)
  have hConjNorm (z : Canonical) : normSq (conj z) = normSq z := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
    change z.re * z.re + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im; ring1
  have hRayFloorOfGap (X Y : SquareMatrix Canonical n) (iso : IsIsotropic X Y)
      (gLoc : Rational) (hGLoc : gFloor ≤ gLoc)
      (hGap : ∀ v, gLoc * Norm.vector v ≤ Norm.vector (matrixVector X v) + Norm.vector (matrixVector Y v)) :
      floorVal ≤ normSq (souriauRay X Y) := by
    have hGapF : ∀ v, gFloor * Norm.vector v ≤ Norm.vector (matrixVector X v) + Norm.vector (matrixVector Y v) :=
      fun v => (mul_le_mul_of_nonneg_right_direct hGLoc (Norm.vector_nonnegative v)).trans (hGap v)
    unfold souriauRay; rw [Gaussian.Norm.Basic.normSq_mul, hConjNorm]
    have h1 := det_minusImag_normSq_lower iso hGFloorPos hGapF
    have h2 := det_plusImag_normSq_lower iso hGFloorPos hGapF
    dsimp only [floorVal]; rw [pow_two]
    exact mul_le_mul_direct h1 h2 (pow_pos_direct hGFloorPos n).le ((pow_pos_direct hGFloorPos n).le.trans h1)
  have hScale1Eq (M0 : SquareMatrix Canonical n) : SquareMatrix.Arithmetic.scale ⟨1, 0⟩ M0 = M0 := by
    apply SquareMatrix.matrix_ext; intro r c; rw [SquareMatrix.Arithmetic.scale_apply]
    change (1 : Canonical) * M0 r c = M0 r c; exact one_mul _
  have rayDom (u1 : Rational) (hu1 : 0 ≤ u1 ∧ u1 ≤ 1) (u2 : Rational) (hu2 : 0 ≤ u2 ∧ u2 ≤ 1)
      (hSmall : lipVal * (u2 - u1) ^ 2 < floorVal) (k : Nat) (q1 q2 : LagrangianPiece n)
      (h1 : ((piece.applySymplectic (shearU u1)) :: tail.map (LagrangianPiece.applySymplectic (shearU u1)))[k]? =
        some q1)
      (h2 : ((piece.applySymplectic (shearU u2)) :: tail.map (LagrangianPiece.applySymplectic (shearU u2)))[k]? =
        some q2)
      (t : Rational) (ht : q1.start ≤ t ∧ t ≤ q1.stop) :
      normSq (souriauRay (q2.evalX t) (q2.evalY t) - souriauRay (q1.evalX t) (q1.evalY t)) <
        normSq (souriauRay (q1.evalX t) (q1.evalY t)) := by
    obtain ⟨orig, hMem, rfl, rfl⟩ := hPieceLookup u1 u2 k q1 q2 h1 h2
    have htOrig : orig.start ≤ t ∧ t ≤ orig.stop := ht
    rw [hShearX, hShearX, hShearY, hShearY]
    have hY1 : SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C (orig.evalX t))) (orig.evalY t) =
        SquareMatrix.Arithmetic.scale ⟨1, 0⟩
          (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C (orig.evalX t))) (orig.evalY t)) :=
      (hScale1Eq _).symm
    have hY2 : SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u2, 0⟩ (mul C (orig.evalX t))) (orig.evalY t) =
        SquareMatrix.Arithmetic.scale ⟨1, 0⟩
          (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u2, 0⟩ (mul C (orig.evalX t))) (orig.evalY t)) :=
      (hScale1Eq _).symm
    rw [hY1, hY2]
    have hGapGe : gFloor ≤ (orig.applySymplectic (shearU u1)).gap := by
      have hStep1 : gFloor ≤ gMin / scaleMax := Basic.min_le_left _ _
      have hStep2 : gMin / scaleMax ≤ orig.gap / LagrangianPiece.sympInvScale (shearU u1) := by
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hInvLe : scaleMax⁻¹ ≤ (LagrangianPiece.sympInvScale (shearU u1))⁻¹ := by
          have hPos1 := LagrangianPiece.sympInvScale_pos (shearU u1)
          have hMul := mul_le_mul_of_nonneg_left_direct (hScaleLe u1 hu1) (inv_pos_direct hPos1).le
          rw [Rat.Fraction.Field.inv_mul_cancel _ hPos1.ne.symm] at hMul
          have hMul2 := mul_le_mul_of_nonneg_right_direct hMul (inv_pos_direct hScaleMaxPos).le
          rwa [one_mul, mul_assoc, Rat.Fraction.Field.mul_inv_cancel _ hScaleMaxPos.ne.symm, mul_one] at hMul2
        exact mul_le_mul_direct (hGMin orig hMem) hInvLe (inv_pos_direct hScaleMaxPos).le orig.gap_pos.le
      exact hStep1.trans hStep2
    have hFloor1 : floorVal ≤ normSq (souriauRay (orig.evalX t) (SquareMatrix.Arithmetic.scale ⟨1, 0⟩
        (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C (orig.evalX t))) (orig.evalY t)))) := by
      rw [hScale1Eq]
      have hEqX := hShearX u1 orig t
      have hEqY := hShearY u1 orig t
      have hF := hRayFloorOfGap ((orig.applySymplectic (shearU u1)).evalX t)
        ((orig.applySymplectic (shearU u1)).evalY t)
        ((orig.applySymplectic (shearU u1)).isotropic t)
        (orig.applySymplectic (shearU u1)).gap hGapGe
        ((orig.applySymplectic (shearU u1)).gap_lower t htOrig)
      rwa [hEqX, hEqY] at hF
    exact hShearRayDom (orig.evalX t) (orig.evalY t) (hMBound orig hMem t htOrig)
      1 u1 u2 ⟨by decide, Basic.le_refl 1⟩ hu1 hu2 hFloor1 hSmall
  refine ⟨?_, ?_⟩
  · intro closed
    let index (S : SymplecticBlock n) :=
      closedMaslovIndex (path.applySymplectic S) (souriauRay_of_frameClosure (closed.applySymplectic S))
    have deform : index (shearU 1) = index (shearU 0) :=
      closedMaslovIndex_homotopy_invariant _ _ fam hMesh
        (fun u => souriauRay_of_frameClosure (closed.applySymplectic (shearU u))) floorVal lipVal hFloorPos hLipNonneg
        (fun u v hu hv small => syncPathSouriauChains_normDom _ (rayDom u hu v hv small))
    have atOne : shearU 1 = SymplecticBlock.lowerShear C hC := by
      dsimp only [shearU]
      congr 1
      exact hScale1Eq C
    have atZero : ∀ i j, (shearU 0).b i j = -(shearU 0).c i j ∧ (shearU 0).d i j = (shearU 0).a i j := by
      intro i j
      refine ⟨?_, rfl⟩
      change (matrixOfFn fun _ _ : Fin n => (0 : Canonical)) i j = -(SquareMatrix.Arithmetic.scale ⟨0, 0⟩ C i j)
      rw [matrixOfFn_apply, SquareMatrix.Arithmetic.scale_apply]
      change (0 : Canonical) = -(0 * C i j)
      rw [zero_mul, neg_zero]
    exact ((congrArg index atOne).symm.trans deform).trans (closedMaslovIndex_complexLinear path closed _ atZero)
  intro gapA gapB
  have hHom : maslovIndex (fam 1) gA gB gAPos gBPos (by rw [hFamStartX]; exact gapA) (by rw [hFamStopX]; exact gapB) =
      maslovIndex (fam 0) gA gB gAPos gBPos (by rw [hFamStartX]; exact gapA) (by rw [hFamStopX]; exact gapB) :=
    maslovIndex_homotopy_invariant
      (fun u _ => piece.applySymplectic (shearU u))
      (fun u _ => tail.map (LagrangianPiece.applySymplectic (shearU u)))
      (fun u _ => fam u) (fun u1 _ u2 _ => hMesh u1 u2)
      (fun _ _ => gA) (fun _ _ => gB) (fun _ _ => gAPos) (fun _ _ => gBPos)
      (fun u _ => by rw [hFamStartX]; exact gapA)
      (fun u _ => by rw [hFamStopX]; exact gapB)
      floorVal lipVal hFloorPos hLipNonneg
      rayDom
      (fun u1 hu1 u2 hu2 hSmall s hs => by
        rw [hFamStopX, hFamStopX]
        have hStopY (u : Rational) : (fam u).stopY =
            SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u, 0⟩ (mul C path.stopX)) path.stopY := by
          unfold LagrangianPath.stopY; rw [path.applySymplectic_lastPiece]
          exact hShearY u path.lastPiece path.lastPiece.stop
        rw [hStopY, hStopY]
        have hFloorB : floorVal ≤ normSq (souriauRay path.stopX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
            (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C path.stopX)) path.stopY))) := by
          have hIso1 : IsIsotropic path.stopX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
              (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C path.stopX)) path.stopY)) := by
            rw [← hStopY u1, ← hFamStopX u1]
            exact isIsotropic_scale_real (stop_isotropic (fam u1)) s
          exact hRayFloorOfGap _ _ hIso1 gB
            ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))
            (fun v => by
              have h := add_le_add_direct (gapB v)
                (Norm.vector_nonnegative (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
                  (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C path.stopX)) path.stopY)) v))
              rwa [add_zero] at h)
        exact hShearRayDom path.stopX path.stopY
          (hMBound path.lastPiece (lastPiece_mem path) path.lastPiece.stop
            ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩)
          s u1 u2 hs hu1 hu2 hFloorB hSmall)
      (fun u1 hu1 u2 hu2 hSmall s hs => by
        rw [hFamStartX, hFamStartX]
        have hStartY (u : Rational) : (fam u).startY =
            SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u, 0⟩ (mul C path.startX)) path.startY := by
          cases path with
          | single => exact hShearY u piece piece.start
          | cons _ _ _ _ _ => exact hShearY u piece piece.start
        rw [hStartY, hStartY]
        have hFloorA : floorVal ≤ normSq (souriauRay path.startX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
            (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C path.startX)) path.startY))) := by
          have hIso1 : IsIsotropic path.startX (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
              (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C path.startX)) path.startY)) := by
            rw [← hStartY u1, ← hFamStartX u1]
            exact isIsotropic_scale_real (start_isotropic (fam u1)) s
          exact hRayFloorOfGap _ _ hIso1 gA
            ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))
            (fun v => by
              have h := add_le_add_direct (gapA v)
                (Norm.vector_nonnegative (matrixVector (SquareMatrix.Arithmetic.scale ⟨s, 0⟩
                  (SquareMatrix.add (SquareMatrix.Arithmetic.scale ⟨u1, 0⟩ (mul C path.startX)) path.startY)) v))
              rwa [add_zero] at h)
        exact hShearRayDom path.startX path.startY
          (hMBound piece (List.Mem.head _) piece.start ⟨Basic.le_refl _, piece.ordered.le⟩)
          s u1 u2 hs hu1 hu2 hFloorA hSmall)
  have hAt1 : maslovIndex (path.applySymplectic (SymplecticBlock.lowerShear C hC)) gA gB gAPos gBPos
        (by rw [startX_applyLowerShear]; exact gapA) (by rw [stopX_applyLowerShear]; exact gapB) =
      maslovIndex (fam 1) gA gB gAPos gBPos (by rw [hFamStartX]; exact gapA) (by rw [hFamStopX]; exact gapB) := by
    have hMesh1 : LagrangianPath.SameMesh (path.applySymplectic (SymplecticBlock.lowerShear C hC)) (fam 1) := by
      have hAux : ∀ {ps : List (LagrangianPiece n)} (ch : LagrangianPath ps),
          LagrangianPath.SameMesh (ch.applySymplectic (SymplecticBlock.lowerShear C hC))
            (ch.applySymplectic (shearU 1)) := by
        intro ps ch
        induction ch with
        | single _ => exact .single rfl rfl
        | cons _ _ _ _ _ _ ih => exact .cons rfl rfl ih
      exact hAux path
    have hY1Eq (p : LagrangianPiece n) (t : Rational) :
        (p.applySymplectic (SymplecticBlock.lowerShear C hC)).evalY t = (p.applySymplectic (shearU 1)).evalY t := by
      rw [hShearY, hScale1Eq]
      change Evaluation.evalMatrix ⟨t, 0⟩
        (addPolyMatrix (constMulPolyMatrix C p.xEntries) (constMulPolyMatrix identity p.yEntries)) = _
      rw [eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix, identity_mul]; rfl
    have hX1Eq (p : LagrangianPiece n) (t : Rational) :
        (p.applySymplectic (SymplecticBlock.lowerShear C hC)).evalX t = (p.applySymplectic (shearU 1)).evalX t :=
      (evalX_applyLowerShear C hC p t).trans (hShearX 1 p t).symm
    apply maslovIndex_eq_of_pointwise_eq _ _ hMesh1
    · intro k q1 q2 h1 h2 t
      have hAux : ∀ (ps : List (LagrangianPiece n)) (m : Nat) (r1 r2 : LagrangianPiece n),
          (ps.map (LagrangianPiece.applySymplectic (SymplecticBlock.lowerShear C hC)))[m]? = some r1 →
          (ps.map (LagrangianPiece.applySymplectic (shearU 1)))[m]? = some r2 →
          ∃ orig : LagrangianPiece n, r1 = orig.applySymplectic (SymplecticBlock.lowerShear C hC) ∧
            r2 = orig.applySymplectic (shearU 1) := by
        intro ps; induction ps with
        | nil => intro m _ _ hr1; cases m <;> cases hr1
        | cons p rest ih =>
            intro m r1 r2 hr1 hr2; cases m with
            | zero => cases hr1; cases hr2; exact ⟨p, rfl, rfl⟩
            | succ m' => exact ih m' r1 r2 hr1 hr2
      obtain ⟨orig, rfl, rfl⟩ := hAux (piece :: tail) k q1 q2 h1 h2
      exact ⟨hX1Eq orig t, hY1Eq orig t⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact (startX_applyLowerShear path C hC).trans (hFamStartX 1).symm
      · cases path with | single => exact hY1Eq piece piece.start | cons _ _ _ _ _ => exact hY1Eq piece piece.start
      · exact (stopX_applyLowerShear path C hC).trans (hFamStopX 1).symm
      · unfold LagrangianPath.stopY; rw [path.applySymplectic_lastPiece, path.applySymplectic_lastPiece]
        exact hY1Eq path.lastPiece path.lastPiece.stop
  have hAt0 : maslovIndex (fam 0) gA gB gAPos gBPos (by rw [hFamStartX]; exact gapA) (by rw [hFamStopX]; exact gapB) =
      maslovIndex path gA gB gAPos gBPos gapA gapB := by
    have hMesh0 : LagrangianPath.SameMesh (fam 0) path := by
      have hAux : ∀ {ps : List (LagrangianPiece n)} (ch : LagrangianPath ps),
          LagrangianPath.SameMesh (ch.applySymplectic (shearU 0)) ch := by
        intro ps ch
        induction ch with
        | single _ => exact .single rfl rfl
        | cons _ _ _ _ _ _ ih => exact .cons rfl rfl ih
      exact hAux path
    have hY0Eq (p : LagrangianPiece n) (t : Rational) : (p.applySymplectic (shearU 0)).evalY t = p.evalY t := by
      rw [hShearY]
      apply SquareMatrix.matrix_ext; intro r c
      rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]
      change (0 : Canonical) * mul C (p.evalX t) r c + p.evalY t r c = p.evalY t r c
      rw [zero_mul, zero_add]
    apply maslovIndex_eq_of_pointwise_eq _ _ hMesh0
    · intro k q1 q2 h1 h2 t
      have hAux : ∀ (ps : List (LagrangianPiece n)) (m : Nat) (r1 r2 : LagrangianPiece n),
          (ps.map (LagrangianPiece.applySymplectic (shearU 0)))[m]? = some r1 →
          ps[m]? = some r2 → r1 = r2.applySymplectic (shearU 0) := by
        intro ps; induction ps with
        | nil => intro m _ _ hr1; cases m <;> cases hr1
        | cons p rest ih =>
            intro m r1 r2 hr1 hr2; cases m with
            | zero => cases hr1; cases hr2; rfl
            | succ m' => exact ih m' r1 r2 hr1 hr2
      have rEq := hAux (piece :: tail) k q1 q2 h1 h2
      rw [rEq]; exact ⟨hShearX 0 q2 t, hY0Eq q2 t⟩
    · refine ⟨hFamStartX 0, ?_, hFamStopX 0, ?_⟩
      · cases path with | single => exact hY0Eq piece piece.start | cons _ _ _ _ _ => exact hY0Eq piece piece.start
      · unfold LagrangianPath.stopY; rw [path.applySymplectic_lastPiece]
        exact hY0Eq path.lastPiece path.lastPiece.stop
  exact hAt1.trans (hHom.trans hAt0)

/-- Exact invariance of `maslovIndex` under any lower-triangular symplectic shear `[[I, 0], [C, I]]`
(`C` Hermitian), which preserves `Λ_vert` and fixes `X(t)` pointwise. -/
theorem maslovIndex_lowerShear {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (C : SquareMatrix Canonical n) (hC : IsHermitian C)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) :
    maslovIndex (path.applySymplectic (SymplecticBlock.lowerShear C hC)) gA gB gAPos gBPos
      (by rw [startX_applyLowerShear]; exact gapA)
      (by rw [stopX_applyLowerShear]; exact gapB) =
      maslovIndex path gA gB gAPos gBPos gapA gapB :=
  (lowerShear_invariance path C hC gA gB gAPos gBPos).2 gapA gapB

/-- Any lower symplectic shear preserves the index of a geometrically closed Lagrangian path,
including loops with singular endpoint horizontal blocks. -/
theorem closedMaslovIndex_lowerShear {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (C : SquareMatrix Canonical n) (hC : IsHermitian C)
    (closed : path.FrameClosure) :
    closedMaslovIndex (path.applySymplectic (SymplecticBlock.lowerShear C hC))
        (souriauRay_of_frameClosure (closed.applySymplectic _)) =
      closedMaslovIndex path (souriauRay_of_frameClosure closed) :=
  (lowerShear_invariance path C hC 1 1 (by decide) (by decide)).1 closed

/-- Block-diagonal unitary symplectic transformation `[[U, 0], [0, U]]` for any unitary `U` (`U^* U = I`). -/
@[expose] def unitarySymplecticBlock {n : Nat} (U : SquareMatrix Canonical n)
    (hU : mul (adjoint U) U = identity) : SymplecticBlock n where
  a := U
  b := matrixOfFn fun _ _ => 0
  c := matrixOfFn fun _ _ => 0
  d := U
  ac_iso := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply]
    have hL : sumFin (fun k : Fin n => adjoint U r k * (matrixOfFn fun _ _ => (0 : Canonical)) k c) = 0 :=
      (sumFin_congr (fun k => by rw [matrixOfFn_apply, mul_zero])).trans sumFin_zero
    have hR : sumFin (fun k : Fin n => adjoint (matrixOfFn fun _ _ => (0 : Canonical)) r k * U k c) = 0 :=
      (sumFin_congr (fun k => by rw [adjoint_apply, matrixOfFn_apply, Gaussian.Basic.conj_zero, zero_mul])).trans
        sumFin_zero
    exact hL.trans hR.symm
  bd_iso := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply]
    have hL : sumFin (fun k : Fin n => adjoint (matrixOfFn fun _ _ => (0 : Canonical)) r k * U k c) = 0 :=
      (sumFin_congr (fun k => by rw [adjoint_apply, matrixOfFn_apply, Gaussian.Basic.conj_zero, zero_mul])).trans
        sumFin_zero
    have hR : sumFin (fun k : Fin n => adjoint U r k * (matrixOfFn fun _ _ => (0 : Canonical)) k c) = 0 :=
      (sumFin_congr (fun k => by rw [matrixOfFn_apply, mul_zero])).trans sumFin_zero
    exact hL.trans hR.symm
  ad_sub_cb := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply, hU, SquareMatrix.Multiplication.mul_apply]
    have hZ : sumFin (fun k : Fin n =>
        adjoint (matrixOfFn fun _ _ => (0 : Canonical)) r k * (matrixOfFn fun _ _ => (0 : Canonical)) k c) = 0 :=
      (sumFin_congr (fun k => by rw [matrixOfFn_apply, mul_zero])).trans sumFin_zero
    rw [hZ, mul_zero, add_zero]

/-- Unitary matrix preserves squared Euclidean vector norm: `‖U v‖² = ‖v‖²`. -/
theorem norm_vector_mul_unitary {n : Nat} {U : SquareMatrix Canonical n}
    (hU : mul (adjoint U) U = identity) (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector U v) = Norm.vector v := by
  have hDot (w : Data.Vector Canonical n) :
      Vector.Dot.dot (conjugateVector w) w = ⟨Norm.vector w, 0⟩ := by
    unfold Vector.Dot.dot Norm.vector
    have hTerm (i : Fin n) : conjugateVector w i * w i = ⟨normSq (w i), 0⟩ := by
      unfold conjugateVector; rw [Data.Vector.Basic.vectorOfFn_apply, mul_comm]
      change w i * Canonical.conj (w i) = _
      rw [Gaussian.Basic.Canonical.mul_conj, Gaussian.Norm.Basic.normSq_eq_canonical]
    have hSumC : ∀ {k : Nat} (f : Fin k → Rational),
        sumFin (fun i => (⟨f i, 0⟩ : Canonical)) = ⟨sumFin f, 0⟩ := by
      intro k f
      induction k with
      | zero => rfl
      | succ k' ih =>
          rw [sumFin_succ, sumFin_succ, ih]
          exact Gaussian.Basic.ext rfl (by change (0 : Rational) + 0 = 0; ring1)
    exact (sumFin_congr hTerm).trans (hSumC _)
  have hIdV : matrixVector identity v = v := by
    apply Data.Vector.Basic.vector_ext; intro r
    rw [SquareMatrix.Multiplication.matrixVector_apply]
    have hIf : sumFin (fun k : Fin n => (identity : SquareMatrix Canonical n) r k * v k) =
        sumFin (fun k : Fin n => if k = r then v r else 0) := by
      apply sumFin_congr; intro k
      unfold identity; rw [matrixOfFn_apply]
      by_cases h : k = r
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
    rw [hIf, sumFin_ite_eq]
  have hEq : Vector.Dot.dot (conjugateVector (matrixVector U v)) (matrixVector U v) =
      Vector.Dot.dot (conjugateVector v) v := by
    rw [conjugateVector_matrixVector, dot_vectorMatrix_matrixVector, ← matrixVector_mul, hU, hIdV]
  rw [hDot, hDot] at hEq
  exact congrArg Canonical.re hEq

/-- Applying `unitarySymplecticBlock U hU` maps `X(t) ↦ U X(t)` and `Y(t) ↦ U Y(t)`. -/
theorem eval_applyUnitary {n : Nat} (U : SquareMatrix Canonical n) (hU : mul (adjoint U) U = identity)
    (p : LagrangianPiece n) (t : Rational) :
    (p.applySymplectic (unitarySymplecticBlock U hU)).evalX t = mul U (p.evalX t) ∧
    (p.applySymplectic (unitarySymplecticBlock U hU)).evalY t = mul U (p.evalY t) := by
  have hZeroMul (M : SquareMatrix Canonical n) :
      mul (matrixOfFn fun _ _ => (0 : Canonical)) M = matrixOfFn fun _ _ => 0 := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply]
    exact (sumFin_congr (fun k => by rw [matrixOfFn_apply, zero_mul])).trans sumFin_zero
  constructor
  · change Evaluation.evalMatrix ⟨t, 0⟩
      (addPolyMatrix (constMulPolyMatrix U p.xEntries)
        (constMulPolyMatrix (matrixOfFn fun _ _ => 0) p.yEntries)) = _
    rw [eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix, hZeroMul]
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.add_apply, matrixOfFn_apply, add_zero]; rfl
  · change Evaluation.evalMatrix ⟨t, 0⟩
      (addPolyMatrix (constMulPolyMatrix (matrixOfFn fun _ _ => 0) p.xEntries)
        (constMulPolyMatrix U p.yEntries)) = _
    rw [eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix, hZeroMul]
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.add_apply, matrixOfFn_apply, zero_add]; rfl

/-- Applying `unitarySymplecticBlock U hU` leaves `souriauRay` identically unchanged. -/
theorem souriauRay_mul_unitary {n : Nat} {U : SquareMatrix Canonical n}
    (hU : mul (adjoint U) U = identity) (X Y : SquareMatrix Canonical n) :
    souriauRay (mul U X) (mul U Y) = souriauRay X Y := by
  have hM : minusImag (mul U X) (mul U Y) = mul U (minusImag X Y) := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [minusImag_apply, SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply,
      SquareMatrix.Multiplication.mul_apply, ← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr; intro k; rw [minusImag_apply]; ring1
  have hP : plusImag (mul U X) (mul U Y) = mul U (plusImag X Y) := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [plusImag_apply, SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply,
      SquareMatrix.Multiplication.mul_apply, ← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr; intro k; rw [plusImag_apply]; ring1
  have hDet1 : scalarDeterminant n U * conj (scalarDeterminant n U) = 1 := by
    rw [mul_comm, ← scalarDeterminant_adjoint, ← scalarDeterminant_mul, hU, scalarDeterminant_identity]
  unfold souriauRay
  rw [hM, hP, scalarDeterminant_mul, scalarDeterminant_mul, Gaussian.Basic.conj_mul]
  calc
    (scalarDeterminant n U * scalarDeterminant n (minusImag X Y)) *
        (conj (scalarDeterminant n U) * conj (scalarDeterminant n (plusImag X Y))) =
        (scalarDeterminant n U * conj (scalarDeterminant n U)) *
          (scalarDeterminant n (minusImag X Y) * conj (scalarDeterminant n (plusImag X Y))) := by ring1
    _ = _ := by rw [hDet1, one_mul]

/-- Raw Cauchy index of `pathSouriauChain` on a `cons` step of `applySymplectic`. -/
private theorem pathSouriauChain_applySymplectic_cons_rawIndex {n : Nat} (S : SymplecticBlock n)
    (p next : LagrangianPiece n) {tail : List (LagrangianPiece n)}
    (hB : p.stop = next.start) (hX : p.evalX p.stop = next.evalX next.start)
    (hY : p.evalY p.stop = next.evalY next.start)
    (rest : LagrangianPath (next :: tail)) :
    (pathSouriauChain (LagrangianPath.applySymplectic S (.cons p next hB hX hY rest))).rawIndex =
      (pieceSouriauEdge (p.applySymplectic S)).rawIndex +
        (pathSouriauChain (LagrangianPath.applySymplectic S rest)).rawIndex :=
  pathSouriauChain_cons_rawIndex _ _ _ _ _ _

/-- Exact invariance of `maslovIndex` under block-diagonal unitary symplectic congruence `[[U, 0], [0, U]]`. -/
theorem maslovIndex_unitary_congruence {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (U : SquareMatrix Canonical n) (hU : mul (adjoint U) U = identity)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) :
    maslovIndex (path.applySymplectic (unitarySymplecticBlock U hU)) gA gB gAPos gBPos
      (fun v => by
        have hS : (path.applySymplectic (unitarySymplecticBlock U hU)).startX = mul U path.startX := by
          cases path with
          | single => exact (eval_applyUnitary U hU piece piece.start).1
          | cons _ _ _ _ _ => exact (eval_applyUnitary U hU piece piece.start).1
        rw [hS, matrixVector_mul, norm_vector_mul_unitary hU]; exact gapA v)
      (fun v => by
        have hE : (path.applySymplectic (unitarySymplecticBlock U hU)).stopX = mul U path.stopX := by
          unfold LagrangianPath.stopX; rw [path.applySymplectic_lastPiece]
          exact (eval_applyUnitary U hU path.lastPiece path.lastPiece.stop).1
        rw [hE, matrixVector_mul, norm_vector_mul_unitary hU]; exact gapB v) =
      maslovIndex path gA gB gAPos gBPos gapA gapB := by
  let S := unitarySymplecticBlock U hU
  rw [maslovIndex_eq_winding, maslovIndex_eq_winding]
  apply ClosedLoop.winding_eq_of_rawWinding_eq
  rw [maslovLoop_rawWinding, maslovLoop_rawWinding]
  let rec hPathRaw : {p0 : LagrangianPiece n} → {t0 : List (LagrangianPiece n)} →
      (ch : LagrangianPath (p0 :: t0)) →
      (pathSouriauChain (ch.applySymplectic S)).rawIndex = (pathSouriauChain ch).rawIndex
    | p, [], .single _ => by
        change (pathSouriauChain (.single (p.applySymplectic S))).rawIndex = _
        rw [pathSouriauChain_single_rawIndex, pathSouriauChain_single_rawIndex]
        exact rawIndex_eq_of_evalAt_eq _ _
          ((pieceSouriauEdge_lower (p.applySymplectic S)).trans (pieceSouriauEdge_lower p).symm)
          ((pieceSouriauEdge_upper (p.applySymplectic S)).trans (pieceSouriauEdge_upper p).symm)
          ((pieceSouriauEdge_forward (p.applySymplectic S)).trans (pieceSouriauEdge_forward p).symm)
          (fun t => by
            rw [pieceSouriauEdge_evalAt, pieceSouriauEdge_evalAt,
              (eval_applyUnitary U hU p t).1, (eval_applyUnitary U hU p t).2, souriauRay_mul_unitary hU])
    | p, _ :: _, .cons _ _ _ _ _ rest => by
        rw [pathSouriauChain_applySymplectic_cons_rawIndex, pathSouriauChain_cons_rawIndex, hPathRaw rest]
        congr 1
        exact rawIndex_eq_of_evalAt_eq _ _
          ((pieceSouriauEdge_lower (p.applySymplectic S)).trans (pieceSouriauEdge_lower p).symm)
          ((pieceSouriauEdge_upper (p.applySymplectic S)).trans (pieceSouriauEdge_upper p).symm)
          ((pieceSouriauEdge_forward (p.applySymplectic S)).trans (pieceSouriauEdge_forward p).symm)
          (fun t => by
            rw [pieceSouriauEdge_evalAt, pieceSouriauEdge_evalAt,
              (eval_applyUnitary U hU p t).1, (eval_applyUnitary U hU p t).2, souriauRay_mul_unitary hU])
  have hStartXY : (path.applySymplectic S).startX = mul U path.startX ∧
      (path.applySymplectic S).startY = mul U path.startY := by
    cases path with
    | single => exact eval_applyUnitary U hU piece piece.start
    | cons _ _ _ _ _ => exact eval_applyUnitary U hU piece piece.start
  have hStopXY : (path.applySymplectic S).stopX = mul U path.stopX ∧
      (path.applySymplectic S).stopY = mul U path.stopY := by
    unfold LagrangianPath.stopX LagrangianPath.stopY
    rw [path.applySymplectic_lastPiece]
    exact eval_applyUnitary U hU path.lastPiece path.lastPiece.stop
  have hCapEq (X Y : SquareMatrix Canonical n) (hIso : IsIsotropic X Y)
      (hIsoU : IsIsotropic (mul U X) (mul U Y)) (g : Rational) (gPos : 0 < g)
      (gap : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector X v))
      (gapU : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector (mul U X) v)) (fwd : Bool) :
      (capSouriauEdge (mul U X) (mul U Y) hIsoU g gPos gapU fwd).rawIndex =
        (capSouriauEdge X Y hIso g gPos gap fwd).rawIndex :=
    rawIndex_eq_of_evalAt_eq _ _
      ((capSouriauEdge_lower _ _ _ _ _ _ _).trans (capSouriauEdge_lower _ _ _ _ _ _ _).symm)
      ((capSouriauEdge_upper _ _ _ _ _ _ _).trans (capSouriauEdge_upper _ _ _ _ _ _ _).symm)
      ((capSouriauEdge_forward _ _ _ _ _ _ _).trans (capSouriauEdge_forward _ _ _ _ _ _ _).symm)
      (fun s => by
        rw [capSouriauEdge_evalAt, capSouriauEdge_evalAt]
        have hSc : SquareMatrix.Arithmetic.scale ⟨s, 0⟩ (mul U Y) = mul U (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y) := by
          apply SquareMatrix.matrix_ext; intro r c
          rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Multiplication.mul_apply,
            SquareMatrix.Multiplication.mul_apply, ← sumFin_mul_left]
          apply sumFin_congr; intro k; rw [SquareMatrix.Arithmetic.scale_apply]; ring1
        rw [hSc, souriauRay_mul_unitary hU])
  have hClose (gapBU : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (path.applySymplectic S).stopX v)) :
      (capSouriauEdge (path.applySymplectic S).stopX (path.applySymplectic S).stopY
        (stop_isotropic (path.applySymplectic S)) gB gBPos gapBU false).rawIndex =
      (capSouriauEdge path.stopX path.stopY (stop_isotropic path) gB gBPos gapB false).rawIndex := by
    have hE := capSouriauEdge_rawIndex_eq hStopXY.1 hStopXY.2 (stop_isotropic (path.applySymplectic S))
      (by rw [← hStopXY.1, ← hStopXY.2]; exact stop_isotropic (path.applySymplectic S))
      gB gB gBPos gBPos gapBU (fun v => by rw [matrixVector_mul, norm_vector_mul_unitary hU]; exact gapB v) false
    exact hE.trans (hCapEq path.stopX path.stopY (stop_isotropic path) _ gB gBPos gapB _ false)
  have hOpen (gapAU : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (path.applySymplectic S).startX v)) :
      (capSouriauEdge (path.applySymplectic S).startX (path.applySymplectic S).startY
        (start_isotropic (path.applySymplectic S)) gA gAPos gapAU true).rawIndex =
      (capSouriauEdge path.startX path.startY (start_isotropic path) gA gAPos gapA true).rawIndex := by
    have hE := capSouriauEdge_rawIndex_eq hStartXY.1 hStartXY.2 (start_isotropic (path.applySymplectic S))
      (by rw [← hStartXY.1, ← hStartXY.2]; exact start_isotropic (path.applySymplectic S))
      gA gA gAPos gAPos gapAU (fun v => by rw [matrixVector_mul, norm_vector_mul_unitary hU]; exact gapA v) true
    exact hE.trans (hCapEq path.startX path.startY (start_isotropic path) _ gA gAPos gapA _ true)
  rw [hPathRaw path, hClose _, hOpen _]

/-- Exact invariance of `maslovIndex` under any `Λ_vert`-preserving symplectic congruence
composed of a unitary block rotation `[[U, 0], [0, U]]` followed by a lower shear `[[I, 0], [C, I]]`. -/
theorem maslovIndex_symplectic_congruence {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (path : LagrangianPath (piece :: tail))
    (U : SquareMatrix Canonical n) (hU : mul (adjoint U) U = identity)
    (C : SquareMatrix Canonical n) (hC : IsHermitian C)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector path.startX v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector path.stopX v)) :
    maslovIndex
      ((path.applySymplectic (unitarySymplecticBlock U hU)).applySymplectic (SymplecticBlock.lowerShear C hC))
      gA gB gAPos gBPos
      (by
        rw [startX_applyLowerShear]
        intro v
        have hS : (path.applySymplectic (unitarySymplecticBlock U hU)).startX = mul U path.startX := by
          cases path with
          | single => exact (eval_applyUnitary U hU piece piece.start).1
          | cons _ _ _ _ _ => exact (eval_applyUnitary U hU piece piece.start).1
        rw [hS, matrixVector_mul, norm_vector_mul_unitary hU]; exact gapA v)
      (by
        rw [stopX_applyLowerShear]
        intro v
        have hE : (path.applySymplectic (unitarySymplecticBlock U hU)).stopX = mul U path.stopX := by
          unfold LagrangianPath.stopX; rw [path.applySymplectic_lastPiece]
          exact (eval_applyUnitary U hU path.lastPiece path.lastPiece.stop).1
        rw [hE, matrixVector_mul, norm_vector_mul_unitary hU]; exact gapB v) =
      maslovIndex path gA gB gAPos gBPos gapA gapB :=
  (maslovIndex_lowerShear (path.applySymplectic (unitarySymplecticBlock U hU)) C hC gA gB gAPos gBPos _ _).trans
    (maslovIndex_unitary_congruence path U hU gA gB gAPos gBPos gapA gapB)

end Purelib.LinearAlgebra.SpectralFlow.Maslov
