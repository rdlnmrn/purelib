module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.Projection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Diagonal
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Simple-eigenvalue eigenvector extraction, phase alignment, and interval enclosures

For a simple eigenvalue (`m_Σ = 1`), extracts an exact eigenvector with zero
residual from any `ClusterProjection` (proving `A v = λ v` with `λ ∈ (lo, hi)`
from `posInertia(P) = 1`), provides an executable Rayleigh-quotient extractor
from arbitrary approximate spectral projections, implements overlap-based phase
alignment preserving residual bounds, and packages uniform interval enclosures
of `HalfLineProjection` along gap-cleared polynomial matrix pieces.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular NormalForm)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Multiplication
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece CoefficientHermitian)
open Purelib.LinearAlgebra.SpectralFlow.Algebra

/-! ## 1. Simple eigenpair certificate and Rayleigh quotient -/

set_option genInjectivity false in
/-- A certified eigenpair approximation `(v, λ)` for a simple eigenvalue inside `cand`,
retaining the nonzero vector `v`, its exact squared norm `‖v‖²`, its Rayleigh quotient `λ`,
and an explicit rational upper bound on the relative residual `‖(A - λ I) v‖² ≤ residualBound * ‖v‖²`. -/
structure SimpleEigenpair {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (cand : EigenvalueCandidate) : Type where
  /-- Nonzero eigenvector (or approximate eigenvector). -/
  vector : Data.Vector Canonical n
  /-- Exact squared Euclidean norm `Norm.vector vector`. -/
  normSq : Rational
  /-- Positivity of the squared norm. -/
  normSq_pos : 0 < normSq
  /-- Readback identity linking `normSq` to `Norm.vector vector`. -/
  normSq_eq : Norm.vector vector = normSq
  /-- Exact Rayleigh quotient `(v^* A v).re / ‖v‖²`. -/
  rayleigh : Rational
  /-- Readback identity for the Rayleigh quotient. -/
  rayleigh_eq : rayleigh = (quadraticForm A vector).re / normSq
  /-- Nonnegative rational bound on the relative squared residual. -/
  residualBound : Rational
  /-- Nonnegativity of `residualBound`. -/
  residualBound_nonneg : 0 ≤ residualBound
  /-- Certified residual inequality `‖(A - λ I) v‖² ≤ residualBound * ‖v‖²`. -/
  residual_le : Norm.vector (matrixVector (shiftHermitian A rayleigh) vector) ≤ residualBound * normSq

constructive_injectivity SimpleEigenpair

/-- The Hermitian quadratic form of any vector has zero imaginary part. -/
theorem quadraticForm_hermitian_im_zero {n : Nat} {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) (v : Data.Vector Canonical n) :
    (quadraticForm A v).im = 0 := by
  have hConj : conj (quadraticForm A v) = quadraticForm A v := by
    unfold quadraticForm Vector.Dot.dot
    rw [Purelib.Algebra.FiniteSum.Gaussian.conj_sumFin]
    have hL : sumFin (fun i : Fin n => conj (conjugateVector v i * matrixVector A v i)) =
        sumFin (fun i : Fin n => sumFin fun j : Fin n => v i * conj (A i j) * conj (v j)) := by
      apply sumFin_congr
      intro i
      rw [Gaussian.Basic.conj_mul, conjugateVector_apply, Gaussian.Basic.conj_conj,
        matrixVector_apply, Purelib.Algebra.FiniteSum.Gaussian.conj_sumFin, ← sumFin_mul_left]
      apply sumFin_congr
      intro j
      rw [Gaussian.Basic.conj_mul]
      ring1
    have hR : sumFin (fun j : Fin n => conjugateVector v j * matrixVector A v j) =
        sumFin (fun j : Fin n => sumFin fun i : Fin n => conj (v j) * A j i * v i) := by
      apply sumFin_congr
      intro j
      rw [conjugateVector_apply, matrixVector_apply, ← sumFin_mul_left]
      apply sumFin_congr
      intro i
      ring1
    rw [hL, hR, sumFin_swap]
    apply sumFin_congr
    intro j
    apply sumFin_congr
    intro i
    rw [hA j i]
    ring1
  have hIm : -(quadraticForm A v).im = (quadraticForm A v).im := congrArg Canonical.im hConj
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide +kernel)
  calc
    (quadraticForm A v).im * 2 = (quadraticForm A v).im + (quadraticForm A v).im := by ring1
    _ = -(quadraticForm A v).im + (quadraticForm A v).im := by rw [hIm]
    _ = 0 * 2 := by ring1

/-- Self inner product `dot (conjugateVector v) v` equals `⟨Norm.vector v, 0⟩`. -/
theorem dot_conjugateVector_self {n : Nat} (v : Data.Vector Canonical n) :
    Vector.Dot.dot (conjugateVector v) v = ⟨Norm.vector v, 0⟩ := by
  unfold Vector.Dot.dot Norm.vector
  apply Gaussian.Basic.ext
  · rw [sumFin_re]
    apply sumFin_congr
    intro i
    rw [conjugateVector_apply, Gaussian.Basic.mul_re, Gaussian.Norm.Basic.normSq]
    change (v i).re * (v i).re - (-(v i).im) * (v i).im = (v i).re ^ 2 + (v i).im ^ 2
    ring1
  · have hIm : ∀ {m : Nat} (f : Fin m → Canonical), (sumFin f).im = sumFin fun i => (f i).im := by
      intro m f
      induction m with
      | zero => rfl
      | succ k ih => rw [sumFin_succ, sumFin_succ, Gaussian.Basic.add_im, ih]
    rw [hIm]
    exact (sumFin_congr fun i => by
      rw [conjugateVector_apply, Gaussian.Basic.mul_im]
      change (v i).re * (v i).im + (-(v i).im) * (v i).re = 0
      ring1).trans sumFin_zero

/-- Scan columns `0 .. m - 1` of a matrix for a column with strictly positive squared norm. -/
@[expose] def scanNonzeroCol {n : Nat} (M : SquareMatrix Canonical n) :
    (m : Nat) → m ≤ n →
    Option { j : Fin n // 0 < Norm.vector (matrixCol M j) }
  | 0, _ => none
  | k + 1, hk =>
      let j : Fin n := ⟨k, hk⟩
      if hPos : 0 < Norm.vector (matrixCol M j) then
        some ⟨j, hPos⟩
      else
        scanNonzeroCol M k (Nat.le_of_succ_le hk)

/-- If `scanNonzeroCol M m hm = none`, then every column `j < m` has zero squared norm. -/
private theorem scanNonzeroCol_none {n : Nat} (M : SquareMatrix Canonical n) :
    ∀ (m : Nat) (hm : m ≤ n), scanNonzeroCol M m hm = none →
      ∀ j : Fin n, j.val < m → Norm.vector (matrixCol M j) = 0
  | 0, _, _, _, hj => (Nat.not_lt_zero _ hj).elim
  | k + 1, hk, hNone, j, hj => by
      let jk : Fin n := ⟨k, hk⟩
      by_cases hPos : 0 < Norm.vector (matrixCol M jk)
      · change (if h : 0 < Norm.vector (matrixCol M jk) then
            some (⟨jk, h⟩ : { j : Fin n // 0 < Norm.vector (matrixCol M j) })
          else scanNonzeroCol M k (Nat.le_of_succ_le hk)) = none at hNone
        rw [dite_eq_left hPos] at hNone
        cases hNone
      · change (if h : 0 < Norm.vector (matrixCol M jk) then
            some (⟨jk, h⟩ : { j : Fin n // 0 < Norm.vector (matrixCol M j) })
          else scanNonzeroCol M k (Nat.le_of_succ_le hk)) = none at hNone
        rw [dite_eq_right hPos] at hNone
        by_cases hEq : j.val = k
        · have hFin : j = jk := Fin.ext hEq
          rw [hFin]
          exact Basic.le_antisymm _ _ (le_of_not_gt_direct hPos) (Norm.vector_nonnegative _)
        · exact scanNonzeroCol_none M k (Nat.le_of_succ_le hk) hNone j (by omega0)

/-- Any Hermitian matrix with positive inertia `≥ 1` has an explicit column of strictly positive norm. -/
@[expose] def findNonzeroColOfPosInertia {n : Nat} (P : SquareMatrix Canonical n) (hP : IsHermitian P)
    (hPos : 0 < (Diagonalization.build P hP).signCounts.positive) :
    { j : Fin n // 0 < Norm.vector (matrixCol P j) } :=
  match hScan : scanNonzeroCol P n (Nat.le_refl n) with
  | some found => found
  | none =>
      False.elim (by
        have hNorm0 : Norm.matrix P = 0 := by
          rw [norm_matrix_eq_sum_col_norm]
          exact (sumFin_congr fun j => scanNonzeroCol_none P n (Nat.le_refl n) hScan j j.isLt).trans sumFin_zero
        have hPZero : P = zeroMatrix n := matrix_eq_zero_of_norm_eq_zero P hNorm0
        have hDiag0 : IsDiagonal (zeroMatrix n) := fun r c _ => by
          unfold zeroMatrix; rw [matrixOfFn_apply]
        have hReal0 : ∀ i : Fin n, (zeroMatrix n i i).im = 0 := fun i => by
          unfold zeroMatrix; rw [matrixOfFn_apply]; rfl
        have hHerm0 : IsHermitian (zeroMatrix n) := fun _ _ => by
          unfold zeroMatrix; rw [matrixOfFn_apply, matrixOfFn_apply]; rfl
        let d0 := Diagonalization.build (zeroMatrix n) hHerm0
        have hLe := SignCounts.positive_congruence_le d0.diagonal (zeroMatrix n) d0.basis
          d0.diagonal_valid hDiag0 (d0.diagonal_entry_im_zero hHerm0) hReal0 d0.congruence
        have hFam0 : (SignCounts.ofFamily fun i : Fin n => (zeroMatrix n i i).re).positive = 0 := by
          have hAux : ∀ {m : Nat} (f : Fin m → Rational), (∀ i, f i = 0) →
              (SignCounts.ofFamily f).positive = 0 := by
            intro m f hf
            induction m with
            | zero => rfl
            | succ k ih =>
                change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).positive = 0
                rw [hf 0, ite_eq_right (by decide : ¬ (0 : Rational) < 0),
                  ite_eq_right (by decide : ¬ (0 : Rational) < 0)]
                exact ih (fun l => f l.succ) (fun l => hf l.succ)
          exact hAux _ fun i => by unfold zeroMatrix; rw [matrixOfFn_apply]; rfl
        rw [hFam0] at hLe
        have hD0Zero : d0.signCounts.positive = 0 := Nat.eq_zero_of_le_zero hLe
        have hEqCnt := congrArg SignCounts.positive (Crossings.signCounts_eq_of_matrix_eq hPZero hP hHerm0)
        rw [hEqCnt, hD0Zero] at hPos
        exact Nat.lt_irrefl 0 hPos)

/-- Two orthogonal nonzero vectors in the range of a Hermitian projection `P` force `posInertia(P) ≥ 2`. -/
private theorem rank_ge_two_of_orth_range {n : Nat} {P : SquareMatrix Canonical n}
    (hP : IsHermitian P) (hIdem : mul P P = P)
    (v w : Data.Vector Canonical n)
    (hvRange : matrixVector P v = v) (hwRange : matrixVector P w = w)
    (hvPos : 0 < Norm.vector v) (hwPos : 0 < Norm.vector w)
    (hOrth : Vector.Dot.dot (conjugateVector v) w = 0) :
    2 ≤ (Diagonalization.build P hP).signCounts.positive := by
  let dP := Diagonalization.build P hP
  by_cases hGe : 2 ≤ dP.signCounts.positive
  · exact hGe
  · have hWide : dP.signCounts.positive < 2 := Nat.lt_of_not_ge hGe
    let fP : Fin n → Rational := fun i => (dP.diagonal i i).re
    let projP := SignCounts.positiveProjection fP
    let spanMat : Rectangular Canonical n 2 :=
      Rectangular.ofFn fun r c => if c.val = 0 then v r else w r
    let composite := Rectangular.mul projP (Rectangular.mul dP.basisInverse.inverse spanMat)
    let coords := NormalForm.computeWideKernel composite hWide
    have coordsNz : coords ≠ Vector.Basic.vectorOfFn (fun _ => 0) :=
      NormalForm.computeWideKernel_ne_zero composite hWide (by decide +kernel)
    let a : Canonical := coords ⟨0, by decide⟩
    let b : Canonical := coords ⟨1, by decide⟩
    let z : Data.Vector Canonical n := Rectangular.apply spanMat coords
    have hzExpr : ∀ i : Fin n, z i = a * v i + b * w i := by
      intro i
      dsimp only [z, a, b]
      rw [Rectangular.apply_at]
      rw [sumFin_succ, sumFin_succ]
      have hZ0 : sumFin (fun j : Fin 0 => spanMat i j.succ.succ * coords j.succ.succ) = 0 := rfl
      rw [hZ0, add_zero]
      dsimp only [spanMat]
      rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      change (if (0 : Nat) = 0 then v i else w i) * coords ⟨0, _⟩ +
          (if (1 : Nat) = 0 then v i else w i) * coords ⟨1, _⟩ = _
      rw [ite_eq_left rfl, ite_eq_right (by decide : (1 : Nat) ≠ 0)]
      ring1
    have hPz : matrixVector P z = z := by
      apply Vector.Basic.vector_ext
      intro i
      rw [matrixVector_apply, hzExpr i]
      have hSplit : sumFin (fun j => P i j * z j) =
          a * sumFin (fun j => P i j * v j) + b * sumFin (fun j => P i j * w j) := by
        rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
        exact sumFin_congr fun j => by rw [hzExpr j]; ring1
      rw [hSplit, ← matrixVector_apply, ← matrixVector_apply, hvRange, hwRange]
    have hOrthRev : Vector.Dot.dot (conjugateVector w) v = 0 := by
      have hConj := congrArg conj hOrth
      unfold Vector.Dot.dot at hConj ⊢
      rw [Purelib.Algebra.FiniteSum.Gaussian.conj_sumFin] at hConj
      have hEq : sumFin (fun i : Fin n => conj (conjugateVector v i * w i)) =
          sumFin (fun i : Fin n => conjugateVector w i * v i) := by
        apply sumFin_congr
        intro i
        rw [Gaussian.Basic.conj_mul, conjugateVector_apply, conjugateVector_apply,
          Gaussian.Basic.conj_conj, _root_.mul_comm]
      rw [hEq] at hConj
      exact hConj
    have hNormZ : Norm.vector z =
        Gaussian.Norm.Basic.normSq a * Norm.vector v + Gaussian.Norm.Basic.normSq b * Norm.vector w := by
      have hDotZ : Vector.Dot.dot (conjugateVector z) z =
          (conj a * a) * Vector.Dot.dot (conjugateVector v) v +
          (conj a * b) * Vector.Dot.dot (conjugateVector v) w +
          (conj b * a) * Vector.Dot.dot (conjugateVector w) v +
          (conj b * b) * Vector.Dot.dot (conjugateVector w) w := by
        unfold Vector.Dot.dot
        rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left,
          ← sumFin_add, ← sumFin_add, ← sumFin_add]
        apply sumFin_congr
        intro i
        rw [conjugateVector_apply, conjugateVector_apply, conjugateVector_apply, hzExpr i,
          Gaussian.Basic.conj_add, Gaussian.Basic.conj_mul, Gaussian.Basic.conj_mul]
        ring1
      rw [hOrth, hOrthRev, dot_conjugateVector_self, dot_conjugateVector_self,
        dot_conjugateVector_self] at hDotZ
      have hRe := congrArg Canonical.re hDotZ
      have hConjSelf (x : Canonical) : (conj x * x) = ⟨Gaussian.Norm.Basic.normSq x, 0⟩ := by
        apply Gaussian.Basic.ext
        · rw [Gaussian.Basic.mul_re, Gaussian.Norm.Basic.normSq]
          change x.re * x.re - (-x.im) * x.im = x.re ^ 2 + x.im ^ 2; ring1
        · rw [Gaussian.Basic.mul_im]
          change x.re * x.im + (-x.im) * x.re = 0; ring1
      rw [hConjSelf a, hConjSelf b] at hRe
      change Norm.vector z =
        ((⟨Gaussian.Norm.Basic.normSq a, 0⟩ : Canonical) * ⟨Norm.vector v, 0⟩ +
         (conj a * b) * 0 + (conj b * a) * 0 +
         (⟨Gaussian.Norm.Basic.normSq b, 0⟩ : Canonical) * ⟨Norm.vector w, 0⟩).re at hRe
      have hSimp : ((⟨Gaussian.Norm.Basic.normSq a, 0⟩ : Canonical) * ⟨Norm.vector v, 0⟩ +
         (conj a * b) * 0 + (conj b * a) * 0 +
         (⟨Gaussian.Norm.Basic.normSq b, 0⟩ : Canonical) * ⟨Norm.vector w, 0⟩).re =
        Gaussian.Norm.Basic.normSq a * Norm.vector v + Gaussian.Norm.Basic.normSq b * Norm.vector w := by
        rw [Gaussian.Basic.add_re, Gaussian.Basic.add_re, Gaussian.Basic.add_re,
          Gaussian.Basic.mul_re, Gaussian.Basic.mul_re, Gaussian.Basic.mul_re, Gaussian.Basic.mul_re]
        change Gaussian.Norm.Basic.normSq a * Norm.vector v - 0 * 0 +
            ((conj a * b).re * 0 - (conj a * b).im * 0) +
            ((conj b * a).re * 0 - (conj b * a).im * 0) +
            (Gaussian.Norm.Basic.normSq b * Norm.vector w - 0 * 0) = _
        ring1
      exact hRe.trans hSimp
    have hNormZPos : 0 < Norm.vector z := by
      rw [hNormZ]
      by_cases ha0 : a = 0
      · by_cases hb0 : b = 0
        · exfalso
          apply coordsNz
          apply Vector.Basic.vector_ext
          intro idx
          rw [Vector.Basic.vectorOfFn_apply]
          rcases idx with ⟨iv, hiv⟩
          cases iv with
          | zero => exact ha0
          | succ k =>
              have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hiv))
              subst hk0
              exact hb0
        · have hbPos : 0 < Gaussian.Norm.Basic.normSq b := by
            by_cases hEq : Gaussian.Norm.Basic.normSq b = 0
            · exact (hb0 (gaussian_eq_zero_of_normSq_eq_zero hEq)).elim
            · exact ⟨Gaussian.Norm.Basic.normSq_nonneg b,
                fun hGe => hEq (Basic.le_antisymm _ _ hGe (Gaussian.Norm.Basic.normSq_nonneg b))⟩
          have hTermB : 0 < Gaussian.Norm.Basic.normSq b * Norm.vector w := mul_pos_direct hbPos hwPos
          have hTermA : 0 ≤ Gaussian.Norm.Basic.normSq a * Norm.vector v :=
            mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg a) hvPos.le
          have h := add_pos_of_pos_of_nonneg_direct hTermB hTermA
          have hComm : Gaussian.Norm.Basic.normSq b * Norm.vector w + Gaussian.Norm.Basic.normSq a * Norm.vector v =
              Gaussian.Norm.Basic.normSq a * Norm.vector v + Gaussian.Norm.Basic.normSq b * Norm.vector w := by ring1
          rw [hComm] at h
          exact h
      · have haPos : 0 < Gaussian.Norm.Basic.normSq a := by
          by_cases hEq : Gaussian.Norm.Basic.normSq a = 0
          · exact (ha0 (gaussian_eq_zero_of_normSq_eq_zero hEq)).elim
          · exact ⟨Gaussian.Norm.Basic.normSq_nonneg a,
              fun hGe => hEq (Basic.le_antisymm _ _ hGe (Gaussian.Norm.Basic.normSq_nonneg a))⟩
        exact add_pos_of_pos_of_nonneg_direct (mul_pos_direct haPos hvPos)
          (mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg b) hwPos.le)
    have hKer := NormalForm.matrix_computeWideKernel composite hWide
    change Rectangular.apply
      (Rectangular.mul projP (Rectangular.mul dP.basisInverse.inverse spanMat)) coords = _ at hKer
    rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular] at hKer
    have hNonpos : (quadraticForm P z).re ≤ 0 := by
      have hEq : quadraticForm P z = quadraticForm dP.diagonal (matrixVector dP.basisInverse.inverse z) := by
        conv_lhs => rw [← dP.inverse_congruence]
        exact quadraticForm_congruence dP.diagonal dP.basisInverse.inverse z
      rw [hEq]
      exact quadraticForm_diagonal_nonpos_support dP.diagonal_valid (dP.diagonal_entry_im_zero hP) _
        (SignCounts.positiveProjection_kernel_support fP _ hKer)
    rw [quadraticForm_projection_re hP hIdem, hPz] at hNonpos
    exact (not_lt_of_ge hNonpos hNormZPos).elim

/-- Extract an EXACT simple eigenpair (`residualBound = 0`, `A v = λ v`, `λ ∈ (lo, hi)`)
from any rank-1 `ClusterProjection A hA cand`. -/
@[expose] def extractExactSimpleEigenpair {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} {cand : EigenvalueCandidate}
    (C : ClusterProjection A hA cand) (hSimple : cand.multiplicity = 1) :
    SimpleEigenpair A hA cand :=
  have hRank1 : (Diagonalization.build C.proj C.hermitian).signCounts.positive = 1 :=
    C.rank_eq_multiplicity.trans hSimple
  let found := findNonzeroColOfPosInertia C.proj C.hermitian (by omega0)
  let v := matrixCol C.proj found.val
  let nSq := Norm.vector v
  let lam := (quadraticForm A v).re / nSq
  have hPv : matrixVector C.proj v = v := by
    dsimp only [v]
    rw [← matrixCol_mul, C.idempotent]
  have hResZero : Norm.vector (matrixVector (shiftHermitian A lam) v) = 0 := by
    let w := matrixVector (shiftHermitian A lam) v
    have hPw : matrixVector C.proj w = w := by
      dsimp only [w]
      rw [← matrixVector_mul, ← shiftHermitian_commutes lam C.commutes, matrixVector_mul, hPv]
    have hOrth : Vector.Dot.dot (conjugateVector v) w = 0 := by
      dsimp only [w]
      change quadraticForm (shiftHermitian A lam) v = 0
      unfold shiftHermitian
      rw [quadraticForm_add, quadraticForm_neg]
      have hQuadScale : quadraticForm (scaleIdentity (n := n) ⟨lam, 0⟩) v = ⟨lam * nSq, 0⟩ := by
        apply Gaussian.Basic.ext
        · exact quadraticForm_scaleIdentity_re lam v
        · exact quadraticForm_hermitian_im_zero (Diagonalization.realScalarIdentity_hermitian lam) v
      have hMulCancel : lam * nSq = (quadraticForm A v).re :=
        Rat.Fraction.Field.div_mul_cancel_of_ne (quadraticForm A v).re nSq (ne_of_gt found.property)
      rw [hQuadScale, hMulCancel]
      apply Gaussian.Basic.ext
      · rw [Gaussian.Basic.add_re, Gaussian.Basic.neg_re]
        change (quadraticForm A v).re + -(quadraticForm A v).re = 0
        ring1
      · rw [Gaussian.Basic.add_im, Gaussian.Basic.neg_im, quadraticForm_hermitian_im_zero hA v]
        change (0 : Rational) + -(0 : Rational) = 0; ring1
    by_cases hW0 : Norm.vector w = 0
    · exact hW0
    · exfalso
      have hwPos : 0 < Norm.vector w :=
        ⟨Norm.vector_nonnegative w,
          fun hGe => hW0 (Basic.le_antisymm _ _ hGe (Norm.vector_nonnegative w))⟩
      have hGe2 := rank_ge_two_of_orth_range C.hermitian C.idempotent v w hPv hPw found.property hwPos hOrth
      omega0
  { vector := v
    normSq := nSq
    normSq_pos := found.property
    normSq_eq := rfl
    rayleigh := lam
    rayleigh_eq := rfl
    residualBound := 0
    residualBound_nonneg := _root_.le_refl 0
    residual_le := by rw [hResZero, zero_mul] }

/-- Gap-tight enclosure for an exact simple eigenpair extracted from `ClusterProjection`:
`cand.lower + C.lowerProj.gap ≤ pair.rayleigh ≤ cand.upper - C.upperProj.gap`. -/
theorem extractExactSimpleEigenpair_between_gap {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} {cand : EigenvalueCandidate}
    (C : ClusterProjection A hA cand) (hSimple : cand.multiplicity = 1) :
    cand.lower + C.lowerProj.gap ≤ (extractExactSimpleEigenpair C hSimple).rayleigh ∧
      (extractExactSimpleEigenpair C hSimple).rayleigh ≤ cand.upper - C.upperProj.gap := by
  let pair := extractExactSimpleEigenpair C hSimple
  let v := pair.vector
  have hPv : matrixVector C.proj v = v := by
    change matrixVector C.proj (matrixCol C.proj _) = matrixCol C.proj _
    rw [← matrixCol_mul, C.idempotent]
  have hOrd := halfLineProjection_order_mul C.witness.ordered.le C.lowerProj C.upperProj
  have hUppV : matrixVector C.upperProj.proj v = v := by
    have hMul : mul C.upperProj.proj C.proj = C.proj := by
      unfold ClusterProjection.proj
      rw [SquareMatrix.Arithmetic.mul_add, mat_mul_neg, C.upperProj.idempotent, hOrd.1]
    rw [← hPv, ← matrixVector_mul, hMul]
  have hComplLowV : matrixVector (complProj C.lowerProj.proj) v = v := by
    have hMul : mul (complProj C.lowerProj.proj) C.proj = C.proj := by
      unfold complProj ClusterProjection.proj
      rw [SquareMatrix.Arithmetic.add_mul, mat_neg_mul, mul_id_left,
        SquareMatrix.Arithmetic.mul_add, mat_mul_neg, hOrd.2, C.lowerProj.idempotent]
      apply SquareMatrix.matrix_ext
      intro r c
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]
      ring1
    rw [← hPv, ← matrixVector_mul, hMul]
  have hPosLow := C.lowerProj.pos_on_compl v
  rw [hComplLowV] at hPosLow
  have hNegUpp := C.upperProj.neg_on_range v
  rw [hUppV] at hNegUpp
  have hQuadShift (μ : Rational) :
      (quadraticForm (shiftHermitian A μ) v).re = (quadraticForm A v).re - μ * Norm.vector v := by
    unfold shiftHermitian
    rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
      quadraticForm_scaleIdentity_re]
    ring1
  rw [hQuadShift cand.lower] at hPosLow
  rw [hQuadShift cand.upper] at hNegUpp
  have hNPos : 0 < Norm.vector v := pair.normSq_eq.symm ▸ pair.normSq_pos
  have hRayEq : pair.rayleigh = (quadraticForm A v).re / Norm.vector v := by
    rw [pair.rayleigh_eq, pair.normSq_eq]
  rw [hRayEq]
  constructor
  · apply (le_div_iff_pos hNPos).mpr
    have hAdd := add_le_add_right_direct hPosLow (cand.lower * Norm.vector v)
    have hL : C.lowerProj.gap * Norm.vector v + cand.lower * Norm.vector v =
        (cand.lower + C.lowerProj.gap) * Norm.vector v := by ring1
    have hR : (quadraticForm A v).re - cand.lower * Norm.vector v + cand.lower * Norm.vector v =
        (quadraticForm A v).re := by ring1
    rw [hL, hR] at hAdd
    exact hAdd
  · apply (div_le_iff_pos hNPos).mpr
    have hAdd := add_le_add_right_direct hNegUpp (cand.upper * Norm.vector v)
    have hL : (quadraticForm A v).re - cand.upper * Norm.vector v + cand.upper * Norm.vector v =
        (quadraticForm A v).re := by ring1
    have hR : -(C.upperProj.gap * Norm.vector v) + cand.upper * Norm.vector v =
        (cand.upper - C.upperProj.gap) * Norm.vector v := by ring1
    rw [hL, hR] at hAdd
    exact hAdd

/-- The Rayleigh quotient of an exact simple eigenpair extracted from `ClusterProjection` lies
strictly inside `(cand.lower, cand.upper)`. -/
theorem extractExactSimpleEigenpair_between {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} {cand : EigenvalueCandidate}
    (C : ClusterProjection A hA cand) (hSimple : cand.multiplicity = 1) :
    cand.lower < (extractExactSimpleEigenpair C hSimple).rayleigh ∧
      (extractExactSimpleEigenpair C hSimple).rayleigh < cand.upper := by
  have hGap := extractExactSimpleEigenpair_between_gap C hSimple
  constructor
  · have hLo : cand.lower < cand.lower + C.lowerProj.gap := by
      have h := add_lt_add_left_direct C.lowerProj.gap_pos cand.lower
      rw [add_zero] at h
      exact h
    exact lt_of_lt_of_le hLo hGap.1
  · have hHi : cand.upper - C.upperProj.gap < cand.upper := by
      have hNeg := neg_lt_neg_direct C.upperProj.gap_pos
      rw [neg_zero] at hNeg
      have h := add_lt_add_left_direct hNeg cand.upper
      have hL : cand.upper + -C.upperProj.gap = cand.upper - C.upperProj.gap := by ring1
      rw [hL, add_zero] at h
      exact h
    exact lt_of_le_of_lt hGap.2 hHi

/-- Extract an approximate simple eigenpair directly from any matrix `P̃` with a nonzero column `j`,
certifying its exact Rayleigh quotient and exact relative squared residual. -/
@[expose] def extractApproxSimpleEigenpair {n : Nat} (A : SquareMatrix Canonical n)
    (hA : IsHermitian A) (cand : EigenvalueCandidate)
    (Ptilde : SquareMatrix Canonical n) (j : Fin n)
    (hPos : 0 < Norm.vector (matrixCol Ptilde j)) :
    SimpleEigenpair A hA cand :=
  let v := matrixCol Ptilde j
  let nSq := Norm.vector v
  let lam := (quadraticForm A v).re / nSq
  let resSq := Norm.vector (matrixVector (shiftHermitian A lam) v)
  let bound := resSq / nSq
  { vector := v
    normSq := nSq
    normSq_pos := hPos
    normSq_eq := rfl
    rayleigh := lam
    rayleigh_eq := rfl
    residualBound := bound
    residualBound_nonneg := div_nonneg_direct (Norm.vector_nonnegative _) hPos.le
    residual_le := by
      have hCancel : bound * nSq = resSq :=
        Rat.Fraction.Field.div_mul_cancel_of_ne resSq nSq (ne_of_gt hPos)
      rw [hCancel] }

/-! ## 2. Phase alignment preserving exact Rayleigh quotient and residual bound -/

/-- Scale every entry of a vector by a Gaussian scalar `α`. -/
@[expose] def scaleVector {n : Nat} (α : Canonical) (v : Data.Vector Canonical n) :
    Data.Vector Canonical n :=
  Vector.Basic.vectorOfFn fun i => α * v i

/-- Squared norm of a scaled vector equals `normSq α * Norm.vector v`. -/
theorem norm_scaleVector {n : Nat} (α : Canonical) (v : Data.Vector Canonical n) :
    Norm.vector (scaleVector α v) = Gaussian.Norm.Basic.normSq α * Norm.vector v := by
  unfold Norm.vector scaleVector
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  rw [Vector.Basic.vectorOfFn_apply, Gaussian.Norm.Basic.normSq_mul]

/-- Matrix-vector product is linear in scalar multiplication. -/
theorem matrixVector_scaleVector {n : Nat} (M : SquareMatrix Canonical n) (α : Canonical)
    (v : Data.Vector Canonical n) :
    matrixVector M (scaleVector α v) = scaleVector α (matrixVector M v) := by
  apply Vector.Basic.vector_ext
  intro i
  unfold scaleVector
  rw [matrixVector_apply, Vector.Basic.vectorOfFn_apply, matrixVector_apply, ← sumFin_mul_left]
  exact sumFin_congr fun j => by rw [Vector.Basic.vectorOfFn_apply]; ring1

/-- Quadratic form scales by `normSq α` under `scaleVector α`. -/
theorem quadraticForm_scaleVector_re {n : Nat} {A : SquareMatrix Canonical n}
    (α : Canonical) (v : Data.Vector Canonical n) :
    (quadraticForm A (scaleVector α v)).re = Gaussian.Norm.Basic.normSq α * (quadraticForm A v).re := by
  have hQ : quadraticForm A (scaleVector α v) = (conj α * α) * quadraticForm A v := by
    unfold quadraticForm
    rw [matrixVector_scaleVector]
    unfold Vector.Dot.dot
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro i
    rw [conjugateVector_apply, conjugateVector_apply, scaleVector, scaleVector,
      Vector.Basic.vectorOfFn_apply, Vector.Basic.vectorOfFn_apply, Gaussian.Basic.conj_mul]
    ring1
  have hConjSelf : conj α * α = ⟨Gaussian.Norm.Basic.normSq α, 0⟩ := by
    apply Gaussian.Basic.ext
    · rw [Gaussian.Basic.mul_re, Gaussian.Norm.Basic.normSq]
      change α.re * α.re - (-α.im) * α.im = α.re ^ 2 + α.im ^ 2; ring1
    · rw [Gaussian.Basic.mul_im]
      change α.re * α.im + (-α.im) * α.re = 0; ring1
  rw [hQ, hConjSelf, Gaussian.Basic.mul_re]
  change Gaussian.Norm.Basic.normSq α * (quadraticForm A v).re - 0 * (quadraticForm A v).im = _
  ring1

/-- Scalar-rotated `SimpleEigenpair` preserving the exact Rayleigh quotient and residual bound. -/
@[expose] def SimpleEigenpair.scalePhase {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} {cand : EigenvalueCandidate}
    (pair : SimpleEigenpair A hA cand) (α : Canonical) (hαPos : 0 < Gaussian.Norm.Basic.normSq α) :
    SimpleEigenpair A hA cand where
  vector := scaleVector α pair.vector
  normSq := Gaussian.Norm.Basic.normSq α * pair.normSq
  normSq_pos := mul_pos_direct hαPos pair.normSq_pos
  normSq_eq := by rw [norm_scaleVector, pair.normSq_eq]
  rayleigh := pair.rayleigh
  rayleigh_eq := by
    rw [quadraticForm_scaleVector_re α pair.vector, pair.rayleigh_eq]
    have hMulDiv := Rat.Fraction.Field.mul_div_mul_left_direct
      (Gaussian.Norm.Basic.normSq α) (quadraticForm A pair.vector).re pair.normSq
      (ne_of_gt hαPos)
    exact hMulDiv.symm
  residualBound := pair.residualBound
  residualBound_nonneg := pair.residualBound_nonneg
  residual_le := by
    rw [matrixVector_scaleVector, norm_scaleVector]
    have hMul := mul_le_mul_of_nonneg_left_direct pair.residual_le hαPos.le
    have hR : Gaussian.Norm.Basic.normSq α * (pair.residualBound * pair.normSq) =
        pair.residualBound * (Gaussian.Norm.Basic.normSq α * pair.normSq) := by ring1
    rw [hR] at hMul
    exact hMul

/-- Exact eigenvector equation `A v = λ v` for `extractExactSimpleEigenpair`. -/
theorem extractExactSimpleEigenpair_eigenEq {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} {cand : EigenvalueCandidate}
    (C : ClusterProjection A hA cand) (hSimple : cand.multiplicity = 1) :
    let pair := extractExactSimpleEigenpair C hSimple
    matrixVector A pair.vector = scaleVector ⟨pair.rayleigh, 0⟩ pair.vector := by
  let pair := extractExactSimpleEigenpair C hSimple
  let w := matrixVector (shiftHermitian A pair.rayleigh) pair.vector
  have hWLe : Norm.vector w ≤ 0 := by
    have h := pair.residual_le
    change Norm.vector w ≤ 0 * pair.normSq at h
    rw [zero_mul] at h
    exact h
  have hWZero : Norm.vector w = 0 :=
    Basic.le_antisymm _ _ hWLe (Norm.vector_nonnegative w)
  have hEntryZero : ∀ i : Fin n, w i = 0 := fun i =>
    gaussian_eq_zero_of_normSq_eq_zero
      (sumFin_eq_zero_of_nonneg (fun k => Gaussian.Norm.Basic.normSq_nonneg (w k)) hWZero i)
  apply Vector.Basic.vector_ext
  intro i
  have hWi := hEntryZero i
  dsimp only [w, shiftHermitian] at hWi
  have hSplitWi : matrixVector (SquareMatrix.Arithmetic.add A
      (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨pair.rayleigh, 0⟩))) pair.vector i =
      matrixVector A pair.vector i +
        -(matrixVector (scaleIdentity (n := n) ⟨pair.rayleigh, 0⟩) pair.vector i) := by
    rw [matrixVector_apply, matrixVector_apply, matrixVector_apply, ← sumFin_neg, ← sumFin_add]
    apply sumFin_congr
    intro j
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]
    ring1
  rw [hSplitWi] at hWi
  have hScale : matrixVector (scaleIdentity (n := n) ⟨pair.rayleigh, 0⟩) pair.vector i =
      ⟨pair.rayleigh, 0⟩ * pair.vector i := by
    rw [matrixVector_apply]
    have hSingle : sumFin (fun j : Fin n =>
        scaleIdentity (n := n) ⟨pair.rayleigh, 0⟩ i j * pair.vector j) =
        ⟨pair.rayleigh, 0⟩ * pair.vector i := by
      have hAux : ∀ {m : Nat} (k : Fin m) (f : Fin m → Canonical),
          sumFin (fun j : Fin m => (if k = j then (⟨pair.rayleigh, 0⟩ : Canonical) else 0) * f j) =
            ⟨pair.rayleigh, 0⟩ * f k := by
        intro m k f
        induction m with
        | zero => exact Fin.elim0 k
        | succ r ih =>
            rw [sumFin_succ]
            refine Fin.cases ?_ ?_ k
            · rw [ite_eq_left rfl]
              have hTail : sumFin (fun j : Fin r =>
                  (if (0 : Fin (r + 1)) = j.succ then (⟨pair.rayleigh, 0⟩ : Canonical) else 0) *
                    f j.succ) = 0 := by
                exact (sumFin_congr fun j => by
                  rw [ite_eq_right (fun h => Nat.succ_ne_zero j.val (congrArg Fin.val h).symm)]
                  ring1).trans sumFin_zero
              rw [hTail, add_zero]
            · intro k'
              rw [ite_eq_right (fun h => Nat.succ_ne_zero k'.val (congrArg Fin.val h)), zero_mul, zero_add]
              rw [← ih k' (fun j => f j.succ)]
              apply sumFin_congr
              intro j
              by_cases hEq : k' = j
              · have hEq' : k'.succ = j.succ := congrArg Fin.succ hEq
                rw [ite_eq_left hEq', ite_eq_left hEq]
              · have hNe' : k'.succ ≠ j.succ := fun h => hEq (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
                rw [ite_eq_right hNe', ite_eq_right hEq]
      exact (sumFin_congr fun j => by rw [scaleIdentity_apply]).trans (hAux i pair.vector)
    exact hSingle
  change matrixVector A pair.vector i +
      -(matrixVector (scaleIdentity (n := n) ⟨pair.rayleigh, 0⟩) pair.vector i) = 0 at hWi
  rw [hScale] at hWi
  rw [scaleVector, Vector.Basic.vectorOfFn_apply]
  calc
    matrixVector A pair.vector i
        = (matrixVector A pair.vector i + -(⟨pair.rayleigh, 0⟩ * pair.vector i)) +
            ⟨pair.rayleigh, 0⟩ * pair.vector i := by ring1
    _ = 0 + ⟨pair.rayleigh, 0⟩ * pair.vector i := by rw [hWi]
    _ = ⟨pair.rayleigh, 0⟩ * pair.vector i := zero_add _

set_option genInjectivity false in
/-- Outcome of aligning the phase of `curr` to a reference vector `ref`. -/
inductive PhaseAlignmentOutcome {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} {cand : EigenvalueCandidate}
    (ref : Data.Vector Canonical n) (curr : SimpleEigenpair A hA cand) : Type where
  /-- Nonzero overlap: returns phase-aligned eigenpair with strictly positive real overlap,
  zero imaginary overlap, and unchanged Rayleigh quotient and residual bound. -/
  | aligned (pair : SimpleEigenpair A hA cand)
      (positiveOverlap : 0 < (Vector.Dot.dot (conjugateVector ref) pair.vector).re)
      (realOverlap : (Vector.Dot.dot (conjugateVector ref) pair.vector).im = 0)
      (rayleigh_eq : pair.rayleigh = curr.rayleigh)
      (residualBound_eq : pair.residualBound = curr.residualBound)
  /-- Zero overlap (`⟨ref, curr.vector⟩ = 0`): phase alignment is genuinely degenerate. -/
  | orthogonal (zeroOverlap : Vector.Dot.dot (conjugateVector ref) curr.vector = 0)

constructive_injectivity PhaseAlignmentOutcome

/-- Align the phase of a simple eigenpair `curr` to a reference vector `ref` by multiplying by
`conj ⟨ref, curr⟩`, guaranteeing strictly positive real overlap and identical Rayleigh quotient
and residual bound, or certifying exact orthogonality `⟨ref, curr.vector⟩ = 0`. -/
@[expose] def alignPhase {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} {cand : EigenvalueCandidate}
    (ref : Data.Vector Canonical n) (curr : SimpleEigenpair A hA cand) :
    PhaseAlignmentOutcome ref curr :=
  let overlap := Vector.Dot.dot (conjugateVector ref) curr.vector
  let α := conj overlap
  if hPos : 0 < Gaussian.Norm.Basic.normSq α then
    let alignedPair := curr.scalePhase α hPos
    have hDotEq : Vector.Dot.dot (conjugateVector ref) alignedPair.vector =
        ⟨Gaussian.Norm.Basic.normSq α, 0⟩ := by
      have hLin : Vector.Dot.dot (conjugateVector ref) (scaleVector α curr.vector) =
          α * overlap := by
        dsimp only [overlap]
        unfold Vector.Dot.dot scaleVector
        rw [← sumFin_mul_left]
        apply sumFin_congr
        intro i
        rw [Vector.Basic.vectorOfFn_apply]; ring1
      rw [show alignedPair.vector = scaleVector α curr.vector from rfl, hLin]
      dsimp only [α]
      apply Gaussian.Basic.ext
      · rw [Gaussian.Basic.mul_re, Gaussian.Norm.Basic.normSq]
        change overlap.re * overlap.re - (-overlap.im) * overlap.im = overlap.re ^ 2 + (-overlap.im) ^ 2
        ring1
      · rw [Gaussian.Basic.mul_im]
        change overlap.re * overlap.im + (-overlap.im) * overlap.re = 0
        ring1
    .aligned alignedPair (by rw [hDotEq]; exact hPos) (by rw [hDotEq]) rfl rfl
  else
    .orthogonal (by
      have hNormZero : Gaussian.Norm.Basic.normSq α = 0 :=
        Basic.le_antisymm _ _ (le_of_not_gt_direct hPos) (Gaussian.Norm.Basic.normSq_nonneg α)
      have hαZero : α = 0 := gaussian_eq_zero_of_normSq_eq_zero hNormZero
      have hRe0 : overlap.re = 0 := congrArg (fun z : Canonical => z.re) hαZero
      have hNegIm0 : -overlap.im = 0 := congrArg (fun z : Canonical => z.im) hαZero
      have hIm0 : overlap.im = 0 := by
        calc
          overlap.im = -(-overlap.im) := by ring1
          _ = -0 := by rw [hNegIm0]
          _ = 0 := neg_zero
      exact Gaussian.Basic.ext hRe0 hIm0)

/-! ## 3. Uniform interval enclosure for spectral projections along a gap-cleared piece -/

set_option genInjectivity false in
/-- Certified uniform Frobenius enclosure for half-line spectral projections `P_{< μ}(t)`
along a rational parameter interval `[lower, upper]` of a polynomial Hermitian piece. -/
structure ProjectionIntervalEnclosure {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (μ lower upper : Rational) : Type where
  /-- Anchor parameter `t₀ ∈ [lower, upper]`. -/
  anchor : Rational
  /-- Anchor lies in `[lower, upper]`. -/
  anchor_in : lower ≤ anchor ∧ anchor ≤ upper
  /-- Reference half-line projection at `anchor`. -/
  anchorProj : HalfLineProjection (piece.eval anchor) (piece.eval_hermitian hermitian anchor) μ
  /-- Uniform spectral gap lower bound `0 ≤ uniformGap` across `[lower, upper]` (`0` yields the gap-free bound). -/
  uniformGap : Rational
  /-- Nonnegativity of `uniformGap`. -/
  uniformGap_nonneg : 0 ≤ uniformGap
  /-- Uniform Frobenius variation bound `‖H(t) - H(anchor)‖_F² ≤ variationBound` on `[lower, upper]`. -/
  variationBound : Rational
  /-- Nonnegativity of `variationBound`. -/
  variationBound_nonneg : 0 ≤ variationBound
  /-- Certified variation inequality on `[lower, upper]`. -/
  variation_le : ∀ t : Rational, lower ≤ t → t ≤ upper →
    Norm.matrix (SquareMatrix.Arithmetic.add (piece.eval t)
      (SquareMatrix.Arithmetic.neg (piece.eval anchor))) ≤ variationBound

constructive_injectivity ProjectionIntervalEnclosure

namespace ProjectionIntervalEnclosure

/-- Certified squared Frobenius enclosure radius `2 * variationBound / (anchorProj.gap + uniformGap) ^ 2`. -/
@[expose] def radiusSq {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {μ lower upper : Rational}
    (enc : ProjectionIntervalEnclosure piece hermitian μ lower upper) : Rational :=
  2 * enc.variationBound / (enc.anchorProj.gap + enc.uniformGap) ^ 2

/-- For every `t ∈ [lower, upper]`, any half-line projection `P(t)` with gap `≥ uniformGap`
lies within `enc.radiusSq` of `enc.anchorProj` in squared Frobenius norm. -/
theorem dist_le_radiusSq {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {μ lower upper : Rational}
    (enc : ProjectionIntervalEnclosure piece hermitian μ lower upper)
    (t : Rational) (htLo : lower ≤ t) (htHi : t ≤ upper)
    (Pt : HalfLineProjection (piece.eval t) (piece.eval_hermitian hermitian t) μ)
    (hGap : enc.uniformGap ≤ Pt.gap) :
    Norm.matrix (SquareMatrix.Arithmetic.add Pt.proj (SquareMatrix.Arithmetic.neg enc.anchorProj.proj)) ≤
      enc.radiusSq := by
  have hDK := halfLineProjection_davisKahan enc.anchorProj Pt
  have hVar := enc.variation_le t htLo htHi
  have hSumPos : 0 < enc.anchorProj.gap + enc.uniformGap :=
    add_pos_of_pos_of_nonneg_direct enc.anchorProj.gap_pos enc.uniformGap_nonneg
  have hSumLe : enc.anchorProj.gap + enc.uniformGap ≤ enc.anchorProj.gap + Pt.gap :=
    add_le_add_direct (_root_.le_refl enc.anchorProj.gap) hGap
  have hSqLe : (enc.anchorProj.gap + enc.uniformGap) ^ 2 ≤ (enc.anchorProj.gap + Pt.gap) ^ 2 :=
    pow_le_pow_direct hSumPos.le hSumLe 2
  have hDenPos : 0 < (enc.anchorProj.gap + enc.uniformGap) ^ 2 := pow_pos_direct hSumPos 2
  unfold radiusSq
  apply (le_div_iff_pos hDenPos).mpr
  have hLeft : Norm.matrix (SquareMatrix.Arithmetic.add Pt.proj (SquareMatrix.Arithmetic.neg enc.anchorProj.proj)) *
        (enc.anchorProj.gap + enc.uniformGap) ^ 2 ≤
      (enc.anchorProj.gap + Pt.gap) ^ 2 *
        Norm.matrix (SquareMatrix.Arithmetic.add Pt.proj (SquareMatrix.Arithmetic.neg enc.anchorProj.proj)) := by
    have hComm : Norm.matrix (SquareMatrix.Arithmetic.add Pt.proj (SquareMatrix.Arithmetic.neg enc.anchorProj.proj)) *
          (enc.anchorProj.gap + enc.uniformGap) ^ 2 =
        (enc.anchorProj.gap + enc.uniformGap) ^ 2 *
          Norm.matrix
            (SquareMatrix.Arithmetic.add Pt.proj (SquareMatrix.Arithmetic.neg enc.anchorProj.proj)) := by ring1
    rw [hComm]
    exact mul_le_mul_of_nonneg_right_direct hSqLe (Norm.matrix_nonnegative _)
  exact hLeft.trans (hDK.trans (mul_le_mul_of_nonneg_left_direct hVar (by decide +kernel)))

/-- Gap-free uniform projection enclosure: without any lower bound on `Pt.gap` (using only `0 < Pt.gap`),
every half-line projection `P(t)` on `[lower, upper]` satisfies
`Norm.matrix (Pt.proj - enc.anchorProj.proj) ≤ 2 * enc.variationBound / enc.anchorProj.gap ^ 2`. -/
theorem dist_le_anchorRadiusSq {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {μ lower upper : Rational}
    (enc : ProjectionIntervalEnclosure piece hermitian μ lower upper)
    (t : Rational) (htLo : lower ≤ t) (htHi : t ≤ upper)
    (Pt : HalfLineProjection (piece.eval t) (piece.eval_hermitian hermitian t) μ) :
    Norm.matrix (SquareMatrix.Arithmetic.add Pt.proj (SquareMatrix.Arithmetic.neg enc.anchorProj.proj)) ≤
      2 * enc.variationBound / enc.anchorProj.gap ^ 2 := by
  have hDK := halfLineProjection_davisKahan enc.anchorProj Pt
  have hVar := enc.variation_le t htLo htHi
  have hSumLe : enc.anchorProj.gap ≤ enc.anchorProj.gap + Pt.gap := by
    have h := add_le_add_direct (_root_.le_refl enc.anchorProj.gap) Pt.gap_pos.le
    rw [add_zero] at h
    exact h
  have hSqLe : enc.anchorProj.gap ^ 2 ≤ (enc.anchorProj.gap + Pt.gap) ^ 2 :=
    pow_le_pow_direct enc.anchorProj.gap_pos.le hSumLe 2
  have hDenPos : 0 < enc.anchorProj.gap ^ 2 := pow_pos_direct enc.anchorProj.gap_pos 2
  apply (le_div_iff_pos hDenPos).mpr
  have hLeft : Norm.matrix (SquareMatrix.Arithmetic.add Pt.proj (SquareMatrix.Arithmetic.neg enc.anchorProj.proj)) *
        enc.anchorProj.gap ^ 2 ≤
      (enc.anchorProj.gap + Pt.gap) ^ 2 *
        Norm.matrix (SquareMatrix.Arithmetic.add Pt.proj (SquareMatrix.Arithmetic.neg enc.anchorProj.proj)) := by
    have hComm : Norm.matrix (SquareMatrix.Arithmetic.add Pt.proj (SquareMatrix.Arithmetic.neg enc.anchorProj.proj)) *
          enc.anchorProj.gap ^ 2 =
        enc.anchorProj.gap ^ 2 *
          Norm.matrix
            (SquareMatrix.Arithmetic.add Pt.proj (SquareMatrix.Arithmetic.neg enc.anchorProj.proj)) := by ring1
    rw [hComm]
    exact mul_le_mul_of_nonneg_right_direct hSqLe (Norm.matrix_nonnegative _)
  exact hLeft.trans (hDK.trans (mul_le_mul_of_nonneg_left_direct hVar (by decide +kernel)))

end ProjectionIntervalEnclosure

end Purelib.LinearAlgebra.SpectralFlow.Branches
