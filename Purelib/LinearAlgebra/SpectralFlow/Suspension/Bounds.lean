module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Gram
public import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
public import Purelib.LinearAlgebra.PolynomialMatrix.Basic
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Gaussian.Norm.Weighted
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-! Quantitative determinant bounds, Lipschitz estimates, and suspension edge clearances. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Suspension

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_sub)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Polynomial matrix type alias over Gaussian rationals. -/
abbrev PolyMatrix (n : Nat) := Purelib.LinearAlgebra.PolynomialMatrix.Basic.Matrix Canonical n

/-- Nonnegativity of a sum of nonnegative rationals. -/
theorem addNonneg {x y : Rational} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have h := add_le_add_direct hx hy
  rwa [zero_add] at h

/-- Positivity of a sum of positive rationals. -/
theorem addPos {x y : Rational} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by
  have h := add_lt_add_direct hx hy
  rwa [zero_add] at h

/-- Gaussian conjugation distributes over subtraction. -/
theorem conjSub (x y : Canonical) : conj (x - y) = conj x - conj y := by
  apply Gaussian.Basic.ext
  · rfl
  · change -(x.im - y.im) = -x.im - -y.im
    ring1

/-- Sum of a constant rational over `Fin n`. -/
theorem sumFin_const_rat {n : Nat} (c : Rational) :
    sumFin (fun _ : Fin n => c) = (n : Rational) * c := by
  induction n with
  | zero =>
      change (0 : Rational) = (0 : Rational) * c
      ring1
  | succ k ih =>
      rw [Purelib.Algebra.FiniteSum.Fin.sumFin_succ, ih, Rat.Fraction.Cast.natCast_add_direct k 1]
      change c + (k : Rational) * c = ((k : Rational) + 1) * c
      ring1

/-- Quadrance of a sum of two Gaussian rationals is at most twice the sum of their quadrances. -/
theorem normSq_add_le_two (x y : Canonical) :
    normSq (x + y) ≤ 2 * normSq x + 2 * normSq y := by
  have h := Gaussian.Norm.Weighted.normSq_add_le_parameter (1 : Rational) (by decide : (0 : Rational) < 1) x y
  have c1 : (1 : Rational) + 1 = 2 := by decide
  have c2 : (2 : Rational) / 1 = 2 := by decide
  rw [c1, c2] at h
  exact h

/-- Quadrance of `(-1)^k` is one. -/
private theorem normSq_negOne_pow (k : Nat) : normSq ((-1 : Canonical) ^ k) = 1 := by
  induction k with
  | zero =>
      change normSq (1 : Canonical) = 1
      exact Gaussian.Norm.Basic.normSq_one
  | succ m ih =>
      rw [pow_succ, Gaussian.Norm.Basic.normSq_mul, ih]
      have hNeg : normSq (-1 : Canonical) = 1 := by decide +kernel
      rw [hNeg, mul_one]

/-- Uniform determinant quadrance bound from an entrywise quadrance bound `M ≥ 0`. -/
@[expose] def detValBound : Nat → Rational → Rational
  | 0, _ => 1
  | n + 1, M => ((n + 1 : Nat) : Rational) * ((n + 1 : Nat) : Rational) * M * detValBound n M

/-- The determinant value bound is nonnegative for nonnegative `M`. -/
theorem detValBound_nonneg (n : Nat) {M : Rational} (hM : 0 ≤ M) : 0 ≤ detValBound n M := by
  induction n with
  | zero => exact (by decide : (0 : Rational) ≤ 1)
  | succ k ih =>
      unfold detValBound
      have nNonneg : (0 : Rational) ≤ ((k + 1 : Nat) : Rational) :=
        Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
      exact mul_nonneg_direct (mul_nonneg_direct (mul_nonneg_direct nNonneg nNonneg) hM) ih

/-- Uniform determinant quadrance bound from entrywise quadrance bounds. -/
theorem scalarDeterminant_normSq_le : ∀ (n : Nat) (A : SquareMatrix Canonical n) {M : Rational},
    0 ≤ M → (∀ r c, normSq (A r c) ≤ M) → normSq (scalarDeterminant n A) ≤ detValBound n M
  | 0, _, _, _, _ => by
      change normSq (1 : Canonical) ≤ 1
      rw [Gaussian.Norm.Basic.normSq_one]
  | n + 1, A, M, hM, hA => by
      unfold detValBound
      change normSq (sumFin fun row : Fin (n + 1) =>
        (-1 : Canonical) ^ (row : Nat) * A row 0 *
          scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row)) ≤ _
      have termBound (row : Fin (n + 1)) :
          normSq ((-1 : Canonical) ^ (row : Nat) * A row 0 *
            scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row)) ≤
            M * detValBound n M := by
        rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul, normSq_negOne_pow, one_mul]
        have minorBound : normSq (scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row)) ≤
            detValBound n M :=
          scalarDeterminant_normSq_le n _ hM (fun r c => by
            unfold SquareMatrix.Minor.scalarFirstColumnMinor
            rw [matrixOfFn_apply]
            exact hA _ _)
        exact mul_le_mul_direct (hA row 0) minorBound (Gaussian.Norm.Basic.normSq_nonneg _) hM
      have summed := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
        (fun row : Fin (n + 1) => (-1 : Canonical) ^ (row : Nat) * A row 0 *
          scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row))
        (fun _ => M * detValBound n M) termBound
      rw [sumFin_const_rat] at summed
      exact summed.trans_eq (by ring1)

/-- Uniform determinant-difference Lipschitz multiplier from an entrywise bound `M ≥ 0`. -/
@[expose] def detDiffBound : Nat → Rational → Rational
  | 0, _ => 0
  | n + 1, M =>
      ((n + 1 : Nat) : Rational) * ((n + 1 : Nat) : Rational) *
        (2 * detValBound n M + 2 * M * detDiffBound n M)

/-- The determinant-difference multiplier is nonnegative for nonnegative `M`. -/
theorem detDiffBound_nonneg (n : Nat) {M : Rational} (hM : 0 ≤ M) : 0 ≤ detDiffBound n M := by
  induction n with
  | zero => exact Basic.le_refl 0
  | succ k ih =>
      unfold detDiffBound
      have nNonneg : (0 : Rational) ≤ ((k + 1 : Nat) : Rational) :=
        Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
      have inner : 0 ≤ 2 * detValBound k M + 2 * M * detDiffBound k M :=
        addNonneg
          (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (detValBound_nonneg k hM))
          (mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) hM) ih)
      exact mul_nonneg_direct (mul_nonneg_direct nNonneg nNonneg) inner

/-- Uniform determinant-difference quadrance bound from entrywise value and difference bounds. -/
theorem scalarDeterminant_diff_normSq_le : ∀ (n : Nat) (A B : SquareMatrix Canonical n) {M δ : Rational},
    0 ≤ M → 0 ≤ δ →
    (∀ r c, normSq (A r c) ≤ M) → (∀ r c, normSq (B r c) ≤ M) →
    (∀ r c, normSq (B r c - A r c) ≤ δ) →
    normSq (scalarDeterminant n B - scalarDeterminant n A) ≤ detDiffBound n M * δ
  | 0, _, _, _, δ, _, _, _, _, _ => by
      change normSq ((1 : Canonical) - 1) ≤ 0 * δ
      have hZ : (1 : Canonical) - 1 = 0 := by ring1
      rw [hZ, Gaussian.Norm.Basic.normSq_zero, zero_mul]
  | n + 1, A, B, M, δ, hM, hδ, hA, hB, hDiff => by
      unfold detDiffBound
      have subSum : scalarDeterminant (n + 1) B - scalarDeterminant (n + 1) A =
          sumFin fun row : Fin (n + 1) =>
            (-1 : Canonical) ^ (row : Nat) *
              ((B row 0 - A row 0) *
                scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row) +
               A row 0 *
                (scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row) -
                 scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row))) := by
        change sumFin (fun row : Fin (n + 1) => (-1 : Canonical) ^ (row : Nat) * B row 0 *
            scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row)) -
          sumFin (fun row : Fin (n + 1) => (-1 : Canonical) ^ (row : Nat) * A row 0 *
            scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row)) = _
        rw [← sumFin_sub]
        apply sumFin_congr
        intro row
        ring1
      rw [subSum]
      have termBound (row : Fin (n + 1)) :
          normSq ((-1 : Canonical) ^ (row : Nat) *
            ((B row 0 - A row 0) *
              scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row) +
             A row 0 *
              (scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row) -
               scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row)))) ≤
            (2 * detValBound n M + 2 * M * detDiffBound n M) * δ := by
        rw [Gaussian.Norm.Basic.normSq_mul, normSq_negOne_pow, one_mul]
        have hValB : normSq (scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row)) ≤
            detValBound n M :=
          scalarDeterminant_normSq_le n _ hM (fun r c => by
            unfold SquareMatrix.Minor.scalarFirstColumnMinor; rw [matrixOfFn_apply]; exact hB _ _)
        have hMinorDiff :
            normSq (scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row) -
              scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row)) ≤
              detDiffBound n M * δ :=
          scalarDeterminant_diff_normSq_le n _ _ hM hδ
            (fun r c => by unfold SquareMatrix.Minor.scalarFirstColumnMinor; rw [matrixOfFn_apply]; exact hA _ _)
            (fun r c => by unfold SquareMatrix.Minor.scalarFirstColumnMinor; rw [matrixOfFn_apply]; exact hB _ _)
            (fun r c => by
              unfold SquareMatrix.Minor.scalarFirstColumnMinor
              rw [matrixOfFn_apply, matrixOfFn_apply]
              exact hDiff _ _)
        have h1 : normSq ((B row 0 - A row 0) *
            scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row)) ≤
            δ * detValBound n M := by
          rw [Gaussian.Norm.Basic.normSq_mul]
          exact mul_le_mul_direct (hDiff row 0) hValB (Gaussian.Norm.Basic.normSq_nonneg _) hδ
        have h2 : normSq (A row 0 *
            (scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row) -
              scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row))) ≤
            M * (detDiffBound n M * δ) := by
          rw [Gaussian.Norm.Basic.normSq_mul]
          exact mul_le_mul_direct (hA row 0) hMinorDiff (Gaussian.Norm.Basic.normSq_nonneg _) hM
        have sum2 := normSq_add_le_two
          ((B row 0 - A row 0) * scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row))
          (A row 0 * (scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row) -
            scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row)))
        have scaled := add_le_add_direct
          (mul_le_mul_of_nonneg_left_direct h1 (by decide : (0 : Rational) ≤ 2))
          (mul_le_mul_of_nonneg_left_direct h2 (by decide : (0 : Rational) ≤ 2))
        exact (sum2.trans scaled).trans_eq (by ring1)
      have summed := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin
        (fun row : Fin (n + 1) => (-1 : Canonical) ^ (row : Nat) *
          ((B row 0 - A row 0) *
            scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row) +
           A row 0 *
            (scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor B row) -
             scalarDeterminant n (SquareMatrix.Minor.scalarFirstColumnMinor A row))))
        (fun _ => (2 * detValBound n M + 2 * M * detDiffBound n M) * δ) termBound
      rw [sumFin_const_rat] at summed
      exact summed.trans_eq (by ring1)

/-- For `t ∈ [l, u]`, `t^2 ≤ l^2 + u^2`. -/
theorem sq_le_endpoints_sq {l u t : Rational} (hL : l ≤ t) (hU : t ≤ u) :
    t ^ 2 ≤ l ^ 2 + u ^ 2 := by
  have lSqNonneg : 0 ≤ l ^ 2 := sq_nonneg_direct l
  have uSqNonneg : 0 ≤ u ^ 2 := sq_nonneg_direct u
  cases Basic.le_total 0 t with
  | inl tNonneg =>
      have tSqLeU : t ^ 2 ≤ u ^ 2 := by
        rw [pow_two, pow_two]
        exact mul_le_mul_direct hU hU tNonneg (tNonneg.trans hU)
      have h := add_le_add_direct lSqNonneg tSqLeU
      rw [zero_add] at h
      exact h
  | inr tNonpos =>
      have negTNonneg : 0 ≤ -t := by
        have h := neg_le_neg_direct tNonpos
        rwa [_root_.neg_zero] at h
      have negTLeNegL : -t ≤ -l := neg_le_neg_direct hL
      have tSqLeL : t ^ 2 ≤ l ^ 2 := by
        have h := mul_le_mul_direct negTLeNegL negTLeNegL negTNonneg (negTNonneg.trans negTLeNegL)
        have lhsEq : (-t) * (-t) = t ^ 2 := by ring1
        have rhsEq : (-l) * (-l) = l ^ 2 := by ring1
        rw [lhsEq, rhsEq] at h
        exact h
      have h := add_le_add_direct tSqLeL uSqNonneg
      rw [add_zero] at h
      exact h

/-- Simple Horner quadrance bound for evaluating a Gaussian polynomial on real points with `t^2 ≤ radiusSq`. -/
@[expose] def polyHornerBoundCoeffs : List Canonical → Rational → Rational → Rational
  | [], _, acc => acc
  | c :: cs, rSq, acc => polyHornerBoundCoeffs cs rSq (2 * acc * rSq + 2 * normSq c)

private theorem polyHornerBoundCoeffs_spec (cs : List Canonical) (rSq t : Rational)
    (rNonneg : 0 ≤ rSq) (ht : t ^ 2 ≤ rSq) :
    ∀ (z : Canonical) (acc : Rational), 0 ≤ acc → normSq z ≤ acc →
      normSq (cs.foldl (fun v c => v * ⟨t, 0⟩ + c) z) ≤ polyHornerBoundCoeffs cs rSq acc := by
  induction cs with
  | nil => intro z acc _ hz; exact hz
  | cons c rest ih =>
      intro z acc hAcc hz
      simp only [List.foldl_cons, polyHornerBoundCoeffs]
      apply ih
      · exact addNonneg
          (mul_nonneg_direct (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) hAcc) rNonneg)
          (mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (Gaussian.Norm.Basic.normSq_nonneg c))
      · have hStep := normSq_add_le_two (z * ⟨t, 0⟩) c
        have hMul : normSq (z * ⟨t, 0⟩) ≤ acc * rSq := by
          rw [Gaussian.Norm.Basic.normSq_mul]
          have tNorm : normSq (⟨t, 0⟩ : Canonical) = t ^ 2 := by
            rw [Gaussian.Norm.Basic.normSq_eq_canonical]
            change t * t + 0 * 0 = t ^ 2
            ring1
          rw [tNorm]
          exact mul_le_mul_direct hz ht (sq_nonneg_direct t) hAcc
        have hScaled := add_le_add_direct
          (mul_le_mul_of_nonneg_left_direct hMul (by decide : (0 : Rational) ≤ 2))
          (Basic.le_refl (2 * normSq c))
        exact (hStep.trans hScaled).trans_eq (by ring1)

/-- Uniform quadrance bound for a Gaussian polynomial on a real interval `[l, u]`. -/
@[expose] def polyNormBoundOn (p : DensePolynomial Canonical) (l u : Rational) : Rational :=
  polyHornerBoundCoeffs p.coeffs (l ^ 2 + u ^ 2) 0

/-- The real-interval polynomial quadrance bound is nonnegative. -/
theorem polyNormBoundOn_nonneg (p : DensePolynomial Canonical) (l u : Rational) :
    0 ≤ polyNormBoundOn p l u := by
  have rNonneg : 0 ≤ l ^ 2 + u ^ 2 := addNonneg (sq_nonneg_direct l) (sq_nonneg_direct u)
  have h := polyHornerBoundCoeffs_spec p.coeffs (l ^ 2 + u ^ 2) 0 rNonneg
    (by
      have h0 : (0 : Rational) ^ 2 = 0 := by decide
      rw [h0]
      exact rNonneg)
    0 0 (Basic.le_refl 0) (by rw [Gaussian.Norm.Basic.normSq_zero])
  exact (Gaussian.Norm.Basic.normSq_nonneg _).trans h

/-- A Gaussian polynomial evaluated on `[l, u]` has quadrance bounded by `polyNormBoundOn`. -/
theorem eval_normSq_le_polyNormBoundOn (p : DensePolynomial Canonical) {l u t : Rational}
    (hL : l ≤ t) (hU : t ≤ u) :
    normSq (p.eval ⟨t, 0⟩) ≤ polyNormBoundOn p l u := by
  have rNonneg : 0 ≤ l ^ 2 + u ^ 2 := addNonneg (sq_nonneg_direct l) (sq_nonneg_direct u)
  exact polyHornerBoundCoeffs_spec p.coeffs (l ^ 2 + u ^ 2) t rNonneg (sq_le_endpoints_sq hL hU)
    0 0 (Basic.le_refl 0) (by rw [Gaussian.Norm.Basic.normSq_zero])

/-- Vertical cap determinant lower bound: `g ^ n ≤ normSq (det (H + i s I))` for ALL real `s`. -/
theorem verticalCap_det_lower {n : Nat} {H : SquareMatrix Canonical n}
    (hHerm : IsHermitian H) {g : Rational} (gPos : 0 < g)
    (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (s : Rational) :
    g ^ n ≤ normSq (scalarDeterminant n (shifted H ⟨0, -s⟩)) := by
  have gramHerm : IsHermitian (gram (shifted H ⟨0, -s⟩)) := by
    apply (isHermitian_iff_adjoint _).mpr
    unfold gram
    rw [adjoint_mul, adjoint_adjoint]
  have coercive : ∀ v : Data.Vector Canonical n,
      g * Norm.vector v ≤ (quadraticForm (gram (shifted H ⟨0, -s⟩)) v).re := by
    intro v
    rw [quadraticForm_gram_re]
    have sameVec : Norm.vector (matrixVector (shifted H ⟨0, -s⟩) v) =
        Norm.vector (Data.Vector.Basic.vectorOfFn fun idx =>
          matrixVector H v idx - (⟨0, -s⟩ : Canonical) * v idx) := by
      apply Norm.vector_congr
      intro idx
      rw [shifted_matrixVector_apply, Data.Vector.Basic.vectorOfFn_apply]
    rw [sameVec]
    have realPair : (Vector.Dot.dot (conjugateVector v) (matrixVector H v)).im = 0 :=
      quadraticForm_im_zero hHerm v
    rw [vector_norm_sub_imaginary v (matrixVector H v) realPair (-s)]
    have sTermNonneg : 0 ≤ (-s) ^ 2 * Norm.vector v :=
      mul_nonneg_direct (sq_nonneg_direct (-s)) (Norm.vector_nonnegative v)
    have h := add_le_add_direct (gap v) sTermNonneg
    rw [add_zero] at h
    exact h
  have detBound := coercive_determinant_lower g gPos (gram (shifted H ⟨0, -s⟩)) gramHerm coercive
  rw [scalarDeterminant_gram_re] at detBound
  exact detBound

/-- Horizontal shifted determinant lower bound: `(s ^ 2) ^ n ≤ normSq (det (H + i s I))`. -/
theorem horizontal_det_lower {n : Nat} {H : SquareMatrix Canonical n}
    (hHerm : IsHermitian H) (s : Rational) :
    (s ^ 2) ^ n ≤ normSq (scalarDeterminant n (shifted H ⟨0, -s⟩)) := by
  have h := shifted_determinant_lower hHerm ⟨0, -s⟩
  have sqEq : ((-s) ^ 2) ^ n = (s ^ 2) ^ n := by
    have eq1 : (-s) ^ 2 = s ^ 2 := by ring1
    rw [eq1]
  rw [sqEq] at h
  exact h

end Purelib.LinearAlgebra.SpectralFlow.Suspension
