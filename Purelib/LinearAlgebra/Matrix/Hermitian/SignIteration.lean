module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Arithmetic
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Gap
public import Purelib.LinearAlgebra.Matrix.Hermitian.Gram
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
public import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Rational Roberts matrix-sign iteration for Hermitian matrices

Implements the exact rational Roberts matrix-sign iteration
`S_{k+1} = (1 / 2) (S_k + S_k⁻¹)`, `P_k = (1 / 2) (I - S_k)`
for invertible Hermitian matrices over `Canonical`, together with certified
low-height rational rounding. Proves the exact algebraic identity
`S_{k+1}² - I = (1 / 4) (S_k - S_k⁻¹)² ⪰ 0`, the sharp rational contraction
bound `0 ⪯ S_{k+1}² - I ⪯ (a_k² / (4 (1 + a_k))) I` (via an elementary
Cauchy–Schwarz inequality for positive semidefinite Hermitian forms without
eigenvalues or square roots), exact step-difference equalities, idempotency
error bounds on `P_k`, and an executable certified iterator.
-/

namespace Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj conj_add conj_mul conj_conj)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Rat.Fraction (Rational normalize)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_congr sumFin_add sumFin_sub sumFin_mul_left sumFin_ite_eq sumFin_swap
    sumFin_succ sumFin_zero map_sumFin)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.LinearAlgebra.Matrix.Arithmetic (neg)
open Purelib.LinearAlgebra.Matrix.Multiplication
  (mul scaleIdentity scaleIdentity_apply matrixVector matrixVector_apply
    matrixVector_mul matrixVector_scaleIdentity)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)
open Purelib.LinearAlgebra.Vector.Dot (dot)

/-! ## Compact algebraic matrix helpers -/

private theorem conj_real (r : Rational) : conj (⟨r, 0⟩ : Canonical) = ⟨r, 0⟩ := by
  apply Gaussian.Basic.ext
  · rfl
  · change -(0 : Rational) = 0; ring0

private theorem real_mul_eq_scale (r : Rational) (z : Canonical) :
    (⟨r, 0⟩ : Canonical) * z = scale r z := by
  apply Gaussian.Basic.ext
  · change r * z.re - 0 * z.im = r * z.re; ring0
  · change r * z.im + 0 * z.re = r * z.im; ring0

private theorem mul_identity_left {n : Nat} (A : SquareMatrix Canonical n) :
    mul (scaleIdentity 1) A = A := by
  apply matrix_ext
  intro row col
  rw [Multiplication.mul_apply]
  have h : sumFin (fun k => scaleIdentity (1 : Canonical) row k * A k col) =
      sumFin (fun k => if k = row then A k col else 0) := by
    apply sumFin_congr
    intro k
    rw [scaleIdentity_apply]
    by_cases hk : k = row
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
    · have hne : row ≠ k := fun heq => hk heq.symm
      rw [ite_eq_right hne, ite_eq_right hk, zero_mul]
  rw [h, sumFin_ite_eq]

private theorem mul_identity_right {n : Nat} (A : SquareMatrix Canonical n) :
    mul A (scaleIdentity 1) = A := by
  apply matrix_ext
  intro row col
  rw [Multiplication.mul_apply]
  have h : sumFin (fun k => A row k * scaleIdentity (1 : Canonical) k col) =
      sumFin (fun k => if k = col then A row k else 0) := by
    apply sumFin_congr
    intro k
    rw [scaleIdentity_apply]
    by_cases hk : k = col
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
  rw [h, sumFin_ite_eq]

private theorem scale_matrix_apply {n : Nat} (c : Canonical) (A : SquareMatrix Canonical n)
    (i j : Fin n) : Arithmetic.scale c A i j = c * A i j :=
  Arithmetic.scale_apply c A i j

private theorem scale_matrix_mul_left {n : Nat} (c : Canonical) (A B : SquareMatrix Canonical n) :
    mul (Arithmetic.scale c A) B = Arithmetic.scale c (mul A B) := by
  apply matrix_ext
  intro i j
  rw [Multiplication.mul_apply, scale_matrix_apply, Multiplication.mul_apply, ← sumFin_mul_left]
  apply sumFin_congr
  intro k
  rw [scale_matrix_apply]; ring0

private theorem scale_matrix_mul_right {n : Nat} (c : Canonical) (A B : SquareMatrix Canonical n) :
    mul A (Arithmetic.scale c B) = Arithmetic.scale c (mul A B) := by
  apply matrix_ext
  intro i j
  rw [Multiplication.mul_apply, scale_matrix_apply, Multiplication.mul_apply, ← sumFin_mul_left]
  apply sumFin_congr
  intro k
  rw [scale_matrix_apply]; ring0

private theorem neg_matrix_eq_scale {n : Nat} (A : SquareMatrix Canonical n) :
    neg A = Arithmetic.scale (-1) A := by
  apply matrix_ext
  intro i j
  rw [Arithmetic.neg_apply, scale_matrix_apply]; ring0

private theorem matrixVector_scale_canon {n : Nat} (c : Canonical)
    (A : SquareMatrix Canonical n) (v : Data.Vector Canonical n) (i : Fin n) :
    matrixVector (Arithmetic.scale c A) v i = c * matrixVector A v i := by
  rw [matrixVector_apply, matrixVector_apply, ← sumFin_mul_left]
  apply sumFin_congr
  intro k
  rw [scale_matrix_apply]; ring0

private theorem matrixVector_sub_apply {n : Nat} (A B : SquareMatrix Canonical n)
    (v : Data.Vector Canonical n) (i : Fin n) :
    matrixVector (Arithmetic.add A (neg B)) v i = matrixVector A v i - matrixVector B v i := by
  rw [matrixVector_apply, matrixVector_apply, matrixVector_apply, ← sumFin_sub]
  apply sumFin_congr
  intro k
  rw [Arithmetic.add_apply, Arithmetic.neg_apply]; ring0

private theorem matrixVector_add_apply {n : Nat} (A B : SquareMatrix Canonical n)
    (v : Data.Vector Canonical n) (i : Fin n) :
    matrixVector (Arithmetic.add A B) v i = matrixVector A v i + matrixVector B v i := by
  rw [matrixVector_apply, matrixVector_apply, matrixVector_apply, ← sumFin_add]
  apply sumFin_congr
  intro k
  rw [Arithmetic.add_apply]; ring0

private theorem quadraticForm_add {n : Nat} (A B : SquareMatrix Canonical n)
    (v : Data.Vector Canonical n) :
    quadraticForm (Arithmetic.add A B) v = quadraticForm A v + quadraticForm B v := by
  unfold quadraticForm dot
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  rw [matrixVector_add_apply]; ring0

private theorem quadraticForm_neg {n : Nat} (A : SquareMatrix Canonical n)
    (v : Data.Vector Canonical n) :
    quadraticForm (neg A) v = -quadraticForm A v := by
  have hsum : ∀ {m : Nat} (f : Fin m → Canonical), sumFin (fun i => -f i) = -sumFin f := by
    intro m f
    induction m with
    | zero => change (0 : Canonical) = -0; ring0
    | succ r ih =>
        rw [sumFin_succ, sumFin_succ, ih (fun i => f i.succ)]
        ring0
  unfold quadraticForm dot
  rw [← hsum]
  apply sumFin_congr
  intro i
  rw [neg_matrix_eq_scale, matrixVector_scale_canon]; ring0

private theorem quadraticForm_scale {n : Nat} (c : Canonical) (A : SquareMatrix Canonical n)
    (v : Data.Vector Canonical n) :
    quadraticForm (Arithmetic.scale c A) v = c * quadraticForm A v := by
  unfold quadraticForm dot
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  rw [matrixVector_scale_canon]; ring0

private theorem quadraticForm_scaleIdentity_re {n : Nat} (r : Rational)
    (v : Data.Vector Canonical n) :
    (quadraticForm (scaleIdentity (⟨r, 0⟩ : Canonical)) v).re = r * Norm.vector v := by
  unfold quadraticForm dot Norm.vector
  rw [map_sumFin Canonical.re rfl Gaussian.Basic.add_re, ← sumFin_mul_left]
  apply sumFin_congr
  intro i
  have hmv : matrixVector (scaleIdentity (⟨r, 0⟩ : Canonical)) v i = ⟨r, 0⟩ * v i := by
    rw [matrixVector_scaleIdentity, vectorOfFn_apply]
  rw [hmv, conjugateVector_apply]
  change (conj (v i) * (⟨r, 0⟩ * v i)).re = r * Gaussian.Norm.Basic.normSq (v i)
  rw [Gaussian.Norm.Basic.normSq_eq_canonical]
  change (v i).re * (r * (v i).re - 0 * (v i).im) -
      (-(v i).im) * (r * (v i).im + 0 * (v i).re) =
    r * ((v i).re * (v i).re + (v i).im * (v i).im)
  ring0

private theorem quadraticForm_identity_re {n : Nat} (v : Data.Vector Canonical n) :
    (quadraticForm (scaleIdentity (1 : Canonical)) v).re = Norm.vector v := by
  change (quadraticForm (scaleIdentity (⟨1, 0⟩ : Canonical)) v).re = Norm.vector v
  rw [quadraticForm_scaleIdentity_re]; ring0

private theorem quadraticForm_hermitian_sq_re {n : Nat} {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) (v : Data.Vector Canonical n) :
    (quadraticForm (mul A A) v).re = Norm.vector (matrixVector A v) := by
  have hgram : mul A A = gram A := by
    unfold gram
    rw [(isHermitian_iff_adjoint A).mp hA]
  rw [hgram, quadraticForm_gram_re]

private theorem isHermitian_scale_real {n : Nat} (r : Rational) {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) : IsHermitian (Arithmetic.scale ⟨r, 0⟩ A) := by
  intro i j
  rw [scale_matrix_apply, scale_matrix_apply, conj_mul, conj_real, ← hA i j]

private theorem isHermitian_neg {n : Nat} {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) : IsHermitian (neg A) := by
  intro i j
  rw [Arithmetic.neg_apply, Arithmetic.neg_apply]
  have h : conj (-A j i) = -conj (A j i) := by apply Gaussian.Basic.ext <;> rfl
  rw [h, ← hA i j]

private theorem isHermitian_add_arith {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) : IsHermitian (Arithmetic.add A B) := by
  intro i j
  rw [Arithmetic.add_apply, Arithmetic.add_apply, conj_add, ← hA i j, ← hB i j]

private theorem isHermitian_scaleIdentity_real {n : Nat} (r : Rational) :
    IsHermitian (scaleIdentity (n := n) (⟨r, 0⟩ : Canonical)) := by
  intro i j
  rw [scaleIdentity_apply, scaleIdentity_apply]
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl, conj_real]
  · have h' : j ≠ i := fun heq => h heq.symm
    rw [ite_eq_right h, ite_eq_right h', Gaussian.Basic.conj_zero]

private theorem isHermitian_sq {n : Nat} {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) : IsHermitian (mul A A) := by
  apply (isHermitian_iff_adjoint _).mpr
  rw [adjoint_mul, (isHermitian_iff_adjoint A).mp hA]

private theorem isHermitian_unitInverse {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1) :
    IsHermitian Sinv.inverse := by
  apply (isHermitian_iff_adjoint _).mpr
  have hAdjLeft : mul S (adjoint Sinv.inverse) = scaleIdentity 1 := by
    have h := congrArg adjoint Sinv.left_identity
    rw [adjoint_mul, (isHermitian_iff_adjoint S).mp hS, hUnit, adjoint_unit] at h
    exact h
  calc
    adjoint Sinv.inverse = mul (scaleIdentity 1) (adjoint Sinv.inverse) :=
      (mul_identity_left _).symm
    _ = mul (mul Sinv.inverse S) (adjoint Sinv.inverse) := by
      rw [Sinv.left_identity, hUnit]
    _ = mul Sinv.inverse (mul S (adjoint Sinv.inverse)) := Multiplication.mul_assoc _ _ _
    _ = mul Sinv.inverse (scaleIdentity 1) := by rw [hAdjLeft]
    _ = Sinv.inverse := mul_identity_right _

private theorem norm_vector_scale_real {n : Nat} (r : Rational)
    (v : Data.Vector Canonical n) :
    Norm.vector (vectorOfFn fun i => (⟨r, 0⟩ : Canonical) * v i) = r ^ 2 * Norm.vector v := by
  rw [Norm.vector_ofFn]
  unfold Norm.vector
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  rw [real_mul_eq_scale, Data.Gaussian.Scale.normSq_scale]

private theorem matrixVector_scale_real_norm {n : Nat} (r : Rational)
    (A : SquareMatrix Canonical n) (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector (Arithmetic.scale ⟨r, 0⟩ A) v) =
      r ^ 2 * Norm.vector (matrixVector A v) := by
  have h : Norm.vector (matrixVector (Arithmetic.scale ⟨r, 0⟩ A) v) =
      Norm.vector (vectorOfFn fun i => (⟨r, 0⟩ : Canonical) * matrixVector A v i) := by
    apply Norm.vector_congr
    intro i
    rw [matrixVector_scale_canon, vectorOfFn_apply]
  rw [h, norm_vector_scale_real]

private theorem quadraticForm_linear_comb_re {n : Nat} {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) (x y : Data.Vector Canonical n) (t : Rational) :
    (quadraticForm A (vectorOfFn fun i => x i - ⟨t, 0⟩ * y i)).re =
      (quadraticForm A x).re -
        2 * t * (dot (conjugateVector x) (matrixVector A y)).re +
        t ^ 2 * (quadraticForm A y).re := by
  have hmv : ∀ i, matrixVector A (vectorOfFn fun k => x k - ⟨t, 0⟩ * y k) i =
      matrixVector A x i - ⟨t, 0⟩ * matrixVector A y i := by
    intro i
    rw [matrixVector_apply, matrixVector_apply, matrixVector_apply, ← sumFin_mul_left, ← sumFin_sub]
    apply sumFin_congr
    intro k
    rw [vectorOfFn_apply]; ring0
  have hCross : dot (conjugateVector y) (matrixVector A x) =
      conj (dot (conjugateVector x) (matrixVector A y)) := by
    unfold dot
    rw [conj_sumFin]
    calc
      sumFin (fun i => conjugateVector y i * matrixVector A x i) =
          sumFin (fun i => sumFin (fun j => conj (y i) * (A i j * x j))) := by
        apply sumFin_congr
        intro i
        rw [conjugateVector_apply, matrixVector_apply, ← sumFin_mul_left]
      _ = sumFin (fun j => sumFin (fun i => conj (y i) * (A i j * x j))) :=
        sumFin_swap _
      _ = sumFin (fun j => conj (conjugateVector x j * matrixVector A y j)) := by
        apply sumFin_congr
        intro j
        rw [conj_mul, conjugateVector_apply, conj_conj, matrixVector_apply,
          conj_sumFin, ← sumFin_mul_left]
        apply sumFin_congr
        intro i
        rw [conj_mul, ← hA i j]; ring0
  have hQuad : quadraticForm A (vectorOfFn fun i => x i - ⟨t, 0⟩ * y i) =
      quadraticForm A x -
        ⟨t, 0⟩ * dot (conjugateVector x) (matrixVector A y) -
        ⟨t, 0⟩ * dot (conjugateVector y) (matrixVector A x) +
        ⟨t, 0⟩ * ⟨t, 0⟩ * quadraticForm A y := by
    unfold quadraticForm dot
    rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_sub, ← sumFin_sub,
      ← sumFin_add]
    apply sumFin_congr
    intro i
    rw [conjugateVector_apply, vectorOfFn_apply, hmv i]
    have hconjSub : conj (x i - ⟨t, 0⟩ * y i) = conj (x i) - ⟨t, 0⟩ * conj (y i) := by
      have h1 : x i - ⟨t, 0⟩ * y i = x i + -(⟨t, 0⟩ * y i) := by ring0
      rw [h1, conj_add]
      have h2 : conj (-(⟨t, 0⟩ * y i)) = -conj (⟨t, 0⟩ * y i) := by
        apply Gaussian.Basic.ext <;> rfl
      rw [h2, conj_mul, conj_real]; ring0
    rw [hconjSub, conjugateVector_apply, conjugateVector_apply]; ring0
  rw [hQuad, hCross]
  set qx := quadraticForm A x
  set qy := quadraticForm A y
  set c := dot (conjugateVector x) (matrixVector A y)
  change (qx - ⟨t, 0⟩ * c - ⟨t, 0⟩ * conj c + ⟨t, 0⟩ * ⟨t, 0⟩ * qy).re =
    qx.re - 2 * t * c.re + t ^ 2 * qy.re
  change qx.re - (t * c.re - 0 * c.im) - (t * c.re - 0 * (-c.im)) +
      ((t * t - 0 * 0) * qy.re - (t * 0 + 0 * t) * qy.im) =
    qx.re - 2 * t * c.re + t ^ 2 * qy.re
  ring0

/-! ## Elementary Cauchy–Schwarz inequality for bounded PSD Hermitian matrices -/

public section

/-- Algebraic Cauchy–Schwarz bound for bounded positive-semidefinite Hermitian matrices:
if `0 ⪯ A ⪯ a I` (`0 ≤ a`), then `‖A u‖² ≤ a * (u* A u)` for every finite vector `u`,
proved purely over `ℚ(i)` without eigenvalues or square roots. -/
theorem hermitian_psd_sq_le {n : Nat} {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) {a : Rational} (ha : 0 ≤ a)
    (hLower : ∀ v, 0 ≤ (quadraticForm A v).re)
    (hUpper : ∀ v, (quadraticForm A v).re ≤ a * Norm.vector v)
    (u : Data.Vector Canonical n) :
    Norm.vector (matrixVector A u) ≤ a * (quadraticForm A u).re := by
  let x := matrixVector A u
  have hCrossEq : (dot (conjugateVector x) (matrixVector A u)).re =
      Norm.vector x := by
    have h := quadraticForm_gram_re A u
    rw [quadraticForm_gram] at h
    exact h
  have hCubeLe : (quadraticForm A x).re ≤ a * Norm.vector x := hUpper x
  -- For every rational `t`, `0 ≤ (x* A x) - 2 t ‖x‖² + t² (u* A u)`:
  have hQuadPoly : ∀ t : Rational,
      0 ≤ (quadraticForm A x).re - 2 * t * Norm.vector x + t ^ 2 * (quadraticForm A u).re := by
    intro t
    have h := hLower (vectorOfFn fun i => x i - ⟨t, 0⟩ * u i)
    rw [quadraticForm_linear_comb_re hA x u t, hCrossEq] at h
    exact h
  have hAuNn : 0 ≤ (quadraticForm A u).re := hLower u
  have hxNn : 0 ≤ Norm.vector x := Norm.vector_nonnegative x
  by_cases hAuZero : (quadraticForm A u).re = 0
  · -- When `u* A u = 0`, `0 ≤ (x* A x) - 2 t ‖x‖²` for all `t` forces `‖x‖² = 0`!
    by_cases hxZero : Norm.vector x = 0
    · rw [hxZero, hAuZero]
      have h0 : a * (0 : Rational) = 0 := by ring0
      rw [h0]
    · exfalso
      have hxPos : 0 < Norm.vector x := ⟨hxNn, fun hle => hxZero (Basic.le_antisymm _ 0 hle hxNn)⟩
      let t0 : Rational := ((quadraticForm A x).re + 1) / (2 * Norm.vector x)
      have hq := hQuadPoly t0
      rw [hAuZero] at hq
      have h2xPos : 0 < 2 * Norm.vector x := mul_pos_direct (by decide +kernel) hxPos
      have h2xNe : 2 * Norm.vector x ≠ 0 := fun h0 => h2xPos.2 (by rw [h0])
      have hCancel : 2 * t0 * Norm.vector x = (quadraticForm A x).re + 1 := by
        dsimp only [t0]
        rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
        have hre : 2 * (((quadraticForm A x).re + 1) * (2 * Norm.vector x)⁻¹) * Norm.vector x =
            ((quadraticForm A x).re + 1) * ((2 * Norm.vector x)⁻¹ * (2 * Norm.vector x)) := by
          ring0
        rw [hre, Rat.Fraction.Field.inv_mul_cancel _ h2xNe]; ring0
      rw [hCancel] at hq
      have hneg1 : (quadraticForm A x).re - ((quadraticForm A x).re + 1) + t0 ^ 2 * 0 = -1 := by
        ring0
      rw [hneg1] at hq
      exact (by decide +kernel : ¬((0 : Rational) ≤ -1)) hq
  · have hAuPos : 0 < (quadraticForm A u).re :=
      ⟨hAuNn, fun hle => hAuZero (Basic.le_antisymm _ 0 hle hAuNn)⟩
    -- Plug in `t = ‖x‖² / (u* A u)` to get `‖x‖⁴ ≤ (x* A x) * (u* A u) ≤ a * ‖x‖² * (u* A u)`!
    let t0 : Rational := Norm.vector x / (quadraticForm A u).re
    have hq := hQuadPoly t0
    have hClear : (quadraticForm A x).re * (quadraticForm A u).re - Norm.vector x ^ 2 =
        ((quadraticForm A x).re - 2 * t0 * Norm.vector x + t0 ^ 2 * (quadraticForm A u).re) *
          (quadraticForm A u).re := by
      dsimp only [t0]
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have h1 : (Norm.vector x * (quadraticForm A u).re⁻¹) * (quadraticForm A u).re =
          Norm.vector x := by
        have hre : Norm.vector x * (quadraticForm A u).re⁻¹ * (quadraticForm A u).re =
            Norm.vector x * ((quadraticForm A u).re⁻¹ * (quadraticForm A u).re) := by ring0
        rw [hre, Rat.Fraction.Field.inv_mul_cancel _ hAuZero]; ring0
      have h2 : (Norm.vector x * (quadraticForm A u).re⁻¹) ^ 2 * (quadraticForm A u).re ^ 2 =
          Norm.vector x ^ 2 := by
        have hre : (Norm.vector x * (quadraticForm A u).re⁻¹) ^ 2 * (quadraticForm A u).re ^ 2 =
            Norm.vector x ^ 2 * ((quadraticForm A u).re⁻¹ * (quadraticForm A u).re) ^ 2 := by ring0
        rw [hre, Rat.Fraction.Field.inv_mul_cancel _ hAuZero]; ring0
      have hExp :
          ((quadraticForm A x).re -
              2 * (Norm.vector x * (quadraticForm A u).re⁻¹) * Norm.vector x +
              (Norm.vector x * (quadraticForm A u).re⁻¹) ^ 2 * (quadraticForm A u).re) *
            (quadraticForm A u).re =
          (quadraticForm A x).re * (quadraticForm A u).re -
            2 * ((Norm.vector x * (quadraticForm A u).re⁻¹) * (quadraticForm A u).re) *
              Norm.vector x +
            (Norm.vector x * (quadraticForm A u).re⁻¹) ^ 2 * (quadraticForm A u).re ^ 2 := by
        ring0
      rw [hExp, h1, h2]; ring0
    have hCS : Norm.vector x ^ 2 ≤ (quadraticForm A x).re * (quadraticForm A u).re := by
      have hnn := mul_nonneg_direct hq hAuNn
      rw [← hClear] at hnn
      have hadd := add_le_add_right_direct hnn (Norm.vector x ^ 2)
      have hL : (0 : Rational) + Norm.vector x ^ 2 = Norm.vector x ^ 2 := by ring0
      have hR : (quadraticForm A x).re * (quadraticForm A u).re - Norm.vector x ^ 2 +
          Norm.vector x ^ 2 = (quadraticForm A x).re * (quadraticForm A u).re := by ring0
      rw [hL, hR] at hadd
      exact hadd
    have hBound4 : Norm.vector x * Norm.vector x ≤ (a * (quadraticForm A u).re) * Norm.vector x := by
      have h1 := mul_le_mul_of_nonneg_right_direct hCubeLe hAuNn
      have h2 : Norm.vector x * Norm.vector x = Norm.vector x ^ 2 := by ring0
      have h3 : a * Norm.vector x * (quadraticForm A u).re =
          (a * (quadraticForm A u).re) * Norm.vector x := by ring0
      rw [h2, ← h3]
      exact hCS.trans h1
    by_cases hxZero : Norm.vector x = 0
    · rw [hxZero]; exact mul_nonneg_direct ha hAuNn
    · have hxPos : 0 < Norm.vector x := ⟨hxNn, fun hle => hxZero (Basic.le_antisymm _ 0 hle hxNn)⟩
      exact le_of_mul_le_mul_right_direct hBound4 hxPos

/-! ## Roberts rational matrix-sign step and contraction laws -/

/-- Exact rational Roberts step `S' = (1 / 2) (S + S⁻¹)` using a unit-scalar inverse `Sinv`. -/
@[expose] def robertsStep {n : Nat} (S : SquareMatrix Canonical n)
    (Sinv : ScaledInverse S) : SquareMatrix Canonical n :=
  Arithmetic.scale ⟨(1 : Rational) / 2, 0⟩ (Arithmetic.add S Sinv.inverse)

/-- Approximate spectral projection `P(S) = (1 / 2) (I - S)` onto the negative spectrum of `S`. -/
@[expose] def projection {n : Nat} (S : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  Arithmetic.scale ⟨(1 : Rational) / 2, 0⟩ (Arithmetic.add (scaleIdentity 1) (neg S))

/-- The Roberts update of a Hermitian matrix with a unit-scalar inverse is Hermitian. -/
theorem robertsStep_isHermitian {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1) :
    IsHermitian (robertsStep S Sinv) :=
  isHermitian_scale_real _ (isHermitian_add_arith hS (isHermitian_unitInverse hS Sinv hUnit))

/-- The approximate projection `(I - S) / 2` of a Hermitian matrix is Hermitian. -/
theorem projection_isHermitian {n : Nat} {S : SquareMatrix Canonical n} (hS : IsHermitian S) :
    IsHermitian (projection S) :=
  isHermitian_scale_real _ (isHermitian_add_arith (isHermitian_scaleIdentity_real 1) (isHermitian_neg hS))

/-- Exact algebraic Roberts square-defect identity:
`S'² - I = (1 / 4) (S - S⁻¹)²` for `S' = (1 / 2) (S + S⁻¹)`. -/
theorem robertsStep_sq_sub_identity {n : Nat} {S : SquareMatrix Canonical n}
    (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1) :
    Arithmetic.add (mul (robertsStep S Sinv) (robertsStep S Sinv)) (neg (scaleIdentity 1)) =
      Arithmetic.scale ⟨(1 : Rational) / 4, 0⟩
        (mul (Arithmetic.add S (neg Sinv.inverse)) (Arithmetic.add S (neg Sinv.inverse))) := by
  have hLR : mul S Sinv.inverse = scaleIdentity 1 := by rw [Sinv.right_identity, hUnit]
  have hRL : mul Sinv.inverse S = scaleIdentity 1 := by rw [Sinv.left_identity, hUnit]
  have hHalfSq : (⟨(1 : Rational) / 2, 0⟩ : Canonical) * ⟨(1 : Rational) / 2, 0⟩ =
      ⟨(1 : Rational) / 4, 0⟩ := by decide +kernel
  have hL : mul (robertsStep S Sinv) (robertsStep S Sinv) =
      Arithmetic.scale ⟨(1 : Rational) / 4, 0⟩
        (Arithmetic.add (Arithmetic.add (mul S S) (scaleIdentity 1))
          (Arithmetic.add (scaleIdentity 1) (mul Sinv.inverse Sinv.inverse))) := by
    unfold robertsStep
    rw [scale_matrix_mul_left, scale_matrix_mul_right, Arithmetic.mul_add, Arithmetic.add_mul,
      Arithmetic.add_mul, hLR, hRL]
    apply matrix_ext
    intro i j
    rw [scale_matrix_apply, scale_matrix_apply, scale_matrix_apply, ← mul_assoc, hHalfSq]
  have hR : mul (Arithmetic.add S (neg Sinv.inverse)) (Arithmetic.add S (neg Sinv.inverse)) =
      Arithmetic.add (Arithmetic.add (mul S S) (neg (scaleIdentity 1)))
        (Arithmetic.add (neg (scaleIdentity 1)) (mul Sinv.inverse Sinv.inverse)) := by
    rw [Arithmetic.mul_add, Arithmetic.add_mul, Arithmetic.add_mul, neg_matrix_eq_scale,
      scale_matrix_mul_left, scale_matrix_mul_right, scale_matrix_mul_left,
      scale_matrix_mul_right, hLR, hRL]
    apply matrix_ext
    intro i j
    rw [Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.add_apply,
      Arithmetic.add_apply, Arithmetic.add_apply, scale_matrix_apply, scale_matrix_apply,
      scale_matrix_apply, Arithmetic.neg_apply]
    ring0
  rw [hL, hR]
  apply matrix_ext
  intro i j
  rw [Arithmetic.add_apply, Arithmetic.neg_apply, scale_matrix_apply, scale_matrix_apply,
    Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.add_apply,
    Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.neg_apply]
  have h4 : (⟨(1 : Rational) / 4, 0⟩ : Canonical) * (4 : Canonical) = 1 := by decide +kernel
  have hc : (⟨(1 : Rational) / 4, 0⟩ : Canonical) *
        (mul S S i j + scaleIdentity 1 i j + (scaleIdentity 1 i j + mul Sinv.inverse Sinv.inverse i j)) -
      scaleIdentity 1 i j =
      ⟨(1 : Rational) / 4, 0⟩ *
        (mul S S i j + -scaleIdentity 1 i j + (-scaleIdentity 1 i j + mul Sinv.inverse Sinv.inverse i j)) := by
    have h4s : (scaleIdentity 1 i j : Canonical) =
        (⟨(1 : Rational) / 4, 0⟩ : Canonical) * ((4 : Canonical) * scaleIdentity 1 i j) := by
      rw [← mul_assoc, h4, one_mul]
    conv_lhs => rhs; rw [h4s]
    ring0
  exact hc

/-- Exact difference identity: `S' - S = -(1 / 2) (S - S⁻¹)`. -/
theorem robertsStep_sub_self {n : Nat} (S : SquareMatrix Canonical n) (Sinv : ScaledInverse S) :
    Arithmetic.add (robertsStep S Sinv) (neg S) =
      Arithmetic.scale ⟨-((1 : Rational) / 2), 0⟩ (Arithmetic.add S (neg Sinv.inverse)) := by
  apply matrix_ext
  intro i j
  unfold robertsStep
  rw [Arithmetic.add_apply, scale_matrix_apply, Arithmetic.add_apply, Arithmetic.neg_apply,
    scale_matrix_apply, Arithmetic.add_apply, Arithmetic.neg_apply]
  have h2 : (⟨(1 : Rational) / 2, 0⟩ : Canonical) + ⟨(1 : Rational) / 2, 0⟩ = 1 := by decide +kernel
  have hneg : (⟨-((1 : Rational) / 2), 0⟩ : Canonical) = -⟨(1 : Rational) / 2, 0⟩ := by
    decide +kernel
  rw [hneg]
  have hS1 : S i j = (⟨(1 : Rational) / 2, 0⟩ + ⟨(1 : Rational) / 2, 0⟩) * S i j := by
    rw [h2, one_mul]
  conv_lhs => rhs; rw [hS1]
  ring0

/-- Exact quadratic-form equality for `S'² - I`:
`(v* (S'² - I) v).re = (1 / 4) ‖(S - S⁻¹) v‖² = ‖(S' - S) v‖² ≥ 0`. -/
theorem robertsStep_sq_sub_identity_re {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1)
    (v : Data.Vector Canonical n) :
    (quadraticForm (Arithmetic.add (mul (robertsStep S Sinv) (robertsStep S Sinv))
        (neg (scaleIdentity 1))) v).re =
      ((1 : Rational) / 4) * Norm.vector (matrixVector (Arithmetic.add S (neg Sinv.inverse)) v) := by
  rw [robertsStep_sq_sub_identity Sinv hUnit, quadraticForm_scale]
  have hDiffHerm : IsHermitian (Arithmetic.add S (neg Sinv.inverse)) :=
    isHermitian_add_arith hS (isHermitian_neg (isHermitian_unitInverse hS Sinv hUnit))
  have hSq := quadraticForm_hermitian_sq_re hDiffHerm v
  change ((⟨(1 : Rational) / 4, 0⟩ : Canonical) * _).re = _
  change ((1 : Rational) / 4) * (quadraticForm _ v).re - 0 * (quadraticForm _ v).im = _
  rw [hSq]; ring0

/-- The Roberts square defect is always positive semidefinite: `0 ≤ (v* (S'² - I) v).re`. -/
theorem robertsStep_sq_sub_identity_psd {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1)
    (v : Data.Vector Canonical n) :
    0 ≤ (quadraticForm (Arithmetic.add (mul (robertsStep S Sinv) (robertsStep S Sinv))
        (neg (scaleIdentity 1))) v).re := by
  rw [robertsStep_sq_sub_identity_re hS Sinv hUnit v]
  exact mul_nonneg_direct (by decide +kernel) (Norm.vector_nonnegative _)

/-- Exact step-difference norm equality: `‖(S' - S) v‖² = (v* (S'² - I) v).re`. -/
theorem robertsStep_diff_norm {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1)
    (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector (Arithmetic.add (robertsStep S Sinv) (neg S)) v) =
      (quadraticForm (Arithmetic.add (mul (robertsStep S Sinv) (robertsStep S Sinv))
        (neg (scaleIdentity 1))) v).re := by
  rw [robertsStep_sub_self, matrixVector_scale_real_norm, robertsStep_sq_sub_identity_re hS Sinv hUnit v]
  have hq : (-((1 : Rational) / 2)) ^ 2 = (1 : Rational) / 4 := by decide +kernel
  rw [hq]

/-- Every Roberts iterate `S'` has action norm at least `1`: `‖v‖² ≤ ‖S' v‖²`. -/
theorem robertsStep_action_ge_one {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1)
    (v : Data.Vector Canonical n) :
    Norm.vector v ≤ Norm.vector (matrixVector (robertsStep S Sinv) v) := by
  have hpsd := robertsStep_sq_sub_identity_psd hS Sinv hUnit v
  rw [quadraticForm_add, quadraticForm_neg] at hpsd
  have h1 : (quadraticForm (mul (robertsStep S Sinv) (robertsStep S Sinv)) v +
      -quadraticForm (scaleIdentity 1) v).re =
      Norm.vector (matrixVector (robertsStep S Sinv) v) - Norm.vector v := by
    have hsq := quadraticForm_hermitian_sq_re (robertsStep_isHermitian hS Sinv hUnit) v
    have hid := quadraticForm_identity_re v
    change (quadraticForm (mul (robertsStep S Sinv) (robertsStep S Sinv)) v).re +
        -(quadraticForm (scaleIdentity 1) v).re = _
    rw [hsq, hid]; ring0
  rw [h1] at hpsd
  have hadd := add_le_add_right_direct hpsd (Norm.vector v)
  have hL : (0 : Rational) + Norm.vector v = Norm.vector v := by ring0
  have hR : Norm.vector (matrixVector (robertsStep S Sinv) v) - Norm.vector v + Norm.vector v =
      Norm.vector (matrixVector (robertsStep S Sinv) v) := by ring0
  rw [hL, hR] at hadd
  exact hadd

/-- First-step bound from arbitrary gap/upper bounds `d ‖v‖² ≤ ‖S v‖² ≤ m ‖v‖²` (`0 < d`):
`(v* (S'² - I) v).re ≤ ((m + d⁻¹ - 2) / 4) * ‖v‖²`. -/
theorem robertsStep_initial_bound {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1)
    {d m : Rational} (hd : 0 < d)
    (hLower : ∀ v, d * Norm.vector v ≤ Norm.vector (matrixVector S v))
    (hUpper : ∀ v, Norm.vector (matrixVector S v) ≤ m * Norm.vector v)
    (v : Data.Vector Canonical n) :
    (quadraticForm (Arithmetic.add (mul (robertsStep S Sinv) (robertsStep S Sinv))
        (neg (scaleIdentity 1))) v).re ≤
      ((m + d⁻¹ - 2) / 4) * Norm.vector v := by
  rw [robertsStep_sq_sub_identity_re hS Sinv hUnit v]
  -- Expand `‖(S - S⁻¹) v‖² = ‖S v‖² - 2 ‖v‖² + ‖S⁻¹ v‖²`:
  have hInvHerm := isHermitian_unitInverse hS Sinv hUnit
  have hExpand : Norm.vector (matrixVector (Arithmetic.add S (neg Sinv.inverse)) v) =
      Norm.vector (matrixVector S v) - 2 * Norm.vector v +
        Norm.vector (matrixVector Sinv.inverse v) := by
    have hDiffHerm := isHermitian_add_arith hS (isHermitian_neg hInvHerm)
    rw [← quadraticForm_hermitian_sq_re hDiffHerm v]
    have hSqEq : mul (Arithmetic.add S (neg Sinv.inverse)) (Arithmetic.add S (neg Sinv.inverse)) =
        Arithmetic.add (Arithmetic.add (mul S S) (neg (scaleIdentity 1)))
          (Arithmetic.add (neg (scaleIdentity 1)) (mul Sinv.inverse Sinv.inverse)) := by
      have hLR : mul S Sinv.inverse = scaleIdentity 1 := by rw [Sinv.right_identity, hUnit]
      have hRL : mul Sinv.inverse S = scaleIdentity 1 := by rw [Sinv.left_identity, hUnit]
      rw [Arithmetic.mul_add, Arithmetic.add_mul, Arithmetic.add_mul, neg_matrix_eq_scale,
        scale_matrix_mul_left, scale_matrix_mul_right, scale_matrix_mul_left,
        scale_matrix_mul_right, hLR, hRL]
      apply matrix_ext
      intro i j
      rw [Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.add_apply, Arithmetic.add_apply,
        Arithmetic.add_apply, Arithmetic.add_apply, scale_matrix_apply, scale_matrix_apply,
        scale_matrix_apply, Arithmetic.neg_apply]
      ring0
    rw [hSqEq, quadraticForm_add, quadraticForm_add, quadraticForm_add, quadraticForm_neg]
    have h1 := quadraticForm_hermitian_sq_re hS v
    have h2 := quadraticForm_hermitian_sq_re hInvHerm v
    have h3 := quadraticForm_identity_re v
    change ((quadraticForm (mul S S) v).re + -(quadraticForm (scaleIdentity 1) v).re) +
        (-(quadraticForm (scaleIdentity 1) v).re +
          (quadraticForm (mul Sinv.inverse Sinv.inverse) v).re) = _
    rw [h1, h2, h3]; ring0
  -- Bound `‖S⁻¹ v‖² ≤ d⁻¹ ‖v‖²` using `d ‖S⁻¹ v‖² ≤ ‖S (S⁻¹ v)‖² = ‖v‖²`:
  have hInvBound : Norm.vector (matrixVector Sinv.inverse v) ≤ d⁻¹ * Norm.vector v := by
    have hSinvV : matrixVector S (matrixVector Sinv.inverse v) = v := by
      rw [← matrixVector_mul, Sinv.right_identity, hUnit]
      apply Data.Vector.Basic.vector_ext
      intro i
      rw [matrixVector_scaleIdentity, vectorOfFn_apply, one_mul]
    have hL := hLower (matrixVector Sinv.inverse v)
    rw [hSinvV] at hL
    have hScaled := mul_le_mul_of_nonneg_left_direct hL (inv_pos_direct hd).1
    have hdNe : d ≠ 0 := fun h0 => hd.2 (by rw [h0])
    have hCancel : d⁻¹ * (d * Norm.vector (matrixVector Sinv.inverse v)) =
        Norm.vector (matrixVector Sinv.inverse v) := by
      have hre : d⁻¹ * (d * Norm.vector (matrixVector Sinv.inverse v)) =
          (d⁻¹ * d) * Norm.vector (matrixVector Sinv.inverse v) := by ring0
      rw [hre, Rat.Fraction.Field.inv_mul_cancel _ hdNe]; ring0
    rw [hCancel] at hScaled
    exact hScaled
  have hSumLe : Norm.vector (matrixVector (Arithmetic.add S (neg Sinv.inverse)) v) ≤
      (m + d⁻¹ - 2) * Norm.vector v := by
    rw [hExpand]
    have h1 := hUpper v
    have h2 := add_le_add_direct h1 hInvBound
    have h3 := add_le_add_right_direct h2 (-(2 * Norm.vector v))
    have hL : Norm.vector (matrixVector S v) + Norm.vector (matrixVector Sinv.inverse v) +
        -(2 * Norm.vector v) =
        Norm.vector (matrixVector S v) - 2 * Norm.vector v +
          Norm.vector (matrixVector Sinv.inverse v) := by ring0
    have hR : m * Norm.vector v + d⁻¹ * Norm.vector v + -(2 * Norm.vector v) =
        (m + d⁻¹ - 2) * Norm.vector v := by ring0
    rw [hL, hR] at h3
    exact h3
  have hMul := mul_le_mul_of_nonneg_left_direct hSumLe (by decide +kernel : (0 : Rational) ≤ 1 / 4)
  have hEqR : ((1 : Rational) / 4) * ((m + d⁻¹ - 2) * Norm.vector v) =
      ((m + d⁻¹ - 2) / 4) * Norm.vector v := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]; ring0
  rw [hEqR] at hMul
  exact hMul

/-- Sharp Roberts rational contraction law:
if `0 ⪯ S² - I ⪯ a I` (`0 ≤ a`), then `0 ⪯ S'² - I ⪯ (a² / (4 (1 + a))) I`,
yielding strict geometric factor `1 / 4` decay when `a ≥ 1` and quadratic decay once `a < 1`. -/
theorem robertsStep_contraction {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1)
    {a : Rational} (ha : 0 ≤ a)
    (hLower : ∀ v, 0 ≤ (quadraticForm (Arithmetic.add (mul S S) (neg (scaleIdentity 1))) v).re)
    (hUpper : ∀ v, (quadraticForm (Arithmetic.add (mul S S) (neg (scaleIdentity 1))) v).re ≤
      a * Norm.vector v)
    (v : Data.Vector Canonical n) :
    (quadraticForm (Arithmetic.add (mul (robertsStep S Sinv) (robertsStep S Sinv))
        (neg (scaleIdentity 1))) v).re ≤
      (a ^ 2 / (4 * (1 + a))) * Norm.vector v := by
  let A := Arithmetic.add (mul S S) (neg (scaleIdentity 1))
  have hAHerm : IsHermitian A :=
    isHermitian_add_arith (isHermitian_sq hS) (isHermitian_neg (isHermitian_scaleIdentity_real 1))
  let u := matrixVector Sinv.inverse v
  -- Algebraic identity `(S - S⁻¹) v = (S² - I) u`:
  have hActionEq : matrixVector (Arithmetic.add S (neg Sinv.inverse)) v = matrixVector A u := by
    have hMat : mul A Sinv.inverse = Arithmetic.add S (neg Sinv.inverse) := by
      dsimp only [A]
      rw [Arithmetic.add_mul, Multiplication.mul_assoc, Sinv.right_identity, hUnit,
        mul_identity_right, neg_matrix_eq_scale, scale_matrix_mul_left, mul_identity_left,
        ← neg_matrix_eq_scale]
    dsimp only [u]
    rw [← matrixVector_mul, hMat]
  -- Norm identity `‖v‖² = ‖S u‖² = ‖u‖² + (u* A u).re`:
  have hNormV : Norm.vector v = Norm.vector u + (quadraticForm A u).re := by
    have hSu : matrixVector S u = v := by
      dsimp only [u]
      rw [← matrixVector_mul, Sinv.right_identity, hUnit]
      apply Data.Vector.Basic.vector_ext
      intro i
      rw [matrixVector_scaleIdentity, vectorOfFn_apply, one_mul]
    rw [← hSu, ← quadraticForm_hermitian_sq_re hS u]
    dsimp only [A]
    rw [quadraticForm_add, quadraticForm_neg]
    have hid := quadraticForm_identity_re u
    change (quadraticForm (mul S S) u).re =
      Norm.vector u + ((quadraticForm (mul S S) u).re + -(quadraticForm (scaleIdentity 1) u).re)
    rw [hid]; ring0
  -- Step 1: `‖A u‖² ≤ a * (u* A u).re` by `hermitian_psd_sq_le`!
  have hSqLe : Norm.vector (matrixVector A u) ≤ a * (quadraticForm A u).re :=
    hermitian_psd_sq_le hAHerm ha hLower hUpper u
  -- Step 2: `(1 + a) * (u* A u).re ≤ a * ‖v‖²`!
  have hQuadRatio : (1 + a) * (quadraticForm A u).re ≤ a * Norm.vector v := by
    have h1 := hUpper u
    have h2 := add_le_add_right_direct h1 (a * (quadraticForm A u).re)
    have hL : (quadraticForm A u).re + a * (quadraticForm A u).re =
        (1 + a) * (quadraticForm A u).re := by ring0
    have hR : a * Norm.vector u + a * (quadraticForm A u).re = a * Norm.vector v := by
      rw [hNormV]; ring0
    rw [hL, hR] at h2
    exact h2
  -- Combine Step 1 and Step 2:
  have h1aPos : 0 < 1 + a := add_pos_of_pos_of_nonneg_direct (by decide +kernel) ha
  have hDenPos : 0 < 4 * (1 + a) := mul_pos_direct (by decide +kernel) h1aPos
  have hDenNe : 4 * (1 + a) ≠ 0 := fun h0 => hDenPos.2 (by rw [h0])
  rw [robertsStep_sq_sub_identity_re hS Sinv hUnit v, hActionEq]
  have hProd1 := mul_le_mul_of_nonneg_left_direct hSqLe
    (mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 4) h1aPos.1)
  have hProd2 := mul_le_mul_of_nonneg_left_direct hQuadRatio ha
  have hStep : (1 + a) * (((1 : Rational) / 4) * Norm.vector (matrixVector A u)) ≤
      ((1 : Rational) / 4) * (a ^ 2 * Norm.vector v) := by
    have hA1 : (1 + a) * (((1 : Rational) / 4) * Norm.vector (matrixVector A u)) =
        (((1 : Rational) / 4) * (1 + a)) * Norm.vector (matrixVector A u) := by ring0
    have hA2 : (((1 : Rational) / 4) * (1 + a)) * (a * (quadraticForm A u).re) =
        ((1 : Rational) / 4) * (a * ((1 + a) * (quadraticForm A u).re)) := by ring0
    have hA3 : ((1 : Rational) / 4) * (a * (a * Norm.vector v)) =
        ((1 : Rational) / 4) * (a ^ 2 * Norm.vector v) := by ring0
    rw [hA1]
    apply hProd1.trans
    rw [hA2, ← hA3]
    exact mul_le_mul_of_nonneg_left_direct hProd2 (by decide +kernel : (0 : Rational) ≤ 1 / 4)
  have hScale := mul_le_mul_of_nonneg_left_direct hStep (inv_pos_direct h1aPos).1
  have h1aNe : 1 + a ≠ 0 := fun h0 => h1aPos.2 (by rw [h0])
  have hCanL : (1 + a)⁻¹ * ((1 + a) * (((1 : Rational) / 4) * Norm.vector (matrixVector A u))) =
      ((1 : Rational) / 4) * Norm.vector (matrixVector A u) := by
    have hre : (1 + a)⁻¹ * ((1 + a) * (((1 : Rational) / 4) * Norm.vector (matrixVector A u))) =
        ((1 + a)⁻¹ * (1 + a)) * (((1 : Rational) / 4) * Norm.vector (matrixVector A u)) := by ring0
    rw [hre, Rat.Fraction.Field.inv_mul_cancel _ h1aNe]; ring0
  have hCanR : (1 + a)⁻¹ * (((1 : Rational) / 4) * (a ^ 2 * Norm.vector v)) =
      (a ^ 2 / (4 * (1 + a))) * Norm.vector v := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    have hInvMul : (4 * (1 + a))⁻¹ = (4 : Rational)⁻¹ * (1 + a)⁻¹ := by
      have h4Ne : (4 : Rational) ≠ 0 := by decide +kernel
      apply Rat.Fraction.Field.mul_right_cancel_of_ne hDenNe
      have h1 : (4 * (1 + a))⁻¹ * (4 * (1 + a)) = 1 := Rat.Fraction.Field.inv_mul_cancel _ hDenNe
      have h2 : (4 : Rational)⁻¹ * (1 + a)⁻¹ * (4 * (1 + a)) =
          ((4 : Rational)⁻¹ * 4) * ((1 + a)⁻¹ * (1 + a)) := by ring0
      rw [h1, h2, Rat.Fraction.Field.inv_mul_cancel _ h4Ne, Rat.Fraction.Field.inv_mul_cancel _ h1aNe]
      ring0
    rw [hInvMul]; ring0
  rw [hCanL, hCanR] at hScale
  exact hScale

/-- Exact idempotency defect of `P(S) = (I - S) / 2`: `P² - P = (1 / 4) (S² - I)`. -/
theorem projection_idempotent_defect {n : Nat} (S : SquareMatrix Canonical n) :
    Arithmetic.add (mul (projection S) (projection S)) (neg (projection S)) =
      Arithmetic.scale ⟨(1 : Rational) / 4, 0⟩
        (Arithmetic.add (mul S S) (neg (scaleIdentity 1))) := by
  unfold projection
  rw [scale_matrix_mul_left, scale_matrix_mul_right, Arithmetic.mul_add, Arithmetic.add_mul,
    Arithmetic.add_mul, mul_identity_left, neg_matrix_eq_scale, scale_matrix_mul_left,
    scale_matrix_mul_right, scale_matrix_mul_left, scale_matrix_mul_right,
    mul_identity_left, mul_identity_right]
  apply matrix_ext
  intro i j
  rw [Arithmetic.add_apply, scale_matrix_apply, scale_matrix_apply, Arithmetic.add_apply,
    Arithmetic.add_apply, Arithmetic.add_apply, scale_matrix_apply, scale_matrix_apply,
    scale_matrix_apply, Arithmetic.neg_apply, scale_matrix_apply, Arithmetic.add_apply,
    scale_matrix_apply, scale_matrix_apply, Arithmetic.add_apply, Arithmetic.neg_apply]
  have h1 : (⟨(1 : Rational) / 2, 0⟩ : Canonical) * ⟨(1 : Rational) / 2, 0⟩ =
      ⟨(1 : Rational) / 4, 0⟩ := by decide +kernel
  have h2 : (⟨(1 : Rational) / 2, 0⟩ : Canonical) =
      ⟨(1 : Rational) / 4, 0⟩ * (2 : Canonical) := by decide +kernel
  rw [← mul_assoc, h1]
  conv_lhs => rhs; rw [h2]
  ring0

/-- Projection step-difference norm equality: `‖(P(S') - P(S)) v‖² = (1 / 4) (v* (S'² - I) v).re`. -/
theorem projection_step_diff_norm {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1)
    (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector
        (Arithmetic.add (projection (robertsStep S Sinv)) (neg (projection S))) v) =
      ((1 : Rational) / 4) *
        (quadraticForm (Arithmetic.add (mul (robertsStep S Sinv) (robertsStep S Sinv))
          (neg (scaleIdentity 1))) v).re := by
  have hEq : Arithmetic.add (projection (robertsStep S Sinv)) (neg (projection S)) =
      Arithmetic.scale ⟨-((1 : Rational) / 2), 0⟩
        (Arithmetic.add (robertsStep S Sinv) (neg S)) := by
    apply matrix_ext
    intro i j
    unfold projection
    rw [Arithmetic.add_apply, scale_matrix_apply, Arithmetic.add_apply, Arithmetic.neg_apply,
      Arithmetic.neg_apply, scale_matrix_apply, Arithmetic.add_apply, Arithmetic.neg_apply,
      scale_matrix_apply, Arithmetic.add_apply, Arithmetic.neg_apply]
    have hneg : (⟨-((1 : Rational) / 2), 0⟩ : Canonical) = -⟨(1 : Rational) / 2, 0⟩ := by
      decide +kernel
    rw [hneg]; ring0
  rw [hEq, matrixVector_scale_real_norm, robertsStep_diff_norm hS Sinv hUnit v]
  have hq : (-((1 : Rational) / 2)) ^ 2 = (1 : Rational) / 4 := by decide +kernel
  rw [hq]

/-! ## Certified invertible Hermitian inversion from action gap -/

/-- A Hermitian matrix with positive action gap cannot have a zero diagonal entry in its
congruence diagonalization. -/
theorem actionGap_diagonal_ne_zero {n : Nat} {S : SquareMatrix Canonical n}
    (diag : Diagonalization S) {δ : Rational} (hδ : 0 < δ)
    (hGap : ∀ v, δ * Norm.vector v ≤ Norm.vector (matrixVector S v))
    (idx : Fin n) (hzero : diag.diagonal idx idx = 0) : False := by
  let vec := diag.coordinateVector idx
  have hker : matrixVector S vec = vectorOfFn (fun _ => 0) :=
    diag.matrix_coordinateVector_zero idx hzero
  have hnz : vec ≠ vectorOfFn (fun _ => 0) :=
    diag.coordinateVector_ne_zero idx
  have hNormZero : Norm.vector (matrixVector S vec) = 0 := by
    rw [hker, Norm.vector_ofFn]
    exact (sumFin_congr (fun _ => Gaussian.Norm.Basic.normSq_zero)).trans sumFin_zero
  have hBound := hGap vec
  rw [hNormZero] at hBound
  have hVecLe : Norm.vector vec ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left_direct hBound (inv_pos_direct hδ).1
    have hδNe : δ ≠ 0 := fun h0 => hδ.2 (by rw [h0])
    have hL : δ⁻¹ * (δ * Norm.vector vec) = Norm.vector vec := by
      have hre : δ⁻¹ * (δ * Norm.vector vec) = (δ⁻¹ * δ) * Norm.vector vec := by ring0
      rw [hre, Rat.Fraction.Field.inv_mul_cancel _ hδNe]; ring0
    have hR : δ⁻¹ * (0 : Rational) = 0 := by ring0
    rw [hL, hR] at h; exact h
  have hVecZero : Norm.vector vec = 0 :=
    Basic.le_antisymm _ 0 hVecLe (Norm.vector_nonnegative vec)
  apply hnz
  apply Data.Vector.Basic.vector_ext
  intro i
  rw [vectorOfFn_apply]
  have hCoord := Norm.coordinate_le_vector vec i
  rw [hVecZero] at hCoord
  have hSq0 : Gaussian.Norm.Basic.normSq (vec i) = 0 :=
    Basic.le_antisymm _ 0 hCoord (Gaussian.Norm.Basic.normSq_nonneg (vec i))
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at hSq0
  by_cases hne : vec i = 0
  · exact hne
  · exfalso
    have hreSq : 0 ≤ (vec i).re ^ 2 := sq_nonneg_direct (vec i).re
    have himSq : 0 ≤ (vec i).im ^ 2 := sq_nonneg_direct (vec i).im
    have hsum0 : (vec i).re ^ 2 + (vec i).im ^ 2 = 0 := by
      unfold Canonical.normSq at hSq0
      have h : (vec i).re ^ 2 + (vec i).im ^ 2 = (vec i).re * (vec i).re + (vec i).im * (vec i).im := by
        ring0
      rw [h]; exact hSq0
    have hre0 : (vec i).re = 0 := by
      have hle : (vec i).re ^ 2 ≤ 0 := by
        have h := add_le_add_right_direct himSq ((vec i).re ^ 2)
        have hL : (0 : Rational) + (vec i).re ^ 2 = (vec i).re ^ 2 := by ring0
        have hR : (vec i).im ^ 2 + (vec i).re ^ 2 = (vec i).re ^ 2 + (vec i).im ^ 2 := by ring0
        rw [hL, hR, hsum0] at h; exact h
      have hsq : (vec i).re * (vec i).re = 0 := by
        have h := Basic.le_antisymm _ 0 hle hreSq
        have heq : (vec i).re * (vec i).re = (vec i).re ^ 2 := by ring0
        rw [heq]; exact h
      by_cases h0 : (vec i).re = 0
      · exact h0
      · exact False.elim (h0 (Rat.Fraction.Field.mul_right_cancel_of_ne h0 (hsq.trans (zero_mul _).symm)))
    have him0 : (vec i).im = 0 := by
      rw [hre0] at hsum0
      have hsq : (vec i).im * (vec i).im = 0 := by
        have h : (0 : Rational) ^ 2 + (vec i).im ^ 2 = (vec i).im * (vec i).im := by ring0
        rw [← h]; exact hsum0
      by_cases h0 : (vec i).im = 0
      · exact h0
      · exact False.elim (h0 (Rat.Fraction.Field.mul_right_cancel_of_ne h0 (hsq.trans (zero_mul _).symm)))
    exact hne (Gaussian.Basic.ext hre0 him0)

/-- Construct a unit-scalar two-sided inverse of any Hermitian matrix with positive action gap,
via Hermitian congruence diagonalization. -/
@[expose] def invertOfActionGap {n : Nat} (S : SquareMatrix Canonical n)
    (hS : IsHermitian S) {δ : Rational} (hδ : 0 < δ)
    (hGap : ∀ v, δ * Norm.vector v ≤ Norm.vector (matrixVector S v)) :
    { inv : ScaledInverse S // inv.scalar = 1 } :=
  let diag := Diagonalization.build S hS
  match diag.prepareInverse with
  | .invertible clear => clear.inverse
  | .singular idx hzero => False.elim (actionGap_diagonal_ne_zero diag hδ hGap idx hzero)

/-! ## Executable certified Roberts sign iterator -/

set_option genInjectivity false in
/-- Certified Roberts sign-iteration state at depth `k ≥ 1`, retaining the exact rational
Hermitian matrix `S`, its rational square-defect upper bound `a ≥ 0` (`0 ⪯ S² - I ⪯ a I`),
and the approximate spectral projection `P = (I - S) / 2`. -/
structure CertifiedIterate (n : Nat) where
  /-- Current rational Hermitian sign-iterate matrix `S_k`. -/
  matrix : SquareMatrix Canonical n
  /-- Exact Hermiticity certificate for `S_k`. -/
  isHermitian : IsHermitian matrix
  /-- Certified nonnegative rational upper bound on `S_k² - I`. -/
  errorBound : Rational
  /-- Nonnegativity of `errorBound`. -/
  errorBound_nonneg : 0 ≤ errorBound
  /-- `0 ⪯ S_k² - I` (guaranteed for every `k ≥ 1`). -/
  sq_sub_id_psd :
    ∀ v, 0 ≤ (quadraticForm (Arithmetic.add (mul matrix matrix) (neg (scaleIdentity 1))) v).re
  /-- `S_k² - I ⪯ errorBound * I`. -/
  sq_sub_id_upper :
    ∀ v, (quadraticForm (Arithmetic.add (mul matrix matrix) (neg (scaleIdentity 1))) v).re ≤
      errorBound * Norm.vector v

constructive_injectivity CertifiedIterate

/-- The contracted Roberts bound `a² / (4 (1 + a))` is nonnegative for `a ≥ 0`. -/
theorem contractedBound_nonneg {a : Rational} (ha : 0 ≤ a) :
    0 ≤ a ^ 2 / (4 * (1 + a)) := by
  rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
  have hden : 0 < 4 * (1 + a) :=
    mul_pos_direct (by decide +kernel) (add_pos_of_pos_of_nonneg_direct (by decide +kernel) ha)
  exact mul_nonneg_direct (sq_nonneg_direct a) (inv_pos_direct hden).1

namespace CertifiedIterate

/-- Approximate occupied spectral projection `P = (I - S) / 2`. -/
@[expose] def proj {n : Nat} (it : CertifiedIterate n) : SquareMatrix Canonical n :=
  projection it.matrix

/-- Every `CertifiedIterate` has action norm at least `1`. -/
theorem action_ge_one {n : Nat} (it : CertifiedIterate n) (v : Data.Vector Canonical n) :
    Norm.vector v ≤ Norm.vector (matrixVector it.matrix v) := by
  have hpsd := it.sq_sub_id_psd v
  rw [quadraticForm_add, quadraticForm_neg] at hpsd
  have h1 : (quadraticForm (mul it.matrix it.matrix) v +
      -quadraticForm (scaleIdentity 1) v).re =
      Norm.vector (matrixVector it.matrix v) - Norm.vector v := by
    have hsq := quadraticForm_hermitian_sq_re it.isHermitian v
    have hid := quadraticForm_identity_re v
    change (quadraticForm (mul it.matrix it.matrix) v).re +
        -(quadraticForm (scaleIdentity 1) v).re = _
    rw [hsq, hid]; ring0
  rw [h1] at hpsd
  have hadd := add_le_add_right_direct hpsd (Norm.vector v)
  have hL : (0 : Rational) + Norm.vector v = Norm.vector v := by ring0
  have hR : Norm.vector (matrixVector it.matrix v) - Norm.vector v + Norm.vector v =
      Norm.vector (matrixVector it.matrix v) := by ring0
  rw [hL, hR] at hadd
  exact hadd

/-- Action gap `1 * ‖v‖² ≤ ‖S v‖²` for a `CertifiedIterate`. -/
theorem action_gap_one {n : Nat} (it : CertifiedIterate n) (v : Data.Vector Canonical n) :
    (1 : Rational) * Norm.vector v ≤ Norm.vector (matrixVector it.matrix v) := by
  rw [one_mul]; exact it.action_ge_one v

/-- Advance a certified iterate by one exact rational Roberts step, contracting `a ↦ a² / (4 (1 + a))`. -/
@[expose] def step {n : Nat} (it : CertifiedIterate n) : CertifiedIterate n :=
  let inv := invertOfActionGap it.matrix it.isHermitian
    (by decide +kernel : (0 : Rational) < 1) it.action_gap_one
  { matrix := robertsStep it.matrix inv.val
    isHermitian := robertsStep_isHermitian it.isHermitian inv.val inv.property
    errorBound := it.errorBound ^ 2 / (4 * (1 + it.errorBound))
    errorBound_nonneg := contractedBound_nonneg it.errorBound_nonneg
    sq_sub_id_psd := robertsStep_sq_sub_identity_psd it.isHermitian inv.val inv.property
    sq_sub_id_upper := robertsStep_contraction it.isHermitian inv.val inv.property
      it.errorBound_nonneg it.sq_sub_id_psd it.sq_sub_id_upper }

/-- Repeat `steps` exact Roberts contractions from a `CertifiedIterate`. -/
@[expose] def iterateFrom {n : Nat} : Nat → CertifiedIterate n → CertifiedIterate n
  | 0, it => it
  | k + 1, it => iterateFrom k it.step

end CertifiedIterate

/-- Real scalar multiple of a Hermitian matrix remains Hermitian. -/
theorem scale_real_isHermitian {n : Nat} (r : Rational) {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) : IsHermitian (Arithmetic.scale ⟨r, 0⟩ H) :=
  isHermitian_scale_real r hH

/-- Positivity of `d * (c⁻¹ * c⁻¹)` for `c > 0` and `d > 0`. -/
theorem scaled_gap_pos {c d : Rational} (hc : 0 < c) (hd : 0 < d) : 0 < d * (c⁻¹ * c⁻¹) :=
  mul_pos_direct hd (mul_pos_direct (inv_pos_direct hc) (inv_pos_direct hc))

/-- Scaling `H` by `c⁻¹` scales its squared action gap by `c⁻¹ * c⁻¹`. -/
theorem scaled_action_lower {n : Nat} (H : SquareMatrix Canonical n) {c d : Rational}
    (hLower : ∀ v, d * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (v : Data.Vector Canonical n) :
    (d * (c⁻¹ * c⁻¹)) * Norm.vector v ≤
      Norm.vector (matrixVector (Arithmetic.scale ⟨c⁻¹, 0⟩ H) v) := by
  have hcInvSqNn : 0 ≤ c⁻¹ * c⁻¹ := by
    have h := sq_nonneg_direct c⁻¹
    have heq : c⁻¹ ^ 2 = c⁻¹ * c⁻¹ := by ring0
    rw [heq] at h; exact h
  rw [matrixVector_scale_real_norm]
  have h := mul_le_mul_of_nonneg_left_direct (hLower v) hcInvSqNn
  have hre : (c⁻¹ * c⁻¹) * (d * Norm.vector v) = (d * (c⁻¹ * c⁻¹)) * Norm.vector v := by ring0
  have hsq : c⁻¹ ^ 2 = c⁻¹ * c⁻¹ := by ring0
  rw [hre] at h; rw [hsq]; exact h

/-- Scaling `H` by `c⁻¹` scales its squared action upper bound by `c⁻¹ * c⁻¹`. -/
theorem scaled_action_upper {n : Nat} (H : SquareMatrix Canonical n) {c m : Rational}
    (hUpper : ∀ v, Norm.vector (matrixVector H v) ≤ m * Norm.vector v)
    (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector (Arithmetic.scale ⟨c⁻¹, 0⟩ H) v) ≤
      (m * (c⁻¹ * c⁻¹)) * Norm.vector v := by
  have hcInvSqNn : 0 ≤ c⁻¹ * c⁻¹ := by
    have h := sq_nonneg_direct c⁻¹
    have heq : c⁻¹ ^ 2 = c⁻¹ * c⁻¹ := by ring0
    rw [heq] at h; exact h
  rw [matrixVector_scale_real_norm]
  have h := mul_le_mul_of_nonneg_left_direct (hUpper v) hcInvSqNn
  have hre : (c⁻¹ * c⁻¹) * (m * Norm.vector v) = (m * (c⁻¹ * c⁻¹)) * Norm.vector v := by ring0
  have hsq : c⁻¹ ^ 2 = c⁻¹ * c⁻¹ := by ring0
  rw [hre] at h; rw [hsq]; exact h

/-- Nonnegative clamping `max 0 x` on rationals. -/
@[expose] def clampNonneg (x : Rational) : Rational := if 0 ≤ x then x else 0

/-- `clampNonneg x` is always nonnegative. -/
theorem clampNonneg_nonneg (x : Rational) : 0 ≤ clampNonneg x := by
  unfold clampNonneg
  by_cases hle : 0 ≤ x
  · rw [ite_eq_left hle]; exact hle
  · rw [ite_eq_right hle]

/-- `x ≤ clampNonneg x` for every rational `x`. -/
theorem le_clampNonneg (x : Rational) : x ≤ clampNonneg x := by
  unfold clampNonneg
  by_cases hle : 0 ≤ x
  · rw [ite_eq_left hle]
  · rw [ite_eq_right hle]
    cases Basic.le_total x 0 with
    | inl h => exact h
    | inr h => exact False.elim (hle h)

/-- Clamped initial Roberts defect bound. -/
theorem initial_bound_clamped {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) (Sinv : ScaledInverse S) (hUnit : Sinv.scalar = 1)
    {d m : Rational} (hd : 0 < d)
    (hLower : ∀ v, d * Norm.vector v ≤ Norm.vector (matrixVector S v))
    (hUpper : ∀ v, Norm.vector (matrixVector S v) ≤ m * Norm.vector v)
    (v : Data.Vector Canonical n) :
    (quadraticForm (Arithmetic.add (mul (robertsStep S Sinv) (robertsStep S Sinv))
        (neg (scaleIdentity 1))) v).re ≤
      clampNonneg ((m + d⁻¹ - 2) / 4) * Norm.vector v :=
  (robertsStep_initial_bound hS Sinv hUnit hd hLower hUpper v).trans
    (mul_le_mul_of_nonneg_right_direct (le_clampNonneg _) (Norm.vector_nonnegative v))

/-- Initialize a certified Roberts iterate at depth `extraSteps + 1` from any Hermitian matrix `H`
with gap/upper bounds `d ‖v‖² ≤ ‖H v‖² ≤ m ‖v‖²` (`0 < d`, `0 < c` scale factor). -/
@[expose] def iterate {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H)
    {c d m : Rational} (hc : 0 < c) (hd : 0 < d)
    (hLower : ∀ v, d * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (hUpper : ∀ v, Norm.vector (matrixVector H v) ≤ m * Norm.vector v)
    (extraSteps : Nat) : CertifiedIterate n :=
  let S0 := Arithmetic.scale ⟨c⁻¹, 0⟩ H
  let inv0 := invertOfActionGap S0 (scale_real_isHermitian c⁻¹ hH)
    (δ := d * (c⁻¹ * c⁻¹)) (scaled_gap_pos hc hd) (scaled_action_lower H hLower)
  let init : CertifiedIterate n :=
    { matrix := robertsStep S0 inv0.val
      isHermitian := robertsStep_isHermitian (scale_real_isHermitian c⁻¹ hH) inv0.val inv0.property
      errorBound := clampNonneg ((m * (c⁻¹ * c⁻¹) + (d * (c⁻¹ * c⁻¹))⁻¹ - 2) / 4)
      errorBound_nonneg := clampNonneg_nonneg _
      sq_sub_id_psd :=
        robertsStep_sq_sub_identity_psd (scale_real_isHermitian c⁻¹ hH) inv0.val inv0.property
      sq_sub_id_upper :=
        initial_bound_clamped (scale_real_isHermitian c⁻¹ hH) inv0.val inv0.property
          (d := d * (c⁻¹ * c⁻¹)) (m := m * (c⁻¹ * c⁻¹))
          (scaled_gap_pos hc hd) (scaled_action_lower H hLower)
          (scaled_action_upper H hUpper) }
  init.iterateFrom extraSteps

/-! ## Certified low-height rational rounding for Hermitian matrices -/

/-- Round a rational number to the nearest multiple of `1 / denom` (`0 < denom`). -/
@[expose] def roundRational (denom : Nat) (hD : 0 < denom) (q : Rational) : Rational :=
  let numScaled : Int := (2 * q.num * (denom : Int) + (q.den : Int)) / (2 * (q.den : Int))
  normalize ⟨numScaled, denom, hD⟩

/-- Round a Gaussian rational componentwise to denominator `denom`. -/
@[expose] def roundCanonical (denom : Nat) (hD : 0 < denom) (z : Canonical) : Canonical :=
  ⟨roundRational denom hD z.re, roundRational denom hD z.im⟩

/-- Round a Gaussian matrix to denominator `denom` and symmetrize `(R + R*) / 2`
so the output is guaranteed strictly Hermitian while keeping bit-height bounded. -/
@[expose] def roundHermitian {n : Nat} (denom : Nat) (hD : 0 < denom)
    (S : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  let R : SquareMatrix Canonical n := matrixOfFn fun i j => roundCanonical denom hD (S i j)
  Arithmetic.scale ⟨(1 : Rational) / 2, 0⟩ (Arithmetic.add R (adjoint R))

/-- `roundHermitian` always produces an exact Hermitian matrix. -/
theorem roundHermitian_isHermitian {n : Nat} (denom : Nat) (hD : 0 < denom)
    (S : SquareMatrix Canonical n) : IsHermitian (roundHermitian denom hD S) := by
  unfold roundHermitian
  apply isHermitian_scale_real
  intro i j
  rw [Arithmetic.add_apply, Arithmetic.add_apply, adjoint_apply, adjoint_apply, conj_add, conj_conj]
  ring0

/-- Exact operator-action error certificate for any Hermitian rounding `S̃ = roundHermitian denom hD S`:
`‖(S̃ - S) v‖² ≤ (n : Rational) * Norm.matrix (S̃ - S) * ‖v‖²`. -/
theorem roundHermitian_error_bound {n : Nat} (denom : Nat) (hD : 0 < denom)
    (S : SquareMatrix Canonical n) (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector (Arithmetic.add (roundHermitian denom hD S) (neg S)) v) ≤
      (n : Rational) * Norm.matrix (Arithmetic.add (roundHermitian denom hD S) (neg S)) *
        Norm.vector v :=
  Norm.matrixVector_le (Arithmetic.add (roundHermitian denom hD S) (neg S)) v

end

end Purelib.LinearAlgebra.Matrix.Hermitian.SignIteration
