module

public import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Tactic.Ring

/-! Reality and shifted imaginary readings of finite Hermitian quadratic forms. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical conj conj_mul conj_conj conj_add)
open Rat.Fraction (Rational)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_swap map_sumFin sumFin_sub sumFin_mul_left sumFin_add)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Multiplication (matrixVector matrixVector_apply)
open Vector.Dot (dot)

/-- The quadratic form of an adjoint is the conjugate of the original form.

Both sums use the original vector and matrix entries; the proof exchanges the
finite row and column indices. -/
theorem quadraticForm_adjoint {n : Nat} (matrix : SquareMatrix Canonical n)
    (vector : Data.Vector Canonical n) :
    quadraticForm (adjoint matrix) vector = conj (quadraticForm matrix vector) := by
  unfold quadraticForm dot
  rw [conj_sumFin]
  calc
    sumFin (fun row => conjugateVector vector row * matrixVector (adjoint matrix) vector row) =
        sumFin (fun row => sumFin (fun column =>
          conj (vector row) * (conj (matrix column row) * vector column))) := by
      apply sumFin_congr
      intro row
      rw [conjugateVector_apply, matrixVector_apply, ← sumFin_mul_left]
      apply sumFin_congr
      intro column
      rw [adjoint_apply]
    _ = sumFin (fun column => sumFin (fun row =>
          conj (vector row) * (conj (matrix column row) * vector column))) := sumFin_swap _
    _ = sumFin (fun column => conj (conjugateVector vector column * matrixVector matrix vector column)) := by
      apply sumFin_congr
      intro column
      rw [conj_mul, conjugateVector_apply, conj_conj, matrixVector_apply, conj_sumFin]
      rw [← Purelib.Algebra.FiniteSum.Fin.sumFin_mul_left]
      apply sumFin_congr
      intro row
      rw [conj_mul]
      ring1

/-- A Hermitian matrix has a real quadratic-form value on every finite vector. -/
theorem quadraticForm_im_zero {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (vector : Data.Vector Canonical n) :
    (quadraticForm matrix vector).im = 0 := by
  have fixed : quadraticForm matrix vector = conj (quadraticForm matrix vector) := by
    rw [← quadraticForm_adjoint, (isHermitian_iff_adjoint matrix).mp hermitian]
  have imag : (quadraticForm matrix vector).im = -(quadraticForm matrix vector).im :=
    congrArg Canonical.im fixed
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
  calc
    (quadraticForm matrix vector).im * 2 =
        (quadraticForm matrix vector).im + (quadraticForm matrix vector).im := by ring1
    _ = -(quadraticForm matrix vector).im + (quadraticForm matrix vector).im :=
      congrArg (fun x => x + (quadraticForm matrix vector).im) imag
    _ = 0 * 2 := by ring1

/-- Expand the real Hermitian quadratic form along a rational line through two vectors. -/
theorem quadraticForm_linear_comb_re {n : Nat} {A : SquareMatrix Canonical n}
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
      rw [h2, conj_mul, show conj (⟨t, 0⟩ : Canonical) = ⟨t, 0⟩ from Gaussian.Basic.ext rfl neg_zero]; ring0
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

/-- Read the imaginary part of the shifted Hermitian action against the original vector.

The shift is applied to each coordinate of the actual matrix action, and the
result uses the existing vector squared norm of the same original vector. -/
theorem shifted_quadratic_im {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (z : Canonical) (vector : Data.Vector Canonical n) :
    (dot (conjugateVector vector)
      (vectorOfFn fun index => matrixVector matrix vector index - z * vector index)).im =
      -z.im * Norm.vector vector := by
  unfold dot
  rw [map_sumFin Canonical.im rfl Gaussian.Basic.add_im]
  have per (index : Fin n) :
      (conjugateVector vector index *
          (vectorOfFn (fun index => matrixVector matrix vector index - z * vector index) index)).im =
        (conj (vector index) * matrixVector matrix vector index).im -
          z.im * Canonical.normSq (vector index) := by
    rw [conjugateVector_apply, vectorOfFn_apply]
    change (vector index).re * ((matrixVector matrix vector index).im -
      (z.re * (vector index).im + z.im * (vector index).re)) +
      (-(vector index).im) * ((matrixVector matrix vector index).re -
      (z.re * (vector index).re - z.im * (vector index).im)) = _
    change _ = (vector index).re * (matrixVector matrix vector index).im +
      (-(vector index).im) * (matrixVector matrix vector index).re -
      z.im * ((vector index).re * (vector index).re + (vector index).im * (vector index).im)
    ring1
  rw [sumFin_congr per, sumFin_sub, sumFin_mul_left]
  have real : sumFin (fun index => (conj (vector index) * matrixVector matrix vector index).im) = 0 := by
    have h := quadraticForm_im_zero hermitian vector
    unfold quadraticForm dot at h
    rw [map_sumFin Canonical.im rfl Gaussian.Basic.add_im] at h
    exact (sumFin_congr (fun index => congrArg Canonical.im
      (congrArg (fun x => x * matrixVector matrix vector index) (conjugateVector_apply vector index)))).symm.trans h
  rw [real]
  change 0 - z.im * sumFin (fun index => Canonical.normSq (vector index)) = _
  unfold Norm.vector
  rw [sumFin_congr (fun index => (Gaussian.Norm.Basic.normSq_eq_canonical (vector index)).symm)]
  ring1

/-- Subtracting an imaginary scalar multiple splits the squared norm when the
original pairing has zero imaginary part. -/
theorem vector_norm_sub_imaginary {n : Nat} (vector action : Data.Vector Canonical n)
    (realPairing : (dot (conjugateVector vector) action).im = 0) (height : Rational) :
    Norm.vector
      (vectorOfFn fun index => action index - (⟨0, height⟩ : Canonical) * vector index) =
      Norm.vector action + height ^ 2 * Norm.vector vector := by
  unfold dot at realPairing
  rw [map_sumFin Canonical.im rfl Gaussian.Basic.add_im] at realPairing
  have pairZero : sumFin (fun index =>
      (conj (vector index) * action index).im) = 0 := by
    exact (sumFin_congr (fun index => congrArg Canonical.im
      (congrArg (fun x => x * action index) (conjugateVector_apply vector index)))).symm.trans realPairing
  unfold Norm.vector
  have point (index : Fin n) :
      Gaussian.Norm.Basic.normSq
        (vectorOfFn (fun index => action index - (⟨0, height⟩ : Canonical) * vector index) index) =
        Gaussian.Norm.Basic.normSq (action index) + height ^ 2 * Gaussian.Norm.Basic.normSq (vector index) -
          2 * height * (conj (vector index) * action index).im := by
    rw [vectorOfFn_apply]
    rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical,
      Gaussian.Norm.Basic.normSq_eq_canonical]
    simp only [Canonical.normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.conj]
    ring1
  rw [sumFin_congr point, sumFin_sub, Purelib.Algebra.FiniteSum.Fin.sumFin_add,
    sumFin_mul_left, sumFin_mul_left, pairZero]
  ring1

/-- The imaginary part of the shift gives a uniform lower bound on the
squared norm of the original shifted Hermitian matrix action.

This is a finite coordinate estimate in every dimension, including zero. -/
theorem shifted_action_norm_lower {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (z : Canonical) (vector : Data.Vector Canonical n) :
    z.im ^ 2 * Norm.vector vector ≤
      Norm.vector
        (vectorOfFn fun index => matrixVector matrix vector index - z * vector index) := by
  let realShift : Canonical := ⟨z.re, 0⟩
  let action := vectorOfFn fun index => matrixVector matrix vector index - realShift * vector index
  have realPairing : (dot (conjugateVector vector) action).im = 0 := by
    have h := shifted_quadratic_im hermitian realShift vector
    change (dot (conjugateVector vector) action).im = -(0 : Rational) * _ at h
    rw [_root_.neg_zero, Rat.Fraction.Field.zero_mul_direct] at h
    exact h
  have split := vector_norm_sub_imaginary vector action realPairing z.im
  have same : Norm.vector
      (vectorOfFn fun index => action index - (⟨0, z.im⟩ : Canonical) * vector index) =
      Norm.vector
        (vectorOfFn fun index => matrixVector matrix vector index - z * vector index) := by
    apply Norm.vector_congr
    intro index
    dsimp only [action]
    rw [vectorOfFn_apply, vectorOfFn_apply]
    rw [vectorOfFn_apply]
    apply Gaussian.Basic.ext
    · simp only [Gaussian.Basic.sub_re, Gaussian.Basic.mul_re]
      dsimp only [realShift]
      ring1
    · simp only [Gaussian.Basic.sub_im, Gaussian.Basic.mul_im]
      dsimp only [realShift]
      ring1
  rw [same] at split
  rw [split]
  have bound := Rat.Fraction.Order.Arithmetic.add_le_add_direct
    (Norm.vector_nonnegative action)
    (Rat.Fraction.Order.Basic.le_refl (z.im ^ 2 * Norm.vector vector))
  rw [_root_.zero_add] at bound
  exact bound

end Purelib.LinearAlgebra.Matrix.Hermitian
