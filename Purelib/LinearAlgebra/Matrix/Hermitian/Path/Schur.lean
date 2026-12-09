module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Coefficients
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Negative
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Construction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Power
import Purelib.Tactic.Ring

/-! A polynomial Hermitian Schur tail scaled by the square of the real leading pivot. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix

private theorem negative_cons {n : Nat} (v : Fin (n + 1) → Rational) :
    (SignCounts.ofFamily v).negative =
      (SignCounts.ofFamily fun i => v i.succ).negative + (if v 0 < 0 then 1 else 0) := by
  rw [SignCounts.ofFamily]
  by_cases neg : v 0 < 0
  · rw [ite_eq_left neg, ite_eq_left neg]
  · rw [ite_eq_right neg, ite_eq_right neg]
    by_cases pos : 0 < v 0
    · rw [ite_eq_left pos]; exact (Nat.add_zero _).symm
    · rw [ite_eq_right pos]; exact (Nat.add_zero _).symm

/-- A nonzero leading pivot contributes exactly its own negative direction in addition to those of the retained tail. -/
theorem LeadingReduction.negative_eq {n : Nat} {a : SquareMatrix Canonical (n + 1)}
    (r : LeadingReduction a) (h : IsHermitian a) (clear : a 0 0 ≠ 0)
    (d : Diagonalization a) (tail : Diagonalization r.tail) :
    d.signCounts.negative = tail.signCounts.negative + (if (a 0 0).re < 0 then 1 else 0) := by
  let step : Reduction a := {
    pivot := ⟨0, 0, clear⟩
    basis := Multiplication.scaleIdentity 1
    basisInverse := Inverse.Scaled.Basic.ScaledInverse.identity _
    basisInverse_scalar := rfl
    prepared := a
    prepared_eq := by rw [adjoint_unit, Multiplication.unit_mul, Multiplication.mul_unit]
    prepared_hermitian := h
    leading := r }
  rw [Diagonalization.signCounts_eq h d (.extend step tail)]
  let v := fun i : Fin (n + 1) => (Blocks.diagonal (a 0 0) tail.diagonal i i).re
  change (SignCounts.ofFamily v).negative = _
  rw [negative_cons]
  have tails := SignCounts.ofFamily_congr (fun i => v i.succ) (fun i => (tail.diagonal i i).re)
    (fun i => congrArg Canonical.re (Blocks.diagonal_succ_succ _ _ i i))
  rw [tails, show v 0 = (a 0 0).re from congrArg Canonical.re (Blocks.diagonal_zero_zero _ _)]
  rfl

end Purelib.LinearAlgebra.Matrix.Hermitian

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path.RawPiece

open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.PolynomialMatrix.Evaluation (evalMatrix_apply)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix

variable {n : Nat} (p : RawPiece (n + 1))

/-- Multiply the fraction-free Schur matrix by the leading pivot once more, so the ordinary Schur
complement is scaled by a positive rational square wherever the pivot is regular. -/
def scaledSchur : RawPiece n := ⟨p.start, p.stop, matrixOfFn fun i j =>
  p.entries 0 0 * Basic.schur p.entries i j⟩

/-- Every entry uses the leading pivot and its original row and column. -/
theorem scaledSchur_entry (t : Rational) (i j : Fin n) :
    p.scaledSchur.eval t i j =
      p.eval t 0 0 * (p.eval t 0 0 * p.eval t i.succ j.succ - p.eval t i.succ 0 * p.eval t 0 j.succ) := by
  change Evaluation.evalMatrix _ (matrixOfFn _) i j = _
  rw [evalMatrix_apply, matrixOfFn_apply, DensePolynomial.eval_mul]
  change _ * (Basic.schur p.entries i j).eval ⟨t, 0⟩ = _
  rw [← evalMatrix_apply _ (Basic.schur p.entries) i j, Evaluation.eval_schur, Schur.schur_apply, Blocks.tail_apply,
    Blocks.leftColumn_apply, Blocks.topRow_apply]
  rw [← evalMatrix_apply _ p.entries 0 0]
  rfl

/-- The polynomial Schur tail remains Hermitian at every parameter, including zeros of the pivot. -/
theorem scaledSchur_hermitian (h : CoefficientHermitian p) : CoefficientHermitian p.scaledSchur := by
  apply p.scaledSchur.coefficientHermitian_of_eval
  intro t i j
  have herm := p.eval_hermitian h t
  have sub (x y : Canonical) : conj (x - y) = conj x - conj y := Canonical.conj_sub x y
  rw [scaledSchur_entry, scaledSchur_entry, Purelib.Data.Gaussian.Basic.conj_mul, sub,
    Purelib.Data.Gaussian.Basic.conj_mul, Purelib.Data.Gaussian.Basic.conj_mul]
  rw [← herm 0 0, ← herm i.succ j.succ, ← herm 0 j.succ, ← herm i.succ 0, mul_comm (p.eval t 0 j.succ)]

/-- At a regular pivot the polynomial tail equals the stored numerical tail scaled by the pivot square. -/
theorem scaledSchur_eq_scale_tail (h : CoefficientHermitian p) (t : Rational) (r : LeadingReduction (p.eval t)) :
    p.scaledSchur.eval t =
      Arithmetic.scale (⟨(p.diagonalPolynomial 0).eval t * (p.diagonalPolynomial 0).eval t, 0⟩ : Canonical) r.tail := by
  let z := p.eval t 0 0
  have real : (⟨(p.diagonalPolynomial 0).eval t * (p.diagonalPolynomial 0).eval t, 0⟩ : Canonical) = z * z := by
    unfold z
    rw [p.eval_diagonalPolynomial h t]
    apply Canonical.ext <;> simp only [Purelib.Data.Gaussian.Basic.mul_re, Purelib.Data.Gaussian.Basic.mul_im] <;> ring1
  apply matrix_ext
  intro i j
  rw [scaledSchur_entry, Arithmetic.scale_apply, real, r.tail_eq, clearingTail, Rectangular.ofFn_apply]
  let x := p.eval t i.succ 0
  let y := p.eval t 0 j.succ
  let d := p.eval t i.succ j.succ
  change z * (z * d - x * y) = z * z * (d - r.inverse * x * y)
  calc
    _ = z * z * d - (z * r.inverse) * (z * x * y) := by rw [show z * r.inverse = 1 from r.unit]; ring1
    _ = _ := by ring1

/-- A division-free determinant identity for the polynomial tail holds even at a zero leading pivot. -/
theorem scaledSchur_determinant (h : CoefficientHermitian p) (t : Rational) :
    let v := (p.diagonalPolynomial 0).eval t
    (scalarDeterminant (n + 1) (p.eval t)).re * (v * (v * v) ^ n) =
      (scalarDeterminant n (p.scaledSchur.eval t)).re * (v * v) := by
  intro v
  by_cases zero : v = 0
  · rw [zero, zero_mul, zero_mul, mul_zero, mul_zero]
  · have real := p.eval_diagonalPolynomial h t 0
    have clear : p.eval t 0 0 ≠ 0 := fun z => zero (congrArg Canonical.re (real.symm.trans z))
    let r := LeadingReduction.build (p.eval t) (p.eval_hermitian h t) clear
    rw [r.determinant, real, p.scaledSchur_eq_scale_tail h t r, scalarDeterminant_scale,
      Purelib.Data.Gaussian.Power.realAxis_pow]
    change (v * _ - 0 * _) * (v * (v * v) ^ n) = ((v * v) ^ n * _ - 0 * _) * (v * v)
    ring1

/-- At a regular pivot, the difference between the original and polynomial-tail inertias is the sign of the pivot. -/
theorem negative_scaledSchur (h : CoefficientHermitian p) (t : Rational) (nz : (p.diagonalPolynomial 0).eval t ≠ 0) :
    (p.prepareAt h t).diagonalization.signCounts.negative =
      (p.scaledSchur.prepareAt (p.scaledSchur_hermitian h) t).diagonalization.signCounts.negative +
        (if (p.diagonalPolynomial 0).eval t < 0 then 1 else 0) := by
  let v := (p.diagonalPolynomial 0).eval t
  have real := p.eval_diagonalPolynomial h t 0
  have clear : p.eval t 0 0 ≠ 0 := fun z => nz (congrArg Canonical.re (real.symm.trans z))
  let r := LeadingReduction.build (p.eval t) (p.eval_hermitian h t) clear
  let tail := Diagonalization.build r.tail (r.tail_hermitian (p.eval_hermitian h t))
  have positive : 0 < v * v := by
    rcases lt_trichotomy v 0 with neg | zero | pos
    · exact Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_pos_of_neg_of_neg_direct neg neg
    · exact (nz zero).elim
    · exact Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_pos_direct pos pos
  have eq := p.scaledSchur_eq_scale_tail h t r
  let d := (p.scaledSchur.prepareAt (p.scaledSchur_hermitian h) t).diagonalization
  have counts {b} (eqb : b = Arithmetic.scale (⟨v * v, 0⟩ : Canonical) r.tail) (diag : Diagonalization b) :
      diag.signCounts = tail.signCounts := by
    subst b
    exact Diagonalization.signCounts_scale_pos (r.tail_hermitian (p.eval_hermitian h t)) positive tail diag
  have pivot : (p.eval t 0 0).re = v := congrArg Canonical.re real
  exact (r.negative_eq (p.eval_hermitian h t) clear _ tail).trans
    (by rw [← counts eq d, pivot])

end Purelib.LinearAlgebra.Matrix.Hermitian.Path.RawPiece

end
