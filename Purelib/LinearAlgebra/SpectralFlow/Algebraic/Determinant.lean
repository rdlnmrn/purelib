module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Piece
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Data.Rat.Sign.Basic
import Purelib.Polynomial.Dense.Gaussian.Components.Bounds
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.LinearAlgebra.Matrix.Determinant.Inverse
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.Ring

/-! The signed real determinant of a rational Hermitian polynomial path. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebraic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Sign.Basic (sign sign_of_pos sign_of_neg sign_mul)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Hermitian Hermitian.Path Determinant.Laplace
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- Real coordinate polynomial of the original piece determinant. -/
def detPoly {n : Nat} (piece : RawPiece n) : CoordinatePolynomial :=
  Purelib.Polynomial.Dense.Gaussian.Components.realPart piece.determinant

/-- The signed real determinant uses at most the coefficient slots of the original Gaussian determinant. -/
theorem detPoly_degreeCount_le {n : Nat} (piece : RawPiece n) :
    (detPoly piece).degreeCount ≤ piece.determinant.coeffs.length :=
  Purelib.Polynomial.Dense.Gaussian.Components.realPart_degreeCount_le piece.determinant

/-- A Hermitian matrix has real determinant, including when it is singular. -/
theorem hermitian_determinant_im_zero {n : Nat} {H : SquareMatrix Canonical n} (h : IsHermitian H) :
    (scalarDeterminant n H).im = 0 := by
  let z := scalarDeterminant n H
  have fixed : z.im = -z.im := congrArg Canonical.im
    (((congrArg (scalarDeterminant n) ((isHermitian_iff_adjoint H).mp h)).symm).trans
      (scalarDeterminant_adjoint H))
  apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
  calc
    z.im * 2 = z.im + z.im := by ring1
    _ = -z.im + z.im := congrArg (· + z.im) fixed
    _ = 0 * 2 := by ring1

/-- Evaluation reads the real coordinate of the actual matrix determinant. -/
theorem detPoly_eval {n : Nat} (piece : RawPiece n) (t : Rational) :
    (detPoly piece).eval t = (scalarDeterminant n (piece.eval t)).re :=
  (Purelib.Polynomial.Dense.Gaussian.Components.eval_realPart piece.determinant t).trans
    (congrArg Canonical.re (piece.eval_determinant t))

/-- At a real parameter a Hermitian piece is singular exactly at a zero of its real determinant. -/
theorem detPoly_zero_iff {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece) (t : Rational) :
    (detPoly piece).eval t = 0 ↔ scalarDeterminant n (piece.eval t) = 0 := by
  rw [detPoly_eval]
  exact ⟨fun z => Canonical.ext z (hermitian_determinant_im_zero (piece.eval_hermitian h t)),
    congrArg Canonical.re⟩

private theorem diagonal_sign : ∀ {n : Nat} (D : SquareMatrix Canonical n) (v : Fin n → Rational),
    IsDiagonal D → (∀ i, D i i = ⟨v i, 0⟩) → scalarDeterminant n D ≠ 0 →
    sign (scalarDeterminant n D).re = (-1 : Int) ^ (SignCounts.ofFamily v).negative
  | 0, _, _, _, _, _ => by
    change sign (1 : Rational) = 1
    decide +kernel
  | n + 1, D, v, diag, entries, nz => by
    have blocks : D = Blocks.diagonal (D 0 0) (Blocks.tail D) := by
      apply Blocks.ext
      · exact (Blocks.diagonal_zero_zero _ _).symm
      · intro j
        exact (diag _ _ (Fin.succ_ne_zero j).symm).trans (Blocks.diagonal_zero_succ _ _ _).symm
      · intro i
        exact (diag _ _ (Fin.succ_ne_zero i)).trans (Blocks.diagonal_succ_zero _ _ _).symm
      · intro i j
        rw [Blocks.diagonal_succ_succ, Blocks.tail_apply]
    have factor := (congrArg (scalarDeterminant (n + 1)) blocks).trans (scalarDeterminant_diagonal _ _)
    rw [entries] at factor
    have tailNZ : scalarDeterminant n (Blocks.tail D) ≠ 0 := by
      intro z
      exact nz (factor.trans (by rw [z, mul_zero]))
    have headNZ : v 0 ≠ 0 := by
      intro z
      rw [z] at factor
      exact nz (factor.trans (zero_mul _))
    have tail := diagonal_sign (Blocks.tail D) (fun i => v i.succ)
      (fun i j ne => (Blocks.tail_apply D i j).trans (diag _ _ (fun eq => ne (Fin.succ_inj.mp eq))))
      (fun i => (Blocks.tail_apply D i i).trans (entries i.succ)) tailNZ
    rw [factor, Purelib.Data.Gaussian.Basic.mul_re]
    change sign (v 0 * _ - 0 * _) = _
    rw [zero_mul, Purelib.Algebra.Ring.Normalization.sub_zero, sign_mul, tail, SignCounts.ofFamily]
    rcases lt_or_gt_of_ne headNZ with neg | pos
    · rw [ite_eq_left neg, sign_of_neg neg, pow_succ]
      exact Purelib.Data.Int.Arithmetic.mul_comm _ _
    · rw [ite_eq_right (not_lt_of_gt pos), ite_eq_left pos, sign_of_pos pos]
      exact Int.one_mul _

/-- On a nonsingular Hermitian matrix, each negative diagonal entry reverses the determinant sign. -/
theorem sign_determinant_eq_neg_pow_inertia {n : Nat} {H : SquareMatrix Canonical n}
    (h : IsHermitian H) (d : Diagonalization H) (reg : scalarDeterminant n H ≠ 0) :
    sign (scalarDeterminant n H).re = (-1 : Int) ^ d.signCounts.negative := by
  let b := scalarDeterminant n d.basis
  have bn : b ≠ 0 := scalarDeterminant_ne_zero_of_scaledInverse d.basisInverse
    (by rw [d.basisInverse_scalar]; decide)
  have factor : scalarDeterminant n d.diagonal = (⟨normSq b, 0⟩ : Canonical) * scalarDeterminant n H := by
    rw [← d.congruence, scalarDeterminant_congruence_normSq]
  have positive := normSq_pos bn
  have nd : scalarDeterminant n d.diagonal ≠ 0 := by
    rw [factor]
    exact Purelib.Algebra.Field.ExplicitField.mul_ne_zero (fun z => positive.ne' (congrArg Canonical.re z)) reg
  have result := diagonal_sign d.diagonal (fun i => (d.diagonal i i).re) d.diagonal_valid
    (fun i => Canonical.ext rfl (d.diagonal_entry_im_zero h i)) nd
  rw [factor, Purelib.Data.Gaussian.Basic.mul_re] at result
  change sign (normSq b * _ - 0 * _) = _ at result
  rwa [zero_mul, Purelib.Algebra.Ring.Normalization.sub_zero, sign_mul, sign_of_pos positive,
    Int.one_mul] at result

/-- The real determinant sign at a regular parameter is the parity of the prepared negative inertia. -/
theorem sign_detPoly_eq {n : Nat} (piece : RawPiece n) (h : CoefficientHermitian piece)
    (t : Rational) (reg : (detPoly piece).eval t ≠ 0) :
    sign ((detPoly piece).eval t) = (-1 : Int) ^ (piece.prepareAt h t).diagonalization.signCounts.negative := by
  rw [detPoly_eval]
  exact sign_determinant_eq_neg_pow_inertia (piece.eval_hermitian h t) _ (fun z => reg ((detPoly_zero_iff _ h t).mpr z))

end Purelib.LinearAlgebra.SpectralFlow.Algebraic

end
