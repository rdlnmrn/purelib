module
import Purelib.Data.Gaussian.Conjugate.Arithmetic

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Specialization
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Piece
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Extensionality
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! Conjugation of the original Hermitian characteristic family. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian (adjoint adjoint_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece CoefficientHermitian)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- The original characteristic family respects conjugation in both variables.

Coefficientwise Hermitian equality identifies each transposed original entry
at the conjugated parameter. The scalar Laplace determinant then commutes with
the adjoint of the same evaluated pencil. -/
theorem eval_conjugate {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (z t : Canonical) :
    (Bivariate.Specialization.atInner (Canonical.conj t) (polynomial piece.entries)).eval
        (Canonical.conj z) =
      Canonical.conj ((Bivariate.Specialization.atInner t (polynomial piece.entries)).eval z) := by
  have entry (row column : Fin n) :
      (piece.entries row column).eval (Canonical.conj t) =
        Canonical.conj ((piece.entries column row).eval t) := by
    have equal := congrArg (fun p : DensePolynomial Canonical => p.eval (Canonical.conj t))
      (hermitian row column)
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      Gaussian.Conjugate.eval, Canonical.conj_conj] at equal
    exact equal
  rw [eval_specialization, eval_specialization]
  change _ = Purelib.Data.Gaussian.Basic.conj _
  rw [← SquareMatrix.Determinant.Laplace.scalarDeterminant_adjoint]
  apply SquareMatrix.Determinant.Laplace.scalarDeterminant_congr
  intro row column
  rw [SquareMatrix.matrixOfFn_apply, adjoint_apply, Purelib.Data.Gaussian.Basic.conj_eq_canonical,
    SquareMatrix.matrixOfFn_apply,
    Canonical.conj_sub, ← entry row column]
  by_cases same : row = column
  · rw [ite_eq_left same, ite_eq_left same.symm]
  · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
    rfl

/-- Conjugating the normalized spectral coefficients conjugates the original parameter.

Finite Gaussian coefficient extensionality compares the same characteristic
specializations, preserving the original piece and its Hermitian evidence. -/
theorem specialization_conjugate {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Canonical) :
    Gaussian.Conjugate.polynomial
        (Bivariate.Specialization.atInner t (polynomial piece.entries)).normalize =
      (Bivariate.Specialization.atInner (Canonical.conj t) (polynomial piece.entries)).normalize := by
  apply Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
  · exact Gaussian.Conjugate.normalized _ (DensePolynomial.normalize_normalize _)
  · exact DensePolynomial.normalize_normalize _
  · intro z
    rw [Gaussian.Conjugate.eval, DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
    have reflected := eval_conjugate piece hermitian (Canonical.conj z) t
    rw [Canonical.conj_conj] at reflected
    exact reflected.symm

/-- At a real rational parameter, the normalized spectral coefficient table is fixed by conjugation.

The real coordinate is the same original parameter; no rational-root or
spectral-simplicity hypothesis is used. -/
theorem specialization_real {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational) :
    Gaussian.Conjugate.polynomial
        (Bivariate.Specialization.atInner ⟨t, 0⟩ (polynomial piece.entries)).normalize =
      (Bivariate.Specialization.atInner ⟨t, 0⟩ (polynomial piece.entries)).normalize := by
  have fixed : Canonical.conj (⟨t, 0⟩ : Canonical) = ⟨t, 0⟩ := by
    apply Purelib.Data.Gaussian.Basic.ext
    · rfl
    · exact neg_zero
  have reflected := specialization_conjugate piece hermitian (⟨t, 0⟩ : Canonical)
  rw [fixed] at reflected
  exact reflected

private theorem fixed_coefficients : ∀ (values : List Canonical),
    values.map Canonical.conj = values →
    ∀ coefficient ∈ values, Canonical.conj coefficient = coefficient
  | [], _, _, member => nomatch member
  | first :: tail, equal, coefficient, member => by
      have heads := List.cons.inj equal
      cases member with
      | head => exact heads.1
      | tail _ member => exact fixed_coefficients tail heads.2 coefficient member

/-- Every retained normalized spectral coefficient is fixed by conjugation at a real parameter.

The membership is in the original specialization's actual descending list,
after its standard leading-zero normalization. -/
theorem specialization_coefficient_conjugate {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational) (coefficient : Canonical)
    (member : coefficient ∈
      (Bivariate.Specialization.atInner ⟨t, 0⟩ (polynomial piece.entries)).normalize.coeffs) :
    Canonical.conj coefficient = coefficient := by
  have equal := congrArg (fun p : DensePolynomial Canonical => p.coeffs)
    (specialization_real piece hermitian t)
  change ((Bivariate.Specialization.atInner ⟨t, 0⟩
      (polynomial piece.entries)).normalize.coeffs.map Canonical.conj) = _ at equal
  exact fixed_coefficients _ equal coefficient member

/-- Every retained normalized spectral coefficient has zero imaginary coordinate.

The coefficient and membership refer to the same original Hermitian piece
and its specialization at the displayed rational parameter. -/
theorem specialization_coefficient_im_zero {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational) (coefficient : Canonical)
    (member : coefficient ∈
      (Bivariate.Specialization.atInner ⟨t, 0⟩ (polynomial piece.entries)).normalize.coeffs) :
    coefficient.im = 0 := by
  have fixed : coefficient.im = -coefficient.im :=
    congrArg Canonical.im (specialization_coefficient_conjugate piece hermitian t coefficient member).symm
  apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
  calc
    coefficient.im * 2 = coefficient.im + coefficient.im := by ring1
    _ = -coefficient.im + coefficient.im := congrArg (fun x => x + coefficient.im) fixed
    _ = 0 * 2 := by ring1

/-- Conjugation compares the complete original spectral specialization tables.

Specialization retains one coefficient for every original outer position.
The equal table lengths recover the leading zero positions discarded by
normalization, so the conclusion retains the original descending lists. -/
theorem specialization_conjugate_original {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Canonical) :
    Gaussian.Conjugate.polynomial
        (Bivariate.Specialization.atInner t (polynomial piece.entries)) =
      Bivariate.Specialization.atInner (Canonical.conj t) (polynomial piece.entries) := by
  apply Extensionality.eq_of_normalize_eq_of_length_eq
  · rw [← Map.map_normalize Canonical.conj rfl Canonical.conj_injective]
    exact specialization_conjugate piece hermitian t
  · rw [Map.map_length]
    change ((polynomial piece.entries).coeffs.map (fun p => p.eval t)).length =
      ((polynomial piece.entries).coeffs.map (fun p => p.eval (Canonical.conj t))).length
    rw [Purelib.Data.List.Map.length_map, Purelib.Data.List.Map.length_map]

private theorem map_equal_at_members {A B : Type} (left right : A → B) :
    ∀ values : List A, values.map left = values.map right →
      ∀ value ∈ values, left value = right value
  | [], _, _, member => nomatch member
  | first :: tail, equal, value, member => by
      have parts := List.cons.inj equal
      cases member with
      | head => exact parts.1
      | tail _ member => exact map_equal_at_members left right tail parts.2 value member

/-- Each original spectral coefficient polynomial respects parameter conjugation.

The outer coefficient is an actual member of the original bivariate table,
including any retained leading zero positions. -/
theorem coefficient_eval_conjugate {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (coefficient : DensePolynomial Canonical)
    (member : coefficient ∈ (polynomial piece.entries).coeffs) (t : Canonical) :
    Canonical.conj (coefficient.eval t) = coefficient.eval (Canonical.conj t) := by
  have tables := congrArg (fun p : DensePolynomial Canonical => p.coeffs)
    (specialization_conjugate_original piece hermitian t)
  change (((polynomial piece.entries).coeffs.map (fun p => p.eval t)).map Canonical.conj) =
    ((polynomial piece.entries).coeffs.map (fun p => p.eval (Canonical.conj t))) at tables
  rw [Purelib.Data.List.Map.map_map] at tables
  exact map_equal_at_members _ _ _ tables coefficient member

/-- Each original outer coefficient polynomial is fixed by coefficient conjugation.

The equality retains its complete original inner coefficient list, including
leading zeros, and follows from finite Gaussian evaluation extensionality. -/
theorem coefficient_conjugate {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (coefficient : DensePolynomial Canonical)
    (member : coefficient ∈ (polynomial piece.entries).coeffs) :
    Gaussian.Conjugate.polynomial coefficient = coefficient := by
  apply Extensionality.eq_of_normalize_eq_of_length_eq
  · rw [← Map.map_normalize Canonical.conj rfl Canonical.conj_injective]
    apply Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
    · exact Gaussian.Conjugate.normalized _ (DensePolynomial.normalize_normalize _)
    · exact DensePolynomial.normalize_normalize _
    · intro t
      rw [Gaussian.Conjugate.eval, DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
      have reflected := coefficient_eval_conjugate piece hermitian coefficient member (Canonical.conj t)
      rw [Canonical.conj_conj] at reflected
      exact reflected
  · exact Map.map_length Canonical.conj coefficient

/-- Every coefficient in the original bivariate characteristic table is real.

Both memberships refer to the original outer and inner descending lists;
neither index is replaced by a normalized or reenumerated table. -/
theorem coefficient_im_zero {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (outer : DensePolynomial Canonical)
    (outerMember : outer ∈ (polynomial piece.entries).coeffs)
    (inner : Canonical) (innerMember : inner ∈ outer.coeffs) : inner.im = 0 := by
  have table := congrArg (fun p : DensePolynomial Canonical => p.coeffs)
    (coefficient_conjugate piece hermitian outer outerMember)
  change outer.coeffs.map Canonical.conj = outer.coeffs at table
  have fixed : inner.im = -inner.im := congrArg Canonical.im
    (fixed_coefficients outer.coeffs table inner innerMember).symm
  apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
  calc
    inner.im * 2 = inner.im + inner.im := by ring1
    _ = -inner.im + inner.im := congrArg (fun x => x + inner.im) fixed
    _ = 0 * 2 := by ring1

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
