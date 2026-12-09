module

public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Matrix.Triangular
public import Purelib.Data.Gaussian.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! A leading Hermitian pivot and its finite congruence elimination. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical conj conj_add conj_mul)
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Multiplication (mul)
open Inverse.Scaled.Basic (ScaledInverse)

/-- The leading pivot's cached upper-column correction.

The supplied inverse and each entry of the original top row determine the
coefficient at the same retained successor index. -/
@[expose] def clearingColumn {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (inverse : Canonical) : Data.Vector Canonical n :=
  vectorOfFn fun index => -(inverse * matrix 0 index.succ)

/-- The elementary upper basis that clears the original leading row. -/
@[expose] def clearingBasis {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (inverse : Canonical) : SquareMatrix Canonical (n + 1) :=
  Rectangular.transpose (Triangular.lower 1 (clearingColumn matrix inverse) 1)

/-- The retained Schur tail obtained by eliminating the original leading entry. -/
@[expose] def clearingTail {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (inverse : Canonical) : SquareMatrix Canonical n :=
  Rectangular.ofFn fun row column =>
    matrix row.succ column.succ - inverse * matrix row.succ 0 * matrix 0 column.succ

/-- The clearing basis has a two-sided inverse using the same cached correction. -/
@[expose] def clearingBasisInverse {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (inverse : Canonical) : ScaledInverse (clearingBasis matrix inverse) :=
  ScaledInverse.transpose (Triangular.lowerInverse (1 : Canonical) 1
    (clearingColumn matrix inverse) 1 (one_mul 1) 1 (one_mul 1))

/-- The clearing basis inverse retains scalar one. -/
theorem clearingBasisInverse_scalar {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (inverse : Canonical) : (clearingBasisInverse matrix inverse).scalar = 1 := rfl

private theorem conj_one : conj (1 : Canonical) = 1 := by
  apply Gaussian.Basic.ext
  · rfl
  · exact neg_zero

private theorem conj_neg (value : Canonical) : conj (-value) = -conj value := by
  apply Gaussian.Basic.ext <;> rfl

/-- The adjoint clearing basis is the lower triangular border of conjugated corrections. -/
theorem clearingBasis_adjoint {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (inverse : Canonical) :
    adjoint (clearingBasis matrix inverse) =
      Triangular.lower 1 (vectorOfFn fun index => conj (clearingColumn matrix inverse index)) 1 := by
  apply Blocks.ext
  · rw [adjoint_apply, clearingBasis, Rectangular.transpose_apply,
      Triangular.lower_zero_zero, Triangular.lower_zero_zero, conj_one]
  · intro column
    rw [adjoint_apply, clearingBasis, Rectangular.transpose_apply,
      Triangular.lower_zero_succ, Triangular.lower_zero_succ, Gaussian.Basic.conj_zero]
  · intro row
    rw [adjoint_apply, clearingBasis, Rectangular.transpose_apply,
      Triangular.lower_succ_zero, Triangular.lower_succ_zero, vectorOfFn_apply]
  · intro row column
    rw [adjoint_apply, clearingBasis, Rectangular.transpose_apply,
      Triangular.lower_succ_succ, Triangular.lower_succ_succ,
      Multiplication.scaleIdentity_apply]
    by_cases equal : row = column
    · rw [ite_eq_left equal, conj_one]
    · rw [ite_eq_right equal, Gaussian.Basic.conj_zero]

/-- An invertible Hermitian leading entry is separated from its actual Schur tail.

The supplied inverse is a two-sided scalar inverse of the original leading
entry. The same upper basis, its adjoint, and the retained computed tail occur
in the matrix equality. -/
theorem clearing_congruence {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (hermitian : IsHermitian matrix) (inverse : Canonical)
    (unit : matrix 0 0 * inverse = 1) :
    mul (mul (adjoint (clearingBasis matrix inverse)) matrix) (clearingBasis matrix inverse) =
      Blocks.diagonal (matrix 0 0) (clearingTail matrix inverse) := by
  have conjugateInverse : conj inverse = inverse := by
    have conjugateUnit : matrix 0 0 * conj inverse = 1 := by
      have h := congrArg conj unit
      rw [conj_mul, (hermitian 0 0).symm, conj_one] at h
      exact h
    calc
      conj inverse = conj inverse * 1 := (mul_one _).symm
      _ = conj inverse * (matrix 0 0 * inverse) := by rw [unit]
      _ = (matrix 0 0 * conj inverse) * inverse := by ring1
      _ = inverse := by rw [conjugateUnit, one_mul]
  have correction (row : Fin n) : conj (clearingColumn matrix inverse row) =
      -(inverse * matrix row.succ 0) := by
    rw [clearingColumn, vectorOfFn_apply, conj_neg, conj_mul, conjugateInverse,
      ← hermitian row.succ 0]
  rw [clearingBasis_adjoint, clearingBasis]
  change Rectangular.mul
    (Rectangular.mul (Triangular.lower 1 (vectorOfFn fun index => conj (clearingColumn matrix inverse index)) 1)
      matrix)
    (Rectangular.transpose (Triangular.lower 1 (clearingColumn matrix inverse) 1)) = _
  apply Blocks.ext
  · rw [Triangular.mul_transpose_lower_zero, Triangular.lower_mul_zero,
      Blocks.diagonal_zero_zero, one_mul, one_mul]
  · intro column
    rw [Triangular.mul_transpose_lower_succ, Triangular.lower_mul_zero,
      Triangular.lower_mul_zero, Blocks.diagonal_zero_succ,
      clearingColumn, vectorOfFn_apply]
    have : inverse * matrix 0 0 = 1 := (mul_comm _ _).trans unit
    rw [one_mul, one_mul]
    calc
      -(inverse * matrix 0 column.succ) * matrix 0 0 + 1 * matrix 0 column.succ =
          (1 - inverse * matrix 0 0) * matrix 0 column.succ := by ring1
      _ = 0 := by rw [this]; ring1
  · intro row
    rw [Triangular.mul_transpose_lower_zero, Triangular.lower_mul_succ,
      Blocks.diagonal_succ_zero, vectorOfFn_apply, correction, one_mul, one_mul]
    calc
      -(inverse * matrix row.succ 0) * matrix 0 0 + matrix row.succ 0 =
          (1 - matrix 0 0 * inverse) * matrix row.succ 0 := by ring1
      _ = 0 := by rw [unit]; ring1
  · intro row column
    rw [Triangular.mul_transpose_lower_succ, Triangular.lower_mul_succ,
      Triangular.lower_mul_succ, Blocks.diagonal_succ_succ, clearingTail,
      Rectangular.ofFn_apply, vectorOfFn_apply, correction,
      clearingColumn, vectorOfFn_apply]
    calc
      _ = matrix row.succ column.succ - inverse * matrix row.succ 0 * matrix 0 column.succ +
          (inverse * matrix row.succ 0 * matrix 0 column.succ) *
            (matrix 0 0 * inverse - 1) := by ring1
      _ = _ := by rw [unit]; ring1

/-- Eliminating a Hermitian leading unit leaves a Hermitian Schur tail. -/
theorem clearingTail_hermitian {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (hermitian : IsHermitian matrix) (inverse : Canonical)
    (unit : matrix 0 0 * inverse = 1) : IsHermitian (clearingTail matrix inverse) := by
  have transformed := congruence (clearingBasis matrix inverse) hermitian
  rw [clearing_congruence matrix hermitian inverse unit] at transformed
  intro row column
  have entry := transformed row.succ column.succ
  rw [Blocks.diagonal_succ_succ, Blocks.diagonal_succ_succ] at entry
  exact entry

set_option genInjectivity false in
/-- Reciprocal, basis, unit-scalar, Schur-tail and adjoint-congruence laws for a Hermitian leading reduction. -/
structure LeadingReductionLaws {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (inverse : Canonical) (column : Data.Vector Canonical n)
    (basis : SquareMatrix Canonical (n + 1)) (basisInverse : ScaledInverse basis)
    (tail : SquareMatrix Canonical n) : Prop where
  /-- The reciprocal is computed from the original leading entry. -/
  inverse_eq : inverse = Gaussian.Field.inv (matrix 0 0)
  /-- The original leading entry and retained reciprocal multiply to one. -/
  unit : matrix 0 0 * inverse = 1
  /-- The correction uses the original matrix and retained reciprocal. -/
  column_eq : column = clearingColumn matrix inverse
  /-- The basis uses the same cached correction column. -/
  basis_eq : basis = Rectangular.transpose (Triangular.lower 1 column 1)
  /-- The retained basis inverse has unit scalar. -/
  basisInverse_scalar : basisInverse.scalar = 1
  /-- The tail uses the original matrix and retained reciprocal. -/
  tail_eq : tail = clearingTail matrix inverse
  /-- The actual adjoint congruence has the original pivot and cached tail. -/
  congruence : mul (mul (adjoint basis) matrix) basis = Blocks.diagonal (matrix 0 0) tail

set_option genInjectivity false in
/-- One Hermitian leading-pivot reduction retains its original matrix and computed factors.

The reciprocal, basis, inverse certificate and Schur tail are tied to the same
original matrix by their defining equations and the checked congruence. -/
structure LeadingReduction {n : Nat} (matrix : SquareMatrix Canonical (n + 1)) where
  /-- The computed reciprocal of the original leading entry. -/
  inverse : Canonical
  /-- The cached correction derived from the original leading row. -/
  column : Data.Vector Canonical n
  /-- The actual cached upper change of basis. -/
  basis : SquareMatrix Canonical (n + 1)
  /-- A retained two-sided inverse of the same basis. -/
  basisInverse : ScaledInverse basis
  /-- The computed Schur tail at the original successor indices. -/
  tail : SquareMatrix Canonical n
  /-- Defining equations and adjoint congruence certifying the retained leading reduction. -/
  laws : LeadingReductionLaws matrix inverse column basis basisInverse tail

constructive_injectivity LeadingReduction

namespace LeadingReduction

/-- The reciprocal is computed from the original leading entry. -/
theorem inverse_eq {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : LeadingReduction matrix) : reduction.inverse = Gaussian.Field.inv (matrix 0 0) :=
  reduction.laws.inverse_eq

/-- The original leading entry and retained reciprocal multiply to one. -/
theorem unit {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : LeadingReduction matrix) : matrix 0 0 * reduction.inverse = 1 :=
  reduction.laws.unit

/-- The correction uses the original matrix and retained reciprocal. -/
theorem column_eq {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : LeadingReduction matrix) : reduction.column = clearingColumn matrix reduction.inverse :=
  reduction.laws.column_eq

/-- The basis uses the same cached correction column. -/
theorem basis_eq {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : LeadingReduction matrix) :
    reduction.basis = Rectangular.transpose (Triangular.lower 1 reduction.column 1) :=
  reduction.laws.basis_eq

/-- The retained basis inverse has unit scalar. -/
theorem basisInverse_scalar {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : LeadingReduction matrix) : reduction.basisInverse.scalar = 1 :=
  reduction.laws.basisInverse_scalar

/-- The tail uses the original matrix and retained reciprocal. -/
theorem tail_eq {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : LeadingReduction matrix) : reduction.tail = clearingTail matrix reduction.inverse :=
  reduction.laws.tail_eq

/-- The actual adjoint congruence has the original pivot and cached tail. -/
theorem congruence {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : LeadingReduction matrix) :
    mul (mul (adjoint reduction.basis) matrix) reduction.basis = Blocks.diagonal (matrix 0 0) reduction.tail :=
  reduction.laws.congruence

/-- Compute the leading reduction of a Hermitian matrix with a nonzero leading entry.

The reciprocal is computed from that entry; the basis, its original inverse
certificate and the tail reuse the same reciprocal and original matrix. -/
@[expose] def build {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (hermitian : IsHermitian matrix) (nonzero : matrix 0 0 ≠ 0) : LeadingReduction matrix :=
  let inverse := Gaussian.Field.inv (matrix 0 0)
  let column := clearingColumn matrix inverse
  let lower := Triangular.lower 1 column 1
  let basis := Rectangular.transpose lower
  let basisInverse := ScaledInverse.transpose
    (Triangular.lowerInverse (1 : Canonical) 1 column 1 (one_mul 1) 1 (one_mul 1))
  let tail := clearingTail matrix inverse
  { inverse := inverse
    column := column
    basis := basis
    basisInverse := basisInverse
    tail := tail
    laws :=
      { inverse_eq := rfl
        unit := Gaussian.Field.mul_inv (matrix 0 0) nonzero
        column_eq := rfl
        basis_eq := rfl
        basisInverse_scalar := rfl
        tail_eq := rfl
        congruence := clearing_congruence matrix hermitian inverse (Gaussian.Field.mul_inv _ nonzero) } }

/-- The retained tail of a leading reduction of a Hermitian matrix is Hermitian. -/
theorem tail_hermitian {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : LeadingReduction matrix) (hermitian : IsHermitian matrix) :
    IsHermitian reduction.tail := by
  rw [reduction.tail_eq]
  exact clearingTail_hermitian matrix hermitian reduction.inverse reduction.unit

end LeadingReduction

end Purelib.LinearAlgebra.Matrix.Hermitian
