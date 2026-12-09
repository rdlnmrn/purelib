module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Elimination
public import Purelib.LinearAlgebra.Matrix.Hermitian.Pivot
public import Purelib.LinearAlgebra.Matrix.Permutation
public import Purelib.LinearAlgebra.Matrix.Pivot
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite pivot selection and one-step Hermitian congruence reduction. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical conj)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Multiplication (mul)
open Inverse.Scaled.Basic (ScaledInverse)

private theorem conj_one : conj (1 : Canonical) = 1 := by
  apply Gaussian.Basic.ext
  · rfl
  · exact neg_zero

/-- The finite transposition matrix is its own Gaussian adjoint. -/
theorem permutation_adjoint {n : Nat} (pivot : Fin (n + 1)) :
    adjoint (Permutation.matrix (K := Canonical) pivot) = Permutation.matrix pivot := by
  apply matrix_ext
  intro row column
  rw [adjoint_apply, Permutation.matrix, Permutation.swapRows_apply,
    Permutation.swapRows_apply, Multiplication.scaleIdentity_apply, Multiplication.scaleIdentity_apply]
  by_cases equal : Fin.swapZero pivot column = row
  · have reverse : Fin.swapZero pivot row = column := by
      have h := congrArg (Fin.swapZero pivot) equal
      rw [Fin.swapZero_involutive] at h
      exact h.symm
    rw [ite_eq_left equal, ite_eq_left reverse, conj_one]
  · have reverse : Fin.swapZero pivot row ≠ column := by
      intro h
      apply equal
      have twice := congrArg (Fin.swapZero pivot) h
      rw [Fin.swapZero_involutive] at twice
      exact twice.symm
    rw [ite_eq_right equal, ite_eq_right reverse, Gaussian.Basic.conj_zero]

/-- Simultaneously transposing the same original row and column preserves Hermitian entries. -/
theorem permuted_hermitian {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (hermitian : IsHermitian matrix) (pivot : Fin (n + 1)) :
    IsHermitian (Permutation.pivotMatrix matrix pivot pivot) := by
  intro row column
  unfold Permutation.pivotMatrix
  rw [Permutation.swapColumns_apply, Permutation.swapRows_apply,
    Permutation.swapColumns_apply, Permutation.swapRows_apply]
  exact hermitian _ _

/-- A simultaneous row and column transposition is congruence by its retained matrix. -/
theorem permuted_congruence {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (pivot : Fin (n + 1)) :
    mul (mul (adjoint (Permutation.matrix pivot)) matrix) (Permutation.matrix pivot) =
      Permutation.pivotMatrix matrix pivot pivot := by
  rw [permutation_adjoint]
  change Rectangular.mul (Rectangular.mul (Permutation.matrix pivot) matrix) (Permutation.matrix pivot) = _
  exact (Permutation.pivotMatrix_eq_mul matrix pivot pivot).symm

/-- The leading entry after a simultaneous transposition is the original chosen diagonal entry. -/
theorem permuted_head {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (pivot : Fin (n + 1)) : Permutation.pivotMatrix matrix pivot pivot 0 0 = matrix pivot pivot := by
  unfold Permutation.pivotMatrix
  rw [Permutation.swapColumns_apply, Permutation.swapRows_apply, Fin.swapZero_zero]

/-- A two-stage basis change is the corresponding composition of Hermitian congruences. -/
theorem congruence_mul {n : Nat} (matrix first second : SquareMatrix Canonical n) :
    mul (mul (adjoint (mul first second)) matrix) (mul first second) =
      mul (mul (adjoint second) (mul (mul (adjoint first) matrix) first)) second := by
  rw [adjoint_mul]
  rw [Multiplication.mul_assoc (adjoint second) (adjoint first) matrix,
    Multiplication.mul_assoc (adjoint second) (mul (adjoint first) matrix) (mul first second),
    ← Multiplication.mul_assoc (mul (adjoint first) matrix) first second,
    ← Multiplication.mul_assoc (adjoint second) (mul (mul (adjoint first) matrix) first) second]

set_option genInjectivity false in
/-- One reduction retains a preliminary basis change and the resulting leading reduction.

The intermediate matrix is the actual congruence of the original matrix. Its
inverse certificate and the leading reduction refer to those same retained matrices. -/
structure Reduction {n : Nat} (matrix : SquareMatrix Canonical (n + 1)) where
  /-- The selected nonzero entry and its original bounded coordinates. -/
  pivot : Matrix.Pivot.Entry (fun row column => matrix row column)
  /-- The original-coordinate preliminary basis. -/
  basis : SquareMatrix Canonical (n + 1)
  /-- A two-sided inverse of the same basis. -/
  basisInverse : ScaledInverse basis
  /-- The preliminary inverse has unit scalar. -/
  basisInverse_scalar : basisInverse.scalar = 1
  /-- The actual Hermitian matrix after the preliminary congruence. -/
  prepared : SquareMatrix Canonical (n + 1)
  /-- The prepared matrix is the congruence of the original input. -/
  prepared_eq : prepared = mul (mul (adjoint basis) matrix) basis
  /-- The prepared original-coordinate matrix remains Hermitian. -/
  prepared_hermitian : IsHermitian prepared
  /-- The computed leading reduction of that prepared matrix. -/
  leading : LeadingReduction prepared

constructive_injectivity Reduction

namespace Reduction

/-- Compose the preliminary basis with the actual leading elimination basis. -/
@[expose] def finalBasis {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : Reduction matrix) : SquareMatrix Canonical (n + 1) :=
  matrixOfFn fun row col =>
    Fin.cases (reduction.basis row 0)
      (fun j =>
        let b := reduction.basis row j.succ
        let c := reduction.leading.column j
        if c = 0 then b
        else
          let b0 := reduction.basis row 0
          if b0 = 0 then b
          else if b0 = 1 then b + c
          else b + b0 * c) col

/-- `finalBasis` equals the explicit matrix product of the preliminary and leading bases. -/
theorem finalBasis_eq_mul {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : Reduction matrix) :
    reduction.finalBasis = mul reduction.basis reduction.leading.basis := by
  apply matrix_ext
  intro row col
  rw [finalBasis, matrixOfFn_apply, reduction.leading.basis_eq]
  change _ = Rectangular.mul reduction.basis (Rectangular.transpose (Triangular.lower 1 reduction.leading.column 1))
    row col
  refine Fin.cases_induction ?_ (fun j => ?_) col
  · change reduction.basis row 0 =
      Rectangular.mul reduction.basis (Rectangular.transpose (Triangular.lower 1 reduction.leading.column 1)) row 0
    rw [Triangular.mul_transpose_lower_zero, one_mul]
  · rw [Fin.cases_succ, Triangular.mul_transpose_lower_succ, one_mul,
      add_comm (reduction.leading.column j * reduction.basis row 0),
      mul_comm (reduction.leading.column j)]
    dsimp only
    by_cases hc : reduction.leading.column j = 0
    · rw [ite_eq_left hc, hc, mul_zero, add_zero]
    · rw [ite_eq_right hc]
      by_cases hb0 : reduction.basis row 0 = 0
      · rw [ite_eq_left hb0, hb0, zero_mul, add_zero]
      · rw [ite_eq_right hb0]
        by_cases hb1 : reduction.basis row 0 = 1
        · rw [ite_eq_left hb1, hb1, one_mul]
        · rw [ite_eq_right hb1]

/-- Compose both retained inverse certificates in reverse order. -/
@[expose] def finalInverse {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : Reduction matrix) : ScaledInverse reduction.finalBasis :=
  let prod := ScaledInverse.mul reduction.basisInverse reduction.basisInverse_scalar
    reduction.leading.basisInverse reduction.leading.basisInverse_scalar
  { scalar := 1
    inverse := prod.inverse
    left_identity := by
      rw [finalBasis_eq_mul]
      exact prod.left_identity
    right_identity := by
      rw [finalBasis_eq_mul]
      exact prod.right_identity }

/-- The final composed inverse certificate has unit scalar. -/
theorem finalInverse_scalar {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : Reduction matrix) : reduction.finalInverse.scalar = 1 := rfl

/-- The composed basis reduces the original matrix to the retained pivot and tail. -/
theorem finalCongruence {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : Reduction matrix) :
    mul (mul (adjoint reduction.finalBasis) matrix) reduction.finalBasis =
      Blocks.diagonal (reduction.prepared 0 0) reduction.leading.tail := by
  rw [finalBasis_eq_mul, congruence_mul, ← reduction.prepared_eq, reduction.leading.congruence]

end Reduction

/-- The pivot shear has the retained negated shear as a unit-scaled inverse. -/
@[expose] def pivotShearInverse {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (first last : Fin (n + 1)) (firstZero : matrix first first = 0)
    (nonzero : matrix first last ≠ 0) : ScaledInverse (shear first last (conj (matrix first last))) where
  scalar := 1
  inverse := shear first last (-conj (matrix first last))
  left_identity := (shear_pivot_inverse matrix first last firstZero nonzero).2
  right_identity := (shear_pivot_inverse matrix first last firstZero nonzero).1

namespace Reduction

/-- Reduce an original nonzero diagonal entry after its simultaneous coordinate transposition. -/
@[expose] def ofDiagonal {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (hermitian : IsHermitian matrix) (pivot : Fin (n + 1))
    (nonzero : matrix pivot pivot ≠ 0) : Reduction matrix := by
  let basis := Permutation.matrix (K := Canonical) pivot
  let prepared := Permutation.pivotMatrix matrix pivot pivot
  have preparedHermitian : IsHermitian prepared := permuted_hermitian matrix hermitian pivot
  have pivotNonzero : prepared 0 0 ≠ 0 := by
    rw [permuted_head]
    exact nonzero
  exact
    { pivot := ⟨pivot, pivot, nonzero⟩
      basis := basis
      basisInverse := Permutation.inverse pivot
      basisInverse_scalar := rfl
      prepared := prepared
      prepared_eq := (permuted_congruence matrix pivot).symm
      prepared_hermitian := preparedHermitian
      leading := LeadingReduction.build prepared preparedHermitian pivotNonzero }

/-- Reduce an original off-diagonal entry after its shear and coordinate transposition.

Both selected diagonal entries vanish. The same original off-diagonal entry
determines the shear, its inverse and the proved nonzero resulting pivot. -/
@[expose] def ofOffDiagonal {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (hermitian : IsHermitian matrix) (first last : Fin (n + 1))
    (firstZero : matrix first first = 0) (lastZero : matrix last last = 0)
    (nonzero : matrix first last ≠ 0) : Reduction matrix := by
  let shearBasis := shear first last (conj (matrix first last))
  let permutation := Permutation.matrix (K := Canonical) first
  let basis := mul shearBasis permutation
  let moved := mul (mul (adjoint shearBasis) matrix) shearBasis
  let prepared := Permutation.pivotMatrix moved first first
  have movedHermitian : IsHermitian moved := congruence shearBasis hermitian
  have preparedHermitian : IsHermitian prepared := permuted_hermitian moved movedHermitian first
  have movedNonzero : moved first first ≠ 0 :=
    shear_pivot_ne_zero matrix hermitian first last firstZero lastZero nonzero
  have preparedNonzero : prepared 0 0 ≠ 0 := by
    rw [permuted_head]
    exact movedNonzero
  exact
    { pivot := ⟨first, last, nonzero⟩
      basis := basis
      basisInverse := ScaledInverse.mul (pivotShearInverse matrix first last firstZero nonzero) rfl
        (Permutation.inverse first) rfl
      basisInverse_scalar := rfl
      prepared := prepared
      prepared_eq := (permuted_congruence moved first).symm.trans
        (congruence_mul matrix shearBasis permutation).symm
      prepared_hermitian := preparedHermitian
      leading := LeadingReduction.build prepared preparedHermitian preparedNonzero }

end Reduction

set_option genInjectivity false in
/-- A finite Hermitian pivot scan either certifies the original zero matrix or reduces it. -/
inductive ReductionResult {n : Nat} (matrix : SquareMatrix Canonical (n + 1)) where
  /-- Every original matrix entry is zero. -/
  | zero (allZero : ∀ row column, matrix row column = 0)
  /-- An actual invertible congruence reduces one nonzero original matrix. -/
  | reduced (reduction : Reduction matrix)

constructive_injectivity ReductionResult

/-- Scan a nonempty Hermitian matrix and execute one complete congruence reduction.

The diagonal scan is exhausted first. If it finds no pivot, the complete
original-entry scan either certifies the zero matrix or selects the actual
off-diagonal entry used by the shear. -/
@[expose] def reduce {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (hermitian : IsHermitian matrix) : ReductionResult matrix :=
  match Matrix.Pivot.scanRow (fun index => matrix index index) with
  | .found pivot nonzero => .reduced (Reduction.ofDiagonal matrix hermitian pivot nonzero)
  | .zero diagonalZero =>
    match Matrix.Pivot.scan (fun row column => matrix row column) with
    | .found first last nonzero =>
      .reduced (Reduction.ofOffDiagonal matrix hermitian first last
        (diagonalZero first) (diagonalZero last) nonzero)
    | .zero allZero => .zero allZero

end Purelib.LinearAlgebra.Matrix.Hermitian
