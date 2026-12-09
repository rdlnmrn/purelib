module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Reduction
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
meta import Purelib.Elab.ConstructiveInjectivity

/-! Executable finite Hermitian congruence diagonalization. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_zero)
open Gaussian.Basic (Canonical conj)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Multiplication (mul)
open Inverse.Scaled.Basic (ScaledInverse)

/-- A structural matrix is diagonal when every entry away from the diagonal is zero. -/
@[expose] def IsDiagonal {n : Nat} (matrix : SquareMatrix Canonical n) : Prop :=
  ∀ row column, row ≠ column → matrix row column = 0

set_option genInjectivity false in
/-- A finite Hermitian reduction history retains each actual original tail and pivot.

The terminal constructor certifies that every entry of its retained matrix is
zero. Each step retains the original one-step reduction and a history of its
actual Schur tail. -/
inductive DiagonalHistory : {n : Nat} → SquareMatrix Canonical n → Type where
  /-- Stop at an original matrix whose every entry is zero. -/
  | zero {n : Nat} (matrix : SquareMatrix Canonical n) (allZero : ∀ row column, matrix row column = 0) :
      DiagonalHistory matrix
  /-- Retain one original reduction and the history of its exact tail. -/
  | step {n : Nat} {matrix : SquareMatrix Canonical (n + 1)} (reduction : Reduction matrix)
      (tail : DiagonalHistory reduction.leading.tail) : DiagonalHistory matrix

constructive_injectivity DiagonalHistory

set_option genInjectivity false in
/-- A Hermitian diagonalization retains its actual congruence and finite history.

The original matrix indexes the reduction history and the proved congruence.
The basis inverse is a two-sided original scaled-inverse certificate at unit
scalar, and the reduced matrix retains all its diagonal entries. -/
structure Diagonalization {n : Nat} (matrix : SquareMatrix Canonical n) where
  /-- The finite reduction history of this same original matrix. -/
  history : DiagonalHistory matrix
  /-- The retained invertible basis in the original coordinates. -/
  basis : SquareMatrix Canonical n
  /-- The actual two-sided inverse certificate of the retained basis. -/
  basisInverse : ScaledInverse basis
  /-- The inverse certificate has unit scalar. -/
  basisInverse_scalar : basisInverse.scalar = 1
  /-- The actual retained diagonal matrix. -/
  diagonal : SquareMatrix Canonical n
  /-- Every retained off-diagonal entry is zero. -/
  diagonal_valid : IsDiagonal diagonal
  /-- The original matrix and retained basis have exactly the retained diagonal as congruence. -/
  congruence : mul (mul (adjoint basis) matrix) basis = diagonal

constructive_injectivity Diagonalization

private theorem conj_one : conj (1 : Canonical) = 1 := by
  apply Gaussian.Basic.ext
  · rfl
  · exact neg_zero

/-- The unit scalar identity is fixed by Gaussian adjoint. -/
theorem adjoint_unit {n : Nat} :
    adjoint (Multiplication.scaleIdentity (n := n) (1 : Canonical)) = Multiplication.scaleIdentity 1 := by
  apply matrix_ext
  intro row column
  rw [adjoint_apply, Multiplication.scaleIdentity_apply, Multiplication.scaleIdentity_apply]
  by_cases equal : row = column
  · rw [ite_eq_left equal, ite_eq_left equal.symm, conj_one]
  · rw [ite_eq_right equal, ite_eq_right (Ne.symm equal), Gaussian.Basic.conj_zero]

/-- A leading diagonal extension of a diagonal matrix is diagonal. -/
theorem diagonal_extension {n : Nat} (pivot : Canonical) {tail : SquareMatrix Canonical n}
    (diagonal : IsDiagonal tail) : IsDiagonal (Blocks.diagonal pivot tail) := by
  intro row column
  refine Fin.cases_induction ?_ (fun row => ?_) row
  · refine Fin.cases_induction ?_ (fun column => ?_) column
    · intro different
      exact (different rfl).elim
    · intro _
      exact Blocks.diagonal_zero_succ pivot tail column
  · refine Fin.cases_induction ?_ (fun column => ?_) column
    · intro _
      exact Blocks.diagonal_succ_zero pivot tail row
    · intro different
      rw [Blocks.diagonal_succ_succ]
      exact diagonal row column (fun equal => different (congrArg Fin.succ equal))

/-- Adjoint commutes with extending a square matrix by a leading unit. -/
theorem adjoint_diagonal_unit {n : Nat} (tail : SquareMatrix Canonical n) :
    adjoint (Blocks.diagonal 1 tail) = Blocks.diagonal 1 (adjoint tail) := by
  apply Blocks.ext
  · rw [adjoint_apply, Blocks.diagonal_zero_zero, Blocks.diagonal_zero_zero, conj_one]
  · intro column
    rw [adjoint_apply, Blocks.diagonal_succ_zero, Blocks.diagonal_zero_succ, Gaussian.Basic.conj_zero]
  · intro row
    rw [adjoint_apply, Blocks.diagonal_zero_succ, Blocks.diagonal_succ_zero, Gaussian.Basic.conj_zero]
  · intro row column
    rw [adjoint_apply, Blocks.diagonal_succ_succ, Blocks.diagonal_succ_succ, adjoint_apply]

/-- Extending a tail basis by a leading unit preserves the pivot and transforms the same tail. -/
theorem diagonal_congruence {n : Nat} (pivot : Canonical) (tail basis : SquareMatrix Canonical n) :
    mul (mul (adjoint (Blocks.diagonal 1 basis)) (Blocks.diagonal pivot tail)) (Blocks.diagonal 1 basis) =
      Blocks.diagonal pivot (mul (mul (adjoint basis) tail) basis) := by
  rw [adjoint_diagonal_unit]
  change Rectangular.mul (Rectangular.mul (Blocks.diagonal 1 (adjoint basis)) (Blocks.diagonal pivot tail))
      (Blocks.diagonal 1 basis) = _
  rw [Blocks.diagonal_mul, one_mul, Blocks.diagonal_mul, mul_one]
  rfl

namespace Diagonalization

/-- Retain a diagonal matrix in its original basis with its given finite reduction history. -/
@[expose] def ofDiagonal {n : Nat} {matrix : SquareMatrix Canonical n} (history : DiagonalHistory matrix)
    (diagonal : IsDiagonal matrix) : Diagonalization matrix where
  history := history
  basis := Multiplication.scaleIdentity 1
  basisInverse := ScaledInverse.identity n
  basisInverse_scalar := rfl
  diagonal := matrix
  diagonal_valid := diagonal
  congruence := by rw [adjoint_unit, Multiplication.unit_mul, Multiplication.mul_unit]

/-- A pointwise zero matrix is diagonalized by the original identity basis. -/
@[expose] def ofZero {n : Nat} (matrix : SquareMatrix Canonical n)
    (allZero : ∀ row column, matrix row column = 0) : Diagonalization matrix :=
  ofDiagonal (.zero matrix allZero) (fun row column _ => allZero row column)

/-- Multiply an `(n + 1) × (n + 1)` basis on the right by `Blocks.diagonal 1 tailBasis`,
skipping zero and unit entries of `tailBasis`. -/
@[expose] def extendBasis {n : Nat} (firstBasis : SquareMatrix Canonical (n + 1))
    (tailBasis : SquareMatrix Canonical n) : SquareMatrix Canonical (n + 1) :=
  matrixOfFn fun row col =>
    Fin.cases (firstBasis row 0)
      (fun j =>
        sumFin fun k : Fin n =>
          let t := tailBasis k j
          if t = 0 then 0 else if t = 1 then firstBasis row k.succ else firstBasis row k.succ * t)
      col

private theorem extendBasis_eq_mul {n : Nat} (firstBasis : SquareMatrix Canonical (n + 1))
    (tailBasis : SquareMatrix Canonical n) :
    extendBasis firstBasis tailBasis = mul firstBasis (Blocks.diagonal 1 tailBasis) := by
  apply matrix_ext
  intro row col
  rw [extendBasis, matrixOfFn_apply, Multiplication.mul_apply, sumFin_succ]
  refine Fin.cases_induction ?_ (fun j => ?_) col
  · change firstBasis row 0 =
      firstBasis row 0 * Blocks.diagonal 1 tailBasis 0 0 +
        sumFin (fun k : Fin n => firstBasis row k.succ * Blocks.diagonal 1 tailBasis k.succ 0)
    rw [Blocks.diagonal_zero_zero, mul_one]
    have hTail0 : sumFin
        (fun k : Fin n => firstBasis row k.succ * Blocks.diagonal 1 tailBasis k.succ 0) = 0 :=
      (sumFin_congr fun k => by
        rw [Blocks.diagonal_succ_zero, mul_zero]).trans sumFin_zero
    rw [hTail0, add_zero]
  · rw [Fin.cases_succ, Blocks.diagonal_zero_succ, mul_zero, zero_add]
    apply sumFin_congr
    intro k
    rw [Blocks.diagonal_succ_succ]
    dsimp only
    by_cases ht0 : tailBasis k j = 0
    · rw [ite_eq_left ht0, ht0, mul_zero]
    · rw [ite_eq_right ht0]
      by_cases ht1 : tailBasis k j = 1
      · rw [ite_eq_left ht1, ht1, mul_one]
      · rw [ite_eq_right ht1]

/-- Extend one actual reduction by a diagonalization of its exact retained tail.

The tail basis and inverse are extended by a leading unit and composed with
the retained one-step basis and inverse. The resulting history keeps the same
reduction and tail owner. -/
@[expose] def extend {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : Reduction matrix) (tail : Diagonalization reduction.leading.tail) : Diagonalization matrix :=
  let firstBasis := reduction.finalBasis
  let basis := extendBasis firstBasis tail.basis
  let extendedInverse := ScaledInverse.diagonal tail.basisInverse tail.basisInverse_scalar
  let prodInverse := ScaledInverse.mul reduction.finalInverse reduction.finalInverse_scalar extendedInverse rfl
  let inverse : ScaledInverse basis :=
    { scalar := 1
      inverse := prodInverse.inverse
      left_identity := by
        change mul prodInverse.inverse (extendBasis firstBasis tail.basis) = _
        rw [extendBasis_eq_mul]; exact prodInverse.left_identity
      right_identity := by
        change mul (extendBasis firstBasis tail.basis) prodInverse.inverse = _
        rw [extendBasis_eq_mul]; exact prodInverse.right_identity }
  let diagonal := Blocks.diagonal (reduction.prepared 0 0) tail.diagonal
  { history := .step reduction tail.history
    basis := basis
    basisInverse := inverse
    basisInverse_scalar := rfl
    diagonal := diagonal
    diagonal_valid := diagonal_extension (reduction.prepared 0 0) tail.diagonal_valid
    congruence := by
      change mul (mul (adjoint (extendBasis firstBasis tail.basis)) matrix) (extendBasis firstBasis tail.basis) = _
      rw [extendBasis_eq_mul, congruence_mul, reduction.finalCongruence, diagonal_congruence, tail.congruence] }

/-- Compute a finite diagonalization of any displayed Hermitian Gaussian matrix.

The recursion decreases the actual structural dimension. A zero scan terminates
with the identity basis; otherwise the exact retained Schur tail is reduced
recursively and its basis and inverse are composed with the current reduction. -/
@[expose] def build : {n : Nat} → (matrix : SquareMatrix Canonical n) →
    IsHermitian matrix → Diagonalization matrix
  | 0, matrix, _ => ofZero matrix (fun row => Fin.elim0 row)
  | _ + 1, matrix, hermitian =>
    match reduce matrix hermitian with
    | .zero allZero => ofZero matrix allZero
    | .reduced reduction =>
      extend reduction (build reduction.leading.tail (reduction.leading.tail_hermitian reduction.prepared_hermitian))

/-- The retained diagonal of a Hermitian matrix is itself Hermitian. -/
theorem diagonal_hermitian {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (hermitian : IsHermitian matrix) : IsHermitian result.diagonal := by
  rw [← result.congruence]
  exact Hermitian.congruence result.basis hermitian

/-- Each retained diagonal entry of a Hermitian matrix is fixed by conjugation. -/
theorem diagonal_entry_conjugate {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (hermitian : IsHermitian matrix) (index : Fin n) :
    result.diagonal index index = conj (result.diagonal index index) :=
  result.diagonal_hermitian hermitian index index

end Diagonalization

end Purelib.LinearAlgebra.Matrix.Hermitian
