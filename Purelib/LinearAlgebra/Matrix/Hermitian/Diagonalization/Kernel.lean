module
public import Purelib.LinearAlgebra.Vector.Unit

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity
import Purelib.LinearAlgebra.Matrix.Pivot
import Purelib.Data.Vector.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Kernel vectors from zero coordinates of a retained Hermitian diagonalization. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data
open Gaussian.Basic (Canonical)
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Vector.Unit (unitVector unitVector_apply)
open Multiplication (matrixVector matrixVector_mul matrixVector_scaleIdentity)

set_option genInjectivity false in
/-- A finite diagonal scan retains a zero coordinate or proves every coordinate nonzero. -/
inductive ZeroScan {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) where
  /-- A zero entry retains its original bounded diagonal index. -/
  | found (index : Fin n) (zero : result.diagonal index index = 0)
  /-- Every original diagonal entry was checked and found nonzero. -/
  | clear (nonzero : ∀ index, result.diagonal index index ≠ 0)

constructive_injectivity ZeroScan

/-- Scan every retained diagonal entry for zero in index order.

The result refers to the same diagonalization and reports a bounded index or
complete nonvanishing evidence, including when the dimension is zero. -/
@[expose] def scanZero {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) : ZeroScan result := by
  cases Pivot.scanRow (fun index =>
      if result.diagonal index index = 0 then (1 : Canonical) else 0) with
  | found index nonzero =>
      by_cases zero : result.diagonal index index = 0
      · exact .found index zero
      · rw [ite_eq_right zero] at nonzero
        exact (nonzero rfl).elim
  | zero allZero =>
      exact .clear (fun index zero => by
        have reading := allZero index
        rw [ite_eq_left zero] at reading
        exact (show (1 : Canonical) ≠ 0 by decide +kernel) reading)

/-- Transport a displayed diagonal coordinate through the original retained basis. -/
@[expose] def coordinateVector {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (index : Fin n) : Data.Vector Canonical n :=
  matrixVector result.basis (unitVector index)

/-- The retained inverse basis reads back the transported coordinate unit. -/
theorem inverse_coordinateVector {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (index : Fin n) :
    matrixVector result.basisInverse.inverse (result.coordinateVector index) = unitVector index := by
  unfold coordinateVector
  rw [← matrixVector_mul, result.basisInverse.left_identity, result.basisInverse_scalar,
    matrixVector_scaleIdentity]
  apply Vector.Basic.vector_ext
  intro row
  rw [vectorOfFn_apply, one_mul]

/-- The transported coordinate is nonzero in the original matrix coordinates. -/
theorem coordinateVector_ne_zero {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (index : Fin n) :
    result.coordinateVector index ≠ vectorOfFn (fun _ => 0) := by
  intro vanishes
  have read := result.inverse_coordinateVector index
  rw [vanishes] at read
  change Rectangular.apply result.basisInverse.inverse (vectorOfFn fun _ => 0) = _ at read
  rw [Rectangular.apply_zero] at read
  have coordinate := congrArg (fun vector : Data.Vector Canonical n => vector index) read
  rw [vectorOfFn_apply, unitVector_apply, ite_eq_left rfl] at coordinate
  exact (show (0 : Canonical) ≠ 1 by decide +kernel) coordinate

/-- A zero diagonal coordinate produces a kernel vector of the original matrix.

The vector uses the same retained basis and index; the proof recovers the
original matrix using the retained inverse congruence. -/
theorem matrix_coordinateVector_zero {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (index : Fin n)
    (zero : result.diagonal index index = 0) :
    matrixVector matrix (result.coordinateVector index) = vectorOfFn (fun _ => 0) := by
  have diagonalZero : matrixVector result.diagonal (unitVector index) = vectorOfFn (fun _ => 0) := by
    apply Vector.Basic.vector_ext
    intro row
    rw [matrixVector_unitVector, vectorOfFn_apply]
    by_cases equal : row = index
    · subst row
      exact zero
    · exact result.diagonal_valid row index equal
  calc
    _ = matrixVector
        (Multiplication.mul (Multiplication.mul (adjoint result.basisInverse.inverse) result.diagonal)
          result.basisInverse.inverse) (result.coordinateVector index) :=
      congrArg (fun operator => matrixVector operator (result.coordinateVector index))
        result.inverse_congruence.symm
    _ = _ := by
      rw [matrixVector_mul, matrixVector_mul, result.inverse_coordinateVector, diagonalZero]
      change Rectangular.apply (adjoint result.basisInverse.inverse) (vectorOfFn fun _ => 0) = _
      exact Rectangular.apply_zero _

end Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
