module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Negative
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Construction

/-! Invariance of Hermitian inertia under an invertible basis change. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Multiplication (mul)
open Inverse.Scaled.Basic (ScaledInverse)

/-- Invertible congruence preserves all three counts of retained diagonalizations.

The basis and its two-sided unit-scaled inverse belong to the displayed
congruence. The proof composes that basis with the target's retained basis and
compares the resulting diagonal with the original retained diagonalization. -/
theorem signCounts_congruence {n : Nat} {matrix basis : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (inverse : ScaledInverse basis) (unit : inverse.scalar = 1)
    (source : Diagonalization matrix)
    (target : Diagonalization (mul (mul (adjoint basis) matrix) basis)) :
    source.signCounts = target.signCounts := by
  let composed : Diagonalization matrix :=
    { history := source.history
      basis := mul basis target.basis
      basisInverse := ScaledInverse.mul inverse unit target.basisInverse target.basisInverse_scalar
      basisInverse_scalar := rfl
      diagonal := target.diagonal
      diagonal_valid := target.diagonal_valid
      congruence := by rw [congruence_mul, target.congruence] }
  exact signCounts_eq hermitian source composed

end Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
