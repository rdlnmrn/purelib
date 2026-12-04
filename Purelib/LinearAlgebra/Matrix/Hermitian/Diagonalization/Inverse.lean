module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Kernel
public import Purelib.LinearAlgebra.Matrix.Triangular.Inverse
import Purelib.Data.Gaussian.Field
import Purelib.Data.Vector.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Inversion from the retained diagonal of a Hermitian congruence. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data
open Gaussian.Basic (Canonical)
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Inverse.Scaled.Basic (ScaledInverse)
open Multiplication (mul)

/-- Compute the reciprocal at each original retained diagonal index. -/
@[expose] def diagonalReciprocals {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) : Data.Vector Canonical n :=
  vectorOfFn fun index => Gaussian.Field.inv (result.diagonal index index)

/-- A retained diagonal matrix is upper triangular in the same coordinates. -/
theorem diagonal_upper {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) : Triangular.IsUpper result.diagonal := by
  intro row column before
  apply result.diagonal_valid row column
  intro same
  subst column
  exact (Nat.lt_irrefl _ before)

/-- Construct a two-sided diagonal inverse from the retained reciprocal table.

The original diagonal and its computed reciprocal table are passed directly
to the triangular inverse constructor; its common scalar is one. -/
@[expose] def diagonalInverseFrom {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (reciprocals : Data.Vector Canonical n)
    (same : reciprocals = result.diagonalReciprocals)
    (nonzero : ∀ index, result.diagonal index index ≠ 0) :
    { inverse : ScaledInverse result.diagonal // inverse.scalar = 1 } :=
  Triangular.inverseUpper result.diagonal result.diagonal_upper reciprocals (by
    intro index
    rw [same, diagonalReciprocals, vectorOfFn_apply]
    exact Gaussian.Field.mul_inv _ (nonzero index))

/-- Compute the original diagonal's inverse using its own reciprocal table. -/
@[expose] def diagonalInverse {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (nonzero : ∀ index, result.diagonal index index ≠ 0) :
    { inverse : ScaledInverse result.diagonal // inverse.scalar = 1 } :=
  result.diagonalInverseFrom result.diagonalReciprocals rfl nonzero

/-- The adjoint of the retained inverse basis has the adjoint basis as its inverse. -/
@[expose] def adjointInverseBasis {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) : ScaledInverse (adjoint result.basisInverse.inverse) where
  scalar := 1
  inverse := adjoint result.basis
  left_identity := by
    rw [← adjoint_mul, result.basisInverse.left_identity, result.basisInverse_scalar, adjoint_unit]
  right_identity := by
    rw [← adjoint_mul, result.basisInverse.right_identity, result.basisInverse_scalar, adjoint_unit]

/-- The constructed adjoint inverse-basis certificate has scalar one. -/
theorem adjointInverseBasis_scalar {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) : result.adjointInverseBasis.scalar = 1 := rfl

/-- Construct a two-sided inverse of the original matrix from its retained diagonalization.

The diagonal inverse uses the same computed reciprocal table. The actual
inverse basis and congruence identify the composed matrix with the original. -/
@[expose] def matrixInverseFrom {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix)
    (diagonal : { inverse : ScaledInverse result.diagonal // inverse.scalar = 1 }) :
    { inverse : ScaledInverse matrix // inverse.scalar = 1 } := by
  let first := result.adjointInverseBasis.mul rfl diagonal.val diagonal.property
  let last := result.basisInverse.symm result.basisInverse_scalar
  let combined := first.mul rfl last rfl
  have original := result.inverse_congruence
  exact ⟨{ scalar := 1
           inverse := combined.inverse
           left_identity :=
             (congrArg (fun candidate => mul combined.inverse candidate) original.symm).trans
               combined.left_identity
           right_identity :=
             (congrArg (fun candidate => mul candidate combined.inverse) original.symm).trans
               combined.right_identity }, rfl⟩

/-- Compute an original-matrix inverse from the retained diagonal's nonzero entries. -/
@[expose] def matrixInverse {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (nonzero : ∀ index, result.diagonal index index ≠ 0) :
    { inverse : ScaledInverse matrix // inverse.scalar = 1 } :=
  result.matrixInverseFrom (result.diagonalInverse nonzero)

set_option genInjectivity false in
/-- Computed inverse data with the original diagonal caches and their readbacks. -/
structure ClearInverse {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) where
  /-- Every original diagonal entry is nonzero. -/
  nonzero : ∀ index, result.diagonal index index ≠ 0
  /-- The reciprocal at each retained diagonal index. -/
  reciprocals : Data.Vector Canonical n
  /-- The table contains precisely the computed original reciprocals. -/
  reciprocals_eq : reciprocals = result.diagonalReciprocals
  /-- The inverse of the actual retained diagonal. -/
  diagonal : { inverse : ScaledInverse result.diagonal // inverse.scalar = 1 }
  /-- The diagonal inverse consumes this same reciprocal table. -/
  diagonal_eq : diagonal = result.diagonalInverseFrom reciprocals reciprocals_eq nonzero
  /-- The inverse of the original matrix. -/
  inverse : { inverse : ScaledInverse matrix // inverse.scalar = 1 }
  /-- The original inverse consumes this same retained diagonal inverse. -/
  inverse_eq : inverse = result.matrixInverseFrom diagonal

constructive_injectivity ClearInverse

/-- Compute the original inverse, retaining and reusing both intermediate caches. -/
@[expose] def prepareClear {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (nonzero : ∀ index, result.diagonal index index ≠ 0) :
    ClearInverse result :=
  let reciprocals := result.diagonalReciprocals
  let diagonal := result.diagonalInverseFrom reciprocals rfl nonzero
  { nonzero := nonzero
    reciprocals := reciprocals
    reciprocals_eq := rfl
    diagonal := diagonal
    diagonal_eq := rfl
    inverse := result.matrixInverseFrom diagonal
    inverse_eq := rfl }

set_option genInjectivity false in
/-- The retained diagonalization yields either a singular coordinate or an original inverse.

The singular index belongs to the same retained diagonal. The inverse is a
two-sided certificate for the original matrix, with common scalar one. -/
inductive InverseOrKernel {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) where
  /-- The retained coordinate yields a nonzero original kernel vector. -/
  | singular (index : Fin n) (zero : result.diagonal index index = 0)
  /-- The original matrix has the computed two-sided inverse. -/
  | invertible (clear : ClearInverse result)

constructive_injectivity InverseOrKernel

/-- Execute the diagonal scan and construct the corresponding original-matrix result. -/
@[expose] def prepareInverse {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) : InverseOrKernel result :=
  match result.scanZero with
  | .found index zero => .singular index zero
  | .clear nonzero => .invertible (result.prepareClear nonzero)

end Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
