module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Kernel
public import Purelib.LinearAlgebra.Matrix.Triangular.Inverse
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Field
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Inversion from the retained diagonal of a Hermitian congruence. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq)
open Gaussian.Basic (Canonical conj)
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply matrix_ext)
open Inverse.Scaled.Basic (ScaledInverse)
open Multiplication (mul scaleIdentity scaleIdentity_apply)
open Multiplication renaming mul_apply → matMul_apply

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

The original diagonal and its computed reciprocal table directly assemble the
diagonal inverse matrix without triangular back-substitution; its common scalar is one. -/
@[expose] def diagonalInverseFrom {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (reciprocals : Data.Vector Canonical n)
    (same : reciprocals = result.diagonalReciprocals)
    (nonzero : ∀ index, result.diagonal index index ≠ 0) :
    { inverse : ScaledInverse result.diagonal // inverse.scalar = 1 } :=
  let inv : SquareMatrix Canonical n :=
    matrixOfFn fun row column => if row = column then reciprocals row else 0
  have hMul : ∀ index, result.diagonal index index * reciprocals index = 1 := fun index => by
    rw [same, diagonalReciprocals, vectorOfFn_apply]
    exact Gaussian.Field.mul_inv _ (nonzero index)
  ⟨{ scalar := 1
     inverse := inv
     left_identity := by
       apply matrix_ext
       intro row column
       rw [matMul_apply, scaleIdentity_apply]
       have hTerm : sumFin (fun middle => inv row middle * result.diagonal middle column) =
           sumFin (fun middle => if middle = row then reciprocals row * result.diagonal row column else 0) := by
         apply sumFin_congr
         intro middle
         rw [matrixOfFn_apply]
         by_cases h : row = middle
         · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
         · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul]
       rw [hTerm, sumFin_ite_eq]
       by_cases hrc : row = column
       · subst hrc; rw [ite_eq_left rfl, mul_comm, hMul row]
       · rw [ite_eq_right hrc, result.diagonal_valid row column hrc, mul_zero]
     right_identity := by
       apply matrix_ext
       intro row column
       rw [matMul_apply, scaleIdentity_apply]
       have hTerm : sumFin (fun middle => result.diagonal row middle * inv middle column) =
           sumFin (fun middle => if middle = column then result.diagonal row column * reciprocals column else 0) := by
         apply sumFin_congr
         intro middle
         rw [matrixOfFn_apply]
         by_cases h : middle = column
         · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
         · rw [ite_eq_right h, ite_eq_right h, mul_zero]
       rw [hTerm, sumFin_ite_eq]
       by_cases hrc : row = column
       · subst hrc; rw [ite_eq_left rfl, hMul row]
       · rw [ite_eq_right hrc, result.diagonal_valid row column hrc, zero_mul] }, rfl⟩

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

private theorem diagonal_inverse_offDiag {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix)
    (diagonal : { inverse : ScaledInverse result.diagonal // inverse.scalar = 1 })
    (row col : Fin n) (hne : row ≠ col) : diagonal.val.inverse row col = 0 := by
  have hDiagRow : result.diagonal row row * diagonal.val.inverse row row = 1 := by
    have h := congrArg (fun M => M row row) diagonal.val.right_identity
    rw [matMul_apply, diagonal.property, scaleIdentity_apply, ite_eq_left rfl] at h
    have hTerm : sumFin (fun k => result.diagonal row k * diagonal.val.inverse k row) =
        sumFin (fun k => if k = row then result.diagonal row row * diagonal.val.inverse row row else 0) := by
      apply sumFin_congr
      intro k
      by_cases hk : k = row
      · subst hk; rw [ite_eq_left rfl]
      · rw [ite_eq_right hk, result.diagonal_valid row k (Ne.symm hk), zero_mul]
    rw [hTerm, sumFin_ite_eq] at h
    exact h
  have hOff : result.diagonal row row * diagonal.val.inverse row col = 0 := by
    have h := congrArg (fun M => M row col) diagonal.val.right_identity
    rw [matMul_apply, diagonal.property, scaleIdentity_apply, ite_eq_right hne] at h
    have hTerm : sumFin (fun k => result.diagonal row k * diagonal.val.inverse k col) =
        sumFin (fun k => if k = row then result.diagonal row row * diagonal.val.inverse row col else 0) := by
      apply sumFin_congr
      intro k
      by_cases hk : k = row
      · subst hk; rw [ite_eq_left rfl]
      · rw [ite_eq_right hk, result.diagonal_valid row k (Ne.symm hk), zero_mul]
    rw [hTerm, sumFin_ite_eq] at h
    exact h
  calc
    diagonal.val.inverse row col = 1 * diagonal.val.inverse row col := (one_mul _).symm
    _ = (diagonal.val.inverse row row * result.diagonal row row) * diagonal.val.inverse row col := by
      rw [mul_comm (diagonal.val.inverse row row), hDiagRow]
    _ = diagonal.val.inverse row row * (result.diagonal row row * diagonal.val.inverse row col) := by
      ring0
    _ = 0 := by rw [hOff, mul_zero]

/-- Construct a two-sided inverse of the original matrix from its retained diagonalization.

The diagonal inverse uses the same computed reciprocal table. The actual
inverse basis and congruence identify the composed matrix with the original. -/
@[expose] def matrixInverseFrom {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix)
    (diagonal : { inverse : ScaledInverse result.diagonal // inverse.scalar = 1 }) :
    { inverse : ScaledInverse matrix // inverse.scalar = 1 } :=
  let diagEntries : Data.Vector Canonical n := vectorOfFn fun k => diagonal.val.inverse k k
  let inv : SquareMatrix Canonical n :=
    matrixOfFn fun row col =>
      sumFin fun k => result.basis row k * (diagEntries k * conj (result.basis col k))
  have hInvEq : inv = mul result.basis (mul diagonal.val.inverse (adjoint result.basis)) := by
    apply matrix_ext
    intro row col
    rw [matrixOfFn_apply, matMul_apply]
    apply sumFin_congr
    intro k
    rw [vectorOfFn_apply, matMul_apply]
    have hInner : sumFin (fun l => diagonal.val.inverse k l * adjoint result.basis l col) =
        sumFin (fun l => if l = k then diagonal.val.inverse k k * conj (result.basis col k) else 0) := by
      apply sumFin_congr
      intro l
      by_cases hlk : l = k
      · subst hlk; rw [ite_eq_left rfl, adjoint_apply]
      · rw [ite_eq_right hlk, diagonal_inverse_offDiag result diagonal k l (Ne.symm hlk), zero_mul]
    rw [hInner, sumFin_ite_eq]
  ⟨{ scalar := 1
     inverse := inv
     left_identity := by
       let combined := (result.adjointInverseBasis.mul rfl diagonal.val diagonal.property).mul rfl
         (result.basisInverse.symm result.basisInverse_scalar) rfl
       have hEq : inv = combined.inverse := hInvEq
       rw [hEq]
       exact (congrArg (fun candidate => mul combined.inverse candidate) result.inverse_congruence.symm).trans
         combined.left_identity
     right_identity := by
       let combined := (result.adjointInverseBasis.mul rfl diagonal.val diagonal.property).mul rfl
         (result.basisInverse.symm result.basisInverse_scalar) rfl
       have hEq : inv = combined.inverse := hInvEq
       rw [hEq]
       exact (congrArg (fun candidate => mul candidate combined.inverse) result.inverse_congruence.symm).trans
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
