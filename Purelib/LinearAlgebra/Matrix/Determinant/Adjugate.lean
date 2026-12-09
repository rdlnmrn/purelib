module

public import Purelib.LinearAlgebra.Matrix.Determinant.Operations

/-! Adjugate entries as determinants with one coordinate column inserted. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Multiplication (mul scaleIdentity)

variable {K : Type*} [ExplicitField K] {n : Nat}

/-- The adjugate entry in row i, column j is the determinant with column i replaced by coordinate vector j. -/
def adjugate (A : SquareMatrix K n) : SquareMatrix K n :=
  matrixOfFn fun i j => scalarDeterminant n (replaceColumn A i (fun k => if k = j then 1 else 0))

/-- Read the determinant defining a single adjugate entry. -/
theorem adjugate_apply (A : SquareMatrix K n) (i j : Fin n) :
    adjugate A i j = scalarDeterminant n (replaceColumn A i (fun k => if k = j then 1 else 0)) := by
  unfold adjugate
  rw [matrixOfFn_apply]

/-- Multiplying by the adjugate on the left scales the identity by the original determinant. -/
theorem adjugate_mul [DecidableEq K] (A : SquareMatrix K n) :
    mul (adjugate A) A = scaleIdentity (scalarDeterminant n A) := by
  apply matrix_ext
  intro i k
  let C := replaceColumn A i (fun r => A r k)
  let I : SquareMatrix K n := scaleIdentity 1
  have expand := column_combination I C i (fun j => A j k) (fun r => by
    rw [replaceColumn_same]
    refine (sumFin_ite_eq r (fun j => A j k)).symm.trans (sumFin_congr fun j => ?_)
    change _ = _ * scaleIdentity (1 : K) r j
    rw [Multiplication.scaleIdentity_apply]
    by_cases same : j = r
    · rw [ite_eq_left same, ite_eq_left same.symm, mul_one]
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same), mul_zero])
  have reading : mul (adjugate A) A i k = scalarDeterminant n C := by
    rw [Multiplication.mul_apply, expand]
    apply sumFin_congr
    intro j
    rw [adjugate_apply, mul_comm]
    apply congrArg (fun d => A j k * d)
    apply scalarDeterminant_congr
    intro r c
    rw [matrixOfFn_apply]
    by_cases same : c = i
    · subst c
      rw [ite_eq_left rfl, replaceColumn_same, show I r j = _ from Multiplication.scaleIdentity_apply (1 : K) r j]
    · rw [ite_eq_right same, replaceColumn_other _ _ _ _ _ same, replaceColumn_other _ _ _ _ _ same]
  rw [reading, Multiplication.scaleIdentity_apply]
  by_cases same : i = k
  · rw [ite_eq_left same]
    apply scalarDeterminant_congr
    intro r c
    by_cases atCol : c = i
    · subst c
      rw [replaceColumn_same, same]
    · exact replaceColumn_other _ _ _ _ _ atCol
  · rw [ite_eq_right same]
    apply repeatedColumns_zero C i k same
    intro r
    rw [replaceColumn_same, replaceColumn_other _ _ _ _ _ (Ne.symm same)]

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace

end
