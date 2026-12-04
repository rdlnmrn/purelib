module

public import Purelib.LinearAlgebra.PolynomialMatrix.Determinant
public import Purelib.Polynomial.Dense.Bivariate.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Algebra.Field.ExplicitField
import Purelib.LinearAlgebra.Matrix.Minor

/-! Finite Laplace determinants with bivariate polynomial entries. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Determinant.Bivariate

open Purelib
open Purelib.Algebra.Field (ExplicitField)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.Polynomial.Dense.Bivariate

variable {K : Type*} [ExplicitField K] [DecidableEq K]

/-- The actual first-column Laplace determinant with finite bivariate entries. -/
@[expose] def determinant : (n : Nat) → SquareMatrix (Basic.DenseBivariate K) n →
    Basic.DenseBivariate K
  | 0, _ => Basic.constant 1
  | n + 1, matrix =>
    (List.ofFn fun row : Fin (n + 1) =>
      Basic.mul (Basic.constant ((-1 : K) ^ (row : Nat)))
        (Basic.mul (matrix row 0)
          (determinant n (SquareMatrix.Minor.scalarFirstColumnMinor matrix row)))).foldl
      Basic.add Basic.zero

private theorem eval_fold (outer inner : K) (values : List (Basic.DenseBivariate K))
    (accumulator : Basic.DenseBivariate K) :
    Basic.eval (values.foldl Basic.add accumulator) outer inner =
      (values.map (fun value => Basic.eval value outer inner)).foldl (fun a b => a + b)
        (Basic.eval accumulator outer inner) := by
  induction values generalizing accumulator with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons, ih, Basic.eval_add, List.map_cons, List.foldl_cons]

/-- Both-variable evaluation recovers the scalar Laplace determinant of the same entries. -/
theorem eval_determinant (outer inner : K) :
    ∀ (n : Nat) (matrix : SquareMatrix (Basic.DenseBivariate K) n),
    Basic.eval (determinant n matrix) outer inner =
      SquareMatrix.Determinant.Laplace.scalarDeterminant n
        (SquareMatrix.matrixOfFn fun row column => Basic.eval (matrix row column) outer inner)
  | 0, _ => Basic.eval_constant 1 outer inner
  | n + 1, matrix => by
    rw [determinant, SquareMatrix.Determinant.Laplace.scalarDeterminant,
      eval_fold, Basic.eval_zero, Data.List.OfFn.Basic.map_ofFn]
    apply congrArg (fun values : List K => values.foldl (fun a b => a + b) 0)
    apply Data.List.OfFn.Basic.ofFn_congr
    intro row
    change Basic.eval
      (Basic.mul (Basic.constant ((-1 : K) ^ (row : Nat)))
        (Basic.mul (matrix row 0)
          (determinant n (SquareMatrix.Minor.scalarFirstColumnMinor matrix row)))) outer inner = _
    rw [Basic.eval_mul, Basic.eval_constant,
      Basic.eval_mul, eval_determinant]
    have minorEqual := SquareMatrix.Determinant.Laplace.scalarDeterminant_congr
      (SquareMatrix.matrixOfFn fun i j =>
        Basic.eval (SquareMatrix.Minor.scalarFirstColumnMinor matrix row i j) outer inner)
      (SquareMatrix.Minor.scalarFirstColumnMinor
        (SquareMatrix.matrixOfFn fun i j => Basic.eval (matrix i j) outer inner) row)
      (fun i j => by
        rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.Minor.scalarFirstColumnMinor,
          SquareMatrix.matrixOfFn_apply, SquareMatrix.Minor.scalarFirstColumnMinor,
          SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply])
    rw [minorEqual, SquareMatrix.matrixOfFn_apply]
    exact (mul_assoc _ _ _).symm

end Purelib.LinearAlgebra.PolynomialMatrix.Determinant.Bivariate
