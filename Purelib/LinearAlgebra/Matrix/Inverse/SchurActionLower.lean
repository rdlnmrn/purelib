module
public import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Blocks
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.LinearAlgebra.Matrix.Schur
import Purelib.LinearAlgebra.Vector.Dot

public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian.Norm

public section

/-! Transport a quantitative left-action bound through the fraction-free Schur step. -/
namespace Purelib.LinearAlgebra.Matrix.Inverse.SchurActionLower

open Purelib
open Purelib.Data.Rat
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Purelib.LinearAlgebra.Vector
open Purelib.LinearAlgebra.Gaussian.Norm (coefficientNormSq)

variable {size : Nat}

/-- Lift a structural coefficient vector through the fraction-free Schur step.

The leading coordinate is the negative left-column pairing; each successor coordinate multiplies the corresponding
original coefficient by the retained matrix head. -/
@[expose] def schurLift (matrix : SquareMatrix Data.Gaussian.Basic.Canonical (size + 1)) (coefficients :
  Data.Vector Data.Gaussian.Basic.Canonical size) : Data.Vector Data.Gaussian.Basic.Canonical (size
  + 1) :=
  Data.Vector.Basic.vectorOfFn fun index => Data.Fin.cases (-(Dot.dot coefficients (Blocks.leftColumn
    matrix)))
    (fun row => Blocks.head matrix * coefficients row) index

/-- The leading coordinate of the lifted vector is the negative left-column pairing. -/
theorem schurLift_zero (matrix : SquareMatrix Data.Gaussian.Basic.Canonical (size + 1)) (coefficients :
  Data.Vector Data.Gaussian.Basic.Canonical size) :
    schurLift matrix coefficients 0 = -(Dot.dot coefficients
      (Blocks.leftColumn matrix)) := by
  rw [schurLift, Data.Vector.Basic.vectorOfFn_apply]
  rfl

/-- Each remaining lifted coordinate is the original coefficient multiplied by the leading matrix entry. -/
theorem schurLift_succ (matrix : SquareMatrix Data.Gaussian.Basic.Canonical (size + 1)) (coefficients :
  Data.Vector Data.Gaussian.Basic.Canonical size) (row : Fin size) :
    schurLift matrix coefficients row.succ = Blocks.head matrix *
      coefficients row := by
  rw [schurLift, Data.Vector.Basic.vectorOfFn_apply]
  rfl

/-- The lifted row-vector action vanishes at the leading column. -/
theorem schurLift_action_zero (matrix : SquareMatrix Data.Gaussian.Basic.Canonical (size + 1)) (coefficients :
  Data.Vector Data.Gaussian.Basic.Canonical size) :
    SquareMatrix.Multiplication.vectorMatrix (schurLift matrix
      coefficients) matrix 0 = 0 := open Purelib.Algebra in by
  rw [Multiplication.vectorMatrix_apply, FiniteSum.Fin.sumFin_succ,
    schurLift_zero]
  have read : FiniteSum.Fin.sumFin (fun row : Fin size => schurLift matrix
    coefficients row.succ * matrix row.succ 0) =
      Blocks.head matrix * Dot.dot coefficients (Blocks.leftColumn matrix) := by
    apply (FiniteSum.Fin.sumFin_congr (fun row => ?_)).trans (FiniteSum.Fin.sumFin_mul_left _ _)
    rw [schurLift_succ, Blocks.leftColumn_apply]
    ring1
  rw [read]
  change -Dot.dot coefficients (Blocks.leftColumn matrix) * Blocks.head matrix + _ = 0
  ring1

/-- The remaining lifted action coordinates equal the action on the fraction-free Schur complement. -/
theorem schurLift_action_succ (matrix : SquareMatrix Data.Gaussian.Basic.Canonical (size + 1)) (coefficients :
  Data.Vector Data.Gaussian.Basic.Canonical size) (column : Fin size) :
    SquareMatrix.Multiplication.vectorMatrix (schurLift matrix
      coefficients) matrix column.succ = SquareMatrix.Multiplication.vectorMatrix coefficients
      (Schur.schur matrix) column := open Purelib.Algebra in by
  rw [Multiplication.vectorMatrix_apply, FiniteSum.Fin.sumFin_succ,
    schurLift_zero]
  have read : FiniteSum.Fin.sumFin (fun row : Fin size => schurLift matrix
    coefficients row.succ * matrix row.succ column.succ) =
      Blocks.head matrix * Multiplication.vectorMatrix coefficients (Blocks.tail
        matrix) column := by
    rw [Multiplication.vectorMatrix_apply, ← FiniteSum.Fin.sumFin_mul_left]
    apply FiniteSum.Fin.sumFin_congr
    intro row
    rw [schurLift_succ, Blocks.tail_apply]
    ring1
  rw [read, Schur.vectorMatrix_schur]
  rw [Blocks.topRow_apply]
  ring1

/-- The lifted coefficient norm is at least the pivot norm times the original coefficient norm. -/
theorem schurLift_norm_lower (matrix : SquareMatrix Data.Gaussian.Basic.Canonical (size + 1)) (coefficients :
  Data.Vector Data.Gaussian.Basic.Canonical size) :
    Basic.normSq (Blocks.head matrix) *
      coefficientNormSq coefficients ≤
      coefficientNormSq (schurLift matrix
      coefficients) := open Purelib.Algebra in by
  unfold coefficientNormSq
  rw [FiniteSum.Fin.sumFin_succ, schurLift_zero]
  have read : FiniteSum.Fin.sumFin (fun row : Fin size => Data.Gaussian.Basic.Canonical.normSq
    (schurLift matrix coefficients row.succ)) =
      Basic.normSq (Blocks.head matrix) * FiniteSum.Fin.sumFin (fun row =>
        Data.Gaussian.Basic.Canonical.normSq (coefficients row)) := by
    apply (FiniteSum.Fin.sumFin_congr (fun row => ?_)).trans (FiniteSum.Fin.sumFin_mul_left _ _)
    calc
      Data.Gaussian.Basic.Canonical.normSq (schurLift matrix coefficients
        row.succ) =
          Basic.normSq (schurLift matrix coefficients
            row.succ) :=
        (Basic.normSq_eq_canonical _).symm
      _ = Basic.normSq (Blocks.head matrix) *
        Basic.normSq (coefficients row) := by
        rw [schurLift_succ, Basic.normSq_mul]
      _ = Basic.normSq (Blocks.head matrix) *
        Data.Gaussian.Basic.Canonical.normSq (coefficients row) :=
        congrArg (fun value : Fraction.Rational => Basic.normSq (Blocks.head
          matrix) * value)
          (Basic.normSq_eq_canonical (coefficients row))
  rw [read]
  apply le_add_of_nonneg_left
  rw [← Basic.normSq_eq_canonical]
  exact Basic.normSq_nonneg _

/-- The lifted matrix-action norm equals the original coefficient action norm on the Schur complement. -/
theorem schurLift_action_norm (matrix : SquareMatrix Data.Gaussian.Basic.Canonical (size + 1)) (coefficients :
  Data.Vector Data.Gaussian.Basic.Canonical size) :
    coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
      (schurLift matrix coefficients) matrix) =
      coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
        coefficients (Schur.schur matrix)) := open Purelib.Algebra in by
  unfold coefficientNormSq
  rw [FiniteSum.Fin.sumFin_succ, schurLift_action_zero]
  change 0 + _ = _
  rw [Fraction.Field.zero_add]
  exact FiniteSum.Fin.sumFin_congr (fun row => congrArg Data.Gaussian.Basic.Canonical.normSq
    (schurLift_action_succ matrix coefficients row))

/-- Transfer an action lower bound to the fraction-free Schur complement.

The resulting coefficient bound is multiplied by the leading pivot squared norm; nonnegativity of the supplied lower
bound is retained. -/
theorem schur_action_lower (matrix : SquareMatrix Data.Gaussian.Basic.Canonical (size + 1)) (lower :
  Fraction.Rational) (nonnegative : 0 ≤ lower)
    (coercive : ∀ coefficients, lower * coefficientNormSq coefficients ≤
      coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
      coefficients matrix))
    (coefficients : Data.Vector Data.Gaussian.Basic.Canonical size) :
    (lower * Basic.normSq (Blocks.head matrix)) *
      coefficientNormSq coefficients ≤
      coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
        coefficients (Schur.schur matrix)) := by
  have lifted := (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (schurLift_norm_lower matrix coefficients) nonnegative).trans
    (coercive (schurLift matrix coefficients))
  rw [schurLift_action_norm] at lifted
  exact (Eq.le (by ring1)).trans lifted

end Purelib.LinearAlgebra.Matrix.Inverse.SchurActionLower
