module
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity

public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Gap
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic

/-! Inversion of a Hermitian matrix near a retained clear diagonalization. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Multiplication (matrixVector)
open Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- A positive action bound rules out a zero coordinate in a retained diagonalization.

The contradiction uses the original basis coordinate and its inverse-basis
readback, including the original bounded index. -/
theorem diagonal_ne_zero_of_action_lower {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) (lower : Rational) (positive : 0 < lower)
    (bound : ∀ vector, lower * Norm.vector vector ≤ Norm.vector (matrixVector matrix vector))
    (index : Fin n) : result.diagonal index index ≠ 0 := by
  intro zero
  let vector := result.coordinateVector index
  have actionZero := result.matrix_coordinateVector_zero index zero
  have zeroNorm : Norm.vector (vectorOfFn (fun _ : Fin n => (0 : Canonical))) = 0 := by
    rw [Norm.vector_ofFn]
    exact (sumFin_congr (fun _ => Gaussian.Norm.Basic.normSq_zero)).trans sumFin_zero
  have bounded := bound vector
  rw [show matrixVector matrix vector = vectorOfFn (fun _ => 0) from actionZero, zeroNorm] at bounded
  have vectorNonpositive : Norm.vector vector ≤ 0 := by
    apply le_of_mul_le_mul_right_direct (c := lower) _ positive
    rw [zero_mul, mul_comm]
    exact bounded
  have vectorZero : Norm.vector vector = 0 :=
    Rat.Fraction.Order.Basic.le_antisymm _ _ vectorNonpositive (Norm.vector_nonnegative vector)
  have readback := Norm.matrixVector_le result.basisInverse.inverse vector
  rw [show matrixVector result.basisInverse.inverse vector = _ from result.inverse_coordinateVector index,
    unitVector_norm, vectorZero, mul_zero] at readback
  exact (show ¬ (1 : Rational) ≤ 0 by decide +kernel) readback

/-- Build a unit inverse of a nearby Hermitian candidate using the retained original gap.

The candidate is diagonalized in its own original coordinates. The computed
error budget proves every diagonal entry nonzero, so the inverse builder uses
the candidate's retained diagonal and basis caches without a supplied inverse. -/
@[expose] def ClearInverse.perturbationInverse {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result)
    (candidate error : SquareMatrix Canonical n) (hermitian : IsHermitian candidate)
    (same : matrix = SquareMatrix.add candidate error)
    (small : 4 * ((n : Rational) * Norm.matrix error) ≤ clear.actionGap) :
    ClearInverse (Diagonalization.build candidate hermitian) :=
  let diagonal := Diagonalization.build candidate hermitian
  let positive := Purelib.Data.Rat.Fraction.Order.Field.div_pos_direct clear.actionGap_pos (by decide +kernel)
  diagonal.prepareClear (diagonal_ne_zero_of_action_lower diagonal (clear.actionGap / 4) positive
    (clear.perturbation_action_lower candidate error same small))

end Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
