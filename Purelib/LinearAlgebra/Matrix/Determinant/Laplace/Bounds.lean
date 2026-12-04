module

public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.NatCast
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Tactic.Ring

/-! # Gaussian quadrance bound for the finite Laplace determinant

One displayed entry bound determines a rational bound for every finite
minor by the same first-column recursion as the original determinant.
-/

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra (Matrix)

/-- A uniform entry quadrance bound gives this bound on the original finite determinant quadrance. -/
@[expose] public def normBound (entryBound : Rational) : Nat → Rational
  | 0 => 1
  | n + 1 => ((n + 1 : Nat) : Rational) ^ 2 * (entryBound * normBound entryBound n)

/-- The finite determinant bound is positive for a positive entry bound. -/
public theorem normBound_pos {entryBound : Rational} (positive : 0 < entryBound) :
    ∀ n, 0 < normBound entryBound n
  | 0 => by change (0 : Rational) < 1; decide +kernel
  | n + 1 => Arithmetic.mul_pos_direct
      (Arithmetic.pow_pos_direct (NatCast.natCast_pos_direct _ (Nat.zero_lt_succ n)) 2)
      (Arithmetic.mul_pos_direct positive (normBound_pos positive n))

/-- Bound the original Laplace determinant by the common bound of its finite input entries. -/
public theorem normSq_scalarDeterminant_le {entryBound : Rational} (nonnegative : 0 ≤ entryBound) :
    ∀ (n : Nat) (matrix : Matrix Canonical n),
      (∀ row column, Norm.Basic.normSq (matrix row column) ≤ entryBound) →
      Norm.Basic.normSq (scalarDeterminant n matrix) ≤ normBound entryBound n
  | 0, _, _ => Norm.Basic.normSq_one.le
  | n + 1, matrix, bounded => by
    let terms := fun row : Fin (n + 1) =>
      (-1 : Canonical) ^ row.val * matrix row 0 * scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row)
    change Norm.Basic.normSq (sumFin terms) ≤
      ((n + 1 : Nat) : Rational) ^ 2 * (entryBound * normBound entryBound n)
    apply Norm.Sum.Indexed.normSq_sumFin_le
    intro row
    have minor := normSq_scalarDeterminant_le nonnegative n (Minor.scalarFirstColumnMinor matrix row)
      (fun inner column => by
        rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply]
        exact bounded _ _)
    have sign : Norm.Basic.normSq ((-1 : Canonical) ^ row.val) = 1 := by
      rw [Norm.Power.normSq_pow, Norm.Basic.normSq_neg, Norm.Basic.normSq_one, one_pow]
    change Norm.Basic.normSq ((-1 : Canonical) ^ row.val * matrix row 0 *
      scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row)) ≤ _
    rw [Norm.Basic.normSq_mul, Norm.Basic.normSq_mul, sign, one_mul]
    exact Arithmetic.mul_le_mul_direct (bounded row 0) minor
      (Norm.Basic.normSq_nonneg _) nonnegative

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace
