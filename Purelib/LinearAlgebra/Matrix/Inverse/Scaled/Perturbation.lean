module

public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Norm
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! Quantitative stability of the action of a retained scaled inverse. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic.ScaledInverse

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Multiplication (matrixVector matrixVector_add)
open Vector.Basic (zipWith_apply)

/-- A small matrix error preserves a quarter of the inverse's original action gap.

The equality retains the actual original matrix and the candidate and error
matrices. The finite dimension factor is the one from the matrix action bound. -/
theorem perturbation_action_lower {n : Nat} {matrix : SquareMatrix Canonical n}
    (inverse : ScaledInverse matrix) (unit : inverse.scalar = 1)
    (candidate error : SquareMatrix Canonical n)
    (same : matrix = SquareMatrix.add candidate error)
    (small : 4 * ((n : Rational) * Norm.matrix error) ≤ inverse.actionMajorant⁻¹)
    (vector : Data.Vector Canonical n) :
    (inverse.actionMajorant⁻¹ / 4) * Norm.vector vector ≤
      Norm.vector (matrixVector candidate vector) := by
  let lower := (inverse.actionMajorant⁻¹ / 4) * Norm.vector vector
  have scalar : 4 * (inverse.actionMajorant⁻¹ / 4) = inverse.actionMajorant⁻¹ := by
    change (4 : Rational) * (inverse.actionMajorant⁻¹ * (4 : Rational)⁻¹) = _
    rw [← mul_assoc, show (4 : Rational) * inverse.actionMajorant⁻¹ =
      inverse.actionMajorant⁻¹ * 4 by ring1, mul_assoc]
    have h : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
    rw [h, mul_one]
  have errorUpper : Norm.vector (matrixVector error vector) ≤ lower := by
    have paid := mul_le_mul_of_nonneg_right_direct small (Norm.vector_nonnegative vector)
    have paid' : ((n : Rational) * Norm.matrix error) * Norm.vector vector ≤ lower := by
      apply le_of_mul_le_mul_right_direct (c := (4 : Rational)) _ (by decide +kernel)
      dsimp [lower]
      calc
        _ = (4 * ((n : Rational) * Norm.matrix error)) * Norm.vector vector := by ring1
        _ ≤ inverse.actionMajorant⁻¹ * Norm.vector vector := paid
        _ = ((inverse.actionMajorant⁻¹ / 4) * Norm.vector vector) * 4 := by
          calc
            _ = (4 * (inverse.actionMajorant⁻¹ / 4)) * Norm.vector vector :=
              congrArg (fun x : Rational => x * Norm.vector vector) scalar.symm
            _ = _ := by ring1
    exact (Norm.matrixVector_le error vector).trans paid'
  have sumLower : 4 * lower ≤
      Norm.vector (Data.Vector.zipWith (fun x y : Canonical => x + y)
        (matrixVector error vector) (matrixVector candidate vector)) := by
    have sameAction : Norm.vector (matrixVector matrix vector) =
        Norm.vector (Data.Vector.zipWith (fun x y : Canonical => x + y)
          (matrixVector error vector) (matrixVector candidate vector)) := by
      apply Norm.vector_congr
      intro index
      rw [same, matrixVector_add, zipWith_apply]
      ring1
    calc
      4 * lower = inverse.actionMajorant⁻¹ * Norm.vector vector := by
        dsimp [lower]
        calc
          _ = (4 * (inverse.actionMajorant⁻¹ / 4)) * Norm.vector vector := by ring1
          _ = _ := congrArg (fun x : Rational => x * Norm.vector vector) scalar
      _ ≤ Norm.vector (matrixVector matrix vector) := inverse.action_lower unit vector
      _ = _ := sameAction
  have addition := Norm.vector_add_le_parameter 1 (by decide +kernel)
    (matrixVector error vector) (matrixVector candidate vector)
  have addition' : Norm.vector (Data.Vector.zipWith (fun x y : Canonical => x + y)
      (matrixVector error vector) (matrixVector candidate vector)) ≤
      2 * (Norm.vector (matrixVector error vector) + Norm.vector (matrixVector candidate vector)) := by
    have constants : ((1 : Rational) + 1) / 1 = 2 := by decide +kernel
    rw [constants] at addition
    convert addition using 1; ring1
  have twice : 2 * lower ≤ Norm.vector (matrixVector error vector) +
      Norm.vector (matrixVector candidate vector) := by
    apply le_of_mul_le_mul_right_direct (c := (2 : Rational)) _ (by decide +kernel)
    have bound := sumLower.trans addition'
    have lhs : (2 * lower) * 2 = 4 * lower := by ring1
    have rhs : (Norm.vector (matrixVector error vector) +
        Norm.vector (matrixVector candidate vector)) * 2 =
        2 * (Norm.vector (matrixVector error vector) +
          Norm.vector (matrixVector candidate vector)) := by ring1
    rw [lhs, rhs]
    exact bound
  have remainder : 2 * lower - Norm.vector (matrixVector error vector) ≤
      Norm.vector (matrixVector candidate vector) :=
    sub_le_iff_le_add_direct.mpr (by
      have sameSum : Norm.vector (matrixVector candidate vector) +
          Norm.vector (matrixVector error vector) = Norm.vector (matrixVector error vector) +
          Norm.vector (matrixVector candidate vector) := by ring1
      rw [sameSum]
      exact twice)
  calc
    lower = 2 * lower - lower := by ring1
    _ ≤ 2 * lower - Norm.vector (matrixVector error vector) :=
      sub_le_sub_left_direct errorUpper _
    _ ≤ _ := remainder

end Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic.ScaledInverse
