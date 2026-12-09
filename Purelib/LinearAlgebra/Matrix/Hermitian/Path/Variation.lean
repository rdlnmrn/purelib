module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Piece
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Tactic.Ring

/-! Coefficient-computed variation of an original Hermitian matrix piece. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box

/-- The real parameter interval as a closed Gaussian-coordinate box. -/
@[expose] def parameterBox (lower upper : Rational) (ordered : lower ≤ upper) : Box :=
  ⟨lower, upper, 0, 0, ordered, le_rfl⟩

/-- The sum of coefficient-derived squared Lipschitz multipliers of the original entries. -/
@[expose] def RawPiece.variationSlope {n : Nat} (piece : RawPiece n) (box : Box) : Rational :=
  sumFin fun row => sumFin fun column => denseLipschitzBound (piece.entries row column) box

/-- The entrywise difference between two evaluations of the same original piece. -/
@[expose] def RawPiece.variationMatrix {n : Nat} (piece : RawPiece n) (first last : Rational) :
    SquareMatrix Canonical n :=
  SquareMatrix.matrixOfFn fun row column => piece.eval first row column - piece.eval last row column

/-- The parameter's squared displacement from the left endpoint is bounded by the cell width. -/
theorem parameter_displacement_le (lower upper value : Rational)
    (inside : lower ≤ value ∧ value ≤ upper) :
    normSq ((⟨lower, 0⟩ : Canonical) - ⟨value, 0⟩) ≤ (upper - lower) ^ 2 := by
  have bound := pow_le_pow_direct (sub_nonneg_direct inside.1)
    (sub_le_sub_right_direct inside.2 lower) 2
  have same : normSq ((⟨lower, 0⟩ : Canonical) - ⟨value, 0⟩) = (value - lower) ^ 2 := by
    rw [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]
    change (lower - value) * (lower - value) + (0 - 0) * (0 - 0) = (value - lower) ^ 2
    ring1
  rw [same]
  exact bound

/-- The coefficient slope on a single box bounds variation between any two of its real parameters. -/
theorem RawPiece.variationMatrix_le_displacement {n : Nat} (piece : RawPiece n)
    {box : Box} {first last : Rational} (firstInside : box.Contains (⟨first, 0⟩ : Canonical))
    (lastInside : box.Contains (⟨last, 0⟩ : Canonical)) :
    Norm.matrix (piece.variationMatrix first last) ≤
      piece.variationSlope box * normSq ((⟨first, 0⟩ : Canonical) - ⟨last, 0⟩) := by
  unfold Norm.matrix Norm.vector RawPiece.variationMatrix RawPiece.variationSlope
  calc
    _ ≤ sumFin (fun row : Fin n => sumFin fun column : Fin n =>
        denseLipschitzBound (piece.entries row column) box * normSq ((⟨first, 0⟩ : Canonical) - ⟨last, 0⟩)) := by
      apply sumFin_le
      intro row
      apply sumFin_le
      intro column
      rw [SquareMatrix.matrixOfFn, Purelib.Data.Vector.Basic.vectorOfFn_apply,
        Purelib.Data.Vector.Basic.vectorOfFn_apply]
      change normSq (PolynomialMatrix.Evaluation.evalMatrix ⟨first, 0⟩ piece.entries row column -
        PolynomialMatrix.Evaluation.evalMatrix ⟨last, 0⟩ piece.entries row column) ≤ _
      rw [PolynomialMatrix.Evaluation.evalMatrix_apply, PolynomialMatrix.Evaluation.evalMatrix_apply]
      exact normSq_eval_sub_eval_le_denseLipschitzBound _ firstInside lastInside
    _ = sumFin (fun row : Fin n =>
        (sumFin fun column : Fin n => denseLipschitzBound (piece.entries row column) box) *
          normSq ((⟨first, 0⟩ : Canonical) - ⟨last, 0⟩)) := by
      apply Purelib.Algebra.FiniteSum.Fin.sumFin_congr
      intro row
      exact sumFin_mul_right _ _
    _ = _ := sumFin_mul_right _ _

/-- Every coefficient in the sum defining the squared variation slope is nonnegative. -/
theorem RawPiece.variationSlope_nonneg {n : Nat} (piece : RawPiece n) (box : Box) : 0 ≤ piece.variationSlope box :=
  Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative _ (fun row =>
    Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative _ (fun col =>
      (denseLipschitzBound_pos (piece.entries row col) box).le))

/-- The original matrix's squared variation is bounded uniformly on the parameter cell.

Each entry contributes its own computed polynomial Lipschitz multiplier on
the retained parameter box; the resulting sum is multiplied by the squared
width of that same cell. -/
theorem RawPiece.variationMatrix_le {n : Nat} (piece : RawPiece n)
    (lower upper : Rational) (ordered : lower ≤ upper) (value : Rational)
    (inside : lower ≤ value ∧ value ≤ upper) :
    Norm.matrix (piece.variationMatrix lower value) ≤
      piece.variationSlope (parameterBox lower upper ordered) * (upper - lower) ^ 2 := by
  let box := parameterBox lower upper ordered
  have lowerInside : box.Contains (⟨lower, 0⟩ : Canonical) := ⟨le_rfl, ordered, le_rfl, le_rfl⟩
  have valueInside : box.Contains (⟨value, 0⟩ : Canonical) := ⟨inside.1, inside.2, le_rfl, le_rfl⟩
  exact (piece.variationMatrix_le_displacement lowerInside valueInside).trans
    (mul_le_mul_of_nonneg_left_direct (parameter_displacement_le lower upper value inside)
      (piece.variationSlope_nonneg box))

end Purelib.LinearAlgebra.Matrix.Hermitian.Path
