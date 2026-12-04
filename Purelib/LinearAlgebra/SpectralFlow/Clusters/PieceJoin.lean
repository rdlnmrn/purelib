module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Mesh
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Chain
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Specialization
import Purelib.Data.Int.Arithmetic

/-! Cluster count comparison across an original matrix-piece join. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial

variable {n : Nat} {first next : RawPiece n}

/-- The same evaluated matrix at an original join has the same characteristic polynomial. -/
theorem join_characteristic
    (entries : ∀ row column, first.eval first.stop row column = next.eval next.start row column) :
    atParameter first.entries ⟨first.stop, 0⟩ = atParameter next.entries ⟨next.start, 0⟩ := by
  unfold atParameter
  rw [normalize_specialization_eq_determinant, normalize_specialization_eq_determinant]
  change (Purelib.LinearAlgebra.PolynomialMatrix.Determinant.determinant n
      (Purelib.LinearAlgebra.PolynomialMatrix.Pencil.coefficients (first.eval first.stop))).normalize =
    (Purelib.LinearAlgebra.PolynomialMatrix.Determinant.determinant n
      (Purelib.LinearAlgebra.PolynomialMatrix.Pencil.coefficients (next.eval next.start))).normalize
  rw [join_matrix_eq entries]

variable {firstHermitian : CoefficientHermitian first} {nextHermitian : CoefficientHermitian next}
variable {firstCell : ParameterCell first} {nextCell : ParameterCell next}
variable {left right epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (ordered : left ≤ right) (height : Rational) (heightPositive : 0 < height)
variable (proper : (spectralRectangle left right height ordered heightPositive).Proper)

/-- Resolved counts agree across an actual matrix join, without identifying the two root owners. -/
theorem counts_transport_across_piece_join
    (firstPrepared : FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := firstHermitian) firstCell)
    (nextPrepared : FullCellPreparation positive budget ordered height heightPositive proper
      (hermitian := nextHermitian) nextCell)
    (firstEnd : firstCell.upper = first.stop) (nextStart : nextCell.lower = next.start)
    (entries : ∀ row column, first.eval first.stop row column = next.eval next.start row column)
    (a b c d : Nat) (firstResolved : firstPrepared.outcome.counts = some (a, b))
    (nextResolved : nextPrepared.outcome.counts = some (c, d)) : a = b ∧ b = c ∧ c = d := by
  have firstEq := firstPrepared.outcome.counts_eq positive budget ordered height heightPositive proper
    firstPrepared.leftBoundary firstPrepared.rightBoundary firstCell.upper ⟨firstCell.ordered, le_rfl⟩
    a b firstResolved
  have nextEq := nextPrepared.outcome.counts_eq positive budget ordered height heightPositive proper
    nextPrepared.leftBoundary nextPrepared.rightBoundary nextCell.upper ⟨nextCell.ordered, le_rfl⟩
    c d nextResolved
  have firstWinding := CellCountOutcome.windings_of_counts positive budget ordered height heightPositive proper
    firstCell.upper ⟨firstCell.ordered, le_rfl⟩ firstPrepared.leftBoundary firstPrepared.rightBoundary
    firstPrepared.outcome a b firstResolved
  have nextWinding := CellCountOutcome.windings_of_counts positive budget ordered height heightPositive proper
    nextCell.upper ⟨nextCell.ordered, le_rfl⟩ nextPrepared.leftBoundary nextPrepared.rightBoundary
    nextPrepared.outcome c d nextResolved
  have middle : (4 : Int) * (b : Int) = 4 * (c : Int) := by
    rw [← firstWinding.2, ← nextWinding.1, firstEnd, nextStart, join_characteristic entries]
  have middleEq : b = c := by
    apply Int.ofNat.inj
    exact Data.Int.Arithmetic.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) middle
  exact ⟨firstEq, middleEq, nextEq⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
