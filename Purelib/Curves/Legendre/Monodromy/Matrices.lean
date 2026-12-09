module

import Purelib.Data.Fin.Two
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Integral.Transpose
import Purelib.LinearAlgebra.Matrix.Integral.Two
import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Dual
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Generators
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Words
public import Purelib.Curves.Legendre.Conventions
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Topology.Knot.Braid.Basic

/-! Exact finite braid and homology matrices for the Legendre loops. -/

public section

namespace Purelib.Curves.Legendre.Monodromy

open Purelib
open Purelib.Curves.Legendre
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Integral
open Purelib.Topology.Knot
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral

/-- The integral two-by-two matrix representation of homology transport. -/
abbrev IntegralMatrix := Basic.IntegralMatrix

/-- The pure braid consisting of two positive lower adjacent half twists. -/
@[expose] def zeroBraid : Word 3 :=
  [Conventions.lowerPositive, Conventions.lowerPositive]

/-- The pure braid consisting of two positive upper adjacent half twists. -/
@[expose] def oneBraid : Word 3 :=
  [Conventions.upperPositive, Conventions.upperPositive]

/-- The inverse braid of traversal around zero followed by one. -/
@[expose] def infinityBraid : Word 3 :=
  (zeroBraid ++ oneBraid).inverse

/-- The standard zero loop fixes every finite branch label. -/
theorem zeroBraid_permutation (label : Fin 3) :
    zeroBraid.permutation.forward label = label := by
  change Conventions.lowerPositive.permutation.forward
      (Conventions.lowerPositive.permutation.forward label) = label
  exact Conventions.lowerPositive.permutation_involutive label

/-- The standard one loop fixes every finite branch label. -/
theorem oneBraid_permutation (label : Fin 3) :
    oneBraid.permutation.forward label = label := by
  change Conventions.upperPositive.permutation.forward
      (Conventions.upperPositive.permutation.forward label) = label
  exact Conventions.upperPositive.permutation_involutive label

/-- The explicit integral homology action of the standard zero loop. -/
@[expose] def zeroMatrix : IntegralMatrix := Two.matrix₂ 1 (-2) 0 1

/-- The explicit integral homology action of the standard one loop. -/
@[expose] def oneMatrix : IntegralMatrix := Two.matrix₂ 1 0 2 1

/-- The explicit integral homology action of the inverse combined loop. -/
@[expose] def infinityMatrix : IntegralMatrix := Two.matrix₂ (-3) 2 (-2) 1

/-- Dual matrices acting on columns of periods evaluated on the transported homology basis.

They are transposes of the direct homology actions above. -/
@[expose] def zeroPeriodMatrix : IntegralMatrix := Transpose.transpose zeroMatrix

/-- Transpose the standard one-loop homology matrix to act on period columns. -/
@[expose] def onePeriodMatrix : IntegralMatrix := Transpose.transpose oneMatrix

/-- Transpose the standard infinity-loop homology matrix to act on period columns. -/
@[expose] def infinityPeriodMatrix : IntegralMatrix := Transpose.transpose infinityMatrix

/-- The standard zero-loop dual period action has the displayed integral entries. -/
theorem zeroPeriodMatrix_explicit :
    zeroPeriodMatrix = Two.matrix₂ 1 0 (-2) 1 := by
  unfold zeroPeriodMatrix zeroMatrix
  rw [Transpose.transpose_matrix₂]

/-- The standard one-loop dual period action has the displayed integral entries. -/
theorem onePeriodMatrix_explicit :
    onePeriodMatrix = Two.matrix₂ 1 2 0 1 := by
  unfold onePeriodMatrix oneMatrix
  rw [Transpose.transpose_matrix₂]

/-- The standard infinity-loop dual period action has the displayed integral entries. -/
theorem infinityPeriodMatrix_explicit :
    infinityPeriodMatrix = Two.matrix₂ (-3) (-2) 2 1 := by
  unfold infinityPeriodMatrix infinityMatrix
  rw [Transpose.transpose_matrix₂]

/-- Folding the zero-loop braid gives its explicit homology matrix. -/
theorem zeroBraid_matrix : Words.wordMatrix zeroBraid = zeroMatrix := by
  change Multiplication.mul (Multiplication.mul Multiplication.identity Generators.lowerPositiveMatrix)
    Generators.lowerPositiveMatrix = Two.matrix₂ 1 (-2) 0 1
  rw [Multiplication.identity_mul_int]
  unfold Generators.lowerPositiveMatrix
  rw [Two.mul_matrix₂]
  rfl

/-- Folding the one-loop braid gives its explicit homology matrix. -/
theorem oneBraid_matrix : Words.wordMatrix oneBraid = oneMatrix := by
  change Multiplication.mul (Multiplication.mul Multiplication.identity Generators.upperPositiveMatrix)
    Generators.upperPositiveMatrix = Two.matrix₂ 1 0 2 1
  rw [Multiplication.identity_mul_int]
  unfold Generators.upperPositiveMatrix
  rw [Two.mul_matrix₂]
  rfl

/-- Folding the inverse combined braid gives the explicit infinity homology matrix. -/
theorem infinityBraid_matrix : Words.wordMatrix infinityBraid = infinityMatrix := by
  change
    Multiplication.mul
      (Multiplication.mul
        (Multiplication.mul
          (Multiplication.mul Multiplication.identity Generators.lowerNegativeMatrix) Generators.lowerNegativeMatrix)
          Generators.upperNegativeMatrix)
        Generators.upperNegativeMatrix = Two.matrix₂ (-3) 2 (-2) 1
  rw [Multiplication.identity_mul_int]
  unfold Generators.lowerNegativeMatrix Generators.upperNegativeMatrix
  rw [Two.mul_matrix₂, Two.mul_matrix₂, Two.mul_matrix₂]
  rfl

/-- The zero-loop braid has the retained dual period matrix. -/
theorem zeroBraid_periodMatrix : Dual.periodMatrix zeroBraid = zeroPeriodMatrix := by
  unfold Dual.periodMatrix zeroPeriodMatrix
  rw [zeroBraid_matrix]

/-- The one-loop braid has the retained dual period matrix. -/
theorem oneBraid_periodMatrix : Dual.periodMatrix oneBraid = onePeriodMatrix := by
  unfold Dual.periodMatrix onePeriodMatrix
  rw [oneBraid_matrix]

/-- The infinity-loop braid has the retained dual period matrix. -/
theorem infinityBraid_periodMatrix : Dual.periodMatrix infinityBraid = infinityPeriodMatrix := by
  unfold Dual.periodMatrix infinityPeriodMatrix
  rw [infinityBraid_matrix]

/-- The two-by-two identity matrix coincides with `Multiplication.identity`. -/
private theorem matrix₂_identity : Two.matrix₂ 1 0 0 1 = Multiplication.identity := by
  apply matrix_ext
  intro row column
  rcases Data.Fin.Two.finTwo_cases row with rowZero | rowOne <;>
    rcases Data.Fin.Two.finTwo_cases column with columnZero | columnOne <;>
    subst row <;> subst column <;> rfl

/-- The infinity homology matrix is a left inverse of the zero-then-one homology action. -/
theorem explicit_loop_product_left :
    Multiplication.mul infinityMatrix (Multiplication.mul oneMatrix zeroMatrix) =
      Multiplication.identity := by
  unfold infinityMatrix oneMatrix zeroMatrix
  rw [Two.mul_matrix₂, Two.mul_matrix₂]
  exact matrix₂_identity

/-- The infinity homology matrix is a right inverse of the zero-then-one homology action. -/
theorem explicit_loop_product_right :
    Multiplication.mul (Multiplication.mul oneMatrix zeroMatrix) infinityMatrix =
      Multiplication.identity := by
  unfold infinityMatrix oneMatrix zeroMatrix
  rw [Two.mul_matrix₂, Two.mul_matrix₂]
  exact matrix₂_identity

/-- In the dual period convention, traversal around zero, then one, then infinity composes as `zeroPeriodMatrix *
onePeriodMatrix * infinityPeriodMatrix`. -/
theorem explicit_period_product_left :
    Multiplication.mul (Multiplication.mul zeroPeriodMatrix onePeriodMatrix) infinityPeriodMatrix =
      Multiplication.identity := by
  unfold zeroPeriodMatrix onePeriodMatrix infinityPeriodMatrix
  rw [← Transpose.transpose_mul, ← Transpose.transpose_mul, explicit_loop_product_left,
    Transpose.transpose_identity]

/-- The infinity dual period matrix is also the left inverse of the combined zero-then-one dual action. -/
theorem explicit_period_product_right :
    Multiplication.mul infinityPeriodMatrix (Multiplication.mul zeroPeriodMatrix onePeriodMatrix) =
      Multiplication.identity := by
  unfold zeroPeriodMatrix onePeriodMatrix infinityPeriodMatrix
  rw [← Transpose.transpose_mul, ← Transpose.transpose_mul, explicit_loop_product_right,
    Transpose.transpose_identity]

end Purelib.Curves.Legendre.Monodromy

end
