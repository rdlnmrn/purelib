module

public import Purelib.LinearAlgebra.Matrix.NormalForm.Coordinates
import Purelib.Algebra.FiniteSum.Fin

/-! The generalized inverse and the complementary source projections of a displayed normal form. -/

public section

namespace Purelib.LinearAlgebra.Matrix.NormalForm

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic
open Purelib.Data.Vector
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)

variable {K : Type*} [CommRing K] {rows columns : Nat}
variable {matrix : Rectangular K rows columns} (normal : NormalForm matrix)

/-- A retained normal form gives a rectangular generalized inverse by lifting the image coordinates. -/
@[expose] def generalizedInverse : Rectangular K columns rows :=
  Rectangular.mul (Rectangular.takeColumns normal.rank_le_columns normal.source)
    (Rectangular.takeRows normal.rank_le_rows normal.target)

/-- Applying the generalized inverse lifts precisely the initial target coordinates. -/
theorem generalizedInverse_apply (v : Vec K rows) :
    normal.generalizedInverse.apply v = normal.imagePreimage (normal.imageCoordinates v) := by
  have take : (Rectangular.takeRows normal.rank_le_rows normal.target).apply v = normal.imageCoordinates v := by
    apply vector_ext
    intro i
    rw [imageCoordinates, Split.take_apply, targetCoordinates, Rectangular.apply_at, Rectangular.apply_at]
    apply sumFin_congr
    intro j
    rw [Rectangular.takeRows_at]
  rw [generalizedInverse, Rectangular.apply_mul, take, imagePreimage, Rectangular.apply_join, Rectangular.apply_zero]
  apply vector_ext
  intro i
  rw [vectorOfFn_apply, vectorOfFn_apply, add_zero]

/-- The original matrix times its generalized inverse fixes every vector in the original image. -/
theorem generalizedInverse_image (v : Vec K columns) :
    matrix.apply (normal.generalizedInverse.apply (matrix.apply v)) = matrix.apply v := by
  rw [normal.generalizedInverse_apply, normal.matrix_imagePreimage, normal.imageVector_eq_basis]
  exact normal.imageBasis_complete _ ⟨v, rfl⟩

/-- The free kernel component and the lifted image of a vector reconstruct that original vector. -/
theorem kernel_add_generalizedInverse (v : Vec K columns) (i : Fin columns) :
    normal.kernelBasis.apply (normal.kernelCoordinateMatrix.apply v) i +
      normal.generalizedInverse.apply (matrix.apply v) i = v i := by
  have initial : normal.imageCoordinates (matrix.apply v) =
      Split.take normal.rank_le_columns (normal.sourceCoordinates v) := by
    apply vector_ext
    intro j
    rw [imageCoordinates, Split.take_apply, Split.take_apply, normal.targetCoordinates_matrix, normal.reduced_action,
      dite_eq_left j.isLt]
  have assembled := normal.source_sourceCoordinates v
  rw [← Split.join_split normal.rank_le_columns (normal.sourceCoordinates v), Rectangular.apply_join] at assembled
  have entry := vector_eq_at assembled i
  rw [vectorOfFn_apply] at entry
  rw [normal.generalizedInverse_apply, initial, imagePreimage, Rectangular.apply_join, Rectangular.apply_zero,
    vectorOfFn_apply, vectorOfFn_apply, add_zero, normal.kernelCoordinateMatrix_apply, add_comm]
  exact entry

end Purelib.LinearAlgebra.Matrix.NormalForm
