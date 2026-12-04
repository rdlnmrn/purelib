module

public import Purelib.LinearAlgebra.Matrix.Minor
public import Purelib.Data.Fin.Skip

/-! Original-index comparisons for successive first-column minors. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Minor

open Purelib.Data.Fin (skipIndex skipIndex_ne skip_skip_comm)
open Purelib.Data.Fin.Remove (removeFinIndex)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrix_ext matrixOfFn_apply)

variable {K : Type*}

/-- Two successive first-column minors agree when the same rows are removed in reverse order.

The second original row is computed by the original skip map. In the reverse
order the first original row is compressed using the same retained inequality;
both results still read the original matrix and its original columns. -/
theorem firstColumnMinor_comm {n : Nat} (matrix : SquareMatrix K (n + 2))
    (first : Fin (n + 2)) (second : Fin (n + 1)) :
    scalarFirstColumnMinor (scalarFirstColumnMinor matrix first) second =
      scalarFirstColumnMinor (scalarFirstColumnMinor matrix (skipIndex first second))
        (removeFinIndex (skipIndex first second) first (Ne.symm (skipIndex_ne first second))) := by
  apply matrix_ext
  intro row column
  rw [scalarFirstColumnMinor, matrixOfFn_apply, scalarFirstColumnMinor, matrixOfFn_apply,
    scalarFirstColumnMinor, matrixOfFn_apply, scalarFirstColumnMinor, matrixOfFn_apply]
  rw [skip_skip_comm]

end Purelib.LinearAlgebra.Matrix.Minor
