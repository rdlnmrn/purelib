module

public import Purelib.LinearAlgebra.Matrix.Blocks
public import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Algebra.FiniteSum.Fin

/-! Multiplication of original finite matrix blocks. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Blocks

open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_split)
open Purelib.Data.Fin (addCases_split)

variable {K : Type*} [CommRing K]

/-- Multiply four compatible blocks by four blocks with the same split.

Each output entry is the sum of two original rectangular products; the finite
sum in the original full product is split at the retained block boundary.
-/
theorem block_mul {m n : Nat}
    (aa : SquareMatrix K m) (ab : Rectangular K m n)
    (ba : Rectangular K n m) (bb : SquareMatrix K n)
    (cc : SquareMatrix K m) (cd : Rectangular K m n)
    (dc : Rectangular K n m) (dd : SquareMatrix K n) :
    Multiplication.mul (block aa ab ba bb) (block cc cd dc dd) =
      block
        (Rectangular.ofFn fun i j => Rectangular.mul aa cc i j + Rectangular.mul ab dc i j)
        (Rectangular.ofFn fun i j => Rectangular.mul aa cd i j + Rectangular.mul ab dd i j)
        (Rectangular.ofFn fun i j => Rectangular.mul ba cc i j + Rectangular.mul bb dc i j)
        (Rectangular.ofFn fun i j => Rectangular.mul ba cd i j + Rectangular.mul bb dd i j) := by
  apply Rectangular.ext
  intro row column
  rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
    rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩ <;>
    rw [Multiplication.mul_apply, sumFin_split]
  all_goals
    conv_rhs => first | rw [block_ll] | rw [block_lr] | rw [block_rl] | rw [block_rr]
    rw [Rectangular.ofFn_apply, Rectangular.mul_at, Rectangular.mul_at]
    apply congrArg₂ (· + ·) <;> apply sumFin_congr <;> intro index <;>
      simp only [-eq_self, -iff_self, block_ll, block_lr, block_rl, block_rr] <;> rfl

end Purelib.LinearAlgebra.Matrix.Blocks

end
