module

public import Purelib.LinearAlgebra.Matrix.Determinant.Block
public import Purelib.LinearAlgebra.Matrix.Determinant.Triangular
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize
import Purelib.LinearAlgebra.Matrix.Blocks.Multiplication
import Purelib.LinearAlgebra.Matrix.Rectangular.Identity
import Purelib.Tactic.Ring

/-! Schur determinants using the original complementary block inverse. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_zero sumFin_neg)
open Purelib.Data.Fin (addCases_split)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Multiplication (mul scaleIdentity)
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)

variable {K : Type*} [ExplicitField K]

/-- A rectangle multiplied on the right by a zero rectangle has zero entries. -/
private theorem mul_zero_entry {r s t : Nat} (matrix : Rectangular K r s)
    (i : Fin r) (j : Fin t) :
    Rectangular.mul matrix (Rectangular.ofFn fun _ _ => 0 : Rectangular K s t) i j = 0 := by
  rw [Rectangular.mul_at]
  calc
    _ = sumFin (fun _ : Fin s => (0 : K)) := by
      apply sumFin_congr
      intro k
      rw [Rectangular.ofFn_apply, mul_zero]
    _ = 0 := sumFin_zero

/-- Multiplication by an entrywise negated rectangle negates each product entry. -/
private theorem mul_neg_entry {r s t : Nat} (left : Rectangular K r s)
    (right : Rectangular K s t) (i : Fin r) (j : Fin t) :
    Rectangular.mul left (Rectangular.ofFn fun a b => -right a b) i j =
      -Rectangular.mul left right i j := by
  rw [Rectangular.mul_at, Rectangular.mul_at, ← sumFin_neg]
  apply sumFin_congr
  intro k
  rw [Rectangular.ofFn_apply, mul_neg]

/-- A block determinant factors through the Schur complement of its retained inverse block.

The given scaled inverse belongs to the original lower-right block and has
unit scalar, so both its retained product identities are exact. The full matrix
and the computed Schur complement may be singular.
-/
theorem scalarDeterminant_blockSchur {m n : Nat}
    (aa : SquareMatrix K m) (ab : Rectangular K m n)
    (ba : Rectangular K n m) (bb : SquareMatrix K n)
    (inverse : ScaledInverse bb) (unit : inverse.scalar = 1) :
    scalarDeterminant (m + n) (Blocks.block aa ab ba bb) =
      scalarDeterminant m (Rectangular.ofFn fun i j =>
        aa i j - Rectangular.mul ab (Rectangular.mul inverse.inverse ba) i j) *
        scalarDeterminant n bb := by
  let correction : Rectangular K n m := Rectangular.mul inverse.inverse ba
  let shear : Rectangular K n m := Rectangular.ofFn fun i j => -correction i j
  let reduced : SquareMatrix K m := Rectangular.ofFn fun i j => aa i j - Rectangular.mul ab correction i j
  have rightCancel : Rectangular.mul bb correction = ba := by
    dsimp only [correction]
    rw [← Rectangular.mul_assoc]
    change Rectangular.mul (mul bb inverse.inverse) ba = ba
    rw [inverse.right_identity, unit, Rectangular.unit_mul]
  have factor : mul (Blocks.block aa ab ba bb)
      (Blocks.block (scaleIdentity 1) (Rectangular.ofFn fun _ _ => 0) shear (scaleIdentity 1)) =
      Blocks.block reduced ab (Rectangular.ofFn fun _ _ => 0) bb := by
    rw [Blocks.block_mul]
    apply Rectangular.ext
    intro row column
    rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
      rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
    · rw [Blocks.block_ll, Blocks.block_ll, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      have a := congrArg (fun matrix : Rectangular K m m => matrix row column) (Rectangular.mul_unit aa)
      rw [a]
      change aa row column + Rectangular.mul ab (Rectangular.ofFn fun i j => -correction i j) row column = _
      rw [mul_neg_entry]
      exact (sub_eq_add_neg _ _).symm
    · rw [Blocks.block_lr, Blocks.block_lr, Rectangular.ofFn_apply, mul_zero_entry, zero_add]
      exact congrArg (fun matrix : Rectangular K m n => matrix row column) (Rectangular.mul_unit ab)
    · rw [Blocks.block_rl, Blocks.block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      have b := congrArg (fun matrix : Rectangular K n m => matrix row column) (Rectangular.mul_unit ba)
      rw [b]
      change ba row column + Rectangular.mul bb (Rectangular.ofFn fun i j => -correction i j) row column = 0
      rw [mul_neg_entry, rightCancel, add_neg_cancel]
    · rw [Blocks.block_rr, Blocks.block_rr, Rectangular.ofFn_apply, mul_zero_entry, zero_add]
      exact congrArg (fun matrix : Rectangular K n n => matrix row column) (Rectangular.mul_unit bb)
  have determinant := congrArg (scalarDeterminant (m + n)) factor
  rw [scalarDeterminant_mul, scalarDeterminant_blockLowerUnit, mul_one,
    scalarDeterminant_blockUpper] at determinant
  exact determinant

/-- Factor a block determinant using an original nonzero scaled inverse.

Normalization scales the same retained inverse and supplies the unit
certificate consumed by the Schur factorization. The original full matrix
and computed complement may be singular.
-/
theorem scalarDeterminant_blockSchur_scaled {m n : Nat}
    (aa : SquareMatrix K m) (ab : Rectangular K m n)
    (ba : Rectangular K n m) (bb : SquareMatrix K n)
    (inverse : ScaledInverse bb) (nonzero : inverse.scalar ≠ 0) :
    scalarDeterminant (m + n) (Blocks.block aa ab ba bb) =
      scalarDeterminant m (Rectangular.ofFn fun i j =>
        aa i j - Rectangular.mul ab (Rectangular.mul (inverse.normalize nonzero).inverse ba) i j) *
        scalarDeterminant n bb :=
  scalarDeterminant_blockSchur aa ab ba bb (inverse.normalize nonzero) rfl

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace

end
