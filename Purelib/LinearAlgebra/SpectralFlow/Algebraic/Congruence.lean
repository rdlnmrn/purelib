module

public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Piece
public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Congruence
import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic.RegularFactors
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.LinearAlgebra.Matrix.Determinant.Inverse
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.Ring.Normalization

/-! Invariance of isolated algebraic matrix events under fixed Gaussian changes of basis. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebraic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Determinant.Laplace
open Hermitian.Path
open Inverse.Scaled.Basic (ScaledInverse)

variable {n : Nat} (p : RawPiece n) (u : SquareMatrix Canonical n)

/-- A fixed congruence multiplies the signed determinant by the squared norm of the basis determinant. -/
theorem detPoly_inBasis (t : Rational) :
    (detPoly (p.inBasis u)).eval t = (detPoly p).eval t * normSq (scalarDeterminant n u) := by
  rw [detPoly_eval, detPoly_eval, p.eval_inBasis, scalarDeterminant_congruence_normSq,
    Purelib.Data.Gaussian.Basic.mul_re]
  change _ * _ - 0 * _ = _
  rw [zero_mul, Purelib.Algebra.Ring.Normalization.sub_zero, mul_comm]

namespace MatrixEvent

/-- Transport an isolated crossing across an invertible fixed basis on its original cell.
The returned event retains the same determinant order and signed inertia jump. -/
theorem exists_inBasis {h : CoefficientHermitian p} (e : MatrixEvent p h) (inv : ScaledInverse u)
    (invNz : inv.scalar ≠ 0) :
    ∃ f : MatrixEvent (p.inBasis u) (p.inBasis_hermitian u h),
      f.detEvent.cell = e.detEvent.cell ∧ f.detOrder = e.detOrder ∧ f.jump = e.jump := by
  have nz := scalarDeterminant_ne_zero_of_scaledInverse inv invNz
  obtain ⟨cut, cell, order, _⟩ := e.detEvent.exists_scaled (normSq_pos nz).ne' (detPoly_inBasis p u)
  let f := prepare (p.inBasis u) (p.inBasis_hermitian u h) cut
  refine ⟨f, cell, order, ?_⟩
  unfold jump
  rw [f.lowerNeg_eq, f.upperNeg_eq, e.lowerNeg_eq, e.upperNeg_eq,
    p.inBasis_signCounts u h inv invNz, p.inBasis_signCounts u h inv invNz]
  rw [show f.detEvent.cell = e.detEvent.cell from cell]

end MatrixEvent

end Purelib.LinearAlgebra.SpectralFlow.Algebraic

end
