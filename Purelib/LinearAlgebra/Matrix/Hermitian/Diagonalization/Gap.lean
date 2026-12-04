module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Inverse
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Norm
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Perturbation
import Purelib.Data.Rat.Fraction.Order.Field

/-! A quantitative action gap from a retained Hermitian diagonalization. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Multiplication (matrixVector)
open Inverse.Scaled.Basic (ScaledInverse)

/-- The actual inverse retained in a clear result determines its positive action gap. -/
@[expose] def ClearInverse.actionGap {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result) : Rational :=
  clear.inverse.val.actionMajorant⁻¹

/-- The clear result's computed action gap is positive. -/
theorem ClearInverse.actionGap_pos {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result) : 0 < clear.actionGap :=
  Rat.Fraction.Order.Field.inv_pos_direct (clear.inverse.val.actionMajorant_pos)

/-- The clear result bounds the action of the same original matrix on every vector. -/
theorem ClearInverse.actionGap_lower {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result)
    (vector : Data.Vector Canonical n) :
    clear.actionGap * Norm.vector vector ≤ Norm.vector (matrixVector matrix vector) :=
  ScaledInverse.action_lower clear.inverse.val clear.inverse.property vector

/-- A small displayed matrix error preserves an action gap for the candidate.

The original inverse and its computed gap are retained, while the candidate
and error are related by an exact equality to the original matrix. -/
theorem ClearInverse.perturbation_action_lower {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result)
    (candidate error : SquareMatrix Canonical n)
    (same : matrix = SquareMatrix.add candidate error)
    (small : 4 * ((n : Rational) * Norm.matrix error) ≤ clear.actionGap)
    (vector : Data.Vector Canonical n) :
    (clear.actionGap / 4) * Norm.vector vector ≤ Norm.vector (matrixVector candidate vector) :=
  clear.inverse.val.perturbation_action_lower clear.inverse.property candidate error same small vector

end Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
