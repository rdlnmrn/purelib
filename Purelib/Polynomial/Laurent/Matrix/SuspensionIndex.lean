module

public import Purelib.Topology.Chern.BulkBoundary.CayleySuspension
public import Purelib.Polynomial.Laurent.Matrix.Toeplitz

/-! The constructive Toeplitz index of the rational Cayley suspension. -/

public section

namespace Purelib.Polynomial.Laurent.Matrix.SuspensionIndex

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.Topology.Chern.BulkBoundary.CayleySuspension (rationalSuspensionSymbol)

/-- Exact matrix-Toeplitz index theorem for `rationalSuspensionSymbol A B`:
`comp.index = -comp.detWinding` (zero transcendental imports!). -/
theorem rationalSuspension_index_eq_neg_winding {n : Nat} {A B : SquareMatrix Canonical n}
    (comp : MatrixComparison (rationalSuspensionSymbol A B)) :
    comp.index = -comp.detWinding :=
  comp.index_eq_neg_winding_det

end Purelib.Polynomial.Laurent.Matrix.SuspensionIndex
