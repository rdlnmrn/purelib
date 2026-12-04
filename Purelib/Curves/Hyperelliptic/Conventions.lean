module

public import Purelib.Curves.Legendre.Conventions
public import Purelib.Curves.Legendre.Monodromy
public import Purelib.LinearAlgebra.Matrix.Integral.Transpose
public import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Dual
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Fin.Two
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Words
import Purelib.Tactic.Ring

/-! # General-genus cycle, differential and period-matrix conventions

Separates the cycle index from the differential index of a period matrix,
derives the transposed matrix action on Gaussian period columns directly from
bilinear evaluation, and verifies exact agreement with the locked genus-one
Legendre monodromy and period matrices.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Conventions

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left sumFin_mul_right sumFin_succ sumFin_swap)
open Purelib.Algebra.Ring.IntCast (intCast_mul)
open Purelib.Curves.Legendre
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Integral.Transpose (transpose transpose_apply transpose_mul)
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral

/-- Left multiplication of an integer matrix on a cycle-coordinate column vector. -/
@[expose] def cycleAction {dim : Nat} (matrix : SquareMatrix Int dim) (cycle : Purelib.Data.Vector Int dim) :
    Purelib.Data.Vector Int dim :=
  Multiplication.matrixVector matrix cycle

/-- Action of an integer matrix on a Gaussian period column vector. -/
def periodAction {dim : Nat} (matrix : SquareMatrix Int dim)
    (periods : Purelib.Data.Vector Canonical dim) : Purelib.Data.Vector Canonical dim :=
  vectorOfFn fun row => sumFin (fun col => (matrix row col : Canonical) * periods col)

/-- Bilinear evaluation of an integer cycle-coordinate column against a Gaussian period column. -/
def evaluate {dim : Nat} (cycle : Purelib.Data.Vector Int dim)
    (periods : Purelib.Data.Vector Canonical dim) : Canonical :=
  sumFin (fun index => (cycle index : Canonical) * periods index)

/-- Integer casting to canonical Gaussian rationals commutes with finite sums. -/
private theorem intCast_sumFin {dim : Nat} (terms : Fin dim → Int) :
    ((sumFin terms : Int) : Canonical) = sumFin (fun index => (terms index : Canonical)) := by
  induction dim with
  | zero =>
    change ((0 : Int) : Canonical) = 0
    decide +kernel
  | succ n ih =>
    rw [sumFin_succ, sumFin_succ, Purelib.Algebra.Ring.IntCast.add, ih]

/-- Evaluating a transported cycle equals evaluating the original cycle against the transposed period action.

This derives the transpose action on period columns directly from bilinear
evaluation rather than assuming matrix orientation by dimension alone.
-/
theorem evaluate_cycleAction_eq_transpose {dim : Nat} (matrix : SquareMatrix Int dim)
    (cycle : Purelib.Data.Vector Int dim) (periods : Purelib.Data.Vector Canonical dim) :
    evaluate (cycleAction matrix cycle) periods =
      evaluate cycle (periodAction (transpose matrix) periods) := by
  unfold evaluate cycleAction periodAction
  have leftEq :
      sumFin (fun row : Fin dim =>
          ((Multiplication.matrixVector matrix cycle row : Int) : Canonical) * periods row) =
        sumFin (fun row : Fin dim =>
          sumFin (fun col : Fin dim =>
            (matrix row col : Canonical) * (cycle col : Canonical) * periods row)) := by
    apply sumFin_congr
    intro row
    rw [Multiplication.matrixVector_apply, intCast_sumFin, sumFin_mul_right]
    congr 1
    apply sumFin_congr
    intro col
    rw [intCast_mul]
  have rightEq :
      sumFin (fun col : Fin dim =>
          (cycle col : Canonical) *
            vectorOfFn (fun c => sumFin (fun row => (transpose matrix c row : Canonical) * periods row)) col) =
        sumFin (fun col : Fin dim =>
          sumFin (fun row : Fin dim =>
            (matrix row col : Canonical) * (cycle col : Canonical) * periods row)) := by
    apply sumFin_congr
    intro col
    rw [vectorOfFn_apply, ← sumFin_mul_left]
    apply sumFin_congr
    intro row
    rw [transpose_apply]
    ring1
  rw [leftEq, rightEq]
  exact sumFin_swap _

/-- Matrix transposition reverses multiplication order, explaining period concatenation reversal. -/
theorem transpose_mul_eq {dim : Nat} (first second : SquareMatrix Int dim) :
    transpose (Multiplication.mul first second) =
      Multiplication.mul (transpose second) (transpose first) :=
  transpose_mul first second

/-- The Legendre period matrices for `0`, `1`, and `∞` are literally the transposes of their homology matrices. -/
theorem legendre_periodMatrices_eq_transpose :
    Monodromy.zeroPeriodMatrix = transpose Monodromy.zeroMatrix ∧
    Monodromy.onePeriodMatrix = transpose Monodromy.oneMatrix ∧
    Monodromy.infinityPeriodMatrix = transpose Monodromy.infinityMatrix := by
  refine ⟨?_, ?_, ?_⟩
  · apply Purelib.LinearAlgebra.Matrix.matrix_ext
    intro row col
    rcases Purelib.Data.Fin.Two.finTwo_cases row with r0 | r1 <;> subst row <;>
      rcases Purelib.Data.Fin.Two.finTwo_cases col with c0 | c1 <;> subst col <;>
      decide +kernel
  · apply Purelib.LinearAlgebra.Matrix.matrix_ext
    intro row col
    rcases Purelib.Data.Fin.Two.finTwo_cases row with r0 | r1 <;> subst row <;>
      rcases Purelib.Data.Fin.Two.finTwo_cases col with c0 | c1 <;> subst col <;>
      decide +kernel
  · apply Purelib.LinearAlgebra.Matrix.matrix_ext
    intro row col
    rcases Purelib.Data.Fin.Two.finTwo_cases row with r0 | r1 <;> subst row <;>
      rcases Purelib.Data.Fin.Two.finTwo_cases col with c0 | c1 <;> subst col <;>
      decide +kernel

/-- The genus-one `Dual.periodMatrix` agrees entrywise with transposing `Words.wordMatrix`. -/
theorem legendre_dual_periodMatrix_eq_transpose (word : Word 3) :
    Dual.periodMatrix word = transpose (Words.wordMatrix word) :=
  rfl

/-- Explicit index role tag separating cycle coordinates from differential coordinates of a period matrix. -/
inductive PeriodIndexRole
  /-- Cycle index (homology basis coordinate, e.g. `A_i, B_i` in `LegendreGaussManin.rawPeriods`). -/
  | cycle
  /-- Differential index (de Rham basis coordinate, e.g. `dx/y, x dx/y` in `SynchronizedPeriodJet`). -/
  | differential
deriving DecidableEq

/-- Distinct certificate layers required by Stage 0 so operational bounds never masquerade as geometric transport. -/
inductive CertificateLayer
  /-- Progressive approximation / `NamedEquivalent` agreement between two channels. -/
  | progressiveAgreement
  /-- Quantitative rational sample bound with explicit residual and schedule. -/
  | quantitativeBound
  /-- Exact primitive normalization or cross-face offset payment. -/
  | primitiveNormalization
  /-- Geometric cycle, sheet, orientation, and homology correspondence. -/
  | geometricCorrespondence
deriving DecidableEq

end Purelib.Curves.Hyperelliptic.Conventions

end
