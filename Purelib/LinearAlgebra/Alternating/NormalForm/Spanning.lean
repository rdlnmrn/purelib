module
public import Purelib.LinearAlgebra.Alternating.NormalForm.Intersection
import Purelib.LinearAlgebra.Alternating.Handle.IndexedSum
import Purelib.LinearAlgebra.Alternating.Handle.UnitPairing
import Purelib.LinearAlgebra.Vector.IntCast
import Purelib.LinearAlgebra.Bilinear.Matrix.Basic
import Purelib.Algebra.Ring.IntCast
import Purelib.Tactic.Ring
import Purelib.Algebra.FiniteSum.Fin
import Purelib.LinearAlgebra.Alternating.NormalForm.Evaluation
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Alternating.Handle.Basic
import Purelib.LinearAlgebra.Alternating.Handle.Pairing
public import Purelib.LinearAlgebra.Alternating.Handle.Solve
public import Purelib.LinearAlgebra.Alternating.NormalForm.Basic
import Purelib.LinearAlgebra.Bilinear.Integral
import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Integral.RowSpan
import Purelib.LinearAlgebra.Vector.Unit
import Purelib.LinearAlgebra.Vector.Weighted
import Purelib.LinearAlgebra.Alternating.Reduction.Basic
public import Purelib.LinearAlgebra.Alternating.Reduction.CycleRows
import Purelib.LinearAlgebra.Alternating.Reduction.Dual

open Purelib.Algebra

open Purelib

open Purelib.LinearAlgebra.Alternating

open Purelib.LinearAlgebra

open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix

open Purelib.LinearAlgebra.Vector

section
@[expose] public section

/-!
# Constructive integral row spanning from a retained unit normal form

Only the finitely many unused-coordinate kernel tests are required.
Transform the requested row, solve each disjoint unit handle, and apply
the retained transpose changes backwards. All coefficients are integers;
there is no field division, search, quotient, or choice of a preimage.
-/

namespace Purelib.LinearAlgebra.Alternating.NormalForm

variable {n : Nat}

/-- Each displayed unused cycle row is an actual integral kernel vector. -/
theorem unused_kernel {matrix :
  SquareMatrix.IntegralMatrix n} {raw : List (Handle.Basic.PivotIndices n)}
    (normal : NormalForm matrix raw) (index : Fin n) (unused : index ∉ Handle.Basic.handleIndices raw)
      (row : Fin n) :
    Weighted.weighted (matrix row) (normal.reduction.cycleRows index) = 0 := by
  rw [← Bilinear.Integral.pairing_left_unit, normal.reduction.cycleRows_apply, normal.pairing,
    normal.reduction.dualForward_dualBackward]
  exact Handle.Pairing.handlePairing_right_unused raw _ index unused

/-- The caller proves only the canonical finite kernel tests. Downstream
code consumes the cached coefficients and their exact original-row equation. -/
def rowSpan {matrix :
  SquareMatrix.IntegralMatrix n} {raw : List (Handle.Basic.PivotIndices n)}
    (normal : NormalForm matrix raw) (row : Data.Vector Int n)
    (annihilates : ∀ index, index ∉ Handle.Basic.handleIndices raw → Weighted.weighted row (normal.reduction.cycleRows
      index) = 0) : SquareMatrix.Integral.RowSpan matrix row := by
  let transformed := normal.reduction.forward row
  have supported : ∀ index, index ∉ Handle.Basic.handleIndices raw → transformed index = 0 := by
    intro index unused
    have zero := annihilates index unused
    rw [normal.reduction.cycleRows_apply, normal.reduction.weighted_dualBackward, Unit.weighted_right_unit] at zero
    exact zero
  let solved := Handle.Solve.handleSolve raw transformed
  let coefficients := normal.reduction.dualBackward solved
  refine ⟨coefficients, fun column => ?_⟩
  calc
    row column = Weighted.weighted row (Unit.unitVector column) := (Unit.weighted_right_unit row column).symm
    _ = Weighted.weighted transformed (normal.reduction.dualForward (Unit.unitVector column)) :=
      (normal.reduction.weighted_dualForward row _).symm
    _ = Handle.Pairing.handlePairing raw solved (normal.reduction.dualForward (Unit.unitVector column)) :=
      (Handle.Solve.handleSolve_pairing raw normal.disjoint transformed _ supported).symm
    _ = Bilinear.Integral.pairing matrix coefficients (Unit.unitVector column) := by
      rw [normal.pairing, normal.reduction.dualForward_dualBackward]
    _ = FiniteSum.Fin.sumFin (fun index => coefficients index * matrix index column) :=
      Bilinear.Integral.pairing_right_unit matrix coefficients column

end Purelib.LinearAlgebra.Alternating.NormalForm

end

public section

namespace Purelib.LinearAlgebra.Alternating.NormalForm

open Purelib
open Purelib.Algebra
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Purelib.LinearAlgebra.Vector
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_swap sumFin_mul_left sumFin_mul_right)
open Purelib.LinearAlgebra.Alternating.Handle
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

variable {n : Nat} {matrix : SquareMatrix.IntegralMatrix n} {raw : List (Basic.PivotIndices n)}

/-- An original paired column is the ordered combination of its oriented handle columns.

The coefficients are the negative last and positive first entries of the
same dual-forward image. Unused coordinates stay in that complete image;
the retained handle form proves that they contribute nothing to this column.
-/
theorem column_handles (normal : NormalForm matrix raw) (weights : Data.Vector Int n) (column : Fin n) :
    sumFin (fun row => weights row * matrix row column) =
      sumFin (fun index : Fin raw.length =>
        let pair := raw[index.val]'index.isLt;
        -(normal.reduction.dualForward weights pair.2) *
          sumFin (fun row => normal.firstWeights pair row * matrix row column) +
        normal.reduction.dualForward weights pair.1 *
          sumFin (fun row => normal.lastWeights pair row * matrix row column)) := by
  let values : Data.Vector Int n := Unit.unitVector column
  have rowRead (row : Fin n) :
      Bilinear.Integral.pairing matrix (normal.reduction.cycleRows row) values =
        Pairing.handlePairing raw (Unit.unitVector row) (normal.reduction.dualForward values) := by
    rw [normal.reduction.cycleRows_apply, normal.pairing, normal.reduction.dualForward_dualBackward]
  have firstRead (pair : Basic.PivotIndices n) (member : pair ∈ raw) :
      sumFin (fun row => normal.firstWeights pair row * matrix row column) =
        normal.reduction.dualForward values pair.1 := by
    apply (Bilinear.Integral.pairing_right_unit matrix (normal.firstWeights pair) column).symm.trans
    rw [firstWeights, Bilinear.Integral.pairing_neg_left, rowRead]
    exact (congrArg Neg.neg
      (UnitPairing.handlePairing_unit_handle raw normal.disjoint pair member
        (normal.reduction.dualForward values)).2).trans (neg_neg _)
  have lastRead (pair : Basic.PivotIndices n) (member : pair ∈ raw) :
      sumFin (fun row => normal.lastWeights pair row * matrix row column) =
        normal.reduction.dualForward values pair.2 := by
    apply (Bilinear.Integral.pairing_right_unit matrix (normal.lastWeights pair) column).symm.trans
    exact (rowRead pair.1).trans
      (UnitPairing.handlePairing_unit_handle raw normal.disjoint pair member
        (normal.reduction.dualForward values)).1
  apply (Bilinear.Integral.pairing_right_unit matrix weights column).symm.trans
  apply (normal.pairing weights values).trans
  apply (handlePairing_indexed raw (normal.reduction.dualForward weights)
    (normal.reduction.dualForward values)).trans
  apply sumFin_congr
  intro index
  dsimp only
  rw [firstRead _ (List.getElem_mem _), lastRead _ (List.getElem_mem _)]
  ring1

/-- Integral left weights evaluate through the same ordered oriented handles over any coefficient ring.

Only scalar integer column identities and finite-sum transports are used.
The same supplied right vector and complete retained dual image are kept;
no alternative normal form or basis-change procedure is constructed.
-/
theorem pairing_integer_handles {K : Type*} [CommRing K]
    (normal : NormalForm matrix raw) (weights : Data.Vector Int n) (values : Data.Vector K n) :
    Bilinear.Integral.pairing matrix (IntCast.castVector weights) values =
      sumFin (fun index : Fin raw.length =>
        let pair := raw[index.val]'index.isLt
        ((-(normal.reduction.dualForward weights pair.2) : Int) : K) *
            Bilinear.Integral.pairing matrix (IntCast.castVector (normal.firstWeights pair)) values +
        ((normal.reduction.dualForward weights pair.1 : Int) : K) *
            Bilinear.Integral.pairing matrix (IntCast.castVector (normal.lastWeights pair)) values) := by
  have columns (row : Data.Vector Int n) :
      Bilinear.Integral.pairing matrix (IntCast.castVector row) values =
        sumFin (fun column => ((sumFin (fun index => row index * matrix index column) : Int) : K) *
          values column) := by
    unfold Bilinear.Integral.pairing Bilinear.Matrix.Basic.bilinear
    apply (sumFin_swap _).trans
    apply sumFin_congr
    intro column
    rw [FiniteSum.Fin.cast_sum, ← sumFin_mul_right]
    apply sumFin_congr
    intro index
    rw [IntCast.castVector_apply, Ring.IntCast.intCast_mul]
    ring1
  apply (columns weights).trans
  calc
    _ = sumFin (fun column =>
        sumFin (fun index : Fin raw.length =>
          let pair := raw[index.val]'index.isLt
          ((-(normal.reduction.dualForward weights pair.2) : Int) : K) *
              (((sumFin (fun row => normal.firstWeights pair row * matrix row column) : Int) : K) *
                values column) +
          ((normal.reduction.dualForward weights pair.1 : Int) : K) *
              (((sumFin (fun row => normal.lastWeights pair row * matrix row column) : Int) : K) *
                values column))) := by
      apply sumFin_congr
      intro column
      rw [normal.column_handles, FiniteSum.Fin.cast_sum, ← sumFin_mul_right]
      apply sumFin_congr
      intro index
      dsimp only
      rw [Ring.IntCast.add, Ring.IntCast.intCast_mul, Ring.IntCast.intCast_mul]
      ring1
    _ = _ := by
      apply (sumFin_swap _).trans
      apply sumFin_congr
      intro index
      dsimp only
      rw [FiniteSum.Fin.sumFin_add, sumFin_mul_left, sumFin_mul_left,
        ← columns (normal.firstWeights _), ← columns (normal.lastWeights _)]

end Purelib.LinearAlgebra.Alternating.NormalForm

end
