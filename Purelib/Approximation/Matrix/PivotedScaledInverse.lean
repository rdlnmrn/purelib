module
public import Purelib.Approximation.Matrix
public import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Blocks
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Block
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.LinearAlgebra.Matrix.Permutation
import Purelib.LinearAlgebra.Matrix.Schur
import Purelib.Tactic.Ring
import Mathlib.Algebra.Ring.Defs

open Purelib.Approximation.Gaussian.Geometric
open Purelib.Data.Gaussian.Norm

/-!
# Synchronized geometric recursion for pivot-complete scaled inversion

Lifts the exact finite pivot-complete scaled inversion in
`Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse` to matrices of
`GeometricApproximation` entries, proving sample-by-sample agreement at every
finite index.
-/

namespace Purelib.Approximation.Matrix.PivotedScaledInverse

open Purelib
open Purelib.Algebra
open Purelib.Data.Rat
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Vector
open Purelib.LinearAlgebra.Matrix.Inverse
open Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
open Purelib.Data.Fin (swapZero swapZero_zero swapZero_pivot swapZero_of_ne
  swapZero_involutive swapZero_injective sumFin_swapZero)
open Purelib.LinearAlgebra.Matrix.Permutation
  (swapRows swapColumns swapRows_apply swapColumns_apply swapRows_involutive swapColumns_involutive
    mul_swapColumns_swapRows mul_swapColumns_left mul_swapRows_right mul_swapColumns_right mul_swapRows_left
    swapRows_swapColumns_scaleIdentity swapColumns_swapRows_scaleIdentity pivotMatrix)

public section

/-! ## Synchronized geometric recursion -/

/-- A Gaussian approximation with retained geometric movement and boundedness estimates. -/
abbrev GeometricApproximation :=
  Approximation.Gaussian.Geometric.GeometricApproximation
/-- A finite square matrix of Gaussian geometric approximations. -/
abbrev GeometricMatrix (size : Nat) :=
  Approximation.Matrix.GeometricMatrix size
/-- A retained approximate scalar and square inverse matrix of the supplied dimension. -/
abbrev ScaledInverseApproximation (size : Nat) :=
  Approximation.Matrix.ScaledInverseApproximation size

/-- Conjugation preserves a geometric sample stream and its retained estimates.

Every sample is conjugated at the same original index. The original movement
allowance and center bound remain unchanged because conjugation preserves
the squared Gaussian norm. -/
@[expose] def geometricConj (source : GeometricApproximation) :
    GeometricApproximation where
  sample := fun index => Data.Gaussian.Basic.conj (source.sample index)
  errorScale := source.errorScale
  errorScale_nonneg := source.errorScale_nonneg
  later_close := by
    intro earlier later order
    have movement := source.later_close order
    have difference :
        Data.Gaussian.Basic.conj (source.sample later) - Data.Gaussian.Basic.conj (source.sample
          earlier) =
          Data.Gaussian.Basic.conj (source.sample later - source.sample earlier) := by
      apply Data.Gaussian.Basic.ext
      · change (source.sample later).re - (source.sample earlier).re =
          (source.sample later - source.sample earlier).re
        rewrite [Data.Gaussian.Basic.sub_re]
        exact Eq.refl _
      · change -(source.sample later).im - -(source.sample earlier).im =
          -((source.sample later - source.sample earlier).im)
        rewrite [Data.Gaussian.Basic.sub_im]
        ring1
    rw [difference, Basic.normSq_conj]
    exact movement
  centerBound := source.centerBound
  centerBound_nonneg := source.centerBound_nonneg
  sample_bounded := by
    intro index
    rw [Basic.normSq_conj]
    exact source.sample_bounded index

/-- Sampling geometric conjugation gives the conjugate of the original sample. -/
@[simp] theorem geometricConj_sample (source : GeometricApproximation)
    (index : Nat) :
    (geometricConj source).sample index = Data.Gaussian.Basic.conj
      (source.sample index) := rfl

/-- Exchange the leading row with the displayed row of a geometric matrix.

Each entry retains its original approximation program and certificates. -/
@[expose] def geometricSwapRows {size : Nat} (matrix : GeometricMatrix (size +
  1))
    (pivot : Fin (size + 1)) : GeometricMatrix (size + 1) :=
  matrixOfFn fun row column =>
    matrix (swapZero pivot row) column

/-- Exchange the leading column with the displayed column of a geometric matrix.

Each entry retains its original approximation program and certificates. -/
@[expose] def geometricSwapColumns {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (pivot : Fin (size + 1)) : GeometricMatrix (size + 1) :=
  matrixOfFn fun row column =>
    matrix row (swapZero pivot column)

/-- Read a row-swapped geometric matrix at its transposed original row index. -/
@[simp] theorem geometricSwapRows_apply {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (pivot row column : Fin (size + 1)) :
    geometricSwapRows matrix pivot row column =
      matrix (swapZero pivot row) column :=
  matrixOfFn_apply _ _ _

/-- Read a column-swapped geometric matrix at its transposed original column index. -/
@[simp] theorem geometricSwapColumns_apply {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (pivot row column : Fin (size + 1)) :
    geometricSwapColumns matrix pivot row column =
      matrix row (swapZero pivot column) :=
  matrixOfFn_apply _ _ _

/-- Move the displayed geometric matrix entry to the leading row and column. -/
@[expose] def geometricPivotMatrix {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (rowPivot columnPivot : Fin (size + 1)) : GeometricMatrix (size + 1) :=
  geometricSwapColumns
    (geometricSwapRows matrix rowPivot) columnPivot

/-- Undo a geometric inverse pivot by exchanging the opposite row and column indices. -/
@[expose] def geometricUnpivotInverse {size : Nat}
    (inverse : GeometricMatrix (size + 1))
    (rowPivot columnPivot : Fin (size + 1)) :
    GeometricMatrix (size + 1) :=
  geometricSwapColumns
    (geometricSwapRows inverse columnPivot) rowPivot

/-- Entrywise synchronized weighted sum. -/
@[expose] def geometricWeightedMatrix {count size : Nat}
    (weights : Fin count → GeometricApproximation)
    (matrices : Fin count → GeometricMatrix size) :
      GeometricMatrix size :=
  matrixOfFn fun row column =>
    GeometricApproximation.sum
      fun index =>
        GeometricApproximation.mul
          (weights index) (matrices index row column)

/-- Read one entry of the synchronized weighted matrix sum. -/
@[simp] theorem geometricWeightedMatrix_apply {count size : Nat}
    (weights : Fin count → GeometricApproximation)
    (matrices : Fin count → GeometricMatrix size)
    (row column : Fin size) :
    geometricWeightedMatrix weights matrices row column =
      GeometricApproximation.sum
        fun index =>
          GeometricApproximation.mul
            (weights index) (matrices index row column) :=
  matrixOfFn_apply _ _ _

/-- Aggregate retained inverse approximations with the supplied synchronized weights.

The scalar and inverse entries use the same finite branch indices and weight programs. -/
@[expose] def geometricAggregate {count size : Nat}
    (branches : Fin count → ScaledInverseApproximation size)
    (weights : Fin count → GeometricApproximation) :
    ScaledInverseApproximation size where
  scalar := GeometricApproximation.sum
    fun index =>
      GeometricApproximation.mul
        (weights index) (branches index).scalar
  inverse := geometricWeightedMatrix weights
    fun index => (branches index).inverse

/-- One synchronized pivot branch, parameterized by the recursively computed
Schur approximation. -/
@[expose] def geometricPivotBranch {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (rowPivot columnPivot : Fin (size + 1))
    (smaller : ScaledInverseApproximation size) :
    ScaledInverseApproximation (size + 1) :=
  let pivoted := geometricPivotMatrix matrix rowPivot columnPivot
  { scalar :=
      GeometricApproximation.mul
        (pivoted 0 0) smaller.scalar
    inverse := geometricUnpivotInverse
      (Approximation.Matrix.blockInverse pivoted smaller)
        rowPivot columnPivot }

/-- The synchronized all-pivots recursion mirrors `completeScaledInverse`
exactly at every sample index. -/
@[expose] def completeApproximation : {size : Nat} ->
    GeometricMatrix size ->
      ScaledInverseApproximation size
  | 0, _matrix =>
      { scalar :=
          GeometricApproximation.exact 1
        inverse := matrixOfFn fun row =>
          Fin.elim0 row }
  | _size + 1, matrix =>
      let branch := fun rowPivot columnPivot =>
        geometricPivotBranch matrix rowPivot columnPivot
          (completeApproximation
            (Approximation.Matrix.schur
              (geometricPivotMatrix matrix rowPivot columnPivot)))
      let rowBranch := fun rowPivot =>
        geometricAggregate (branch rowPivot)
          (fun columnPivot =>
            geometricConj (branch rowPivot columnPivot).scalar)
      geometricAggregate rowBranch
        (fun rowPivot => geometricConj (rowBranch rowPivot).scalar)

/-- Compute one synchronized row-column pivot branch and its recursive Schur approximation.

The retained pivot indices determine the transport back to the original matrix coordinates. -/
@[expose] def completeGeometricBranch {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (rowPivot columnPivot : Fin (size + 1)) :
    ScaledInverseApproximation (size + 1) :=
  geometricPivotBranch matrix rowPivot columnPivot
    (completeApproximation
      (Approximation.Matrix.schur
        (geometricPivotMatrix matrix rowPivot columnPivot)))

/-- Aggregate the synchronized column branches for one retained row with conjugate scalar weights. -/
@[expose] def completeGeometricRow {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (rowPivot : Fin (size + 1)) : ScaledInverseApproximation (size + 1) :=
  geometricAggregate
    (completeGeometricBranch matrix rowPivot)
    (fun columnPivot =>
      geometricConj
        (completeGeometricBranch matrix rowPivot columnPivot).scalar)

/-- At positive dimension, the complete approximation aggregates its synchronized row branches. -/
theorem completeApproximation_succ {size : Nat}
    (matrix : GeometricMatrix (size + 1)) :
    completeApproximation matrix =
      geometricAggregate
        (completeGeometricRow matrix)
        (fun rowPivot =>
          geometricConj
            (completeGeometricRow matrix rowPivot).scalar) := rfl

/-- Sampling commutes with the displayed geometric row transposition.

Every finite entry uses the same original sample index and transposed row.
Scalar readback therefore identifies the two structural matrices. -/
@[simp] theorem sampleMatrix_geometricSwapRows {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (pivot : Fin (size + 1)) (index : Nat) :
    Approximation.Matrix.sampleMatrix
        (geometricSwapRows matrix pivot) index =
      swapRows
        (Approximation.Matrix.sampleMatrix matrix index)
          pivot := by
  apply matrix_ext
  intro row column
  rewrite [Approximation.Matrix.sampleMatrix_apply,
    geometricSwapRows_apply,
      swapRows_apply, Approximation.Matrix.sampleMatrix_apply]
  exact Eq.refl _

/-- Sampling commutes with the displayed geometric column transposition.

Every finite entry uses the same original sample index and transposed column.
Scalar readback therefore identifies the two structural matrices. -/
@[simp] theorem sampleMatrix_geometricSwapColumns {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (pivot : Fin (size + 1)) (index : Nat) :
    Approximation.Matrix.sampleMatrix
        (geometricSwapColumns matrix pivot) index =
      swapColumns
        (Approximation.Matrix.sampleMatrix matrix index)
          pivot := by
  apply matrix_ext
  intro row column
  rewrite [Approximation.Matrix.sampleMatrix_apply,
    geometricSwapColumns_apply,
      swapColumns_apply, Approximation.Matrix.sampleMatrix_apply]
  exact Eq.refl _

/-- Sampling the geometric pivot matrix gives the same pivot of the sampled matrix. -/
@[simp] theorem sampleMatrix_geometricPivotMatrix {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (rowPivot columnPivot : Fin (size + 1)) (index : Nat) :
    Approximation.Matrix.sampleMatrix
        (geometricPivotMatrix matrix rowPivot columnPivot) index =
      pivotMatrix
        (Approximation.Matrix.sampleMatrix matrix index)
          rowPivot columnPivot := by
  unfold geometricPivotMatrix
    pivotMatrix
  rw [sampleMatrix_geometricSwapColumns,
    sampleMatrix_geometricSwapRows]

/-- Sampling commutes with the row-column transport that undoes the inverse pivot. -/
@[simp] theorem sampleMatrix_geometricUnpivotInverse {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (rowPivot columnPivot : Fin (size + 1)) (index : Nat) :
    Approximation.Matrix.sampleMatrix
        (geometricUnpivotInverse matrix rowPivot columnPivot) index =
      swapColumns
        (swapRows
          (Approximation.Matrix.sampleMatrix matrix index)
            columnPivot) rowPivot := by
  unfold geometricUnpivotInverse
  rw [sampleMatrix_geometricSwapColumns,
    sampleMatrix_geometricSwapRows]

/-- Sampling a synchronized weighted matrix sum gives the weighted sum of its samples. -/
@[simp] theorem sampleMatrix_geometricWeightedMatrix {count size : Nat}
    (weights : Fin count → GeometricApproximation)
    (matrices : Fin count → GeometricMatrix size) (index : Nat) :
    Approximation.Matrix.sampleMatrix
        (geometricWeightedMatrix weights matrices) index =
      weightedMatrix (fun branch => (weights branch).sample index)
        (fun branch =>
          Approximation.Matrix.sampleMatrix
            (matrices branch) index) := by
  apply matrix_ext
  intro row column
  rw [Approximation.Matrix.sampleMatrix_apply,
    geometricWeightedMatrix_apply,
      weightedMatrix_apply,
    GeometricApproximation.sum_sample]
  apply FiniteSum.Fin.sumFin_congr
  intro branch
  rw [GeometricApproximation.mul_sample,
    Approximation.Matrix.sampleMatrix_apply]

/-- Read the aggregate scalar sample as the weighted sum of branch scalar samples. -/
@[simp] theorem geometricAggregate_scalar_sample {count size : Nat}
    (branches : Fin count → ScaledInverseApproximation size)
    (weights : Fin count → GeometricApproximation) (index : Nat) :
    (geometricAggregate branches weights).scalar.sample index =
      FiniteSum.Fin.sumFin fun branch =>
        (weights branch).sample index * (branches branch).scalar.sample index := by
  unfold geometricAggregate
  rw [GeometricApproximation.sum_sample]
  apply FiniteSum.Fin.sumFin_congr
  intro branch
  rw [GeometricApproximation.mul_sample]

/-- Read the aggregate inverse sample as the weighted sum of branch inverse samples. -/
@[simp] theorem geometricAggregate_inverse_sample {count size : Nat}
    (branches : Fin count → ScaledInverseApproximation size)
    (weights : Fin count → GeometricApproximation) (index : Nat) :
    Approximation.Matrix.sampleMatrix
        (geometricAggregate branches weights).inverse index =
      weightedMatrix (fun branch => (weights branch).sample index)
        (fun branch =>
          Approximation.Matrix.sampleMatrix
            (branches branch).inverse index) := by
  unfold geometricAggregate
  exact sampleMatrix_geometricWeightedMatrix weights
    (fun branch => (branches branch).inverse) index

/-- Retain exact scalar and inverse sample agreement through finite weighted aggregation.

All branch and weight equalities refer to the same supplied sample index. -/
theorem geometricAggregate_sample {count size : Nat}
    {matrix : Square size}
    (geometricBranches : Fin count → ScaledInverseApproximation size)
    (exactBranches : Fin count → ScaledInverse matrix)
    (geometricWeights : Fin count → GeometricApproximation)
    (exactWeights : Fin count → Gaussian) (index : Nat)
    (scalarSamples : forall branch,
      (geometricBranches branch).scalar.sample index =
        (exactBranches branch).scalar)
    (inverseSamples : forall branch,
      Approximation.Matrix.sampleMatrix
          (geometricBranches branch).inverse index =
        (exactBranches branch).inverse)
    (weightSamples : forall branch,
      (geometricWeights branch).sample index = exactWeights branch) :
    (geometricAggregate geometricBranches geometricWeights).scalar.sample
      index =
        (aggregateScaledInverse exactBranches exactWeights).scalar ∧
      Approximation.Matrix.sampleMatrix
          (geometricAggregate geometricBranches geometricWeights).inverse
            index =
        (aggregateScaledInverse exactBranches exactWeights).inverse := by
  constructor
  · rw [geometricAggregate_scalar_sample,
      aggregateScaledInverse_scalar]
    apply FiniteSum.Fin.sumFin_congr
    intro branch
    rw [weightSamples branch, scalarSamples branch]
  · rw [geometricAggregate_inverse_sample]
    apply matrix_ext
    intro row column
    change
      weightedMatrix
          (fun branch => (geometricWeights branch).sample index)
          (fun branch =>
            Approximation.Matrix.sampleMatrix
              (geometricBranches branch).inverse index) row column =
        weightedMatrix exactWeights
          (fun branch => (exactBranches branch).inverse) row column
    rw [weightedMatrix_apply,
      weightedMatrix_apply]
    apply FiniteSum.Fin.sumFin_congr
    intro branch
    rw [weightSamples branch]
    have entrySample := matrix_eq_at
      (inverseSamples branch) row column
    rw [entrySample]

/-! The raw block formula is separated from its identity proofs so sampling
can be checked entrywise without transporting a dependent proof object across
matrix extensional equality. -/

/-- Compute the fraction-free block inverse from its scalar and smaller matrix.

The original pivot, row, column and two product caches determine the corner
and edge entries. Owned finite dispatch selects those same cached values or
the original squared-pivot multiple of a trailing entry. -/
@[expose] def rawBlockInverse {size : Nat} (matrix : Square (size + 1))
    (scalar : Gaussian) (inverse :
      Square size) : Square (size +
      1) :=
  let a := Blocks.head matrix
  let row := Blocks.topRow matrix
  let column := Blocks.leftColumn matrix
  let inverseColumn :=
    Multiplication.matrixVector inverse column
  let rowInverse := Multiplication.vectorMatrix row inverse
  let corner := scalar +
    Dot.dot row inverseColumn
  matrixOfFn fun i j => Data.Fin.cases
    (Data.Fin.cases corner (fun columnIndex => -a * rowInverse columnIndex) j)
    (fun rowIndex => Data.Fin.cases
      (-a * inverseColumn rowIndex)
      (fun columnIndex => (a * a) * inverse rowIndex columnIndex) j) i

/-- Read a raw block-inverse entry at its original finite coordinates.

The leading corner, two edge products and trailing scaled entry use the
original scalar, inverse and cached row-column products of the construction. -/
@[simp] theorem rawBlockInverse_apply {size : Nat}
    (matrix : Square (size + 1)) (scalar :
      Gaussian)
    (inverse : Square size) (row column : Fin (size + 1)) :
    rawBlockInverse matrix scalar inverse row column =
      Data.Fin.cases
        (Data.Fin.cases
          (scalar + Dot.dot
            (Blocks.topRow matrix)
            (Multiplication.matrixVector inverse
              (Blocks.leftColumn matrix)))
          (fun columnIndex =>
            -Blocks.head matrix *
              Multiplication.vectorMatrix
                (Blocks.topRow matrix) inverse
                  columnIndex) column)
        (fun rowIndex => Data.Fin.cases
          (-Blocks.head matrix *
            Multiplication.matrixVector inverse
              (Blocks.leftColumn matrix) rowIndex)
          (fun columnIndex =>
            (Blocks.head matrix *
              Blocks.head matrix) *
                inverse rowIndex columnIndex) column) row := by
  unfold rawBlockInverse
  rewrite [matrixOfFn_apply]
  exact Eq.refl _

/-- The raw block formula equals the certified block inverse for its retained data.

The original scalar and inverse are read at the same finite block coordinates.
Direct finite case analysis compares the leading corner, edges and trailing
block without changing either executable construction. -/
@[simp] theorem rawBlockInverse_eq_blockInverse {size : Nat}
    (matrix : Square (size + 1))
    (smaller : ScaledInverse (Schur.schur matrix)) :
    rawBlockInverse matrix smaller.scalar smaller.inverse =
      Scaled.Block.blockInverse matrix smaller := by
  apply matrix_ext
  intro row column
  refine Data.Fin.cases_induction ?_ (fun rowIndex => ?_) row
  · refine Data.Fin.cases_induction ?_ (fun columnIndex => ?_) column
    · rewrite [rawBlockInverse_apply,
        Scaled.Block.blockInverse_apply,
        Data.Fin.cases_zero, Data.Fin.cases_zero]
      exact Eq.refl _
    · rewrite [rawBlockInverse_apply,
        Scaled.Block.blockInverse_apply,
        Data.Fin.cases_zero, Data.Fin.cases_succ]
      exact Eq.refl _
  · refine Data.Fin.cases_induction ?_ (fun columnIndex => ?_) column
    · rewrite [rawBlockInverse_apply,
        Scaled.Block.blockInverse_apply,
        Data.Fin.cases_succ, Data.Fin.cases_zero,
        Data.Fin.cases_succ, Data.Fin.cases_zero]
      exact Eq.refl _
    · rewrite [rawBlockInverse_apply,
        Scaled.Block.blockInverse_apply,
        Data.Fin.cases_succ, Data.Fin.cases_succ,
        Data.Fin.cases_succ, Data.Fin.cases_succ]
      rewrite [pow_two]
      exact Eq.refl _

/-- Sampling the geometric block formula gives the raw exact block formula.

The original matrix, scalar and smaller inverse agree with their exact counterparts at the same supplied sample index.
-/
theorem geometricBlockInverse_sample {size : Nat}
    (geometricMatrix : GeometricMatrix (size + 1))
    (smaller : ScaledInverseApproximation size) (index : Nat)
    (exactMatrix : Square (size + 1)) (exactScalar :
      Gaussian)
    (exactInverse : Square size)
    (matrixSample :
      Approximation.Matrix.sampleMatrix geometricMatrix index =
        exactMatrix)
    (scalarSample : smaller.scalar.sample index = exactScalar)
    (inverseSample :
      Approximation.Matrix.sampleMatrix smaller.inverse index =
        exactInverse) :
    Approximation.Matrix.sampleMatrix
        (Approximation.Matrix.blockInverse
          geometricMatrix smaller) index =
      rawBlockInverse exactMatrix exactScalar exactInverse := by
  have rowSample :
      Approximation.Matrix.sampleVector
          (fun entry : Fin size => geometricMatrix 0 entry.succ) index =
        Blocks.topRow exactMatrix := by
    apply Data.Vector.Basic.vector_ext
    intro entry
    rw [Approximation.Matrix.sampleVector_apply,
      Blocks.topRow_apply]
    have sampledEntry := matrix_eq_at
      matrixSample 0 entry.succ
    rw [Approximation.Matrix.sampleMatrix_apply]

        at sampledEntry
    exact sampledEntry
  have columnSample :
      Approximation.Matrix.sampleVector
          (fun entry : Fin size => geometricMatrix entry.succ 0) index =
        Blocks.leftColumn exactMatrix := by
    apply Data.Vector.Basic.vector_ext
    intro entry
    rw [Approximation.Matrix.sampleVector_apply,
      Blocks.leftColumn_apply]
    have sampledEntry := matrix_eq_at
      matrixSample entry.succ 0
    rw [Approximation.Matrix.sampleMatrix_apply]

        at sampledEntry
    exact sampledEntry
  have inverseColumnSample :
      Approximation.Matrix.sampleVector
          (Approximation.Matrix.matrixVector smaller.inverse
            (fun entry : Fin size => geometricMatrix entry.succ 0)) index =
        Multiplication.matrixVector exactInverse
          (Blocks.leftColumn exactMatrix) := by
    apply Data.Vector.Basic.vector_ext
    intro entry
    rw [Approximation.Matrix.sampleVector_apply,
      Approximation.Matrix.matrixVector_sample,
      inverseSample, columnSample]
  have rowInverseSample :
      Approximation.Matrix.sampleVector
          (Approximation.Matrix.vectorMatrix
            (fun entry : Fin size => geometricMatrix 0 entry.succ)
              smaller.inverse) index =
        Multiplication.vectorMatrix
          (Blocks.topRow exactMatrix)
            exactInverse := by
    apply Data.Vector.Basic.vector_ext
    intro entry
    rw [Approximation.Matrix.sampleVector_apply,
      Approximation.Matrix.vectorMatrix_sample,
      inverseSample, rowSample]
  have headSample : (geometricMatrix 0 0).sample index =
      Blocks.head exactMatrix := by
    have sampledEntry := matrix_eq_at
      matrixSample 0 0
    rw [Approximation.Matrix.sampleMatrix_apply]

        at sampledEntry
    exact sampledEntry
  apply matrix_ext
  intro row column
  rewrite [Approximation.Matrix.sampleMatrix_apply,
    Approximation.Matrix.blockInverse_apply,
    rawBlockInverse_apply]
  refine Data.Fin.cases_induction ?_ (fun rowIndex => ?_) row
  · refine Data.Fin.cases_induction ?_ (fun columnIndex => ?_) column
    · rewrite [Data.Fin.cases_zero, Data.Fin.cases_zero,
        Data.Fin.cases_zero, Data.Fin.cases_zero]
      rewrite [GeometricApproximation.add_sample,
        scalarSample, Approximation.Matrix.dot_sample, rowSample, inverseColumnSample]
      exact Eq.refl _
    · rewrite [Data.Fin.cases_zero, Data.Fin.cases_succ,
        Data.Fin.cases_zero, Data.Fin.cases_succ]
      rewrite [GeometricApproximation.mul_sample,
        GeometricApproximation.neg_sample, headSample]
      have entrySample := Data.Vector.Basic.vector_eq_at rowInverseSample columnIndex
      rewrite [Approximation.Matrix.sampleVector_apply] at entrySample
      rewrite [entrySample]
      exact Eq.refl _
  · refine Data.Fin.cases_induction ?_ (fun columnIndex => ?_) column
    · rewrite [Data.Fin.cases_succ, Data.Fin.cases_zero,
        Data.Fin.cases_succ, Data.Fin.cases_zero]
      rewrite [GeometricApproximation.mul_sample,
        GeometricApproximation.neg_sample, headSample]
      have entrySample := Data.Vector.Basic.vector_eq_at inverseColumnSample rowIndex
      rewrite [Approximation.Matrix.sampleVector_apply] at entrySample
      rewrite [entrySample]
      exact Eq.refl _
    · rewrite [Data.Fin.cases_succ, Data.Fin.cases_succ,
        Data.Fin.cases_succ, Data.Fin.cases_succ]
      rewrite [GeometricApproximation.mul_sample,
        GeometricApproximation.mul_sample, headSample]
      have entrySample := matrix_eq_at inverseSample rowIndex columnIndex
      rewrite [Approximation.Matrix.sampleMatrix_apply] at entrySample
      rewrite [entrySample]
      exact Eq.refl _

/-- A synchronized pivot branch retains exact scalar and inverse sample agreement.

The smaller approximate and certified inverses are compared at the same sample index and original pivot coordinates. -/
theorem geometricPivotBranch_sample {size : Nat}
    (matrix : GeometricMatrix (size + 1))
    (rowPivot columnPivot : Fin (size + 1)) (index : Nat)
    (smaller : ScaledInverseApproximation size)
    (exactSmaller : ScaledInverse
      (Schur.schur
        (pivotMatrix
          (Approximation.Matrix.sampleMatrix matrix index)
            rowPivot columnPivot)))
    (scalarSample : smaller.scalar.sample index = exactSmaller.scalar)
    (inverseSample :
      Approximation.Matrix.sampleMatrix smaller.inverse index =
        exactSmaller.inverse) :
    (geometricPivotBranch matrix rowPivot columnPivot smaller).scalar.sample
          index =
        (pivotBranch
          (Approximation.Matrix.sampleMatrix matrix index)
            rowPivot columnPivot exactSmaller).scalar ∧
      Approximation.Matrix.sampleMatrix
          (geometricPivotBranch matrix rowPivot columnPivot smaller).inverse
            index =
        (pivotBranch
          (Approximation.Matrix.sampleMatrix matrix index)
            rowPivot columnPivot exactSmaller).inverse := by
  let geometricPivot := geometricPivotMatrix matrix rowPivot columnPivot
  let exactMatrix :=
    Approximation.Matrix.sampleMatrix matrix index
  let exactPivot := pivotMatrix exactMatrix rowPivot columnPivot
  have pivotSample :
      Approximation.Matrix.sampleMatrix geometricPivot index =
        exactPivot :=
    sampleMatrix_geometricPivotMatrix matrix rowPivot columnPivot index
  have extendedInverseSample :
      Approximation.Matrix.sampleMatrix
          (Approximation.Matrix.blockInverse
            geometricPivot smaller) index =
        (Scaled.Block.extendScaledInverse
          exactPivot exactSmaller).inverse := by
    calc
      Approximation.Matrix.sampleMatrix
          (Approximation.Matrix.blockInverse
            geometricPivot smaller) index =
          rawBlockInverse exactPivot exactSmaller.scalar
            exactSmaller.inverse :=
        geometricBlockInverse_sample geometricPivot smaller index exactPivot
          exactSmaller.scalar exactSmaller.inverse pivotSample scalarSample
            inverseSample
      _ = (Scaled.Block.extendScaledInverse
            exactPivot exactSmaller).inverse :=
        rawBlockInverse_eq_blockInverse exactPivot exactSmaller
  constructor
  · change
      (GeometricApproximation.mul
        (geometricPivot 0 0) smaller.scalar).sample index =
        (Scaled.Block.extendScaledInverse
          exactPivot exactSmaller).scalar
    rw [GeometricApproximation.mul_sample]
    have pivotEntry := matrix_eq_at
      pivotSample 0 0
    rw [Approximation.Matrix.sampleMatrix_apply]
      at pivotEntry
    rw [pivotEntry, scalarSample]
    rfl
  · change
      Approximation.Matrix.sampleMatrix
        (geometricUnpivotInverse
          (Approximation.Matrix.blockInverse
            geometricPivot smaller) rowPivot columnPivot) index = _
    rw [sampleMatrix_geometricUnpivotInverse, extendedInverseSample]
    rfl

/-- Every synchronized finite sample is exactly the pivot-complete scaled
inverse of the source matrix at that same sample index. -/
theorem completeApproximation_sample : forall {size : Nat}
    (matrix : GeometricMatrix size) (index : Nat),
    (completeApproximation matrix).scalar.sample index =
        (completeScaledInverse
          (Approximation.Matrix.sampleMatrix matrix index)).scalar ∧
      Approximation.Matrix.sampleMatrix
          (completeApproximation matrix).inverse index =
        (completeScaledInverse
          (Approximation.Matrix.sampleMatrix matrix index)).inverse
  | 0, _matrix, _index => by
      constructor
      · rfl
      · rfl
  | size + 1, matrix, index => by
      let exactMatrix :=
        Approximation.Matrix.sampleMatrix matrix index
      have branchSample : forall rowPivot columnPivot,
          (completeGeometricBranch matrix rowPivot columnPivot).scalar.sample
                index =
              (completeExactBranch exactMatrix rowPivot columnPivot).scalar ∧
            Approximation.Matrix.sampleMatrix
                (completeGeometricBranch matrix rowPivot columnPivot).inverse
                  index =
              (completeExactBranch exactMatrix rowPivot columnPivot).inverse
                := by
        intro rowPivot columnPivot
        let geometricPivot :=
          geometricPivotMatrix matrix rowPivot columnPivot
        have recursive :=
          completeApproximation_sample
          (Approximation.Matrix.schur geometricPivot) index
        have pivotSample := sampleMatrix_geometricPivotMatrix matrix
          rowPivot columnPivot index
        rw [Approximation.Matrix.sampleMatrix_schur,
          pivotSample] at recursive
        exact geometricPivotBranch_sample matrix rowPivot columnPivot index
          (completeApproximation
            (Approximation.Matrix.schur geometricPivot))
          (completeScaledInverse
            (Schur.schur
              (pivotMatrix exactMatrix rowPivot columnPivot)))
          recursive.1 recursive.2
      have rowSample : forall rowPivot,
          (completeGeometricRow matrix rowPivot).scalar.sample index =
                (completeExactRow exactMatrix rowPivot).scalar ∧
            Approximation.Matrix.sampleMatrix
                (completeGeometricRow matrix rowPivot).inverse index =
              (completeExactRow exactMatrix rowPivot).inverse := by
        intro rowPivot
        apply geometricAggregate_sample
          (completeGeometricBranch matrix rowPivot)
          (completeExactBranch exactMatrix rowPivot)
          (fun columnPivot => geometricConj
            (completeGeometricBranch matrix rowPivot columnPivot).scalar)
          (fun columnPivot => Data.Gaussian.Basic.conj
            (completeExactBranch exactMatrix rowPivot columnPivot).scalar)
          index
        · intro columnPivot
          exact (branchSample rowPivot columnPivot).1
        · intro columnPivot
          exact (branchSample rowPivot columnPivot).2
        · intro columnPivot
          rw [geometricConj_sample,
            (branchSample rowPivot columnPivot).1]
      rw [completeApproximation_succ matrix,
        completeScaledInverse_succ exactMatrix]
      exact geometricAggregate_sample
        (completeGeometricRow matrix)
          (completeExactRow exactMatrix)
        (fun rowPivot =>
          geometricConj
            (completeGeometricRow matrix rowPivot).scalar)
        (fun rowPivot => Data.Gaussian.Basic.conj (completeExactRow
          exactMatrix rowPivot).scalar)
        index
        (fun rowPivot => (rowSample rowPivot).1)
        (fun rowPivot => (rowSample rowPivot).2)
        (fun rowPivot => by
          rw [geometricConj_sample, (rowSample rowPivot).1])

end

end Purelib.Approximation.Matrix.PivotedScaledInverse
