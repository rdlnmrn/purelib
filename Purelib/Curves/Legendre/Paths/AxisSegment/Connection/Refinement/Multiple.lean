module

public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Refinement
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.NatCast
import Purelib.Algebra.Recurrence.Affine
import Purelib.Calculus.Linear.Euler.Blocks.Defect
import Purelib.Calculus.Linear.Euler.Blocks.Prefix
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Gaussian.Norm.Successive
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Tactic.Ring
import Purelib.Algebra.FiniteSum.Prefix.Blocks

/-! # Arbitrary integer refinements of the same original safe axis -/

public section

namespace Purelib.Curves.Legendre.Paths.AxisSegment.Safe.ConnectionPreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Purelib.Algebra.FiniteSum.Prefix (coordinateSum_constant)
open Purelib.Algebra.Recurrence
open Purelib.Calculus.Linear
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (zipWith_apply)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix (matrixOfFn)

/-- The finer fraction differs from its original coarse block start by the attained inner displacement. -/
private theorem block_fraction (count pieces index inner : Nat) (positive : 0 < pieces) :
    ((index * pieces + inner : Nat) : Rational) / ((count * pieces : Nat) : Rational) -
        (index : Rational) / (count : Rational) =
      (inner : Rational) * (1 / ((count * pieces : Nat) : Rational)) := by
  have atStart : ((index * pieces : Nat) : Rational) / ((count * pieces : Nat) : Rational) =
      (index : Rational) / (count : Rational) := by
    rewrite [Nat.mul_comm index pieces, Nat.mul_comm count pieces,
      Algebra.NatCast.mul (R := Rational) pieces index, Algebra.NatCast.mul (R := Rational) pieces count]
    exact Field.mul_div_mul_left_direct _ _ _ (Cast.Order.natCast_pos_direct positive).ne'
  rewrite [Algebra.NatCast.add (R := Rational) (index * pieces) inner, ← atStart]
  rewrite [Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
  ring1

/-- The coefficient variation factor follows from the same axis at its two endpoint fractions. -/
private theorem coefficientVariation_nonnegative {start finish : Canonical} {segment : AxisSegment start finish}
    (safe : AxisSegment.Safe segment) : 0 ≤ safe.connectionCoefficientDifferenceFactor := by
  have bounded := safe.connectionCoefficientsAt_difference_le 0 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rewrite [show ((0 : Rational) - 1) ^ 2 = 1 by decide +kernel, Field.mul_one_direct] at bounded
  exact (Norm.matrix_nonnegative _).trans bounded

variable {start finish : Canonical} {segment : AxisSegment start finish} {safe : AxisSegment.Safe segment}
variable {refinement : Nat} {initial : Vec Canonical 2}

/-- Compare both original endpoints using the full affine response on the coarse count.

The intermediate finer trace is the literal product refinement, with the
same original partition, cached starting vector and local forcing bounds.
-/
private theorem multiple_value_le_blocks (prepared : safe.ConnectionPreparation refinement initial)
    (positive : 0 < refinement) (pieces : Nat) (piecesPositive : 0 < pieces)
    (fine : safe.ConnectionPreparation (refinement * pieces) initial) :
    let width : Rational := 1 / ((prepared.coarse * refinement : Nat) : Rational)
    Norm.vector (zipWith (fun first last => first - last) fine.value prepared.value) ≤
      Affine.iterate (fun _ => (2 : Rational))
        (fun _ => 2 * ((refinement : Rational) * (prepared.refinementFactor * (width + 1) * width ^ 3)))
        0 prepared.coarse := by
  let ceiling := safe.connectionCoefficientCeiling
  let coarse := Euler.intervalCount 2 ceiling safe.connectionCoefficientCeiling_nonnegative
  let count := coarse * refinement
  let finerRefinement := refinement * pieces
  let fineCount := coarse * finerRefinement
  let width : Rational := 1 / (count : Rational)
  let fineWidth : Rational := 1 / (fineCount : Rational)
  let coefficients := segment.connectionCoefficients count
  let fineCoefficients := segment.connectionCoefficients fineCount
  let fineTrace := Euler.trace fineCoefficients (fun _ => fineWidth) initial
  let samples := fun index : Nat => fineTrace (index * pieces)
  let bound := prepared.amplification * Norm.vector initial
  have coarsePositive : 0 < coarse := Euler.intervalCount_positive 2 _ _
  have countPositive : 0 < count := Nat.mul_pos coarsePositive positive
  have refinedPositive : 0 < finerRefinement := Nat.mul_pos positive piecesPositive
  have fineCountPositive : 0 < fineCount := Nat.mul_pos coarsePositive refinedPositive
  have counts : fineCount = count * pieces := (Nat.mul_assoc coarse refinement pieces).symm
  have blockWidth : (pieces : Rational) * fineWidth = width := by
    dsimp only [fineWidth, width]
    rewrite [counts]
    exact (coordinateSum_constant _ pieces).symm.trans (Euler.reciprocalWidth_sum count pieces piecesPositive)
  have fineWidthPositive : 0 < fineWidth :=
    Order.Field.div_pos_direct (by decide +kernel) (Cast.Order.natCast_pos_direct fineCountPositive)
  have finBound (index : Nat) (before : index ≤ fineCount) : Norm.vector (fineTrace index) ≤ bound := by
    unfold bound amplification
    rewrite [prepared.coarse_eq]
    exact Euler.trace_prefix_norm_le fineCoefficients initial ceiling
      safe.connectionCoefficientCeiling_nonnegative finerRefinement refinedPositive
      (fun tick earlier => safe.connectionCoefficients_le fineCount fineCountPositive tick (Nat.le_of_lt earlier))
        index before
  have initialError : Norm.vector (zipWith (fun first last => first - last) (samples 0) initial) = 0 := by
    have startValue : samples 0 = initial :=
      (congrArg fineTrace (Nat.zero_mul pieces)).trans (Euler.trace_zero _ _ _)
    rewrite [startValue]
    unfold Norm.vector
    exact (sumFin_congr (fun row =>
      (congrArg normSq ((zipWith_apply _ _ _ row).trans (Basic.sub_self _))).trans normSq_zero)).trans sumFin_zero
  have defects (index : Nat) (before : index < count) :
      Norm.vector (Euler.defect (coefficients index) width (samples index) (samples (index + 1))) ≤
        prepared.refinementFactor * width ^ 4 := by
    let first := index * pieces
    let shifted := fun tick : Nat => fineCoefficients (first + tick)
    have blockEnd : first + pieces = (index + 1) * pieces := (Nat.succ_mul _ _).symm
    have globalEnd : first + pieces ≤ fineCount :=
      (blockEnd.trans_le (Nat.mul_le_mul_right pieces (Nat.succ_le_of_lt before))).trans_eq counts.symm
    have globalBound (tick : Nat) (within : tick < pieces) : first + tick < fineCount :=
      (Nat.add_lt_add_left within first).trans_le globalEnd
    have localPrefix (tick : Nat) (within : tick ≤ pieces) :
        Norm.vector (Euler.trace shifted (fun _ => fineWidth) (samples index) tick) ≤ bound :=
      (congrArg Norm.vector (Euler.trace_add fineCoefficients (fun _ => fineWidth) initial first tick)).symm.trans_le
        (finBound _ ((Nat.add_le_add_left within first).trans globalEnd))
    have varied (tick : Nat) (within : tick < pieces) :=
      safe.connectionCoefficients_difference_le fineCount count fineCountPositive countPositive
        (first + tick) index (Nat.le_of_lt (globalBound tick within)) (Nat.le_of_lt before)
    have fractionDifference (tick : Nat) :
        ((first + tick : Nat) : Rational) / (fineCount : Rational) -
          (index : Rational) / (count : Rational) = (tick : Rational) * fineWidth := by
      dsimp only [fineWidth, first]
      rewrite [counts]
      exact block_fraction count pieces index tick piecesPositive
    have variationBound (tick : Nat) (within : tick < pieces) :
        Norm.matrix (matrixOfFn (fun row column => shifted tick row column - coefficients index row column)) ≤
          safe.connectionCoefficientDifferenceFactor * ((pieces : Rational) * fineWidth) ^ 2 := by
      have scaled := mul_le_mul_of_nonneg_right_direct
        (Cast.Order.natCast_le_direct (Nat.le_of_lt within)) fineWidthPositive.le
      have nonnegative := mul_nonneg_direct
        (Cast.Order.natCast_le_direct (m := 0) (n := tick) (Nat.zero_le _)) fineWidthPositive.le
      have actual := varied tick within
      rewrite [fractionDifference] at actual
      exact actual.trans (mul_le_mul_of_nonneg_left_direct
        (pow_le_pow_direct nonnegative scaled 2) (coefficientVariation_nonnegative safe))
    have localBound := Euler.blockStep_defect_le (coefficients index) shifted (samples index)
      pieces fineWidth ceiling safe.connectionCoefficientDifferenceFactor bound
      safe.connectionCoefficientCeiling_nonnegative
      (fun tick earlier => safe.connectionCoefficients_le fineCount fineCountPositive _
        (Nat.le_of_lt (globalBound tick earlier)))
      variationBound localPrefix
    change Norm.vector (Euler.defect (coefficients index) ((pieces : Rational) * fineWidth) (samples index)
        (Euler.trace shifted (fun _ => fineWidth) (samples index) pieces)) ≤ _ at localBound
    have sameEndpoint : samples (index + 1) = Euler.trace shifted (fun _ => fineWidth) (samples index) pieces :=
      (congrArg fineTrace blockEnd.symm).trans
        (Euler.trace_add fineCoefficients (fun _ => fineWidth) initial first pieces)
    rewrite [blockWidth] at localBound
    rewrite [sameEndpoint]
    exact localBound.trans_eq (by
      unfold refinementFactor connectionRefinementDefectFactor bound
      unfold ceiling
      ring1)
  have stable := Euler.stability_blocks coefficients samples initial ceiling
    safe.connectionCoefficientCeiling_nonnegative refinement positive prepared.refinementFactor
    prepared.refinementFactor_nonnegative
    (fun index before => safe.connectionCoefficients_le count countPositive index (Nat.le_of_lt before)) defects
  have fineCached : samples count = fine.value :=
    (congrArg fineTrace counts.symm).trans fine.trace_eq.symm
  have coarseCached : Euler.trace coefficients (fun _ => width) initial count = prepared.value := prepared.trace_eq.symm
  rewrite [fineCached, coarseCached, initialError] at stable
  rewrite [prepared.coarse_eq]
  exact stable

/-- The original endpoints differ by a fixed charge for any positive integer refinement.

The independently prepared traces start at the same vector. Each original
coarse step compares with all actual finer steps in its block. The error
factor is independent of the number of finer steps in that block.
-/
theorem multiple_value_le (prepared : safe.ConnectionPreparation refinement initial)
    (positive : 0 < refinement) (pieces : Nat) (piecesPositive : 0 < pieces)
    (fine : safe.ConnectionPreparation (refinement * pieces) initial) :
    Norm.vector (zipWith (fun first last => first - last) fine.value prepared.value) ≤
      Euler.endpointScale prepared.coarse prepared.refinementFactor / (refinement : Rational) := by
  have coarsePositive : 0 < prepared.coarse :=
    prepared.coarse_eq.symm ▸ Euler.intervalCount_positive 2 _ _
  exact (multiple_value_le_blocks prepared positive pieces piecesPositive fine).trans
    (Euler.blockBound_le prepared.coarse refinement coarsePositive positive
      prepared.refinementFactor prepared.refinementFactor_nonnegative)

/-- The two actual endpoints have a quadratic error bound for any positive integer refinement.

Both executions begin at the same input. The coarse count comes from the
original preparation, and its inverse cube remains in the fixed endpoint
scale before either grid is compared.
-/
theorem multiple_value_le_quadratic (prepared : safe.ConnectionPreparation refinement initial)
    (positive : 0 < refinement) (pieces : Nat) (piecesPositive : 0 < pieces)
    (fine : safe.ConnectionPreparation (refinement * pieces) initial) :
    Norm.vector (zipWith (fun first last => first - last) fine.value prepared.value) ≤
      Euler.quadraticEndpointScale prepared.coarse prepared.refinementFactor / (refinement : Rational) ^ 2 := by
  have coarsePositive : 0 < prepared.coarse :=
    prepared.coarse_eq.symm ▸ Euler.intervalCount_positive 2 _ _
  exact (multiple_value_le_blocks prepared positive pieces piecesPositive fine).trans
    (Euler.blockBound_le_quadratic prepared.coarse refinement coarsePositive positive
      prepared.refinementFactor prepared.refinementFactor_nonnegative)

/-- Transport the finer refinement index while keeping its quadratic endpoint bound. -/
private theorem multiple_value_le_quadratic_of_eq (prepared : safe.ConnectionPreparation refinement initial)
    (positive : 0 < refinement) {pieces finer : Nat} (piecesPositive : 0 < pieces)
    (fine : safe.ConnectionPreparation finer initial) (index : finer = refinement * pieces) :
    Norm.vector (zipWith (· - ·) fine.value prepared.value) ≤
      Euler.quadraticEndpointScale prepared.coarse prepared.refinementFactor / (refinement : Rational) ^ 2 := by
  cases index
  exact prepared.multiple_value_le_quadratic positive pieces piecesPositive fine

/-- Compare two independent grids using the squared inverse of each actual refinement.

The product grid retains the original shared input and each independent
grid. Both differences keep the original coarse count's inverse cube in
a common scale, and the two refinement denominators remain distinct.
-/
theorem value_difference_le_quadratic (prepared : safe.ConnectionPreparation refinement initial)
    (positive : 0 < refinement) {otherRefinement : Nat}
    (other : safe.ConnectionPreparation otherRefinement initial) (otherPositive : 0 < otherRefinement) :
    let scale := Euler.quadraticEndpointScale prepared.coarse prepared.refinementFactor
    Norm.vector (zipWith (· - ·) prepared.value other.value) ≤
      2 * (scale / (refinement : Rational) ^ 2 + scale / (otherRefinement : Rational) ^ 2) := by
  let common := safe.prepareConnection (refinement * otherRefinement) (Nat.mul_pos positive otherPositive) initial
  have firstPaid := (Norm.vector_sub_swap prepared.value common.value).trans_le
    (prepared.multiple_value_le_quadratic positive otherRefinement otherPositive common)
  have lastPaid := other.multiple_value_le_quadratic_of_eq otherPositive positive common (Nat.mul_comm _ _)
  have sameCoarse := other.coarse_eq.trans prepared.coarse_eq.symm
  have sameFactor : other.refinementFactor = prepared.refinementFactor := by
    unfold refinementFactor amplification
    rw [sameCoarse]
  rw [sameCoarse, sameFactor] at lastPaid
  exact (Norm.vector_sub_le_via prepared.value common.value other.value).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct firstPaid lastPaid) (by decide +kernel))

/-- Two independently retained positive grids on the same safe axis have a common inverse-refinement charge.

The product refinement supplies one reference execution from the common
original initial vector. The fixed charge uses the actual original coarse
count and does not change with either fine count.
-/
theorem value_difference_le (prepared : safe.ConnectionPreparation refinement initial)
    (positive : 0 < refinement) {otherRefinement : Nat}
    (other : safe.ConnectionPreparation otherRefinement initial) (otherPositive : 0 < otherRefinement) :
    Norm.vector (zipWith (fun first last => first - last) prepared.value other.value) ≤
      2 * (Euler.endpointScale prepared.coarse prepared.refinementFactor / (refinement : Rational) +
        Euler.endpointScale prepared.coarse prepared.refinementFactor / (otherRefinement : Rational)) := by
  have coarsePositive : 0 < prepared.coarse :=
    prepared.coarse_eq.symm ▸ Euler.intervalCount_positive 2 _ _
  exact (prepared.value_difference_le_quadratic positive other otherPositive).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct
      (Euler.quadraticEndpointBound_le _ _ coarsePositive positive prepared.refinementFactor_nonnegative)
      (Euler.quadraticEndpointBound_le _ _ coarsePositive otherPositive prepared.refinementFactor_nonnegative))
      (by decide +kernel))

end Purelib.Curves.Legendre.Paths.AxisSegment.Safe.ConnectionPreparation

end
