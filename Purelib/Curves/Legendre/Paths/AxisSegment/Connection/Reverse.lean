module

public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection
public import Purelib.Calculus.Linear.Euler.Schedule
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Calculus.Linear.Euler.Blocks.Prefix
import Purelib.Curves.Legendre.Periods.Jets.Connection.Variation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Reversal bound on a common safe-axis Euler grid

The backward execution starts from the actual cached forward endpoint. The
forward trace, read in reverse order in the proof, supplies the reference
values for the original backward executor. The endpoint discrepancy decays
with the backward refinement and uses the original forward coarse count.
-/

public section

namespace Purelib.Curves.Legendre.Paths.AxisSegment.Safe

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Purelib.Algebra.Recurrence
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Data.Vector.Basic (zipWith_apply)
open Purelib.LinearAlgebra.Gaussian

variable {start finish : Canonical} {segment : AxisSegment start finish}

/-- The geometric coefficient contribution to one local reverse Euler defect.

Both directions use their own whole-axis coefficient ceilings, with the
variation estimate between the paired sampling points.
-/
@[expose] def connectionReverseDefectFactor (safe : AxisSegment.Safe segment) : Rational :=
  2 * (2 * safe.connectionCoefficientDifferenceFactor +
    4 * safe.reverse.connectionCoefficientCeiling * safe.connectionCoefficientCeiling)

variable {safe : AxisSegment.Safe segment}

/-- The local two-axis coefficient contribution is nonnegative on the original whole safe axes. -/
theorem connectionReverseDefectFactor_nonnegative : 0 ≤ safe.connectionReverseDefectFactor := by
  unfold connectionReverseDefectFactor
  have plusNonnegative {left right : Rational} (first : 0 ≤ left) (last : 0 ≤ right) : 0 ≤ left + right :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le (add_le_add_direct first last)
  have variationNonnegative : 0 ≤ safe.connectionCoefficientDifferenceFactor := by
    unfold Safe.connectionCoefficientDifferenceFactor Connection.matrixDifferenceFactor
    exact mul_nonneg_direct (mul_nonneg_direct (by decide +kernel)
      (plusNonnegative (sq_nonneg_direct _) (sq_nonneg_direct _))) (sq_nonneg_direct _)
  exact mul_nonneg_direct (by decide +kernel)
    (plusNonnegative (mul_nonneg_direct (by decide +kernel) variationNonnegative)
      (mul_nonneg_direct (mul_nonneg_direct (by decide +kernel)
        safe.reverse.connectionCoefficientCeiling_nonnegative) safe.connectionCoefficientCeiling_nonnegative))

namespace ConnectionPreparation

variable {start finish : Canonical} {segment : AxisSegment start finish}
    {safe : AxisSegment.Safe segment} {refinement : Nat} {initial : Vec Canonical 2}
variable (prepared : safe.ConnectionPreparation refinement initial)

/-- Every original fine-grid prefix has the growth bound from the retained coarse count.

The prefix is the proof-side original trace on this exact grid. Its first
and last indices use the original supplied vector and retained endpoint.
-/
theorem prefix_norm_le (positive : 0 < refinement) (index : Nat) (within : index ≤ prepared.count) :
    Norm.vector (Euler.trace (segment.connectionCoefficients prepared.count)
      (fun _ => 1 / (prepared.count : Rational)) initial index) ≤
      prepared.amplification * Norm.vector initial := by
  let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative
  let count := coarse * refinement
  have before : index ≤ count := within.trans_eq prepared.count_eq
  have gridPositive : 0 < count := Nat.mul_pos (Euler.intervalCount_positive 2 _ _) positive
  have bound := Euler.trace_prefix_norm_le (segment.connectionCoefficients count)
    initial safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative refinement positive
    (fun point earlier => safe.connectionCoefficients_le count gridPositive point (Nat.le_of_lt earlier)) index before
  rewrite [prepared.count_eq, amplification, prepared.coarse_eq]
  exact bound

/-- Calculate the local backward defect factor from the original forward initial vector and coarse count.

The variation term uses the same two-axis coefficient estimate and the
product term uses both original whole-axis ceilings. Multiplying by the
forward amplification pays the original vector at every paired step.
-/
@[expose] def reversalFactor : Rational :=
  safe.connectionReverseDefectFactor *
      (prepared.amplification * Norm.vector initial)

/-- Every factor in the retained forward preparation's backward defect budget is nonnegative. -/
theorem reversalFactor_nonnegative : 0 ≤ prepared.reversalFactor :=
  mul_nonneg_direct safe.connectionReverseDefectFactor_nonnegative
    (mul_nonneg_direct prepared.amplification_nonnegative (Norm.vector_nonnegative initial))

/-- The backward execution on the same grid returns to the original initial vector with a shrinking error.

Both given cache owners retain their own signed coefficients, coarse counts,
and endpoints. They must share a fine count, and the backward cache starts
from the literal retained forward endpoint. The original reverse step
bound and the forward prefix norm bound pay every local defect of the
reversed reference trace, including the first and last slots.
-/
theorem reverse_value_le (positive : 0 < refinement) {reverseRefinement : Nat}
    (returned : safe.reverse.ConnectionPreparation reverseRefinement prepared.value)
    (reversePositive : 0 < reverseRefinement) (sameCount : returned.count = prepared.count) :
    Norm.vector (zipWith (fun first last => first - last) initial returned.value) ≤
      Euler.endpointScale returned.coarse prepared.reversalFactor / (reverseRefinement : Rational) := by
  let coarse := Euler.intervalCount 2 safe.reverse.connectionCoefficientCeiling
    safe.reverse.connectionCoefficientCeiling_nonnegative
  let count := coarse * reverseRefinement
  let width : Rational := 1 / (count : Rational)
  let forwardCoefficients := segment.connectionCoefficients count
  let reverseCoefficients := segment.reverse.connectionCoefficients count
  let forward := Euler.trace forwardCoefficients (fun _ => width) initial
  let samples := fun index : Nat => forward (count - index)
  have countEq : count = prepared.count := returned.count_eq.symm.trans sameCount
  have countPositive : 0 < count :=
    Nat.mul_pos (Euler.intervalCount_positive 2 _ _) reversePositive
  have forwardCached : forward count = prepared.value :=
    (congrArg (fun ticks : Nat => Euler.trace (segment.connectionCoefficients ticks)
      (fun _ => 1 / (ticks : Rational)) initial ticks) countEq).trans prepared.value_eq.symm
  have sampleStart : samples 0 = prepared.value := by
    change forward (count - 0) = _
    rewrite [Nat.sub_zero]
    exact forwardCached
  have sampleEnd : samples count = initial := by
    change forward (count - count) = _
    rewrite [Nat.sub_self]
    exact Euler.trace_zero _ _ _
  have startingError :
      Norm.vector (zipWith (fun first last => first - last) (samples 0) prepared.value) = 0 := by
    rewrite [sampleStart]
    unfold Norm.vector
    exact (sumFin_congr (fun row =>
      (congrArg Norm.Basic.normSq ((zipWith_apply _ _ _ row).trans
        (Basic.sub_self _))).trans Norm.Basic.normSq_zero)).trans sumFin_zero
  have prefixBound (index : Nat) (within : index ≤ count) :
      Norm.vector (forward index) ≤ prepared.amplification * Norm.vector initial :=
    (congrArg (fun ticks : Nat => Norm.vector (Euler.trace (segment.connectionCoefficients ticks)
      (fun _ => 1 / (ticks : Rational)) initial index)) countEq).trans_le
      (prepared.prefix_norm_le positive index (within.trans_eq countEq))
  have defects (index : Nat) (before : index < count) :
      Norm.vector (Euler.defect (reverseCoefficients index) width (samples index) (samples (index + 1))) ≤
        prepared.reversalFactor * width ^ 4 := by
    let earlier := count - (index + 1)
    have pairedIndices : count - index = earlier + 1 := by unfold earlier; omega0
    have pairedStep : samples index = Euler.step (forwardCoefficients earlier) width (samples (index + 1)) :=
      (congrArg forward pairedIndices).trans (Euler.trace_succ forwardCoefficients (fun _ => width) initial earlier)
    have localBound := safe.reverseConnectionCoefficients_defect_le count index countPositive before
      (samples (index + 1))
    have earlierBound : Norm.vector (samples (index + 1)) ≤ prepared.amplification * Norm.vector initial :=
      prefixBound earlier (Nat.sub_le _ _)
    refine (congrArg (fun vector => Norm.vector (Euler.defect (reverseCoefficients index) width vector
      (samples (index + 1)))) pairedStep).trans_le (localBound.trans ?_)
    exact mul_le_mul_of_nonneg_right_direct
      (mul_le_mul_of_nonneg_left_direct earlierBound safe.connectionReverseDefectFactor_nonnegative)
      (pow_nonneg_direct (Order.Field.div_nonneg_direct (by decide +kernel)
        (Cast.Order.natCast_pos_direct countPositive).le) 4)
  have stable := Euler.stability_blocks reverseCoefficients samples prepared.value
    safe.reverse.connectionCoefficientCeiling safe.reverse.connectionCoefficientCeiling_nonnegative
    reverseRefinement reversePositive prepared.reversalFactor prepared.reversalFactor_nonnegative
    (fun index before => safe.reverse.connectionCoefficients_le count countPositive index (Nat.le_of_lt before)) defects
  have backwardCached : Euler.trace reverseCoefficients (fun _ => width) prepared.value count = returned.value :=
    returned.trace_eq.symm
  rewrite [sampleEnd, backwardCached, startingError] at stable
  rewrite [returned.coarse_eq]
  exact stable.trans (Euler.blockBound_le coarse reverseRefinement (Euler.intervalCount_positive 2 _ _)
    reversePositive prepared.reversalFactor prepared.reversalFactor_nonnegative)

/-- On a stationary safe axis both cached executions retain the exact original initial vector. -/
theorem reverse_stationary_value (same : finish = start) {reverseRefinement : Nat}
    (returned : safe.reverse.ConnectionPreparation reverseRefinement prepared.value) :
    returned.value = initial :=
  (returned.stationary_value same.symm).trans (prepared.stationary_value same)

end ConnectionPreparation

variable (safe : AxisSegment.Safe segment)

/-- Two original oriented connection preparations sharing their actual fine grid.

Each refinement multiplies the requested positive multiplier by the other
orientation's coarse count. The second cache starts from the actual
first endpoint, retaining both direction-specific preparations.
-/
@[expose] def ConnectionReturn (refinement : Nat) (initial : Vec Canonical 2) : Type :=
  let forwardCoarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling
    safe.connectionCoefficientCeiling_nonnegative
  let reverseCoarse := Euler.intervalCount 2 safe.reverse.connectionCoefficientCeiling
    safe.reverse.connectionCoefficientCeiling_nonnegative
  (forward : safe.ConnectionPreparation (reverseCoarse * refinement) initial) ×
    safe.reverse.ConnectionPreparation (forwardCoarse * refinement) forward.value

/-- Compute both oriented executions once from their original coarse selectors.

The two selected counts are retained outside the executors. Each executor
receives the exact selection already used in the common count, and the
second executor receives the cached forward endpoint.
-/
def prepareConnectionReturn (refinement : Nat) (positive : 0 < refinement)
    (initial : Vec Canonical 2) : safe.ConnectionReturn refinement initial :=
  let reversed := safe.reverse
  let forwardCoarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling
    safe.connectionCoefficientCeiling_nonnegative
  let reverseCoarse := Euler.intervalCount 2 reversed.connectionCoefficientCeiling
    reversed.connectionCoefficientCeiling_nonnegative
  let forward := safe.prepareConnectionFromCoarse ⟨forwardCoarse, rfl⟩ (reverseCoarse * refinement)
    (Nat.mul_pos (Euler.intervalCount_positive 2 _ _) positive) initial
  let backward := reversed.prepareConnectionFromCoarse ⟨reverseCoarse, rfl⟩ (forwardCoarse * refinement)
    (Nat.mul_pos (Euler.intervalCount_positive 2 _ _) positive) forward.value
  ⟨forward, backward⟩

namespace ConnectionReturn

variable {safe} {refinement : Nat} {initial : Vec Canonical 2}
variable (prepared : safe.ConnectionReturn refinement initial)

/-- Read the original cache for the forward execution. -/
@[expose] def forward : safe.ConnectionPreparation
    (Euler.intervalCount 2 safe.reverse.connectionCoefficientCeiling
      safe.reverse.connectionCoefficientCeiling_nonnegative * refinement) initial := prepared.1

/-- Read the original backward cache initialized by the actual forward endpoint. -/
@[expose] def backward : safe.reverse.ConnectionPreparation
    (Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative *
      refinement) prepared.forward.value := prepared.2

/-- Both actual fine counts agree by multiplication of their two retained coarse counts. -/
theorem count_eq : prepared.backward.count = prepared.forward.count :=
  prepared.backward.count_eq.trans ((Nat.mul_left_comm _ _ _).trans prepared.forward.count_eq.symm)

/-- Both original executions on a stationary axis yield the exact initial vector. -/
theorem stationary_value (same : finish = start) : prepared.backward.value = initial :=
  prepared.forward.reverse_stationary_value same prepared.backward

/-- The two cached endpoints satisfy the quantitative reversal law on their common grid.

The original backward coarse response pays the defects. Its refinement is
the product of the original forward coarse count and the requested multiplier.
-/
theorem difference_le (positive : 0 < refinement) :
    Norm.vector (zipWith (fun first last => first - last) initial prepared.backward.value) ≤
      Euler.endpointScale prepared.backward.coarse prepared.forward.reversalFactor /
        ((Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative *
          refinement : Nat) : Rational) :=
  prepared.forward.reverse_value_le (Nat.mul_pos (Euler.intervalCount_positive 2 _ _) positive)
    prepared.backward (Nat.mul_pos (Euler.intervalCount_positive 2 _ _) positive) prepared.count_eq

end ConnectionReturn

end Purelib.Curves.Legendre.Paths.AxisSegment.Safe

end
