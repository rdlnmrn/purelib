module

public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection
public import Purelib.Calculus.Linear.Euler.Schedule
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.NatCast
import Purelib.Calculus.Linear.Euler.Blocks.Prefix
import Purelib.Calculus.Linear.Euler.Refinement
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Algebra.FiniteSum.Prefix.Blocks

/-! # Two-to-one refinement of safe-axis Euler executions

An even fine-grid sample is the original coarse sample. The midpoint
variation and the original fine prefix growth pay the two-step defect
against each coarse step. Block stability compares the two cached
endpoints on the same oriented safe axis.
-/

public section

namespace Purelib.Curves.Legendre.Paths.AxisSegment.Safe

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Purelib.Algebra.FiniteSum.Prefix (coordinateSum_constant)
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

/-- Doubling both indices of a uniform rational fraction preserves the fraction. -/
private theorem doubleGrid_even_fraction (count index : Nat) :
    ((index * 2 : Nat) : Rational) / ((count * 2 : Nat) : Rational) =
      (index : Rational) / (count : Rational) := by
  rewrite [Nat.mul_comm index 2, Nat.mul_comm count 2,
    Algebra.NatCast.mul (R := Rational) 2 index, Algebra.NatCast.mul (R := Rational) 2 count]
  exact Field.mul_div_mul_left_direct (2 : Rational) _ _ (by decide +kernel)

/-- The midpoint is one fine width past the matching original coarse vertex. -/
private theorem doubleGrid_odd_difference (count index : Nat) :
    ((index * 2 + 1 : Nat) : Rational) / ((count * 2 : Nat) : Rational) -
        (index : Rational) / (count : Rational) = 1 / ((count * 2 : Nat) : Rational) := by
  rewrite [Algebra.NatCast.add (R := Rational) (index * 2) 1, ← doubleGrid_even_fraction count index]
  rewrite [Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
  ring1

/-- Two fine widths give the original coarse width of the same axis grid. -/
private theorem doubleGrid_width (count : Nat) :
    (1 : Rational) / ((count * 2 : Nat) : Rational) + 1 / ((count * 2 : Nat) : Rational) =
      1 / (count : Rational) := by
  let width : Rational := 1 / ((count * 2 : Nat) : Rational)
  change width + width = _
  exact (show width + width = (2 : Rational) * width by ring1).trans
    ((coordinateSum_constant width 2).symm.trans (Euler.reciprocalWidth_sum count 2 (by decide +kernel)))

variable (safe : AxisSegment.Safe segment)

/-- The whole-axis coefficient bounds pay the local two-to-one refinement defect.

The first term pays the midpoint coefficient variation. The second pays
the action of the midpoint matrix on the first half-step displacement.
-/
@[expose] def connectionRefinementDefectFactor : Rational :=
  2 * (2 * safe.connectionCoefficientDifferenceFactor + 2 ^ 2 * safe.connectionCoefficientCeiling ^ 2)

/-- The whole-axis two-to-one refinement factor is nonnegative. -/
theorem connectionRefinementDefectFactor_nonnegative : 0 ≤ safe.connectionRefinementDefectFactor := by
  have addNonnegative {left right : Rational} (first : 0 ≤ left) (last : 0 ≤ right) : 0 ≤ left + right :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le (add_le_add_direct first last)
  have variation : 0 ≤ safe.connectionCoefficientDifferenceFactor := by
    have bound := safe.connectionCoefficientsAt_difference_le 0 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    rewrite [show ((0 : Rational) - 1) ^ 2 = 1 by decide +kernel, Field.mul_one_direct] at bound
    exact (Norm.matrix_nonnegative _).trans bound
  unfold connectionRefinementDefectFactor
  exact mul_nonneg_direct (by decide +kernel)
    (addNonnegative (mul_nonneg_direct (by decide +kernel) variation)
      (mul_nonneg_direct (by decide +kernel) (sq_nonneg_direct _)))

/-- Compare one actual coarse axis step with its two consecutive fine steps from the same vector.

The even sample is the original coarse coefficient. The odd sample is
paid by the same safe axis's coefficient variation at one fine width.
The resulting vector quadrance is bounded at order four in the fine width.
-/
theorem connectionCoefficients_doubleStep_defect_le (count index : Nat) (countPositive : 0 < count)
    (before : index < count) (values : Vec Canonical 2) :
    let width : Rational := 1 / ((count * 2 : Nat) : Rational)
    Norm.vector (Euler.defect (segment.connectionCoefficients count index) (1 / (count : Rational)) values
      (Euler.step (segment.connectionCoefficients (count * 2) (index * 2 + 1)) width
        (Euler.step (segment.connectionCoefficients (count * 2) (index * 2)) width values))) ≤
      safe.connectionRefinementDefectFactor * Norm.vector values * width ^ 4 := by
  let width : Rational := 1 / ((count * 2 : Nat) : Rational)
  have evenCoefficient : segment.connectionCoefficients (count * 2) (index * 2) =
      segment.connectionCoefficients count index :=
    congrArg (fun fraction => Connection.alongMatrix (segment.pointAt fraction) (finish - start))
      (doubleGrid_even_fraction count index)
  have finePositive : 0 < count * 2 := Nat.mul_pos countPositive (by decide +kernel)
  have oddBefore : index * 2 + 1 < count * 2 := by omega0
  have variation := safe.connectionCoefficients_difference_le (count * 2) count finePositive countPositive
    (index * 2 + 1) index (Nat.le_of_lt oddBefore) (Nat.le_of_lt before)
  rewrite [doubleGrid_odd_difference] at variation
  have bound := Euler.doubleStep_defect_le (segment.connectionCoefficients count index)
    (segment.connectionCoefficients (count * 2) (index * 2 + 1)) width
    safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling
    safe.connectionCoefficientDifferenceFactor values
    (safe.connectionCoefficients_le count countPositive index (Nat.le_of_lt before))
    (safe.connectionCoefficients_le (count * 2) finePositive (index * 2 + 1) (Nat.le_of_lt oddBefore)) variation
  rewrite [evenCoefficient]
  rewrite [show width + width = 1 / (count : Rational) from doubleGrid_width count] at bound
  exact bound.trans_eq (by unfold connectionRefinementDefectFactor; ring1)

namespace ConnectionPreparation

variable {safe} {refinement : Nat} {initial : Vec Canonical 2}
variable (prepared : safe.ConnectionPreparation refinement initial)

/-- The retained finer grid has exactly two steps per retained coarser step. -/
theorem double_count_eq (fine : safe.ConnectionPreparation (refinement * 2) initial) :
    fine.count = prepared.count * 2 :=
  fine.count_eq.trans ((Nat.mul_assoc _ refinement 2).symm.trans
    (congrArg (fun count : Nat => count * 2) prepared.count_eq.symm))

/-- Scale the original two-to-one local defect by the fine-prefix bound from the retained coarse count. -/
@[expose] def refinementFactor : Rational :=
  safe.connectionRefinementDefectFactor * (prepared.amplification * Norm.vector initial)

/-- The original two-to-one refinement budget is nonnegative. -/
theorem refinementFactor_nonnegative : 0 ≤ prepared.refinementFactor :=
  mul_nonneg_direct safe.connectionRefinementDefectFactor_nonnegative
    (mul_nonneg_direct prepared.amplification_nonnegative (Norm.vector_nonnegative initial))

/-- Compare independently executed endpoints on the original grid and its two-to-one refinement.

Both caches use the same oriented safe axis and the literal initial
vector. Even prefixes of the fine execution supply the reference values
for the original coarser execution. The original coarse block response
pays the endpoint quadrance by a fixed scale divided by the refinement.
-/
theorem double_value_le (positive : 0 < refinement)
    (fine : safe.ConnectionPreparation (refinement * 2) initial) :
    Norm.vector (zipWith (fun first last => first - last) fine.value prepared.value) ≤
      Euler.endpointScale prepared.coarse prepared.refinementFactor / (refinement : Rational) := by
  let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative
  let count := coarse * refinement
  let fineCount := coarse * (refinement * 2)
  let width : Rational := 1 / (count : Rational)
  let fineWidth : Rational := 1 / (fineCount : Rational)
  let coefficients := segment.connectionCoefficients count
  let fineCoefficients := segment.connectionCoefficients fineCount
  let fineTrace := Euler.trace fineCoefficients (fun _ => fineWidth) initial
  let samples := fun index : Nat => fineTrace (index * 2)
  have coarsePositive : 0 < coarse := Euler.intervalCount_positive 2 _ _
  have countPositive : 0 < count := Nat.mul_pos coarsePositive positive
  have finePositive : 0 < refinement * 2 := Nat.mul_pos positive (by decide +kernel)
  have fineCountPositive : 0 < fineCount := Nat.mul_pos coarsePositive finePositive
  have doubledCount : fineCount = count * 2 := (Nat.mul_assoc coarse refinement 2).symm
  have matchingWidth : fineWidth + fineWidth = width := by
    dsimp only [fineWidth, width]
    rewrite [doubledCount]
    exact doubleGrid_width count
  have fineWidthNonnegative : 0 ≤ fineWidth :=
    Order.Field.div_nonneg_direct (by decide +kernel) (Cast.Order.natCast_pos_direct fineCountPositive).le
  have widthsOrdered : fineWidth ≤ width :=
    ((show fineWidth = fineWidth + 0 by ring1).trans_le
      (add_le_add_direct (Order.Basic.le_refl fineWidth) fineWidthNonnegative)).trans_eq matchingWidth
  have startingError :
      Norm.vector (zipWith (fun first last => first - last) (samples 0) initial) = 0 := by
    change Norm.vector (zipWith (fun first last => first - last) initial initial) = 0
    unfold Norm.vector
    exact (sumFin_congr (fun row =>
      (congrArg Norm.Basic.normSq ((zipWith_apply _ _ _ row).trans
        (Basic.sub_self _))).trans Norm.Basic.normSq_zero)).trans sumFin_zero
  have prefixBound (index : Nat) (within : index ≤ count) :
      Norm.vector (samples index) ≤ prepared.amplification * Norm.vector initial := by
    have before : index * 2 ≤ fineCount := (Nat.mul_le_mul_right 2 within).trans_eq doubledCount.symm
    unfold amplification
    rewrite [prepared.coarse_eq]
    exact Euler.trace_prefix_norm_le fineCoefficients initial safe.connectionCoefficientCeiling
      safe.connectionCoefficientCeiling_nonnegative (refinement * 2) finePositive
      (fun tick earlier => safe.connectionCoefficients_le fineCount fineCountPositive tick (Nat.le_of_lt earlier))
        (index * 2) before
  have defects (index : Nat) (before : index < count) :
      Norm.vector (Euler.defect (coefficients index) width (samples index) (samples (index + 1))) ≤
        prepared.refinementFactor * width ^ 4 := by
    have next : samples (index + 1) =
        Euler.step (fineCoefficients (index * 2 + 1)) fineWidth
          (Euler.step (fineCoefficients (index * 2)) fineWidth (samples index)) := by
      change fineTrace ((index + 1) * 2) = _
      rewrite [Nat.succ_mul]
      rfl
    have localBound :
        Norm.vector (Euler.defect (coefficients index) width (samples index)
          (Euler.step (fineCoefficients (index * 2 + 1)) fineWidth
            (Euler.step (fineCoefficients (index * 2)) fineWidth (samples index)))) ≤
          safe.connectionRefinementDefectFactor * Norm.vector (samples index) * fineWidth ^ 4 := by
      dsimp only [fineWidth, fineCoefficients]
      rewrite [doubledCount]
      exact safe.connectionCoefficients_doubleStep_defect_le count index countPositive before (samples index)
    rewrite [next]
    exact localBound.trans (mul_le_mul_direct
      (mul_le_mul_of_nonneg_left_direct (prefixBound index (Nat.le_of_lt before))
        safe.connectionRefinementDefectFactor_nonnegative)
      (pow_le_pow_direct fineWidthNonnegative widthsOrdered 4)
      (pow_nonneg_direct fineWidthNonnegative 4) prepared.refinementFactor_nonnegative)
  have stable := Euler.stability_blocks coefficients samples initial safe.connectionCoefficientCeiling
    safe.connectionCoefficientCeiling_nonnegative refinement positive prepared.refinementFactor
    prepared.refinementFactor_nonnegative
    (fun index before => safe.connectionCoefficients_le count countPositive index (Nat.le_of_lt before)) defects
  have fineCached : samples count = fine.value :=
    (congrArg fineTrace doubledCount.symm).trans fine.trace_eq.symm
  have coarseCached : Euler.trace coefficients (fun _ => width) initial count = prepared.value :=
    prepared.trace_eq.symm
  rewrite [fineCached, coarseCached, startingError] at stable
  rewrite [prepared.coarse_eq]
  exact stable.trans (Euler.blockBound_le coarse refinement coarsePositive positive
    prepared.refinementFactor prepared.refinementFactor_nonnegative)

end ConnectionPreparation

end Purelib.Curves.Legendre.Paths.AxisSegment.Safe

end
