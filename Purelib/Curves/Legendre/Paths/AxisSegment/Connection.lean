module

public import Purelib.Curves.Legendre.Paths.AxisSegment
public import Purelib.Curves.Legendre.Periods.Jets.Connection.Variation
public import Purelib.Calculus.Linear.Euler.Blocks
import Purelib.Calculus.Linear.Euler.Forward
import Purelib.Calculus.Linear.Euler.Reverse
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.Recurrence.Affine.Constant
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Independent connection execution on whole safe Legendre axes

The original whole-axis clearances give one coefficient ceiling before
choosing the Euler grid. The executor retains its actual coarse count,
fine count and endpoint. Its stability compares two independently supplied
initial vectors; no geometric period or monodromy matrix defines a value.
-/

public section

namespace Purelib.Curves.Legendre.Paths.AxisSegment

open Purelib
open Purelib.Calculus.Linear
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Curves.Legendre.PicardFuchs.Clearance (ParameterClearance)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale normSq_scale)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.LinearAlgebra (Matrix)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.LinearAlgebra.Gaussian

variable {start finish : Canonical} (segment : AxisSegment start finish)

/-- The original direction-scaled connection coefficients on the displayed uniform axis grid. -/
@[expose] def connectionCoefficients (count index : Nat) : Matrix Canonical 2 :=
  Connection.alongMatrix (segment.pointAt ((index : Rational) / (count : Rational))) (finish - start)

namespace Safe

variable {segment} (safe : Safe segment)

/-- The actual two whole-axis distance floors give a uniform connection matrix ceiling. -/
@[expose] def connectionMatrixCeiling : Rational :=
  4 * ((segment.quadranceCeiling + 1) *
    (4 * safe.avoidsZero.bound * safe.avoidsOne.bound)⁻¹)

/-- The whole-axis matrix ceiling is nonnegative from the two retained positive clearances. -/
theorem connectionMatrixCeiling_nonnegative : 0 ≤ safe.connectionMatrixCeiling :=
  mul_nonneg_direct (by decide +kernel)
    (mul_nonneg_direct
      (add_pos_of_nonneg_of_pos_direct segment.quadranceCeiling_nonnegative (by decide +kernel)).le
      (Order.Field.inv_pos_direct
        (mul_pos_direct (mul_pos_direct (by decide +kernel) safe.avoidsZero.positive)
          safe.avoidsOne.positive)).le)

/-- The original safe-axis clearances bound the actual connection matrix throughout the entire unit interval. -/
theorem connectionMatrix_le (fraction : Rational) (nonnegative : 0 ≤ fraction) (unit : fraction ≤ 1) :
    Norm.matrix (Connection.matrix (segment.pointAt fraction)) ≤ safe.connectionMatrixCeiling :=
  Connection.matrix_le_of_clearance (ParameterClearance.ofAxisSegmentPoint safe fraction nonnegative unit)
    segment.quadranceCeiling (segment.pointAt_normSq_le fraction nonnegative unit)

/-- The oriented axis Jacobian multiplies the same retained whole-axis matrix ceiling. -/
@[expose] def connectionCoefficientCeiling : Rational :=
  Norm.Basic.normSq (finish - start) * safe.connectionMatrixCeiling

/-- The actual direction-scaled coefficient ceiling is nonnegative for every safe axis. -/
theorem connectionCoefficientCeiling_nonnegative : 0 ≤ safe.connectionCoefficientCeiling :=
  mul_nonneg_direct (Norm.Basic.normSq_nonneg (finish - start)) safe.connectionMatrixCeiling_nonnegative

/-- A natural grid index through its final vertex gives a fraction in the closed unit interval. -/
private theorem gridFraction_in_unit (count index : Nat) (positive : 0 < count) (before : index ≤ count) :
    0 ≤ (index : Rational) / (count : Rational) ∧ (index : Rational) / (count : Rational) ≤ 1 := by
  have denominator := Cast.Order.natCast_pos_direct (n := count) positive
  exact ⟨Order.Field.div_nonneg_direct (Cast.Order.natCast_le_direct (m := 0) (n := index) (Nat.zero_le index))
      denominator.le,
    (Order.Field.div_le_iff_pos denominator).mpr
      ((Cast.Order.natCast_le_direct (m := index) (n := count) before).trans_eq
        (Field.one_mul _).symm)⟩

/-- Every actual finite grid coefficient is bounded by the same precomputed whole-axis ceiling. -/
theorem connectionCoefficients_le (count : Nat) (positive : 0 < count) (index : Nat) (before : index < count) :
    Norm.matrix (segment.connectionCoefficients count index) ≤ safe.connectionCoefficientCeiling := by
  have unit := gridFraction_in_unit count index positive (Nat.le_of_lt before)
  exact (Connection.alongMatrix_norm _ _).trans_le
    (mul_le_mul_of_nonneg_left_direct (safe.connectionMatrix_le _ unit.1 unit.2)
      (Norm.Basic.normSq_nonneg (finish - start)))

/-- Compute the squared-norm variation factor for this safe axis's actual directional coefficients.

The two whole-axis singular-value clearances and the fixed displacement
determine the factor before choosing any coefficient sample or Euler grid.
-/
@[expose] def connectionCoefficientDifferenceFactor : Rational :=
  Connection.matrixDifferenceFactor safe.avoidsZero.bound safe.avoidsOne.bound *
    Norm.Basic.normSq (finish - start) ^ 2

/-- The directional coefficients at two original axis fractions differ by at most the paid squared displacement.

Both fractions may come from any finite grid on this axis, including the
terminal vertex. The original whole-axis clearances apply at both points.
-/
theorem connectionCoefficientsAt_difference_le (first last : Rational)
    (firstNonnegative : 0 ≤ first) (firstUnit : first ≤ 1)
    (lastNonnegative : 0 ≤ last) (lastUnit : last ≤ 1) :
    Norm.matrix (matrixOfFn (fun row column =>
      Connection.alongMatrix (segment.pointAt first) (finish - start) row column -
        Connection.alongMatrix (segment.pointAt last) (finish - start) row column)) ≤
      safe.connectionCoefficientDifferenceFactor * (first - last) ^ 2 := by
  let firstClearance := ParameterClearance.ofAxisSegmentPoint safe first firstNonnegative firstUnit
  let lastClearance := ParameterClearance.ofAxisSegmentPoint safe last lastNonnegative lastUnit
  have bound := Connection.alongMatrix_difference_le (finish - start)
    safe.avoidsZero.positive safe.avoidsOne.positive
    firstClearance.zeroLower lastClearance.zeroLower firstClearance.oneLower lastClearance.oneLower
  have movement : segment.pointAt first - segment.pointAt last = scale (first - last) (finish - start) := by
    rewrite [segment.pointAt_eq_scale first, segment.pointAt_eq_scale last]
    apply Basic.ext
    · simp only [Basic.sub_re, Basic.add_re, Scale.scale_re]
      ring1
    · simp only [Basic.sub_im, Basic.add_im, Scale.scale_im]
      ring1
  exact bound.trans_eq (by
    rewrite [movement, normSq_scale]
    unfold connectionCoefficientDifferenceFactor
    ring1)

/-- The actual coefficient readings on two grids of this same axis obey the whole-axis variation estimate. -/
theorem connectionCoefficients_difference_le (firstCount lastCount : Nat)
    (firstPositive : 0 < firstCount) (lastPositive : 0 < lastCount) (firstIndex lastIndex : Nat)
    (firstBefore : firstIndex ≤ firstCount) (lastBefore : lastIndex ≤ lastCount) :
    Norm.matrix (matrixOfFn (fun row column =>
      segment.connectionCoefficients firstCount firstIndex row column -
        segment.connectionCoefficients lastCount lastIndex row column)) ≤
      safe.connectionCoefficientDifferenceFactor *
        ((firstIndex : Rational) / (firstCount : Rational) - (lastIndex : Rational) / (lastCount : Rational)) ^ 2 :=
  let first := gridFraction_in_unit firstCount firstIndex firstPositive firstBefore
  let last := gridFraction_in_unit lastCount lastIndex lastPositive lastBefore
  safe.connectionCoefficientsAt_difference_le _ _ first.1 first.2 last.1 last.2

/-- A backward connection step at the original right endpoint has the derived quadratic local error.

Both coefficients are the actual directional matrices at the displayed
forward and reverse fractions. Each uses its own whole-axis ceiling,
and the original two-point coefficient estimate pays their signed sum.
The squared-norm defect is bounded by a constant times the fourth power
of the original cell width.
-/
theorem reverseConnectionStep_defect_le (first last : Rational)
    (firstNonnegative : 0 ≤ first) (firstUnit : first ≤ 1)
    (lastNonnegative : 0 ≤ last) (lastUnit : last ≤ 1) (values : Vec Canonical 2) :
    Norm.vector (Euler.defect
      (Connection.alongMatrix (segment.reverse.pointAt (1 - last)) (start - finish)) (last - first)
      (Euler.step (Connection.alongMatrix (segment.pointAt first) (finish - start)) (last - first) values) values) ≤
      (2 * (2 * safe.connectionCoefficientDifferenceFactor +
        4 * safe.reverse.connectionCoefficientCeiling * safe.connectionCoefficientCeiling) *
          Norm.vector values) * (last - first) ^ 4 := by
  let forward := Connection.alongMatrix (segment.pointAt first) (finish - start)
  let backward := Connection.alongMatrix (segment.reverse.pointAt (1 - last)) (start - finish)
  have reversePoint : segment.reverse.pointAt (1 - last) = segment.pointAt last := by
    rewrite [segment.pointAt_reverse, show 1 - (1 - last) = last by ring1]
    rfl
  have reverseNonnegative : 0 ≤ 1 - last := sub_nonneg_direct lastUnit
  have reverseUnit : 1 - last ≤ 1 :=
    (sub_le_sub_direct (Data.Rat.Fraction.Order.Basic.le_refl (1 : Rational)) lastNonnegative).trans_eq (by ring1)
  have forwardBound : Norm.matrix forward ≤ safe.connectionCoefficientCeiling :=
    (Connection.alongMatrix_norm _ _).trans_le (mul_le_mul_of_nonneg_left_direct
      (safe.connectionMatrix_le first firstNonnegative firstUnit) (Norm.Basic.normSq_nonneg _))
  have backwardBound : Norm.matrix backward ≤ safe.reverse.connectionCoefficientCeiling :=
    (Connection.alongMatrix_norm _ _).trans_le (mul_le_mul_of_nonneg_left_direct
      (safe.reverse.connectionMatrix_le (1 - last) reverseNonnegative reverseUnit)
      (Norm.Basic.normSq_nonneg _))
  have cancellation : Matrix.add forward backward =
      matrixOfFn (fun row column => forward row column -
        Connection.alongMatrix (segment.pointAt last) (finish - start) row column) := by
    apply matrix_ext
    intro row column
    rewrite [Matrix.add_apply, matrixOfFn_apply]
    dsimp only [backward]
    rewrite [reversePoint,
      Connection.alongMatrix_apply (segment.pointAt last) (start - finish) row column,
      Connection.alongMatrix_apply (segment.pointAt last) (finish - start) row column]
    ring1
  have variation : Norm.matrix (Matrix.add forward backward) ≤
      safe.connectionCoefficientDifferenceFactor * (last - first) ^ 2 := by
    rewrite [cancellation, show (last - first) ^ 2 = (first - last) ^ 2 by ring1]
    exact safe.connectionCoefficientsAt_difference_le first last firstNonnegative firstUnit lastNonnegative lastUnit
  have bound := Euler.reverseStep_defect_le forward backward (last - first) _ _ _ values
    forwardBound backwardBound variation
  exact bound.trans_eq (by
    change (2 * ((2 : Rational) * _ + (2 : Rational) ^ 2 * _ * _) * Norm.vector values) * _ = _
    ring1)

/-- The rational fraction of the complementary natural grid index is the original time reversed. -/
private theorem gridFraction_complement (count index : Nat) (positive : 0 < count) (before : index ≤ count) :
    1 - ((count - index : Nat) : Rational) / (count : Rational) = (index : Rational) / (count : Rational) := by
  have denominator := (Cast.Order.natCast_pos_direct (n := count) positive).ne'
  have summed : ((count - index : Nat) : Rational) + (index : Rational) = (count : Rational) :=
    (Cast.natCast_add_direct (count - index) index).symm.trans
      (congrArg (fun value : Nat => (value : Rational)) (Nat.sub_add_cancel before))
  apply Field.mul_right_cancel_of_ne denominator
  calc
    _ = (count : Rational) - (((count - index : Nat) : Rational) / (count : Rational)) * (count : Rational) := by
      ring1
    _ = (count : Rational) - ((count - index : Nat) : Rational) := by
      rewrite [Field.div_mul_cancel_of_ne _ _ denominator]
      rfl
    _ = (index : Rational) := by rewrite [← summed]; ring1
    _ = _ := (Field.div_mul_cancel_of_ne _ _ denominator).symm

/-- Consecutive natural grid positions differ by exactly the original reciprocal grid width. -/
private theorem gridFraction_succ_difference (count index : Nat) (positive : 0 < count) :
    (((index + 1 : Nat) : Rational) / (count : Rational)) - (index : Rational) / (count : Rational) =
      1 / (count : Rational) := by
  let denominator := (count : Rational)
  have nonzero := (Cast.Order.natCast_pos_direct (n := count) positive).ne'
  apply Field.mul_right_cancel_of_ne nonzero
  calc
    _ = ((((index + 1 : Nat) : Rational) / denominator) * denominator) -
        (((index : Rational) / denominator) * denominator) := by ring1
    _ = ((index + 1 : Nat) : Rational) - (index : Rational) := by
      rewrite [Field.div_mul_cancel_of_ne _ _ nonzero, Field.div_mul_cancel_of_ne _ _ nonzero]
      rfl
    _ = 1 := by
      rewrite [Cast.natCast_add_direct]
      change (index : Rational) + 1 - (index : Rational) = 1
      ring1
    _ = _ := (Field.div_mul_cancel_of_ne _ _ nonzero).symm

/-- The actual reverse grid step at an index has a paid defect against its original forward step.

The paired forward step starts at `count - (index + 1)` and the reverse step
starts at the same geometric point as the original forward step's end.
Both coefficients come from their respective original safe axes and the
same displayed positive grid count.
-/
theorem reverseConnectionCoefficients_defect_le (count index : Nat) (positive : 0 < count)
    (before : index < count) (values : Vec Canonical 2) :
    Norm.vector (Euler.defect (segment.reverse.connectionCoefficients count index) (1 / (count : Rational))
      (Euler.step (segment.connectionCoefficients count (count - (index + 1))) (1 / (count : Rational)) values)
      values) ≤
      (2 * (2 * safe.connectionCoefficientDifferenceFactor +
        4 * safe.reverse.connectionCoefficientCeiling * safe.connectionCoefficientCeiling) *
          Norm.vector values) * (1 / (count : Rational)) ^ 4 := by
  let earlier := count - (index + 1)
  let later := count - index
  have earlierUnit := gridFraction_in_unit count earlier positive (Nat.sub_le _ _)
  have laterUnit := gridFraction_in_unit count later positive (Nat.sub_le _ _)
  have next : earlier + 1 = later := by unfold earlier later; omega0
  have width : (later : Rational) / (count : Rational) - (earlier : Rational) / (count : Rational) =
      1 / (count : Rational) := by
    rewrite [← next]
    exact gridFraction_succ_difference count earlier positive
  have complement : 1 - (later : Rational) / (count : Rational) = (index : Rational) / (count : Rational) :=
    gridFraction_complement count index positive (Nat.le_of_lt before)
  have bound := safe.reverseConnectionStep_defect_le ((earlier : Rational) / (count : Rational))
    ((later : Rational) / (count : Rational)) earlierUnit.1 earlierUnit.2 laterUnit.1 laterUnit.2 values
  rewrite [width, complement] at bound
  exact bound

/-- The actual selected coarse/fine counts and independently computed Euler endpoint with their whole factories.

The coarse subtype binds the original interval selector. The fine count
retains that coarse count times the requested refinement and its positive
bound. The endpoint retains the full execution on that same grid.
-/
@[expose] def ConnectionPreparation (refinement : Nat) (initial : Vec Canonical 2) : Type _ :=
  Σ coarse : {value : Nat // value = Euler.intervalCount 2 safe.connectionCoefficientCeiling
      safe.connectionCoefficientCeiling_nonnegative},
  Σ count : {value : Nat // value = coarse.val * refinement ∧ 0 < value},
    {value : Vec Canonical 2 // value = Euler.trace (segment.connectionCoefficients count.val)
      (fun _ => 1 / (count.val : Rational)) initial count.val}

/-- Execute the original axis from an already retained whole-axis interval selection.

The original selector's value and equation remain the first cache. The
actual positive fine count is computed from that value before the
endpoint executes on the same grid.
-/
def prepareConnectionFromCoarse
    (coarse : {value : Nat // value = Euler.intervalCount 2 safe.connectionCoefficientCeiling
      safe.connectionCoefficientCeiling_nonnegative})
    (refinement : Nat) (positive : 0 < refinement) (initial : Vec Canonical 2) :
    safe.ConnectionPreparation refinement initial :=
  let count := coarse.val * refinement
  have coarsePositive : 0 < coarse.val := Eq.mpr (congrArg (fun count : Nat => 0 < count) coarse.property)
    (Euler.intervalCount_positive 2 _ _)
  let coefficients := segment.connectionCoefficients count
  let widths := fun _ : Nat => 1 / (count : Rational)
  let value := Euler.traceForward coefficients widths initial count
  ⟨coarse, ⟨count, rfl, Nat.mul_pos coarsePositive positive⟩,
    ⟨value, Euler.traceForward_eq coefficients widths initial count⟩⟩

/-- Construct the independent axis connection endpoint from its actual clearances and a positive refinement.

The original interval selector runs once. The fine count is retained
before one original Euler execution. Each original coefficient matrix is
materialized once per step.
-/
def prepareConnection (refinement : Nat) (positive : 0 < refinement) (initial : Vec Canonical 2) :
    safe.ConnectionPreparation refinement initial :=
  let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling
    safe.connectionCoefficientCeiling_nonnegative
  safe.prepareConnectionFromCoarse ⟨coarse, rfl⟩ refinement positive initial

/-- Using the already retained interval selection is exactly the original ordinary axis factory. -/
theorem prepareConnectionFromCoarse_eq
    (coarse : {value : Nat // value = Euler.intervalCount 2 safe.connectionCoefficientCeiling
      safe.connectionCoefficientCeiling_nonnegative})
    (refinement : Nat) (positive : 0 < refinement) (initial : Vec Canonical 2) :
    safe.prepareConnectionFromCoarse coarse refinement positive initial =
      safe.prepareConnection refinement positive initial := by
  unfold prepareConnection
  exact congrArg (fun cached => safe.prepareConnectionFromCoarse cached refinement positive initial)
    (Subtype.ext coarse.property)

namespace ConnectionPreparation

variable {safe} {refinement : Nat} {initial : Vec Canonical 2}
variable (prepared : safe.ConnectionPreparation refinement initial)

/-- Read the same computed coarse count without repeating its interval search. -/
@[expose] def coarse : Nat := prepared.1.val

/-- The retained coarse count is its whole original interval-selector result. -/
theorem coarse_eq : prepared.coarse = Euler.intervalCount 2 safe.connectionCoefficientCeiling
    safe.connectionCoefficientCeiling_nonnegative := prepared.1.property

/-- Read the same actual fine count retained before coefficient execution. -/
@[expose] def count : Nat := prepared.2.1.val

/-- The same retained fine count is the selected coarse count times the actual requested refinement. -/
theorem count_eq : prepared.count =
    Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative *
      refinement :=
  prepared.2.1.property.1.trans (congrArg (fun value : Nat => value * refinement) prepared.coarse_eq)

/-- The actual retained grid has a positive fine count. -/
theorem count_positive : 0 < prepared.count := prepared.2.1.property.2

/-- Read the same independently executed connection endpoint. -/
@[expose] def value : Vec Canonical 2 := prepared.2.2.val

/-- The retained endpoint is its original whole Euler execution on the retained actual grid. -/
theorem value_eq : prepared.value = Euler.trace (segment.connectionCoefficients prepared.count)
    (fun _ => 1 / (prepared.count : Rational)) initial prepared.count := prepared.2.2.property

/-- Exact count transport reads the same endpoint on the original selected grid without executing it again. -/
theorem trace_eq : prepared.value =
    let count := Euler.intervalCount 2 safe.connectionCoefficientCeiling
      safe.connectionCoefficientCeiling_nonnegative * refinement
    Euler.trace (segment.connectionCoefficients count) (fun _ => 1 / (count : Rational)) initial count :=
  prepared.value_eq.trans (congrArg (fun count : Nat =>
    Euler.trace (segment.connectionCoefficients count) (fun _ => 1 / (count : Rational)) initial count)
      prepared.count_eq)

/-- A stationary original axis leaves the same initial vector unchanged at every retained refinement. -/
theorem stationary_value (same : finish = start) : prepared.value = initial := by
  have direction : finish - start = 0 :=
    (congrArg (fun value : Canonical => value - start) same).trans (Basic.sub_self start)
  have zero (index : Nat) (_before : index < prepared.count) (row : Fin 2) :
      Matrix.Multiplication.matrixVector (segment.connectionCoefficients prepared.count index) initial row = 0 := by
    unfold connectionCoefficients
    rewrite [direction]
    exact Connection.alongMatrix_zero_vector _ _ _
  exact prepared.value_eq.trans
    (Euler.trace_eq_of_action_zero (segment.connectionCoefficients prepared.count)
      (fun _ => 1 / (prepared.count : Rational)) initial prepared.count zero)

/-- Actual whole-axis clearances derive finite initial-value stability between two retained independent executions.

Both original initial vectors and endpoint caches remain separate.
The coefficient ceiling and coarse interval count pay growth internally;
the actual original traces have zero local defects.
-/
theorem difference_le (positive : 0 < refinement) {otherInitial : Vec Canonical 2}
    (other : safe.ConnectionPreparation refinement otherInitial) :
    Norm.vector (zipWith (fun first last => first - last) prepared.value other.value) ≤
      Algebra.Recurrence.Affine.iterate (fun _ => 2) (fun _ => 0) 1
        (Euler.intervalCount 2 safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative) *
      Norm.vector (zipWith (fun first last => first - last) initial otherInitial) := by
  let coarse := Euler.intervalCount 2 safe.connectionCoefficientCeiling
    safe.connectionCoefficientCeiling_nonnegative
  have bound := Euler.trace_difference_blocks_le (segment.connectionCoefficients (coarse * refinement))
    initial otherInitial safe.connectionCoefficientCeiling safe.connectionCoefficientCeiling_nonnegative
    refinement positive (fun index before => safe.connectionCoefficients_le (coarse * refinement)
      (Nat.mul_pos (Euler.intervalCount_positive 2 _ _) positive) index before)
  have same := congrArg₂ (fun first last : Vec Canonical 2 =>
    Norm.vector (zipWith (fun left right => left - right) first last) ≤
      Algebra.Recurrence.Affine.iterate (fun _ => 2) (fun _ => 0) 1 coarse *
        Norm.vector (zipWith (fun left right => left - right) initial otherInitial))
    prepared.trace_eq other.trace_eq
  exact Eq.mpr same bound

/-- Compute the original finite growth factor from the retained coarse count without another interval selection. -/
@[expose] def amplification : Rational :=
  Algebra.Recurrence.Affine.iterate (fun _ => 2) (fun _ => 0) 1 prepared.coarse

/-- The cached coarse-count amplification is nonnegative. -/
theorem amplification_nonnegative : 0 ≤ prepared.amplification :=
  Algebra.Recurrence.Affine.iterate_nonnegative _ _ _ _ (by decide +kernel)
    (fun _ _ => by decide +kernel) (fun _ _ => by decide +kernel)

/-- Two retained axis endpoints satisfy initial-value stability with the first cache's actual growth factor. -/
theorem difference_le_amplification (positive : 0 < refinement) {otherInitial : Vec Canonical 2}
    (other : safe.ConnectionPreparation refinement otherInitial) :
    Norm.vector (zipWith (fun first last => first - last) prepared.value other.value) ≤
      prepared.amplification * Norm.vector (zipWith (fun first last => first - last) initial otherInitial) := by
  have bound := prepared.difference_le positive other
  have same := congrArg (fun count : Nat =>
    Norm.vector (zipWith (fun first last => first - last) prepared.value other.value) ≤
      Algebra.Recurrence.Affine.iterate (fun _ => 2) (fun _ => 0) 1 count *
        Norm.vector (zipWith (fun first last => first - last) initial otherInitial)) prepared.coarse_eq
  exact Eq.mpr same bound

end ConnectionPreparation

end Safe

end Purelib.Curves.Legendre.Paths.AxisSegment

end
