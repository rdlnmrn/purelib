module

public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Polynomial.Geometry.Grid.AxisWalks
public import Purelib.Integration.Partition.Interval.Bisection
public import Purelib.Integration.Partition.Affine
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Integration.Polynomial.Gaussian.Cell.Restriction
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Affine restriction reassembly of admitted original programs

The original source polynomial is restricted on its actual parameter
subcells. True coefficient chains and the original admissions pay each
finite sample discrepancy. Binary cuts and original finite increasing walks
then reassemble the supplied programs; no output or period balance is a
premise.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program
open Purelib.Polynomial.Geometry.Grid
open Purelib.Integration
open Purelib.Integration.Partition.Affine (sourceParameter sourceParameter_bounds)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (ofFn_succ)

section AffineProgram

variable {source : RefinementProgram} {coefficient : Rational → Canonical}

/-- The actual restricted cell keeps its original allowance, weighted by the squared width. -/
private theorem restriction_allowance (cell : CellModel) (interval : Partition.Interval) :
    (cell.restrictParameter interval.start interval.finish).weightedAllowance =
      cell.weightedAllowance * (interval.finish - interval.start) ^ 2 := by
  change Canonical.normSq (cell.restrictParameterWith interval.start interval.finish _ rfl).displacement *
    cell.localAllowance = Canonical.normSq cell.displacement * cell.localAllowance * _
  rewrite [CellModel.restrictParameterWith_displacement, Canonical.normSq_mul]
  let width : Canonical := ⟨interval.finish - interval.start, 0⟩
  have scalar : Norm.Basic.normSq width = (interval.finish - interval.start) ^ 2 := by
    change (interval.finish - interval.start) ^ 2 + 0 ^ 2 = _
    ring1
  have exactWidth := (Norm.Basic.normSq_eq_canonical width).symm.trans scalar
  rewrite [exactWidth]
  generalize Canonical.normSq cell.displacement = displacementSq
  ring1

/-- Pointwise admitted errors are transported by the exact signed source width. -/
private theorem restriction_error (admitted : source.Admits coefficient)
    (interval : Partition.Interval) (valid : interval.Valid) (stage : Nat) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let cell := admitted.cellOfModel stage (source.model stage) rfl
    let child := cell.restrictParameter interval.start interval.finish
    Norm.Basic.normSq (child.displacement * Evaluation.eval child.polynomial ⟨time, 0⟩ -
      coefficient (sourceParameter interval time) * (⟨interval.finish - interval.start, 0⟩ : Canonical)) ≤
      child.weightedAllowance := by
  intro cell child
  let clock := sourceParameter interval time
  let width : Canonical := ⟨interval.finish - interval.start, 0⟩
  let value := cell.displacement * Evaluation.eval cell.polynomial ⟨clock, 0⟩
  have readback : child.displacement * Evaluation.eval child.polynomial ⟨time, 0⟩ = value * width :=
    CellModel.restrictParameterWith_coefficient cell interval.start interval.finish _ rfl time
  have scaled : value * width - coefficient clock * width = (value - coefficient clock) * width := by ring1
  have norm : Norm.Basic.normSq width = (interval.finish - interval.start) ^ 2 := by
    change (interval.finish - interval.start) ^ 2 + 0 ^ 2 = _
    ring1
  have inside := sourceParameter_bounds valid lower upper
  have original := admitted.cellOfModel_paid stage (source.model stage) rfl clock inside.1 inside.2
  change Norm.Basic.normSq (child.displacement * Evaluation.eval child.polynomial ⟨time, 0⟩ -
    coefficient clock * width) ≤ child.weightedAllowance
  rewrite [readback, scaled, Norm.Basic.normSq_mul, norm, restriction_allowance]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct original (Arithmetic.sq_nonneg_direct _)

/-- Build the admitted program of an actual affine subinterval from the original stage cells.

Each stage restricts the exact retained polynomial, including its original
local allowance. The supplied interval lies inside the original unit
clock. The same weighted displacement controls the restricted coefficient,
and the certified geometric scale bounds its later sample differences.
-/
def restrictParameter (admitted : source.Admits coefficient)
    (interval : Partition.Interval) (valid : interval.Valid) :
    {program : RefinementProgram // program.Admits (fun time =>
      coefficient (sourceParameter interval time) * (⟨interval.finish - interval.start, 0⟩ : Canonical))} := by
  let original := fun stage => admitted.cellOfModel stage (source.model stage) rfl
  let child := fun stage => (original stage).restrictParameter interval.start interval.finish
  let physical := fun time => coefficient (sourceParameter interval time) *
    (⟨interval.finish - interval.start, 0⟩ : Canonical)
  let coefficientOf := fun (cell : CellModel) (time : Rational) =>
    cell.displacement * Evaluation.eval cell.polynomial ⟨time, 0⟩
  have width : 0 ≤ interval.finish - interval.start := Arithmetic.sub_nonneg_direct valid.2.1.le
  have upperWidth : interval.finish - interval.start ≤ 1 :=
    (Arithmetic.sub_le_sub_direct valid.2.2 valid.1).trans_eq (by decide)
  have widthSq : (interval.finish - interval.start) ^ 2 ≤ 1 :=
    (Arithmetic.pow_le_pow_direct width upperWidth 2).trans_eq (by decide)
  have allowance (stage : Nat) : (child stage).weightedAllowance ≤ quarterRadius source.errorScale stage := by
    have originalAllowance := source.modelAllowance_le stage
    change (PathModel.mk (source.model stage).cells).aggregateAllowance ≤ _ at originalAllowance
    rewrite [admitted.cellOfModel_original stage (source.model stage) rfl,
      PathModel.singleton_aggregateAllowance] at originalAllowance
    change ((original stage).restrictParameter interval.start interval.finish).weightedAllowance ≤ _
    rewrite [restriction_allowance]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct widthSq (original stage).weightedAllowance_nonneg).trans
      ((Fraction.Field.mul_one_direct _).trans_le originalAllowance)
  have paid (stage : Nat) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      Norm.Basic.normSq (coefficientOf (child stage) time - physical time) ≤ (child stage).weightedAllowance :=
    restriction_error admitted interval valid stage time lower upper
  let scale := 8 * source.errorScale
  have scale_nonneg : 0 ≤ scale := Arithmetic.mul_nonneg_direct (by decide) source.errorScale_nonneg
  have moved {earlier later : Nat} (order : earlier ≤ later) :
      Norm.Basic.normSq ((child later).integralSample - (child earlier).integralSample) ≤
        quarterRadius scale earlier := by
    have together := CellModel.integralSample_signed_normSq_le (child later) (child earlier) 1 (by decide)
      (4 * quarterRadius source.errorScale earlier) (by
        intro time lower upper
        rewrite [Gaussian.Basic.one_mul]
        have first := ((paid later time lower upper).trans (allowance later)).trans
          (quarterRadius_antitone source.errorScale_nonneg order)
        have last := (Norm.Bounds.normSq_sub_symm (physical time) (coefficientOf (child earlier) time)).trans_le
          ((paid earlier time lower upper).trans (allowance earlier))
        exact (Norm.Bounds.normSq_sub_le_via _ (physical time) _).trans
          ((Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Arithmetic.add_le_add_direct first last) (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1)))
    rewrite [Gaussian.Basic.one_mul] at together
    exact together.trans_eq (by
      change 2 * (4 * quarterRadius source.errorScale earlier) = quarterRadius (8 * source.errorScale) earlier
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
      generalize (1 / 4 : Rational) ^ earlier = power
      ring1)
  let firstSample := (child 0).integralSample
  let center := 2 * (scale + Norm.Basic.normSq firstSample)
  have center_nonneg : 0 ≤ center := Arithmetic.mul_nonneg_direct (by decide)
    ((show (0 : Rational) = 0 + 0 from by decide).trans_le
      (Arithmetic.add_le_add_direct scale_nonneg (Norm.Basic.normSq_nonneg _)))
  have payment (stage : Nat) : Norm.Basic.normSq (child stage).integralSample ≤ center := by
    let value := (child stage).integralSample
    have move := (moved (Nat.zero_le stage)).trans (quarterRadius_le_scale scale_nonneg 0)
    have sum := Norm.Bounds.normSq_add_le_two (value - firstSample) firstSample
    have originalValue : (value - firstSample) + firstSample = value := by ring1
    rewrite [originalValue] at sum
    exact sum.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct move (Fraction.Order.Basic.le_refl _)) (by decide : (0 : Rational) ≤ 2))
  have scale_le : source.errorScale ≤ scale :=
    (Fraction.Field.one_mul source.errorScale).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 8) source.errorScale_nonneg)
  let program : RefinementProgram := {
    model := fun stage => ⟨[child stage]⟩
    errorScale := scale
    errorScale_nonneg := scale_nonneg
    modelAllowance_le := fun stage =>
      (PathModel.singleton_aggregateAllowance (child stage)).trans_le
        ((allowance stage).trans (quarterRadius_scale_mono scale_le stage))
    later_close := by
      intro earlier later order
      rewrite [← Norm.Basic.normSq_eq_canonical, PathModel.singleton_integralSample, PathModel.singleton_integralSample]
      exact moved order
    centerBound := center
    centerBound_nonneg := center_nonneg
    sample_bounded := by
      intro stage
      rewrite [← Norm.Basic.normSq_eq_canonical, PathModel.singleton_integralSample]
      exact payment stage }
  exact ⟨program, fun stage => ⟨child stage, rfl, paid stage⟩⟩

end AffineProgram

/-- The actual singleton's original weighted allowance is paid at the same retained program stage. -/
private theorem singleton_allowance (program : RefinementProgram) (stage : Nat) (cell : CellModel)
    (same : (program.model stage).cells = [cell]) :
    cell.weightedAllowance ≤ quarterRadius program.errorScale stage := by
  have paid := program.modelAllowance_le stage
  change (PathModel.mk (program.model stage).cells).aggregateAllowance ≤ _ at paid
  rewrite [same, PathModel.singleton_aggregateAllowance] at paid
  exact paid

/-- The original singleton sample reads its actual retained cell. -/
private theorem singleton_sample (program : RefinementProgram) (stage : Nat) (cell : CellModel)
    (same : (program.model stage).cells = [cell]) :
    (program.model stage).integralSample = cell.integralSample := by
  change (PathModel.mk (program.model stage).cells).integralSample = _
  rewrite [same]
  exact PathModel.singleton_integralSample cell

/-- Actual affine source restriction and true admitted tangent coefficients pay their original sample discrepancy. -/
private theorem interval_sample_le {source target : RefinementProgram} {first second : Rational → Canonical}
    (targetAdmitted : target.Admits second)
    (initial terminal : Rational)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ initial + (terminal - initial) * time ∧ initial + (terminal - initial) * time ≤ 1)
    (width : (terminal - initial) ^ 2 ≤ 1)
    (chain : ∀ time, 0 ≤ time → time ≤ 1 →
      second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical))
    (stage : Nat) (sourceCell : CellModel) (sourceOriginal : (source.model stage).cells = [sourceCell])
    (sourcePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩ - first time) ≤
        sourceCell.weightedAllowance) :
    Norm.Basic.normSq ((sourceCell.restrictParameter initial terminal).integralSample -
      (target.model stage).integralSample) ≤
        4 * (quarterRadius source.errorScale stage + quarterRadius target.errorScale stage) := by
  obtain ⟨targetCell, targetOriginal, targetPaid⟩ := targetAdmitted stage
  have estimate := CellModel.integralSample_signed_normSq_le
    (sourceCell.restrictParameter initial terminal) targetCell 1 (by decide)
    (2 * (quarterRadius source.errorScale stage + quarterRadius target.errorScale stage)) (by
      intro time lower upper
      rewrite [Gaussian.Basic.one_mul]
      change Norm.Basic.normSq
        ((sourceCell.restrictParameterWith initial terminal _ rfl).displacement *
          Evaluation.eval (sourceCell.restrictParameterWith initial terminal _ rfl).polynomial ⟨time, 0⟩ -
            targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨time, 0⟩) ≤ _
      rewrite [CellModel.restrictParameterWith_coefficient]
      have mapped := inside time lower upper
      have sourceBound := (sourcePaid _ mapped.1 mapped.2).trans
        (singleton_allowance source stage sourceCell sourceOriginal)
      have scaled : Norm.Basic.normSq
          ((sourceCell.displacement * Evaluation.eval sourceCell.polynomial
              ⟨initial + (terminal - initial) * time, 0⟩ - first (initial + (terminal - initial) * time)) *
                (⟨terminal - initial, 0⟩ : Canonical)) ≤ quarterRadius source.errorScale stage := by
        rewrite [Norm.Basic.normSq_mul]
        have scalar : Norm.Basic.normSq (⟨terminal - initial, 0⟩ : Canonical) = (terminal - initial) ^ 2 := by
          change (terminal - initial) ^ 2 + 0 ^ 2 = _
          ring1
        rewrite [scalar]
        exact (Arithmetic.mul_le_mul_direct sourceBound width (Arithmetic.sq_nonneg_direct _)
          ((Norm.Basic.normSq_nonneg _).trans sourceBound)).trans_eq
            (Fraction.Field.mul_one_direct _)
      have sourceError :
          (sourceCell.displacement * Evaluation.eval sourceCell.polynomial
              ⟨initial + (terminal - initial) * time, 0⟩) * (⟨terminal - initial, 0⟩ : Canonical) - second time =
          (sourceCell.displacement * Evaluation.eval sourceCell.polynomial
              ⟨initial + (terminal - initial) * time, 0⟩ - first (initial + (terminal - initial) * time)) *
            (⟨terminal - initial, 0⟩ : Canonical) := by
        rewrite [chain time lower upper]
        ring1
      have lastBound := (Norm.Bounds.normSq_sub_symm (second time)
        (targetCell.displacement * Evaluation.eval targetCell.polynomial ⟨time, 0⟩)).trans_le
          ((targetPaid time lower upper).trans (singleton_allowance target stage targetCell targetOriginal))
      exact (Norm.Bounds.normSq_sub_le_via _ (second time) _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct (sourceError.symm ▸ scaled) lastBound) (by decide : (0 : Rational) ≤ 2)))
  rewrite [Gaussian.Basic.one_mul, ← singleton_sample target stage targetCell targetOriginal] at estimate
  exact estimate.trans_eq (by ring1)

variable {source left right : RefinementProgram} {first second third : Rational → Canonical}

/-- A genuine unit-interval cut pays the same source sample against the two independently admitted partial programs.

The source cell is restricted by its actual polynomial operation. Its exact
finite primitive telescopes at the retained cut, including either endpoint.
Both partial programs retain their own cells, weighted allowances and stages.
-/
theorem cut_sample_le (sourceAdmitted : source.Admits first)
    (leftAdmitted : left.Admits second) (rightAdmitted : right.Admits third)
    (cut : Rational) (lower : 0 ≤ cut) (upper : cut ≤ 1)
    (leftChain : ∀ time, 0 ≤ time → time ≤ 1 →
      second time = first (cut * time) * (⟨cut, 0⟩ : Canonical))
    (rightChain : ∀ time, 0 ≤ time → time ≤ 1 →
      third time = first (cut + (1 - cut) * time) * (⟨1 - cut, 0⟩ : Canonical)) (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample -
      ((left.model stage).integralSample + (right.model stage).integralSample)) ≤
        quarterRadius (8 * (2 * source.errorScale + left.errorScale + right.errorScale)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  have firstInside (time : Rational) (lo : 0 ≤ time) (hi : time ≤ 1) :
      0 ≤ 0 + (cut - 0) * time ∧ 0 + (cut - 0) * time ≤ 1 := by
    have nonnegative := Arithmetic.mul_nonneg_direct lower lo
    have bounded := Arithmetic.mul_le_mul_direct upper hi lo (by decide : (0 : Rational) ≤ 1)
    constructor
    · exact (show 0 + (cut - 0) * time = cut * time by ring1).symm ▸ nonnegative
    · exact (show 0 + (cut - 0) * time = cut * time by ring1).symm ▸
        (bounded.trans_eq (by decide : (1 : Rational) * 1 = 1))
  have complement : 0 ≤ 1 - cut := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - cut ≤ 1 := by
    have h := Arithmetic.sub_le_sub_left_direct lower 1
    exact h.trans_eq (by ring1)
  have lastInside (time : Rational) (lo : 0 ≤ time) (hi : time ≤ 1) :
      0 ≤ cut + (1 - cut) * time ∧ cut + (1 - cut) * time ≤ 1 := by
    constructor
    · exact (show (0 : Rational) = 0 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct lower (Arithmetic.mul_nonneg_direct complement lo))
    · have product := Arithmetic.mul_le_mul_of_nonneg_left_direct hi complement
      have sum := Arithmetic.add_le_add_direct (Basic.le_refl cut) product
      exact sum.trans_eq (by ring1)
  have square (value : Rational) (lo : 0 ≤ value) (hi : value ≤ 1) : value ^ 2 ≤ 1 := by
    have h := Arithmetic.mul_le_mul_direct hi hi lo (by decide : (0 : Rational) ≤ 1)
    exact (show value ^ 2 = value * value by ring1).trans_le (h.trans_eq (by decide))
  have firstEstimate := interval_sample_le leftAdmitted 0 cut firstInside
    (by rewrite [show cut - 0 = cut by ring1]; exact square cut lower upper)
    (by intro time lo hi; rewrite [show cut - 0 = cut by ring1, Fraction.Field.zero_add];
        exact leftChain time lo hi) stage sourceCell sourceOriginal sourcePaid
  have lastEstimate := interval_sample_le rightAdmitted cut 1 lastInside
    (square (1 - cut) complement complementUpper) rightChain stage sourceCell sourceOriginal sourcePaid
  rewrite [singleton_sample source stage sourceCell sourceOriginal,
    ← CellModel.restrictParameter_sample_split sourceCell cut]
  have identity :
      (sourceCell.restrictParameter 0 cut).integralSample + (sourceCell.restrictParameter cut 1).integralSample -
        ((left.model stage).integralSample + (right.model stage).integralSample) =
      ((sourceCell.restrictParameter 0 cut).integralSample - (left.model stage).integralSample) +
        ((sourceCell.restrictParameter cut 1).integralSample - (right.model stage).integralSample) := by ring1
  rewrite [identity]
  exact (Norm.Bounds.normSq_add_le_two _ _).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct firstEstimate lastEstimate) (by decide : (0 : Rational) ≤ 2)).trans_eq (by
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
          quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        ring1))

/-- True affine coefficient chains derive operational addition of the same three original admitted outputs. -/
def cut_output_equivalent (sourceAdmitted : source.Admits first)
    (leftAdmitted : left.Admits second) (rightAdmitted : right.Admits third)
    (cut : Rational) (lower : 0 ≤ cut) (upper : cut ≤ 1)
    (leftChain : ∀ time, 0 ≤ time → time ≤ 1 →
      second time = first (cut * time) * (⟨cut, 0⟩ : Canonical))
    (rightChain : ∀ time, 0 ≤ time → time ≤ 1 →
      third time = first (cut + (1 - cut) * time) * (⟨1 - cut, 0⟩ : Canonical)) :
    Equivalence.NamedEquivalent source.output.name (CoherentNamed.add left.output right.output).name :=
  (Comparison.output_equivalent_geometric source).trans
    ((Comparison.geometricNamed_equivalent_of_samples_close source.geometric (left.geometric.add right.geometric)
      (8 * (2 * source.errorScale + left.errorScale + right.errorScale))
      (Arithmetic.mul_nonneg_direct (by decide)
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct
            (Arithmetic.mul_nonneg_direct (by decide) source.errorScale_nonneg) left.errorScale_nonneg)
          right.errorScale_nonneg))
      (cut_sample_le sourceAdmitted leftAdmitted rightAdmitted cut lower upper leftChain rightChain)).trans
      (Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd left.output right.output
        left.geometric right.geometric (Comparison.output_equivalent_geometric left)
          (Comparison.output_equivalent_geometric right)).symm)

open scoped Purelib.Data.Nat

/-- Compute the actual finite geometric error scale of consecutive restrictions in their retained order. -/
@[expose] def restrictionScale (sourceScale : Rational) : List RefinementProgram → Rational
  | [] => 0
  | head :: tail => 2 * (4 * (sourceScale + head.errorScale) + restrictionScale sourceScale tail)

/-- A nonnegative original source scale makes every actual finite restriction scale nonnegative. -/
theorem restrictionScale_nonneg (sourceScale : Rational) (nonnegative : 0 ≤ sourceScale) :
    ∀ programs, 0 ≤ restrictionScale sourceScale programs
  | [] => Basic.le_refl _
  | head :: tail => Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct (by decide)
          (Arithmetic.add_le_add_direct nonnegative head.errorScale_nonneg))
        (restrictionScale_nonneg sourceScale nonnegative tail))

/-- Actual endpoints of an original unit-cell subinterval retain its genuine parameter and width bounds. -/
private theorem restriction_bounds (initial terminal : Rational) (ordered : initial ≤ terminal)
    (lower : 0 ≤ initial) (upper : terminal ≤ 1) :
    (∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ initial + (terminal - initial) * time ∧ initial + (terminal - initial) * time ≤ 1) ∧
      (terminal - initial) ^ 2 ≤ 1 := by
  have widthNonnegative := Arithmetic.sub_nonneg_direct ordered
  have widthUpper : terminal - initial ≤ 1 :=
    (Arithmetic.sub_le_sub_direct upper lower).trans_eq (by ring1)
  constructor
  · intro time lo hi
    constructor
    · exact (show (0 : Rational) = 0 + 0 by decide).trans_le
        (Arithmetic.add_le_add_direct lower (Arithmetic.mul_nonneg_direct widthNonnegative lo))
    · exact ((Arithmetic.add_le_add_direct (Basic.le_refl initial)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hi widthNonnegative)).trans_eq
          (by ring1 : initial + (terminal - initial) * 1 = terminal)).trans upper
  · exact (show (terminal - initial) ^ 2 = (terminal - initial) * (terminal - initial) by ring1).trans_le
      ((Arithmetic.mul_le_mul_direct widthUpper widthUpper widthNonnegative (by decide)).trans_eq (by decide))

/-- Original endpoint-chain restrictions telescope with each retained target's actual sample allowance. -/
private theorem chain_restriction_sample_le {source : RefinementProgram} {coefficient : Rational → Canonical}
    (stage : Nat) (sourceCell : CellModel) (sourceOriginal : (source.model stage).cells = [sourceCell])
    (sourcePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (sourceCell.displacement * Evaluation.eval sourceCell.polynomial ⟨time, 0⟩ - coefficient time) ≤
        sourceCell.weightedAllowance) :
    {start finish : Rational} → {intervals : List Partition.Interval} →
    (chain : Partition.Interval.Chain start finish intervals) →
    (bounds : ∀ interval ∈ intervals, interval.Within 0 1) →
    (programs : Fin intervals.length → RefinementProgram) →
    (∀ index, (programs index).Admits (fun time =>
      let interval := intervals[index.val]'index.isLt
      coefficient (interval.start + (interval.finish - interval.start) * time) *
        (⟨interval.finish - interval.start, 0⟩ : Canonical))) →
    Norm.Basic.normSq ((sourceCell.restrictParameter start finish).integralSample -
      (geometricSum (List.ofFn programs)).sample stage) ≤
        quarterRadius (restrictionScale source.errorScale (List.ofFn programs)) stage := by
  intro start finish intervals chain
  induction chain with
  | nil point =>
      intro _ programs _
      rewrite [List.ofFn_zero]
      change Norm.Basic.normSq ((sourceCell.restrictParameter point point).integralSample - 0) ≤
        quarterRadius 0 stage
      rewrite [CellModel.restrictParameter_sample_self, Gaussian.Basic.sub_zero, Norm.Basic.normSq_zero]
      exact quarterRadius_nonneg (by decide) stage
  | @cons initial middle terminal remaining chain induction =>
      intro bounds programs admitted
      let firstIndex : Fin (remaining.length + 1) := ⟨0, Nat.zero_lt_succ _⟩
      let laterPrograms := fun index : Fin remaining.length => programs index.succ
      have headBound := bounds ⟨initial, middle⟩ (Membership.mem_cons.mpr (.inl rfl))
      have domain := restriction_bounds initial middle headBound.2.1 headBound.1 headBound.2.2
      have head := interval_sample_le (admitted firstIndex) initial middle
        domain.1 domain.2 (fun _ _ _ => rfl) stage sourceCell sourceOriginal sourcePaid
      have later := induction
        (fun interval member => bounds interval (Membership.mem_cons.mpr (.inr member))) laterPrograms
        (fun index => admitted index.succ)
      rewrite [ofFn_succ]
      change Norm.Basic.normSq ((sourceCell.restrictParameter initial terminal).integralSample -
        (((programs firstIndex).model stage).integralSample + (geometricSum (List.ofFn laterPrograms)).sample stage)) ≤
          quarterRadius (2 * (4 * (source.errorScale + (programs firstIndex).errorScale) +
            restrictionScale source.errorScale (List.ofFn laterPrograms))) stage
      rewrite [CellModel.restrictParameter_sample_concat sourceCell initial middle]
      have total := (Norm.Bounds.normSq_add_le_two _ _).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct head later)
          (by decide : (0 : Rational) ≤ 2))
      have same :
          (sourceCell.restrictParameter initial middle).integralSample +
            (sourceCell.restrictParameter middle terminal).integralSample -
              (((programs firstIndex).model stage).integralSample +
                (geometricSum (List.ofFn laterPrograms)).sample stage) =
          ((sourceCell.restrictParameter initial middle).integralSample -
            ((programs firstIndex).model stage).integralSample) +
          ((sourceCell.restrictParameter middle terminal).integralSample -
            (geometricSum (List.ofFn laterPrograms)).sample stage) := by ring1
      rewrite [same]
      exact total.trans_eq (by
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
          quarterRadius_eq_mul_pow]
        ring1)

/-- Genuine whole-cell admissions reassemble a retained original endpoint chain.

Every interval remains the original occurrence, including collapsed ones.
The original finite polynomial primitive telescopes at the actual shared
endpoints; its error bound uses each independently retained target program's
own source allowance. No integral or output equality is assumed.
-/
theorem chain_sample_le {intervals : List Partition.Interval} (chain : Partition.Interval.Chain 0 1 intervals)
    (bounds : ∀ interval ∈ intervals, interval.Within 0 1)
    {source : RefinementProgram} {coefficient : Rational → Canonical}
    (sourceAdmitted : source.Admits coefficient) (programs : Fin intervals.length → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits (fun time =>
      let interval := intervals[index.val]'index.isLt
      coefficient (interval.start + (interval.finish - interval.start) * time) *
        (⟨interval.finish - interval.start, 0⟩ : Canonical))) (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample - (geometricSum (List.ofFn programs)).sample stage) ≤
      quarterRadius (restrictionScale source.errorScale (List.ofFn programs)) stage := by
  obtain ⟨sourceCell, sourceOriginal, sourcePaid⟩ := sourceAdmitted stage
  have actual := chain_restriction_sample_le stage sourceCell sourceOriginal sourcePaid chain bounds programs admitted
  rewrite [CellModel.restrictParameter_integralSample] at actual
  rewrite [singleton_sample source stage sourceCell sourceOriginal]
  exact actual

/-- Adopt the supplied original whole-source and restricted-word observations through their genuine endpoint chain.

The bounded occurrence map relates each actual interval to the original
ordered program/head inventory. All output and geometric observations stay
supplied caches. Actual whole-cell admissions and the finite polynomial
telescope derive operational equivalence, without a desired output relation.
-/
def chain_output_equivalent_ofObservations {Item : Type} {intervals : List Partition.Interval}
    (chain : Partition.Interval.Chain 0 1 intervals)
    (bounds : ∀ interval ∈ intervals, interval.Within 0 1)
    {source : RefinementProgram} {coefficient : Rational → Canonical}
    (sourceAdmitted : source.Admits coefficient) (programs : Item → RefinementProgram)
    (occurrences : Fin intervals.length → Item)
    (admitted : ∀ index, (programs (occurrences index)).Admits (fun time =>
      let interval := intervals[index.val]'index.isLt
      coefficient (interval.start + (interval.finish - interval.start) * time) *
        (⟨interval.finish - interval.start, 0⟩ : Canonical)))
    (items : List Item) (inventory : items = List.ofFn occurrences)
    (word : List RefinementProgram) (word_eq : word = items.map programs)
    (heads : Item → CoherentNamed) (heads_eq : ∀ item, heads item = (programs item).output)
    (first last : CoherentNamed) (first_eq : first = source.output) (last_eq : last = outputSum word)
    (before after : Geometric.GeometricApproximation) (before_eq : before = source.geometric)
    (after_eq : after = geometricSum word) : Equivalence.NamedEquivalent first.name last.name :=
  let scale := restrictionScale source.errorScale word
  let actualWord : word = List.ofFn (fun index => programs (occurrences index)) :=
    word_eq.trans ((congrArg (List.map programs) inventory).trans OfFn.Basic.map_ofFn)
  (Comparison.output_equivalent_geometric_ofObservations source first before first_eq before_eq).trans
    ((Comparison.geometricNamed_equivalent_of_samples_close before after scale
      (restrictionScale_nonneg source.errorScale source.errorScale_nonneg word) (by
        intro stage
        have actual := chain_sample_le chain bounds sourceAdmitted
          (fun index => programs (occurrences index)) admitted stage
        rewrite [← actualWord] at actual
        rewrite [before_eq, after_eq, RefinementProgram.geometric_sample]
        exact actual)).trans
      (outputSum_equivalent_geometricSum_ofObservations programs heads heads_eq items last after
        (last_eq.trans (congrArg outputSum word_eq))
        (after_eq.trans (congrArg geometricSum word_eq))).symm)

/-- The actual ordered intervals of an original increasing walk retain their original endpoint chain. -/
private theorem walk_chain {Alpha : Type} {key : Alpha → Rational} {intervals : List (ClearGrid.Interval key)} :
    {start finish : Rational} → (walk : AxisWalks.IncreasingWalk intervals start finish) →
    Partition.Interval.Chain start finish (walk.edges.map (fun interval => ⟨key interval.lower, key interval.upper⟩))
  | _, _, .nil point => .nil point
  | _, _, .cons _ _ tail => .cons (walk_chain tail)

/-- Genuine whole-cell admissions reassemble all actual consecutive original unit-cell restrictions.

The increasing walk supplies both original endpoints and each retained
interval occurrence. Its empty case telescopes to zero. Every target
program keeps its actual original model and allowance; no desired integral
or output equality is assumed.
-/
theorem walk_sample_le {Alpha : Type} {key : Alpha → Rational}
    {intervals : List (ClearGrid.Interval key)}
    (walk : AxisWalks.IncreasingWalk intervals 0 1)
    (bounds : ∀ interval ∈ intervals, 0 ≤ key interval.lower ∧ key interval.upper ≤ 1)
    {source : RefinementProgram} {coefficient : Rational → Canonical}
    (sourceAdmitted : source.Admits coefficient) (programs : Fin walk.edges.length → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits (fun time =>
      let interval := walk.edges[index.val]'index.isLt
      coefficient (key interval.lower + (key interval.upper - key interval.lower) * time) *
        (⟨key interval.upper - key interval.lower, 0⟩ : Canonical))) (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample - (geometricSum (List.ofFn programs)).sample stage) ≤
      quarterRadius (restrictionScale source.errorScale (List.ofFn programs)) stage := by
  let retained := walk.edges.map (fun interval => (⟨key interval.lower, key interval.upper⟩ : Partition.Interval))
  have count : retained.length = walk.edges.length := Map.length_map _ _
  have readback (index : Fin retained.length) :
      retained[index.val]'index.isLt =
        (⟨key (walk.edges[(Fin.cast count index).val]'(Fin.cast count index).isLt).lower,
          key (walk.edges[(Fin.cast count index).val]'(Fin.cast count index).isLt).upper⟩ : Partition.Interval) :=
    Map.getElem_map _ _ index.val (Fin.cast count index).isLt index.isLt
  have actual := chain_sample_le (walk_chain walk) (by
    intro interval member
    obtain ⟨original, originalMember, same⟩ := Map.mem_map.mp member
    cases same
    have inside := bounds original (walk.edge_mem original originalMember)
    exact ⟨inside.1, original.ordered.le, inside.2⟩) sourceAdmitted
      (fun index : Fin retained.length => programs (Fin.cast count index)) (by
        intro index
        have original := admitted (Fin.cast count index)
        change (programs (Fin.cast count index)).Admits (fun time =>
          coefficient ((retained[index.val]'index.isLt).start +
            ((retained[index.val]'index.isLt).finish - (retained[index.val]'index.isLt).start) * time) *
              (⟨(retained[index.val]'index.isLt).finish - (retained[index.val]'index.isLt).start, 0⟩ : Canonical))
        rewrite [readback index]
        exact original) stage
  have table := Purelib.Data.List.OfFn.Basic.ofFn_cast count programs
  rewrite [table] at actual
  exact actual

/-- Actual consecutive original admissions derive the whole output's operational ordered-bank reassembly.

The original walk's exhaustive edge list determines the affine cells and
ordered program occurrences. Both whole output/geometric observations and
every occurrence head remain supplied caches; the original walk derives
their endpoint chain before the shared finite comparison is applied.
-/
def walk_output_equivalent_ofObservations {Item Alpha : Type} {key : Alpha → Rational}
    {intervals : List (ClearGrid.Interval key)}
    (walk : AxisWalks.IncreasingWalk intervals 0 1)
    (bounds : ∀ interval ∈ intervals, 0 ≤ key interval.lower ∧ key interval.upper ≤ 1)
    {source : RefinementProgram} {coefficient : Rational → Canonical}
    (sourceAdmitted : source.Admits coefficient) (programs : Item → RefinementProgram)
    (occurrences : Fin walk.edges.length → Item)
    (admitted : ∀ index, (programs (occurrences index)).Admits (fun time =>
      let interval := walk.edges[index.val]'index.isLt
      coefficient (key interval.lower + (key interval.upper - key interval.lower) * time) *
        (⟨key interval.upper - key interval.lower, 0⟩ : Canonical)))
    (items : List Item) (inventory : items = List.ofFn occurrences)
    (word : List RefinementProgram) (word_eq : word = items.map programs)
    (heads : Item → CoherentNamed) (heads_eq : ∀ item, heads item = (programs item).output)
    (first last : CoherentNamed) (first_eq : first = source.output) (last_eq : last = outputSum word)
    (before after : Geometric.GeometricApproximation) (before_eq : before = source.geometric)
    (after_eq : after = geometricSum word) : Equivalence.NamedEquivalent first.name last.name :=
  let retained := walk.edges.map (fun interval => (⟨key interval.lower, key interval.upper⟩ : Partition.Interval))
  let count : retained.length = walk.edges.length := Map.length_map _ _
  chain_output_equivalent_ofObservations (walk_chain walk) (by
    intro interval member
    obtain ⟨original, originalMember, same⟩ := Map.mem_map.mp member
    cases same
    have inside := bounds original (walk.edge_mem original originalMember)
    exact ⟨inside.1, original.ordered.le, inside.2⟩) sourceAdmitted programs
      (fun index => occurrences (Fin.cast count index)) (by
        intro index
        have actual := admitted (Fin.cast count index)
        have cell := Map.getElem_map
          (fun interval => (⟨key interval.lower, key interval.upper⟩ : Partition.Interval))
          walk.edges index.val (Fin.cast count index).isLt index.isLt
        change (programs (occurrences (Fin.cast count index))).Admits (fun time =>
          coefficient ((retained[index.val]'index.isLt).start +
            ((retained[index.val]'index.isLt).finish - (retained[index.val]'index.isLt).start) * time) *
              (⟨(retained[index.val]'index.isLt).finish - (retained[index.val]'index.isLt).start, 0⟩ : Canonical))
        rewrite [cell]
        exact actual) items (inventory.trans (OfFn.Basic.ofFn_cast count occurrences).symm)
        word word_eq heads heads_eq first last first_eq last_eq before after before_eq after_eq

/-- Construct observations for the original increasing-walk output contract through the shared adopting comparison.

This entry retains its original factory-based signature. Callers with actual
head and whole observations use the adopting entry to preserve those caches;
both routes derive the comparison from the same original endpoint chain.
-/
def walk_output_equivalent {Alpha : Type} {key : Alpha → Rational}
    {intervals : List (ClearGrid.Interval key)}
    (walk : AxisWalks.IncreasingWalk intervals 0 1)
    (bounds : ∀ interval ∈ intervals, 0 ≤ key interval.lower ∧ key interval.upper ≤ 1)
    {source : RefinementProgram} {coefficient : Rational → Canonical}
    (sourceAdmitted : source.Admits coefficient) (programs : Fin walk.edges.length → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits (fun time =>
      let interval := walk.edges[index.val]'index.isLt
      coefficient (key interval.lower + (key interval.upper - key interval.lower) * time) *
        (⟨key interval.upper - key interval.lower, 0⟩ : Canonical)))
    (word : List RefinementProgram) (word_eq : word = List.ofFn programs) :
    Equivalence.NamedEquivalent source.output.name (outputSum word).name :=
  walk_output_equivalent_ofObservations walk bounds sourceAdmitted programs (fun index => index) admitted
    (List.ofFn (fun index => index)) rfl word (word_eq.trans OfFn.Basic.map_ofFn.symm)
    (fun index => (programs index).output) (fun _ => rfl) source.output (outputSum word) rfl rfl
    source.geometric (geometricSum word) rfl rfl

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits
