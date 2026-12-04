module

public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Partition.Interval.Reading
public import Purelib.Integration.Partition.Interval.Dyadic
public import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Integration.Polynomial.Gaussian.Cell.Bounds
import Purelib.Integration.Polynomial.Gaussian.Cell.Constant
import Purelib.Integration.Polynomial.Gaussian.Cell.Restriction
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Compare admitted unit programs with actual clock tags -/

namespace Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian

/-- Two nonnegative rational operands have nonnegative sum. -/
private theorem sum_nonnegative {first last : Rational} (firstPaid : 0 ≤ first) (lastPaid : 0 ≤ last) :
    0 ≤ first + last :=
  (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct firstPaid lastPaid)

/-- A restricted original model reads one clock cell within the weighted left-tag error.

The original polynomial is restricted to the actual clock endpoints.
Its admitted residual and the source variation on that same interval
pay a comparison with the constant carrying the original left tag.
-/
private theorem restricted_real_tag_error_le (model : CellModel) (coefficient : Rational → Rational)
    {modelRadius tagRadius : Rational} (modelNonnegative : 0 ≤ modelRadius) (tagNonnegative : 0 ≤ tagRadius)
    (modelPaid : ∀ time, 0 ≤ time → time ≤ 1 →
      Norm.Basic.normSq (model.displacement * Evaluation.eval model.polynomial ⟨time, 0⟩ -
        (⟨coefficient time, 0⟩ : Canonical)) ≤ modelRadius ^ 2)
    (cell : Cell) (inside : cell.Within 0 1)
    (tagPaid : ∀ time, cell.start ≤ time → time ≤ cell.finish →
      Fraction.abs (coefficient time - coefficient cell.start) ≤ tagRadius) :
    Fraction.abs ((model.restrictParameter cell.start cell.finish).integralSample.re -
      cell.signedLength * coefficient cell.start) ≤ cell.signedLength * (2 * (modelRadius + tagRadius)) := by
  let width := cell.signedLength
  let tagged : Canonical := ⟨coefficient cell.start, 0⟩
  let widthVector : Canonical := ⟨width, 0⟩
  let original := model.restrictParameter cell.start cell.finish
  let reference := CellModel.exact 0 widthVector (Ascending.Gaussian.Basic.constant tagged)
  let allowance := 2 * (modelRadius ^ 2 + tagRadius ^ 2)
  let radius := width * (2 * (modelRadius + tagRadius))
  have widthNonnegative : 0 ≤ width := Arithmetic.sub_nonneg_direct inside.2.1
  have radiusNonnegative : 0 ≤ radius :=
    Arithmetic.mul_nonneg_direct widthNonnegative
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (sum_nonnegative modelNonnegative tagNonnegative))
  have clock (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      cell.start ≤ cell.start + width * time ∧ cell.start + width * time ≤ cell.finish := by
    constructor
    · exact (show cell.start = cell.start + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _)
          (Arithmetic.mul_nonneg_direct widthNonnegative lower))
    · exact (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct upper widthNonnegative)).trans_eq (by
          unfold width Cell.signedLength
          ring1)
  have refDisplacement : reference.displacement = widthVector := by
    change widthVector - 0 = widthVector
    exact Data.Gaussian.Basic.sub_zero _
  have refPolynomial : reference.polynomial = Ascending.Gaussian.Basic.constant tagged := rfl
  have refRead : reference.integralSample.re = width * coefficient cell.start := by
    rw [reference.integralSample_constant tagged refPolynomial, refDisplacement]
    change width * coefficient cell.start - (0 : Rational) * 0 = _
    ring1
  have squared : Norm.Basic.normSq (original.integralSample - reference.integralSample) ≤
      2 * (allowance * width ^ 2) := by
    have paid := original.integralSample_signed_normSq_le reference 1 (by decide +kernel)
      (allowance * width ^ 2) (by
        intro time lower upper
        rw [Data.Gaussian.Basic.one_mul, refDisplacement, refPolynomial, Evaluation.eval_constant]
        change Norm.Basic.normSq
          ((model.restrictParameterWith cell.start cell.finish _ rfl).displacement *
            Evaluation.eval (model.restrictParameterWith cell.start cell.finish _ rfl).polynomial ⟨time, 0⟩ -
              widthVector * tagged) ≤ _
        rw [CellModel.restrictParameterWith_coefficient]
        let position := cell.start + width * time
        let weighted := model.displacement * Evaluation.eval model.polynomial ⟨position, 0⟩
        have same : weighted * widthVector - widthVector * tagged = (weighted - tagged) * widthVector := by ring1
        change Norm.Basic.normSq (weighted * widthVector - widthVector * tagged) ≤ _
        rw [same, Norm.Basic.normSq_mul]
        have widthSquare : Norm.Basic.normSq widthVector = width ^ 2 := by
          change width ^ 2 + 0 ^ 2 = _
          ring1
        rw [widthSquare]
        have subClock := clock time lower upper
        let middle : Canonical := ⟨coefficient position, 0⟩
        have firstBound := modelPaid position (inside.1.trans subClock.1) (subClock.2.trans inside.2.2)
        have lastBound : Norm.Basic.normSq (middle - tagged) ≤ tagRadius ^ 2 := by
          change (coefficient position - coefficient cell.start) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _
          rw [show (coefficient position - coefficient cell.start) ^ 2 + (0 - 0 : Rational) ^ 2 =
            (coefficient position - coefficient cell.start) ^ 2 by ring1]
          have realBound := tagPaid position subClock.1 subClock.2
          have square := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) realBound 2
          rwa [Bounds.Abs.abs_sq_direct] at square
        have uniform := (Norm.Bounds.normSq_sub_le_via weighted middle tagged).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstBound lastBound)
            (by decide +kernel))
        exact Arithmetic.mul_le_mul_of_nonneg_right_direct uniform (Arithmetic.sq_nonneg_direct _))
    rwa [Data.Gaussian.Basic.one_mul] at paid
  have sumSquares : modelRadius ^ 2 + tagRadius ^ 2 ≤ (modelRadius + tagRadius) ^ 2 := by
    apply Arithmetic.le_of_sub_nonneg_direct
    rw [show (modelRadius + tagRadius) ^ 2 - (modelRadius ^ 2 + tagRadius ^ 2) =
      2 * modelRadius * tagRadius by ring1]
    exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) modelNonnegative)
      tagNonnegative
  have normBound : Norm.Basic.normSq (original.integralSample - reference.integralSample) ≤ radius ^ 2 :=
    squared.trans (calc
      _ = (width * 2) ^ 2 * (modelRadius ^ 2 + tagRadius ^ 2) := by unfold allowance; ring1
      _ ≤ (width * 2) ^ 2 * (modelRadius + tagRadius) ^ 2 :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct sumSquares (Arithmetic.sq_nonneg_direct _)
      _ = _ := by unfold radius; ring1)
  have realSquare : (original.integralSample.re - reference.integralSample.re) ^ 2 ≤
      Norm.Basic.normSq (original.integralSample - reference.integralSample) := by
    change _ ≤ (original.integralSample.re - reference.integralSample.re) ^ 2 +
      (original.integralSample.im - reference.integralSample.im) ^ 2
    apply (show (original.integralSample.re - reference.integralSample.re) ^ 2 =
      (original.integralSample.re - reference.integralSample.re) ^ 2 + 0 by ring1).trans_le
    exact Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) (Arithmetic.sq_nonneg_direct _)
  have paid := realSquare.trans normBound
  rw [refRead] at paid
  apply Arithmetic.le_of_sq_le_sq_direct radiusNonnegative
  rwa [Bounds.Abs.abs_sq_direct]

/-- Compare one original admitted program stage with its left-tag reading on the same clock.

The program and interval chain retain their actual samples. The original
model's primitive telescopes through the supplied clock endpoints.
The model radius pays the retained stage allowance, and the tag radius
pays the original coefficient variation within each clock cell.
-/
public theorem tagged_sample_re_sub_le {source : RefinementProgram} {coefficient : Rational → Rational}
    (admitted : source.Admits (fun time => (⟨coefficient time, 0⟩ : Canonical))) (stage : Nat)
    {cells : List Cell} (chain : Cell.Chain 0 1 cells) (inside : ∀ cell ∈ cells, cell.Within 0 1)
    {modelRadius tagRadius : Rational} (modelNonnegative : 0 ≤ modelRadius) (tagNonnegative : 0 ≤ tagRadius)
    (modelPaid : quarterRadius source.errorScale stage ≤ modelRadius ^ 2)
    (tagPaid : ∀ cell ∈ cells, ∀ time, cell.start ≤ time → time ≤ cell.finish →
      Fraction.abs (coefficient time - coefficient cell.start) ≤ tagRadius) :
    Fraction.abs ((source.model stage).integralSample.re - Cell.taggedReading cells coefficient) ≤
      2 * (modelRadius + tagRadius) := by
  obtain ⟨original, singleton, paid⟩ := admitted stage
  have allowance := source.modelAllowance_le stage
  change (PathModel.mk (source.model stage).cells).aggregateAllowance ≤ _ at allowance
  rw [singleton, PathModel.singleton_aggregateAllowance] at allowance
  let primitive (time : Rational) := (original.restrictParameter 0 time).integralSample.re
  have cellPaid (cell : Cell) (present : cell ∈ cells) :
      Fraction.abs (primitive cell.finish - primitive cell.start - cell.signedLength * coefficient cell.start) ≤
        cell.signedLength * (2 * (modelRadius + tagRadius)) := by
    have restricted := restricted_real_tag_error_le original coefficient modelNonnegative tagNonnegative
      (fun time lower upper => (paid time lower upper).trans (allowance.trans modelPaid))
      cell (inside cell present) (tagPaid cell present)
    have concat := congrArg Canonical.re (original.restrictParameter_sample_concat 0 cell.start cell.finish)
    rw [Data.Gaussian.Basic.add_re] at concat
    change primitive cell.finish = primitive cell.start +
      (original.restrictParameter cell.start cell.finish).integralSample.re at concat
    have changePrimitive : primitive cell.finish - primitive cell.start =
        (original.restrictParameter cell.start cell.finish).integralSample.re := by
      rw [concat]
      ring1
    rwa [changePrimitive]
  have telescope := chain.taggedReading_sub_endpoint_le primitive coefficient cellPaid
  have start : primitive 0 = 0 := by
    unfold primitive
    rw [original.restrictParameter_sample_self]
    rfl
  have finish : primitive 1 = (source.model stage).integralSample.re := by
    have retained : (source.model stage).integralSample = original.integralSample := by
      change (PathModel.mk (source.model stage).cells).integralSample = _
      rw [singleton, PathModel.singleton_integralSample]
    unfold primitive
    rw [original.restrictParameter_integralSample, retained]
    rfl
  rw [start, finish,
    show (source.model stage).integralSample.re - 0 = (source.model stage).integralSample.re by ring1,
    show (1 - 0 : Rational) = 1 by decide +kernel, Fraction.Field.one_mul] at telescope
  exact telescope

/-- A coefficient slope pays the actual dyadic clock words at any supplied depth.

A single external depth can be shared by multiple original side programs.
The model stage and its allowance remain independent of clock refinement.
-/
public theorem dyadic_tagged_sample_re_sub_le {source : RefinementProgram} {coefficient : Rational → Rational}
    (admitted : source.Admits (fun time => (⟨coefficient time, 0⟩ : Canonical))) (stage : Nat)
    (span : Interval.Bounds) (unit : span.lower = 0 ∧ span.upper = 1) (depth : Nat)
    {modelRadius slope : Rational} (modelNonnegative : 0 ≤ modelRadius) (slopeNonnegative : 0 ≤ slope)
    (modelPaid : quarterRadius source.errorScale stage ≤ modelRadius ^ 2)
    (variation : ∀ first last, span.Contains first → span.Contains last →
      Fraction.abs (coefficient first - coefficient last) ≤ slope * Fraction.abs (first - last)) :
    Fraction.abs ((source.model stage).integralSample.re - Cell.taggedReading (Cell.dyadic span depth) coefficient) ≤
      2 * (modelRadius + slope * (1 / 2 : Rational) ^ depth) := by
  have chain := Cell.dyadic_chain span depth
  rw [unit.1, unit.2] at chain
  have within (cell : Cell) (belongs : cell ∈ Cell.dyadic span depth) : cell.Within 0 1 := by
    have ends := Cell.dyadic_contained span depth belongs
    have first := ends.1.1
    have last := ends.2.2
    rw [unit.1] at first
    rw [unit.2] at last
    exact ⟨first, Cell.dyadic_ordered span depth cell belongs, last⟩
  have stepNonnegative : 0 ≤ (1 / 2 : Rational) ^ depth := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  apply tagged_sample_re_sub_le admitted stage chain within modelNonnegative
    (Arithmetic.mul_nonneg_direct slopeNonnegative stepNonnegative) modelPaid
  intro cell belongs time lower upper
  have ends := Cell.dyadic_contained span depth belongs
  have timeInside : span.Contains time := ⟨ends.1.1.trans lower, upper.trans ends.2.2⟩
  have distance : Fraction.abs (time - cell.start) ≤ cell.signedLength := by
    rw [Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct lower)]
    exact Arithmetic.sub_le_sub_right_direct upper cell.start
  have width : cell.signedLength = (1 / 2 : Rational) ^ depth := by
    rw [Cell.dyadic_signedLength span depth belongs]
    have spanWidth : span.width = 1 := by
      unfold Interval.Bounds.width
      rw [unit.1, unit.2]
      decide +kernel
    rw [spanWidth, Fraction.Field.one_mul]
  rw [width] at distance
  exact (variation time cell.start timeInside ends.1).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct distance slopeNonnegative)

end Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.Admits
