module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.RationalFunctions.Curve.Turning.Expression.Clock
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Comparison
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Integration.Program.Gaussian.Admission.Tagged
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Sequence.Name
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Gaussian.Cast
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-! # Tagged clock for a retained Euclidean turning word -/

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs.Preparation

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (geometricExact_equivalent_exact mul_agreesWith)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.List.Maximum
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Riemann.Periods

variable {count : Nat} {curves : Fin count → RationalCurve}
  {roots : ∀ index, Prepared (curves index) 0 1}
  {scans : ∀ index, Comparison (roots index).edge 1}
  {canonical : Source 1} {period : CoherentNamed × GeometricApproximation}

/-- The real part of the retained word's actual coherent geometric fold. -/
public def wholeSample (saved : Preparation roots scans canonical period) (stage : Nat) : Rational :=
  (saved.whole.geometric.sample stage).re

/-- The same ordered word read on a shared physical unit clock. -/
@[expose] public def taggedReading (_saved : Preparation roots scans canonical period)
    (clock : QuarterPeriod.Quadrature) : Rational :=
  (List.ofFn fun index => Cell.taggedReading clock.cells
    (fun time => ((roots index).turningCoefficient 1 time).re)).sum

/-- The real coordinate distributes over the finite ordered geometric sum. -/
private theorem geometricSum_real (stage : Nat) (word : List RefinementProgram) :
    ((RefinementProgram.geometricSum word).sample stage).re =
      (word.map fun program : RefinementProgram => (program.model stage).integralSample.re).sum := by
  rw [RefinementProgram.geometricSum_sample]
  induction word with
  | nil => rfl
  | cons head tail read =>
    change (head.model stage).integralSample.re +
      (tail.foldr (fun program : RefinementProgram => fun total =>
        (program.model stage).integralSample + total) 0).re =
        (head.model stage).integralSample.re + _
    exact congrArg ((head.model stage).integralSample.re + ·) read

/-- The whole sample retains the original model reading at each original position. -/
public theorem wholeSample_eq (saved : Preparation roots scans canonical period) (stage : Nat) :
    saved.wholeSample stage =
      (List.ofFn fun index => ((saved.programs index).model stage).integralSample.re).sum := by
  unfold wholeSample
  rw [RefinementProgram.observedFold_geometric saved.programs saved.observations
    (List.ofFn fun index : Fin count => index) saved.whole, geometricSum_real,
    Map.map_map, OfFn.Basic.map_ofFn]
  rfl

/-- Select independent stages for the sampled word and the tagged unit clock.

The model error and clock variation both come from the actual original
source and its retained scan. All later indices satisfy the same error
against the same ordered word, including an empty word.
-/
@[noinline] public def clockCutoffs (saved : Preparation roots scans canonical period) (radius : Rational)
    (positive : 0 < radius) :
    {indices : Nat × Nat // ∀ stage (clock : QuarterPeriod.Quadrature),
      indices.1 ≤ stage → indices.2 ≤ clock.depth →
        Fraction.abs (saved.wholeSample stage - saved.taggedReading clock) ≤ radius} := by
  let positions := List.ofFn fun index : Fin count => index
  let coefficient (index : Fin count) (time : Rational) := ((roots index).turningCoefficient 1 time).re
  let variation (index : Fin count) :=
    (roots index).euclideanTurningSlope (scans index) (saved.input.segments index).cover.defined
  let slope := nonnegativeMaximum (positions.map fun index => (variation index).val)
  let modelScale := nonnegativeMaximum (positions.map fun index => (saved.programs index).errorScale)
  let multiplier : Rational := 4 * ((count : Rational) + 1)
  let localRadius := radius / multiplier
  have countNonnegative : (0 : Rational) ≤ count := Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)
  have countUpper : (count : Rational) ≤ count + 1 := by
    exact (show (count : Rational) = (count : Rational) + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide +kernel))
  have multiplierPositive : 0 < multiplier :=
    Arithmetic.mul_pos_direct (by decide +kernel)
      (Arithmetic.add_pos_of_nonneg_of_pos_direct countNonnegative (by decide +kernel))
  have localPositive : 0 < localRadius := Field.div_pos_direct positive multiplierPositive
  have localSquared := Arithmetic.exact_rational_sq_pos localPositive.ne'
  have slopeSquared := Arithmetic.sq_nonneg_direct slope
  have modelNonnegative : 0 ≤ modelScale := nonnegativeMaximum_nonneg _
  let modelStage := firstQuarterBelow modelScale 0 (localRadius ^ 2)
  let clockDepth := firstQuarterBelow (slope ^ 2) 0 (localRadius ^ 2)
  refine ⟨(modelStage, clockDepth), ?_⟩
  intro stage clock later finer
  have modelPaid := (quarterRadius_antitone modelNonnegative later).trans
    (firstQuarterBelow_accurate modelScale modelNonnegative 0 _ localSquared).le
  have clockSquare := (quarterRadius_antitone slopeSquared finer).trans
    (firstQuarterBelow_accurate (slope ^ 2) slopeSquared 0 _ localSquared).le
  have stepNonnegative : 0 ≤ (1 / 2 : Rational) ^ clock.depth :=
    Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have clockPaid : slope * (1 / 2 : Rational) ^ clock.depth ≤ localRadius := by
    apply Arithmetic.le_of_sq_le_sq_direct localPositive.le
    rw [Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq, ← quarterRadius_eq_mul_pow]
    exact clockSquare
  let sample (index : Fin count) := ((saved.programs index).model stage).integralSample.re
  let tag (index : Fin count) := Cell.taggedReading clock.cells (coefficient index)
  have piece (index : Fin count) (member : index ∈ positions) :
      Fraction.abs (sample index - tag index) ≤ 4 * localRadius := by
    have programBound : (saved.programs index).errorScale ≤ modelScale :=
      le_nonnegativeMaximum_of_mem (Map.mem_map_of_mem member)
    have slopeBound : (variation index).val ≤ slope :=
      le_nonnegativeMaximum_of_mem (Map.mem_map_of_mem member)
    have start := (scans index).start_eq.trans (roots index).edge_start
    have finish := (scans index).stop_eq.trans (roots index).edge_stop
    have admission := (saved.input.segments index).readback.admitted.congr
      (second := fun time => (⟨coefficient index time, 0⟩ : Canonical)) (fun _ _ _ => rfl)
    have bound := admission.dyadic_tagged_sample_re_sub_le stage QuarterPeriod.span ⟨rfl, rfl⟩ clock.depth
      localPositive.le (variation index).property.1 ((quarterRadius_scale_mono programBound stage).trans modelPaid)
      (fun first last firstInside lastInside => (variation index).property.2 first last
        ⟨start.symm ▸ firstInside.1, finish.symm ▸ firstInside.2⟩
        ⟨start.symm ▸ lastInside.1, finish.symm ▸ lastInside.2⟩)
    have variationPaid := (Arithmetic.mul_le_mul_of_nonneg_right_direct slopeBound stepNonnegative).trans clockPaid
    change Fraction.abs (sample index - Cell.taggedReading clock.cells (coefficient index)) ≤ _
    rw [clock.cells_eq]
    exact bound.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl _) variationPaid) (by decide +kernel)).trans_eq (by ring1))
  rw [saved.wholeSample_eq]
  change Fraction.abs ((List.ofFn sample).sum - (List.ofFn tag).sum) ≤ radius
  have added := Rat.sum_sub_le sample tag (fun _ => 4 * localRadius) positions piece
  rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at added
  apply added.trans
  have total := Rat.sum_map_le_length_mul_of_bounded positions (fun _ => 4 * localRadius)
    (4 * localRadius) (fun _ _ => Basic.le_refl _)
  have length : positions.length = count := OfFn.Basic.length_ofFn
  refine total.trans ?_
  rw [length]
  refine (Arithmetic.mul_le_mul_of_nonneg_right_direct countUpper
    (Arithmetic.mul_nonneg_direct (by decide +kernel) localPositive.le)).trans_eq ?_
  calc
    _ = localRadius * multiplier := by dsimp only [multiplier]; ring1
    _ = radius := Fraction.Field.div_mul_cancel_of_ne radius multiplier multiplierPositive.ne'

/-- The real coordinate of the original Gaussian integer cast is the rational integer cast. -/
private theorem integer_real (value : Int) : ((value : Canonical)).re = (value : Rational) := by
  cases value with
  | ofNat amount =>
    change (((amount : Nat) : Int) : Canonical).re = (((amount : Nat) : Int) : Rational)
    rw [Int.cast_natCast, Int.cast_natCast, Purelib.Data.Gaussian.Cast.natCast_re]
  | negSucc amount =>
    rw [Purelib.Algebra.Ring.IntCast.cast_negSucc, Purelib.Algebra.Ring.IntCast.cast_negSucc,
      Purelib.Data.Gaussian.Basic.neg_re, Purelib.Data.Gaussian.Cast.natCast_re]

/-- A positive share of the tolerance for one period before signed scaling. -/
private def periodTolerance (turns : Int) (radius : Rational) : Rational :=
  radius / (2 * (Fraction.abs (turns : Rational) + 1))

/-- The signed scale plus one gives a nonzero divisor, including for zero turns. -/
private theorem periodMultiplier_pos (turns : Int) : 0 < 2 * (Fraction.abs (turns : Rational) + 1) :=
  Arithmetic.mul_pos_direct (by decide +kernel)
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.abs_nonneg_direct _) (by decide +kernel))

/-- A grid floor depending only on the common canonical period, signed charge and tolerance. -/
public def periodGridDepth (canonical : Source 1) (turns : Int) (radius : Rational) : Nat :=
  QuarterPeriod.unitPeriodComparisonDepth canonical (periodTolerance turns radius)

/-- Compare the actual word's samples with the signed multiple of the shared rational period grid.

The same selected word stage works for every sufficiently fine period grid.
The grid floor is independent of the framed curve programs and their
scans. The retained canonical stage connects these two comparisons.
-/
@[noinline] public def periodSampleCutoff (saved : Preparation roots scans canonical period) (turns : Int)
    (meaning : Equivalence.NamedEquivalent saved.whole.value.name
      (Coherent.Additive.Multiple.intMultiple turns period.1).name)
    (radius : Rational) (positive : 0 < radius) :
    {first : Nat // ∀ stage (grid : QuarterPeriod.Quadrature),
      first ≤ stage → periodGridDepth canonical turns radius ≤ grid.depth →
        Fraction.abs (saved.wholeSample stage - (turns : Rational) * (4 * grid.read 1)) ≤ radius} := by
  let source := saved.whole.geometric
  let scalar := GeometricApproximation.exact (turns : Canonical)
  let target := scalar.mul period.2
  have periodCompared := saved.input.periodData.compared
  have product := mul_agreesWith (CoherentNamed.Coherence.exact (turns : Canonical)) period.1
    scalar period.2 target (geometricExact_equivalent_exact _).symm periodCompared
    (GeometricApproximation.mul_sample scalar period.2)
  have compared : Equivalence.NamedEquivalent source.toApproximation.toNamed target.toApproximation.toNamed :=
    saved.whole.relation.symm.trans (meaning.trans
      ((Coherent.Additive.Multiple.intMultiple_mul period.1 turns).trans product))
  let equivalent := Equivalence.Equivalent.trans (Equivalence.Equivalent.toNamed_sampling source.toApproximation).symm
    (Equivalence.Equivalent.trans compared (Equivalence.Equivalent.toNamed_sampling target.toApproximation))
  let half := radius / 2
  have halfPositive : 0 < half := Field.div_pos_direct positive (by decide +kernel)
  let budget := equivalent.compare 0 0 (half ^ 2) (Arithmetic.exact_rational_sq_pos halfPositive.ne')
  let reference := max budget.rightIndex (periodGridDepth canonical turns radius)
  refine ⟨budget.leftIndex, ?_⟩
  intro stage grid later finer
  have close := (budget.close later (Data.Nat.Order.le_max_left budget.rightIndex
    (periodGridDepth canonical turns radius))).le
  rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample] at close
  have coordinate : ((source.sample stage).re - (target.sample reference).re) ^ 2 ≤
      Purelib.Data.Gaussian.Norm.Basic.normSq (source.sample stage - target.sample reference) := by
    let difference := (source.sample stage).re - (target.sample reference).re
    let imaginary := (source.sample stage).im - (target.sample reference).im
    change difference ^ 2 ≤ difference ^ 2 + imaginary ^ 2
    exact (show difference ^ 2 = difference ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))
  have direct : Fraction.abs ((source.sample stage).re - (target.sample reference).re) ≤ half := by
    apply Arithmetic.le_of_sq_le_sq_direct halfPositive.le
    rw [Bounds.Abs.abs_sq_direct]
    exact coordinate.trans close
  let canonicalSample := ((RefinementProgram.geometricSum canonical.word).sample reference).re
  have targetRead : (target.sample reference).re = (turns : Rational) * canonicalSample := by
    dsimp only [target, scalar, canonicalSample]
    rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample, saved.input.periodData.geometric,
      Purelib.Data.Gaussian.Basic.mul_re, integer_real, Purelib.Data.Gaussian.Cast.intCast_im]
    ring1
  have periodPositive : 0 < periodTolerance turns radius := Field.div_pos_direct positive (periodMultiplier_pos _)
  have periodPaid : Fraction.abs (canonicalSample - 4 * grid.read 1) ≤ periodTolerance turns radius :=
    QuarterPeriod.unit_period_sample_paid canonical grid reference periodPositive
      (Data.Nat.Order.le_max_right _ _) finer
  have scaled : Fraction.abs ((target.sample reference).re - (turns : Rational) * (4 * grid.read 1)) ≤ half := by
    rw [targetRead, show (turns : Rational) * canonicalSample - (turns : Rational) * (4 * grid.read 1) =
      (turns : Rational) * (canonicalSample - 4 * grid.read 1) by ring1, Bounds.Abs.abs_mul_direct]
    have enlarged : Fraction.abs (turns : Rational) ≤ Fraction.abs (turns : Rational) + 1 :=
      (show Fraction.abs (turns : Rational) = Fraction.abs (turns : Rational) + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide +kernel))
    have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct enlarged periodPositive.le
    refine (Arithmetic.mul_le_mul_of_nonneg_left_direct periodPaid (Arithmetic.abs_nonneg_direct _)).trans
      (upper.trans_eq ?_)
    apply Fraction.mul_left_cancel_of_nonzero (factor := 2) (by decide +kernel)
    calc
      _ = periodTolerance turns radius * (2 * (Fraction.abs (turns : Rational) + 1)) := by ring1
      _ = radius := Fraction.Field.div_mul_cancel_of_ne radius _ (periodMultiplier_pos turns).ne'
      _ = 2 * half := ((Fraction.Field.mul_comm _ _).trans
        (Fraction.Field.div_mul_cancel_of_ne radius 2 (by decide +kernel))).symm
  change Fraction.abs ((source.sample stage).re - (turns : Rational) * (4 * grid.read 1)) ≤ radius
  let measured := (source.sample stage).re
  let matched := (target.sample reference).re
  let expected := (turns : Rational) * (4 * grid.read 1)
  rw [show measured - expected = (measured - matched) + (matched - expected) by ring1]
  refine (Bounds.Abs.abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct direct scaled).trans_eq ?_)
  calc
    half + half = half * 2 := by ring1
    _ = radius := Fraction.Field.div_mul_cancel_of_ne radius 2 (by decide +kernel)

/-- Read the same calibrated word directly on its original tagged clock in signed period units. -/
@[noinline] public def taggedPeriodClockCutoff (saved : Preparation roots scans canonical period) (turns : Int)
    (meaning : Equivalence.NamedEquivalent saved.whole.value.name
      (Coherent.Additive.Multiple.intMultiple turns period.1).name)
    (radius : Rational) (positive : 0 < radius) :
    {depth : Nat // ∀ (grid clock : QuarterPeriod.Quadrature),
      periodGridDepth canonical turns (radius / 2) ≤ grid.depth → depth ≤ clock.depth →
        Fraction.abs (saved.taggedReading clock - (turns : Rational) * (4 * grid.read 1)) ≤ radius} := by
  let half := radius / 2
  have halfPositive : 0 < half := Field.div_pos_direct positive (by decide +kernel)
  let tagged := saved.clockCutoffs half halfPositive
  let calibrated := saved.periodSampleCutoff turns meaning half halfPositive
  let stage := max tagged.val.1 calibrated.val
  refine ⟨tagged.val.2, ?_⟩
  intro grid clock periodFiner clockFiner
  have clockPaid := tagged.property stage clock (Data.Nat.Order.le_max_left _ _) clockFiner
  have periodPaid := calibrated.property stage grid (Data.Nat.Order.le_max_right _ _) periodFiner
  let measured := saved.taggedReading clock
  let matched := saved.wholeSample stage
  let expected := (turns : Rational) * (4 * grid.read 1)
  have first : Fraction.abs (measured - matched) ≤ half :=
    (Bounds.Abs.abs_sub_comm_direct measured matched).trans_le clockPaid
  change Fraction.abs (measured - expected) ≤ radius
  rw [show measured - expected = (measured - matched) + (matched - expected) by ring1]
  refine (Bounds.Abs.abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct first periodPaid).trans_eq ?_)
  calc
    half + half = half * 2 := by ring1
    _ = radius := Fraction.Field.div_mul_cancel_of_ne radius 2 (by decide +kernel)

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs.Preparation
