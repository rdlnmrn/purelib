module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.Preparation
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.RationalFunctions.Curve.Turning.Expression.Clock
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Comparison
import Purelib.Integration.Program.Gaussian.Admission.Tagged
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Sequence.Name
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Approximation.Matrix.Operational.Named
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.Map
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Shared tagged clock for the retained Euclidean winding word -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Prepared.UncutAngular

open Purelib.Approximation.Matrix.Operational

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Data.Rat.List.Maximum
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Gaussian.RationalEmbedding.Log (real)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {checked : Prepared strip cuts depth} {metric : Field} {density : RationalFunction 2}
variable {frame : UncutFrame checked metric density}

/-- The original chronology of the eight framed sides and corners. -/
private def positions : List (Fin 8) := List.ofFn id

/-- Read the real coefficient of one original framed side or corner. -/
private def coefficient (frame : UncutFrame checked metric density) (item : Sum Index Index) (time : Rational) :
    Rational :=
  ((frame.frame.get item).direction.turningCoefficient 1 time).re

/-- Read all eight original framed coefficients at the supplied clock's retained tags. -/
public def taggedReading (_saved : UncutAngular frame 1) (clock : QuarterPeriod.Quadrature) : Rational :=
  (positions.map fun index => Cell.taggedReading clock.cells (coefficient frame (Frame.occurrence index))).sum

/-- The chronological tagged word reads the same side and corner contributions as separate finite sums. -/
public theorem taggedReading_eq (saved : UncutAngular frame 1) (clock : QuarterPeriod.Quadrature) :
    saved.taggedReading clock =
      (List.ofFn fun side : Index => Cell.taggedReading clock.cells
        (fun time => ((frame.frame.get (.inl side)).direction.turningCoefficient 1 time).re)).sum +
      (List.ofFn fun side : Index => Cell.taggedReading clock.cells
        (fun time => ((frame.frame.get (.inr side)).direction.turningCoefficient 1 time).re)).sum := by
  let term (item : Sum Index Index) := Cell.taggedReading clock.cells (coefficient frame item)
  change term (.inl 0) + (term (.inr 0) + (term (.inl 1) + (term (.inr 1) +
    (term (.inl 2) + (term (.inr 2) + (term (.inl 3) + (term (.inr 3) + 0))))))) =
      (term (.inl 0) + (term (.inl 1) + (term (.inl 2) + (term (.inl 3) + 0)))) +
        (term (.inr 0) + (term (.inr 1) + (term (.inr 2) + (term (.inr 3) + 0))))
  ring1

/-- Read the actual complete framed geometric fold at the supplied stage. -/
public def wholeSample (saved : UncutAngular frame 1) (stage : Nat) : Rational :=
  (saved.angular.actual.whole.geometric.sample stage).re

/-- Convert the real part of the exact original Gaussian fold to its ordered scalar sample sum. -/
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

/-- Read the actual chronological fold by the original indexed program samples. -/
private theorem observedFold_real {Position : Type} (programs : Position → RefinementProgram)
    (observations : ∀ index, (programs index).Observation) (positions : List Position)
    (whole : Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) positions) (stage : Nat) :
    (whole.geometric.sample stage).re =
      (positions.map fun index => ((programs index).model stage).integralSample.re).sum := by
  rw [RefinementProgram.observedFold_geometric programs observations positions whole, geometricSum_real]
  exact congrArg List.sum (Map.map_map (fun program : RefinementProgram => (program.model stage).integralSample.re)
    programs positions)

/-- The true geometric word sample reads the genuine retained program at each original position. -/
private theorem wholeSample_eq (saved : UncutAngular frame 1) (stage : Nat) :
    saved.wholeSample stage = (positions.map fun index =>
      ((saved.angular.actual.programs index).model stage).integralSample.re).sum :=
  let actual := saved.angular.actual
  observedFold_real actual.programs actual.observations positions actual.whole stage

/-- Bound each clock coefficient using its same original scanned framed preparation. -/
private def clockSlope (saved : UncutAngular frame 1) (index : Fin 8) :=
  ((frame.frame.get (Frame.occurrence index)).direction).euclideanTurningSlope
    (saved.angular.scans (Frame.occurrence index)) (saved.angular.actual.input.segments index).cover.defined

/-- The maximum paid variation scale of the original eight framed occurrences. -/
private def slope (saved : UncutAngular frame 1) : Rational :=
  nonnegativeMaximum (positions.map fun index => (saved.clockSlope index).val)

/-- The maximum paid approximation scale of the original eight winding programmes. -/
private def modelScale (saved : UncutAngular frame 1) : Rational :=
  nonnegativeMaximum (positions.map fun index => (saved.angular.actual.programs index).errorScale)

/-- Choose a single later stage paying the same requested error on all original winding programmes. -/
public def angularStage (saved : UncutAngular frame 1) (radius : Rational) : Nat :=
  firstQuarterBelow saved.modelScale 0 ((radius / 32) ^ 2)

/-- Choose a single clock depth paying the same requested error on all eight original coefficients. -/
public def angularClockDepth (saved : UncutAngular frame 1) (radius : Rational) : Nat :=
  firstQuarterBelow (saved.slope ^ 2) 0 ((radius / 32) ^ 2)

/-- The chosen stage and tagged clock pay the error of the original eight-term winding reading.

The comparison uses the same retained scanned sources that calibrate the
actual winding. The model samples and the tag readings retain their
independent indices and preserve the original chronology.
-/
public theorem wholeSample_sub_taggedReading_le (saved : UncutAngular frame 1) (radius : Rational)
    (positive : 0 < radius) (clock : QuarterPeriod.Quadrature) (stage : Nat)
    (later : saved.angularStage radius ≤ stage) (finer : saved.angularClockDepth radius ≤ clock.depth) :
    Fraction.abs (saved.wholeSample stage - saved.taggedReading clock) ≤ radius := by
  let localRadius := radius / 32
  have localPositive : 0 < localRadius := Field.div_pos_direct positive (by decide +kernel)
  have squaredPositive := Arithmetic.exact_rational_sq_pos localPositive.ne'
  have scaleNonnegative : 0 ≤ saved.modelScale := nonnegativeMaximum_nonneg _
  have modelPaid := (quarterRadius_antitone scaleNonnegative later).trans
    (firstQuarterBelow_accurate saved.modelScale scaleNonnegative 0 _ squaredPositive).le
  have clockSquare := (quarterRadius_antitone (Arithmetic.sq_nonneg_direct saved.slope) finer).trans
    (firstQuarterBelow_accurate (saved.slope ^ 2) (Arithmetic.sq_nonneg_direct _) 0 _ squaredPositive).le
  have widthNonnegative : 0 ≤ (1 / 2 : Rational) ^ clock.depth :=
    Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have clockPaid : saved.slope * (1 / 2 : Rational) ^ clock.depth ≤ localRadius := by
    apply Arithmetic.le_of_sq_le_sq_direct localPositive.le
    rw [quarterRadius_eq_mul_pow] at clockSquare
    have widthSquare : ((1 / 2 : Rational) ^ clock.depth) ^ 2 = (1 / 4 : Rational) ^ clock.depth := by
      rw [← pow_mul, Nat.mul_comm clock.depth 2, pow_mul]
      rfl
    rw [Fraction.Field.mul_pow_direct, widthSquare]
    exact clockSquare
  let sample (index : Fin 8) := ((saved.angular.actual.programs index).model stage).integralSample.re
  let tag (index : Fin 8) := Cell.taggedReading clock.cells (coefficient frame (Frame.occurrence index))
  have piece (index : Fin 8) (member : index ∈ positions) :
      Fraction.abs (sample index - tag index) ≤ 4 * localRadius := by
    let actual := saved.angular.actual
    let item := Frame.occurrence index
    let prepared := (frame.frame.get item).direction
    let scan := saved.angular.scans item
    let slope := saved.clockSlope index
    have ends := comparison_unit prepared scan
    have modelBound : (actual.programs index).errorScale ≤ saved.modelScale :=
      le_nonnegativeMaximum_of_mem (Map.mem_map_of_mem member)
    have slopeBound : slope.val ≤ saved.slope :=
      le_nonnegativeMaximum_of_mem (Map.mem_map_of_mem member)
    have admission := (actual.input.segments index).readback.admitted.congr
      (second := fun time => (⟨coefficient frame item time, 0⟩ : Canonical)) (fun _ _ _ => rfl)
    have bound := admission.dyadic_tagged_sample_re_sub_le stage QuarterPeriod.span ⟨rfl, rfl⟩ clock.depth
      localPositive.le slope.property.1 ((quarterRadius_scale_mono modelBound stage).trans modelPaid)
      (fun first last firstInside lastInside =>
        slope.property.2 first last ⟨ends.1.symm ▸ firstInside.1, ends.2.symm ▸ firstInside.2⟩
          ⟨ends.1.symm ▸ lastInside.1, ends.2.symm ▸ lastInside.2⟩)
    have clockBound := (Arithmetic.mul_le_mul_of_nonneg_right_direct slopeBound widthNonnegative).trans clockPaid
    change Fraction.abs ((sample index) - Cell.taggedReading clock.cells (coefficient frame item)) ≤ _
    rw [clock.cells_eq]
    exact bound.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl _) clockBound) (by decide +kernel)).trans_eq (by ring1))
  rw [saved.wholeSample_eq]
  change Fraction.abs ((positions.map sample).sum - (positions.map tag).sum) ≤ radius
  apply (Rat.sum_sub_le sample tag (fun _ => 4 * localRadius) positions piece).trans_eq
  calc
    _ = 32 * localRadius := by
      change 4 * localRadius + (4 * localRadius + (4 * localRadius + (4 * localRadius +
        (4 * localRadius + (4 * localRadius + (4 * localRadius + (4 * localRadius + 0))))))) = _
      ring1
    _ = _ := (Fraction.Field.mul_comm _ _).trans
      (Fraction.Field.div_mul_cancel_of_ne radius 32 (by decide +kernel))

/-- Select finite sample indices for the framed winding and the original rational Euclidean period.

The winding comparison composes the retained geometric word, the actual
canonical angular calibration, and the period's common dyadic quarter
quadrature. The two selected indices are independent of the side clock.
-/
public def windingSampleCutoffs (saved : UncutAngular frame 1) (radius : Rational) (positive : 0 < radius) :
    {indices : Nat × Nat // ∀ stage depth, indices.1 ≤ stage → indices.2 ≤ depth →
      Fraction.abs (saved.wholeSample stage - 4 * (QuarterPeriod.Quadrature.build depth).read 1) ≤ radius} := by
  let actual := saved.angular.actual
  let source := actual.whole.geometric
  let full := (GeometricApproximation.exact (real 4)).mul
    (QuarterPeriod.Quadrature.observation 1 saved.canonical.positive)
  have calibrated : Equivalence.NamedEquivalent saved.period.1.name (Named.geometricNamed full).name := by
    rw [actual.input.periodData.output]
    exact QuarterPeriod.source_unit_period_equivalent saved.canonical
  have corresponding : Equivalence.NamedEquivalent source.toApproximation.toNamed full.toApproximation.toNamed :=
    actual.whole.relation.symm.trans (saved.angular.full.trans calibrated)
  let equivalent := Equivalence.Equivalent.trans (Equivalence.Equivalent.toNamed_sampling source.toApproximation).symm
    (Equivalence.Equivalent.trans corresponding (Equivalence.Equivalent.toNamed_sampling full.toApproximation))
  let paid := equivalent.compare 0 0 (radius ^ 2) (Arithmetic.exact_rational_sq_pos positive.ne')
  refine ⟨(paid.leftIndex, paid.rightIndex), ?_⟩
  intro stage depth later finer
  have close := (paid.close later finer).le
  rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample] at close
  have coordinate : ((source.sample stage).re - (full.sample depth).re) ^ 2 ≤
      Purelib.Data.Gaussian.Norm.Basic.normSq (source.sample stage - full.sample depth) := by
    let delta := (source.sample stage).re - (full.sample depth).re
    let imaginary := (source.sample stage).im - (full.sample depth).im
    change delta ^ 2 ≤ delta ^ 2 + imaginary ^ 2
    exact (show delta ^ 2 = delta ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))
  have fullRead : (full.sample depth).re = 4 * (QuarterPeriod.Quadrature.build depth).read 1 := by
    change (((GeometricApproximation.exact (real 4)).mul
      (QuarterPeriod.Quadrature.observation 1 saved.canonical.positive)).sample depth).re = _
    rw [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      QuarterPeriod.Quadrature.observation_sample]
    change 4 * (QuarterPeriod.Quadrature.build depth).read 1 - (0 : Rational) * 0 = _
    ring1
  have bounded := coordinate.trans close
  rw [fullRead] at bounded
  change Fraction.abs ((source.sample stage).re - 4 * (QuarterPeriod.Quadrature.build depth).read 1) ≤ _
  apply Arithmetic.le_of_sq_le_sq_direct positive.le
  rwa [abs_sq_direct]

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Prepared.UncutAngular
