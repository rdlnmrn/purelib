module

import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation.Spatial
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialInput
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Spatial comparison of the actual retained implicit curvature samples

The original radial rectangle pays the parameter movement. The two saved
crossings supply the original clock depths, and the same derivative bank,
auxiliary tags and weighted denominator floor pay the signed difference.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.Sample

open Purelib.Data.Fin (divNat)
open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Transversal (WeightedInput WeightedVariation)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature}
  {firstExtra lastExtra : Nat} {firstRow firstColumn lastRow lastColumn : Cell}

/-- The original retained period input includes the actual radial scale and sampled clock. -/
public def periodInput (sample : Sample seed jet quarter firstExtra firstRow firstColumn)
    (auxiliary : Rational) : WeightedInput :=
  sample.crossing.weightedPeriodInput jet sample.cell_eq sample.parameter.x auxiliary

/-- Read the same cached crossing and radial weight from the period input. -/
public theorem periodInput_eq (sample : Sample seed jet quarter firstExtra firstRow firstColumn)
    (auxiliary : Rational) :
    sample.periodInput auxiliary =
      sample.crossing.weightedPeriodInput jet sample.cell_eq sample.parameter.x auxiliary := (rfl)

/-- The radially weighted input reads the original saved signed period source. -/
public theorem periodInput_value_eq (sample : Sample seed jet quarter firstExtra firstRow firstColumn)
    (auxiliary : Rational) : (sample.periodInput auxiliary).value = sample.parameter.x * sample.period auxiliary := by
  rw [periodInput, sample.crossing.weightedPeriodInput_value, sample.period_eq]

/-- The original sampled transversal has nonzero gradient pairing and nonzero frame determinant. -/
public theorem periodInput_regular (sample : Sample seed jet quarter firstExtra firstRow firstColumn)
    (auxiliary : Rational) :
    let value := sample.periodInput auxiliary
    value.gradient.dot value.transversal ≠ 0 ∧
      Vector3.determinant value.first value.second value.transversal ≠ 0 := by
  let sampleLeaf := input.partition.leaves.get (divNat sample.lift.cell)
  have same := congrArg (fun cell => input.partition.leaves.get (divNat cell)) sample.cell_eq
  let ranges : DerivativeRanges equation sampleLeaf := Eq.mp (congrArg (DerivativeRanges equation) same.symm) first
  let sufficient := Nat.le_add_right sample.lift.interiorDepth firstExtra
  have regular := sample.crossing.gradient_dot_clockDirection_pos ranges sufficient
  have interior := sample.crossing.clock_interior sufficient
  rw [periodInput, sample.crossing.weightedPeriodInput_eq]
  constructor
  · rw [PolynomialJet.gradient_original] at regular ⊢
    exact regular.ne'
  · exact sample.lift.chartFrame_ne_zero _ interior.1 interior.2

/-- Every actual sampled cleared period denominator has a positive rational value. -/
public theorem periodInput_denominator_pos (sample : Sample seed jet quarter firstExtra firstRow firstColumn)
    (auxiliary : Rational) : 0 < (sample.periodInput auxiliary).denominator := by
  let original := sample.periodInput auxiliary
  have regular := sample.periodInput_regular auxiliary
  rw [WeightedInput.denominator_eq]
  exact Transversal.periodDenominator_pos original.gradient original.transversal original.first original.second
    original.time regular.1 regular.2

/-- The retained spatial sample lies inside the original quotient input radius at every unit auxiliary time. -/
public theorem periodInput_within (sample : Sample seed jet quarter firstExtra firstRow firstColumn)
    {auxiliary : Rational} (inside : QuarterPeriod.span.Contains auxiliary) :
    (sample.periodInput auxiliary).Within (weightedInputRadiusSq jet) := by
  rcases sample with ⟨point, _, lift, chart, cell, crossing, _, _, _, _⟩
  rcases chart with ⟨inScale, inChord, rfl⟩
  exact weightedInput_within (firstWeights := radialConvexWeights point inScale inChord)
    jet crossing point.x auxiliary inScale inside

/-- Changing the auxiliary time keeps exactly the same radial weight, jet and chart directions. -/
public theorem periodInput_auxiliaryGap (sample : Sample seed jet quarter firstExtra firstRow firstColumn)
    (early late : Rational) :
    (sample.periodInput early).Gap (sample.periodInput late) ((early - late) ^ 2) := by
  rw [sample.periodInput_eq early, sample.periodInput_eq late, sample.crossing.weightedPeriodInput_eq,
    sample.crossing.weightedPeriodInput_eq]
  have zeroGap (value : Rational) : (value - value) ^ 2 ≤ (early - late) ^ 2 := by
    rw [sub_self, zero_pow (by decide +kernel : (2 : Nat) ≠ 0)]
    exact Arithmetic.sq_nonneg_direct _
  refine ⟨zeroGap sample.parameter.x, Basic.le_refl _, ?_⟩
  · intro group axis
    apply zeroGap

/-- The geometric rate pays the same two original samples in the same original rectangle.

Only actual denominators at the retained auxiliary tag are charged. A
fixed floor valid across the paired tags yields a rate independent of
the spatial depth, with the original two clock depths paying the
remaining root observations.
-/
public theorem weightedPeriodGapSq_le
    (initial : Sample seed jet quarter firstExtra firstRow firstColumn)
    (last : Sample seed jet quarter lastExtra lastRow lastColumn)
    {floor : Rational} (variation : WeightedVariation (weightedInputRadiusSq jet) floor)
    (spatialDepth : Nat) (earlyDeep : spatialDepth ≤ initial.lift.interiorDepth + firstExtra)
    (lateDeep : spatialDepth ≤ last.lift.interiorDepth + lastExtra)
    (scale chord : Bounds) (scaleUnit : scale.Refines QuarterPeriod.span) (chordUnit : chord.Refines QuarterPeriod.span)
    (firstScale : scale.Contains initial.parameter.x) (lastScale : scale.Contains last.parameter.x)
    (firstChord : chord.Contains initial.parameter.y) (lastChord : chord.Contains last.parameter.y)
    (scalePaid : scale.width ≤ (1 / 2 : Rational) ^ spatialDepth)
    (gridPaid : radialRectangleBudget scale chord ≤ 5 * (1 / 2 : Rational) ^ spatialDepth)
    (auxiliary : Rational) (auxiliaryUnit : QuarterPeriod.span.Contains auxiliary)
    (firstFloor : floor ≤ (initial.periodInput auxiliary).denominator ^ 2)
    (lastFloor : floor ≤ (last.periodInput auxiliary).denominator ^ 2) :
    (initial.parameter.x * initial.period auxiliary - last.parameter.x * last.period auxiliary) ^ 2 ≤
      (variation.rate * weightedInputRateSq jet) * ((1 / 2 : Rational) ^ spatialDepth) ^ 2 := by
  let step := (1 / 2 : Rational) ^ spatialDepth
  let distance := weightedInputRateSq jet * step ^ 2
  have nonnegative : 0 ≤ distance :=
    Arithmetic.mul_nonneg_direct (weightedInputRateSq_nonneg jet) (Arithmetic.sq_nonneg_direct _)
  rw [← initial.periodInput_value_eq, ← last.periodInput_value_eq]
  have comparison (firstWithin : (initial.periodInput auxiliary).Within (weightedInputRadiusSq jet))
      (lastWithin : (last.periodInput auxiliary).Within (weightedInputRadiusSq jet))
      (gap : (initial.periodInput auxiliary).Gap (last.periodInput auxiliary) distance) :=
    variation.paid _ _ distance nonnegative firstWithin lastWithin gap
      (initial.periodInput_regular auxiliary).1 (last.periodInput_regular auxiliary).1
      (initial.periodInput_regular auxiliary).2 (last.periodInput_regular auxiliary).2 firstFloor lastFloor
  refine (comparison (initial.periodInput_within auxiliaryUnit) (last.periodInput_within auxiliaryUnit) ?_).trans_eq
    (mul_assoc variation.rate (weightedInputRateSq jet) (step ^ 2)).symm
  · rcases initial with ⟨left, _, liftLeft, chartLeft, cellLeft, crossingLeft, _, _, _, _⟩
    rcases last with ⟨right, _, liftRight, chartRight, cellRight, crossingRight, _, _, _, _⟩
    rcases chartLeft with ⟨leftScale, leftChord, rfl⟩
    rcases chartRight with ⟨rightScale, rightChord, rfl⟩
    have paid := (radialRectangle_pay left right scale chord scaleUnit chordUnit
      firstScale firstChord lastScale lastChord).trans gridPaid
    have radial := (scale.abs_sub_le_width firstScale lastScale).trans scalePaid
    exact weightedInput_gap (firstWeights := radialConvexWeights left leftScale leftChord)
      (lastWeights := radialConvexWeights right rightScale rightChord)
      jet crossingLeft crossingRight spatialDepth earlyDeep lateDeep paid
      left.x right.x auxiliary radial

/-- One plus a nonnegative squared rate has a square at least that rate. -/
public theorem rate_le_squared (rate : Rational) (nonnegative : 0 ≤ rate) : rate ≤ (1 + rate) ^ 2 := by
  have extra : 0 ≤ 1 + rate + rate ^ 2 := by
    have positive : (0 : Rational) ≤ 1 := by decide +kernel
    have sum := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct positive nonnegative)
      (Arithmetic.sq_nonneg_direct rate)
    rwa [zero_add, zero_add] at sum
  have paid := Arithmetic.add_le_add_direct (Basic.le_refl rate) extra
  rw [add_zero] at paid
  exact paid.trans_eq (by ring1)

/-- The exact weighted quarter fold is the radial Jacobian times the cached signed quarter reading. -/
public theorem weightedQuarter_eq (sample : Sample seed jet quarter firstExtra firstRow firstColumn) :
    (quarter.cells.map (fun cell => cell.signedLength * (sample.parameter.x * sample.period cell.start))).sum =
      sample.parameter.x * sample.quarterRead := by
  rw [sample.quarterRead_eq]
  calc
    _ = (quarter.cells.map (fun cell => (cell.signedLength * sample.period cell.start) * sample.parameter.x)).sum :=
      sum_congr _ _ quarter.cells (fun _ _ => by ring1)
    _ = Cell.taggedReading quarter.cells sample.period * sample.parameter.x :=
      sum_mul_right _ _ _
    _ = _ := mul_comm _ _

/-- A common denominator floor at the retained quarter tags pays the actual signed weighted quarter difference. -/
public theorem weightedQuarterGap_le
    (initial : Sample seed jet quarter firstExtra firstRow firstColumn)
    (last : Sample seed jet quarter lastExtra lastRow lastColumn)
    {floor : Rational} (variation : WeightedVariation (weightedInputRadiusSq jet) floor)
    (spatialDepth : Nat) (earlyDeep : spatialDepth ≤ initial.lift.interiorDepth + firstExtra)
    (lateDeep : spatialDepth ≤ last.lift.interiorDepth + lastExtra)
    (scale chord : Bounds) (scaleUnit : scale.Refines QuarterPeriod.span) (chordUnit : chord.Refines QuarterPeriod.span)
    (firstScale : scale.Contains initial.parameter.x) (lastScale : scale.Contains last.parameter.x)
    (firstChord : chord.Contains initial.parameter.y) (lastChord : chord.Contains last.parameter.y)
    (scalePaid : scale.width ≤ (1 / 2 : Rational) ^ spatialDepth)
    (gridPaid : radialRectangleBudget scale chord ≤ 5 * (1 / 2 : Rational) ^ spatialDepth)
    (firstFloor : ∀ cell ∈ quarter.cells, floor ≤ (initial.periodInput cell.start).denominator ^ 2)
    (lastFloor : ∀ cell ∈ quarter.cells, floor ≤ (last.periodInput cell.start).denominator ^ 2) :
    Fraction.abs (initial.parameter.x * initial.quarterRead - last.parameter.x * last.quarterRead) ≤
      (1 + variation.rate * weightedInputRateSq jet) * (1 / 2 : Rational) ^ spatialDepth := by
  let rate := variation.rate * weightedInputRateSq jet
  let step := (1 / 2 : Rational) ^ spatialDepth
  let budget := (1 + rate) * step
  have rateNonnegative : 0 ≤ rate :=
    Arithmetic.mul_nonneg_direct variation.rate_nonnegative (weightedInputRateSq_nonneg jet)
  have stepNonnegative : 0 ≤ step := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have budgetNonnegative : 0 ≤ budget := Arithmetic.mul_nonneg_direct
    ((zero_add (0 : Rational)).symm.trans_le
      (Arithmetic.add_le_add_direct (by decide +kernel : (0 : Rational) ≤ 1) rateNonnegative)) stepNonnegative
  have pointwise (cell : Cell) (member : cell ∈ quarter.cells) :
      Fraction.abs (initial.parameter.x * initial.period cell.start - last.parameter.x * last.period cell.start) ≤
        budget := by
    have sq := weightedPeriodGapSq_le initial last variation spatialDepth earlyDeep lateDeep scale chord
      scaleUnit chordUnit firstScale lastScale firstChord lastChord scalePaid gridPaid
      cell.start (quarter.contained member).1 (firstFloor cell member) (lastFloor cell member)
    apply Arithmetic.nonnegative_le_of_sq_le_sq budgetNonnegative
    unfold budget
    rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct]
    exact sq.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct (rate_le_squared rate rateNonnegative)
      (Arithmetic.sq_nonneg_direct _))
  have folded := quarter.chain.weightedReading_sub_le quarter.ordered
    (fun cell => initial.parameter.x * initial.period cell.start)
    (fun cell => last.parameter.x * last.period cell.start) pointwise
  rw [initial.weightedQuarter_eq, last.weightedQuarter_eq] at folded
  exact folded.trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.Sample
