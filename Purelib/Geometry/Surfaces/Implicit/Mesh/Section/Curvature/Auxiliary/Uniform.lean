module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Auxiliary
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialFloor
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Integration.Partition.Interval.Dyadic.Refinement
import Purelib.Tactic.Ring

/-! # Uniform auxiliary quadrature error for an original lifted face

Only the auxiliary input varies. The retained factored quotient gives
both the time secant and a magnitude bound for the same original signed
source. The same auxiliary schedule retains the original chart, and the
original cell weights have total mass one on both axes.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_left sumFin_mul_right sumFin_congr)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Transversal (WeightedVariation)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature}
  {extraDepth : Nat} {scale chord : Cell}

/-- The rational magnitude allowance from the original numerator and denominator budgets. -/
private def auxiliaryMagnitude
    (variation : WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor) : Rational :=
  1 + variation.numeratorSq / seed.uniformSpatialPeriodFloor

/-- The computed magnitude allowance is nonnegative on the original face. -/
private theorem auxiliaryMagnitude_nonnegative
    (variation : WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor) :
    0 ≤ auxiliaryMagnitude variation :=
  (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
    (Field.div_nonneg_direct variation.numeratorSq_nonnegative seed.uniformSpatialPeriodFloor_pos.le)).le

/-- The same normalized auxiliary rate is valid on every spatial grid of the original face. -/
public def uniformQuarterRate
    (variation : WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor) : Rational :=
  (1 + variation.rate) / 4 + auxiliaryMagnitude variation * QuarterPeriod.Quadrature.densityTimeSlope 1 1

namespace Sample

/-- The actual original weighted source varies with its original auxiliary input at the retained rate. -/
private theorem weightedPeriod_time_gap (sample : Sample seed jet quarter extraDepth scale chord)
    (refined : 0 < extraDepth)
    (variation : WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor)
    {early late : Rational} (earlyInside : QuarterPeriod.span.Contains early)
    (lateInside : QuarterPeriod.span.Contains late) :
    Fraction.abs (sample.parameter.x * sample.period early - sample.parameter.x * sample.period late) ≤
      (1 + variation.rate) * Fraction.abs (early - late) := by
  have earlyReg := sample.periodInput_regular early
  have lateReg := sample.periodInput_regular late
  have squared := variation.paid (sample.periodInput early) (sample.periodInput late) ((early - late) ^ 2)
    (Arithmetic.sq_nonneg_direct _) (sample.periodInput_within earlyInside) (sample.periodInput_within lateInside)
    (sample.periodInput_auxiliaryGap early late) earlyReg.1 lateReg.1 earlyReg.2 lateReg.2
    (sample.uniformSpatialPeriodFloor_le refined early) (sample.uniformSpatialPeriodFloor_le refined late)
  rw [sample.periodInput_value_eq early, sample.periodInput_value_eq late] at squared
  have nonnegative := (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel : (0 : Rational) < 1)
    variation.rate_nonnegative).le
  apply Arithmetic.nonnegative_le_of_sq_le_sq
    (Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.abs_nonneg_direct _))
  rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct, Bounds.Abs.abs_sq_direct]
  exact squared.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
    (rate_le_squared variation.rate variation.rate_nonnegative) (Arithmetic.sq_nonneg_direct _))

/-- The unchanged original weighted source lies within its cached numerator allowance. -/
private theorem weightedPeriod_abs_le (sample : Sample seed jet quarter extraDepth scale chord)
    (refined : 0 < extraDepth)
    (variation : WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor)
    {time : Rational} (inside : QuarterPeriod.span.Contains time) :
    Fraction.abs (sample.parameter.x * sample.period time) ≤ auxiliaryMagnitude variation := by
  have regular := sample.periodInput_regular time
  have squared := variation.valueSq_le (sample.periodInput time) (sample.periodInput_within inside) regular.1
    regular.2 (sample.uniformSpatialPeriodFloor_le refined time)
  rw [sample.periodInput_value_eq time] at squared
  apply Arithmetic.nonnegative_le_of_sq_le_sq (auxiliaryMagnitude_nonnegative variation)
  rw [Bounds.Abs.abs_sq_direct]
  exact squared.trans (rate_le_squared _ (Field.div_nonneg_direct variation.numeratorSq_nonnegative
    seed.uniformSpatialPeriodFloor_pos.le))

/-- The retained pair of quarter schedules pays the exact same radially weighted source. -/
private theorem weightedQuarter_gap (sample : Sample seed jet quarter extraDepth scale chord)
    (refined : 0 < extraDepth)
    (variation : WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor)
    (next : QuarterPeriod.Quadrature) :
    Fraction.abs (sample.parameter.x * sample.quarterRead -
      sample.parameter.x * (sample.withQuarter next).quarterRead) ≤
      (1 + variation.rate) * ((1 / 2 : Rational) ^ quarter.depth + (1 / 2 : Rational) ^ next.depth) := by
  let span : Cell := ⟨0, 1⟩
  let source := fun time => sample.parameter.x * sample.period time
  have inside (grid : QuarterPeriod.Quadrature) (cell : Cell) (member : cell ∈ grid.cells) :
      span.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ span.finish :=
    ⟨(grid.contained member).1.1, grid.ordered cell member, (grid.contained member).2.2⟩
  have slope := (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel : (0 : Rational) < 1)
    variation.rate_nonnegative).le
  have compared := quarter.chain.taggedReading_sub_le (region := span) next.chain
    (by decide +kernel) (inside quarter) (inside next) source (fun early earlyMem late lateMem overlap => by
      have distance := Cell.abs_sub_start_le (quarter.ordered early earlyMem) (next.ordered late lateMem) overlap
      rw [quarter.signedLength earlyMem, next.signedLength lateMem] at distance
      exact (sample.weightedPeriod_time_gap refined variation (quarter.contained earlyMem).1
        (next.contained lateMem).1).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct distance slope))
  have leftRead : Cell.taggedReading quarter.cells source = sample.parameter.x * sample.quarterRead :=
    sample.weightedQuarter_eq
  have rightRead :
      Cell.taggedReading next.cells source = sample.parameter.x * (sample.withQuarter next).quarterRead := by
    have original := (sample.withQuarter next).weightedQuarter_eq
    rw [sample.withQuarter_parameter next, sample.withQuarter_period next] at original
    exact original
  rw [leftRead, rightRead, show span.signedLength = 1 by decide +kernel, Fraction.Field.one_mul] at compared
  exact compared

/-- Integrating the uniform magnitude over the original unit auxiliary interval retains the same bound. -/
private theorem weightedQuarter_abs_le (sample : Sample seed jet quarter extraDepth scale chord)
    (refined : 0 < extraDepth)
    (variation : WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor) :
    Fraction.abs (sample.parameter.x * sample.quarterRead) ≤ auxiliaryMagnitude variation := by
  let magnitude := auxiliaryMagnitude variation
  let source := fun time => sample.parameter.x * sample.period time
  have limits (cell : Cell) (member : cell ∈ quarter.cells) :
      -magnitude ≤ source cell.start ∧ source cell.start ≤ magnitude := by
    have bounded := sample.weightedPeriod_abs_le refined variation (quarter.contained member).1
    have negative : -source cell.start ≤ magnitude := (Basic.le_max_right _ _).trans bounded
    exact ⟨(Arithmetic.neg_le_neg_direct negative).trans_eq (by ring1), (Basic.le_max_left _ _).trans bounded⟩
  have whole := quarter.chain.taggedReading_bounds quarter.ordered source limits
  have same : Cell.taggedReading quarter.cells source = sample.parameter.x * sample.quarterRead :=
    sample.weightedQuarter_eq
  rw [same, show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at whole
  exact Basic.max_le whole.2 ((Arithmetic.neg_le_neg_direct whole.1).trans_eq (by ring1))

/-- The original weighted quarter readings pay the actual common-normalizer change uniformly. -/
private theorem normalizedWeightedQuarter_le (sample : Sample seed jet quarter extraDepth scale chord)
    (refined : 0 < extraDepth)
    (variation : WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor)
    (next : QuarterPeriod.Quadrature) :
    Fraction.abs (sample.parameter.x * sample.quarterRead / quarter.fullTurnDenominator -
      sample.parameter.x * (sample.withQuarter next).quarterRead / next.fullTurnDenominator) ≤
      uniformQuarterRate variation * ((1 / 2 : Rational) ^ quarter.depth + (1 / 2 : Rational) ^ next.depth) := by
  let left := quarter.fullTurnDenominator
  let right := next.fullTurnDenominator
  let width := (1 / 2 : Rational) ^ quarter.depth + (1 / 2 : Rational) ^ next.depth
  let slope := 1 + variation.rate
  let magnitude := auxiliaryMagnitude variation
  let normSlope := QuarterPeriod.Quadrature.densityTimeSlope 1 1
  have raw := sample.normalizedWeightedQuarter_sub_le next (sample.weightedQuarter_gap refined variation next)
    (sample.weightedQuarter_abs_le refined variation)
  have normGap : Fraction.abs (right - left) ≤ 16 * (normSlope * width) :=
    (Bounds.Abs.abs_sub_comm_direct right left).trans_le (quarter.fullTurnDenominator_sub_le next)
  have fourPositive : (0 : Rational) < 4 := by decide +kernel
  have leftPositive := fourPositive.trans_le quarter.four_le_fullTurnDenominator
  have rightPositive := fourPositive.trans_le next.four_le_fullTurnDenominator
  have productPositive := Arithmetic.mul_pos_direct leftPositive rightPositive
  have magnitudeNonnegative := auxiliaryMagnitude_nonnegative variation
  have widthNonnegative : 0 ≤ width := by
    have base : (0 : Rational) ≤ 1 / 2 := by decide +kernel
    have nonnegative := Arithmetic.add_le_add_direct (Arithmetic.pow_nonneg_direct base quarter.depth)
      (Arithmetic.pow_nonneg_direct base next.depth)
    rwa [Fraction.Field.zero_add] at nonnegative
  have slopeNonnegative : 0 ≤ slope := (Arithmetic.add_pos_of_pos_of_nonneg_direct
    (by decide +kernel : (0 : Rational) < 1) variation.rate_nonnegative).le
  have paid := Field.divide_mono
    (Arithmetic.add_le_add_direct (Basic.le_refl (slope * width * left))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct normGap magnitudeNonnegative)) productPositive
  have leftPart : slope * width * left / (left * right) ≤ slope * width / 4 := by
    have cancellation : slope * width * left / (left * right) = slope * width / right := by
      apply Fraction.Field.div_eq_div_of_cross_mul productPositive.ne' rightPositive.ne'
      ring1
    exact cancellation.trans_le
      (Field.div_le_div_of_nonneg_left_direct (Arithmetic.mul_nonneg_direct slopeNonnegative widthNonnegative)
        fourPositive next.four_le_fullTurnDenominator)
  have rightPart : magnitude * (16 * (normSlope * width)) / (left * right) ≤ magnitude * (normSlope * width) := by
    have lower : (16 : Rational) ≤ left * right :=
      (show (16 : Rational) = 4 * 4 by decide +kernel).trans_le
        (Arithmetic.mul_le_mul_direct quarter.four_le_fullTurnDenominator next.four_le_fullTurnDenominator
          fourPositive.le leftPositive.le)
    have normalizerNonnegative : 0 ≤ normSlope :=
      QuarterPeriod.Quadrature.densityTimeSlope_nonnegative (by decide +kernel)
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct lower
      (Arithmetic.mul_nonneg_direct magnitudeNonnegative (Arithmetic.mul_nonneg_direct
        normalizerNonnegative widthNonnegative))
    exact (Field.div_le_iff_pos productPositive).2 ((by ring1 :
      magnitude * (16 * (normSlope * width)) = magnitude * (normSlope * width) * 16).trans_le scaled)
  have distribute :
      (slope * width * left + magnitude * (16 * (normSlope * width))) / (left * right) =
        slope * width * left / (left * right) + magnitude * (16 * (normSlope * width)) / (left * right) := by
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact raw.trans (paid.trans (distribute.trans_le ((Arithmetic.add_le_add_direct leftPart rightPart).trans_eq (by
    change slope * width / 4 + magnitude * (normSlope * width) = (slope / 4 + magnitude * normSlope) * width
    rw [Fraction.Field.div_eq_mul_inv_direct (slope * width) 4, Fraction.Field.div_eq_mul_inv_direct slope 4]
    ring1))))

/-- The original signed term pays the same normalized rate at its actual spatial weight. -/
private theorem termGap_le_uniform (sample : Sample seed jet quarter extraDepth scale chord)
    (refined : 0 < extraDepth)
    (variation : WeightedVariation (weightedInputRadiusSq jet) seed.uniformSpatialPeriodFloor)
    (next : QuarterPeriod.Quadrature) (scaleOrdered : scale.start ≤ scale.finish)
    (chordOrdered : chord.start ≤ chord.finish) :
    Fraction.abs (sample.term / quarter.fullTurnDenominator -
        (sample.withQuarter next).term / next.fullTurnDenominator) ≤
      scale.signedLength * chord.signedLength *
        (uniformQuarterRate variation * ((1 / 2 : Rational) ^ quarter.depth + (1 / 2 : Rational) ^ next.depth)) := by
  let area := scale.signedLength * chord.signedLength
  let low := quarter.fullTurnDenominator
  let high := next.fullTurnDenominator
  let before := sample.parameter.x * sample.quarterRead
  let after := sample.parameter.x * (sample.withQuarter next).quarterRead
  have areaNonnegative : 0 ≤ area := Arithmetic.mul_nonneg_direct
    (Arithmetic.sub_nonneg_direct scaleOrdered) (Arithmetic.sub_nonneg_direct chordOrdered)
  have weighted : (area * before) / low - (area * after) / high = area * (before / low - after / high) := by
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [sample.term_factor, (sample.withQuarter next).term_factor, sample.withQuarter_parameter next]
  have original : scale.signedLength * chord.signedLength * sample.parameter.x * sample.quarterRead = area * before :=
    Fraction.Field.mul_assoc _ _ _
  have replayed : scale.signedLength * chord.signedLength * sample.parameter.x *
      (sample.withQuarter next).quarterRead = area * after :=
    Fraction.Field.mul_assoc _ _ _
  rw [original, replayed, weighted, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative areaNonnegative]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (sample.normalizedWeightedQuarter_le refined variation next) areaNonnegative

end Sample

/-- The original dyadic cells on both axes have total rectangular weight one. -/
private theorem rectangularAllowance_eq {spatialDepth : Nat}
    (reading : CurvatureObservation seed spatialDepth extraDepth quarter) (allowance : Rational) :
    sumFin (fun row : Fin reading.cells.length => sumFin (fun column : Fin reading.cells.length =>
      (reading.cells.get row).signedLength * (reading.cells.get column).signedLength * allowance)) = allowance := by
  let width := fun index : Fin reading.cells.length => (reading.cells.get index).signedLength
  have unit : sumFin width = 1 := by
    unfold width
    rw [Cell.sumFin_intervalLength, reading.cells_eq, (Cell.dyadic_chain QuarterPeriod.span spatialDepth).lengthSum]
    decide +kernel
  calc
    _ = sumFin (fun row => width row * (sumFin width * allowance)) := by
      apply sumFin_congr
      intro row
      calc
        _ = sumFin (fun column => width row * (width column * allowance)) :=
          sumFin_congr (fun column => Fraction.Field.mul_assoc _ _ _)
        _ = width row * sumFin (fun column => width column * allowance) := sumFin_mul_left _ _
        _ = _ := congrArg (fun value => width row * value) (sumFin_mul_right width allowance)
    _ = allowance := by
      rw [sumFin_mul_right, unit, Fraction.Field.one_mul, Fraction.Field.one_mul]

/-- Auxiliary refinement on the entire retained face has a rate independent of its spatial resolution. -/
public theorem withQuarter_value_sub_le_uniform {spatialDepth : Nat}
    (reading : CurvatureObservation seed spatialDepth extraDepth quarter) (next : QuarterPeriod.Quadrature)
    (refined : 0 < extraDepth)
    (variation : WeightedVariation (weightedInputRadiusSq reading.jet) seed.uniformSpatialPeriodFloor) :
    Fraction.abs (reading.value - (reading.withQuarter next).value) ≤
      uniformQuarterRate variation * ((1 / 2 : Rational) ^ quarter.depth + (1 / 2 : Rational) ^ next.depth) := by
  let allowance :=
    uniformQuarterRate variation * ((1 / 2 : Rational) ^ quarter.depth + (1 / 2 : Rational) ^ next.depth)
  let width := fun index : Fin reading.cells.length => (reading.cells.get index).signedLength
  have ordered (index : Fin reading.cells.length) : (reading.cells.get index).start ≤
      (reading.cells.get index).finish :=
    Cell.dyadic_ordered QuarterPeriod.span spatialDepth _ (reading.cells_eq ▸ List.getElem_mem index.isLt)
  have paid := reading.withQuarter_value_sub_le_of_termBounds next
    (allowance := fun row column => width row * width column * allowance)
    (fun row column => ((reading.samples.get row).get column).termGap_le_uniform refined variation next
      (ordered row) (ordered column))
  exact paid.trans_eq (reading.rectangularAllowance_eq allowance)

/-- The absolute signed face reading is bounded by its uniform auxiliary factor.

The weighted period magnitude controls every actual spatial term. The
original rectangle weights sum to one and the common full turn is at least four.
-/
public theorem value_abs_le_uniform {spatialDepth : Nat}
    (reading : CurvatureObservation seed spatialDepth extraDepth quarter) (refined : 0 < extraDepth)
    (variation : WeightedVariation (weightedInputRadiusSq reading.jet) seed.uniformSpatialPeriodFloor) :
    Fraction.abs reading.value ≤ uniformQuarterRate variation := by
  let magnitude := auxiliaryMagnitude variation
  let term := fun row column : Fin reading.cells.length => ((reading.samples.get row).get column).term
  let width := fun index : Fin reading.cells.length => (reading.cells.get index).signedLength
  have widthNonnegative (index : Fin reading.cells.length) : 0 ≤ width index :=
    Arithmetic.sub_nonneg_direct
      (Cell.dyadic_ordered QuarterPeriod.span spatialDepth _ (reading.cells_eq ▸ List.getElem_mem index.isLt))
  have termLe (row column : Fin reading.cells.length) :
      Fraction.abs (term row column) ≤ width row * width column * magnitude := by
    let sample := (reading.samples.get row).get column
    let area := width row * width column
    have areaNonnegative : 0 ≤ area := Arithmetic.mul_nonneg_direct (widthNonnegative row) (widthNonnegative column)
    change Fraction.abs sample.term ≤ area * magnitude
    rw [sample.term_factor, Fraction.Field.mul_assoc (width row * width column),
      Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative areaNonnegative]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (sample.weightedQuarter_abs_le refined variation) areaNonnegative
  have numeratorLe : Fraction.abs (sumFin (fun row => sumFin (term row))) ≤ magnitude := by
    exact ((abs_sumFin_le _).trans (sumFin_le fun row =>
      (abs_sumFin_le (term row)).trans (sumFin_le (termLe row)))).trans_eq
        (reading.rectangularAllowance_eq magnitude)
  have fullTurnPositive : 0 < quarter.fullTurnDenominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le quarter.four_le_fullTurnDenominator
  have rateNonnegative : 0 ≤ (1 + variation.rate) / 4 := Field.div_nonneg_direct
    ((Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) variation.rate_nonnegative).le)
    (by decide +kernel)
  have slope : (1 / 4 : Rational) ≤ QuarterPeriod.Quadrature.densityTimeSlope 1 1 := by decide +kernel
  rw [reading.value_eq, Fraction.Field.div_eq_mul_inv_direct, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct fullTurnPositive).le]
  calc
    _ ≤ magnitude * quarter.fullTurnDenominator⁻¹ :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct numeratorLe (Field.inv_pos_direct fullTurnPositive).le
    _ = magnitude / quarter.fullTurnDenominator := (Fraction.Field.div_eq_mul_inv_direct _ _).symm
    _ ≤ magnitude / 4 := Field.div_le_div_of_nonneg_left_direct (auxiliaryMagnitude_nonnegative variation)
      (by decide +kernel) quarter.four_le_fullTurnDenominator
    _ = magnitude * (1 / 4) := by rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct 1,
      Fraction.Field.one_mul]
    _ ≤ magnitude * QuarterPeriod.Quadrature.densityTimeSlope 1 1 :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct slope (auxiliaryMagnitude_nonnegative variation)
    _ ≤ uniformQuarterRate variation :=
      (Fraction.Field.zero_add _).symm.le.trans
        (Arithmetic.add_le_add_direct rateNonnegative (Basic.le_refl _))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
