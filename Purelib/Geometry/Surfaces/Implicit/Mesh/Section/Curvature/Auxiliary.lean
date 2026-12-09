module

import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-!
# Changing the auxiliary period grid on an original implicit face

A new auxiliary grid reads the same original spatial tags, crossing
brackets and compact curvature sources. The weighted kernel's time
estimate applies at each of these unchanged original observations.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub sumFin_mul_right sumFin_neg)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
  {jet : PolynomialJet first} {quarter : QuarterPeriod.Quadrature} {extraDepth : Nat} {scale chord : Cell}

namespace Sample

/-- The squared area density uses the original gradient and two original chart directions. -/
public def areaSq (sample : Sample seed jet quarter extraDepth scale chord) : Rational :=
  let clock := sample.crossing.bracket.interval.lower
  (Transversal.gram (PolynomialJet.gradient first 2 sample.crossing.point) sample.lift.clockDirection
    (sample.lift.chartTangent 0 clock) (sample.lift.chartTangent 1 clock)).determinant

/-- Read the actual Gram determinant from the original spatial sample. -/
public theorem areaSq_eq (sample : Sample seed jet quarter extraDepth scale chord) :
    let clock := sample.crossing.bracket.interval.lower
    sample.areaSq = (Transversal.gram (PolynomialJet.gradient first 2 sample.crossing.point)
      sample.lift.clockDirection (sample.lift.chartTangent 0 clock) (sample.lift.chartTangent 1 clock)).determinant :=
  (rfl)

/-- The signed Gaussian coefficient uses the original gradient and Hessian at the same spatial observation. -/
public def gaussian (sample : Sample seed jet quarter extraDepth scale chord) : Rational :=
  Implicit.gaussian (PolynomialJet.gradient first 2 sample.crossing.point) (jet.hessian 2 sample.crossing.point)

/-- The two original sampled chart directions form a frame with the original fiber. -/
private theorem frame_ne_zero (sample : Sample seed jet quarter extraDepth scale chord) :
    let time := sample.crossing.bracket.interval.lower
    Vector3.determinant (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time)
      sample.lift.clockDirection ≠ 0 := by
  let time := sample.crossing.bracket.interval.lower
  have enough := Nat.le_add_right sample.lift.interiorDepth extraDepth
  have interior := sample.crossing.clock_interior enough
  exact sample.lift.chartFrame_ne_zero time interior.1 interior.2

/-- The original sampled chart has positive squared area. -/
public theorem areaSq_pos (sample : Sample seed jet quarter extraDepth scale chord) : 0 < sample.areaSq := by
  let time := sample.crossing.bracket.interval.lower
  exact (Transversal.gram_positive (PolynomialJet.gradient first 2 sample.crossing.point)
    sample.lift.clockDirection (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time)
    sample.frame_ne_zero).2

/-- The cached signed quarter read is the weighted kernel at the original squared area. -/
public theorem quarterRead_eq_density (sample : Sample seed jet quarter extraDepth scale chord) :
    sample.quarterRead = sample.gaussian * quarter.density sample.areaSq := by
  rw [sample.quarterRead_eq, quarter.density_eq_tagged]
  calc
    _ = Cell.taggedReading quarter.cells (fun time => QuarterPeriod.densityKernel sample.areaSq time *
        sample.gaussian) := by
      apply Cell.taggedReading_congr
      intro cell _member
      rw [sample.period_eq, Transversal.periodDensity_chart _ _ _ _ _ _ sample.frame_ne_zero,
        Transversal.chart_form]
      exact Fraction.Field.mul_comm _ _
    _ = Cell.taggedReading quarter.cells (QuarterPeriod.densityKernel sample.areaSq) * sample.gaussian := by
      unfold Cell.taggedReading
      calc
        _ = (quarter.cells.map fun cell =>
          (cell.signedLength * QuarterPeriod.densityKernel sample.areaSq cell.start) * sample.gaussian).sum := by
            apply congrArg List.sum
            exact Purelib.Data.List.Map.map_congr_left fun cell _ => (Fraction.Field.mul_assoc _ _ _).symm
        _ = _ := Purelib.Data.List.Rat.Linear.sum_mul_right _ _ _
    _ = _ := Fraction.Field.mul_comm _ _

/-- The rational auxiliary width allowance for one fixed original spatial sample. -/
public def quarterAllowance (sample : Sample seed jet quarter extraDepth scale chord)
    (next : QuarterPeriod.Quadrature) : Rational :=
  Fraction.abs sample.gaussian * (QuarterPeriod.Quadrature.densityTimeSlope (min 1 sample.areaSq) sample.areaSq *
    ((1 / 2 : Rational) ^ quarter.depth + (1 / 2 : Rational) ^ next.depth))

/-- Two auxiliary grids differ by a known time allowance at the same original spatial sample.

The lower bound is the minimum of one and the exact positive squared
area. Every number in the allowance is rational.
-/
public theorem withQuarter_sub_le (sample : Sample seed jet quarter extraDepth scale chord)
    (next : QuarterPeriod.Quadrature) :
    Fraction.abs (sample.quarterRead - (sample.withQuarter next).quarterRead) ≤ sample.quarterAllowance next := by
  rw [sample.quarterRead_eq_density, (sample.withQuarter next).quarterRead_eq_density]
  change Fraction.abs (sample.gaussian * quarter.density sample.areaSq -
    sample.gaussian * next.density sample.areaSq) ≤ _
  exact quarter.weighted_depth_error next (coefficient := sample.gaussian) (parameter := sample.areaSq)
    (Basic.lt_min (by decide +kernel) sample.areaSq_pos)
    (Basic.min_le_left _ _) (Basic.min_le_right _ _) le_rfl le_rfl

/-- The two actual normalizers and the unchanged original spatial sample determine a rational allowance. -/
public def normalizedQuarterAllowance (sample : Sample seed jet quarter extraDepth scale chord)
    (next : QuarterPeriod.Quadrature) : Rational :=
  let left := quarter.fullTurnDenominator
  let right := next.fullTurnDenominator
  (sample.quarterAllowance next * left +
    Fraction.abs sample.quarterRead * Fraction.abs (right - left)) / (left * right)

/-- A signed raw change and magnitude control the difference of two original normalized reads. -/
private theorem normalized_sub_le (original changed left right allowance magnitude : Rational)
    (leftPositive : 0 < left) (rightPositive : 0 < right)
    (gap : Fraction.abs (original - changed) ≤ allowance) (size : Fraction.abs original ≤ magnitude) :
    Fraction.abs (original / left - changed / right) ≤
      (allowance * left + magnitude * Fraction.abs (right - left)) / (left * right) := by
  have positive : 0 < left * right := Arithmetic.mul_pos_direct leftPositive rightPositive
  rw [Fraction.Field.div_sub_div_direct _ _ _ _ leftPositive.ne' rightPositive.ne']
  have split : original * right - changed * left =
      (original - changed) * left + original * (right - left) := by ring1
  rw [split, Fraction.Field.div_eq_mul_inv_direct, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct positive).le, Fraction.Field.div_eq_mul_inv_direct]
  apply Arithmetic.mul_le_mul_of_nonneg_right_direct _ (Field.inv_pos_direct positive).le
  refine (Bounds.Abs.abs_add_le_direct _ _).trans ?_
  rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative leftPositive.le, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_right_direct gap leftPositive.le)
    (Arithmetic.mul_le_mul_of_nonneg_right_direct size (Arithmetic.abs_nonneg_direct _))

/-- Compare signed readings in full turns, paying the change of the actual common normalizer.

Both reads use the same frame and crossing. The allowance uses the
original rational difference of the two actual normalization factors.
-/
public theorem normalizedQuarter_sub_le (sample : Sample seed jet quarter extraDepth scale chord)
    (next : QuarterPeriod.Quadrature) :
    let left := quarter.fullTurnDenominator
    let right := next.fullTurnDenominator
    let changed := (sample.withQuarter next).quarterRead
    Fraction.abs (sample.quarterRead / left - changed / right) ≤ sample.normalizedQuarterAllowance next := by
  let left := quarter.fullTurnDenominator
  let right := next.fullTurnDenominator
  let changed := (sample.withQuarter next).quarterRead
  let original := sample.quarterRead
  have fourPositive : (0 : Rational) < 4 := by decide +kernel
  have leftPositive := fourPositive.trans_le quarter.four_le_fullTurnDenominator
  have rightPositive := fourPositive.trans_le next.four_le_fullTurnDenominator
  exact normalized_sub_le original changed left right _ _ leftPositive rightPositive
    (sample.withQuarter_sub_le next) le_rfl

/-- The original normalization accepts bounds for the same radially weighted samples. -/
public theorem normalizedWeightedQuarter_sub_le (sample : Sample seed jet quarter extraDepth scale chord)
    (next : QuarterPeriod.Quadrature) {allowance magnitude : Rational}
    (gap : Fraction.abs (sample.parameter.x * sample.quarterRead -
      sample.parameter.x * (sample.withQuarter next).quarterRead) ≤ allowance)
    (size : Fraction.abs (sample.parameter.x * sample.quarterRead) ≤ magnitude) :
    let low := quarter.fullTurnDenominator
    let high := next.fullTurnDenominator
    Fraction.abs (sample.parameter.x * sample.quarterRead / low -
      sample.parameter.x * (sample.withQuarter next).quarterRead / high) ≤
      (allowance * low + magnitude * Fraction.abs (high - low)) / (low * high) :=
  let fourPositive : (0 : Rational) < 4 := by decide +kernel
  normalized_sub_le _ _ _ _ _ _ (fourPositive.trans_le quarter.four_le_fullTurnDenominator)
    (fourPositive.trans_le next.four_le_fullTurnDenominator) gap size

/-- The sample allowance with the exact original radial cell weight. -/
private def weightedQuarterAllowance (sample : Sample seed jet quarter extraDepth scale chord)
    (next : QuarterPeriod.Quadrature) : Rational :=
  Fraction.abs (scale.signedLength * chord.signedLength * sample.parameter.x) *
    sample.normalizedQuarterAllowance next

/-- Changing the auxiliary grid in one original term pays its same radial weight. -/
private theorem normalizedTerm_sub_le (sample : Sample seed jet quarter extraDepth scale chord)
    (next : QuarterPeriod.Quadrature) :
    Fraction.abs (sample.term / quarter.fullTurnDenominator -
        (sample.withQuarter next).term / next.fullTurnDenominator) ≤
      sample.weightedQuarterAllowance next := by
  let weight := scale.signedLength * chord.signedLength * sample.parameter.x
  let before := sample.quarterRead
  let after := (sample.withQuarter next).quarterRead
  have sameParameter : (sample.withQuarter next).parameter = sample.parameter := rfl
  rw [sample.term_factor, (sample.withQuarter next).term_factor, sameParameter]
  change Fraction.abs ((weight * before) / quarter.fullTurnDenominator -
    (weight * after) / next.fullTurnDenominator) ≤ _
  have factor : (weight * before) / quarter.fullTurnDenominator -
      (weight * after) / next.fullTurnDenominator = weight *
        (before / quarter.fullTurnDenominator - after / next.fullTurnDenominator) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [factor, Bounds.Abs.abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (sample.normalizedQuarter_sub_le next)
    (Arithmetic.abs_nonneg_direct _)

end Sample

/-- Distribute normalization across the original finite sum. -/
private theorem sumFin_div {count : Nat} (values : Fin count → Rational) (denominator : Rational) :
    sumFin (fun index => values index / denominator) = sumFin values / denominator :=
  (Purelib.Algebra.FiniteSum.Fin.sumFin_congr
    (fun index => Fraction.Field.div_eq_mul_inv_direct (values index) denominator)).trans
    ((sumFin_mul_right values denominator⁻¹).trans (Fraction.Field.div_eq_mul_inv_direct _ _).symm)

/-- Pay the absolute value of the signed finite sum using its original indexed bounds. -/
private theorem sumFin_abs_le {count : Nat} {values allowances : Fin count → Rational}
    (paid : ∀ index, Fraction.abs (values index) ≤ allowances index) :
    Fraction.abs (sumFin values) ≤ sumFin allowances := by
  apply Basic.max_le
  · exact sumFin_le (fun index => (Basic.le_max_left _ _).trans (paid index))
  · rw [← sumFin_neg]
    exact sumFin_le (fun index => (Basic.le_max_right _ _).trans (paid index))

/-- Sum the local auxiliary allowances on the same original spatial grid. -/
public def withQuarterAllowance {spatialDepth : Nat}
    (reading : CurvatureObservation seed spatialDepth extraDepth quarter) (next : QuarterPeriod.Quadrature) :
    Rational :=
  sumFin (fun row : Fin reading.cells.length => sumFin (fun column : Fin reading.cells.length =>
    ((reading.samples.get row).get column).weightedQuarterAllowance next))

/-- Sum any paid normalized term bounds on the same original spatial grid and auxiliary re-read. -/
public theorem withQuarter_value_sub_le_of_termBounds {spatialDepth : Nat}
    (reading : CurvatureObservation seed spatialDepth extraDepth quarter) (next : QuarterPeriod.Quadrature)
    {allowance : Fin reading.cells.length → Fin reading.cells.length → Rational}
    (paid : ∀ row column,
      let sample := (reading.samples.get row).get column
      Fraction.abs (sample.term / quarter.fullTurnDenominator -
        (sample.withQuarter next).term / next.fullTurnDenominator) ≤ allowance row column) :
    Fraction.abs (reading.value - (reading.withQuarter next).value) ≤
      sumFin (fun row => sumFin (allowance row)) := by
  let before := fun (row column : Fin reading.cells.length) => ((reading.samples.get row).get column).term
  let after := fun (row column : Fin reading.cells.length) =>
    (((reading.samples.get row).get column).withQuarter next).term
  let left := quarter.fullTurnDenominator
  let right := next.fullTurnDenominator
  have readAfter : (reading.withQuarter next).value = sumFin (fun row => sumFin (after row)) / right := by
    exact reading.withQuarter_value next
  rw [reading.value_eq, readAfter]
  change Fraction.abs (sumFin (fun row => sumFin (before row)) / left -
    sumFin (fun row => sumFin (after row)) / right) ≤ _
  have normalize (values : Fin reading.cells.length → Fin reading.cells.length → Rational) (divisor : Rational) :
      sumFin (fun row => sumFin (values row)) / divisor =
        sumFin (fun row => sumFin (fun column => values row column / divisor)) := by
    rw [← sumFin_div]
    exact Purelib.Algebra.FiniteSum.Fin.sumFin_congr (fun row => (sumFin_div (values row) divisor).symm)
  rw [normalize before left, normalize after right, ← sumFin_sub]
  apply sumFin_abs_le
  intro row
  rw [← sumFin_sub]
  exact sumFin_abs_le (paid row)

/-- Compare the finite signed face totals with both auxiliary grids and fixed spatial samples.

The same weighted source is used at every spatial tag. The allowance
charges both the changed auxiliary read and the actual normalization
change, in full-turn units.
-/
public theorem withQuarter_value_sub_le {spatialDepth : Nat}
    (reading : CurvatureObservation seed spatialDepth extraDepth quarter) (next : QuarterPeriod.Quadrature) :
    Fraction.abs (reading.value - (reading.withQuarter next).value) ≤ reading.withQuarterAllowance next :=
  reading.withQuarter_value_sub_le_of_termBounds next
    (fun row column => ((reading.samples.get row).get column).normalizedTerm_sub_le next)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
