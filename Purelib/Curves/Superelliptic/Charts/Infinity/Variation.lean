module
public import Purelib.Curves.Superelliptic.Charts.Infinity.Variation.ParameterChord
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

public import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Approximation.Rational
open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation.Power

/-!
# Uniform variation of original affine infinity samples

A retained positive parameter quadrance floor controls both reciprocal
powers. The original unit inverse's derivative margin controls movement
of its actual samples, retaining both paid residual allowances. Their
product gives separate coefficients for parameter displacement and finite
sample residuals on the original infinity source.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Variation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.Riemann.RootContinuation
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric.Search (Selection)

variable {sheets : Nat}

section Coordinates

variable (curve : Curve sheets) {count : Nat}
  {site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) count}
  {ambient : Box}
  {track : Power.Track ((curve.infinityPolynomial curve.infinityBasePower).eval site.center) curve.rootDegree ambient}
  {neighborhood : Track.Neighborhood (curve.infinityPolynomial curve.infinityBasePower)
    curve.rootDegree site track}

/-- The reciprocal base-power slope on the actual retained unit-coordinate parameter box. -/
@[expose] def baseSlopeAt (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (lower : Fraction.Rational) : Fraction.Rational :=
  Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityBasePower

/-- The scaled unit-sample slope on the same actual box and supplied retained derivative margin.

The margin identity belongs to the bound's proof, while the executable
coefficient uses the supplied scalar directly. It retains the original
unit-source bound, Lipschitz coefficient, anchor scaling and constants.
-/
@[expose] def valueSlopeAt (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (margin lower : Fraction.Rational) (point : Gaussian.Basic.Canonical) : Fraction.Rational :=
  2 * (Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower *
    coordinates.inverse.state.box.normSqBound +
    16 * Gaussian.Norm.Basic.normSq ((point ^ curve.infinityRootPower)⁻¹) *
      Bounds.Box.denseLipschitzBound (curve.infinityPolynomial curve.infinityBasePower) coordinates.box /
        margin)

/-- The same supplied derivative margin and anchor scaling pay both original unit residuals. -/
@[expose] def valueResidualAt (margin : Fraction.Rational) (point : Gaussian.Basic.Canonical) : Fraction.Rational :=
  64 * Gaussian.Norm.Basic.normSq ((point ^ curve.infinityRootPower)⁻¹) / margin

/-- The actual-bank reciprocal base slope is nonnegative at a positive retained parameter floor. -/
theorem baseSlopeAt_nonnegative (coordinates : Track.Neighborhood.Coordinates neighborhood)
    {lower : Fraction.Rational} (positive : 0 < lower) : 0 ≤ baseSlopeAt curve coordinates lower :=
  Gaussian.Power.Bounds.inverseSlope_nonnegative coordinates.box.normSqBound_nonneg positive curve.infinityBasePower

/-- The actual-bank scaled unit slope is nonnegative at positive parameter and derivative margins. -/
theorem valueSlopeAt_nonnegative (coordinates : Track.Neighborhood.Coordinates neighborhood)
    {margin lower : Fraction.Rational} (marginPositive : 0 < margin) (positive : 0 < lower)
    (point : Gaussian.Basic.Canonical) : 0 ≤ valueSlopeAt curve coordinates margin lower point := by
  have first := Order.Arithmetic.mul_nonneg_direct
    (Gaussian.Power.Bounds.inverseSlope_nonnegative coordinates.box.normSqBound_nonneg positive curve.infinityRootPower)
    coordinates.inverse.state.box.normSqBound_nonneg
  have second := Fraction.Order.Field.div_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 16 by decide)
        (Gaussian.Norm.Basic.normSq_nonneg ((point ^ curve.infinityRootPower)⁻¹)))
      (Bounds.Box.denseLipschitzBound_pos
        (curve.infinityPolynomial curve.infinityBasePower) coordinates.box).le) marginPositive.le
  exact Order.Arithmetic.mul_nonneg_direct (by decide)
    ((show (0 : Fraction.Rational) = 0 + 0 by decide).trans_le
      (Order.Arithmetic.add_le_add_direct first second))

/-- The supplied positive derivative margin makes the original two-residual coefficient nonnegative. -/
theorem valueResidualAt_nonnegative {margin : Fraction.Rational} (marginPositive : 0 < margin)
    (point : Gaussian.Basic.Canonical) : 0 ≤ valueResidualAt curve margin point :=
  Fraction.Order.Field.div_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
      (Gaussian.Norm.Basic.normSq_nonneg ((point ^ curve.infinityRootPower)⁻¹))) marginPositive.le

/-- Actual affine base samples obey the original reciprocal-power bound on the supplied coordinate box. -/
theorem base_bound_at (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (point : Gaussian.Basic.Canonical) (pointInside : coordinates.box.Contains point)
    (input : GeometricApproximation) (inside : ∀ index, coordinates.box.Contains (input.sample index))
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    {lower : Fraction.Rational} (positive : 0 < lower)
    (pointLower : lower ≤ Gaussian.Norm.Basic.normSq point)
    (inputLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (input.sample index)) (index : Nat) :
    Gaussian.Norm.Basic.normSq
      ((Infinity.progressiveBaseSamples curve input apart).sample index - (point ^ curve.infinityBasePower)⁻¹) ≤
      baseSlopeAt curve coordinates lower * Gaussian.Norm.Basic.normSq (input.sample index - point) := by
  rw [Infinity.progressiveBaseSamples_sample]
  exact Gaussian.Power.Bounds.normSq_inv_sub_inv_le coordinates.box.normSqBound_nonneg positive curve.infinityBasePower
    (coordinates.box.normSq_le_normSqBound (inside index)) (coordinates.box.normSq_le_normSqBound pointInside)
    (inputLower index) pointLower

/-- The same actual unit bank gives the original scaled movement bound with both paid residuals.

The supplied scalar margin is identified with the original ambient margin.
Only that scalar denominator is transported; the actual coordinate families,
input samples, synchronized output stages and both residual allowances remain.
-/
theorem value_bound_at (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (margin : Fraction.Rational) (margin_eq : margin = neighborhood.sourceSeparation.margin)
    (point : Gaussian.Basic.Canonical) (pointInside : coordinates.box.Contains point) (pointNonzero : point ≠ 0)
    (pointCoordinate : coordinates.Progressive (GeometricApproximation.exact point) (fun _ => pointInside))
    (input : GeometricApproximation) (inside : ∀ index, coordinates.box.Contains (input.sample index))
    (coordinate : coordinates.Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    {lower : Fraction.Rational} (positive : 0 < lower)
    (pointLower : lower ≤ Gaussian.Norm.Basic.normSq point)
    (inputLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (input.sample index)) (index : Nat) :
    Gaussian.Norm.Basic.normSq
      ((Infinity.valueSamples curve input apart coordinate.geometric).sample index -
        (Infinity.valueSamples curve (GeometricApproximation.exact point)
          (GeometricApproximation.exactPossibleApart point pointNonzero) pointCoordinate.geometric).sample index) ≤
      valueSlopeAt curve coordinates margin lower point * Gaussian.Norm.Basic.normSq (input.sample index - point) +
        valueResidualAt curve margin point * quarterRadius 1 index := by
  let first := coordinate.geometric.sample index
  let second := pointCoordinate.geometric.sample index
  let scaling := (input.sample index ^ curve.infinityRootPower)⁻¹
  let anchorScaling := (point ^ curve.infinityRootPower)⁻¹
  let displacement := Gaussian.Norm.Basic.normSq (input.sample index - point)
  let residual := quarterRadius 1 index
  let inverseSlope := Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower
  let unitBound := coordinates.inverse.state.box.normSqBound
  let polynomialSlope := Bounds.Box.denseLipschitzBound
    (curve.infinityPolynomial curve.infinityBasePower) coordinates.box
  have scalingBound := Gaussian.Power.Bounds.normSq_inv_sub_inv_le coordinates.box.normSqBound_nonneg
    positive curve.infinityRootPower (coordinates.box.normSq_le_normSqBound (inside index))
    (coordinates.box.normSq_le_normSqBound pointInside) (inputLower index) pointLower
  have inverseNonnegative := Gaussian.Power.Bounds.inverseSlope_nonnegative
    coordinates.box.normSqBound_nonneg positive curve.infinityRootPower
  have units := RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.readings_bound
    coordinate pointCoordinate index index
  rw [GeometricApproximation.exact_sample] at units
  have unitsAt : Gaussian.Norm.Basic.normSq (first - second) ≤
      16 * (polynomialSlope * displacement + residual + residual) / margin := by
    change Gaussian.Norm.Basic.normSq (first - second) ≤
      16 * (polynomialSlope * displacement + residual + residual) / neighborhood.sourceSeparation.margin at units
    exact units.trans_eq (congrArg (fun denominator : Fraction.Rational =>
      16 * (polynomialSlope * displacement + residual + residual) / denominator) margin_eq).symm
  have firstBound : Gaussian.Norm.Basic.normSq first ≤ unitBound :=
    coordinates.inverse.state.box.normSq_le_normSqBound (coordinate index).reading_inside
  have firstTerm :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct scalingBound
      (Gaussian.Norm.Basic.normSq_nonneg first)).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound
        (Order.Arithmetic.mul_nonneg_direct inverseNonnegative (Gaussian.Norm.Basic.normSq_nonneg _)))
  have secondTerm := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct unitsAt
    (Gaussian.Norm.Basic.normSq_nonneg anchorScaling)
  have terms := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct firstTerm secondTerm) (show (0 : Fraction.Rational) ≤ 2 by decide)
  have identity : scaling * first - anchorScaling * second =
      (scaling - anchorScaling) * first + anchorScaling * (first - second) := by ring1
  have movement := Gaussian.Norm.Bounds.normSq_add_le_two
    ((scaling - anchorScaling) * first) (anchorScaling * (first - second))
  rw [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul] at movement
  have scalar : 2 * ((inverseSlope * displacement) * unitBound +
      Gaussian.Norm.Basic.normSq anchorScaling *
        (16 * (polynomialSlope * displacement + residual + residual) / margin)) =
        valueSlopeAt curve coordinates margin lower point * displacement +
          valueResidualAt curve margin point * residual := by
    unfold valueSlopeAt valueResidualAt
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [Infinity.valueSamples_sample, Infinity.valueSamples_sample,
    GeometricApproximation.exact_sample]
  change Gaussian.Norm.Basic.normSq (scaling * first - anchorScaling * second) ≤ _
  rw [identity]
  exact (movement.trans terms).trans_eq scalar

/-- Two actual unit streams obey one affine-value movement bound at independent observation indices.

Both retained progressive outputs use the same original unit bank. The
bound keeps their separate parameter observations and residual allowances,
without replacing either input by an exact canonical parameter or assuming
an agreement between their sample clocks.
-/
theorem value_readings_bound_at (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (margin : Fraction.Rational) (margin_eq : margin = neighborhood.sourceSeparation.margin)
    (firstInput lastInput : GeometricApproximation)
    (firstInside : ∀ index, coordinates.box.Contains (firstInput.sample index))
    (lastInside : ∀ index, coordinates.box.Contains (lastInput.sample index))
    (firstOutput : coordinates.Progressive firstInput firstInside)
    (lastOutput : coordinates.Progressive lastInput lastInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation firstInput.toApproximation).name.process)
    (lastApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation lastInput.toApproximation).name.process)
    {lower : Fraction.Rational} (positive : 0 < lower)
    (firstLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (firstInput.sample index))
    (lastLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (lastInput.sample index))
    (firstIndex lastIndex : Nat) :
    Gaussian.Norm.Basic.normSq
      ((Infinity.valueSamples curve firstInput firstApart firstOutput.geometric).sample firstIndex -
        (Infinity.valueSamples curve lastInput lastApart lastOutput.geometric).sample lastIndex) ≤
      2 * ((Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower *
          Gaussian.Norm.Basic.normSq (firstInput.sample firstIndex - lastInput.sample lastIndex)) *
          coordinates.inverse.state.box.normSqBound +
        Gaussian.Norm.Basic.normSq ((lastInput.sample lastIndex ^ curve.infinityRootPower)⁻¹) *
          (16 * (Bounds.Box.denseLipschitzBound
              (curve.infinityPolynomial curve.infinityBasePower) coordinates.box *
                Gaussian.Norm.Basic.normSq (firstInput.sample firstIndex - lastInput.sample lastIndex) +
            quarterRadius 1 firstIndex +
            quarterRadius 1 lastIndex) / margin)) := by
  let first := firstOutput.geometric.sample firstIndex
  let last := lastOutput.geometric.sample lastIndex
  let scaling := (firstInput.sample firstIndex ^ curve.infinityRootPower)⁻¹
  let lastScaling := (lastInput.sample lastIndex ^ curve.infinityRootPower)⁻¹
  let displacement := Gaussian.Norm.Basic.normSq (firstInput.sample firstIndex - lastInput.sample lastIndex)
  let firstResidual := quarterRadius 1 firstIndex
  let lastResidual := quarterRadius 1 lastIndex
  let inverseSlope := Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower
  let unitBound := coordinates.inverse.state.box.normSqBound
  let polynomialSlope := Bounds.Box.denseLipschitzBound
    (curve.infinityPolynomial curve.infinityBasePower) coordinates.box
  have scalingBound := Gaussian.Power.Bounds.normSq_inv_sub_inv_le coordinates.box.normSqBound_nonneg
    positive curve.infinityRootPower (coordinates.box.normSq_le_normSqBound (firstInside firstIndex))
    (coordinates.box.normSq_le_normSqBound (lastInside lastIndex)) (firstLower firstIndex) (lastLower lastIndex)
  have inverseNonnegative := Gaussian.Power.Bounds.inverseSlope_nonnegative
    coordinates.box.normSqBound_nonneg positive curve.infinityRootPower
  have units := RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.readings_bound
    firstOutput lastOutput firstIndex lastIndex
  have unitsAt : Gaussian.Norm.Basic.normSq (first - last) ≤
      16 * (polynomialSlope * displacement + firstResidual + lastResidual) / margin := by
    change Gaussian.Norm.Basic.normSq (first - last) ≤
      16 * (polynomialSlope * displacement + firstResidual + lastResidual) /
        neighborhood.sourceSeparation.margin at units
    exact units.trans_eq (congrArg (fun denominator : Fraction.Rational =>
      16 * (polynomialSlope * displacement + firstResidual + lastResidual) / denominator) margin_eq).symm
  have firstBound : Gaussian.Norm.Basic.normSq first ≤ unitBound :=
    coordinates.inverse.state.box.normSq_le_normSqBound (firstOutput firstIndex).reading_inside
  have firstTerm :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct scalingBound
      (Gaussian.Norm.Basic.normSq_nonneg first)).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound
        (Order.Arithmetic.mul_nonneg_direct inverseNonnegative (Gaussian.Norm.Basic.normSq_nonneg _)))
  have lastTerm := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct unitsAt
    (Gaussian.Norm.Basic.normSq_nonneg lastScaling)
  have terms := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct firstTerm lastTerm) (show (0 : Fraction.Rational) ≤ 2 by decide)
  have productIdentity (leftScale rightScale leftValue rightValue : Gaussian.Basic.Canonical) :
      leftScale * leftValue - rightScale * rightValue =
        (leftScale - rightScale) * leftValue + rightScale * (leftValue - rightValue) := by ring1
  have movement := Gaussian.Norm.Bounds.normSq_add_le_two
    ((scaling - lastScaling) * first) (lastScaling * (first - last))
  rewrite [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul] at movement
  rewrite [Infinity.valueSamples_sample, Infinity.valueSamples_sample]
  change Gaussian.Norm.Basic.normSq (scaling * first - lastScaling * last) ≤ _
  exact (congrArg Gaussian.Norm.Basic.normSq (productIdentity scaling lastScaling first last)).trans_le
    (movement.trans terms)

/-- The actual affine-value streams have a linear parameter-displacement bound with independent unit residuals.

Both original input/output owners stay on their same retained unit bank.
The positive common parameter floor bounds reciprocal factors; the result
also retains nonnegativity of its explicit spatial coefficient. No relation
between input clocks or parameter samplers is assumed.
-/
theorem value_readings_bound (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (margin : Fraction.Rational) (margin_eq : margin = neighborhood.sourceSeparation.margin)
    (firstInput lastInput : GeometricApproximation)
    (firstInside : ∀ index, coordinates.box.Contains (firstInput.sample index))
    (lastInside : ∀ index, coordinates.box.Contains (lastInput.sample index))
    (firstOutput : coordinates.Progressive firstInput firstInside)
    (lastOutput : coordinates.Progressive lastInput lastInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation firstInput.toApproximation).name.process)
    (lastApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation lastInput.toApproximation).name.process)
    {lower : Fraction.Rational} (positive : 0 < lower)
    (firstLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (firstInput.sample index))
    (lastLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (lastInput.sample index))
    (firstIndex lastIndex : Nat) :
    let reciprocal := (lower ^ curve.infinityRootPower)⁻¹
    let slope := 2 *
      (Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower *
          coordinates.inverse.state.box.normSqBound +
        16 * reciprocal * Bounds.Box.denseLipschitzBound
          (curve.infinityPolynomial curve.infinityBasePower) coordinates.box / margin)
    let residual := 32 * reciprocal / margin
    0 ≤ slope ∧ Gaussian.Norm.Basic.normSq
      ((Infinity.valueSamples curve firstInput firstApart firstOutput.geometric).sample firstIndex -
        (Infinity.valueSamples curve lastInput lastApart lastOutput.geometric).sample lastIndex) ≤
      slope * Gaussian.Norm.Basic.normSq (firstInput.sample firstIndex - lastInput.sample lastIndex) +
        residual * (quarterRadius 1 firstIndex +
          quarterRadius 1 lastIndex) := by
  let displacement := Gaussian.Norm.Basic.normSq (firstInput.sample firstIndex - lastInput.sample lastIndex)
  let firstResidual := quarterRadius 1 firstIndex
  let lastResidual := quarterRadius 1 lastIndex
  let inverseSlope := Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower
  let unitBound := coordinates.inverse.state.box.normSqBound
  let polynomialSlope := Bounds.Box.denseLipschitzBound
    (curve.infinityPolynomial curve.infinityBasePower) coordinates.box
  let reciprocal := (lower ^ curve.infinityRootPower)⁻¹
  let slope := 2 * (inverseSlope * unitBound + 16 * reciprocal * polynomialSlope / margin)
  let residual := 32 * reciprocal / margin
  have marginPositive : 0 < margin := margin_eq.symm ▸ neighborhood.sourceSeparation.margin_pos
  have powerPositive := Order.Arithmetic.pow_pos_direct positive curve.infinityRootPower
  have reciprocalNonnegative : 0 ≤ reciprocal := (Fraction.Order.Field.inv_pos_direct powerPositive).le
  have inverseNonnegative : 0 ≤ inverseSlope := Gaussian.Power.Bounds.inverseSlope_nonnegative
    coordinates.box.normSqBound_nonneg positive curve.infinityRootPower
  have polynomialNonnegative : 0 ≤ polynomialSlope :=
    (Bounds.Box.denseLipschitzBound_pos
      (curve.infinityPolynomial curve.infinityBasePower) coordinates.box).le
  have slopeNonnegative : 0 ≤ slope := Order.Arithmetic.mul_nonneg_direct (by decide)
    ((show (0 : Fraction.Rational) = 0 + 0 by decide).trans_le
      (Order.Arithmetic.add_le_add_direct
        (Order.Arithmetic.mul_nonneg_direct inverseNonnegative
          coordinates.inverse.state.box.normSqBound_nonneg)
        (Fraction.Order.Field.div_nonneg_direct
          (Order.Arithmetic.mul_nonneg_direct
            (Order.Arithmetic.mul_nonneg_direct (by decide) reciprocalNonnegative)
            polynomialNonnegative) marginPositive.le)))
  have lastNonzero : lastInput.sample lastIndex ≠ 0 := by
    intro zero
    exact (positive.trans_le (lastLower lastIndex)).ne'
      ((congrArg Gaussian.Norm.Basic.normSq zero).trans Gaussian.Norm.Basic.normSq_zero)
  have lastPowerLower : lower ^ curve.infinityRootPower ≤
      Gaussian.Norm.Basic.normSq (lastInput.sample lastIndex ^ curve.infinityRootPower) := by
    rewrite [Gaussian.Power.normSq_pow]
    exact Order.Arithmetic.pow_le_pow_direct positive.le (lastLower lastIndex) curve.infinityRootPower
  have reciprocalBound : Gaussian.Norm.Basic.normSq
      ((lastInput.sample lastIndex ^ curve.infinityRootPower)⁻¹) ≤ reciprocal :=
    ((congrArg Gaussian.Norm.Basic.normSq
      (Gaussian.Field.inv_eq (lastInput.sample lastIndex ^ curve.infinityRootPower))).trans
        (Gaussian.Field.normSq_inv _
          (Gaussian.Power.pow_ne_zero_direct _ lastNonzero curve.infinityRootPower))).trans_le
            (Fraction.Order.Field.inv_le_inv_of_pos_direct powerPositive lastPowerLower)
  have residualNonnegative : 0 ≤ 16 *
      (polynomialSlope * displacement + firstResidual + lastResidual) / margin :=
    Fraction.Order.Field.div_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct (by decide)
        ((show (0 : Fraction.Rational) = 0 + 0 by decide).trans_le
          (Order.Arithmetic.add_le_add_direct
            ((show (0 : Fraction.Rational) = 0 + 0 by decide).trans_le
              (Order.Arithmetic.add_le_add_direct
                (Order.Arithmetic.mul_nonneg_direct polynomialNonnegative
                  (Gaussian.Norm.Basic.normSq_nonneg _))
                (quarterRadius_nonneg (by decide) firstIndex)))
            (quarterRadius_nonneg (by decide) lastIndex)))) marginPositive.le
  have raw := value_readings_bound_at curve coordinates margin margin_eq firstInput lastInput
    firstInside lastInside firstOutput lastOutput firstApart lastApart positive firstLower lastLower
    firstIndex lastIndex
  have replaced := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct
      (Fraction.Order.Basic.le_refl (inverseSlope * displacement * unitBound))
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct reciprocalBound residualNonnegative))
    (show (0 : Fraction.Rational) ≤ 2 by decide)
  have productScalar (inverse unit reciprocal polynomial margin distance first last : Fraction.Rational) :
      2 * (inverse * distance * unit + reciprocal * (16 * (polynomial * distance + first + last) / margin)) =
        (2 * (inverse * unit + 16 * reciprocal * polynomial / margin)) * distance +
          (32 * reciprocal / margin) * (first + last) := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have linear := (raw.trans replaced).trans_eq
    (productScalar inverseSlope unitBound reciprocal polynomialSlope margin displacement firstResidual lastResidual)
  exact ⟨slopeNonnegative, linear⟩

/-- A finite inverse-parameter bound controls both actual affine-value streams with separate residual clocks.

The two original unit outputs stay on the same retained unit bank. A
positive parameter floor bounds their reciprocal factors. The supplied
finite parameter-reading bound has precisely the form of the original
inverse cache's `readings_bound`; it is used only as a scalar inequality.
No analytic relation, sampler identity or choice of a new branch is used.
-/
theorem value_readings_bound_from_parameter (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (margin : Fraction.Rational) (margin_eq : margin = neighborhood.sourceSeparation.margin)
    (firstInput lastInput : GeometricApproximation)
    (firstInside : ∀ index, coordinates.box.Contains (firstInput.sample index))
    (lastInside : ∀ index, coordinates.box.Contains (lastInput.sample index))
    (firstOutput : coordinates.Progressive firstInput firstInside)
    (lastOutput : coordinates.Progressive lastInput lastInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation firstInput.toApproximation).name.process)
    (lastApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation lastInput.toApproximation).name.process)
    {lower : Fraction.Rational} (positive : 0 < lower)
    (firstLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (firstInput.sample index))
    (lastLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (lastInput.sample index))
    (parameterMargin : Fraction.Rational)
    (firstIndex lastIndex : Nat) (targetDistance : Fraction.Rational)
    (parameterBound : Gaussian.Norm.Basic.normSq
      (firstInput.sample firstIndex - lastInput.sample lastIndex) ≤
        16 * (targetDistance + quarterRadius 1 firstIndex +
          quarterRadius 1 lastIndex) / parameterMargin) :
    let reciprocal := (lower ^ curve.infinityRootPower)⁻¹
    let slope := 2 *
      (Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower *
          coordinates.inverse.state.box.normSqBound +
        16 * reciprocal * Bounds.Box.denseLipschitzBound
          (curve.infinityPolynomial curve.infinityBasePower) coordinates.box / margin)
    let residual := 32 * reciprocal / margin
    let spaceScale := slope * (16 / parameterMargin)
    Gaussian.Norm.Basic.normSq
      ((Infinity.valueSamples curve firstInput firstApart firstOutput.geometric).sample firstIndex -
        (Infinity.valueSamples curve lastInput lastApart lastOutput.geometric).sample lastIndex) ≤
      spaceScale * targetDistance + (spaceScale + residual) *
        (quarterRadius 1 firstIndex +
          quarterRadius 1 lastIndex) := by
  let displacement := Gaussian.Norm.Basic.normSq (firstInput.sample firstIndex - lastInput.sample lastIndex)
  let firstResidual := quarterRadius 1 firstIndex
  let lastResidual := quarterRadius 1 lastIndex
  let inverseSlope := Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower
  let unitBound := coordinates.inverse.state.box.normSqBound
  let polynomialSlope := Bounds.Box.denseLipschitzBound
    (curve.infinityPolynomial curve.infinityBasePower) coordinates.box
  let reciprocal := (lower ^ curve.infinityRootPower)⁻¹
  let slope := 2 * (inverseSlope * unitBound + 16 * reciprocal * polynomialSlope / margin)
  let residual := 32 * reciprocal / margin
  have shared := value_readings_bound curve coordinates margin margin_eq firstInput lastInput
    firstInside lastInside firstOutput lastOutput firstApart lastApart positive firstLower lastLower
    firstIndex lastIndex
  change 0 ≤ slope ∧ Gaussian.Norm.Basic.normSq
    ((Infinity.valueSamples curve firstInput firstApart firstOutput.geometric).sample firstIndex -
      (Infinity.valueSamples curve lastInput lastApart lastOutput.geometric).sample lastIndex) ≤
    slope * displacement + residual * (firstResidual + lastResidual) at shared
  have parameterPaid := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct parameterBound shared.1
  have combined := Order.Arithmetic.add_le_add_direct parameterPaid
    (Fraction.Order.Basic.le_refl (residual * (firstResidual + lastResidual)))
  have inverseScalar (slope residual margin distance first last : Fraction.Rational) :
      slope * (16 * (distance + first + last) / margin) + residual * (first + last) =
        (slope * (16 / margin)) * distance + (slope * (16 / margin) + residual) * (first + last) := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact shared.2.trans (combined.trans_eq
    (inverseScalar slope residual parameterMargin targetDistance firstResidual lastResidual))

/-- Prepare an affine-value tail and retain the finite parameter payment of its native move.

The two unit streams remain on the same original component coordinates.
The saved q move, its actual source and continued programs, and three
operational comparisons choose independent finite requests. Five residual
requests pay the derivative threshold, both q residuals, both unit
residuals and the physical inverse residual. One maximum then supplies a
source reference reading and every later candidate reading. The supplied
spatial and scalar payments are the retained edge's numerical receipts;
source containment is derived here rather than assumed.
-/
def prepareValueTailWithChord (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (balanced : CoefficientPolynomial)
    (balanced_eq : balanced = curve.infinityPolynomial curve.infinityBasePower)
    (unitMargin : Rational) (unitMargin_eq : unitMargin = neighborhood.sourceSeparation.margin)
    (firstInput lastInput : GeometricApproximation)
    (firstInside : ∀ index, coordinates.box.Contains (firstInput.sample index))
    (lastInside : ∀ index, coordinates.box.Contains (lastInput.sample index))
    (firstOutput : coordinates.Progressive firstInput firstInside)
    (lastOutput : coordinates.Progressive lastInput lastInside)
    (firstApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation firstInput.toApproximation).name.process)
    (lastApart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation lastInput.toApproximation).name.process)
    {lower : Rational} (positive : 0 < lower)
    (firstLower : ∀ index, lower ≤ normSq (firstInput.sample index))
    (lastLower : ∀ index, lower ≤ normSq (lastInput.sample index))
    (firstValue : {value : GeometricApproximation // value =
      Infinity.valueSamples curve firstInput firstApart firstOutput.geometric})
    (lastValue : {value : GeometricApproximation // value =
      Infinity.valueSamples curve lastInput lastApart lastOutput.geometric})
    (spatial residual : Rational)
    (spatial_eq : spatial = 2 *
      (Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower *
        coordinates.inverse.state.box.normSqBound +
        16 * (lower ^ curve.infinityRootPower)⁻¹ *
          denseLipschitzBound balanced coordinates.box / unitMargin))
    (residual_eq : residual = 32 * (lower ^ curve.infinityRootPower)⁻¹ / unitMargin)
    {qLower qUpper : Rational} {qDegree : Nat.Positive.RootDegree}
    {qBudget : Budget qLower qUpper qDegree}
    {firstParameter lastParameter : Canonical}
    {firstParameterLower : qLower ≤ normSq firstParameter}
    {lastParameterLower : qLower ≤ normSq lastParameter}
    (firstFibre : Budget.FibreAt qBudget firstParameter firstParameterLower)
    (lastFibre : Budget.FibreAt qBudget lastParameter lastParameterLower)
    (move : Power.Frame.Move firstFibre.frame lastFibre.frame) (index : Fin qDegree.value)
    (qMargin : Rational)
    (qMargin_eq : qMargin = (Budget.FibreAt.inverseSeparation firstFibre index).margin)
    (sourceOutput continuedOutput : GeometricApproximation)
    (sourceSample : ∀ stage, sourceOutput.sample stage =
      (CoherentRoot.approximation (firstFibre.frame.owners index).2).sample stage)
    (continuedSample : ∀ stage, continuedOutput.sample stage =
      (CoherentRoot.approximation (move.row index).continued.2).sample stage)
    (sourceCompared : Equivalence.NamedEquivalent firstInput.toApproximation.toNamed
      sourceOutput.toApproximation.toNamed)
    (targetCompared : Equivalence.NamedEquivalent continuedOutput.toApproximation.toNamed
      lastInput.toApproximation.toNamed)
    {physicalPolynomial : CoefficientPolynomial}
    {physicalAmbient : Box} {physicalTrack : Track.Basic.WindingOneTrack physicalPolynomial physicalAmbient}
    {physicalSeparation : Dense.Gaussian.Derivative.Separation.Basic.Certificate physicalPolynomial physicalAmbient}
    {physicalNeighborhood : Track.Inverse.Neighborhood physicalTrack physicalSeparation}
    {physicalInput : GeometricApproximation}
    {physicalInside : ∀ stage, physicalNeighborhood.fibre.box.Contains (physicalInput.sample stage)}
    (physical : Track.Inverse.Neighborhood.CoordinateSamples physicalNeighborhood physicalInput physicalInside)
    (physicalOutput : {value : GeometricApproximation // value = physical.geometric})
    (physicalCompared : Equivalence.NamedEquivalent firstValue.val.toApproximation.toNamed
      physicalOutput.val.toApproximation.toNamed)
    (bound slope : Rational)
    (bound_eq : bound = physicalNeighborhood.state.localOwner.clearance.bound)
    (slope_eq : slope = denseLipschitzBound
      physicalPolynomial physicalNeighborhood.state.box)
    (allowance : Rational) (allowancePositive : 0 < allowance)
    (displacement : normSq (firstParameter - lastParameter) ≤ allowance)
    (paid : (256 * spatial / qMargin + 12 * spatial + 2 * residual + 2) * allowance < (bound / 16) / slope)
    (firstStart sourceStart continuedStart lastStart valueStart physicalStart : Nat) :
    (tail : (floor : Nat) × {value : GeometricApproximation // value = lastValue.val.tail floor ∧
      ∀ stage, physicalNeighborhood.state.box.Contains (value.sample stage)}) ×
    {chord : ParameterChord firstInput sourceOutput continuedOutput lastInput
      (firstFibre.frame.owners index).2.residualScale (move.row index).continued.2.residualScale
      (Budget.FibreAt.inverseSeparation firstFibre index).threshold allowance
      firstStart sourceStart continuedStart lastStart // chord.CoveredAt tail.1} := by
  let source := (firstFibre.frame.owners index).2
  let continued := (move.row index).continued.2
  let separation := Budget.FibreAt.inverseSeparation firstFibre index
  let firstComparison := (GeometricApproximation.equivalent_of_named firstInput sourceOutput
    sourceCompared).compare firstStart sourceStart allowance allowancePositive
  let lastComparison := (GeometricApproximation.equivalent_of_named continuedOutput lastInput
    targetCompared).compare continuedStart lastStart allowance allowancePositive
  let physicalComparison := (GeometricApproximation.equivalent_of_named firstValue.val physicalOutput.val
    physicalCompared).compare valueStart physicalStart allowance allowancePositive
  let half := allowance / 2
  have halfPositive : 0 < half := Field.div_pos_direct allowancePositive (by decide)
  have halfSum : half + half = allowance := by
    calc
      half + half = (allowance / 2) * 2 := by change allowance / 2 + allowance / 2 = _; ring1
      _ = allowance := Fraction.Field.div_mul_cancel_of_ne allowance 2 (by decide)
  let sourceRequest := Selection.build source.residualScale
    source.residualScale_nonneg firstComparison.rightIndex (min separation.threshold half)
    (Basic.lt_min separation.threshold_pos halfPositive)
  let continuedRequest := Selection.build continued.residualScale
    continued.residualScale_nonneg lastComparison.leftIndex half halfPositive
  let chord : ParameterChord firstInput sourceOutput continuedOutput lastInput
      source.residualScale continued.residualScale separation.threshold allowance
      firstStart sourceStart continuedStart lastStart :=
    ⟨firstComparison, lastComparison, sourceRequest, continuedRequest⟩
  let firstUnitRequest := Selection.build 1
    (show (0 : Rational) ≤ 1 by decide) firstComparison.leftIndex half halfPositive
  let lastUnitRequest := Selection.build 1
    (show (0 : Rational) ≤ 1 by decide) lastComparison.rightIndex half halfPositive
  have boundPositive : 0 < bound :=
    bound_eq.symm ▸ physicalNeighborhood.state.localOwner.clearance.positive
  let physicalRequest := Selection.build 1
    (show (0 : Rational) ≤ 1 by decide) physicalComparison.rightIndex (bound / 16)
    (Field.div_pos_direct boundPositive (by decide))
  let comparisons := Nat.max firstComparison.leftIndex
    (Nat.max firstComparison.rightIndex (Nat.max lastComparison.leftIndex lastComparison.rightIndex))
  let physicalComparisons := Nat.max physicalComparison.leftIndex physicalComparison.rightIndex
  let requests := Nat.max sourceRequest.stage (Nat.max continuedRequest.stage
    (Nat.max firstUnitRequest.stage (Nat.max lastUnitRequest.stage physicalRequest.stage)))
  let floor := Nat.max comparisons (Nat.max physicalComparisons requests)
  have comparisonFloor : comparisons ≤ floor := Nat.Order.le_max_left _ _
  have physicalFloor : physicalComparisons ≤ floor :=
    (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)
  have requestFloor : requests ≤ floor :=
    (Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)
  have firstLater : firstComparison.leftIndex ≤ floor := (Nat.Order.le_max_left _ _).trans comparisonFloor
  have lastLater : lastComparison.rightIndex ≤ floor := (Nat.Order.le_max_right _ _).trans
    ((Nat.Order.le_max_right _ _).trans ((Nat.Order.le_max_right _ _).trans comparisonFloor))
  have valueLater : physicalComparison.leftIndex ≤ floor := (Nat.Order.le_max_left _ _).trans physicalFloor
  have physicalLater : physicalComparison.rightIndex ≤ floor := (Nat.Order.le_max_right _ _).trans physicalFloor
  have sourcePaid : sourceRequest.stage ≤ floor := (Nat.Order.le_max_left _ _).trans requestFloor
  have continuedPaid : continuedRequest.stage ≤ floor :=
    (Nat.Order.le_max_left _ _).trans ((Nat.Order.le_max_right _ _).trans requestFloor)
  have firstUnitPaid : firstUnitRequest.stage ≤ floor := (Nat.Order.le_max_left _ _).trans
    ((Nat.Order.le_max_right _ _).trans ((Nat.Order.le_max_right _ _).trans requestFloor))
  have lastUnitPaid : lastUnitRequest.stage ≤ floor := (Nat.Order.le_max_left _ _).trans
    ((Nat.Order.le_max_right _ _).trans ((Nat.Order.le_max_right _ _).trans
      ((Nat.Order.le_max_right _ _).trans requestFloor)))
  have physicalPaid : physicalRequest.stage ≤ floor := (Nat.Order.le_max_right _ _).trans
    ((Nat.Order.le_max_right _ _).trans ((Nat.Order.le_max_right _ _).trans
      ((Nat.Order.le_max_right _ _).trans requestFloor)))
  have sourceAccurate := sourceRequest.later_accurate sourcePaid
  have sourceResidual := sourceAccurate.trans_le (Basic.min_le_right _ _)
  have firstUnitResidual := firstUnitRequest.later_accurate firstUnitPaid
  have physicalResidual := physicalRequest.later_accurate physicalPaid
  have referenceCompared := physicalComparison.close valueLater physicalLater
  have qPositive : 0 < qMargin := qMargin_eq.symm ▸ separation.margin_pos
  have unitPositive : 0 < unitMargin := unitMargin_eq.symm ▸ neighborhood.sourceSeparation.margin_pos
  have spatialCanonical : spatial = 2 *
      (Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower *
        coordinates.inverse.state.box.normSqBound +
        16 * (lower ^ curve.infinityRootPower)⁻¹ * denseLipschitzBound
          (curve.infinityPolynomial curve.infinityBasePower) coordinates.box / unitMargin) :=
    spatial_eq.trans (congrArg (fun polynomial => 2 *
      (Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower *
        coordinates.inverse.state.box.normSqBound +
        16 * (lower ^ curve.infinityRootPower)⁻¹ *
          denseLipschitzBound polynomial coordinates.box / unitMargin)) balanced_eq)
  have residualNonnegative : 0 ≤ residual := Eq.mpr (congrArg (fun value : Rational => 0 ≤ value)
    residual_eq) (Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)).le
        (Field.inv_pos_direct
          (Arithmetic.pow_pos_direct positive curve.infinityRootPower)).le) unitPositive.le)
  have scalar (spatial residual margin allowance : Rational) :
      2 * (spatial * (2 * (allowance + 2 * (16 * (allowance + allowance) / margin + allowance))) +
        residual * allowance + allowance) =
      (256 * spatial / margin + 12 * spatial + 2 * residual + 2) * allowance := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have contained (stage : Nat) (later : floor ≤ stage) :
      physicalNeighborhood.state.box.Contains (lastValue.val.sample stage) := by
    have continuedResidual := continuedRequest.later_accurate (continuedPaid.trans later)
    have lastUnitResidual := lastUnitRequest.later_accurate (lastUnitPaid.trans later)
    have qResiduals : quarterRadius source.residualScale floor +
        quarterRadius continued.residualScale stage ≤ allowance :=
      (Arithmetic.add_le_add_direct sourceResidual.le continuedResidual.le).trans_eq halfSum
    have unitResiduals : quarterRadius 1 floor +
        quarterRadius 1 stage ≤ allowance :=
      (Arithmetic.add_le_add_direct firstUnitResidual.le lastUnitResidual.le).trans_eq halfSum
    have moved := chord.gap_le firstFibre lastFibre move index floor floor stage stage firstLater sourcePaid
      (continuedPaid.trans later) (lastLater.trans later) (sourceSample floor) (continuedSample stage)
    have movedAtMargin : normSq (firstInput.sample floor - lastInput.sample stage) ≤
        2 * (allowance + 2 * (16 * (normSq (firstParameter - lastParameter) +
          quarterRadius source.residualScale floor +
          quarterRadius continued.residualScale stage) / qMargin +
            allowance)) := Eq.mpr (congrArg (fun margin : Rational =>
      normSq (firstInput.sample floor - lastInput.sample stage) ≤
        2 * (allowance + 2 * (16 * (normSq (firstParameter - lastParameter) +
          quarterRadius source.residualScale floor +
          quarterRadius continued.residualScale stage) / margin + allowance)))
        qMargin_eq) moved
    have inputPaid : normSq (firstParameter - lastParameter) +
        quarterRadius source.residualScale floor +
        quarterRadius continued.residualScale stage ≤ allowance + allowance :=
      (Fraction.Field.add_assoc _ _ _).trans_le
        (Arithmetic.add_le_add_direct displacement qResiduals)
    have scaledInput := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct inputPaid
        (by decide : (0 : Rational) ≤ 16)) (Field.inv_pos_direct qPositive).le
    have movedPaid : normSq (firstInput.sample floor - lastInput.sample stage) ≤
        2 * (allowance + 2 * (16 * (allowance + allowance) / qMargin + allowance)) :=
      movedAtMargin.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl allowance)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Arithmetic.add_le_add_direct scaledInput (Basic.le_refl allowance))
            (by decide : (0 : Rational) ≤ 2))) (by decide : (0 : Rational) ≤ 2))
    have raw := value_readings_bound curve coordinates unitMargin unitMargin_eq firstInput lastInput
      firstInside lastInside firstOutput lastOutput firstApart lastApart positive firstLower lastLower floor stage
    have spatialNonnegative : 0 ≤ spatial := Eq.mpr
      (congrArg (fun value : Rational => 0 ≤ value) spatialCanonical) raw.1
    have actualValues := congrArg₂ (fun first last : GeometricApproximation =>
      normSq (first.sample floor - last.sample stage)) firstValue.property lastValue.property
    have valueBound : normSq (firstValue.val.sample floor - lastValue.val.sample stage) ≤
        spatial * normSq (firstInput.sample floor - lastInput.sample stage) +
          residual * (quarterRadius 1 floor +
            quarterRadius 1 stage) :=
      (actualValues.trans_le raw.2).trans_eq (congrArg₂ (fun first second : Rational =>
        first * normSq (firstInput.sample floor - lastInput.sample stage) +
          second * (quarterRadius 1 floor +
            quarterRadius 1 stage)) spatialCanonical.symm residual_eq.symm)
    have upperValue := valueBound.trans (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct movedPaid spatialNonnegative)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct unitResiduals residualNonnegative))
    have reverseValue := (Gaussian.Norm.Bounds.normSq_sub_symm
      (lastValue.val.sample stage) (firstValue.val.sample floor)).trans_le upperValue
    have near := (Gaussian.Norm.Bounds.normSq_sub_le_via
      (lastValue.val.sample stage) (firstValue.val.sample floor) (physicalOutput.val.sample floor)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct reverseValue referenceCompared.le)
        (by decide : (0 : Rational) ≤ 2))
    have paidNear : normSq (lastValue.val.sample stage - physicalOutput.val.sample floor) <
        (bound / 16) / slope := (near.trans_eq (scalar spatial residual qMargin allowance)).trans_lt paid
    have outputRead := congrArg (fun program : GeometricApproximation => program.sample floor) physicalOutput.property
    have originalNear := (congrArg (fun point : Canonical =>
      normSq (lastValue.val.sample stage - point)) outputRead).symm.trans_lt paidNear
    exact physical.source_contains_of_near_uniform bound bound_eq slope slope_eq floor physicalResidual.le
      originalNear.le
  let tail := lastValue.val.tail floor
  have tailContained (stage : Nat) : physicalNeighborhood.state.box.Contains (tail.sample stage) := by
    have later : floor ≤ max floor stage := by
      rewrite [Nat.Order.max_eq_natMax]
      exact Nat.Order.le_max_left _ _
    exact Eq.mpr (congrArg physicalNeighborhood.state.box.Contains (lastValue.val.tail_sample floor stage))
      (contained _ later)
  exact ⟨⟨floor, tail, rfl, tailContained⟩, ⟨chord, firstLater, sourcePaid, continuedPaid, lastLater⟩⟩

/-- Prepare an actual affine-value tail inside the original physical inverse source box.

The same native root payment supplies the source and continued comparisons
at their original independent starts. The output is the paid geometric
value tail at the shared stage floor.
-/
def prepareValueTail :=
  fun {sheets} curve {count site ambient track neighborhood}
    coordinates balanced balanced_eq unitMargin unitMargin_eq firstInput lastInput firstInside lastInside
    firstOutput lastOutput firstApart lastApart {lower} positive firstLower lastLower firstValue lastValue
    spatial residual spatial_eq residual_eq {qLower qUpper qDegree qBudget firstParameter lastParameter}
    {firstParameterLower lastParameterLower} firstFibre lastFibre move index qMargin qMargin_eq
    sourceOutput continuedOutput sourceSample continuedSample sourceCompared targetCompared
    {physicalPolynomial physicalAmbient physicalTrack physicalSeparation physicalNeighborhood physicalInput
      physicalInside} physical physicalOutput physicalCompared bound slope bound_eq slope_eq
    allowance allowancePositive displacement paid firstStart sourceStart continuedStart lastStart valueStart
    physicalStart =>
  (@prepareValueTailWithChord sheets curve count site ambient track neighborhood
    coordinates balanced balanced_eq unitMargin unitMargin_eq firstInput lastInput firstInside lastInside
    firstOutput lastOutput firstApart lastApart lower positive firstLower lastLower firstValue lastValue
    spatial residual spatial_eq residual_eq qLower qUpper qDegree qBudget firstParameter lastParameter
    firstParameterLower lastParameterLower firstFibre lastFibre move index qMargin qMargin_eq
    sourceOutput continuedOutput sourceSample continuedSample sourceCompared targetCompared
    physicalPolynomial physicalAmbient physicalTrack physicalSeparation physicalNeighborhood physicalInput
    physicalInside physical physicalOutput physicalCompared bound slope bound_eq slope_eq
    allowance allowancePositive displacement paid firstStart sourceStart continuedStart lastStart valueStart
    physicalStart).1

end Coordinates

/-- The original affine x reciprocal-power slope at a retained positive parameter quadrance floor. -/
@[expose] def baseSlope (curve : Curve sheets) (sheet : Fin sheets) (lower : Fraction.Rational) : Fraction.Rational :=
  Gaussian.Power.Bounds.inverseSlope (curve.infinityInverseCoordinates sheet).box.normSqBound lower
    curve.infinityBasePower

/-- The affine y parameter slope retaining the original unit-source bound and derivative margin.

The reciprocal scaling slope and original unit inverse movement both use
the same parameter displacement. The second term keeps the exact anchor's
scaling quadrance and balanced-polynomial Lipschitz coefficient.
-/
@[expose] def valueSlope (curve : Curve sheets) (sheet : Fin sheets) (lower : Fraction.Rational)
    (point : Gaussian.Basic.Canonical) : Fraction.Rational :=
  let coordinates := curve.infinityInverseCoordinates sheet
  2 * (Gaussian.Power.Bounds.inverseSlope coordinates.box.normSqBound lower curve.infinityRootPower *
    coordinates.inverse.state.box.normSqBound +
    16 * Gaussian.Norm.Basic.normSq ((point ^ curve.infinityRootPower)⁻¹) *
      Bounds.Box.denseLipschitzBound (curve.infinityPolynomial curve.infinityBasePower) coordinates.box /
        (curve.infinityNeighborhoods sheet).2.2.sourceSeparation.margin)

/-- The affine y residual coefficient retains both original unit-sample allowances and the anchor scaling quadrance. -/
@[expose] def valueResidual (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical) :
    Fraction.Rational :=
  64 * Gaussian.Norm.Basic.normSq ((point ^ curve.infinityRootPower)⁻¹) /
    (curve.infinityNeighborhoods sheet).2.2.sourceSeparation.margin

/-- The original base reciprocal-power slope is nonnegative at a positive retained parameter floor. -/
theorem baseSlope_nonnegative (curve : Curve sheets) (sheet : Fin sheets) {lower : Fraction.Rational}
    (positive : 0 < lower) : 0 ≤ baseSlope curve sheet lower :=
  baseSlopeAt_nonnegative curve (curve.infinityInverseCoordinates sheet) positive

/-- The original affine y parameter coefficient is nonnegative at a positive retained parameter floor. -/
theorem valueSlope_nonnegative (curve : Curve sheets) (sheet : Fin sheets) {lower : Fraction.Rational}
    (positive : 0 < lower) (point : Gaussian.Basic.Canonical) : 0 ≤ valueSlope curve sheet lower point :=
  valueSlopeAt_nonnegative curve (curve.infinityInverseCoordinates sheet)
    (curve.infinityNeighborhoods sheet).2.2.sourceSeparation.margin_pos positive point

/-- The original affine y residual coefficient is nonnegative. -/
theorem valueResidual_nonnegative (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical) :
    0 ≤ valueResidual curve sheet point :=
  valueResidualAt_nonnegative curve (curve.infinityNeighborhoods sheet).2.2.sourceSeparation.margin_pos point

/-- Actual affine x samples have the retained uniform reciprocal-power bound around the exact anchor.

Both original parameters belong to the same infinity source and satisfy
the displayed positive lower quadrance. Each emitted x sample is its
original parameter sample's exact inverse primitive power.
-/
theorem base_bound (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (pointInside : (curve.infinityInverseCoordinates sheet).box.Contains point)
    (input : GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    {lower : Fraction.Rational} (positive : 0 < lower)
    (pointLower : lower ≤ Gaussian.Norm.Basic.normSq point)
    (inputLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (input.sample index)) (index : Nat) :
    Gaussian.Norm.Basic.normSq
      ((Infinity.progressiveBaseSamples curve input apart).sample index - (point ^ curve.infinityBasePower)⁻¹) ≤
      baseSlope curve sheet lower * Gaussian.Norm.Basic.normSq (input.sample index - point) :=
  base_bound_at curve (curve.infinityInverseCoordinates sheet) point pointInside input inside apart positive
    pointLower inputLower index

/-- Actual affine y samples retain separate uniform parameter and residual bounds around the original anchor caches.

Both families use the same original infinity unit source and their own
parameter preparations. The product difference uses the actual scaling
samples and original unit readings. The retained derivative margin and
polynomial coefficient bound keep both finite unit residual payments.
-/
theorem value_bound (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (pointInside : (curve.infinityInverseCoordinates sheet).box.Contains point) (pointNonzero : point ≠ 0)
    (pointCoordinate : (curve.infinityInverseCoordinates sheet).Progressive
      (GeometricApproximation.exact point) (fun _ => pointInside))
    (input : GeometricApproximation)
    (inside : ∀ index, (curve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive input inside)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    {lower : Fraction.Rational} (positive : 0 < lower)
    (pointLower : lower ≤ Gaussian.Norm.Basic.normSq point)
    (inputLower : ∀ index, lower ≤ Gaussian.Norm.Basic.normSq (input.sample index)) (index : Nat) :
    Gaussian.Norm.Basic.normSq
      ((Infinity.progressiveValueSamples curve sheet input inside coordinate apart).sample index -
        (Infinity.progressiveValueSamples curve sheet (GeometricApproximation.exact point) (fun _ => pointInside)
          pointCoordinate (GeometricApproximation.exactPossibleApart point pointNonzero)).sample index) ≤
      valueSlope curve sheet lower point * Gaussian.Norm.Basic.normSq (input.sample index - point) +
        valueResidual curve sheet point * quarterRadius 1 index :=
  value_bound_at curve (curve.infinityInverseCoordinates sheet)
    (curve.infinityNeighborhoods sheet).2.2.sourceSeparation.margin rfl point pointInside pointNonzero
    pointCoordinate input inside coordinate apart positive pointLower inputLower index

end Purelib.Curves.Superelliptic.Charts.Infinity.Variation
