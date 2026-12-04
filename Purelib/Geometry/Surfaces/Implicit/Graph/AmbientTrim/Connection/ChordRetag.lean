module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.Chord
-- Compare the frozen readout to its original auxiliary Green one-form slices.
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Variation
import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Bounds
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Retagging the original connection along actual affine contact chords -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical sub_re sub_im)
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right sum_zero)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval
open Interval.Bisection (lower_le_midpoint midpoint_le_upper)
open Bounds.Abs (abs_mul_direct abs_of_nonnegative abs_add_le_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Geometry.Plane.Metric.Curvature (Expressions)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density (periodConnection periodConnection_value)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density.Period (connectionFloors)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (point rootBracketWidth pivotMagnitude)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature densityKernel)

/-- Fold the original directed chord at the actual spatial and auxiliary tag words. -/
@[expose] public def periodChordReading (height : Sparse Rational 2) (grid clock : Quadrature)
    (first last : Canonical) :
    Rational :=
  let original := Expressions.ofConnection (polynomialConnection height)
  (ClockCell.taggedReading grid.cells fun time =>
    ClockCell.taggedReading clock.cells (Box.affineCoefficient (periodConnection original time) first last)) /
      grid.fullTurnDenominator

attribute [local irreducible] polynomialMetric in
/-- The frozen original connection is the contraction of the same original auxiliary slices. -/
public theorem contactConnectionAlong_eq_period (height : Sparse Rational 2) (grid : Quadrature)
    (tag direction : Canonical) :
    let original := Expressions.ofConnection (polynomialConnection height)
    contactConnectionAlong height grid tag direction =
      (ClockCell.taggedReading grid.cells (fun time =>
        value (periodConnection original time) ⟨tag.re, tag.im⟩ ⟨direction.re, direction.im⟩)) /
        grid.fullTurnDenominator := by
  let atPoint : Point Rational := ⟨tag.re, tag.im⟩
  let velocity : Point Rational := ⟨direction.re, direction.im⟩
  let connection := polynomialConnection height
  let original := Expressions.ofConnection connection
  let form := (polynomialMetric height).formAt atPoint
  let firstAxis := (connection.along atPoint velocity).c / form.matrix.a
  have terms : ClockCell.taggedReading grid.cells (fun time => value (periodConnection original time)
      atPoint velocity) = grid.density form.determinant * firstAxis := by
    rw [grid.density_eq_tagged]
    unfold ClockCell.taggedReading
    rw [← sum_mul_right]
    apply sum_congr
    intro cell _
    change cell.signedLength * value (periodConnection original cell.start) atPoint velocity = _
    rw [periodConnection_value original cell.start atPoint (polynomialMetric_admitted height atPoint) velocity]
    change _ * (densityKernel form.determinant cell.start * firstAxis) = _
    ring1
  change _ = (ClockCell.taggedReading grid.cells (fun time => value (periodConnection original time)
    atPoint velocity)) / grid.fullTurnDenominator
  rw [terms]
  rfl

/-- Enclose one literal connection quotient on the same original chord box. -/
private def chordComponentBounds (height : Sparse Rational 2) (box : Box) (time : Rational) (direction : Fin 2) :=
  let original := Expressions.ofConnection (polynomialConnection height)
  let forms := periodConnection original time
  let admission := polynomialMetric_admission height (fun point => box.Contains ⟨point.x, point.y⟩)
  let lower := connectionFloors original admission time direction
  Box.AbsoluteBounds.ofQuotient (forms.get direction) box lower.val lower.property.1
    (fun tag inside => lower.property.2 ⟨tag.re, tag.im⟩ inside)

/-- The original directional coefficient magnitude at an actual auxiliary period tag. -/
private def directionMagnitude (height : Sparse Rational 2) (box : Box) (horizontal vertical time : Rational) :
    Rational :=
  horizontal * (chordComponentBounds height box time 0).val.value +
    vertical * (chordComponentBounds height box time 1).val.value

/-- The original normalized one-form magnitude on the exact box and original period tag bank. -/
public def periodDirectionCeiling (height : Sparse Rational 2) (grid : Quadrature) (box : Box)
    (horizontal vertical : Rational) : Rational :=
  ClockCell.taggedReading grid.cells (directionMagnitude height box horizontal vertical) / grid.fullTurnDenominator

/-- Pay the exact original period one-form on points of the original box and bounded physical directions. -/
public theorem contactConnectionAlong_abs_le (height : Sparse Rational 2) (grid : Quadrature) (box : Box)
    {tag direction : Canonical} (inside : box.Contains tag) {horizontal vertical : Rational}
    (xBound : Fraction.abs direction.re ≤ horizontal) (yBound : Fraction.abs direction.im ≤ vertical) :
    Fraction.abs (contactConnectionAlong height grid tag direction) ≤
      periodDirectionCeiling height grid box horizontal vertical := by
  let curvature := Expressions.ofConnection (polynomialConnection height)
  let actual (time : Rational) := value (periodConnection curvature time) ⟨tag.re, tag.im⟩ ⟨direction.re, direction.im⟩
  let ceiling := directionMagnitude height box horizontal vertical
  have atTime (time : Rational) : Fraction.abs (actual time) ≤ ceiling time := by
    let first := chordComponentBounds height box time 0
    let second := chordComponentBounds height box time 1
    have hx := first.magnitude tag inside
    have hy := second.magnitude tag inside
    let point : Point Rational := ⟨tag.re, tag.im⟩
    let x := ((periodConnection curvature time).get 0).eval point.environment
    let y := ((periodConnection curvature time).get 1).eval point.environment
    change Fraction.abs (direction.re * x + direction.im * y) ≤
      horizontal * first.val.value + vertical * second.val.value
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
      ((abs_mul_direct _ _).trans_le (Arithmetic.mul_le_mul_direct xBound hx (Arithmetic.abs_nonneg_direct _)
        ((Arithmetic.abs_nonneg_direct _).trans xBound)))
      ((abs_mul_direct _ _).trans_le (Arithmetic.mul_le_mul_direct yBound hy (Arithmetic.abs_nonneg_direct _)
        ((Arithmetic.abs_nonneg_direct _).trans yBound))))
  have tagged := sum_sub_le
    (fun cell : ClockCell => cell.signedLength * actual cell.start) (fun _ => 0)
    (fun cell => cell.signedLength * ceiling cell.start) grid.cells (fun cell member => by
      have positive : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (grid.ordered cell member)
      rw [show ∀ term : Rational, term - 0 = term from fun term => by ring1,
        abs_mul_direct, abs_of_nonnegative positive]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (atTime _) positive)
  rw [sum_zero] at tagged
  have numerator : Fraction.abs (ClockCell.taggedReading grid.cells actual) ≤
      ClockCell.taggedReading grid.cells ceiling := by
    exact (congrArg Fraction.abs (show ClockCell.taggedReading grid.cells actual =
      ClockCell.taggedReading grid.cells actual - 0 by ring1)).trans_le tagged
  rw [contactConnectionAlong_eq_period]
  change Fraction.abs (ClockCell.taggedReading grid.cells actual / grid.fullTurnDenominator) ≤
    ClockCell.taggedReading grid.cells ceiling / grid.fullTurnDenominator
  have positive : 0 < grid.fullTurnDenominator := (by decide +kernel : (0 : Rational) < 4).trans_le
    grid.four_le_fullTurnDenominator
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct positive).le]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct numerator (Field.inv_pos_direct positive).le

/-- Use the actual two quotient secants of the original period form on the chord's box. -/
private def chordSlope (height : Sparse Rational 2) (box : Box) (first last : Canonical)
    (firstInside : box.Contains first) (lastInside : box.Contains last) (time : Rational) :=
  let original := Expressions.ofConnection (polynomialConnection height)
  let forms := periodConnection original time
  Box.affineCoefficientLipschitz box forms first last firstInside lastInside
    (chordComponentBounds height box time 0) (chordComponentBounds height box time 1)

/-- The numeric slope of the same retained two original quotient secants. -/
private def chordSliceRate (height : Sparse Rational 2) (box : Box) (first last : Canonical) (time : Rational) :
    Rational :=
  Box.affineCoefficientSlope (last - first) (chordComponentBounds height box time 0).val.slope
    (chordComponentBounds height box time 1).val.slope

/-- The actual per-slice affine rates pay the change from the first original tag. -/
public def periodChordRetagAllowance (height : Sparse Rational 2) (grid : Quadrature) (box : Box)
    (first last : Canonical) : Rational :=
  ClockCell.taggedReading grid.cells (chordSliceRate height box first last) / grid.fullTurnDenominator

/-- Compare the actual variable chord fold with its frozen first-axis contraction.

The original period weights and original directed chord displacement
appear in both readings. Only the genuine movement of the two form
coefficients along the chord contributes to the allowance.
-/
public theorem periodChordReading_sub_frozen_le (height : Sparse Rational 2) (grid clock : Quadrature) (box : Box)
    (first last : Canonical) (firstInside : box.Contains first) (lastInside : box.Contains last) :
    Fraction.abs (periodChordReading height grid clock first last - contactConnectionAlong height grid first
        (last - first)) ≤ periodChordRetagAllowance height grid box first last := by
  let curvature := Expressions.ofConnection (polynomialConnection height)
  let read (time : Rational) := Box.affineCoefficient (periodConnection curvature time) first last
  let rate := chordSliceRate height box first last
  let chord (time : Rational) := ClockCell.taggedReading clock.cells (read time)
  have slice (time : Rational) : Fraction.abs (chord time - read time 0) ≤ rate time := by
    let computed := chordSlope height box first last firstInside lastInside time
    have sameRate : computed.val = rate time := by
      unfold computed chordSlope rate chordSliceRate
      apply Box.affineCoefficientLipschitz_val
    have constant := clock.chain.taggedReading_bounds clock.ordered (fun _ => read time 0)
      (fun _ _ => ⟨le_rfl, le_rfl⟩)
    rw [show (1 : Rational) - 0 = 1 by decide +kernel, one_mul] at constant
    have frozen := Basic.le_antisymm _ _ constant.2 constant.1
    have paid := clock.chain.weightedReading_sub_le clock.ordered
      (fun cell => read time cell.start) (fun _ => read time 0) (error := rate time) (by
        intro cell member
        have within : (0 : Rational) ≤ cell.start ∧ cell.start ≤ 1 := (clock.contained member).1
        have compare := computed.property.2 cell.start 0 within.1 within.2 le_rfl (by decide +kernel)
        change Fraction.abs (read time cell.start - read time 0) ≤ _ at compare
        rw [show cell.start - 0 = cell.start by ring1, abs_of_nonnegative within.1] at compare
        have one : computed.val * cell.start ≤ computed.val :=
          (Arithmetic.mul_le_mul_of_nonneg_left_direct within.2 computed.property.1).trans_eq (by ring1)
        exact compare.trans (one.trans sameRate.le))
    change Fraction.abs (chord time - ClockCell.taggedReading clock.cells (fun _ => read time 0)) ≤ _ at paid
    rw [frozen, show (1 : Rational) - 0 = 1 by decide +kernel, one_mul] at paid
    exact paid
  have paid := sum_sub_le (fun cell : ClockCell => cell.signedLength * chord cell.start)
    (fun cell => cell.signedLength * read cell.start 0) (fun cell => cell.signedLength * rate cell.start)
    grid.cells (by
      intro cell member
      have nonnegative : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (grid.ordered cell member)
      rw [show cell.signedLength * chord cell.start - cell.signedLength * read cell.start 0 =
        cell.signedLength * (chord cell.start - read cell.start 0) by ring1,
        abs_mul_direct, abs_of_nonnegative nonnegative]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct (slice cell.start) nonnegative)
  have readback : contactConnectionAlong height grid first (last - first) =
      (ClockCell.taggedReading grid.cells (fun time => read time 0)) / grid.fullTurnDenominator := by
    rw [contactConnectionAlong_eq_period]
    apply congrArg (fun rate : Rational => rate / grid.fullTurnDenominator)
    apply ClockCell.taggedReading_congr
    intro cell _
    exact (Box.affineCoefficient_zero (periodConnection curvature cell.start) first last).symm
  rw [readback, periodChordReading, periodChordRetagAllowance]
  let denominator := grid.fullTurnDenominator
  let moving := ClockCell.taggedReading grid.cells chord
  let fixed := ClockCell.taggedReading grid.cells (fun time => read time 0)
  change Fraction.abs (moving / denominator - fixed / denominator) ≤
    ClockCell.taggedReading grid.cells rate / denominator
  have positive : 0 < denominator := (by decide +kernel : (0 : Rational) < 4).trans_le
    grid.four_le_fullTurnDenominator
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  rw [show moving * denominator⁻¹ - fixed * denominator⁻¹ = (moving - fixed) * denominator⁻¹ by ring1,
    abs_mul_direct, abs_of_nonnegative (Field.inv_pos_direct positive).le]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Field.inv_pos_direct positive).le

/-- The variable-coefficient chord of two actual root samples pays their original directed clock observation.

The nonnegative chord retagging allowance and original root-bracket
allowance remain separate. Both use the same original full-turn period
weights, starting tag, and signed contact direction.
-/
public theorem periodBracketChordReading_sub_clock_le {level : Sparse Rational 2} {source}
    {cell : ClipCell level source} {contactDepth : Nat} (piece : ContactPiece cell contactDepth)
    (height : Sparse Rational 2) (grid spatial : Quadrature) (clock : piece.Clock)
    {window : Bounds} {rootDepth : Nat} (tube : ContactPiece.Clock.Tube piece window rootDepth)
    (windowInside : window.Refines (clock.fullSpan piece)) {firstTime lastTime : Rational}
    (firstInside : window.Contains firstTime) (lastInside : window.Contains lastTime)
    {firstDepth lastDepth : Nat} (firstDeeper : rootDepth ≤ firstDepth) (lastDeeper : rootDepth ≤ lastDepth)
    (first : ContactFiberSample piece firstTime firstDepth) (last : ContactFiberSample piece lastTime lastDepth) :
    let firstPivot := Bisection.midpoint first.bracket.interval
    let lastPivot := Bisection.midpoint last.bracket.interval
    let a := point piece firstTime firstPivot
    let b := point piece lastTime lastPivot
    let pivot := fiberPoint (piece.port false).axis 0 1
    let xRange := (FiberRanges.ofBox level tube.box .x).secants
    let yRange := (FiberRanges.ofBox level tube.box .y).secants
    let rootError := rootBracketWidth piece firstDepth * pivotMagnitude piece +
      rootBracketWidth piece lastDepth * pivotMagnitude piece
    let curveError := Fraction.abs (b.re - a.re) * xRange.width + Fraction.abs (b.im - a.im) * yRange.width
    Fraction.abs (periodChordReading height grid spatial a b -
        (lastTime - firstTime) * contactClockConnection piece height grid a) ≤
      periodChordRetagAllowance height grid tube.box a b +
        ((rootError + curveError) / (piece.portDerivativeRange false).lower) *
          Fraction.abs (contactConnectionAlong height grid a pivot) := by
  let firstPivot := Bisection.midpoint first.bracket.interval
  let lastPivot := Bisection.midpoint last.bracket.interval
  let a := point piece firstTime firstPivot
  let b := point piece lastTime lastPivot
  have aInside := tube.contains_bracket clock windowInside firstInside firstDeeper first.bracket first.within
    first.checked ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have bInside := tube.contains_bracket clock windowInside lastInside lastDeeper last.bracket last.within last.checked
    ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have moving := periodChordReading_sub_frozen_le height grid spatial tube.box a b aInside bInside
  have frozen := contactBracketConnection_error_le piece height grid clock tube windowInside firstInside lastInside
    firstDeeper lastDeeper first last
  let value := periodChordReading height grid spatial a b
  let tangent := (lastTime - firstTime) * contactClockConnection piece height grid a
  let sample := contactChordConnection piece height grid firstTime lastTime firstPivot lastPivot
  have readback : contactConnectionAlong height grid a (b - a) = sample := by
    unfold sample contactChordConnection
    rfl
  rw [readback] at moving
  change Fraction.abs (value - tangent) ≤ _
  rw [show value - tangent = (value - sample) + (sample - tangent) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct moving frozen)

end Purelib.Geometry.Surfaces.Implicit.Graph
