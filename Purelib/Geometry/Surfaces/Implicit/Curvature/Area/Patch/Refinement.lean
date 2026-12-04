module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Variation
public import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Finite variation between original planar tags of an implicit graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_sq_direct abs_sub_comm_direct abs_mul_direct abs_of_nonnegative)
open Interval (Bounds)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Partition.Interval (taggedReading taggedReading_congr)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {equation : Sparse Rational 3} {ambient : Space.Box} {normal : Fin 3}
variable {first : DerivativeRanges equation ambient}

/-- The normal bracket width is an explicit rational function of its actual bisection depth. -/
private def widthAt (axis : Bounds) (depth : Nat) : Rational :=
  (1 / 2 : Rational) ^ depth * axis.width

/-- The original signed secants turn one planar cell and two bracket depths into an ambient radius.

Each transverse axis uses its original cell width. The normal axis adds
the two bracket residual widths and the original transverse secant
allowances, divided by the accepted normal margin.
-/
public def liftRadiusOfWidths (patch : Patch equation ambient normal) (widthX widthY : Rational)
    (firstDepth lastDepth : Nat) : Rational :=
  let axes := graphAxes normal
  let magnitude := fun coordinate => (patch.tests.secants coordinate).range.magnitude
  let firstWidth := widthAt (ambient.axis normal) firstDepth
  let lastWidth := widthAt (ambient.axis normal) lastDepth
  let normalGap := (magnitude normal * lastWidth + magnitude normal * firstWidth +
    (widthX * magnitude axes.t + widthY * magnitude axes.r)) / patch.orientation.margin
  max widthX (max widthY normalGap)

/-- Read the ambient lift radius using this original planar cell's exact two widths. -/
public abbrev liftRadius (patch : Patch equation ambient normal) (cell : Box) (firstDepth lastDepth : Nat) : Rational :=
  patch.liftRadiusOfWidths cell.widthX cell.widthY firstDepth lastDepth

/-- Increasing either supplied planar width increases the possible ambient gap. -/
public theorem liftRadiusOfWidths_mono (patch : Patch equation ambient normal)
    {x y X Y : Rational} (xBound : x ≤ X) (yBound : y ≤ Y) (firstDepth lastDepth : Nat) :
    patch.liftRadiusOfWidths x y firstDepth lastDepth ≤ patch.liftRadiusOfWidths X Y firstDepth lastDepth := by
  let axes := graphAxes normal
  let magnitude := fun coordinate => (patch.tests.secants coordinate).range.magnitude
  let firstWidth := widthAt (ambient.axis normal) firstDepth
  let lastWidth := widthAt (ambient.axis normal) lastDepth
  let residual := magnitude normal * lastWidth + magnitude normal * firstWidth
  have xPaid := Arithmetic.mul_le_mul_of_nonneg_right_direct xBound (patch.tests.secants axes.t).range.magnitude_nonneg
  have yPaid := Arithmetic.mul_le_mul_of_nonneg_right_direct yBound (patch.tests.secants axes.r).range.magnitude_nonneg
  have normalPaid :
      (residual + (x * magnitude axes.t + y * magnitude axes.r)) / patch.orientation.margin ≤
        (residual + (X * magnitude axes.t + Y * magnitude axes.r)) / patch.orientation.margin :=
    Field.divide_mono (Arithmetic.add_le_add_direct le_rfl (Arithmetic.add_le_add_direct xPaid yPaid))
      patch.orientation.margin_pos
  exact Basic.max_le ((xBound.trans (Basic.le_max_left _ _)))
    (Basic.max_le (yBound.trans ((Basic.le_max_left _ _).trans (Basic.le_max_right _ _)))
      (normalPaid.trans ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))))


/-- The computed ambient radius is nonnegative. -/
public theorem liftRadius_nonnegative (patch : Patch equation ambient normal) (cell : Box)
    (firstDepth lastDepth : Nat) : 0 ≤ patch.liftRadius cell firstDepth lastDepth :=
  cell.widthX_nonneg.trans (Basic.le_max_left _ _)

/-- Every original ambient coordinate gap is paid by the same radius of the common planar cell. -/
public theorem lift_abs_sub_le (patch : Patch equation ambient normal) {cell : Box}
    (refines : cell.Refines patch.parameterBox) {left right : Canonical}
    (leftInside : cell.Contains left) (rightInside : cell.Contains right)
    (leftDepth rightDepth : Nat) (coordinate : Fin 3) :
    Fraction.abs (patch.taggedLift leftDepth left coordinate - patch.taggedLift rightDepth right coordinate) ≤
      patch.liftRadius cell leftDepth rightDepth := by
  let axes := graphAxes normal
  let leftTag : Point Rational := ⟨left.re, left.im⟩
  let rightTag : Point Rational := ⟨right.re, right.im⟩
  let leftBase := (patch.parameterBox_contains left).mp (refines.contains leftInside)
  let rightBase := (patch.parameterBox_contains right).mp (refines.contains rightInside)
  let leftPoint := patch.liftAt leftTag leftBase leftDepth
  let rightPoint := patch.liftAt rightTag rightBase rightDepth
  let rightFiber := patch.fiber rightTag rightBase
  let rightClock := (patch.selectedBracket rightTag rightBase rightDepth).interval.lower
  let magnitude := fun coordinate => (patch.tests.secants coordinate).range.magnitude
  let leftResidual := magnitude normal * widthAt (ambient.axis normal) leftDepth
  let rightResidual := magnitude normal * widthAt (ambient.axis normal) rightDepth
  have leftSmall : Fraction.abs (equation.eval leftPoint) ≤ leftResidual := by
    have paid := patch.liftAt_residual leftTag leftBase leftDepth
    rw [patch.selectedBracket_width] at paid
    exact paid
  have rightSmall : Fraction.abs (equation.eval rightPoint) ≤ rightResidual := by
    have paid := patch.liftAt_residual rightTag rightBase rightDepth
    rw [patch.selectedBracket_width] at paid
    exact paid
  have rightClockIn : (ambient.axis normal).Contains rightClock := by
    have inside := (patch.liftAt_inside rightTag rightBase rightDepth) normal
    rw [patch.liftAt_height] at inside
    exact inside
  have rightSame : rightPoint = rightFiber.point rightClock :=
    patch.liftAt_eq_fiber rightTag rightBase rightDepth
  have normalPaid := abs_normalGap_le patch.tests.secants patch.orientation
    (patch.liftAt_inside leftTag leftBase leftDepth) rightClockIn leftSmall (rightSame ▸ rightSmall)
  have leftProjection := patch.liftAt_project leftTag leftBase leftDepth
  have rightProjection := patch.liftAt_project rightTag rightBase rightDepth
  have leftX : leftPoint axes.t = left.re := congrArg Point.x leftProjection
  have leftY : leftPoint axes.r = left.im := congrArg Point.y leftProjection
  have rightX : rightPoint axes.t = right.re := congrArg Point.x rightProjection
  have rightY : rightPoint axes.r = right.im := congrArg Point.y rightProjection
  have baseX : rightFiber.base axes.t = right.re := ite_eq_left rfl
  have baseY : rightFiber.base axes.r = right.im := ite_eq_right (Ne.symm (graphAxes_distinct normal).1)
  change Fraction.abs (rightClock - leftPoint normal) ≤ (rightResidual + leftResidual +
    (Fraction.abs (rightFiber.base axes.t - leftPoint axes.t) * magnitude axes.t +
      Fraction.abs (rightFiber.base axes.r - leftPoint axes.r) * magnitude axes.r)) / patch.orientation.margin
    at normalPaid
  rw [baseX, baseY, leftX, leftY] at normalPaid
  let xBounds : Bounds := ⟨cell.xLower, cell.xUpper, cell.x_valid⟩
  let yBounds : Bounds := ⟨cell.yLower, cell.yUpper, cell.y_valid⟩
  have xPaid : Fraction.abs (right.re - left.re) ≤ cell.widthX :=
    xBounds.abs_sub_le_width ⟨rightInside.1, rightInside.2.1⟩ ⟨leftInside.1, leftInside.2.1⟩
  have yPaid : Fraction.abs (right.im - left.im) ≤ cell.widthY :=
    yBounds.abs_sub_le_width ⟨rightInside.2.2.1, rightInside.2.2.2⟩ ⟨leftInside.2.2.1, leftInside.2.2.2⟩
  have xSlope := Arithmetic.mul_le_mul_of_nonneg_right_direct xPaid
    (patch.tests.secants axes.t).range.magnitude_nonneg
  have ySlope := Arithmetic.mul_le_mul_of_nonneg_right_direct yPaid
    (patch.tests.secants axes.r).range.magnitude_nonneg
  have normalGap : Fraction.abs (rightClock - leftPoint normal) ≤
      (rightResidual + leftResidual +
        (cell.widthX * magnitude axes.t + cell.widthY * magnitude axes.r)) / patch.orientation.margin :=
    normalPaid.trans (Field.divide_mono
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.add_le_add_direct xSlope ySlope))
      patch.orientation.margin_pos)
  rw [patch.taggedLift_eq leftDepth left (refines.contains leftInside),
    patch.taggedLift_eq rightDepth right (refines.contains rightInside), abs_sub_comm_direct]
  change Fraction.abs (rightPoint coordinate - leftPoint coordinate) ≤ _
  rcases graphAxes_complete normal coordinate with x | y | z
  · rw [x, leftX, rightX]
    exact xPaid.trans (Basic.le_max_left _ _)
  · rw [y, leftY, rightY]
    exact yPaid.trans ((Basic.le_max_left _ _).trans (Basic.le_max_right _ _))
  · rw [z]
    have clockRead : rightPoint normal = rightClock := patch.liftAt_height rightTag rightBase rightDepth
    rw [clockRead]
    exact normalGap.trans ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))

/-- The original compact curvature integrand has a uniform bound on one planar cell and auxiliary interval.

The two tags may retain different bisection depths. The displayed radius
comes from their common cell and the actual original normal-width
schedule, while the auxiliary term uses the supplied clock interval.
-/
public theorem taggedPeriodSource_difference_sq_le_of_cell (patch : Patch equation ambient normal)
    (jet : PolynomialJet first) (variation : PolynomialJet.PeriodVariation jet normal)
    {cell : Box} (refines : cell.Refines patch.parameterBox) {left right : Canonical}
    (leftInside : cell.Contains left) (rightInside : cell.Contains right) (leftDepth rightDepth : Nat)
    {times : Bounds} (timeLower : 0 ≤ times.lower) (timeUpper : times.upper ≤ 1)
    {leftTime rightTime : Rational} (leftTimeInside : times.Contains leftTime)
    (rightTimeInside : times.Contains rightTime) :
    ((patch.taggedPeriodSource jet leftDepth left).val leftTime -
      (patch.taggedPeriodSource jet rightDepth right).val rightTime) ^ 2 ≤
      variation.spatial * (patch.liftRadius cell leftDepth rightDepth) ^ 2 + variation.auxiliary * times.width ^ 2 := by
  let radius := patch.liftRadius cell leftDepth rightDepth
  have coordinates (coordinate : Fin 3) :
      (patch.taggedLift leftDepth left coordinate - patch.taggedLift rightDepth right coordinate) ^ 2 ≤ radius ^ 2 := by
    have paid := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
      (patch.lift_abs_sub_le refines leftInside rightInside leftDepth rightDepth coordinate) 2
    rw [abs_sq_direct] at paid
    exact paid
  have paid := patch.taggedPeriodSource_difference_sq_le jet variation leftDepth rightDepth left right
    (refines.contains leftInside) (refines.contains rightInside) leftTime rightTime (radius ^ 2)
    (timeLower.trans leftTimeInside.1) (leftTimeInside.2.trans timeUpper)
    (timeLower.trans rightTimeInside.1) (rightTimeInside.2.trans timeUpper)
    (Arithmetic.sq_nonneg_direct _) coordinates
  have timePaid := Interval.parameter_sub_sq_le_width_sq times leftTimeInside rightTimeInside
  exact paid.trans (Arithmetic.add_le_add_direct le_rfl
    (Arithmetic.mul_le_mul_of_nonneg_left_direct timePaid variation.auxiliary_nonnegative))

/-- Read the original normalized source via the same compact period samples at one original tag. -/
private theorem fullTurnSource_periodReading (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (grid : QuarterPeriod.Quadrature) (depth : Nat) (tag : Canonical) (inside : patch.parameterBox.Contains tag) :
    jet.fullTurnSource normal grid (patch.taggedLift depth) tag =
      taggedReading grid.cells (patch.taggedPeriodSource jet depth tag).val / grid.fullTurnDenominator := by
  rw [jet.fullTurnSource_eval, jet.fullTurnValue_periodReading]
  apply congrArg (fun value => value / grid.fullTurnDenominator)
  apply taggedReading_congr
  intro clock member
  exact ((patch.taggedPeriodSource jet depth tag).property clock.start inside).symm

/-- Compare two original normalized curvature samples using one retained auxiliary grid.

The threshold is paid in squared unnormalized units. The same quarter
weights and positive normalization turn it into the asserted signed
sample error, without extracting a rational root.
-/
public theorem fullTurnSource_abs_sub_le_of_cell (patch : Patch equation ambient normal)
    (jet : PolynomialJet first) (variation : PolynomialJet.PeriodVariation jet normal)
    (grid : QuarterPeriod.Quadrature)
    {cell : Box} (refines : cell.Refines patch.parameterBox) {left right : Canonical}
    (leftInside : cell.Contains left) (rightInside : cell.Contains right) (leftDepth rightDepth : Nat)
    {error : Rational} (nonnegative : 0 ≤ error)
    (paid : variation.spatial * (patch.liftRadius cell leftDepth rightDepth) ^ 2 ≤
      (grid.fullTurnDenominator * error) ^ 2) :
    Fraction.abs (jet.fullTurnSource normal grid (patch.taggedLift leftDepth) left -
      jet.fullTurnSource normal grid (patch.taggedLift rightDepth) right) ≤ error := by
  let denominator := grid.fullTurnDenominator
  have positive : 0 < denominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  let leftRead := (patch.taggedPeriodSource jet leftDepth left).val
  let rightRead := (patch.taggedPeriodSource jet rightDepth right).val
  have perClock (clock : Purelib.Integration.Partition.Interval) (member : clock ∈ grid.cells) :
      Fraction.abs (leftRead clock.start - rightRead clock.start) ≤ denominator * error := by
    let times : Bounds := ⟨clock.start, clock.start, le_rfl⟩
    have inside := (grid.contained member).1
    have equal : times.width ^ 2 = 0 := by
      change (clock.start - clock.start) ^ 2 = 0
      ring1
    have variation := patch.taggedPeriodSource_difference_sq_le_of_cell jet variation
      refines leftInside rightInside leftDepth rightDepth (times := times) inside.1 inside.2
      (leftTime := clock.start) (rightTime := clock.start) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    rw [equal, mul_zero, add_zero] at variation
    apply Arithmetic.nonnegative_le_of_sq_le_sq (Arithmetic.mul_nonneg_direct positive.le nonnegative)
    rw [abs_sq_direct]
    exact variation.trans paid
  have folded := grid.chain.weightedReading_sub_le grid.ordered
    (fun clock => leftRead clock.start) (fun clock => rightRead clock.start) perClock
  change Fraction.abs (taggedReading grid.cells leftRead - taggedReading grid.cells rightRead) ≤
    (1 - 0) * (denominator * error) at folded
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, one_mul] at folded
  rw [patch.fullTurnSource_periodReading jet grid leftDepth left (refines.contains leftInside),
    patch.fullTurnSource_periodReading jet grid rightDepth right (refines.contains rightInside)]
  let first := taggedReading grid.cells leftRead
  let last := taggedReading grid.cells rightRead
  change Fraction.abs (first / denominator - last / denominator) ≤ error
  have difference : first / denominator - last / denominator = (first - last) / denominator := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [difference, Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct,
    abs_of_nonnegative (Field.inv_pos_direct positive).le, ← Fraction.Field.div_eq_mul_inv_direct]
  exact (Field.div_le_iff_pos positive).mpr (folded.trans_eq (by ring1))

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
