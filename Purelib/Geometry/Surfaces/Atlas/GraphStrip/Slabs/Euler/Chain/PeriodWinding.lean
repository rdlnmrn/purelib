module

import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodReading
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Clearance
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Boundary
import Purelib.Geometry.Plane.Metric.Field.Denominator
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Corner
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Jet
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side.Floor
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Expression
import Purelib.RationalFunctions.Multivariate.Composition.Denominator
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Calibration of the original metric's finite boundary winding -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.RationalFunctions.Curve.Canonical
open Prepared (DirectionClearances UncutAngular)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
variable {checked : Prepared strip cuts depth} {metric : Field} {grid : QuarterPeriod.Quadrature}
variable {saved : PeriodEulerSources checked metric grid}

open Boundary.Frame (ClockFloor)

/-- The original denominator-clearing scale transfers genuine quotient floors to its retained polynomial pair. -/
private def clearanceOfQuotient {curve : RationalCurve} (direction : TurnPrepared curve 0 1)
    (proper : direction.edge.start < direction.edge.stop)
    (denominator : ClockFloor (fun time => (curve.denominatorAt time).normSq))
    (position : ClockFloor (fun time => (direction.position 1 time).norm)) :
    Certificate direction.edge.realPart direction.edge.imagPart (directionInterval direction.edge proper) := by
  let floor := denominator.square.mul position
  refine ⟨floor.val, floor.property.1, ?_⟩
  intro time inside
  change direction.edge.start ≤ time ∧ time ≤ direction.edge.stop at inside
  rw [direction.edge_start, direction.edge_stop] at inside
  obtain ⟨lo, hi⟩ := inside
  have defined : curve.denominatorAt time ≠ 0 := by
    intro zero
    have bound := denominator.property.2 time lo hi
    change denominator.val ≤ (curve.denominatorAt time).normSq at bound
    rw [zero, show (0 : Canonical).normSq = 0 by decide +kernel] at bound
    exact lt_irrefl _ (denominator.property.1.trans_le bound)
  have scaled := direction.value_eq 1 time defined
  have real := congrArg Pair.re scaled
  have imag := congrArg Pair.im scaled
  change direction.edge.realPart.eval time = _ at real
  change direction.edge.imagPart.eval time = _ at imag
  rw [real, imag]
  apply (floor.property.2 time lo hi).trans_eq
  dsimp only [Pair.scale, Pair.norm]
  ring1

/-- The two original position coordinates determine the actual native tangent denominator floor. -/
private def tangentDenominator (checked : Prepared strip cuts depth) (side : Index) :
    let native := (ofSlab checked.uncut checked.uncutCell).get side
    ClockFloor (fun time => (native.differential.tangentCurve.denominatorAt time).normSq) := by
  let native := (ofSlab checked.uncut checked.uncutCell).get side
  let first := Side.uncutImageDenominatorFloor checked side 0
  let last := Side.uncutImageDenominatorFloor checked side 1
  let original : ClockFloor (fun time => (native.curve.denominatorAt time).normSq) :=
    ⟨first.val * last.val, Arithmetic.mul_pos_direct first.property.1 last.property.1, fun time lo hi =>
      native.line.denominator_sq_lower time first.val last.val first.property.1.le last.property.1.le
        (first.property.2 time lo hi) (last.property.2 time lo hi)⟩
  exact original.square.transfer fun time _ _ => by
    rw [native.differential.tangentCurve_denominatorAt, Canonical.normSq_mul, pow_two]

/-- The original physical positions of sides and corners have explicit coordinate denominator floors. -/
private def positionDenominator (checked : Prepared strip cuts depth) (item : Sum Index Index)
    (coordinate : Fin 2) :
    let chart := checked.uncut.slabs.stripAt checked.uncutCell
    ClockFloor (fun time => (environment (Frame.position chart item) coordinate).denominator.eval
      (environment (⟨time, 0⟩ : Point Rational)) ^ 2) := by
  let chart := checked.uncut.slabs.stripAt checked.uncutCell
  cases item with
  | inl side =>
    change ClockFloor (fun time => (environment (Frame.position chart (.inl side)) coordinate).denominator.eval
      (environment (⟨time, 0⟩ : Point Rational)) ^ 2)
    rw [Frame.position_side]
    exact Side.uncutImageDenominatorFloor checked side coordinate
  | inr side =>
    refine ⟨1, by decide +kernel, fun time _ _ => ?_⟩
    dsimp only
    rw [Frame.position_corner_denominator, Sparse.eval_constant]
    decide +kernel

/-- The positive determinant and original coefficient domains control the literal period scale denominator. -/
private def PeriodFrame.scaleDenominator (saved : PeriodFrame checked metric grid (grid.read 1))
    (admission : MetricAdmission strip metric) : Field.DenominatorFloor strip.Contains saved.density := by
  let determinant := admission.determinantDenominator
  let density := grid.densityExpressionDenominatorFloor metric.determinant admission.determinantLower determinant.val
    admission.determinant.property.1 determinant.property.1
  refine ⟨density.val, density.property.1, ?_⟩
  intro point inside
  let expressions := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
  have read := expressions.determinant_eval point (admission.defined point inside)
  rw [expressions.determinant_eq] at read
  have valueBound := (admission.determinant.property.2 point inside).trans_eq read.symm
  have lower := density.property.2 (environment point) valueBound (determinant.property.2 point inside)
  change density.val ≤ saved.density.denominator.eval (environment point) ^ 2
  rw [saved.density_eq]
  change density.val ≤ (Sparse.mul (Sparse.constant 1) (grid.densityExpression metric.determinant).denominator).eval
    (environment point) ^ 2
  rw [Sparse.eval_mul, Sparse.eval_constant, one_mul]
  exact lower

/-- Compose an original coefficient floor with the original side or corner position. -/
private def alongDenominator (checked : Prepared strip cuts depth) (item : Sum Index Index)
    (coefficient : RationalFunction 2) (floor : Field.DenominatorFloor strip.Contains coefficient) :
    let chart := checked.uncut.slabs.stripAt checked.uncutCell
    let position := Frame.position chart item
    ClockFloor (fun time => (coefficient.compose (environment position)).denominator.eval
      (environment (⟨time, 0⟩ : Point Rational)) ^ 2) := by
  let chart := checked.uncut.slabs.stripAt checked.uncutCell
  let position := Frame.position chart item
  let floors := positionDenominator checked item
  let regular := checked.uncut.regularAt checked.uncutCell
  let coordinateFloor (axis : Fin 2) := (floors axis).val
  have positive (axis : Fin 2) : 0 < coordinateFloor axis := (floors axis).property.1
  refine ⟨coefficient.compositionDenominatorFloor coordinateFloor floor.val,
    coefficient.compositionDenominatorFloor_pos _ _ positive floor.property.1, ?_⟩
  intro time lo hi
  let point : Point Rational := ⟨time, 0⟩
  have defined := Frame.position_defined regular item time lo hi
  have original := checked.uncut_contains _ (Frame.position_mem regular item time lo hi)
  apply coefficient.compositionDenominatorFloor_le (environment position) (environment point) _ _
    (position.coordinate_defined point defined) positive (fun axis => (floors axis).property.2 time lo hi)
    floor.property.1
  exact (floor.property.2 _ original).trans_eq (congrArg (fun value : Rational => value ^ 2)
    (Sparse.eval_congr _ _ _ (position.coordinate_eval point)))

/-- Each coefficient of the physical triangular frame has its original denominator floor along a direction. -/
private def frameDenominators (saved : PeriodFrame checked metric grid (grid.read 1))
    (admission : MetricAdmission strip metric) (scale : Field.DenominatorFloor strip.Contains saved.density)
    (item : Sum Index Index) :
    let coefficients := (saved.frame.frame.get item).coefficients
    ClockFloor (fun time => coefficients.a.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2) ×
      ClockFloor (fun time => coefficients.b.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2) ×
      ClockFloor (fun time => coefficients.c.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2) ×
      ClockFloor (fun time => coefficients.d.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2) := by
  let image := saved.frame.frame.get item
  let atTime (time : Rational) := environment (⟨time, 0⟩ : Point Rational)
  change ClockFloor (fun time => image.coefficients.a.denominator.eval (atTime time) ^ 2) ×
    ClockFloor (fun time => image.coefficients.b.denominator.eval (atTime time) ^ 2) ×
    ClockFloor (fun time => image.coefficients.c.denominator.eval (atTime time) ^ 2) ×
    ClockFloor (fun time => image.coefficients.d.denominator.eval (atTime time) ^ 2)
  rw [image.coefficients_eq, Frame.along_original]
  let zero : Field.DenominatorFloor strip.Contains (RationalFunction.constant 0) :=
    ⟨1, by decide +kernel, fun point _ => by
      change (1 : Rational) ≤ (Sparse.constant 1).eval (environment point) ^ 2
      rw [Sparse.eval_constant]
      decide +kernel⟩
  exact ⟨alongDenominator checked item metric.xx admission.xxDenominator,
    alongDenominator checked item metric.xy admission.xyDenominator,
    alongDenominator checked item _ zero, alongDenominator checked item saved.density scale⟩

/-- A row of the original matrix action retains the four literal denominator factors. -/
private def rowDenominator {a b x y : RationalFunction 2}
    (first : ClockFloor (fun time => a.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2))
    (last : ClockFloor (fun time => b.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2))
    (horizontal : ClockFloor (fun time => x.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2))
    (vertical : ClockFloor (fun time => y.denominator.eval (environment (⟨time, 0⟩ : Point Rational)) ^ 2)) :
    ClockFloor (fun time => ((a.mul x).add (b.mul y)).denominator.eval
      (environment (⟨time, 0⟩ : Point Rational)) ^ 2) :=
  (first.mul horizontal).mul (last.mul vertical) |>.transfer fun time _ _ => by
    dsimp only [RationalFunction.add, RationalFunction.mul]
    rw [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul, Fraction.Field.mul_pow_direct,
      Fraction.Field.mul_pow_direct, Fraction.Field.mul_pow_direct]

/-- The stationary corner has the original affine unit denominator. -/
private def nativeDenominator (checked : Prepared strip cuts depth) (item : Sum Index Index) :
    let geometry := ofSlab checked.uncut checked.uncutCell
    ClockFloor (fun time => ((Frame.curveAt geometry item).denominatorAt time).normSq) := by
  let geometry := ofSlab checked.uncut checked.uncutCell
  cases item with
  | inl side => exact tangentDenominator checked side
  | inr side =>
    refine ⟨1, by decide +kernel, ?_⟩
    intro time _ _
    change (1 : Rational) ≤ ((cornerCurve geometry side).denominatorAt time).normSq
    rw [cornerCurve_denominator]
    decide +kernel

/-- The original image quotient uses its retained position, coefficients and source denominator. -/
private def frameDenominator (saved : PeriodFrame checked metric grid (grid.read 1))
    (admission : MetricAdmission strip metric) (scale : Field.DenominatorFloor strip.Contains saved.density)
    (item : Sum Index Index) :
    let image := saved.frame.frame.get item
    ClockFloor (fun time => (image.action.horizontal.curve.denominatorAt time).normSq) := by
  let image := saved.frame.frame.get item
  let bounds := frameDenominators saved admission scale item
  let native := nativeDenominator checked item
  let coordinates := image.action.coordinates.val
  let coordinateFloor (axis : Fin 2) : ClockFloor (fun time => (environment coordinates axis).denominator.eval
      (environment (⟨time, 0⟩ : Point Rational)) ^ 2) :=
    native.square.transfer fun time _ _ => by
      change _ = (environment image.action.coordinates.val axis).denominator.eval
        (environment (⟨time, 0⟩ : Point Rational)) ^ 2
      rw [image.action.coordinates.property, TurnPrepared.rationalMap_denominator]
      rfl
  let horizontal := coordinateFloor 0
  let vertical := coordinateFloor 1
  let first := rowDenominator bounds.1 bounds.2.1 horizontal vertical
  let last := rowDenominator bounds.2.2.1 bounds.2.2.2 horizontal vertical
  refine ⟨first.val * last.val, Arithmetic.mul_pos_direct first.property.1 last.property.1, ?_⟩
  intro time lower upper
  exact image.action.horizontal.denominator_sq_lower time first.val last.val first.property.1.le last.property.1.le
    (first.property.2 time lower upper) (last.property.2 time lower upper)

/-- The original side width or height bounds its native tangent on the unit clock. -/
private def nativeTangentFloor {density : RationalFunction 2}
    (frame : Prepared.UncutFrame checked metric density) (side : Index) :
    ClockFloor (fun time => ((frame.sides side).position 1 time).norm) := by
  let chart := checked.uncut.slabs.stripAt checked.uncutCell
  let geometry := ofSlab checked.uncut checked.uncutCell
  let native := geometry.get side
  let regular := checked.uncut.regularAt checked.uncutCell
  let only := checked.uncutCell
  let proper := checked.uncut.slabs.interval_proper (checked.uncut.slabs.intervals[only.val]'only.isLt)
    (List.getElem_mem only.isLt)
  refine ⟨Side.tangentSquaredFloor chart side, Side.tangentSquaredFloor_pos regular proper side, ?_⟩
  intro time lo hi
  change Side.tangentSquaredFloor chart side ≤ ((frame.sides side).position 1 time).norm
  dsimp only [TurnPrepared.position, Pair.norm]
  rw [one_mul, native.differential.tangentCurve_point]
  exact (native.tangentSquaredFloor_le regular (RationalMap.Expressions.ofMap chart.forward) time lo hi).trans_eq
    (by ring1)

/-- The original invertible triangular frame preserves a positive rational tangent floor. -/
private def PeriodFrame.sideFloor (saved : PeriodFrame checked metric grid (grid.read 1))
    (side : Index) (native : ClockFloor (fun time => ((saved.frame.sides side).position 1 time).norm)) :
    ClockFloor (fun time => ((saved.frame.frame.get (.inl side)).direction.position 1 time).norm) := by
  let chart := checked.uncut.slabs.stripAt checked.uncutCell
  let geometry := ofSlab checked.uncut checked.uncutCell
  let image := saved.frame.frame.get (.inl side)
  let regular := checked.uncut.regularAt checked.uncutCell
  let first := saved.bounds.first
  let last := saved.bounds.densityFloor
  let mixed := saved.bounds.mixedSquared
  let divisor := 2 * last ^ 2 + 2 * mixed + first ^ 2
  have firstPositive := saved.bounds.firstPositive
  have lastPositive := saved.bounds.densityPositive
  have mixedNonnegative := saved.bounds.mixedNonnegative
  have firstSquare := Arithmetic.pow_pos_direct firstPositive 2
  have lastSquare := Arithmetic.pow_pos_direct lastPositive 2
  have divisorPositive : 0 < divisor := by
    apply Arithmetic.add_pos_of_nonneg_of_pos_direct _ firstSquare
    exact (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) lastSquare.le)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) mixedNonnegative))
  let floor := first ^ 2 * last ^ 2 * native.val / divisor
  have floorPositive := Field.div_pos_direct
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct firstSquare lastSquare) native.property.1)
    divisorPositive
  refine ⟨floor, floorPositive, ?_⟩
  intro time lo hi
  let position := Frame.position chart (.inl side)
  let point := position.eval ⟨time, 0⟩
  have inside : strip.Contains point := checked.uncut_contains _ (Frame.position_mem regular (.inl side) time lo hi)
  let source := saved.frame.sides side
  let vector := source.chartPoint time
  let matrix := Matrix.RationalFunctions.eval (environment point)
    (DeterminantFactor.frameExpressions metric saved.density)
  have triangular : matrix.c = 0 := RationalFunction.eval_constant _ _
  let original := (geometry.get side).differential.tangentCurve_defined time
    ((geometry.get side).defined regular time lo hi)
  have reading := image.point_of_domains time original (Frame.position_defined regular (.inl side) time lo hi)
    (saved.bounds.admitted _ inside) (saved.defined _ inside)
  have entry := saved.bounds.bounds point inside
  have nativeBound : native.val ≤ vector.x ^ 2 + vector.y ^ 2 :=
    (native.property.2 time lo hi).trans_eq (by
      dsimp only [vector, TurnPrepared.chartPoint, TurnPrepared.position, Pair.norm]
      ring1)
  have paid := Point.Vector.triangular_normSq_lower matrix vector first last mixed native.val
    firstPositive lastPositive mixedNonnegative triangular entry.1 entry.2.1 entry.2.2 nativeBound
  let direction := Point.Vector.transform matrix vector
  have readback : image.action.horizontal.curve.point time = ⟨direction.x, direction.y⟩ := reading.2
  change floor ≤ (image.direction.position 1 time).norm
  dsimp only [TurnPrepared.position, Pair.norm]
  rw [readback]
  change floor ≤ direction.x * direction.x + 1 * direction.y * direction.y
  exact paid.trans_eq (by ring1)

/-- The incoming and outgoing endpoint rays bound their fixed original corner direction. -/
private def PeriodFrame.cornerFloor (saved : PeriodFrame checked metric grid (grid.read 1)) (side : Index) :
    ClockFloor (fun time => ((saved.frame.frame.get (.inr side)).direction.position 1 time).norm) := by
  let chart := checked.uncut.slabs.stripAt checked.uncutCell
  let geometry := ofSlab checked.uncut checked.uncutCell
  let regular := checked.uncut.regularAt checked.uncutCell
  let only := checked.uncutCell
  let proper := checked.uncut.slabs.interval_proper (checked.uncut.slabs.intervals[only.val]'only.isLt)
    (List.getElem_mem only.isLt)
  let expressions := RationalMap.Expressions.ofMap chart.forward
  let vertex := (Boundary.image chart side).eval ⟨1, 0⟩
  have inside : strip.Contains vertex := checked.uncut_contains _
    (Side.image_mem regular 1 (by decide +kernel) (Basic.le_refl _))
  have admitted := saved.bounds.admitted vertex inside
  have scalePositive := saved.bounds.densityPositive.trans_le (saved.bounds.bounds vertex inside).2.1
  let floor := Frame.cornerNormFloor metric saved.density geometry side
  have positive := Frame.cornerNormFloor_positive metric saved.density geometry regular proper expressions side
    admitted scalePositive
  exact ⟨floor, positive, fun time lo hi => saved.frame.frame.cornerNormFloor_le regular proper expressions side
    time lo hi admitted (saved.defined vertex inside)⟩

/-- Compute the original native and framed direction clearances from the checked strip and metric.

Width and endpoint height bound native side tangents, and the triangular
frame and corner endpoints bound the corresponding framed directions.
The resulting scanner certificates use the original denominator-cleared
paths, with their exact positive scaling factors.
-/
@[noinline] public def PeriodFrame.directionClearances (saved : PeriodFrame checked metric grid (grid.read 1))
    (admission : MetricAdmission strip metric) : DirectionClearances saved.frame :=
  let scale := saved.scaleDenominator admission
  let native := Purelib.Data.Vector.DependentVector.ofFn (nativeTangentFloor saved.frame)
  ⟨fun side => clearanceOfQuotient (saved.frame.sides side) (Side.direction_proper _)
      (tangentDenominator checked side) (native.get side),
    fun item => match item with
      | .inl side =>
        let image := saved.frame.frame.get (.inl side)
        clearanceOfQuotient image.direction image.proper (frameDenominator saved admission scale (.inl side))
          (saved.sideFloor side (native.get side))
      | .inr side =>
        let image := saved.frame.frame.get (.inr side)
        clearanceOfQuotient image.direction image.proper (frameDenominator saved admission scale (.inr side))
          (saved.cornerFloor side)⟩

/-- Scan and compare the retained period frame using checked floors for its actual rays. -/
@[noinline] public def PeriodFrame.angularOfClearances (saved : PeriodFrame checked metric grid (grid.read 1))
    (clearances : DirectionClearances saved.frame) : UncutAngular saved.frame 1 :=
  let whole := checked.uncut
  let only := checked.uncutCell
  let chart := whole.slabs.stripAt only
  let proper := whole.slabs.interval_proper (whole.slabs.intervals[only.val]'only.isLt) (List.getElem_mem only.isLt)
  have positive : (0 : Rational) < 1 := by decide +kernel
  let scans := saved.frame.frame.scanClearances positive (whole.regularAt only) proper
    (RationalMap.Expressions.ofMap chart.forward) clearances.native clearances.framed
  saved.frame.angularOfScans positive saved.defined saved.bounds scans

namespace PeriodEulerSamples

/-- Transfer the two component errors and the geometric winding errors to the raw boundary units.

The smooth and corner approximations are compared separately to the
original weighted readings. The remaining terms compare their common
framed word with the Euclidean period. The original quarter calibration
is used exactly once to put the discrepancy in raw period units.
-/
public theorem winding_error_le (samples : PeriodEulerSamples saved) (smooth corner geometric tolerance : Rational)
    (angleError : Fraction.abs (samples.angular / grid.read 1 - smooth) ≤ tolerance / 8)
    (cornerError : Fraction.abs (samples.corner / grid.read 1 - corner) ≤ tolerance / 8)
    (clockError : Fraction.abs (smooth + corner - geometric) ≤ tolerance / 8)
    (periodError : Fraction.abs (geometric - 4 * grid.read 1) ≤ tolerance / 8) :
    Fraction.abs (samples.angular + samples.corner -
      (checked.slabs.triangulation.eulerCharacteristic : Rational) * grid.fullTurnDenominator) ≤ tolerance := by
  let quarter := grid.read 1
  let first := samples.angular / quarter - smooth
  let second := samples.corner / quarter - corner
  let third := smooth + corner - geometric
  let fourth := geometric - 4 * quarter
  have quarterPositive := (show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one
  have alpha : samples.angular / quarter * quarter = samples.angular :=
    Fraction.Field.div_mul_cancel_of_ne _ _ quarterPositive.ne'
  have beta : samples.corner / quarter * quarter = samples.corner :=
    Fraction.Field.div_mul_cancel_of_ne _ _ quarterPositive.ne'
  rw [checked.slabs.eulerCharacteristic]
  change Fraction.abs (samples.angular + samples.corner - 1 * (4 * quarter ^ 2)) ≤ tolerance
  have raw : samples.angular + samples.corner - 1 * (4 * quarter ^ 2) =
      ((first + second) + (third + fourth)) * quarter := by
    unfold first second third fourth
    calc
      _ = samples.angular + samples.corner - 4 * quarter ^ 2 := by ring1
      _ = samples.angular / quarter * quarter + samples.corner / quarter * quarter - 4 * quarter ^ 2 := by
        rw [alpha, beta]
      _ = _ := by ring1
  rw [raw, abs_mul_direct, abs_of_nonnegative quarterPositive.le]
  have paired :=
    (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
      ((abs_add_le_direct first second).trans (Arithmetic.add_le_add_direct angleError cornerError))
      ((abs_add_le_direct third fourth).trans (Arithmetic.add_le_add_direct clockError periodError)))
  calc
    _ ≤ Fraction.abs ((first + second) + (third + fourth)) * 2 :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct grid.read_one_le_two (Arithmetic.abs_nonneg_direct _)
    _ ≤ ((tolerance / 8 + tolerance / 8) + (tolerance / 8 + tolerance / 8)) * 2 :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct paired (by decide +kernel)
    _ = tolerance := by
      calc
        _ = tolerance * (8 * (8 : Rational)⁻¹) := by
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          ring1
        _ = _ := by rw [show 8 * (8 : Rational)⁻¹ = 1 by decide +kernel, Fraction.Field.mul_one_direct]

end PeriodEulerSamples

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
