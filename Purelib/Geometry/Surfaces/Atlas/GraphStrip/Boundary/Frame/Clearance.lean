module

public import Purelib.Geometry.Plane.Metric.Field.Angular
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Period
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodFrame
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.RationalFunctions.Multivariate.Composition.Denominator
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Cleared direction scans of an original rational unit clock and its calibrated image -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Field (DeterminantFactor)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (calibratedDensity calibratedDensity_readings)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Partition (Interval)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

variable {metric : Field} {domain : Point Rational → Prop}

/-- A positive lower bound on an actual scalar reading along the retained unit clock. -/
public abbrev ClockFloor (read : Rational → Rational) :=
  {floor : Rational // 0 < floor ∧ ∀ time, 0 ≤ time → time ≤ 1 → floor ≤ read time}

/-- Multiply original positive clock floors using their exact pointwise readbacks. -/
public def ClockFloor.mul {first last : Rational → Rational} (a : ClockFloor first) (b : ClockFloor last) :
    ClockFloor (fun time => first time * last time) :=
  ⟨a.val * b.val, Arithmetic.mul_pos_direct a.property.1 b.property.1, fun time lo hi =>
    Arithmetic.mul_le_mul_direct (a.property.2 time lo hi) (b.property.2 time lo hi) b.property.1.le
      (a.property.1.le.trans (a.property.2 time lo hi))⟩

/-- Square the original positive clock floor. -/
public def ClockFloor.square {read : Rational → Rational} (floor : ClockFloor read) :
    ClockFloor (fun time => read time ^ 2) :=
  ⟨floor.val ^ 2, Arithmetic.pow_pos_direct floor.property.1 2, fun time lo hi =>
    Arithmetic.pow_le_pow_direct floor.property.1.le (floor.property.2 time lo hi) 2⟩

/-- Adopt a floor of the same pointwise reading on this original clock. -/
public def ClockFloor.transfer {first last : Rational → Rational} (floor : ClockFloor first)
    (equal : ∀ time, 0 ≤ time → time ≤ 1 → first time = last time) : ClockFloor last :=
  ⟨floor.val, floor.property.1, fun time lo hi => (floor.property.2 time lo hi).trans_eq (equal time lo hi)⟩

/-- The retained unit quotient constructs its own clearance from its original denominator and norm. -/
public def clearance {curve : RationalCurve} (direction : TurnPrepared curve 0 1)
    (proper : direction.edge.start < direction.edge.stop)
    (denominator : ClockFloor (fun time => (curve.denominatorAt time).normSq))
    (norm : ClockFloor (fun time => (curve.point time).normSq)) :
    Certificate direction.edge.realPart direction.edge.imagPart (Boundary.directionInterval direction.edge proper) :=
  let unit (time : Rational) (inside : (Boundary.directionInterval direction.edge proper).Contains time) :
      0 ≤ time ∧ time ≤ 1 := by
    change direction.edge.start ≤ time ∧ time ≤ direction.edge.stop at inside
    rwa [direction.edge_start, direction.edge_stop] at inside
  direction.clearance _ denominator.val norm.val denominator.property.1 norm.property.1
    (fun time inside zero => by
      have paid := denominator.property.2 time (unit time inside).1 (unit time inside).2
      change denominator.val ≤ (curve.denominatorAt time).normSq at paid
      rw [zero, Canonical.normSq_zero] at paid
      exact (denominator.property.1.trans_le paid).false)
    (fun time inside => denominator.property.2 time (unit time inside).1 (unit time inside).2)
    (fun time inside => norm.property.2 time (unit time inside).1 (unit time inside).2)

/-- The original normalized density retains its actual polynomial denominator square bound. -/
private def densityDenominator (admission : metric.Admission domain) (grid : Quadrature) :
    Field.DenominatorFloor domain (calibratedDensity metric grid (grid.read 1)) := by
  let determinant := admission.determinantDenominator
  let density := grid.densityExpressionDenominatorFloor metric.determinant admission.determinantLower determinant.val
    admission.determinant.property.1 determinant.property.1
  refine ⟨density.val, density.property.1, ?_⟩
  intro point inside
  let connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
  have read := connection.determinant_eval point (admission.defined point inside)
  rw [connection.determinant_eq] at read
  have valueBound := (admission.determinant.property.2 point inside).trans_eq read.symm
  have lower := density.property.2 (environment point) valueBound (determinant.property.2 point inside)
  change density.val ≤ (Sparse.mul (Sparse.constant 1) (grid.densityExpression metric.determinant).denominator).eval
    (environment point) ^ 2
  rw [Sparse.eval_mul, Sparse.eval_constant, Fraction.Field.one_mul]
  exact lower

/-- Compose an original metric coefficient floor with the actual retained edge map. -/
private def alongDenominator {position : RationalMap}
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → position.Defined ⟨time, 0⟩)
    (within : ∀ time : Rational, 0 ≤ time → time ≤ 1 → domain (position.eval ⟨time, 0⟩))
    (floors : ∀ axis : Fin 2, ClockFloor (fun time => (environment position axis).denominator.eval
      (environment (⟨time, 0⟩ : Point Rational)) ^ 2))
    (coefficient : RationalFunction 2) (floor : Field.DenominatorFloor domain coefficient) :
    ClockFloor (fun time => (coefficient.compose (environment position)).denominator.eval
      (environment (⟨time, 0⟩ : Point Rational)) ^ 2) := by
  let coordinateFloor (axis : Fin 2) := (floors axis).val
  have positive (axis : Fin 2) : 0 < coordinateFloor axis := (floors axis).property.1
  refine ⟨coefficient.compositionDenominatorFloor coordinateFloor floor.val,
    coefficient.compositionDenominatorFloor_pos _ _ positive floor.property.1, ?_⟩
  intro time lo hi
  let point : Point Rational := ⟨time, 0⟩
  apply coefficient.compositionDenominatorFloor_le (environment position) (environment point) _ _
    (position.coordinate_defined point (defined time lo hi)) positive (fun axis => (floors axis).property.2 time lo hi)
    floor.property.1
  exact (floor.property.2 _ (within time lo hi)).trans_eq
    (congrArg (fun value : Rational => value ^ 2) (Sparse.eval_congr _ _ _ (position.coordinate_eval point)))

/-- The actual coframe row operations retain their original four quotient-denominator factors. -/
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

/-- The actual retained image denominator combines its original source with all original coframe factors. -/
private def frameDenominator {curve : RationalCurve} {sourceCurve : TurnPrepared curve 0 1}
    {position : RationalMap} (admission : metric.Admission domain) (grid : Quadrature)
    (image : Image metric (calibratedDensity metric grid (grid.read 1)) position sourceCurve)
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → position.Defined ⟨time, 0⟩)
    (within : ∀ time : Rational, 0 ≤ time → time ≤ 1 → domain (position.eval ⟨time, 0⟩))
    (positionFloors : ∀ axis : Fin 2, ClockFloor (fun time => (environment position axis).denominator.eval
      (environment (⟨time, 0⟩ : Point Rational)) ^ 2))
    (native : ClockFloor (fun time => (curve.denominatorAt time).normSq)) :
    ClockFloor (fun time => (image.action.horizontal.curve.denominatorAt time).normSq) := by
  let density := calibratedDensity metric grid (grid.read 1)
  let atTime (time : Rational) := environment (⟨time, 0⟩ : Point Rational)
  let source := image.action.coordinates.val
  let coefficient := image.coefficients
  let zero : Field.DenominatorFloor domain (RationalFunction.constant 0) :=
    ⟨1, by decide +kernel, fun point _ => by
      change (1 : Rational) ≤ (Sparse.constant 1).eval (environment point) ^ 2
      rw [Sparse.eval_constant]
      decide +kernel⟩
  let coefficients :
      ClockFloor (fun time => coefficient.a.denominator.eval (atTime time) ^ 2) ×
      ClockFloor (fun time => coefficient.b.denominator.eval (atTime time) ^ 2) ×
      ClockFloor (fun time => coefficient.c.denominator.eval (atTime time) ^ 2) ×
      ClockFloor (fun time => coefficient.d.denominator.eval (atTime time) ^ 2) := by
    unfold coefficient
    rw [image.coefficients_eq, along_original]
    exact ⟨alongDenominator defined within positionFloors metric.xx admission.xxDenominator,
      alongDenominator defined within positionFloors metric.xy admission.xyDenominator,
      alongDenominator defined within positionFloors _ zero,
      alongDenominator defined within positionFloors density (densityDenominator admission grid)⟩
  let coordinateFloor (axis : Fin 2) : ClockFloor (fun time => (environment source axis).denominator.eval
      (atTime time) ^ 2) :=
    native.square.transfer fun time _ _ => by
      change _ = (environment image.action.coordinates.val axis).denominator.eval (atTime time) ^ 2
      rw [image.action.coordinates.property, TurnPrepared.rationalMap_denominator]
      rfl
  let horizontal := coordinateFloor 0
  let vertical := coordinateFloor 1
  let first := rowDenominator coefficients.1 coefficients.2.1 horizontal vertical
  let last := rowDenominator coefficients.2.2.1 coefficients.2.2.2 horizontal vertical
  exact ⟨first.val * last.val, Arithmetic.mul_pos_direct first.property.1 last.property.1, fun time lo hi =>
    image.action.horizontal.denominator_sq_lower time first.val last.val first.property.1.le last.property.1.le
      (first.property.2 time lo hi) (last.property.2 time lo hi)⟩

/-- The genuine calibrated triangular map sends the original edge's velocity floor to a positive image floor. -/
private def frameNorm {curve : RationalCurve} {sourceCurve : TurnPrepared curve 0 1}
    {position : RationalMap} {admission : metric.Admission domain}
    (ceilings : admission.AngularCeilings) (grid : Quadrature)
    (image : Image metric (calibratedDensity metric grid (grid.read 1)) position sourceCurve)
    (interval : Interval.Bounds) (domainPositive : 0 < interval.lower) (containsOne : interval.Contains 1)
    (covered : ∀ point, domain point → interval.Contains (metric.formAt point).determinant)
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → position.Defined ⟨time, 0⟩)
    (within : ∀ time : Rational, 0 ≤ time → time ≤ 1 → domain (position.eval ⟨time, 0⟩))
    (nativeDenominator : ClockFloor (fun time => (curve.denominatorAt time).normSq))
    (nativeNorm : ClockFloor (fun time => (curve.point time).normSq)) :
    ClockFloor (fun time => (image.action.horizontal.curve.point time).normSq) := by
  let first := admission.firstLower
  let last := PeriodFrame.calibratedScaleFloor interval
  let mixed := ceilings.row ^ 2
  let divisor := 2 * last ^ 2 + 2 * mixed + first ^ 2
  let floor := first ^ 2 * last ^ 2 * nativeNorm.val / divisor
  have firstPositive := admission.first.property.1
  have lastPositive : 0 < last := (PeriodFrame.calibratedScale_bounds grid interval domainPositive containsOne
    containsOne).1
  have mixedNonnegative : 0 ≤ mixed := Arithmetic.sq_nonneg_direct _
  have firstSquare := Arithmetic.pow_pos_direct firstPositive 2
  have lastSquare := Arithmetic.pow_pos_direct lastPositive 2
  have divisorPositive : 0 < divisor := by
    apply Arithmetic.add_pos_of_nonneg_of_pos_direct _ firstSquare
    exact (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) lastSquare.le)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) mixedNonnegative))
  refine ⟨floor, Fraction.Order.Field.div_pos_direct
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct firstSquare lastSquare) nativeNorm.property.1)
    divisorPositive, ?_⟩
  intro time lo hi
  let point := position.eval ⟨time, 0⟩
  let density := calibratedDensity metric grid (grid.read 1)
  let matrix := Matrix.RationalFunctions.eval (environment point) (DeterminantFactor.frameExpressions metric density)
  let velocity := sourceCurve.chartPoint time
  let connection := Connection.Expressions.ofPartials (Field.Expressions.ofMetric metric)
  have inside := within time lo hi
  have admitted := admission.admitted point inside
  let data := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) point admitted
  have scale := calibratedDensity_readings connection grid (grid.read 1) point admitted 0
  have triangular : matrix.c = 0 := RationalFunction.eval_constant _ _
  have firstBound : first ≤ matrix.a := admission.first.property.2 point inside
  have scaleRead : matrix.d = grid.density (metric.formAt point).determinant / grid.read 1 := by
    change density.eval (environment point) = _
    rw [scale.2.1, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have lastBound : last ≤ matrix.d := by
    rw [scaleRead]
    exact (PeriodFrame.calibratedScale_bounds grid interval domainPositive containsOne (covered point inside)).2.1
  have mixedBound : matrix.b ^ 2 ≤ mixed := by
    have absolute := (ceilings.paid data inside).1.2
    have bound := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) absolute 2
    rw [Bounds.Abs.abs_sq_direct] at bound
    exact bound
  have nativeBound : nativeNorm.val ≤ velocity.x ^ 2 + velocity.y ^ 2 := by
    have paid := nativeNorm.property.2 time lo hi
    exact paid.trans_eq (by dsimp only [velocity, TurnPrepared.chartPoint, Canonical.normSq]; ring1)
  have nativeDefined : curve.denominatorAt time ≠ 0 := by
    intro zero
    have paid := nativeDenominator.property.2 time lo hi
    change nativeDenominator.val ≤ (curve.denominatorAt time).normSq at paid
    rw [zero, Canonical.normSq_zero] at paid
    exact (nativeDenominator.property.1.trans_le paid).false
  have read := image.point_of_domains time nativeDefined (defined time lo hi) admitted scale.1
  have paid := Point.Vector.triangular_normSq_lower matrix velocity first last mixed nativeNorm.val
    firstPositive lastPositive mixedNonnegative triangular firstBound lastBound mixedBound nativeBound
  change floor ≤ (image.action.horizontal.curve.point time).normSq
  rw [read.2]
  exact paid.trans_eq (by dsimp only [Canonical.normSq]; ring1)

/-- Scan the actual calibrated coframe image from the original unit-clock floors.

The source position, exact native quotient, and all metric margins remain
inputs. This construction uses their actual cleared direction.
-/
@[noinline] public def Image.scan {curve : RationalCurve} {source : TurnPrepared curve 0 1}
    {position : RationalMap} {admission : metric.Admission domain}
    (ceilings : admission.AngularCeilings) (grid : Quadrature)
    (image : Image metric (calibratedDensity metric grid (grid.read 1)) position source)
    (interval : Interval.Bounds) (domainPositive : 0 < interval.lower) (containsOne : interval.Contains 1)
    (covered : ∀ point, domain point → interval.Contains (metric.formAt point).determinant)
    (defined : ∀ time : Rational, 0 ≤ time → time ≤ 1 → position.Defined ⟨time, 0⟩)
    (within : ∀ time : Rational, 0 ≤ time → time ≤ 1 → domain (position.eval ⟨time, 0⟩))
    (positionFloors : ∀ axis : Fin 2, ClockFloor (fun time => (environment position axis).denominator.eval
      (environment (⟨time, 0⟩ : Point Rational)) ^ 2))
    (nativeDenominator : ClockFloor (fun time => (curve.denominatorAt time).normSq))
    (nativeNorm : ClockFloor (fun time => (curve.point time).normSq)) :
    Comparison image.direction.edge 1 :=
  let denominator := frameDenominator admission grid image defined within positionFloors nativeDenominator
  let norm := frameNorm ceilings grid image interval domainPositive containsOne covered defined within
    nativeDenominator nativeNorm
  let paid := clearance image.direction image.proper denominator norm
  Comparison.scan image.direction.edge (by decide +kernel) image.proper paid

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
