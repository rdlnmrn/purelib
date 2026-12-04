module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation.Scaling
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring
public import Purelib.LinearAlgebra.Coordinates2.Matrix

/-! # Projective area comparison in an arbitrary original implicit transversal -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Rat.Bounds.Abs (abs_mul_direct abs_of_nonnegative abs_of_nonpositive abs_sq_direct)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The original corrected chart projects to the two horizontal coordinates with this signed scale. -/
public def projectionScale (gradient transversal first second : Vector3 Rational) : Rational :=
  Vector3.determinant first second transversal * gradient.s / gradient.dot transversal

/-- The signed scale is the determinant of the original corrected chart's horizontal coordinates. -/
public theorem projectionScale_eq_horizontal (gradient transversal first second : Vector3 Rational)
    (clock : gradient.dot transversal ≠ 0) :
    projectionScale gradient transversal first second =
      let x := Transversal.tangent gradient transversal first
      let y := Transversal.tangent gradient transversal second
      x.t * y.r - y.t * x.r := by
  have projection := congrArg Vector3.s (Transversal.cross_tangents gradient transversal first second clock)
  change _ = (transversal.dot (first.cross second) / gradient.dot transversal) * gradient.s at projection
  rw [Vector3.dot_comm transversal, Vector3.scalar_triple_product] at projection
  change projectionScale gradient transversal first second =
    ((Transversal.tangent gradient transversal first).cross (Transversal.tangent gradient transversal second)).s
  unfold projectionScale
  rw [projection, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The exact original area determinant uses the square of the horizontal projection scale. -/
public theorem transversalGram_eq_projectionScale (gradient transversal first second : Vector3 Rational)
    (regular : gradient.s ≠ 0) (clock : gradient.dot transversal ≠ 0) :
    (Transversal.gram gradient transversal first second).determinant =
      (projectionScale gradient transversal first second) ^ 2 *
        projectiveQuadrance (projectiveCoordinates gradient) := by
  rw [Transversal.gram_determinant _ _ _ _ clock, gradient_quadrance_eq gradient regular,
    graphGram_eq_projectiveQuadrance]
  unfold projectionScale
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The normalized Jacobian on an arbitrary original frame scales by its exact horizontal projection. -/
public theorem projectiveJacobian_eq_projectionScale (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (regular : gradient.s ≠ 0) (clock : gradient.dot transversal ≠ 0) :
    projectiveJacobian gradient transversal first second ambient =
      projectionScale gradient transversal first second * projectiveGraphJacobian gradient ambient := by
  let scaled := projectionScale gradient transversal first second
  let graph := projectiveGraphJacobian gradient ambient
  let volume := Vector3.determinant first second transversal
  let pivot := gradient.dot transversal
  let p := gradient.s
  have scaled_eq : scaled = (volume / pivot) * p := by
    unfold scaled projectionScale
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.pow_ne_zero_direct _ regular 3)
  calc
    _ = transversalNumerator gradient transversal first second ambient := projectiveJacobian_mul_cube _ _ _ _ _ regular
    _ = Graph.pairing ambient.adjugate gradient gradient * (volume / pivot) :=
      transversalNumerator_eq _ _ _ _ _ clock
    _ = (graph * p ^ 4) * (volume / pivot) := by
      rw [projectiveGraphJacobian_mul_four gradient ambient regular]
    _ = _ := by
      change _ = (scaled * graph) * p ^ 3
      rw [scaled_eq]
      ring1

/-- The outward projective Jacobian accounts for the target chart's chosen hemisphere. -/
public def outwardProjectiveJacobian (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) : Rational :=
  Fraction.abs (projectionScale gradient transversal first second) * projectiveGraphJacobian gradient ambient

/-- For a positive original face frame, the lower projective hemisphere reverses target chart orientation. -/
public theorem outwardProjectiveJacobian_eq (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) (regular : gradient.s ≠ 0) (clock : 0 < gradient.dot transversal)
    (frame : 0 < Vector3.determinant first second transversal) :
    outwardProjectiveJacobian gradient transversal first second ambient =
      if 0 < gradient.s then projectiveJacobian gradient transversal first second ambient
      else -projectiveJacobian gradient transversal first second ambient := by
  let scale := projectionScale gradient transversal first second
  let graph := projectiveGraphJacobian gradient ambient
  rw [projectiveJacobian_eq_projectionScale _ _ _ _ _ regular clock.ne']
  change Fraction.abs scale * graph = if 0 < gradient.s then scale * graph else -(scale * graph)
  by_cases upper : 0 < gradient.s
  · have positive : 0 < scale := Field.div_pos_direct (Arithmetic.mul_pos_direct frame upper) clock
    rw [ite_eq_left upper, abs_of_nonnegative positive.le]
  · have negative : gradient.s ≤ 0 := Arithmetic.le_of_not_gt_direct upper
    have scaleNonpositive : scale ≤ 0 := by
      apply (Field.div_le_iff_pos clock).mpr
      exact (Arithmetic.mul_le_mul_of_nonneg_left_direct negative frame.le).trans_eq (by ring1)
    rw [ite_eq_right upper, abs_of_nonpositive scaleNonpositive]
    ring1

/-- Read the actual target projective area against the same quarter grid, weighted by the outward Jacobian. -/
public def targetAreaReading (grid : QuarterPeriod.Quadrature) (gradient transversal first second : Vector3 Rational)
    (ambient : Matrix3 Rational) : Rational :=
  outwardProjectiveJacobian gradient transversal first second ambient *
    Cell.taggedReading grid.cells (projectiveAreaSlice (projectiveCoordinates gradient))

/-- The original target area fold keeps the same quarter kernel and target quadrance. -/
public theorem targetAreaReading_eq (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational) :
    targetAreaReading grid gradient transversal first second ambient =
      (outwardProjectiveJacobian gradient transversal first second ambient /
        projectiveQuadrance (projectiveCoordinates gradient)) *
          grid.read (projectiveQuadrance (projectiveCoordinates gradient)) := by
  unfold targetAreaReading
  rw [projectiveAreaReading_eq, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Isolate the original frame's scale from the retained quarter reading of the ambient jet. -/
public theorem targetAreaReading_eq_projectionScale (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational) :
    targetAreaReading grid gradient transversal first second ambient =
      Fraction.abs (projectionScale gradient transversal first second) *
        (projectiveGraphJacobian gradient ambient *
          Cell.taggedReading grid.cells (projectiveAreaSlice (projectiveCoordinates gradient))) := by
  unfold targetAreaReading outwardProjectiveJacobian
  ring1

/-- Pulling back the parameter frame scales the original projective quarter reading by its area determinant.

The two columns of the parameter matrix form new variations in the same
retained chart. The gradient, ambient Hessian, transversal and target
quarter tags are the original ones. The absolute determinant is the
area factor in the outward projective reading.
-/
public theorem targetAreaReading_frame (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational) (matrix : Matrix2 Rational) :
    let combinedFirst := (first.scale matrix.a).add (second.scale matrix.c)
    let combinedSecond := (first.scale matrix.b).add (second.scale matrix.d)
    targetAreaReading grid gradient transversal combinedFirst combinedSecond ambient =
      Fraction.abs matrix.determinant * targetAreaReading grid gradient transversal first second ambient := by
  intro combinedFirst combinedSecond
  have scale : projectionScale gradient transversal combinedFirst combinedSecond =
      matrix.determinant * projectionScale gradient transversal first second := by
    unfold projectionScale
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    dsimp only [combinedFirst, combinedSecond, Matrix2.determinant, Vector3.determinant,
      Vector3.scale, Vector3.add]
    ring1
  unfold targetAreaReading outwardProjectiveJacobian
  rw [scale, abs_mul_direct]
  ring1

/-- A constant scalar commutes with a fold on the original signed quarter word. -/
private theorem taggedReading_mul (cells : List Cell) (coefficient : Rational) (read : Rational → Rational) :
    Cell.taggedReading cells (fun time => coefficient * read time) = coefficient * Cell.taggedReading cells read := by
  induction cells with
  | nil => change (0 : Rational) = coefficient * 0; ring1
  | cons head tail previous =>
    change head.signedLength * (coefficient * read head.start) +
      Cell.taggedReading tail (fun time => coefficient * read time) =
        coefficient * (head.signedLength * read head.start + Cell.taggedReading tail read)
    rw [previous]
    ring1

/-- The original source reading retains the rescaled quarter sum of its actual metric determinant. -/
public theorem transversalPeriodReading_eq_scaled (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.s ≠ 0) (clock : gradient.dot transversal ≠ 0)
    (frame : Vector3.determinant first second transversal ≠ 0) :
    Cell.taggedReading grid.cells (Transversal.periodDensity gradient transversal first second ambient) =
      (outwardProjectiveJacobian gradient transversal first second ambient /
        projectiveQuadrance (projectiveCoordinates gradient)) *
        (Fraction.abs (projectionScale gradient transversal first second) *
          grid.read (Transversal.gram gradient transversal first second).determinant) := by
  let j := projectiveGraphJacobian gradient ambient
  let q := projectiveQuadrance (projectiveCoordinates gradient)
  let d := (Transversal.gram gradient transversal first second).determinant
  let s := Fraction.abs (projectionScale gradient transversal first second)
  let read := grid.read d
  have qPos : 0 < q := (by decide +kernel : (0 : Rational) < 1).trans_le (one_le_projectiveQuadrance _)
  have scaling : d = s ^ 2 * q := by
    unfold d s
    rw [abs_sq_direct]
    exact transversalGram_eq_projectionScale _ _ _ _ regular clock
  have transported (time : Rational) : Transversal.periodDensity gradient transversal first second ambient time =
      (j / q ^ 2) * QuarterPeriod.densityKernel d time := by
    rw [Transversal.periodDensity_chart _ _ _ _ _ _ frame, Transversal.chart_form,
      gaussian_eq_projectiveJacobian _ _ regular]
  have divide : (j / q ^ 2) * q = j / q := by
    apply Fraction.Field.mul_right_cancel_of_ne qPos.ne'
    rw [show ((j / q ^ 2) * q) * q = (j / q ^ 2) * q ^ 2 by ring1,
      Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.pow_ne_zero_direct q qPos.ne' 2),
      Fraction.Field.div_mul_cancel_of_ne _ _ qPos.ne']
  calc
    _ = Cell.taggedReading grid.cells (fun time => (j / q ^ 2) * QuarterPeriod.densityKernel d time) :=
      Cell.taggedReading_congr _ (fun cell _ => transported cell.start)
    _ = (j / q ^ 2) * (d * read) := by rw [taggedReading_mul, ← grid.density_eq_tagged]; rfl
    _ = ((j / q ^ 2) * q) * (s ^ 2 * read) := by rw [scaling]; ring1
    _ = _ := by
      change _ = ((s * j) / q) * (s * read)
      rw [divide, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Read the signed coefficient and its finite period margins on the original face frame. -/
private def periodAllowanceUsing (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (domain : Option Interval.Bounds) : Rational :=
  let s := Fraction.abs (projectionScale gradient transversal first second)
  let q := projectiveQuadrance (projectiveCoordinates gradient)
  let coefficient := (s * projectiveGraphJacobian gradient ambient) / q
  let envelope := grid.scaledReadEnvelope (s ^ 2 * q) s
  let bound := match domain with
    | none => envelope
    | some interval => min
      (4 * ((1 / 2 : Rational) ^ grid.depth * QuarterPeriod.Quadrature.squareScale interval interval.lower))
      envelope
  Fraction.abs coefficient * bound

/-- The original signed coefficient times the tighter of the two period bounds.

The exact source-to-target scale provides the source Gram parameter.
The left-tag bound is independent of the uniform calibration error and
the minimum retains the original depth-decaying estimate.
-/
public def projectivePeriodAllowance (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (domain : Interval.Bounds) : Rational :=
  periodAllowanceUsing grid gradient transversal first second ambient (some domain)

/-- Pay the same finite period discrepancy using only the original tags and frame scale. -/
public def projectivePeriodEnvelope (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational) : Rational :=
  periodAllowanceUsing grid gradient transversal first second ambient none

/-- The fast period envelope bounds the minimum used by the calibrated period comparison. -/
public theorem projectivePeriodAllowance_le_envelope (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (domain : Interval.Bounds) :
    projectivePeriodAllowance grid gradient transversal first second ambient domain ≤
      projectivePeriodEnvelope grid gradient transversal first second ambient :=
  Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _) (Arithmetic.abs_nonneg_direct _)

/-- The combined period allowance is at most the original uniform calibration estimate. -/
public theorem projectivePeriodAllowance_le_calibration (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (domain : Interval.Bounds) :
    projectivePeriodAllowance grid gradient transversal first second ambient domain ≤
      Fraction.abs (outwardProjectiveJacobian gradient transversal first second ambient /
        projectiveQuadrance (projectiveCoordinates gradient)) *
      (4 * ((1 / 2 : Rational) ^ grid.depth * QuarterPeriod.Quadrature.squareScale domain domain.lower)) :=
  Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left _ _) (Arithmetic.abs_nonneg_direct _)

/-- The same original quarter grid compares the source measure with its target projective-area pullback.

Both actual Gram parameters are in the supplied positive calibration
interval. The source clock and frame stay original, even when the
third-coordinate normal chart has a different area determinant.
-/
public theorem transversalPeriodReading_sub_target_le (grid : QuarterPeriod.Quadrature)
    (gradient transversal first second : Vector3 Rational) (ambient : Matrix3 Rational)
    (regular : gradient.s ≠ 0) (clock : gradient.dot transversal ≠ 0)
    (frame : Vector3.determinant first second transversal ≠ 0) (domain : Interval.Bounds)
    (positive : 0 < domain.lower) (unit : domain.Contains 1)
    (sourceIn : domain.Contains (Transversal.gram gradient transversal first second).determinant)
    (targetIn : domain.Contains (projectiveQuadrance (projectiveCoordinates gradient))) :
    Fraction.abs (Cell.taggedReading grid.cells (Transversal.periodDensity gradient transversal first second ambient) -
        targetAreaReading grid gradient transversal first second ambient) ≤
      projectivePeriodAllowance grid gradient transversal first second ambient domain := by
  let s := Fraction.abs (projectionScale gradient transversal first second)
  let q := projectiveQuadrance (projectiveCoordinates gradient)
  let d := (Transversal.gram gradient transversal first second).determinant
  let factor := outwardProjectiveJacobian gradient transversal first second ambient / q
  have scaling : d = s ^ 2 * q := by
    unfold d s
    rw [abs_sq_direct]
    exact transversalGram_eq_projectionScale _ _ _ _ regular clock
  have normalized := one_le_projectiveQuadrance (projectiveCoordinates gradient)
  have nonnegative := Arithmetic.abs_nonneg_direct (projectionScale gradient transversal first second)
  have calibrated := grid.scaled_read_error domain positive unit sourceIn targetIn normalized nonnegative scaling
  have envelope := grid.scaled_read_error_le_envelope (positive.trans_le sourceIn.1) normalized nonnegative
  rw [transversalPeriodReading_eq_scaled _ _ _ _ _ _ regular clock frame, targetAreaReading_eq]
  change Fraction.abs (factor * (s * grid.read d) - factor * grid.read q) ≤ _
  rw [show factor * (s * grid.read d) - factor * grid.read q = factor * (s * grid.read d - grid.read q) by ring1,
    abs_mul_direct]
  unfold projectivePeriodAllowance
  change _ ≤ Fraction.abs factor * min _ (grid.scaledReadEnvelope (s ^ 2 * q) s)
  rw [← scaling]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_min calibrated envelope)
    (Arithmetic.abs_nonneg_direct factor)

end Purelib.Geometry.Surfaces.Implicit.GaussMap
