module

public import Purelib.Geometry.Plane.Metric.Turning.Period
public import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Directions
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Frame
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.Quadratic.Pair.Scale
public import Purelib.Geometry.Plane.Metric.Bounds
public import Purelib.Geometry.Plane.Metric.Turning.Axis
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The exact rational-period coframe on an original affine corner -/

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical add_re add_im sub_re sub_im mul_re mul_im)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Gaussian.Path.Segment
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → DirectionPreparation

/-- The polynomial segment between the same two adjacent rays in the fixed calibrated corner coframe. -/
@[expose] public def calibratedCorner (form : Gram Rational) (grid : Quadrature)
    (first last : Point Rational) : RationalCurve :=
  let first := form.calibratedDirection grid ⟨1, 0⟩ first
  let last := form.calibratedDirection grid ⟨1, 0⟩ last
  Line.segment ⟨first.re, first.im⟩ ⟨last.re, last.im⟩

/-- Prepare the exact original corner's affine frame path on the common unit clock. -/
@[expose] public def calibratedCornerSource (form : Gram Rational) (grid : Quadrature) (first last : Point Rational) :
    DirectionPreparation (form.calibratedCorner grid first last) 0 1 :=
  DirectionPreparation.ofCurve (form.calibratedCorner grid first last) 0 1

/-- The framed corner's exact position and derivative are the same linear coframe applied to the original rays. -/
public theorem calibratedCornerSource_jet (form : Gram Rational) (grid : Quadrature)
    (first last : Point Rational) (time : Rational) :
    let source := form.calibratedCornerSource grid first last
    let point := Point.Affine.affineCombination (1 - time) first time last
    let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
    source.position 1 time = form.calibratedDirection grid ⟨1, 0⟩ point ∧
      source.tangent 1 time = form.calibratedDirection grid ⟨1, 0⟩ derivative := by
  let start := form.calibratedDirection grid ⟨1, 0⟩ first
  let finish := form.calibratedDirection grid ⟨1, 0⟩ last
  let startRay : Canonical := ⟨start.re, start.im⟩
  let finishRay : Canonical := ⟨finish.re, finish.im⟩
  let source := form.calibratedCornerSource grid first last
  let point := Point.Affine.affineCombination (1 - time) first time last
  let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  have derivative_eq : derivative = Point.Affine.affineCombination (-1) first 1 last := by
    apply Point.ext
    · rw [Point.Affine.affineCombination_x]
      change last.x - first.x = _
      ring1
    · rw [Point.Affine.affineCombination_y]
      change last.y - first.y = _
      ring1
  have positionRead := Line.segment_point startRay finishRay time
  have tangentRead := Line.segment_tangent startRay finishRay source.differential time
  constructor
  · change source.position 1 time = form.calibratedDirection grid ⟨1, 0⟩ point
    rw [show point = Point.Affine.affineCombination (1 - time) first time last from rfl,
      form.calibratedDirection_affine]
    change ⟨((Line.segment startRay finishRay).point time).re,
      ((Line.segment startRay finishRay).point time).im⟩ = Pair.scale (1 - time) start + Pair.scale time finish
    rw [positionRead]
    apply Pair.ext <;> dsimp only [startRay, finishRay, Pair.scale, Pair.add_re, Pair.add_im,
      add_re, add_im, sub_re, sub_im, mul_re, mul_im] <;> ring1
  · change source.tangent 1 time = form.calibratedDirection grid ⟨1, 0⟩ derivative
    rw [derivative_eq, form.calibratedDirection_affine]
    change ⟨(source.differential.tangent time).re, (source.differential.tangent time).im⟩ =
      Pair.scale (-1) start + Pair.scale 1 finish
    apply Pair.ext
    · exact (congrArg Canonical.re tangentRead).trans (by
        dsimp only [startRay, finishRay, Pair.scale, Pair.add_re, sub_re]
        ring1)
    · exact (congrArg Canonical.im tangentRead).trans (by
        dsimp only [startRay, finishRay, Pair.scale, Pair.add_im, sub_im]
        ring1)

/-- Both coordinates of the original native corner are affine in its retained unit clock. -/
private theorem nativeCorner_value (first last : Point Rational) (time : Rational) :
    let point := Point.Affine.affineCombination (1 - time) first time last
    Path.value (Comparison.raySegment (parameter := 1) ⟨first.x, first.y⟩ ⟨last.x, last.y⟩) 1 time =
      ⟨point.x, point.y⟩ := by
  have horizontal : first.x + time * (last.x - first.x) =
      (Point.Affine.affineCombination (1 - time) first time last).x := by
    rw [Point.Affine.affineCombination_x]
    ring1
  have vertical : first.y + time * (last.y - first.y) =
      (Point.Affine.affineCombination (1 - time) first time last).y := by
    rw [Point.Affine.affineCombination_y]
    ring1
  dsimp only
  rw [Path.value, Comparison.raySegment, coordinate_real, coordinate_imaginary, horizontal, vertical]

/-- The first-axis calibrated Gram action is the actual positive triangular metric coframe. -/
public theorem calibratedDirection_axis (form : Gram Rational) (grid : Quadrature) (point : Point Rational) :
    form.calibratedDirection grid ⟨1, 0⟩ point =
      ⟨form.matrix.a * point.x + form.matrix.b * point.y,
        (grid.density form.determinant / grid.read 1) * point.y⟩ := by
  apply Pair.ext <;>
    dsimp only [calibratedDirection, turn, pairing, Point.Determinant.positionDeterminant] <;> ring1

/-- The cleared calibrated affine connector is exactly the fixed triangular image of its native connector. -/
theorem calibratedCorner_value (form : Gram Rational) (grid : Quadrature)
    (first last : Point Rational) (time : Rational) :
    let source := form.calibratedCornerSource grid first last
    let raw := Path.value (Comparison.raySegment (parameter := 1) ⟨first.x, first.y⟩ ⟨last.x, last.y⟩) 1 time
    Path.value source.edge 1 time =
      ⟨form.matrix.a * raw.re + form.matrix.b * raw.im, (grid.density form.determinant / grid.read 1) * raw.im⟩ := by
  let source := form.calibratedCornerSource grid first last
  have defined : (form.calibratedCorner grid first last).denominatorAt time ≠ 0 :=
    Line.segment_defined _ _ _
  have one : ((form.calibratedCorner grid first last).denominatorAt time).normSq = 1 := by
    change ((Line.segment _ _).denominatorAt time).normSq = 1
    rw [Line.segment_denominator]
    decide +kernel
  dsimp only
  rw [source.value_eq 1 time defined, one, Pair.scale_one,
    (form.calibratedCornerSource_jet grid first last time).1,
    form.calibratedDirection_axis, nativeCorner_value]

/-- Polynomial row readings are the coordinate projections of a triangular pair reading. -/
private theorem triangularRows {original image : PolynomialEdge} (first mixed last time : Rational)
    (read : Path.value image 1 time = ⟨first * (Path.value original 1 time).re +
      mixed * (Path.value original 1 time).im, last * (Path.value original 1 time).im⟩) :
    image.realPart.eval time = first * original.realPart.eval time + mixed * original.imagPart.eval time ∧
      image.imagPart.eval time = 0 * original.realPart.eval time + last * original.imagPart.eval time := by
  refine ⟨congrArg (fun value : Pair Rational 1 => value.re) read, ?_⟩
  rw [Fraction.Field.zero_mul_direct, Fraction.Field.zero_add]
  exact congrArg (fun value : Pair Rational 1 => value.im) read

/-- The actual calibrated affine connector acquires clearance and a scan from the original native connector. -/
public def calibratedCornerScan (form : Gram Rational) (grid : Quadrature) (first last : Point Rational)
    (positive : form.Positive)
    (native : Comparison (Comparison.raySegment (parameter := 1) ⟨first.x, first.y⟩ ⟨last.x, last.y⟩) 1) :
    Comparison (form.calibratedCornerSource grid first last).edge 1 := by
  let scale := grid.density form.determinant / grid.read 1
  let matrix : Matrix Rational := ⟨form.matrix.a, form.matrix.b, 0, scale⟩
  let source := form.calibratedCornerSource grid first last
  let edge := Comparison.raySegment (parameter := 1) ⟨first.x, first.y⟩ ⟨last.x, last.y⟩
  have invertible : matrix.determinant ≠ 0 :=
    ((Arithmetic.mul_pos_direct positive.1 (calibratedScale_positive grid positive.2)).trans_eq
      (by dsimp only [matrix, Matrix.determinant]; ring1)).ne'
  let endpoints := coordinate_parameters (⟨first.x, first.y⟩ : Canonical) ⟨last.x, last.y⟩
  have begin : native.interval.lower = 0 := native.start_eq.trans endpoints.1
  have finish : native.interval.upper = 1 := native.stop_eq.trans endpoints.2
  have rows (time : Rational) :
      source.edge.realPart.eval time = matrix.a * edge.realPart.eval time + matrix.b * edge.imagPart.eval time ∧
      source.edge.imagPart.eval time = matrix.c * edge.realPart.eval time + matrix.d * edge.imagPart.eval time := by
    exact triangularRows form.matrix.a form.matrix.b scale time (form.calibratedCorner_value grid first last time)
  refine native.compareLinearImageOfValues matrix invertible source.edge (begin.trans source.edge_start.symm)
    (finish.trans source.edge_stop.symm) (fun time _ => (rows time).1) (fun time _ => (rows time).2) ?_
  rw [begin, finish]
  decide +kernel

/-- The same fixed triangular image preserves the exact crossings of the original corner. -/
public theorem calibratedCorner_crossings_eq (form : Gram Rational) (grid : Quadrature) (first last : Point Rational)
    (positive : form.Positive)
    (native : Comparison (Comparison.raySegment (parameter := 1) ⟨first.x, first.y⟩ ⟨last.x, last.y⟩) 1)
    (framed : Comparison (form.calibratedCornerSource grid first last).edge 1) :
    framed.traversal.crossings = native.traversal.crossings := by
  let source := form.calibratedCornerSource grid first last
  let scale := grid.density form.determinant / grid.read 1
  let directions := coordinate_parameters (⟨first.x, first.y⟩ : Canonical) ⟨last.x, last.y⟩
  have begin : native.interval.lower = 0 := native.start_eq.trans directions.1
  have finish : native.interval.upper = 1 := native.stop_eq.trans directions.2
  have same : framed.interval = native.interval :=
    (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
      ⟨(framed.start_eq.trans source.edge_start).trans begin.symm,
        (framed.stop_eq.trans source.edge_stop).trans finish.symm⟩
  have proper : native.interval.lower < native.interval.upper := by
    rw [begin, finish]
    decide +kernel
  refine (native.positive_triangular_readings framed same proper (fun _ => form.matrix.a) (fun _ => form.matrix.b)
    (fun _ => scale) (fun _ => 1) form.matrix.a scale (form.matrix.b ^ 2) positive.1
    (calibratedScale_positive grid positive.2) (Arithmetic.sq_nonneg_direct _)
    (fun _ _ => ⟨Basic.le_refl _, Basic.le_refl _, Basic.le_refl _⟩) (fun _ _ => by decide +kernel) ?_).1
  intro time _
  rw [Pair.scale_one]
  exact form.calibratedCorner_value grid first last time

/-- The exact original path value reads the clearance of its own two polynomial coordinates. -/
private theorem pathFloor_le {edge : PolynomialEdge} (native : Comparison edge 1) (point : Point Rational)
    (time : Rational) (inside : native.interval.Contains time)
    (read : Path.value edge 1 time = ⟨point.x, point.y⟩) :
    native.retained_clearance.bound ≤ point.x ^ 2 + point.y ^ 2 := by
  have traced := native.retained_clearance.lower time inside
  change native.retained_clearance.bound ≤ (Path.value edge 1 time).re ^ 2 + (Path.value edge 1 time).im ^ 2 at traced
  rw [read] at traced
  exact traced

/-- A noncollinear unit connector has an explicit positive Euclidean quadrance floor.

The floor uses the endpoint determinant and constant cofactors. It
bounds the original affine combination throughout the unit clock.
-/
@[noinline] public def affineCornerFloor (first last : Point Rational)
    (noncollinear : positionDeterminant first last ≠ 0) :
    {floor : Rational // 0 < floor ∧ ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      let point := affineCombination (1 - time) first time last
      floor ≤ point.x ^ 2 + point.y ^ 2} := by
  let start : Canonical := ⟨first.x, first.y⟩
  let finish : Canonical := ⟨last.x, last.y⟩
  have nonzero : start.re * finish.im - start.im * finish.re ≠ 0 := by
    intro zero
    apply noncollinear
    have same : positionDeterminant first last = start.re * finish.im - start.im * finish.re := by
      dsimp only [positionDeterminant, start, finish]
      ring1
    exact same.trans zero
  let clearance := coordinate_clearance start finish nonzero ⟨0, 1, by decide +kernel⟩
  refine ⟨clearance.bound, clearance.positive, ?_⟩
  intro time low high
  have paid := clearance.lower time ⟨low, high⟩
  let point := affineCombination (1 - time) first time last
  have horizontal : start.re + time * (finish.re - start.re) = point.x := by
    dsimp only [point, start, finish, affineCombination]
    ring1
  have vertical : start.im + time * (finish.im - start.im) = point.y := by
    dsimp only [point, start, finish, affineCombination]
    ring1
  rw [coordinate_real, coordinate_imaginary, horizontal, vertical] at paid
  exact paid

/-- A positive Euclidean quadrance floor induces a corresponding Gram floor. -/
@[expose] public def cornerQuadranceFloor (form : Gram Rational) (floor : Rational) : Rational :=
  form.determinant * floor / form.trace

/-- The original affine corner has the same alternating numerator throughout its native clock. -/
public theorem cornerNumerator (first last : Point Rational) (time : Rational) :
    positionDeterminant (affineCombination (1 - time) first time last) ⟨last.x - first.x, last.y - first.y⟩ =
      positionDeterminant first last := by
  dsimp only [positionDeterminant, affineCombination]
  ring1

/-- A positive Gram form and positive Euclidean floor give a strictly positive Gram floor. -/
public theorem cornerQuadranceFloor_pos (form : Gram Rational) (positive : form.Positive)
    {floor : Rational} (floorPositive : 0 < floor) : 0 < cornerQuadranceFloor form floor :=
  Field.div_pos_direct (Arithmetic.mul_pos_direct positive.2 floorPositive) (form.trace_pos positive)

/-- The Euclidean bound on a point pays the corresponding Gram quadrance floor. -/
public theorem cornerQuadranceFloor_le (form : Gram Rational) (positive : form.Positive)
    (position : Point Rational) {floor : Rational} (lower : floor ≤ position.x ^ 2 + position.y ^ 2) :
    cornerQuadranceFloor form floor ≤ form.quadrance position := by
  have paid := (Arithmetic.mul_le_mul_of_nonneg_left_direct lower positive.2.le).trans
    (form.determinant_squares_le_trace_quadrance position)
  exact (Field.div_le_iff_pos (form.trace_pos positive)).mpr
    (paid.trans_eq (Fraction.Field.mul_comm _ _))

/-- The affine coefficient ceiling uses the supplied Euclidean quadrance floor.

Its numerator is the absolute determinant of the two original rays.
The corresponding Gram quadrance floor bounds the denominator.
-/
public def cornerCoefficientCeiling (form : Gram Rational) (first last : Point Rational)
    (floor : Rational) : Rational :=
  Fraction.abs (positionDeterminant first last) / cornerQuadranceFloor form floor

/-- The original unweighted affine turning coefficient has the same ceiling throughout the unit clock.

The connector's alternating numerator is constant, and its denominator is
bounded below by the positive Gram quadrance floor of the same two rays.
-/
public theorem affineTurningForm_abs_le (form : Gram Rational) (first last : Point Rational)
    (positive : form.Positive)
    (floor : Rational) (floorPositive : 0 < floor)
    (time : Rational) (lower :
      let point := affineCombination (1 - time) first time last
      floor ≤ point.x ^ 2 + point.y ^ 2) :
    Fraction.abs (form.affineTurningForm first last time) ≤ form.cornerCoefficientCeiling first last floor := by
  let position := affineCombination (1 - time) first time last
  let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  have floorPositive := form.cornerQuadranceFloor_pos positive floorPositive
  have bound := form.cornerQuadranceFloor_le positive position lower
  have normPositive := floorPositive.trans_le bound
  change Fraction.abs (positionDeterminant position derivative / form.quadrance position) ≤ _
  have numerator : positionDeterminant position derivative = positionDeterminant first last :=
    cornerNumerator first last time
  rw [numerator,
    Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_of_nonnegative (Field.inv_pos_direct normPositive).le]
  exact Field.div_le_div_of_nonneg_left_direct (Arithmetic.abs_nonneg_direct _) floorPositive bound

/-- Every original unweighted clock fold pays the same affine coefficient ceiling.

The stored clock is a forward chain of exact length one. Its original
nonnegative interval widths preserve the pointwise two-sided coefficient bounds.
-/
public theorem affineCornerTagged_abs_le (form : Gram Rational) (first last : Point Rational)
    (positive : form.Positive)
    (floor : Rational) (floorPositive : 0 < floor)
    (floorBound : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      let point := affineCombination (1 - time) first time last
      floor ≤ point.x ^ 2 + point.y ^ 2)
    (clock : Quadrature) :
    Fraction.abs (Cell.taggedReading clock.cells (form.affineTurningForm first last)) ≤
      form.cornerCoefficientCeiling first last floor := by
  let read := form.affineTurningForm first last
  let ceiling := form.cornerCoefficientCeiling first last floor
  have tags (cell : Cell) (member : cell ∈ clock.cells) :
      -ceiling ≤ read cell.start ∧ read cell.start ≤ ceiling := by
    have inside := (clock.contained member).1
    have bounded := form.affineTurningForm_abs_le first last positive floor floorPositive cell.start
      (floorBound cell.start inside.1 inside.2)
    refine ⟨?_, (Basic.le_max_left (read cell.start) _).trans bounded⟩
    have negative := Arithmetic.neg_le_neg_direct ((Basic.le_max_right (read cell.start) _).trans bounded)
    rw [show -(-read cell.start) = read cell.start by ring1] at negative
    exact negative
  have sum := clock.chain.taggedReading_bounds clock.ordered read tags
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul,
    Fraction.Field.one_mul] at sum
  change max (Cell.taggedReading clock.cells read) (-(Cell.taggedReading clock.cells read)) ≤ ceiling
  apply Basic.max_le sum.2
  have negative := Arithmetic.neg_le_neg_direct sum.1
  rw [show -(-ceiling) = ceiling by ring1] at negative
  exact negative

/-- The uniform angular calibration rate from the supplied Euclidean quadrance floor. -/
@[expose] public def cornerClearanceBudget (form : Gram Rational) (first last : Point Rational)
    (floor : Rational) (domain : Interval.Bounds) : Rational :=
  form.cornerCoefficientCeiling first last floor * Quadrature.squareScale domain domain.lower * (2 * (1 + domain.upper))

/-- The angular calibration rate from the already retained original winding comparison. -/
public def cornerComparisonBudget (form : Gram Rational) (first last : Point Rational)
    (native : Comparison (Comparison.raySegment (parameter := 1) ⟨first.x, first.y⟩ ⟨last.x, last.y⟩) 1)
    (domain : Interval.Bounds) : Rational :=
  form.cornerClearanceBudget first last native.retained_clearance.bound domain

/-- The original calibrated corner and original weighted Gram corner pay one uniform period budget. -/
public theorem calibratedCorner_tagged_error_le_of_floor (form : Gram Rational) (grid clock : Quadrature)
    (first last : Point Rational) (positive : form.Positive)
    (floor : Rational) (floorPositive : 0 < floor)
    (floorBound : ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      let point := affineCombination (1 - time) first time last
      floor ≤ point.x ^ 2 + point.y ^ 2)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : domain.Contains form.determinant) :
    let source := form.calibratedCornerSource grid first last
    let observed := fun time => grid.density form.determinant * form.affineTurningForm first last time
    Fraction.abs (Cell.taggedReading clock.cells (fun time => (source.turningCoefficient 1 time).re) -
      Cell.taggedReading clock.cells observed / grid.read 1) ≤
      (1 / 2 : Rational) ^ grid.depth * cornerClearanceBudget form first last floor domain := by
  let source := form.calibratedCornerSource grid first last
  let position := fun time => affineCombination (1 - time) first time last
  let derivative : Point Rational := ⟨last.x - first.x, last.y - first.y⟩
  let magnitude := form.cornerCoefficientCeiling first last floor
  have quadrancePositive := form.cornerQuadranceFloor_pos positive floorPositive
  have nonzero (cell : Cell) (member : cell ∈ clock.cells) : position cell.start ≠ ⟨0, 0⟩ := by
    intro zero
    have inside := (clock.contained member).1
    have quadratic := form.cornerQuadranceFloor_le positive (position cell.start)
      (floorBound cell.start inside.1 inside.2)
    rw [zero, show form.quadrance (⟨0, 0⟩ : Point Rational) = 0 by
      dsimp only [Gram.quadrance, Gram.pairing]; ring1] at quadratic
    exact (quadrancePositive.trans_le quadratic).false
  have bounded (cell : Cell) (member : cell ∈ clock.cells) :
      Fraction.abs (form.turningForm (position cell.start) derivative) ≤ magnitude := by
    have inside := (clock.contained member).1
    exact form.affineTurningForm_abs_le first last positive floor floorPositive cell.start
      (floorBound cell.start inside.1 inside.2)
  have paid := form.calibrated_taggedTurning_error_le grid domain domainPositive containsOne positive covered
    ⟨1, 0⟩ (by decide +kernel) position (fun _ => derivative) clock.chain clock.ordered nonzero bounded
  let framed (time : Rational) := (source.turningCoefficient 1 time).re
  let coframe (time : Rational) := Differential.eta (form.calibratedDirection grid ⟨1, 0⟩ (position time))
    (form.calibratedDirection grid ⟨1, 0⟩ derivative)
  let scalar := (1 / 2 : Rational) ^ grid.depth
  have same : Cell.taggedReading clock.cells framed = Cell.taggedReading clock.cells coframe := by
    apply Cell.taggedReading_congr
    intro cell _
    have actual := form.calibratedCornerSource_jet grid first last cell.start
    unfold framed coframe
    rw [source.turningCoefficient_unit, actual.1, actual.2]
  change Fraction.abs (Cell.taggedReading clock.cells framed -
    Cell.taggedReading clock.cells (fun time => grid.density form.determinant *
      form.turningForm (position time) derivative) / grid.read 1) ≤ _
  rw [same]
  exact paid.trans_eq (by dsimp only [cornerClearanceBudget, scalar, magnitude]; ring1)

/-- The original retained winding comparison supplies the floor for the same calibration estimate. -/
public theorem calibratedCorner_tagged_error_le (form : Gram Rational) (grid clock : Quadrature)
    (first last : Point Rational) (positive : form.Positive)
    (native : Comparison (Comparison.raySegment (parameter := 1) ⟨first.x, first.y⟩ ⟨last.x, last.y⟩) 1)
    (domain : Interval.Bounds) (domainPositive : 0 < domain.lower) (containsOne : domain.Contains 1)
    (covered : domain.Contains form.determinant) :
    let source := form.calibratedCornerSource grid first last
    let observed := fun time => grid.density form.determinant * form.affineTurningForm first last time
    Fraction.abs (Cell.taggedReading clock.cells (fun time => (source.turningCoefficient 1 time).re) -
      Cell.taggedReading clock.cells observed / grid.read 1) ≤
      (1 / 2 : Rational) ^ grid.depth * cornerComparisonBudget form first last native domain := by
  let retained := native.retained_clearance
  have lower (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
      let point := affineCombination (1 - time) first time last
      retained.bound ≤ point.x ^ 2 + point.y ^ 2 := by
    have endpoints := coordinate_parameters (⟨first.x, first.y⟩ : Canonical) ⟨last.x, last.y⟩
    have begin : native.interval.lower = 0 := native.start_eq.trans endpoints.1
    have finish : native.interval.upper = 1 := native.stop_eq.trans endpoints.2
    have inside : native.interval.Contains time := ⟨begin.symm ▸ low, finish.symm ▸ high⟩
    exact pathFloor_le native (affineCombination (1 - time) first time last) time inside
      (nativeCorner_value first last time)
  exact form.calibratedCorner_tagged_error_le_of_floor grid clock first last positive retained.bound
    retained.positive lower domain domainPositive containsOne covered

end Purelib.Geometry.Plane.Metric.Gram
