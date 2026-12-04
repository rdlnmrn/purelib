module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation.Boundary
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation.Spatial
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.SourceCell
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.GaussMap
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Bounds.Abs
public import Purelib.Data.Rat.Interval.Gap
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Tactic.Ring

/-! # Enclose the original projected normal over a full radial section cell -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open GaussMap (DominantChart NormalSecants originalNormal originalNormal_eq)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum le_maximum)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Space.Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed spatialDepth extraDepth quarter}

/-- The original box on either coordinate of the given dyadic section cell. -/
@[expose] public def axisInterval (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (axis : Fin original.cells.length) : Bounds :=
  let entry := original.cells.get axis
  ⟨entry.start, entry.finish, Cell.dyadic_ordered QuarterPeriod.span spatialDepth entry
    (original.cells_eq ▸ List.getElem_mem axis.isLt)⟩

/-- Each original radial coordinate interval refines the original full unit interval. -/
public theorem axisInterval_unit (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (axis : Fin original.cells.length) : (original.axisInterval axis).Refines QuarterPeriod.span := by
  have bounds := Cell.dyadic_contained QuarterPeriod.span spatialDepth (interval := original.cells.get axis)
    (original.cells_eq ▸ List.getElem_mem axis.isLt)
  exact ⟨bounds.1.1, bounds.2.2⟩

/-- Reweight only the original lifted face at the supplied parameter of its original radial cell. -/
@[expose] public def cellLift (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (point : Point Rational)
    (inside : (original.parameterBox row column).Contains ⟨point.x, point.y⟩) :
    FaceLift prepared index (radialWeights point) :=
  let membership := (original.parameterBox_contains_iff row column _).mp inside
  seed.withWeights (radialConvexWeightsIn point (original.axisInterval_unit row) (original.axisInterval_unit column)
    membership.1 membership.2)

/-- Transport the stored points along exact equality of their original lifts. -/
private theorem transportedPoint {coordinates : Fin 3 → Rational} {first last : FaceLift prepared index coordinates}
    (same : first = last) (depth : Nat) (crossing : first.CrossingSample (first.interiorDepth + depth))
    (axis : Fin 3) :
    (same ▸ crossing : last.CrossingSample (last.interiorDepth + depth)).point axis = crossing.point axis := by
  cases same
  rfl

/-- Reweighting at the actual radial cell sample retains the same complete original lift. -/
private theorem sample_lift_eq (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) :
    let sample := (original.samples.get row).get column
    sample.lift = original.cellLift row column sample.parameter (original.parameterBox_contains_tag row column) := by
  let sample := (original.samples.get row).get column
  obtain ⟨scale, chord, same⟩ := sample.chart_eq
  exact same

/-- Fix the original face's largest coordinate motion coefficient for the exact radial spatial depth. -/
public def coordinateMotion (seed : FaceLift prepared index weights) (depth : Nat) : Rational :=
  maximum (fun axis => ratAbs (seed.spatialRate axis)) * (1 / 2 : Rational) ^ depth

/-- The original face motion is its depth-zero motion times the exact dyadic width. -/
public theorem coordinateMotion_eq_coarse_mul (seed : FaceLift prepared index weights) (depth : Nat) :
    coordinateMotion seed depth = coordinateMotion seed 0 * (1 / 2 : Rational) ^ depth := by
  unfold coordinateMotion
  rw [pow_zero, Fraction.Field.mul_one_direct]

/-- The checked physical motion radius of an original radial cell is nonnegative. -/
public theorem coordinateMotion_nonneg (seed : FaceLift prepared index weights) (depth : Nat) :
    0 ≤ coordinateMotion seed depth :=
  Arithmetic.mul_nonneg_direct
    ((Arithmetic.abs_nonneg_direct _).trans (le_maximum (fun axis => ratAbs (seed.spatialRate axis)) 0))
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _)

/-- The whole original radial cell pays the motion of its actual sampled lift and any sufficiently refined query. -/
public theorem cellLift_gap_le (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (early : spatialDepth ≤ extraDepth) {point : Point Rational}
    (inside : (original.parameterBox row column).Contains ⟨point.x, point.y⟩) {depth : Nat}
    (query : (original.cellLift row column point inside).CrossingSample depth) (late : spatialDepth ≤ depth)
    (axis : Fin 3) :
    ratAbs (query.point axis - ((original.samples.get row).get column).crossing.point axis) ≤
      coordinateMotion seed spatialDepth := by
  let sample := (original.samples.get row).get column
  let startLift := original.cellLift row column sample.parameter (original.parameterBox_contains_tag row column)
  have same : sample.lift = startLift := sample_lift_eq original row column
  let initial : startLift.CrossingSample (startLift.interiorDepth + extraDepth) := same ▸ sample.crossing
  have anchorRead : initial.point axis = sample.crossing.point axis :=
    transportedPoint same extraDepth sample.crossing axis
  let scale := original.axisInterval row
  let chord := original.axisInterval column
  have start := (original.parameterBox_contains_iff row column _).mp
    (original.parameterBox_contains_tag row column)
  have finish := (original.parameterBox_contains_iff row column _).mp inside
  have paid := (radialRectangle_pay sample.parameter point scale chord
    (original.axisInterval_unit row) (original.axisInterval_unit column)
    start.1 start.2 finish.1 finish.2).trans
    ((radialRectangleBudget_dyadic spatialDepth (original.cells.get row) (original.cells.get column)
      (original.cells_eq ▸ List.getElem_mem row.isLt) (original.cells_eq ▸ List.getElem_mem column.isLt)).le)
  have enough := early.trans (Nat.le_add_left extraDepth startLift.interiorDepth)
  have compared := spatialPointGap_le_halfPower initial query spatialDepth enough late paid axis
  rw [anchorRead, Bounds.Abs.abs_sub_comm_direct] at compared
  exact compared.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
    ((Basic.le_max_left (seed.spatialRate axis) _).trans (le_maximum (fun a => ratAbs (seed.spatialRate a)) axis))
    (Arithmetic.pow_nonneg_direct (by decide +kernel) _))

/-- The lifted sample reads the original derivative coordinates in the ambient order. -/
private theorem gradient_coordinate {first : DerivativeRanges equation child} {point : Fin 3 → Rational}
    (axis : Fin 3) :
    spatialCoordinate (PolynomialJet.gradient first 2 point) axis = originalNormal first point axis := by
  rw [PolynomialJet.gradient_original, originalNormal_eq]
  let evaluate := fun coordinate => (equation.coordinateDerivative coordinate).eval point
  change spatialCoordinate ⟨evaluate 0, evaluate 1, evaluate 2⟩ axis = evaluate axis
  exact spatialCoordinate_assembled evaluate axis

/-- The exact original nonzero clock pairing supplies at least one original nonzero normal coordinate. -/
private theorem gradient_nonzero {first : DerivativeRanges equation child} {point : Fin 3 → Rational}
    {direction : Vector3 Rational} (positive : 0 < (PolynomialJet.gradient first 2 point).dot direction) :
    ∃ axis, spatialCoordinate (PolynomialJet.gradient first 2 point) axis ≠ 0 := by
  by_cases x : (PolynomialJet.gradient first 2 point).t = 0
  · by_cases y : (PolynomialJet.gradient first 2 point).r = 0
    · by_cases z : (PolynomialJet.gradient first 2 point).s = 0
      · unfold Vector3.dot at positive
        rw [x, y, z, show (0 : Rational) * direction.t + 0 * direction.r + 0 * direction.s = 0 by ring1]
          at positive
        exact positive.false.elim
      · exact ⟨2, z⟩
    · exact ⟨1, y⟩
  · exact ⟨0, x⟩

set_option genInjectivity false in
/-- A retained signed normal chart of one exact original radial section cell.

The chart reads the original cached crossing midpoint's normal. The
whole-cell motion budget uses the actual face's retained geometry and
the first derivative secants of the original ambient leaf.
-/
public structure ProjectiveImage (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) where
  /-- The three original derivative values at the cached original crossing. -/
  anchor : Vector3 Rational
  /-- The cached vector is the original gradient of the original crossing and derivative bank. -/
  anchor_eq : anchor = PolynomialJet.gradient original.first 2 ((original.samples.get row).get column).crossing.point
  /-- The actual dominant chart of that original normal. -/
  chart : DominantChart (spatialCoordinate anchor)
  /-- The uniform bound on all three original normal coordinate changes at more accurate lifts. -/
  motion : Rational
  /-- The original normal motion budget is nonnegative. -/
  motion_nonneg : 0 ≤ motion
  /-- The motion was established for every sufficiently refined lift of every point in this same original cell. -/
  paid : ∀ {point : Point Rational} (inside : (original.parameterBox row column).Contains ⟨point.x, point.y⟩)
    {depth : Nat} (query : (original.cellLift row column point inside).CrossingSample depth),
    spatialDepth ≤ depth → ∀ axis,
    ratAbs (originalNormal original.first query.point axis - spatialCoordinate anchor axis) ≤ motion

namespace ProjectiveImage

variable {row column : Fin original.cells.length}

/-- Compute the signed chart and whole-cell variation from the original radial sample and original secant table. -/
public def build (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (secants : NormalSecants original.first) (early : spatialDepth ≤ extraDepth)
    (row column : Fin original.cells.length) : ProjectiveImage original row column := by
  let initial := (original.samples.get row).get column
  let anchor := PolynomialJet.gradient original.first 2 initial.crossing.point
  let chart := DominantChart.ofNormal (spatialCoordinate anchor) (gradient_nonzero initial.gradient_clock_pos)
  let diameter := coordinateMotion seed spatialDepth
  let motion := diameter * secants.rate
  refine ⟨anchor, rfl, chart, motion,
    Arithmetic.mul_nonneg_direct (coordinateMotion_nonneg seed spatialDepth) secants.rate_nonneg, ?_⟩
  intro queryParameter queryInside depth query enough axis
  rw [gradient_coordinate axis]
  have initialIn := initial.crossing.in_leaf
  rw [initial.cell_eq] at initialIn
  exact secants.normalGap_le initialIn query.in_leaf
    (fun a => original.cellLift_gap_le row column early queryInside query enough a) axis

/-- The computed normal motion is the exact product of the leaf's derivative rate and the original source motion. -/
public theorem build_motion (secants : NormalSecants original.first) (early : spatialDepth ≤ extraDepth)
    (row column : Fin original.cells.length) :
    (build original secants early row column).motion = coordinateMotion seed spatialDepth * secants.rate := (rfl)

/-- The owner's original whole-leaf derivative interval for the selected pivot. -/
private def pivotBounds (image : ProjectiveImage original row column) : Bounds :=
  original.first.bounds.get image.chart.axis

/-- The anchor's pivot is enclosed by the original selected derivative interval. -/
private theorem anchor_in_pivotBounds (image : ProjectiveImage original row column) :
    image.pivotBounds.Contains (spatialCoordinate image.anchor image.chart.axis) := by
  let observation := (original.samples.get row).get column
  have inside := observation.crossing.in_leaf
  rw [observation.cell_eq] at inside
  let direction := image.chart.axis
  have read : spatialCoordinate image.anchor direction =
      originalNormal original.first observation.crossing.point direction :=
    (congrArg (fun value => spatialCoordinate value direction) image.anchor_eq).trans
      (gradient_coordinate direction)
  rw [read]
  exact original.first.containsPolynomial direction inside

/-- Combine the original derivative interval and the original motion bound to separate the pivot from zero. -/
@[expose] public def pivotFloor (image : ProjectiveImage original row column) : Rational :=
  max (ratAbs (spatialCoordinate image.anchor image.chart.axis) - image.motion)
    (Interval.Gap.gap (original.first.bounds.get image.chart.axis))

/-- The combined pivot floor is valid at the anchor of the same original radial cell. -/
public theorem pivotFloor_le_anchor (image : ProjectiveImage original row column) :
    image.pivotFloor ≤ ratAbs (spatialCoordinate image.anchor image.chart.axis) := by
  let pivot := ratAbs (spatialCoordinate image.anchor image.chart.axis)
  have motionBound : pivot - image.motion ≤ pivot := by
    exact (Arithmetic.sub_le_sub_left_direct image.motion_nonneg pivot).trans_eq (by ring1)
  exact Basic.max_le motionBound (Interval.Gap.gap_le_abs _ image.anchor_in_pivotBounds)

/-- A positive computed pivot floor certifies the same original anchor coordinate is nonzero. -/
public theorem anchorPivot_ne_zero (image : ProjectiveImage original row column)
    (positive : 0 < image.pivotFloor) : spatialCoordinate image.anchor image.chart.axis ≠ 0 := by
  intro vanished
  have bound := positive.trans_le image.pivotFloor_le_anchor
  rw [vanished, Bounds.Abs.abs_of_nonnegative (Basic.le_refl (0 : Rational))] at bound
  exact bound.ne' rfl

/-- Two points in a derivative interval with positive gap have the same strict sign. -/
private theorem sameSign_of_gap {bounds : Bounds} (positive : 0 < Interval.Gap.gap bounds)
    {first last : Rational} (firstIn : bounds.Contains first) (lastIn : bounds.Contains last) :
    (0 < last ↔ 0 < first) := by
  cases StrictSign.check bounds with
  | possible zero =>
      exact False.elim (positive.ne' ((Interval.Gap.gap_eq_zero_iff bounds).mpr zero))
  | signed sign =>
      cases sign with
      | positive bound => exact ⟨fun _ => bound.trans_le firstIn.1, fun _ => bound.trans_le lastIn.1⟩
      | negative bound =>
          exact ⟨fun h => False.elim ((h.trans_le lastIn.2).2 bound.le),
            fun h => False.elim ((h.trans_le firstIn.2).2 bound.le)⟩

/-- The computed displacement in each actual projective coordinate on the whole radial cell. -/
@[expose] public def radius (image : ProjectiveImage original row column) : Rational :=
  2 * image.motion / image.pivotFloor

/-- The displayed projective enclosure is the exact square about the original cached normal's ratio. -/
@[expose] public def imageBox (image : ProjectiveImage original row column) (positive : 0 < image.pivotFloor) : Box :=
  let center := image.chart.point
  Box.Square.Centered.Affine.centeredSquare ⟨center.x, center.y⟩ image.radius
    (Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) image.motion_nonneg) positive.le)

/-- Every checked query has the same signed pivot with the same strictly positive modulus lower bound. -/
public theorem preservesPivot (image : ProjectiveImage original row column) (positive : 0 < image.pivotFloor)
    {point : Point Rational} (inside : (original.parameterBox row column).Contains ⟨point.x, point.y⟩)
    {depth : Nat} (query : (original.cellLift row column point inside).CrossingSample depth)
    (enough : spatialDepth ≤ depth) :
    let current := originalNormal original.first query.point image.chart.axis
    image.pivotFloor ≤ ratAbs current ∧ (0 < current ↔ 0 < spatialCoordinate image.anchor image.chart.axis) := by
  let current := originalNormal original.first query.point image.chart.axis
  let anchor := spatialCoordinate image.anchor image.chart.axis
  let range := image.pivotBounds
  let change := image.paid inside query enough image.chart.axis
  have currentIn : range.Contains current :=
    original.first.containsPolynomial image.chart.axis query.in_leaf
  change image.pivotFloor ≤ ratAbs current ∧ (0 < current ↔ 0 < anchor)
  refine ⟨Basic.max_le (DominantChart.floor_le_next change) (Interval.Gap.gap_le_abs range currentIn), ?_⟩
  by_cases apart : 0 < Interval.Gap.gap range
  · exact sameSign_of_gap apart image.anchor_in_pivotBounds currentIn
  · have motionPositive : 0 < ratAbs anchor - image.motion := by
      apply Arithmetic.lt_of_not_ge_direct
      intro tooLarge
      exact (not_lt_of_ge (Basic.max_le tooLarge (Arithmetic.le_of_not_gt_direct apart))) positive
    exact DominantChart.samePivotSign change motionPositive

/-- Convert each bounded displacement to its two signed endpoint inequalities. -/
private theorem signedGap {center point radius : Rational} (gap : ratAbs (point - center) ≤ radius) :
    center - radius ≤ point ∧ point ≤ center + radius := by
  have first := (Basic.le_max_left (point - center) _).trans gap
  have last := (Basic.le_max_right (point - center) _).trans gap
  have reversed : center - point ≤ radius := (show center - point = -(point - center) by ring1).trans_le last
  exact ⟨Arithmetic.sub_le_iff_le_add_direct.mpr
      ((Arithmetic.sub_le_iff_le_add_direct.mp reversed).trans_eq (by ring1)),
    (Arithmetic.sub_le_iff_le_add_direct.mp first).trans_eq (by ring1)⟩

/-- The certified image contains the actual projected normal on every sufficiently refined original radial lift. -/
public theorem contains (image : ProjectiveImage original row column) (positive : 0 < image.pivotFloor)
    {point : Point Rational} (inside : (original.parameterBox row column).Contains ⟨point.x, point.y⟩)
    {depth : Nat} (query : (original.cellLift row column point inside).CrossingSample depth)
    (enough : spatialDepth ≤ depth) :
    let projected := image.chart.read (originalNormal original.first query.point)
    (image.imageBox positive).Contains ⟨projected.x, projected.y⟩ := by
  have pivot := (image.preservesPivot positive inside query enough).1
  have paid := image.chart.read_shift_le_of_floor (image.paid inside query enough) positive pivot
  exact ⟨(signedGap paid.1).1, (signedGap paid.1).2, (signedGap paid.2).1, (signedGap paid.2).2⟩

end ProjectiveImage
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
