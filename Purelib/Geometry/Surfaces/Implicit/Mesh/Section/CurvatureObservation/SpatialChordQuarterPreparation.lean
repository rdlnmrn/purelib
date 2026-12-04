module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordQuarterProjected
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Auxiliary
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Prepare a signed projected fan from one actual original radial cell -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed spatialDepth extraDepth quarter}
  {row column : Fin original.cells.length} {depth : Nat}
  {corners : CornerCrossings original row column depth} {axis : Fin 3}

namespace ChartedCorners

/-- The actual target squared-area coefficient for the original charted anchor. -/
public abbrev projectedQuadrance (source : ChartedCorners corners axis) : Rational :=
  projectiveQuadrance source.projectedTag

/-- The actual auxiliary interval encloses the original source area, projective quadrance, and one. -/
public def calibration (source : ChartedCorners corners axis) : Bounds :=
  let sample := (original.samples.get row).get column
  let a := sample.areaSq
  let b := source.projectedQuadrance
  ⟨min 1 (min a b), max 1 (max a b),
    (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩

/-- The calibration interval derives its positive floor from the actual original frame. -/
public theorem calibration_pos (source : ChartedCorners corners axis) : 0 < source.calibration.lower :=
  Basic.lt_min (by decide +kernel)
    (Basic.lt_min ((original.samples.get row).get column).areaSq_pos
      ((show (0 : Rational) < 1 by decide +kernel).trans_le (one_le_projectiveQuadrance source.projectedTag)))

/-- One is contained in the interval used for the two weighted quarter periods. -/
public theorem calibration_unit (source : ChartedCorners corners axis) : source.calibration.Contains 1 :=
  ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩

/-- The exact squared area of the original source sample is in the computed interval. -/
public theorem calibration_areaSq (source : ChartedCorners corners axis) :
    source.calibration.Contains ((original.samples.get row).get column).areaSq :=
  ⟨(Basic.min_le_right _ _).trans (Basic.min_le_left _ _),
    (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)⟩

/-- The exact projective quadrance of the same original sample belongs to the computed interval. -/
public theorem calibration_target (source : ChartedCorners corners axis) :
    source.calibration.Contains source.projectedQuadrance :=
  ⟨(Basic.min_le_right _ _).trans (Basic.min_le_right _ _),
    (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)⟩

/-- The target calibration uses the original sampled gradient in the selected cyclic order. -/
public theorem projectedTag_eq (source : ChartedCorners corners axis) :
    source.projectedTag =
      projectiveCoordinates (chartPoint axis
        (PolynomialJet.gradient original.first 2 ((original.samples.get row).get column).crossing.point)) := by
  unfold projectedTag
  rw [source.anchorGradient_eq, chartPoint_gradient]
  rfl

/-- The rational allowance for the original sample and its own projected fan. -/
public def projectedAllowance (source : ChartedCorners corners axis) (image : ProjectiveImage original row column) :
    Rational :=
  original.spatialWeight row column * source.projectiveAllowance source.calibration +
    source.spatialAllowance image * ratAbs (source.projectedCoefficient / 2)

/-- Pay the same signed source and projected fan using only their finite geometric bounds. -/
public def projectedEnvelope (source : ChartedCorners corners axis) : Rational :=
  original.spatialWeight row column * source.projectiveEnvelope +
    source.spatialEnvelope * ratAbs (source.projectedCoefficient / 2)

/-- The inexpensive envelope bounds the ordinary minimum without evaluating its competing rates. -/
public theorem projectedAllowance_le_envelope (source : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) :
    source.projectedAllowance image ≤ source.projectedEnvelope :=
  Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (source.projectiveAllowance_le_envelope source.calibration)
      (original.spatialWeight_nonneg row column))
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (source.spatialAllowance_le_envelope image)
      (Arithmetic.abs_nonneg_direct _))

/-- Derive the complete signed sample-to-fan allowance from the actual sampled values. -/
public theorem abs_term_sub_preparedFan_le (source : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth) :
    ratAbs (((original.samples.get row).get column).term - source.projectedQuarterTerm) ≤
      source.projectedAllowance image := by
  have sourceIn := source.calibration_areaSq
  rw [((original.samples.get row).get column).areaSq_eq] at sourceIn
  have targetIn := source.calibration_target
  change source.calibration.Contains (projectiveQuadrance source.projectedTag) at targetIn
  rw [source.projectedTag_eq] at targetIn
  exact source.abs_term_sub_projectedQuarter_le image sameAxis positive early late source.calibration
    source.calibration_pos source.calibration_unit sourceIn targetIn

end ChartedCorners

set_option genInjectivity false in
/-- The actual signed projected fan attempt retains the accepted chart or its unfulfilled pivot bound. -/
public inductive ProjectedFanAttempt (image : ProjectiveImage original row column) (depth : Nat) where
  /-- The original chart supports the whole source cell and keeps its exact original fan. -/
  | ready (positive : 0 < image.pivotFloor) (corners : CornerCrossings original row column depth)
      (charted : ChartedCorners corners image.chart.axis)
  /-- The computed whole-cell pivot bound could not separate from zero. -/
  | unresolved (nonpositive : image.pivotFloor ≤ 0)

/-- Inspect the actual whole-cell pivot and, if admitted, use the supplied rotated original leaf jet. -/
public def ProjectedFanAttempt.inspect (image : ProjectiveImage original row column) (depth : Nat)
    (first : DerivativeRanges (chartEquation image.chart.axis equation) (chartLeaf seed image.chart.axis))
    (jet : PolynomialJet first) : ProjectedFanAttempt image depth :=
  if positive : 0 < image.pivotFloor then
    let corners := CornerCrossings.build original row column depth
    .ready positive corners (ChartedCorners.ofJet corners image.chart.axis first jet)
  else .unresolved (Arithmetic.le_of_not_gt_direct positive)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
