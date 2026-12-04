module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordInverseCyclic
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordTangent
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Quarter
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.GaussMapProjective
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Coordinates.Frame
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Signed quarter readings on the actual projected original radial cells -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap
open GaussMap.Census (Named)
open CrossingSample (reweightTangentRate reweightTangentRates reweightTangentRates_eq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed spatialDepth extraDepth quarter}
  {row column : Fin original.cells.length} {depth : Nat}
  {corners : CornerCrossings original row column depth} {axis : Fin 3}

namespace ChartedCorners

/-- The original corrected tangent at the particular retained sample. -/
private def sampledTangent (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (direction : Fin 2) : Vector3 Rational :=
  let sample := (original.samples.get row).get column
  let time := sample.crossing.bracket.interval.lower
  Transversal.tangent (PolynomialJet.gradient original.first 2 sample.crossing.point)
    sample.lift.clockDirection (sample.lift.chartTangent direction time)

/-- The actual two corrected tangent directions, in the selected chart's two physical coordinates. -/
public def frame (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (axis : Fin 3) : Matrix Rational :=
  let sample := (original.samples.get row).get column
  let time := sample.crossing.bracket.interval.lower
  let gradient := PolynomialJet.gradient original.first 2 sample.crossing.point
  let clock := sample.lift.clockDirection
  let corrected (direction : Fin 2) :=
    chartPoint axis (Transversal.tangent gradient clock (sample.lift.chartTangent direction time))
  let a := corrected 0
  let b := corrected 1
  ⟨a.t, b.t, a.r, b.r⟩

/-- The charted tangent frame's determinant is its signed physical projection scale. -/
public theorem frame_det (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (axis : Fin 3) :
    let sample := (original.samples.get row).get column
    let time := sample.crossing.bracket.interval.lower
    let gradient := chartPoint axis (PolynomialJet.gradient original.first 2 sample.crossing.point)
    let clock := chartPoint axis sample.lift.clockDirection
    let first := chartPoint axis (sample.lift.chartTangent 0 time)
    let last := chartPoint axis (sample.lift.chartTangent 1 time)
    (frame original row column axis).determinant = projectionScale gradient clock first last := by
  let sample := (original.samples.get row).get column
  let time := sample.crossing.bracket.interval.lower
  let gradient := chartPoint axis (PolynomialJet.gradient original.first 2 sample.crossing.point)
  let clock := chartPoint axis sample.lift.clockDirection
  let a := chartPoint axis (sample.lift.chartTangent 0 time)
  let b := chartPoint axis (sample.lift.chartTangent 1 time)
  have regular : gradient.dot clock ≠ 0 := by
    unfold gradient clock
    rw [chartPoint_dot]
    exact sample.gradient_clock_pos.ne'
  change _ = projectionScale gradient clock a b
  rw [projectionScale_eq_horizontal gradient clock a b regular]
  unfold gradient clock a b
  rw [chartPoint_tangent, chartPoint_tangent]
  exact (rfl)

/-- Project each coordinate of the existing ambient tangent error into the two actual chart slots. -/
public def tangentAllowance (seed : FaceLift prepared index weights) (spatialDepth : Nat) (axis : Fin 3) :
    Point Rational :=
  let scale := ((1 / 2 : Rational) ^ spatialDepth) ^ 2
  let rates := reweightTangentRates seed ((coordinateOrder axis).forward 0) ((coordinateOrder axis).forward 1)
  ⟨rates.1 * scale, rates.2 * scale⟩

/-- The tangent prediction uses the actual original radial displacement in the selected physical chart. -/
@[expose] public def predictedChord (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (axis : Fin 3) (slot : Fin 4) : Point Rational :=
  let anchor := (original.samples.get row).get column
  let step := radialChord anchor.parameter (cornerParameter (original.parameterBox row column) slot)
  Graph.hessianPrediction (frame original row column axis) step.x step.y

/-- Both physical coordinates of the actual charted chord preserve their original ambient-axis payments. -/
public theorem chord_gap_le (source : ChartedCorners corners axis)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth)
    (slot : Fin 4) :
    let actual := graphChord (spatialCoordinate source.anchor.val) (spatialCoordinate (source.points.get slot).val)
    let predicted := predictedChord original row column axis slot
    let budget := tangentAllowance seed spatialDepth axis
    ratAbs (actual.x - predicted.x) ≤ budget.x ∧ ratAbs (actual.y - predicted.y) ≤ budget.y := by
  let sample := (original.samples.get row).get column
  let radial := radialChord sample.parameter (cornerParameter (original.parameterBox row column) slot)
  let a := chartPoint axis (sampledTangent original row column 0)
  let b := chartPoint axis (sampledTangent original row column 1)
  let scales := ((1 / 2 : Rational) ^ spatialDepth) ^ 2
  have ar (coordinate : Fin 3) : spatialCoordinate a coordinate =
      spatialCoordinate (sampledTangent original row column 0) ((coordinateOrder axis).forward coordinate) :=
    chartPoint_coordinate _ _ _
  have br (coordinate : Fin 3) : spatialCoordinate b coordinate =
      spatialCoordinate (sampledTangent original row column 1) ((coordinateOrder axis).forward coordinate) :=
    chartPoint_coordinate _ _ _
  dsimp only [tangentAllowance]
  rw [reweightTangentRates_eq]
  constructor
  · change ratAbs (spatialCoordinate (source.points.get slot).val 0 - spatialCoordinate source.anchor.val 0 -
      (spatialCoordinate a 0 * radial.x + spatialCoordinate b 0 * radial.y)) ≤
      reweightTangentRate seed ((coordinateOrder axis).forward 0) * scales
    rw [source.point_coordinate, source.anchor_coordinate, mul_comm (spatialCoordinate a 0) radial.x,
      mul_comm (spatialCoordinate b 0) radial.y, ar, br]
    exact corners.physicalChord_coordinate_gap_le early late slot ((coordinateOrder axis).forward 0)
  · change ratAbs (spatialCoordinate (source.points.get slot).val 1 - spatialCoordinate source.anchor.val 1 -
      (spatialCoordinate a 1 * radial.x + spatialCoordinate b 1 * radial.y)) ≤
      reweightTangentRate seed ((coordinateOrder axis).forward 1) * scales
    rw [source.point_coordinate, source.anchor_coordinate, mul_comm (spatialCoordinate a 1) radial.x,
      mul_comm (spatialCoordinate b 1) radial.y, ar, br]
    exact corners.physicalChord_coordinate_gap_le early late slot ((coordinateOrder axis).forward 1)

/-- The charted fan uses the same four tangent-error payments and one shared original frame. -/
public def tangentAreaAllowance (source : ChartedCorners corners axis) : Rational :=
  let center := spatialCoordinate source.anchor.val
  let budget := tangentAllowance seed spatialDepth axis
  let tangent := frame original row column axis
  let anchor := ((original.samples.get row).get column).parameter
  let cell := original.parameterBox row column
  let predict (slot : Fin 4) :=
    let step := radialChord anchor (cornerParameter cell slot)
    Graph.hessianPrediction tangent step.x step.y
  sumFin fun slot : Fin 4 =>
    chordDeterminantAllowance (graphChord center (spatialCoordinate (source.points.get slot).val))
      (graphChord center (spatialCoordinate (source.points.get (next slot)).val))
      (predict slot) (predict (next slot)) budget budget

/-- The shared frame pays the original four ordered tangent errors exactly. -/
public theorem tangentAreaAllowance_eq (source : ChartedCorners corners axis) :
    source.tangentAreaAllowance =
      let center := spatialCoordinate source.anchor.val
      let budget := tangentAllowance seed spatialDepth axis
      sumFin fun slot : Fin 4 =>
        chordDeterminantAllowance (graphChord center (spatialCoordinate (source.points.get slot).val))
          (graphChord center (spatialCoordinate (source.points.get (next slot)).val))
          (predictedChord original row column axis slot) (predictedChord original row column axis (next slot))
          budget budget := (rfl)

/-- The actual charted physical fan is paid by the original radial tangent area in that chart. -/
public theorem abs_physicalArea_sub_spatial_le (source : ChartedCorners corners axis)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth) :
    ratAbs (source.physicalArea -
      (frame original row column axis).determinant * (2 * original.spatialWeight row column)) ≤
      source.tangentAreaAllowance := by
  let sample := (original.samples.get row).get column
  let cell := original.parameterBox row column
  rw [source.physicalArea_eq, ← areaWeight_eq original row column]
  rw [← linearizedRadialFan_eq cell sample.parameter (frame original row column axis), ← sumFin_sub]
  refine (abs_sumFin_le _).trans (sumFin_le fun slot => ?_)
  have first := source.chord_gap_le early late slot
  have last := source.chord_gap_le early late (next slot)
  exact abs_chordDeterminant_sub_le first.1 first.2 last.1 last.2

/-- Rotate the full original sampled frame and Hessian without changing the actual cached quarter reading. -/
public theorem quarterRead_eq (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (axis : Fin 3) :
    let sample := (original.samples.get row).get column
    let time := sample.crossing.bracket.interval.lower
    let gradient := chartPoint axis (PolynomialJet.gradient original.first 2 sample.crossing.point)
    let clock := chartPoint axis sample.lift.clockDirection
    let first := chartPoint axis (sample.lift.chartTangent 0 time)
    let last := chartPoint axis (sample.lift.chartTangent 1 time)
    let matrix := chartMatrix axis (original.jet.hessian 2 sample.crossing.point)
    sample.quarterRead = Cell.taggedReading quarter.cells
      (Transversal.periodDensity gradient clock first last matrix) := by
  let sample := (original.samples.get row).get column
  let time := sample.crossing.bracket.interval.lower
  have interior := sample.crossing.clock_interior (Nat.le_add_right sample.lift.interiorDepth extraDepth)
  refine sample.quarterRead_eq.trans (Cell.taggedReading_congr _ (fun cell _ => ?_))
  exact (sample.period_eq cell.start).trans (chartMatrix_periodDensity axis _ _ _ _ _ _
    sample.gradient_clock_pos.ne' (sample.lift.chartFrame_ne_zero time interior.1 interior.2)).symm

/-- The signed auxiliary coefficient of doubled physical area in the selected cyclic chart. -/
public def quarterFactor (source : ChartedCorners corners axis) : Rational :=
  let sample := (original.samples.get row).get column
  let gradient := chartPoint axis (PolynomialJet.gradient original.first 2 sample.crossing.point)
  let hemisphere : Rational := if 0 < gradient.s then 1 else -1
  let area := Cell.taggedReading quarter.cells (projectiveAreaSlice (projectiveCoordinates gradient))
  (hemisphere * source.jacobian * area) / 2

/-- The actual projected tag of the same original calibrated radial sample. -/
@[expose] public def projectedTag (source : ChartedCorners corners axis) : Point Rational :=
  projectiveCoordinates (PolynomialJet.gradient source.first 2 (spatialCoordinate source.anchor.val))

/-- The outward hemisphere of the same original sampled gradient in the retained chart. -/
public def projectedHemisphere (source : ChartedCorners corners axis) : Rational :=
  let gradient := PolynomialJet.gradient source.first 2 (spatialCoordinate source.anchor.val)
  if 0 < gradient.s then 1 else -1

/-- The outward hemisphere has unit absolute value. -/
public theorem abs_projectedHemisphere_eq_one (source : ChartedCorners corners axis) :
    ratAbs source.projectedHemisphere = 1 := by
  let gradient := PolynomialJet.gradient source.first 2 (spatialCoordinate source.anchor.val)
  change ratAbs (if 0 < gradient.s then 1 else -1) = 1
  by_cases positive : 0 < gradient.s
  · rw [ite_eq_left positive]
    decide +kernel
  · rw [ite_eq_right positive]
    decide +kernel

/-- The original outward sign times the positive target period at that same projected tag. -/
public def projectedCoefficient (source : ChartedCorners corners axis) : Rational :=
  let gradient := PolynomialJet.gradient source.first 2 (spatialCoordinate source.anchor.val)
  let hemisphere : Rational := if 0 < gradient.s then 1 else -1
  hemisphere * projectiveQuarterArea quarter (projectiveCoordinates gradient)

/-- The same original normal determines both the projected outward sign and the retained tag. -/
public theorem projectedCoefficient_eq (source : ChartedCorners corners axis) :
    source.projectedCoefficient =
      source.projectedHemisphere * projectiveQuarterArea quarter source.projectedTag := (rfl)

/-- The physical quarter multiplier is the actual signed projected coefficient times half the Jacobian. -/
public theorem quarterFactor_eq_projected (source : ChartedCorners corners axis) :
    source.quarterFactor = source.jacobian * (source.projectedCoefficient / 2) := by
  have gradient := source.anchorGradient_eq.trans (chartPoint_gradient axis original.first
    (anchorPoint original row column)).symm
  unfold quarterFactor projectedCoefficient
  rw [gradient]
  let g := chartPoint axis (PolynomialJet.gradient original.first 2 (anchorPoint original row column))
  let sign : Rational := if 0 < g.s then 1 else -1
  let area := projectiveQuarterArea quarter (projectiveCoordinates g)
  change sign * source.jacobian * area / 2 = source.jacobian * (sign * area / 2)
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Read the actual frame, derivatives, and selected finite period bound at the retained original sample. -/
private def projectiveAllowanceUsing (_source : ChartedCorners corners axis) (domain : Option Bounds) : Rational :=
  let sample := (original.samples.get row).get column
  let time := sample.crossing.bracket.interval.lower
  let gradient := chartPoint axis (PolynomialJet.gradient original.first 2 sample.crossing.point)
  let clock := chartPoint axis sample.lift.clockDirection
  let first := chartPoint axis (sample.lift.chartTangent 0 time)
  let last := chartPoint axis (sample.lift.chartTangent 1 time)
  let matrix := chartMatrix axis (original.jet.hessian 2 sample.crossing.point)
  match domain with
  | none => projectivePeriodEnvelope quarter gradient clock first last matrix
  | some band => projectivePeriodAllowance quarter gradient clock first last matrix band

/-- The rotating chart's original projective-area error on the given calibration interval. -/
public def projectiveAllowance (source : ChartedCorners corners axis) (domain : Bounds) : Rational :=
  source.projectiveAllowanceUsing (some domain)

/-- The left-tag envelope uses the same original signed coefficient without evaluating the calibration rate. -/
public def projectiveEnvelope (source : ChartedCorners corners axis) : Rational :=
  source.projectiveAllowanceUsing none

/-- The uncalibrated period envelope bounds the allowance of the same original signed sample. -/
public theorem projectiveAllowance_le_envelope (source : ChartedCorners corners axis) (domain : Bounds) :
    source.projectiveAllowance domain ≤ source.projectiveEnvelope :=
  projectivePeriodAllowance_le_envelope _ _ _ _ _ _ domain

/-- Calibrate the original signed sample against the actual tangent area in its selected chart. -/
public theorem abs_term_sub_radialQuarter_le (source : ChartedCorners corners axis)
    (image : ProjectiveImage original row column) (sameAxis : image.chart.axis = axis)
    (positive : 0 < image.pivotFloor) (domain : Bounds) (domainPositive : 0 < domain.lower)
    (unit : domain.Contains 1)
    (sourceIn : let sample := (original.samples.get row).get column
      let time := sample.crossing.bracket.interval.lower
      let g := PolynomialJet.gradient original.first 2 sample.crossing.point
      domain.Contains (Transversal.gram g sample.lift.clockDirection
        (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time)).determinant)
    (targetIn : let sample := (original.samples.get row).get column
      domain.Contains (projectiveQuadrance (projectiveCoordinates
        (chartPoint axis (PolynomialJet.gradient original.first 2 sample.crossing.point))))) :
    let sample := (original.samples.get row).get column
    let radial := original.spatialWeight row column
    ratAbs (sample.term - ((frame original row column axis).determinant * (2 * radial)) * source.quarterFactor) ≤
      radial * source.projectiveAllowance domain := by
  let sample := (original.samples.get row).get column
  let time := sample.crossing.bracket.interval.lower
  let g := chartPoint axis (PolynomialJet.gradient original.first 2 sample.crossing.point)
  let h := chartMatrix axis (original.jet.hessian 2 sample.crossing.point)
  let clock := chartPoint axis sample.lift.clockDirection
  let a := chartPoint axis (sample.lift.chartTangent 0 time)
  let b := chartPoint axis (sample.lift.chartTangent 1 time)
  let radial := original.spatialWeight row column
  let scale := projectionScale g clock a b
  let density := Cell.taggedReading quarter.cells (projectiveAreaSlice (projectiveCoordinates g))
  let hemisphere : Rational := if 0 < g.s then 1 else -1
  let factor := source.quarterFactor
  have regular : g.s ≠ 0 := by
    have nonzero := image.anchorPivot_ne_zero positive
    rw [sameAxis, image.anchor_eq, ← chartPoint_last axis] at nonzero
    exact nonzero
  have clockPos : 0 < g.dot clock := by
    unfold g clock
    rw [chartPoint_dot]
    exact sample.gradient_clock_pos
  have framePos : 0 < Vector3.determinant a b clock := by
    have interior := sample.crossing.clock_interior (Nat.le_add_right sample.lift.interiorDepth extraDepth)
    unfold a b clock
    rw [chartPoint_determinant]
    exact sample.lift.chartFrame_pos time interior.1 interior.2
  have gramInside : domain.Contains (Transversal.gram g clock a b).determinant := by
    unfold g clock a b
    rw [chartPoint_gram]
    exact sourceIn
  have jacobian_eq : source.jacobian = projectiveGraphJacobian g h := by
    unfold g h
    rw [chartPoint_gradient, chartMatrix_hessian]
    exact source.jacobian_eq_original
  have signed : outwardProjectiveJacobian g clock a b h = hemisphere * (scale * source.jacobian) := by
    rw [outwardProjectiveJacobian_eq g clock a b h regular clockPos framePos,
      projectiveJacobian_eq_projectionScale _ _ _ _ _ regular clockPos.ne', ← jacobian_eq]
    by_cases upper : 0 < g.s
    · rw [ite_eq_left upper]
      dsimp only [hemisphere]
      rw [ite_eq_left upper, one_mul]
    · rw [ite_eq_right upper]
      dsimp only [hemisphere]
      rw [ite_eq_right upper]
      ring1
  have projectiveTerm : radial * targetAreaReading quarter g clock a b h = (scale * (2 * radial)) * factor := by
    have target :
        targetAreaReading quarter g clock a b h = outwardProjectiveJacobian g clock a b h * density := by
      unfold density
      rw [targetAreaReading_eq, projectiveAreaReading_eq,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [target, signed]
    have cancelled : ((hemisphere * source.jacobian * density) / 2) * 2 =
        hemisphere * source.jacobian * density :=
      Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
    calc
      _ = radial * scale * (hemisphere * source.jacobian * density) := by ring1
      _ = radial * scale * (factor * 2) := by
        change _ = radial * scale * (((hemisphere * source.jacobian * density) / 2) * 2)
        rw [cancelled]
      _ = _ := by ring1
  have quarterPaid : ratAbs (sample.quarterRead - targetAreaReading quarter g clock a b h) ≤
      source.projectiveAllowance domain := by
    rw [ChartedCorners.quarterRead_eq original row column axis]
    exact transversalPeriodReading_sub_target_le quarter g clock a b h regular clockPos.ne' framePos.ne'
      domain domainPositive unit gramInside targetIn
  have radialPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct quarterPaid (original.spatialWeight_nonneg row column)
  rw [← Bounds.Abs.abs_of_nonnegative (original.spatialWeight_nonneg row column),
    ← Bounds.Abs.abs_mul_direct, mul_sub, ← original.term_eq_spatialWeight, projectiveTerm] at radialPaid
  rw [Bounds.Abs.abs_of_nonnegative (original.spatialWeight_nonneg row column)] at radialPaid
  rw [frame_det]
  exact radialPaid

end ChartedCorners

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
