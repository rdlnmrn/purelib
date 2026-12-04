module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChordRadial
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.TangentComparisonBounds
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.GaussMap.Projective.Transversal
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.GaussMap
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # The actual radial tangent and original physical chord fan -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open GaussMap (chordDeterminant graphChord chordDeterminantAllowance abs_chordDeterminant_sub_le projectionScale
  projectionScale_eq_horizontal)
open CrossingSample (coordinate_add coordinate_sub coordinate_scale reweightTangentRate
  reweightTangentAllowance_le_halfPower displacement_sub_reweight_tangent_abs_le)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter}
variable {row column : Fin original.cells.length}
variable {first : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell))}
variable {jet : PolynomialJet first} {scale chord : Cell}

namespace Sample

/-- The horizontal matrix of the two actual corrected tangent vectors at the original midpoint. -/
@[expose] public def horizontalFrame (sample : Sample seed jet quarter extraDepth scale chord) : Matrix Rational :=
  let gradient := PolynomialJet.gradient first 2 sample.crossing.point
  let clock := sample.lift.clockDirection
  let time := sample.crossing.bracket.interval.lower
  let one := Transversal.tangent gradient clock (sample.lift.chartTangent 0 time)
  let two := Transversal.tangent gradient clock (sample.lift.chartTangent 1 time)
  ⟨one.t, two.t, one.r, two.r⟩

/-- The horizontal frame determinant is the original signed projection scale of the cached section sample. -/
public theorem horizontalFrame_det (sample : Sample seed jet quarter extraDepth scale chord) :
    let time := sample.crossing.bracket.interval.lower
    sample.horizontalFrame.determinant =
      projectionScale (PolynomialJet.gradient first 2 sample.crossing.point) sample.lift.clockDirection
        (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time) :=
  (projectionScale_eq_horizontal _ _ _ _ sample.gradient_clock_pos.ne').symm

end Sample

namespace CornerCrossings

variable {depth : Nat}

/-- The two exact coordinate bounds for using the original corrected chart tangent on an original radial chord. -/
public def tangentAllowance (seed : FaceLift prepared index weights) (spatialDepth : Nat) : Point Rational :=
  let clock := ((1 / 2 : Rational) ^ spatialDepth) ^ 2
  ⟨reweightTangentRate seed 0 * clock, reweightTangentRate seed 1 * clock⟩

/-- Bound the actual source chord against the corrected tangent in any original ambient coordinate.

Both original bracket samples and the actual radial reweighting pay the
corresponding coordinate of the tangent error. The retained error is
quadratic in the original spatial scale.
-/
public theorem physicalChord_coordinate_gap_le (corners : CornerCrossings original row column depth)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth)
    (slot : Fin 4) (axis : Fin 3) :
    let anchor := (original.samples.get row).get column
    let destination := cornerParameter (original.parameterBox row column) slot
    let step := radialChord anchor.parameter destination
    let time := anchor.crossing.bracket.interval.lower
    let tangent (direction : Fin 2) := Transversal.tangent
      (PolynomialJet.gradient original.first 2 anchor.crossing.point) anchor.lift.clockDirection
        (anchor.lift.chartTangent direction time)
    ratAbs ((corners.get slot).point axis - anchorPoint original row column axis -
      (step.x * spatialCoordinate (tangent 0) axis + step.y * spatialCoordinate (tangent 1) axis)) ≤
        reweightTangentRate seed axis * ((1 / 2 : Rational) ^ spatialDepth) ^ 2 := by
  let sample := (original.samples.get row).get column
  let cell := original.parameterBox row column
  let destination := cornerParameter cell slot
  have before := (original.parameterBox_contains_iff row column _).mp
    (original.parameterBox_contains_tag row column)
  have after := (original.parameterBox_contains_iff row column _).mp (cornerParameter_inside cell slot)
  let oldWeights := radialConvexWeightsIn sample.parameter (original.axisInterval_unit row)
    (original.axisInterval_unit column) before.1 before.2
  let newWeights := radialConvexWeightsIn destination (original.axisInterval_unit row)
    (original.axisInterval_unit column) after.1 after.2
  have same : sample.lift = seed.withWeights oldWeights := by
    obtain ⟨_, _, evidence⟩ := sample.chart_eq
    exact evidence
  let anchored : (seed.withWeights oldWeights).CrossingSample
      ((seed.withWeights oldWeights).interiorDepth + extraDepth) := same ▸ sample.crossing
  let copied := corners.get slot
  let last : (seed.withWeights newWeights).CrossingSample depth := copied
  let step := (1 / 2 : Rational) ^ spatialDepth
  have paid := (radialRectangle_pay sample.parameter destination (original.axisInterval row)
    (original.axisInterval column) (original.axisInterval_unit row) (original.axisInterval_unit column)
    before.1 before.2 after.1 after.2).trans
    ((radialRectangleBudget_dyadic spatialDepth (original.cells.get row) (original.cells.get column)
      (original.cells_eq ▸ List.getElem_mem row.isLt) (original.cells_eq ▸ List.getElem_mem column.isLt)).le)
  have initialEnough : (seed.withWeights oldWeights).interiorDepth ≤
      (seed.withWeights oldWeights).interiorDepth + extraDepth := Nat.le_add_right _ _
  have deep : spatialDepth + spatialDepth ≤ (seed.withWeights oldWeights).interiorDepth + extraDepth :=
    early.trans (Nat.le_add_left _ _)
  have difference (axis : Fin 3) := (displacement_sub_reweight_tangent_abs_le anchored last original.first
    initialEnough (5 * step) paid axis).trans
    (reweightTangentAllowance_le_halfPower anchored last original.first spatialDepth deep late paid axis)
  have coordinates {old new : FaceLift prepared index (radialWeights sample.parameter)} (equality : old = new)
      (oldSample : old.CrossingSample (old.interiorDepth + extraDepth)) (axis : Fin 3) :
      (equality ▸ oldSample : new.CrossingSample (new.interiorDepth + extraDepth)).point axis =
        oldSample.point axis := by
    cases equality
    rfl
  have clock {old new : FaceLift prepared index (radialWeights sample.parameter)} (equality : old = new)
      (oldSample : old.CrossingSample (old.interiorDepth + extraDepth)) :
      (equality ▸ oldSample : new.CrossingSample (new.interiorDepth + extraDepth)).bracket.interval.lower =
        oldSample.bracket.interval.lower := by
    cases equality
    rfl
  have position (axis : Fin 3) : anchored.point axis = sample.crossing.point axis :=
    coordinates same sample.crossing axis
  have time : anchored.bracket.interval.lower = sample.crossing.bracket.interval.lower :=
    clock same sample.crossing
  let oldGradient := PolynomialJet.gradient original.first 2 anchored.point
  let gradient := PolynomialJet.gradient original.first 2 sample.crossing.point
  have sameGradient : oldGradient = gradient := by
    unfold oldGradient gradient
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
    exact Vector3.ext ((equation.coordinateDerivative 0).eval_congr _ _ position)
      ((equation.coordinateDerivative 1).eval_congr _ _ position)
      ((equation.coordinateDerivative 2).eval_congr _ _ position)
  let crossed := sample.lift.clockDirection
  let factor (direction : Fin 2) := Transversal.tangent gradient crossed
    (sample.lift.chartTangent direction sample.crossing.bracket.interval.lower)
  let radial := radialChord sample.parameter destination
  have struck :
      ratAbs (last.point axis - sample.crossing.point axis -
        (radial.x * spatialCoordinate (factor 0) axis + radial.y * spatialCoordinate (factor 1) axis)) ≤
        reweightTangentRate seed axis * step ^ 2 := by
    have bound := difference axis
    change ratAbs (spatialCoordinate ((last.position.sub anchored.position).sub
      (Transversal.tangent oldGradient (seed.withWeights oldWeights).clockDirection
        (seed.reweightTangent oldWeights newWeights anchored.bracket.interval.lower))) axis) ≤ _ at bound
    rw [seed.reweightTangent_corrected_eq] at bound
    rw [coordinate_sub, coordinate_sub, coordinate_add, coordinate_scale, coordinate_scale,
      last.position_eq, anchored.position_eq, spatialCoordinate_assembled, spatialCoordinate_assembled,
      position axis, sameGradient, time, ← same] at bound
    have firstWeight : newWeights.val 1 - oldWeights.val 1 = radial.x :=
      (congrArg Point.x (radialChord_eq sample.parameter destination)).symm
    have lastWeight : newWeights.val 2 - oldWeights.val 2 = radial.y :=
      (congrArg Point.y (radialChord_eq sample.parameter destination)).symm
    rw [firstWeight, lastWeight] at bound
    exact bound
  exact struck

/-- The true physical chord to an actual refined corner is paid by the original corrected tangent remainder.

Both finite source observations use the original fiber geometry. The
spatial-cell widths bound the actual change of independent barycentric
weights. Refining both brackets to twice the spatial depth gives the
squared spatial scale of the retained two coordinate allowances.
-/
public theorem physicalChord_gap_le (corners : CornerCrossings original row column depth)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth)
    (slot : Fin 4) :
    let anchor := (original.samples.get row).get column
    let destination := cornerParameter (original.parameterBox row column) slot
    let localStep := radialChord anchor.parameter destination
    let prediction := Graph.hessianPrediction anchor.horizontalFrame localStep.x localStep.y
    let observed := graphChord (anchorPoint original row column) (corners.get slot).point
    let allowance := tangentAllowance seed spatialDepth
    ratAbs (observed.x - prediction.x) ≤ allowance.x ∧
      ratAbs (observed.y - prediction.y) ≤ allowance.y := by
  let anchor := (original.samples.get row).get column
  let destination := cornerParameter (original.parameterBox row column) slot
  let radial := radialChord anchor.parameter destination
  let factor (direction : Fin 2) := Transversal.tangent (PolynomialJet.gradient original.first 2 anchor.crossing.point)
    anchor.lift.clockDirection (anchor.lift.chartTangent direction anchor.crossing.bracket.interval.lower)
  let center := anchorPoint original row column
  let step := (1 / 2 : Rational) ^ spatialDepth
  constructor
  · change ratAbs ((corners.get slot).point 0 - center 0 -
      ((factor 0).t * radial.x + (factor 1).t * radial.y)) ≤ reweightTangentRate seed 0 * step ^ 2
    rw [mul_comm (factor 0).t radial.x, mul_comm (factor 1).t radial.y]
    exact corners.physicalChord_coordinate_gap_le early late slot 0
  · change ratAbs ((corners.get slot).point 1 - center 1 -
      ((factor 0).r * radial.x + (factor 1).r * radial.y)) ≤ reweightTangentRate seed 1 * step ^ 2
    rw [mul_comm (factor 0).r radial.x, mul_comm (factor 1).r radial.y]
    exact corners.physicalChord_coordinate_gap_le early late slot 1

/-- The tangent prediction for one perimeter chord uses the same sampled original midpoint and radial coordinates. -/
@[expose] public def predictedChord (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) (slot : Fin 4) : Point Rational :=
  let anchor := (original.samples.get row).get column
  let step := radialChord anchor.parameter (cornerParameter (original.parameterBox row column) slot)
  Graph.hessianPrediction anchor.horizontalFrame step.x step.y

/-- The exact sum of the four original physical chord determinant error allowances. -/
public def tangentAreaAllowance (corners : CornerCrossings original row column depth) : Rational :=
  let center := anchorPoint original row column
  let budget := tangentAllowance seed spatialDepth
  sumFin fun slot : Fin 4 =>
    chordDeterminantAllowance (graphChord center (corners.get slot).point)
      (graphChord center (corners.get (next slot)).point) (predictedChord original row column slot)
      (predictedChord original row column (next slot)) budget budget

/-- The true lifted physical fan differs from the exact original radial tangent area by the paid local bounds. -/
public theorem abs_physicalArea_sub_tangent_le (corners : CornerCrossings original row column depth)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth) :
    let sample := (original.samples.get row).get column
    let cell := original.parameterBox row column
    ratAbs (corners.physicalArea - sample.horizontalFrame.determinant *
      (boxContent cell * (cell.xLower + cell.xUpper))) ≤ corners.tangentAreaAllowance := by
  let sample := (original.samples.get row).get column
  let cell := original.parameterBox row column
  rw [corners.physicalArea_eq]
  change ratAbs (_ - sample.horizontalFrame.determinant *
    (boxContent cell * (cell.xLower + cell.xUpper))) ≤ _
  rw [← linearizedRadialFan_eq cell sample.parameter sample.horizontalFrame, ← sumFin_sub]
  refine (abs_sumFin_le _).trans (sumFin_le fun slot => ?_)
  have first := corners.physicalChord_gap_le early late slot
  have last := corners.physicalChord_gap_le early late (next slot)
  let center := anchorPoint original row column
  let budget := tangentAllowance seed spatialDepth
  exact abs_chordDeterminant_sub_le
    (first := graphChord center (corners.get slot).point) (last := graphChord center (corners.get (next slot)).point)
    (predictedFirst := predictedChord original row column slot)
    (predictedLast := predictedChord original row column (next slot))
    (firstError := budget) (lastError := budget) first.1 first.2 last.1 last.2

/-- The exact lifted radial fan weight is twice the original signed observation's spatial weight. -/
public theorem areaWeight_eq (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (row column : Fin original.cells.length) :
    let region := original.parameterBox row column
    boxContent region * (region.xLower + region.xUpper) = 2 * original.spatialWeight row column := by
  let region := original.parameterBox row column
  let sample := (original.samples.get row).get column
  let scale := original.cells.get row
  let chord := original.cells.get column
  have endpoints := original.parameterBox_endpoints row column
  rw [original.spatialWeight_eq, sample.parameter_eq, tag_eq]
  change boxContent region * (region.xLower + region.xUpper) = 2 * (scale.signedLength *
    chord.signedLength * scale.midpoint)
  dsimp only [boxContent, Rational.Box.widthX, Rational.Box.widthY, Cell.signedLength]
  rw [endpoints.1, endpoints.2.1, endpoints.2.2.1, endpoints.2.2.2, Cell.midpoint_eq]
  let value := scale.start + scale.finish
  have cancelled := Fraction.Field.div_mul_cancel_of_ne value 2 (by decide +kernel)
  calc
    _ = (scale.finish - scale.start) * (chord.finish - chord.start) * ((value / 2) * 2) := by rw [cancelled]
    _ = _ := by ring1

/-- The actual physical chord fan is compared to the exact projection term used by the original spatial observation. -/
public theorem abs_physicalArea_sub_spatial_le (corners : CornerCrossings original row column depth)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ depth) :
    let sample := (original.samples.get row).get column
    let time := sample.crossing.bracket.interval.lower
    let scale := projectionScale (PolynomialJet.gradient original.first 2 sample.crossing.point)
      sample.lift.clockDirection (sample.lift.chartTangent 0 time) (sample.lift.chartTangent 1 time)
    ratAbs (corners.physicalArea - scale * (2 * original.spatialWeight row column)) ≤
      corners.tangentAreaAllowance := by
  have compared := corners.abs_physicalArea_sub_tangent_le early late
  dsimp only at compared
  rw [areaWeight_eq, Sample.horizontalFrame_det] at compared
  exact compared

end CornerCrossings
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
