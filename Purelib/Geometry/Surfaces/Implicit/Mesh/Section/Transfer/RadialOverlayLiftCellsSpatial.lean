module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftCellsCoordinates
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialProjective
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialFloor
-- Read the unchanged quarterAt construction under reweighting of its original cached face.
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLift
import Purelib.Integration.Partition.Interval.Reading
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling.Spatial
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs

/-! # Actual original midpoint to common leaf lift motion -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights CurvatureObservation weightGap weightGap_eq spatialPointGap_le_halfPower)
open FaceLift.CurvatureObservation (radialConvexWeightsIn radialRectangle_pay radialRectangleBudget_dyadic)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {index : Fin mesh.flat.faceCount}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational} {target : OverlapBoundary.Face mesh center}
  {weights : Fin 3 → Rational} {seed : FaceLift mesh index weights}
  {spatial extra : Nat} {quarter : QuarterPeriod.Quadrature}

/-- Transport a retained crossing along equal original lifts without changing its readout. -/
private theorem crossingPoint_cast {w : Fin 3 → Rational} {first last : FaceLift mesh index w}
    (same : first = last) (sample : first.CrossingSample (first.interiorDepth + extra)) (axis : Fin 3) :
    (same ▸ sample : last.CrossingSample (last.interiorDepth + extra)).point axis = sample.point axis := by
  cases same
  rfl

/-- The original cached midpoint's coefficient family keeps its original radial parameter. -/
private def cellTagWeights (original : CurvatureObservation seed spatial extra quarter)
    (row column : Fin original.cells.length) : ConvexWeights :=
  let originalSample := (original.samples.get row).get column
  let scale := original.axisInterval_unit row
  let chord := original.axisInterval_unit column
  let contained := (original.parameterBox_contains_iff row column _).mp
    (original.parameterBox_contains_tag row column)
  radialConvexWeightsIn originalSample.parameter scale chord contained.1 contained.2

/-- The original radial rectangle pays the movement of both actual unchanged coefficient families. -/
private theorem nativeCell_weightGap_le (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureObservation seed spatial extra quarter) (row column : Fin original.cells.length)
    (tag : ConvexWeights) (inside : placed.nativeCellContains rows original row column tag) :
    let native := (placed.2.faceCoordinates rows tag.val tag.property.1 tag.property.2).val
    weightGap (cellTagWeights original row column) native ≤ 5 * (1 / 2 : Rational) ^ spatial := by
  let originalSample := (original.samples.get row).get column
  let parameter := placed.nativeCellParameter rows original row column tag inside
  let scale := original.axisInterval row
  let chord := original.axisInterval column
  let unitScale := original.axisInterval_unit row
  let unitChord := original.axisInterval_unit column
  have start := (original.parameterBox_contains_iff row column _).mp
    (original.parameterBox_contains_tag row column)
  have finish := (original.parameterBox_contains_iff row column _).mp parameter.property.1
  let initialWeights := cellTagWeights original row column
  let radialWeightsAtTag := radialConvexWeightsIn parameter.val unitScale unitChord finish.1 finish.2
  let nativeWeights := (placed.2.faceCoordinates rows tag.val tag.property.1 tag.property.2).val
  have equal : weightGap initialWeights nativeWeights = weightGap initialWeights radialWeightsAtTag := by
    rw [weightGap_eq, weightGap_eq]
    exact sumFin_congr fun slot => congrArg
      (fun value : Rational => Fraction.abs (initialWeights.val slot - value))
      (placed.nativeCellParameter_weight rows original row column tag inside slot)
  have allowance := (radialRectangle_pay originalSample.parameter parameter.val scale chord
    unitScale unitChord start.1 start.2 finish.1 finish.2).trans
    ((radialRectangleBudget_dyadic spatial (original.cells.get row) (original.cells.get column)
      (original.cells_eq ▸ List.getElem_mem row.isLt) (original.cells_eq ▸ List.getElem_mem column.isLt)).le)
  change weightGap initialWeights nativeWeights ≤ _
  exact equal.symm ▸ allowance

/-- The actual placed common crossing moves from the original cached midpoint at the same cell's dyadic rate.

The assumption that the common tag belongs to the selected original
radial cell comes from the exact paired clip. Both finite lifts use
the original seed and retained extra depth; neither is replaced by an
independently reconstructed root.
-/
public theorem nativeCrossingAt_cellGap_le (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureObservation seed spatial extra quarter) (row column : Fin original.cells.length)
    (tag : ConvexWeights) (inside : placed.nativeCellContains rows original row column tag)
    (deep : spatial ≤ extra) (axis : Fin 3) :
    Fraction.abs ((placed.nativeCrossingAt rows seed tag extra).point axis -
      ((original.samples.get row).get column).crossing.point axis) ≤
      seed.spatialRate axis * (1 / 2 : Rational) ^ spatial := by
  let originalSample := (original.samples.get row).get column
  let initialWeights := cellTagWeights original row column
  let nativeWeights := (placed.2.faceCoordinates rows tag.val tag.property.1 tag.property.2).val
  have allowance := placed.nativeCell_weightGap_le rows original row column tag inside
  let initialLift := seed.withWeights initialWeights
  let lastLift := seed.withWeights nativeWeights
  have same : originalSample.lift = initialLift := by
    obtain ⟨_, _, same⟩ := originalSample.chart_eq
    exact same
  let initial : initialLift.CrossingSample (initialLift.interiorDepth + extra) := same ▸ originalSample.crossing
  let last := lastLift.crossingSample (lastLift.interiorDepth + extra)
  have initialRead : initial.point axis = originalSample.crossing.point axis :=
    crossingPoint_cast same originalSample.crossing axis
  have lastRead : (placed.nativeCrossingAt rows seed tag extra).point axis = last.point axis :=
    placed.nativeCrossingAt_point rows seed tag extra axis
  have paid := spatialPointGap_le_halfPower initial last spatial
    (deep.trans (Nat.le_add_left extra initialLift.interiorDepth))
    (deep.trans (Nat.le_add_left extra lastLift.interiorDepth))
    allowance axis
  rw [lastRead, ← initialRead, Bounds.Abs.abs_sub_comm_direct]
  exact paid

/-- The original period density is unchanged when a crossing is transported along equal lifts. -/
private theorem crossingPeriod_cast {w : Fin 3 → Rational} {first last : FaceLift mesh index w}
    (same : first = last) (sample : first.CrossingSample (first.interiorDepth + extra))
    {leaf : Box} {ranges : DerivativeRanges equation leaf} (jet : PolynomialJet ranges) (auxiliary : Rational) :
    let moved : last.CrossingSample (last.interiorDepth + extra) := same ▸ sample
    Transversal.periodDensity (PolynomialJet.gradient ranges 2 moved.point) last.clockDirection
        (last.chartTangent 0 moved.bracket.interval.lower) (last.chartTangent 1 moved.bracket.interval.lower)
        (jet.hessian 2 moved.point) auxiliary =
      Transversal.periodDensity (PolynomialJet.gradient ranges 2 sample.point) first.clockDirection
        (first.chartTangent 0 sample.bracket.interval.lower) (first.chartTangent 1 sample.bracket.interval.lower)
        (jet.hessian 2 sample.point) auxiliary := by
  cases same
  rfl

/-- Pay the native quarter movement from its original cached midpoint to the actual common tag.

The checked radial cell supplies the dyadic coefficient bound. One
original face coefficient pays all of its cell retags at the same
available interior and spatial depths.
-/
public theorem quarterAt_cellGap_le (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (reading : CurvatureReading mesh spatial extra quarter)
    (tag : ConvexWeights) (row column : Fin ((reading.faces.get index).2.cells.length))
    (inside : placed.nativeCellContains rows (reading.faces.get index).2 row column tag)
    (refined : 0 < extra) (deep : spatial ≤ extra) :
    let face := reading.faces.get index
    Fraction.abs (placed.quarterAt rows reading tag - ((face.2.samples.get row).get column).quarterRead) ≤
      face.1.quarterMotionRate face.2.jet * (1 / 2 : Rational) ^ spatial := by
  let face := reading.faces.get index
  let seed := face.1
  let original := face.2
  let originalSample := (original.samples.get row).get column
  let initialWeights := cellTagWeights original row column
  let nativeWeights := (placed.2.faceCoordinates rows tag.val tag.property.1 tag.property.2).val
  let initialLift := seed.withWeights initialWeights
  let lastLift := seed.withWeights nativeWeights
  have same : originalSample.lift = initialLift := by
    obtain ⟨_, _, same⟩ := originalSample.chart_eq
    exact same
  let initial : initialLift.CrossingSample (initialLift.interiorDepth + extra) := same ▸ originalSample.crossing
  let last := lastLift.crossingSample (lastLift.interiorDepth + extra)
  have earlyDeep := deep.trans (Nat.le_add_left extra initialLift.interiorDepth)
  have lateDeep := deep.trans (Nat.le_add_left extra lastLift.interiorDepth)
  have initialInterior : initialLift.interiorDepth + 1 ≤ initialLift.interiorDepth + extra :=
    Nat.add_le_add_left refined _
  have lastInterior : lastLift.interiorDepth + 1 ≤ lastLift.interiorDepth + extra :=
    Nat.add_le_add_left refined _
  let firstPeriod := initial.preparePeriodDensity original.jet ((Nat.le_succ _).trans initialInterior)
  let lastPeriod := last.preparePeriodDensity original.jet ((Nat.le_succ _).trans lastInterior)
  have before : originalSample.quarterRead = Cell.taggedReading quarter.cells firstPeriod.val := by
    rw [originalSample.quarterRead_eq]
    apply Cell.taggedReading_congr
    intro cell _
    rw [originalSample.period_eq, firstPeriod.property]
    exact (crossingPeriod_cast same originalSample.crossing original.jet cell.start).symm
  have after : placed.quarterAt rows reading tag = Cell.taggedReading quarter.cells lastPeriod.val := by
    unfold quarterAt nativeCrossingAt liftAt
    rfl
  change Fraction.abs (placed.quarterAt rows reading tag - originalSample.quarterRead) ≤ _
  rw [before, after]
  exact FaceLift.crossingQuarter_sub_le original.jet quarter initial last spatial earlyDeep lateDeep
    initialInterior lastInterior (placed.nativeCell_weightGap_le rows original row column tag inside)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed
