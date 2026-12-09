module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminal
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Area
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenCartesian
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling
import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Geometry.Plane.RationalForm.Green.Directed
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring
-- The rectangle comparison expands the original chart, chord, and axis readings at the same tags.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenChart
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordRetag
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Variation
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.Side

/-! # Signed Green readings on original physical rectangles -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.List.Rat.Linear (sum_add sum_congr)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (ClipCell FillingSide)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The physical parameter rectangle is read in its original coordinates. -/
private def physicalMap : RationalMap := RationalMap.Affine.ofMatrix Matrix.identity ⟨0, 0⟩

/-- The original unscaled coordinate chart keeps the Jacobian of the identity. -/
private def physicalChart := RationalMap.Expressions.ofMap physicalMap

/-- Both original coordinate expressions have unit denominators. -/
private theorem physicalMap_unit : physicalMap.UnitDenominators :=
  ⟨RationalMap.Affine.coordinate_denominator Matrix.identity ⟨0, 0⟩ 0,
    RationalMap.Affine.coordinate_denominator Matrix.identity ⟨0, 0⟩ 1⟩

/-- The chart evaluates to its actual physical tag. -/
private theorem physicalMap_eval (point : Point Rational) : physicalMap.eval point = point := by
  unfold physicalMap
  rw [RationalMap.Affine.eval, Point.Vector.transform_identity]
  apply Point.ext <;> (change _ + (0 : Rational) = _; ring1)

/-- Acting on an original displacement leaves its direction and magnitude unchanged. -/
private theorem physicalChart_transform (point velocity : Point Rational) :
    Point.Vector.transform (Matrix.RationalFunctions.eval point.environment physicalChart.jacobian) velocity =
      velocity := by
  rw [RationalMap.Affine.jacobian Matrix.identity ⟨0, 0⟩ rfl physicalChart point]
  exact Point.Vector.transform_identity velocity

/-- The identity chart keeps the original signed area weight exactly. -/
private theorem physicalChart_determinant (point : Point Rational) :
    physicalChart.determinant.eval point.environment = 1 := by
  rw [RationalMap.Affine.determinant Matrix.identity ⟨0, 0⟩ rfl physicalChart point]
  decide +kernel

variable {model : Sparse Rational 2} {source : Canonical → Rational} {cell : ClipCell model source}

/-- The original signed graph Gaussian source on the physical rectangle's dyadic lower anchors. -/
@[expose] public def graphRectangleArea (box : Box) (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    Rational :=
  (Mesh.uniform box depth).reading (graphGaussianPeriodSource height grid)

/-- The original graph Gaussian source at the dyadic lower anchors of a strictly kept leaf. -/
public def graphKeptArea (_kept : ClipCell.Kept cell) (height : Sparse Rational 2)
    (grid : Quadrature) (depth : Nat) : Rational :=
  graphRectangleArea cell.sample.box height grid depth

/-- A leaf already tagged at its original anchor carries exactly the original stored Gaussian contribution.

This identifies the depth-zero reading only when the original tag is the
lower-left anchor of that same leaf and uses the same graph period source.
-/
public theorem graphKeptArea_anchor_eq (height : Sparse Rational 2) (grid : Quadrature)
    {original : ClipCell model (graphGaussianPeriodSource height grid)} (kept : ClipCell.Kept original)
    (tag : original.sample.tag.point = original.sample.box.anchor) :
    graphKeptArea kept height grid 0 = original.interior := by
  rw [kept.interior_eq]
  change graphGaussianPeriodSource height grid original.sample.box.anchor *
    Box.Content.boxContent original.sample.box = original.sample.value * original.sample.weight
  rw [original.sample.value_eq, original.sample.weight_eq, tag]

/-- The physical rectangle chart has unit Jacobian and leaves each original tag unchanged. -/
private theorem graphMappedArea_rectangle_eq (box : Box) (height : Sparse Rational 2)
    (grid : Quadrature) (depth : Nat) :
    graphMappedArea box height physicalChart grid depth = graphRectangleArea box height grid depth := by
  rw [graphMappedArea_eq]
  apply (Mesh.uniform box depth).reading_congr
  intro tag _
  dsimp only
  rw [physicalMap_eval, physicalChart_determinant]
  exact Fraction.Field.mul_one_direct _

/-- The native side contraction reads the unchanged physical affine segment. -/
private theorem physicalSide_eq (height : Sparse Rational 2) (box : Box)
    (side : Fin 4) (auxiliary time : Rational) :
    (box.sideCoefficient (Period.pulledForms physicalChart (graphCurvature height) auxiliary) side time).re =
      Box.affineCoefficient (periodConnection (graphCurvature height) auxiliary)
        (Corners.sideStart box side) (Corners.sideFinish box side) time := by
  let forms := periodConnection (graphCurvature height) auxiliary
  let pulled := Period.pulledForms physicalChart (graphCurvature height) auxiliary
  let first := Corners.sideStart box side
  let direction := Corners.sideFinish box side - first
  let tag := Affine.line first direction time
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let velocity : Point Rational := ⟨direction.re, direction.im⟩
  have defined : ∀ component, (forms.get component).Defined (environment (physicalMap.eval point)) :=
    periodConnection_defined (graphCurvature height) auxiliary _ (polynomialMetric_admitted height _)
  have same : value pulled point velocity = value forms point velocity := by
    unfold pulled Period.pulledForms
    rw [RationalMap.pullbackForm_value physicalChart (RationalMap.composeForm_original physicalMap forms)
      point velocity (physicalMap_unit.defined point) defined, physicalMap_eval, physicalChart_transform]
  change (box.sideCoefficient pulled side time).re = _
  rw [Box.sideCoefficient_value]
  exact same

/-- Adding two coefficient readings retains every original auxiliary tag and weight. -/
private theorem tagged_add (cells : List ClockCell) (first last : Rational → Rational) :
    ClockCell.taggedReading cells (fun time => first time + last time) =
      ClockCell.taggedReading cells first + ClockCell.taggedReading cells last := by
  unfold ClockCell.taggedReading
  rw [← sum_add]
  exact sum_congr _ _ cells (fun _ _ => by ring1)

/-- The same order of four sides is used for both native and Cartesian reads. -/
private theorem four_sum (f : Fin 4 → Rational) :
    (List.ofFn f).sum = f 0 + (f 1 + (f 2 + f 3)) := by
  rw [show List.ofFn f = [f 0, f 1, f 2, f 3] from rfl]
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = _
  ring1

/-- Normalized native Green uses exactly the four original affine directed sides. -/
private theorem graphMappedBoundary_physical_eq (box : Box) (height : Sparse Rational 2) (grid clock : Quadrature) :
    graphMappedBoundary box height physicalChart grid clock = (List.ofFn fun side : Fin 4 =>
      periodChordReading height grid clock (Corners.sideStart box side) (Corners.sideFinish box side)).sum := by
  let physical (side : Fin 4) (auxiliary : Rational) := ClockCell.taggedReading clock.cells
    (Box.affineCoefficient (periodConnection (graphCurvature height) auxiliary)
      (Corners.sideStart box side) (Corners.sideFinish box side))
  let chord (side : Fin 4) := periodChordReading height grid clock (Corners.sideStart box side)
    (Corners.sideFinish box side)
  let divisor := grid.fullTurnDenominator
  have slices (auxiliary : Rational) :
      Purelib.Geometry.Plane.RationalForm.Green.directedReading box
        (Period.pulledForms physicalChart (graphCurvature height) auxiliary) clock.cells =
        physical 0 auxiliary + (physical 1 auxiliary + (physical 2 auxiliary + physical 3 auxiliary)) := by
    unfold Purelib.Geometry.Plane.RationalForm.Green.directedReading
    rw [four_sum]
    have term (side : Fin 4) : ClockCell.taggedReading clock.cells
        (fun time => (box.sideCoefficient (Period.pulledForms physicalChart (graphCurvature height) auxiliary)
          side time).re) = physical side auxiliary :=
      ClockCell.taggedReading_congr _ (fun interval _ => physicalSide_eq height box side auxiliary interval.start)
    rw [term 0, term 1, term 2, term 3]
  have directed : Period.directedPeriod box physicalChart (graphCurvature height) grid clock.cells =
      ClockCell.taggedReading grid.cells
        (fun time => physical 0 time + (physical 1 time + (physical 2 time + physical 3 time))) := by
    unfold Period.directedPeriod
    exact ClockCell.taggedReading_congr _ (fun interval _ => slices interval.start)
  have word (side : Fin 4) : ClockCell.taggedReading grid.cells (physical side) / divisor = chord side := rfl
  unfold graphMappedBoundary
  rw [directed, tagged_add, tagged_add, tagged_add, four_sum]
  change _ = chord 0 + (chord 1 + (chord 2 + chord 3))
  rw [← word 0, ← word 1, ← word 2, ← word 3]
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The kept rectangle contributes its four original sides in the same order as the Cartesian sewing. -/
private def rectangleFace (box : Box) (side : Fin 4) : FillingSide box :=
  if side.val = 0 then .ofBoxFace box .x false
  else if side.val = 1 then .ofBoxFace box .y true
  else if side.val = 2 then .ofBoxFace box .x true
  else .ofBoxFace box .y false

/-- Each original directed corner is the appropriate endpoint of the same physical face. -/
private theorem rectangleFace_ends (box : Box) (side : Fin 4) :
    let face := rectangleFace box side
    (if face.increasing then face.point face.span.lower else face.point face.span.upper) =
      Corners.sideStart box side ∧
    (if face.increasing then face.point face.span.upper else face.point face.span.lower) =
      Corners.sideFinish box side := by
  have cases : ∀ value : Fin 4, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide +kernel
  rcases cases side with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Enumerate the complete rectangle's physical faces in original positive Cartesian order. -/
private def rectangleFaces (box : Box) : List (FillingSide box) := List.ofFn (rectangleFace box)

/-- The same strictly kept leaf contributes its original ordered physical face occurrences. -/
public def graphKeptFaces (_kept : ClipCell.Kept cell) : List (FillingSide cell.sample.box) :=
  rectangleFaces cell.sample.box

/-- The ordered face word is the literal bottom, right, top and left word used by Cartesian sewing. -/
public theorem graphKeptFaces_eq (kept : ClipCell.Kept cell) :
    graphKeptFaces kept = [FillingSide.ofBoxFace cell.sample.box .x false,
      FillingSide.ofBoxFace cell.sample.box .y true, FillingSide.ofBoxFace cell.sample.box .x true,
      FillingSide.ofBoxFace cell.sample.box .y false] := by
  unfold graphKeptFaces rectangleFaces
  rfl

/-- Read the same increasing-coordinate tags in the physical rectangle's four oriented sides. -/
public def graphRectangleBoundary (box : Box) (height : Sparse Rational 2)
    (grid : Quadrature) (depth : Nat) : Rational :=
  ((rectangleFaces box).map (fun side => side.flux depth (axisConnection height grid))).sum

/-- The four Cartesian terms of the full original physical rectangle. -/
public theorem graphRectangleBoundary_faces (box : Box) (height : Sparse Rational 2)
    (grid : Quadrature) (depth : Nat) :
    let coefficient := axisConnection height grid
    graphRectangleBoundary box height grid depth =
      (FillingSide.ofBoxFace box .x false).flux depth coefficient +
      (FillingSide.ofBoxFace box .y true).flux depth coefficient +
      (FillingSide.ofBoxFace box .x true).flux depth coefficient +
      (FillingSide.ofBoxFace box .y false).flux depth coefficient := by
  unfold graphRectangleBoundary rectangleFaces
  rw [show List.ofFn (rectangleFace box) = [FillingSide.ofBoxFace box .x false,
    FillingSide.ofBoxFace box .y true, FillingSide.ofBoxFace box .x true, FillingSide.ofBoxFace box .y false] from rfl]
  let read (original : FillingSide box) := original.flux depth (axisConnection height grid)
  let bottom := read (FillingSide.ofBoxFace box .x false)
  let right := read (FillingSide.ofBoxFace box .y true)
  let top := read (FillingSide.ofBoxFace box .x true)
  let left := read (FillingSide.ofBoxFace box .y false)
  change bottom + (right + (top + (left + 0))) = bottom + right + top + left
  ring1

/-- The kept rectangle reads the original sewing tags on each of its oriented physical sides. -/
public def graphKeptBoundary (_kept : ClipCell.Kept cell) (height : Sparse Rational 2)
    (grid : Quadrature) (depth : Nat) : Rational :=
  graphRectangleBoundary cell.sample.box height grid depth

/-- Exact endpoint corrections from the physical rectangle's descending side tags. -/
private def rectangleBoundaryCorrection (box : Box) (height : Sparse Rational 2)
    (grid : Quadrature) (depth : Nat) : Rational :=
  ((rectangleFaces box).map (fun side =>
    periodAxisCorrection height grid side.axis side.clock side.span side.increasing depth)).sum

/-- The top and left original sides contribute the exact endpoint corrections for reversed tags. -/
public def graphKeptBoundaryCorrection (_kept : ClipCell.Kept cell) (height : Sparse Rational 2)
    (grid : Quadrature) (depth : Nat) : Rational :=
  rectangleBoundaryCorrection cell.sample.box height grid depth

/-- The same directional tags match Cartesian sewing up to the measured face endpoint differences. -/
private theorem graphMappedBoundary_rectangle_eq (box : Box) (height : Sparse Rational 2)
    (grid clock : Quadrature) :
    graphMappedBoundary box height physicalChart grid clock =
      graphRectangleBoundary box height grid clock.depth + rectangleBoundaryCorrection box height grid clock.depth := by
  let face := rectangleFace box
  let chord (side : Fin 4) := periodChordReading height grid clock (Corners.sideStart box side)
    (Corners.sideFinish box side)
  let flux (side : Fin 4) := (face side).flux clock.depth (axisConnection height grid)
  let correction (side : Fin 4) := periodAxisCorrection height grid (face side).axis
    (face side).clock (face side).span (face side).increasing clock.depth
  have atSide (side : Fin 4) : chord side = flux side + correction side := by
    let original := face side
    have starts := (rectangleFace_ends box side).1
    have finishes := (rectangleFace_ends box side).2
    change periodChordReading height grid clock (Corners.sideStart box side) (Corners.sideFinish box side) = _
    rw [← starts, ← finishes]
    exact periodAxisChord_eq height grid clock original.axis original.clock original.span original.increasing
  rw [graphMappedBoundary_physical_eq, four_sum]
  unfold graphRectangleBoundary rectangleBoundaryCorrection rectangleFaces
  rw [show List.ofFn (rectangleFace box) = [face 0, face 1, face 2, face 3] from rfl]
  change chord 0 + (chord 1 + (chord 2 + chord 3)) =
    (flux 0 + (flux 1 + (flux 2 + (flux 3 + 0)))) +
      (correction 0 + (correction 1 + (correction 2 + (correction 3 + 0))))
  rw [atSide 0, atSide 1, atSide 2, atSide 3]
  ring1

/-- Compare the physical rectangle's lower-anchor Gaussian reading to its sewn-face flux.

The retained rectangle is already in physical coordinates. The fee pays
its normalized graph Green defect and the exact top and left reversed-tag
corrections on the same original Cartesian face intervals.
-/
public def graphRectangleGreen (box : Box) (height : Sparse Rational 2) (grid clock : Quadrature) :
    {fee : Rational // 0 ≤ fee ∧ Fraction.abs (graphRectangleArea box height grid clock.depth +
      graphRectangleBoundary box height grid clock.depth) ≤ fee} := by
  have enclosed (tag : Canonical) (inside : box.Contains tag) :
      box.Contains ⟨(physicalMap.eval ⟨tag.re, tag.im⟩).x, (physicalMap.eval ⟨tag.re, tag.im⟩).y⟩ := by
    rw [physicalMap_eval]
    exact inside
  have bound (tag : Canonical) (_ : box.Contains tag) :
      Fraction.abs (physicalChart.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) ≤ 1 := by
    rw [physicalChart_determinant]
    decide +kernel
  let native := graphMappedGreen box height physicalChart physicalMap_unit box enclosed 1 bound grid clock
  let defect := graphRectangleArea box height grid clock.depth + graphRectangleBoundary box height grid clock.depth
  let correction := rectangleBoundaryCorrection box height grid clock.depth
  have identity : defect + correction = graphMappedArea box height physicalChart grid clock.depth +
      graphMappedBoundary box height physicalChart grid clock := by
    rw [graphMappedArea_rectangle_eq box, graphMappedBoundary_rectangle_eq box]
    unfold defect
    ring1
  have observed := (congrArg Fraction.abs identity).trans_le native.property.2
  have cancel : defect = (defect + correction) + -correction := by ring1
  have estimate := (congrArg Fraction.abs cancel).trans_le (abs_add_le_direct (defect + correction) (-correction))
  rw [Bounds.Abs.abs_neg_direct] at estimate
  have paid := estimate.trans (Arithmetic.add_le_add_direct observed le_rfl)
  exact ⟨native.val + Fraction.abs correction, (Arithmetic.abs_nonneg_direct defect).trans paid, paid⟩

/-- The original strictly kept leaf specializes the same physical rectangle Green calculation. -/
public def graphKeptGreen (kept : ClipCell.Kept cell) (height : Sparse Rational 2) (grid clock : Quadrature) :
    {fee : Rational // 0 ≤ fee ∧ Fraction.abs (graphKeptArea kept height grid clock.depth +
      graphKeptBoundary kept height grid clock.depth) ≤ fee} :=
  graphRectangleGreen cell.sample.box height grid clock

/-- Pay the measured change from the original cached area tag to the rectangle's dyadic lower-anchor reading.

Both readings retain the same strictly kept physical rectangle and
normalized graph Gaussian source. The original observation still contributes
its own stored signed source and weight to the interior mask.
-/
public def graphKeptAreaRetagAllowance (height : Sparse Rational 2) (grid : Quadrature)
    {original : ClipCell model (graphGaussianPeriodSource height grid)} (kept : ClipCell.Kept original)
    (depth : Nat) : Rational :=
  Fraction.abs (original.interior - graphKeptArea kept height grid depth)

/-- The original cached interior and the same physical sewing flux satisfy the paid Green comparison.

The native Green fee retains the dyadic spatial reading. Its separate
measured retag fee pays the exact displacement from the original cached
contribution at whatever tag that original leaf used.
-/
public theorem graphKeptInteriorGreen_le (height : Sparse Rational 2) (grid clock : Quadrature)
    {original : ClipCell model (graphGaussianPeriodSource height grid)} (kept : ClipCell.Kept original) :
    Fraction.abs (original.interior + graphKeptBoundary kept height grid clock.depth) ≤
      (graphKeptGreen kept height grid clock).val + graphKeptAreaRetagAllowance height grid kept clock.depth := by
  let area := graphKeptArea kept height grid clock.depth
  let flux := graphKeptBoundary kept height grid clock.depth
  let retag := original.interior - area
  change Fraction.abs (original.interior + flux) ≤ _
  rw [show original.interior + flux = (area + flux) + retag by unfold retag; ring1]
  exact (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (graphKeptGreen kept height grid clock).property.2 le_rfl)

end Purelib.Geometry.Surfaces.Implicit.Graph
