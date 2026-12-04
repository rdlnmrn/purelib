module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminalGreen
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenBoundaryReversal
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenKept
-- The two sewing comparisons read the retained physical tag folds literally.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenCartesian
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.Side
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillTerminalSides
import Purelib.Tactic.Ring
-- Both terminal orientations use the same existing computed ribbon allowance.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminal
import Purelib.Data.Rat.Bounds.Abs

/-! # Signed period allowance for an original discarded-face terminal truncation -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle (resolutionCount)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (TerminalCut tubeBox pivotSpan coordinate point keptWall)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
  {piece : ContactPiece cell contactDepth}

/-- The same original terminal ribbon pays the signed saddle or graph density on the removed region. -/
public theorem periodDiscardedArea_abs_le (cut : TerminalCut piece rootDepth)
    (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising)
    (height : Sparse Rational 2) (grid : Quadrature) (count : Nat) :
    Fraction.abs (cut.truncationAreaReading piece count (graphGaussianPeriodSource height grid)) ≤
      periodTerminalAreaAllowance piece height := by
  unfold periodTerminalAreaAllowance
  exact cut.truncationAreaReading_abs_le piece axis outside count (graphGaussianPeriodSource height grid)
    (graphGaussianCeiling_nonneg height _) (fun _ inside => graphGaussianPeriodSource_abs_le height grid _ inside)

/-- Read the removed boundary in its actual clockwise order, including the original transverse outgoing port.

The first chord advances from the last certain root tag to the outgoing
marker. The second returns along the original discarded face. The third
returns from the discarded pivot to the certain root at the original
terminal clock.
-/
public def periodDiscardedBoundary (cut : TerminalCut piece rootDepth)
    (height : Sparse Rational 2) (grid spatial : Quadrature) : Rational :=
  let corner := cut.discardedCorner piece
  periodChordReading height grid spatial cut.start cut.finish +
    periodChordReading height grid spatial cut.finish corner +
    periodChordReading height grid spatial corner cut.start

/-- The retained signed boundary is paid by its actual three chord allowances on the same exit ribbon. -/
public theorem periodDiscardedBoundary_abs_le (cut : TerminalCut piece rootDepth)
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
    let corner := cut.discardedCorner piece
    Fraction.abs (periodDiscardedBoundary cut height grid spatial) ≤
      periodConnectorAllowance height grid ribbon cut.start cut.finish +
      periodConnectorAllowance height grid ribbon cut.finish corner +
      periodConnectorAllowance height grid ribbon corner cut.start := by
  let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
  let corner := cut.discardedCorner piece
  have first := periodConnector_abs_le height grid spatial ribbon cut.start cut.finish
    cut.vertices_inside.1 cut.vertices_inside.2.1
  have second := periodConnector_abs_le height grid spatial ribbon cut.finish corner
    cut.vertices_inside.2.1 (cut.discardedCorner_inside piece)
  have third := periodConnector_abs_le height grid spatial ribbon corner cut.start
    (cut.discardedCorner_inside piece) cut.vertices_inside.1
  exact (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct first second)) third)

/-- The endpoint correction between the three actual forward and reverse terminal chord readings. -/
private def discardedReversal (cut : TerminalCut piece rootDepth)
    (height : Sparse Rational 2) (grid spatial : Quadrature) : Rational :=
  let corner := cut.discardedCorner piece
  periodChordReverseCorrection height grid spatial cut.start cut.finish +
    periodChordReverseCorrection height grid spatial cut.finish corner +
    periodChordReverseCorrection height grid spatial corner cut.start

/-- The actual negative boundary and the positive radial-chart boundary sum to their reversal payment. -/
private theorem discardedBoundary_add_mapped_eq (cut : TerminalCut piece rootDepth)
    (negative : cut.truncationDet piece < 0) (height : Sparse Rational 2) (grid spatial : Quadrature) :
    let triangle := cut.truncationSupport piece negative
    periodDiscardedBoundary cut height grid spatial +
      graphMappedBoundary Box.unit height triangle.radialExpressions grid spatial =
        discardedReversal cut height grid spatial := by
  dsimp only
  rw [graphMappedBoundary_triangle_eq]
  have vertices := cut.truncationSupport_vertices piece negative
  dsimp only at vertices
  rw [vertices.1, vertices.2.1, vertices.2.2]
  unfold periodDiscardedBoundary discardedReversal
  let corner := cut.discardedCorner piece
  let read := periodChordReading height grid spatial
  change (read cut.start cut.finish + read cut.finish corner + read corner cut.start) +
    (read cut.start corner + read corner cut.finish + read cut.finish cut.start) = _
  rw [show _ + _ =
      (read cut.start cut.finish + read cut.finish cut.start) +
      (read cut.finish corner + read corner cut.finish) +
      (read corner cut.start + read cut.start corner) by ring1]
  rw [periodChordReading_add_reverse_eq height grid spatial cut.start cut.finish,
    periodChordReading_add_reverse_eq height grid spatial cut.finish corner,
    periodChordReading_add_reverse_eq height grid spatial corner cut.start]

/-- Pay the original signed terminal cap on its actual radial chart and actual directed boundary.

The negative cap retains the independent midpoint area and the same
original chord clocks. Its fee adds the native chart defect, the actual
midpoint-to-anchor difference and the finite endpoint correction from
reversing the three chord clocks. At zero determinant the area is zero
and the degenerate boundary uses the original ribbon allowances.
-/
public def periodDiscardedGreen (cut : TerminalCut piece rootDepth)
    (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising)
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    {fee : Rational // 0 ≤ fee ∧
      Fraction.abs (cut.truncationAreaReading piece (resolutionCount spatial.depth)
        (graphGaussianPeriodSource height grid) + periodDiscardedBoundary cut height grid spatial) ≤ fee} := by
  let density := graphGaussianPeriodSource height grid
  let boundary := periodDiscardedBoundary cut height grid spatial
  let count := resolutionCount spatial.depth
  let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
  by_cases negative : cut.truncationDet piece < 0
  · let triangle := cut.truncationSupport piece negative
    let native := periodTriangleGreen triangle ribbon
      (fun _ inside => cut.truncationSupport_inside piece negative inside) height grid spatial
    let a := graphMappedArea Box.unit height triangle.radialExpressions grid spatial.depth
    let b := graphMappedBoundary Box.unit height triangle.radialExpressions grid spatial
    let mid := triangle.quadrature count (fun tag _ => density ⟨tag.x, tag.y⟩)
    let reverse := discardedReversal cut height grid spatial
    let retag := Fraction.abs (a - mid)
    refine ⟨native.val + retag + Fraction.abs reverse, ?_, ?_⟩
    · have total := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct native.property.1 (Arithmetic.abs_nonneg_direct (a - mid)))
        (Arithmetic.abs_nonneg_direct reverse)
      rw [show (0 : Rational) + 0 + 0 = 0 by ring1] at total
      exact total
    · change Fraction.abs (cut.truncationAreaReading piece count density + boundary) ≤ _
      rw [cut.truncationAreaReading_of_negative piece negative count density]
      have same : boundary + b = reverse :=
        discardedBoundary_add_mapped_eq cut negative height grid spatial
      rw [show -mid + boundary = -(a + b) + (a - mid) + reverse by rw [← same]; ring1]
      have green : Fraction.abs (-(a + b)) ≤ native.val :=
        (abs_neg_direct _).trans_le native.property.2
      exact (abs_add_le_direct _ _).trans
        (Arithmetic.add_le_add_direct ((abs_add_le_direct _ _).trans
          (Arithmetic.add_le_add_direct green le_rfl)) le_rfl)
  · have zero : cut.truncationDet piece = 0 := Basic.le_antisymm _ _
      (cut.truncationDet_nonpos piece axis outside) (Arithmetic.le_of_not_gt_direct negative)
    have paid := periodDiscardedBoundary_abs_le cut height grid spatial
    refine ⟨_, (Arithmetic.abs_nonneg_direct _).trans paid, ?_⟩
    rw [cut.truncationAreaReading_zero piece zero count density, Fraction.Field.zero_add]
    exact paid

/-- The clockwise removal uses the actual original wall, the original split pivot return and the outgoing chord. -/
public def periodDiscardedCartesianBoundary (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid spatial : Quadrature) : Rational :=
  periodChordReading height grid spatial cut.start cut.finish -
    (cut.discardedWall piece clock).flux spatial.depth (axisConnection height grid) +
    cut.discardedReturnReading piece spatial.depth (axisConnection height grid (piece.port false).axis)

/-- The exact two endpoint corrections across the original Cartesian removed wall and pivot return. -/
public def periodDiscardedSeamCorrection (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) : Rational :=
  let wall := cut.discardedWall piece clock
  periodAxisCorrection height grid wall.axis wall.clock wall.span (!wall.increasing) depth +
    periodAxisCorrection height grid (piece.port false).axis (coordinate piece piece.exitClock.lower)
      (cut.discardedReturnSpan piece) (!(piece.port false).rising) depth

/-- The signed native chord bank agrees with its actual Cartesian boundary after two exact endpoint corrections. -/
public theorem periodDiscardedBoundary_eq_cartesian (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising)
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    periodDiscardedBoundary cut height grid spatial =
      periodDiscardedCartesianBoundary cut clock height grid spatial +
        periodDiscardedSeamCorrection cut clock height grid spatial.depth := by
  let wall := cut.discardedWall piece clock
  let pivot := (piece.port false).axis
  let time := coordinate piece piece.exitClock.lower
  let span := cut.discardedReturnSpan piece
  let increasing := !(piece.port false).rising
  have wallEnds := cut.discardedWall_directed piece clock axis outside
  have wallNative := periodAxisChord_eq height grid spatial wall.axis wall.clock wall.span (!wall.increasing)
  have returnEnds := cut.discardedReturn_directed piece
  have returnNative := periodAxisChord_eq height grid spatial pivot time span increasing
  dsimp only at wallEnds wallNative returnEnds returnNative
  change (if !wall.increasing then fiberPoint wall.axis wall.clock wall.span.lower else
      fiberPoint wall.axis wall.clock wall.span.upper) = cut.finish ∧
    (if !wall.increasing then fiberPoint wall.axis wall.clock wall.span.upper else
      fiberPoint wall.axis wall.clock wall.span.lower) = cut.discardedCorner piece at wallEnds
  have wallRead : periodAxisReading height grid wall.axis wall.clock wall.span (!wall.increasing) spatial.depth =
      -wall.flux spatial.depth (axisConnection height grid) := by
    unfold periodAxisReading FillingSide.flux FillingSide.point
    let read := ClockCell.taggedReading (ClockCell.dyadic wall.span spatial.depth)
      (fun time => axisConnection height grid wall.axis (fiberPoint wall.axis wall.clock time))
    change orientedValue (!wall.increasing) read = -(orientedValue wall.increasing read)
    cases wall.increasing <;>
      simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
        ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1
  have returnRead : periodAxisReading height grid pivot time span increasing spatial.depth =
      cut.discardedReturnReading piece spatial.depth (axisConnection height grid pivot) := by
    unfold periodAxisReading TerminalCut.discardedReturnReading point
    rfl
  change (if increasing then fiberPoint pivot time span.lower else fiberPoint pivot time span.upper) =
    cut.discardedCorner piece ∧
    (if increasing then fiberPoint pivot time span.upper else fiberPoint pivot time span.lower) =
      cut.start at returnEnds
  rw [wallEnds.1, wallEnds.2, wallRead] at wallNative
  rw [returnEnds.1, returnEnds.2, returnRead] at returnNative
  unfold periodDiscardedBoundary periodDiscardedCartesianBoundary periodDiscardedSeamCorrection
  dsimp only
  rw [wallNative, returnNative]
  ring1

/-- The signed Green allowance follows the actual independent midpoint area and sewn Cartesian boundary. -/
public theorem periodDiscardedGreen_sewn (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising)
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    Fraction.abs (cut.truncationAreaReading piece (resolutionCount spatial.depth)
      (graphGaussianPeriodSource height grid) + periodDiscardedCartesianBoundary cut clock height grid spatial) ≤
      (periodDiscardedGreen cut axis outside height grid spatial).val +
        Fraction.abs (periodDiscardedSeamCorrection cut clock height grid spatial.depth) := by
  let area := cut.truncationAreaReading piece (resolutionCount spatial.depth) (graphGaussianPeriodSource height grid)
  let cartesian := periodDiscardedCartesianBoundary cut clock height grid spatial
  let native := periodDiscardedBoundary cut height grid spatial
  let correction := periodDiscardedSeamCorrection cut clock height grid spatial.depth
  have same : native = cartesian + correction :=
    periodDiscardedBoundary_eq_cartesian cut clock axis outside height grid spatial
  change Fraction.abs (area + cartesian) ≤ _
  rw [show area + cartesian = (area + native) + (-correction) by rw [same]; ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (periodDiscardedGreen cut axis outside height grid spatial).property.2 (abs_neg_direct _).le)

/-- The central outgoing cut and the full ribbon entry cancel the removed return on their original tags. -/
public theorem periodDiscardedCartesian_add_exit_ribbon (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    let pivot := axisConnection height grid (piece.port false).axis
    cut.exitReading piece spatial.depth pivot + periodDiscardedCartesianBoundary cut clock height grid spatial +
      cut.ribbonEntryReading piece spatial.depth pivot =
        periodChordReading height grid spatial cut.start cut.finish -
          (cut.discardedWall piece clock).flux spatial.depth (axisConnection height grid) := by
  let pivot := axisConnection height grid (piece.port false).axis
  let remaining := periodChordReading height grid spatial cut.start cut.finish -
    (cut.discardedWall piece clock).flux spatial.depth (axisConnection height grid)
  have cancel := cut.discardedReturn_cancel piece spatial.depth pivot
  unfold periodDiscardedCartesianBoundary
  dsimp only
  change cut.exitReading piece spatial.depth pivot +
    (remaining + cut.discardedReturnReading piece spatial.depth pivot) +
    cut.ribbonEntryReading piece spatial.depth pivot = remaining
  rw [show _ + _ = remaining +
      (cut.exitReading piece spatial.depth pivot + cut.discardedReturnReading piece spatial.depth pivot +
        cut.ribbonEntryReading piece spatial.depth pivot) by ring1, cancel]
  ring1

/-- The full original ribbon's four directed Cartesian terms retain both marker-split banks.

The discarded wall is split at the original outgoing marker. Its entry
pivot is split at the original last certain root. The remaining wall
and final pivot have their complete original intervals.
-/
public def periodDiscardedRibbonBoundary (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) : Rational :=
  let coefficient := axisConnection height grid
  let pivot := coefficient (piece.port false).axis
  cut.ribbonDiscardedFlux piece clock depth coefficient + cut.ribbonExitReading piece depth pivot +
    (cut.ribbonKeptWall piece clock).flux depth coefficient + cut.ribbonEntryReading piece depth pivot

/-- Removing the actual signed cap from the full ribbon leaves the original chord and actual exterior terms.

The central exit and the removed return cancel the full ribbon entry
on their common physical pivot tags. The removed wall portion cancels once
on the full discarded wall's retained marker-split word. Its actual
post-marker wall portion remains.
-/
public theorem periodDiscardedRibbonBoundary_attach (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    let coefficient := axisConnection height grid
    let pivot := coefficient (piece.port false).axis
    cut.exitReading piece spatial.depth pivot + periodDiscardedCartesianBoundary cut clock height grid spatial +
        periodDiscardedRibbonBoundary cut clock height grid spatial.depth =
      periodChordReading height grid spatial cut.start cut.finish +
        (cut.discardedRemainder piece clock).flux spatial.depth coefficient +
        cut.ribbonExitReading piece spatial.depth pivot +
        (cut.ribbonKeptWall piece clock).flux spatial.depth coefficient := by
  let coefficient := axisConnection height grid
  let pivot := coefficient (piece.port false).axis
  let openEdge := cut.exitReading piece spatial.depth pivot
  let removal := periodDiscardedCartesianBoundary cut clock height grid spatial
  let beforeMarker := (cut.discardedWall piece clock).flux spatial.depth coefficient
  let afterMarker := (cut.discardedRemainder piece clock).flux spatial.depth coefficient
  let top := (cut.ribbonKeptWall piece clock).flux spatial.depth coefficient
  let finish := cut.ribbonExitReading piece spatial.depth pivot
  let entry := cut.ribbonEntryReading piece spatial.depth pivot
  let chord := periodChordReading height grid spatial cut.start cut.finish
  have cancel : openEdge + removal + entry = chord - beforeMarker :=
    periodDiscardedCartesian_add_exit_ribbon cut clock height grid spatial
  unfold periodDiscardedRibbonBoundary
  dsimp only
  rw [cut.ribbonDiscardedFlux_split]
  change openEdge + removal + (beforeMarker + afterMarker + finish + top + entry) =
    chord + afterMarker + finish + top
  rw [show openEdge + removal + (beforeMarker + afterMarker + finish + top + entry) =
      (openEdge + removal + entry) + beforeMarker + afterMarker + finish + top by ring1, cancel]
  ring1

/-- The actual positive whole exit rectangle before the negative truncation. -/
private def exitRibbon (piece : ContactPiece cell contactDepth) : Box :=
  tubeBox piece piece.exitClock (pivotSpan piece)

/-- The whole rectangle's unrefined physical side on the discarded wall. -/
private def ribbonWallFace (piece : ContactPiece cell contactDepth) : FillingSide (exitRibbon piece) :=
  FillingSide.ofBoxFace (exitRibbon piece) (piece.port false).axis.other (piece.port false).rising

/-- The whole rectangle's unrefined physical entry at the original certain endpoint. -/
private def ribbonEntryFace (piece : ContactPiece cell contactDepth) : FillingSide (exitRibbon piece) :=
  FillingSide.ofBoxFace (exitRibbon piece) (piece.port false).axis (!piece.forwardClock)

/-- A rectangle's four physical faces may be read starting at the selected original ribbon wall. -/
private theorem rectangleBoundary_order (box : Box) (axis : Axis) (rising forward : Bool)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    let read (axis : Axis) (upper : Bool) :=
      (FillingSide.ofBoxFace box axis upper).flux depth (axisConnection height grid)
    graphRectangleBoundary box height grid depth =
      read axis.other rising + read axis forward + read axis.other (!rising) + read axis (!forward) := by
  rw [graphRectangleBoundary_faces]
  dsimp only
  cases axis <;> cases rising <;> cases forward <;> dsimp only [Axis.other, Bool.not] <;> ring1

/-- The actual ribbon box has the same pivot and physical clock intervals as its original contact piece. -/
private theorem ribbonSpans (piece : ContactPiece cell contactDepth) :
    axisSpan (piece.port false).axis (exitRibbon piece) = pivotSpan piece ∧
      axisSpan (piece.port false).axis.other (exitRibbon piece) =
        orientedRange piece.forwardClock piece.exitClock := by
  unfold exitRibbon tubeBox
  generalize (pivotSpan piece) = pivot
  generalize (orientedRange piece.forwardClock piece.exitClock) = clock
  generalize (piece.port false).axis = axis
  cases axis <;> exact ⟨rfl, rfl⟩

/-- The ordinary ribbon's full outgoing pivot is the actual original last Cartesian rectangle face. -/
private theorem ribbonExitFace_eq (cut : TerminalCut piece rootDepth)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    (FillingSide.ofBoxFace (exitRibbon piece) (piece.port false).axis piece.forwardClock).flux depth
        (axisConnection height grid) =
      cut.ribbonExitReading piece depth (axisConnection height grid (piece.port false).axis) := by
  let axis := (piece.port false).axis
  let side := FillingSide.ofBoxFace (exitRibbon piece) axis piece.forwardClock
  have span : side.span = pivotSpan piece := (ribbonSpans piece).1
  have fixed : side.clock = coordinate piece piece.exitClock.upper := by
    change faceCoordinate axis.other (exitRibbon piece) piece.forwardClock = _
    unfold faceCoordinate
    rw [(ribbonSpans piece).2]
    unfold coordinate
    cases piece.forwardClock <;> rfl
  have direction : side.increasing = !(piece.port false).rising := by
    change (match (piece.port false).axis with
      | .x => !piece.forwardClock | .y => piece.forwardClock) = _
    unfold ContactPiece.forwardClock
    dsimp only
    generalize (piece.port false).axis = original
    cases original <;> rfl
  change side.flux depth _ = _
  unfold FillingSide.flux FillingSide.point TerminalCut.ribbonExitReading point
  rw [span, fixed, direction]
  rfl

/-- The kept outer wall is the same physical kept face of the whole ribbon at the same original tags. -/
private theorem ribbonKeptFace_eq (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    (FillingSide.ofBoxFace (exitRibbon piece) (piece.port false).axis.other (!(piece.port false).rising)).flux depth
        (axisConnection height grid) =
      (cut.ribbonKeptWall piece clock).flux depth (axisConnection height grid) := by
  let axis := (piece.port false).axis
  let native := FillingSide.ofBoxFace (exitRibbon piece) axis.other (!(piece.port false).rising)
  let saved := cut.ribbonKeptWall piece clock
  have direction : native.increasing = saved.increasing := by
    unfold native saved TerminalCut.ribbonKeptWall keptWall FillingSide.increasing
    rfl
  have span : native.span = saved.span := by
    change axisSpan (piece.port false).axis.other (exitRibbon piece) =
      orientedRange piece.forwardClock piece.exitClock
    exact (ribbonSpans piece).2
  have fixed : native.clock = saved.clock := by
    change faceCoordinate axis.other.other (exitRibbon piece) (!(piece.port false).rising) =
      faceCoordinate axis.other.other cell.sample.box (!(piece.port false).rising)
    have paired : axis.other.other = axis := by
      unfold axis
      cases (piece.port false).axis <;> rfl
    rw [paired]
    unfold faceCoordinate
    rw [(ribbonSpans piece).1]
    rfl
  change native.flux depth _ = saved.flux depth _
  unfold FillingSide.flux FillingSide.point
  rw [direction, span, fixed]
  rfl

/-- The ordinary ribbon boundary keeps the literal four physical sides in the original positive orientation. -/
private theorem graphRectangleBoundary_ribbon (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    let coefficient := axisConnection height grid
    graphRectangleBoundary (exitRibbon piece) height grid depth =
      (ribbonWallFace piece).flux depth coefficient +
      cut.ribbonExitReading piece depth (coefficient (piece.port false).axis) +
      (cut.ribbonKeptWall piece clock).flux depth coefficient +
      (ribbonEntryFace piece).flux depth coefficient := by
  rw [rectangleBoundary_order _ (piece.port false).axis (piece.port false).rising piece.forwardClock]
  dsimp only
  rw [ribbonExitFace_eq cut, ribbonKeptFace_eq cut clock]
  rfl

/-- Exact independent split-tag retag fees at the original wall marker and central root, respectively. -/
public def periodDiscardedRibbonRetagAllowance (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) : Rational :=
  let coefficient := axisConnection height grid
  Fraction.abs (cut.ribbonDiscardedFlux piece clock depth coefficient -
    (ribbonWallFace piece).flux depth coefficient) +
  Fraction.abs (cut.ribbonEntryReading piece depth (coefficient (piece.port false).axis) -
    (ribbonEntryFace piece).flux depth coefficient)

/-- The same two unchanged sides cancel in the actual split-versus-native ribbon boundary comparison. -/
public theorem periodDiscardedRibbonBoundary_retag_le (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    Fraction.abs (periodDiscardedRibbonBoundary cut clock height grid depth -
      graphRectangleBoundary (tubeBox piece piece.exitClock (pivotSpan piece)) height grid depth) ≤
        periodDiscardedRibbonRetagAllowance cut clock height grid depth := by
  let coefficient := axisConnection height grid
  let pivot := coefficient (piece.port false).axis
  let wall := cut.ribbonDiscardedFlux piece clock depth coefficient
  let oldWall := (ribbonWallFace piece).flux depth coefficient
  let entry := cut.ribbonEntryReading piece depth pivot
  let oldEntry := (ribbonEntryFace piece).flux depth coefficient
  let exit := cut.ribbonExitReading piece depth pivot
  let top := (cut.ribbonKeptWall piece clock).flux depth coefficient
  have plain := graphRectangleBoundary_ribbon cut clock height grid depth
  dsimp only at plain
  unfold periodDiscardedRibbonBoundary periodDiscardedRibbonRetagAllowance
  change Fraction.abs ((wall + exit + top + entry) -
    graphRectangleBoundary (exitRibbon piece) height grid depth) ≤
      Fraction.abs (wall - oldWall) + Fraction.abs (entry - oldEntry)
  rw [plain, show _ - _ = (wall - oldWall) + (entry - oldEntry) by ring1]
  exact abs_add_le_direct _ _

/-- Pay Green on the actual full positive ribbon using its original split boundary readings.

The physical Gaussian area uses the original rectangular dyadic anchors.
Only the discarded wall and entry pivot retain split tags, so the fee adds
their two exact retag costs to the original rectangle's Green allowance.
-/
public def periodDiscardedRibbonGreen (cut : TerminalCut piece rootDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    {fee : Rational // 0 ≤ fee ∧
      Fraction.abs (graphRectangleArea (tubeBox piece piece.exitClock (pivotSpan piece)) height grid spatial.depth +
        periodDiscardedRibbonBoundary cut clock height grid spatial.depth) ≤ fee} := by
  let ribbon := exitRibbon piece
  let native := graphRectangleGreen ribbon height grid spatial
  let retag := periodDiscardedRibbonRetagAllowance cut clock height grid spatial.depth
  let area := graphRectangleArea ribbon height grid spatial.depth
  let boundary := periodDiscardedRibbonBoundary cut clock height grid spatial.depth
  let original := graphRectangleBoundary ribbon height grid spatial.depth
  have agreement : area + boundary = (area + original) + (boundary - original) := by ring1
  have correction : Fraction.abs (boundary - original) ≤ retag :=
    periodDiscardedRibbonBoundary_retag_le cut clock height grid spatial.depth
  have paid : Fraction.abs (area + boundary) ≤ native.val + retag := by
    rw [agreement]
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct native.property.2 correction)
  exact ⟨native.val + retag, (Arithmetic.abs_nonneg_direct _).trans paid, paid⟩

end Purelib.Geometry.Surfaces.Implicit.Graph
