module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAreaExit
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowTerminal
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAreaPartition
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminalDiscarded
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillTerminalSidesAfterExit
-- Retain the original area and exterior words through their exact physical box definitions.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenKept
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminal
import Purelib.Tactic.Ring

/-! # The original signed terminal fill and true Cartesian mask after a discarded-corner turn -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (afterExit afterExitBox afterExitFace afterExitFace_flux afterExitSides afterExitWall
  afterExitWall_flux pivotSpan ribbonExit_add_afterExitEntry TerminalCut tubeBox WindowBank)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle (resolutionCount)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} (cut : TerminalCut piece rootDepth) (clock : piece.Clock)

/-- Read the original exposed signed terminal chord and the actual original Cartesian outside sides. -/
public def periodDiscardedTerminalOuter (height : Sparse Rational 2) (grid spatial : Quadrature) : Rational :=
  let coefficient := axisConnection height grid
  periodChordReading height grid spatial cut.start cut.finish +
    ((cut.discardedOuterSides clock).map fun side => side.flux spatial.depth coefficient).sum

/-- The four original rectangle readings can be ordered with the actual entering face first. -/
private theorem rectangle_read_order (axis : Axis) (forward : Bool) (read : Axis → Bool → Rational) :
    read .x false + read .y true + read .x true + read .y false =
      read axis (!forward) + (read axis.other false + read axis forward + read axis.other true) := by
  cases axis <;> cases forward <;> simp only [Axis.other, Bool.not] <;> ring1

/-- The signed removed cap, full ribbon and far rectangle cancel every actual internal transverse cut.

The remaining outer word uses the original outgoing chord, surviving
ribbon walls and the actual three original far-tail face occurrences.
-/
public theorem periodDiscardedTerminalBoundary_eq (height : Sparse Rational 2) (grid spatial : Quadrature) :
    let coefficient := axisConnection height grid
    let pivot := coefficient (piece.port false).axis
    cut.exitReading piece spatial.depth pivot + periodDiscardedCartesianBoundary cut clock height grid spatial +
        periodDiscardedRibbonBoundary cut clock height grid spatial.depth +
        graphRectangleBoundary (afterExitBox piece clock) height grid spatial.depth =
      periodDiscardedTerminalOuter cut clock height grid spatial := by
  let coefficient := axisConnection height grid
  let axis := (piece.port false).axis
  let exit := cut.exitReading piece spatial.depth (coefficient axis)
  let remove := periodDiscardedCartesianBoundary cut clock height grid spatial
  let ribbon := periodDiscardedRibbonBoundary cut clock height grid spatial.depth
  let far := graphRectangleBoundary (afterExitBox piece clock) height grid spatial.depth
  let first := (FillingSide.ofBoxFace (afterExitBox piece clock) axis (!piece.forwardClock)).flux
    spatial.depth coefficient
  let last := (cut.ribbonExitReading piece spatial.depth (coefficient axis))
  let path := periodChordReading height grid spatial cut.start cut.finish
  let remainder := (cut.discardedRemainder piece clock).flux spatial.depth coefficient
  let wall := (cut.ribbonKeptWall piece clock).flux spatial.depth coefficient
  let farLow := (afterExitWall piece clock false).flux spatial.depth coefficient
  let farEnd := (afterExitFace piece).flux spatial.depth coefficient
  let farHigh := (afterExitWall piece clock true).flux spatial.depth coefficient
  have attached : exit + remove + ribbon = path + remainder + last + wall :=
    periodDiscardedRibbonBoundary_attach cut clock height grid spatial
  have farParts : far = first + (farLow + farEnd + farHigh) := by
    change graphRectangleBoundary (afterExitBox piece clock) height grid spatial.depth = _
    rw [graphRectangleBoundary_faces,
      rectangle_read_order axis piece.forwardClock (fun side upper =>
        (FillingSide.ofBoxFace (afterExitBox piece clock) side upper).flux spatial.depth coefficient)]
    exact congrArg (first + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (afterExitWall_flux piece clock false spatial.depth coefficient).symm
        (afterExitFace_flux piece clock spatial.depth coefficient).symm)
      (afterExitWall_flux piece clock true spatial.depth coefficient).symm)
  have cancels : last + first = 0 := ribbonExit_add_afterExitEntry clock cut spatial.depth coefficient
  change exit + remove + ribbon + far = _
  rw [attached, farParts, show path + remainder + last + wall + (first + (farLow + farEnd + farHigh)) =
    path + (remainder + (wall + (farLow + (farEnd + farHigh)))) + (last + first) by ring1, cancels]
  unfold periodDiscardedTerminalOuter TerminalCut.discardedOuterSides afterExitSides
  change path + (remainder + (wall + (farLow + (farEnd + farHigh)))) + 0 =
    path + (remainder + (wall + (farLow + (farEnd + (farHigh + 0)))))
  ring1

/-- The actual signed terminal Green fee uses the retained removed chart, full ribbon and far rectangle. -/
public def periodDiscardedTerminalGreenAllowance
    (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising)
    (height : Sparse Rational 2) (grid spatial : Quadrature) : Rational :=
  ((periodDiscardedGreen cut axis outside height grid spatial).val +
    Fraction.abs (periodDiscardedSeamCorrection cut clock height grid spatial.depth)) +
      ((periodDiscardedRibbonGreen cut clock height grid spatial).val +
        (graphRectangleGreen (afterExitBox piece clock) height grid spatial).val)

/-- The signed terminal fill has a single Green bound with the original central cut explicitly removed. -/
public theorem periodDiscardedTerminalGreen_le (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising)
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    let source := graphGaussianPeriodSource height grid
    let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
    let area := cut.truncationAreaReading piece (resolutionCount spatial.depth) source +
      (graphRectangleArea ribbon height grid spatial.depth +
        graphRectangleArea (afterExitBox piece clock) height grid spatial.depth)
    let entry := cut.exitReading piece spatial.depth (axisConnection height grid (piece.port false).axis)
    Fraction.abs (area + (periodDiscardedTerminalOuter cut clock height grid spatial - entry)) ≤
      periodDiscardedTerminalGreenAllowance cut clock axis outside height grid spatial := by
  let source := graphGaussianPeriodSource height grid
  let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
  let far := afterExitBox piece clock
  let removed := cut.truncationAreaReading piece (resolutionCount spatial.depth) source
  let a := graphRectangleArea ribbon height grid spatial.depth
  let b := graphRectangleArea far height grid spatial.depth
  let r := periodDiscardedCartesianBoundary cut clock height grid spatial
  let s := periodDiscardedRibbonBoundary cut clock height grid spatial.depth
  let t := graphRectangleBoundary far height grid spatial.depth
  let entry := cut.exitReading piece spatial.depth (axisConnection height grid (piece.port false).axis)
  let exterior := periodDiscardedTerminalOuter cut clock height grid spatial
  have sewn : entry + r + s + t = exterior := periodDiscardedTerminalBoundary_eq cut clock height grid spatial
  have removedPaid := periodDiscardedGreen_sewn cut clock axis outside height grid spatial
  have ribbonPaid := (periodDiscardedRibbonGreen cut clock height grid spatial).property.2
  have tailPaid := (graphRectangleGreen far height grid spatial).property.2
  change Fraction.abs (removed + (a + b) + (exterior - entry)) ≤ _
  rw [← sewn, show removed + (a + b) + (entry + r + s + t - entry) =
    (removed + r) + ((a + s) + (b + t)) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct removedPaid
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ribbonPaid tailPaid)))

variable (turn : ContactTurn.AtDepth cell contactDepth)
variable (turnCut : TerminalCut (ContactPiece.turn turn) rootDepth) (turnClock : (ContactPiece.turn turn).Clock)

/-- The true original terminal ribbon and far mask have a separate area payment. -/
public def periodDiscardedTerminalMaskAllowance (height : Sparse Rational 2) (spatial : Nat) : Rational :=
  let piece := ContactPiece.turn turn
  let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
  (boxContent ribbon * graphGaussianCeiling height ribbon + periodTerminalAreaAllowance piece height) +
    periodTurnFarAllowance turn turnClock height spatial

/-- A discarded original exit side fixes the actual opposite corner polarity. -/
private theorem discarded_mode (outside : ((ContactPiece.turn turn).port true).upper ≠
    !((ContactPiece.turn turn).port false).rising) : turn.turn.keptCorner = false := by
  have face := (ContactPiece.turn_exit_face turn).2
  cases selected : turn.turn.keptCorner with
  | false => rfl
  | true =>
    rw [selected] at face
    exact False.elim (outside face)

/-- Compare the independent true exit and far masks to the exact signed terminal Green boundary.

The original unresolved terminal bracket pays its own Cartesian area,
and the true far mask leaves only its physically weighted endpoint
allowance. The signed removed chart and the same exterior sides remain
the source of the Green terms.
-/
public theorem periodDiscardedTerminalMaskGreen_le
    (axis : ((ContactPiece.turn turn).port true).axis = ((ContactPiece.turn turn).port false).axis.other)
    (outside : ((ContactPiece.turn turn).port true).upper ≠ !((ContactPiece.turn turn).port false).rising)
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    let piece := ContactPiece.turn turn
    let originalExit := periodWindowCartesianMaskArea piece piece.exitClock height grid spatial.depth
    let originalFar := periodWindowCartesianMaskArea piece (afterExit piece turnClock) height grid spatial.depth
    let entry := turnCut.exitReading piece spatial.depth (axisConnection height grid (piece.port false).axis)
    Fraction.abs (originalExit + originalFar + (periodDiscardedTerminalOuter turnCut turnClock height grid spatial -
      entry)) ≤ periodDiscardedTerminalGreenAllowance turnCut turnClock axis outside height grid spatial +
        periodDiscardedTerminalMaskAllowance turn turnClock height spatial.depth := by
  let piece := ContactPiece.turn turn
  let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
  let far := afterExitBox piece turnClock
  let originalExit := periodWindowCartesianMaskArea piece piece.exitClock height grid spatial.depth
  let originalFar := periodWindowCartesianMaskArea piece (afterExit piece turnClock) height grid spatial.depth
  let ribbonArea := graphRectangleArea ribbon height grid spatial.depth
  let farArea := graphRectangleArea far height grid spatial.depth
  let removed := turnCut.truncationAreaReading piece (resolutionCount spatial.depth)
    (graphGaussianPeriodSource height grid)
  let outer := periodDiscardedTerminalOuter turnCut turnClock height grid spatial
  let entry := turnCut.exitReading piece spatial.depth (axisConnection height grid (piece.port false).axis)
  have ribbonPaid : Fraction.abs (originalExit - ribbonArea) ≤ boxContent ribbon * graphGaussianCeiling height ribbon :=
    periodWindowMask_sub_whole_le piece piece.exitClock height grid spatial.depth false
  have mode := discarded_mode turn outside
  have farEq : periodTurnFarArea turn turnClock height grid spatial.depth = farArea := by
    unfold periodTurnFarArea
    rw [mode]
    rfl
  have farPaid := periodTurnFarMask_sub_area_le turn turnClock height grid spatial.depth
  dsimp only at farPaid
  rw [farEq] at farPaid
  have capPaid := periodDiscardedArea_abs_le turnCut axis outside height grid (resolutionCount spatial.depth)
  have cap : Fraction.abs (-removed) ≤ periodTerminalAreaAllowance piece height := by
    rw [abs_neg_direct]
    exact capPaid
  have localGreen := periodDiscardedTerminalGreen_le turnCut turnClock axis outside height grid spatial
  change Fraction.abs (originalExit + originalFar + (outer - entry)) ≤ _
  rw [show originalExit + originalFar + (outer - entry) =
    (removed + (ribbonArea + farArea) + (outer - entry)) +
      (((originalExit - ribbonArea) + (-removed)) + (originalFar - farArea)) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct localGreen
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
      ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ribbonPaid cap)) farPaid)))

variable {turn turnClock} {depth : Nat}
variable (bank : WindowBank (ContactPiece.turn turn) turnClock depth rootDepth)
variable (ready : ∀ index, (bank.windows.get index).Ready)

/-- The retained discarded turn has one Green payment on all three independently observed original area submeshes.

The central original curve contributes its signed connection and angular
readings. After the actual central and far cuts cancel, the Cartesian
terms retain just the original central exterior and the exact surviving
terminal outer word.
-/
public theorem periodWindowBankDiscardedMaskGreen_le
    (axis : ((ContactPiece.turn turn).port true).axis = ((ContactPiece.turn turn).port false).axis.other)
    (outside : ((ContactPiece.turn turn).port true).upper ≠ !((ContactPiece.turn turn).port false).rising)
    (height : Sparse Rational 2) (grid spatial : Quadrature)
    (checked : ∀ index side, ContactWindowEdgeIdentity (bank.windowAt index (ready index)).val side) :
    let piece := ContactPiece.turn turn
    let cut := periodWindowBankTerminalCut bank ready
    let area := (periodWindowCartesianMaskArea piece (turnClock.span piece) height grid (depth + spatial.depth) +
      periodWindowCartesianMaskArea piece piece.exitClock height grid spatial.depth) +
      periodWindowCartesianMaskArea piece (afterExit piece turnClock) height grid spatial.depth
    let chord := (List.ofFn fun index =>
      let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
      periodChordReading height grid spatial edge.1 edge.2).sum
    let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
    let exits := periodWindowBankExit bank ready height grid spatial.depth
    let outer := periodDiscardedTerminalOuter cut turnClock height grid spatial
    let samples := periodWindowBankSamples bank ready
    let geodesic := contactDyadicTurning piece height grid (turnClock.span piece) depth rootDepth samples
    let angular := contactDyadicAngular piece height grid (turnClock.span piece) depth rootDepth samples
    let centralFee :=
      ((periodWindowBankAllowance bank ready height grid spatial +
        (List.ofFn fun index => periodWindowChordAllowance (bank.windowAt index (ready index)).val height grid).sum) +
        periodWindowBankAmbientAllowance bank ready height grid spatial.depth (depth + spatial.depth)) +
      Fraction.abs (periodWindowCartesianMaskCorrection piece (turnClock.span piece) height grid
        (depth + spatial.depth))
    let terminalFee := periodDiscardedTerminalGreenAllowance cut turnClock axis outside height grid spatial +
      periodDiscardedTerminalMaskAllowance turn turnClock height spatial.depth
    Fraction.abs (area + ((cartesian - exits) + outer) + geodesic - angular) ≤ centralFee + terminalFee := by
  let piece := ContactPiece.turn turn
  let cut := periodWindowBankTerminalCut bank ready
  let central := periodWindowCartesianMaskArea piece (turnClock.span piece) height grid (depth + spatial.depth)
  let ribbon := periodWindowCartesianMaskArea piece piece.exitClock height grid spatial.depth
  let far := periodWindowCartesianMaskArea piece (afterExit piece turnClock) height grid spatial.depth
  let chord := (List.ofFn fun index =>
    let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
    periodChordReading height grid spatial edge.1 edge.2).sum
  let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
  let exits := periodWindowBankExit bank ready height grid spatial.depth
  let outer := periodDiscardedTerminalOuter cut turnClock height grid spatial
  let samples := periodWindowBankSamples bank ready
  let geodesic := contactDyadicTurning piece height grid (turnClock.span piece) depth rootDepth samples
  let angular := contactDyadicAngular piece height grid (turnClock.span piece) depth rootDepth samples
  let entry := cut.exitReading piece spatial.depth (axisConnection height grid (piece.port false).axis)
  have same : exits = entry := periodWindowBankExit_eq_cut bank ready height grid spatial.depth
  have centralPaid := periodWindowBankCartesianGreen_le bank ready height grid spatial checked
  have terminalPaid := periodDiscardedTerminalMaskGreen_le turn cut turnClock axis outside height grid spatial
  change Fraction.abs (((central + ribbon) + far) + ((cartesian - exits) + outer) + geodesic - angular) ≤ _
  rw [same, show ((central + ribbon) + far) + ((cartesian - entry) + outer) + geodesic - angular =
    (central + cartesian + geodesic - angular) + (ribbon + far + (outer - entry)) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct centralPaid terminalPaid)

end Purelib.Geometry.Surfaces.Implicit.Graph
