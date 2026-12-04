module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAreaExit
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAreaPartition
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowTerminal
-- The retained far-mask policy reduces to the empty-tail branch at its actual kept corner.
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Original physical Green comparison at a positive kept-corner turn -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (afterExit ExitTriangle pivotSpan TerminalCut tubeBox WindowBank)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle (resolutionCount)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source : Canonical → Rational} {cell : ClipCell level source}
variable {contactDepth rootDepth : Nat}
variable (turn : ContactTurn.AtDepth cell contactDepth) (clock : (ContactPiece.turn turn).Clock)

/-- The admitted positive terminal triangle selects the actual kept turn polarity. -/
private theorem kept_mode {cut : TerminalCut (ContactPiece.turn turn) rootDepth}
    (cap : ExitTriangle (ContactPiece.turn turn) cut) : turn.turn.keptCorner = true := by
  let piece := ContactPiece.turn turn
  have face := (ContactPiece.turn_exit_face turn).2
  change (piece.port true).upper =
    (if turn.turn.keptCorner then !(piece.port false).rising else (piece.port false).rising) at face
  rw [cap.kept] at face
  cases mode : turn.turn.keptCorner with
  | true => rfl
  | false =>
    rw [mode] at face
    change (!(piece.port false).rising) = (piece.port false).rising at face
    cases sign : (piece.port false).rising <;> rw [sign] at face <;> exact Bool.noConfusion face

/-- Pay the actual independently masked ribbon, positive retained cap and far-tail endpoint column. -/
public def periodKeptTerminalMaskAllowance (height : Sparse Rational 2) (spatial : Nat) : Rational :=
  let piece := ContactPiece.turn turn
  let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
  (boxContent ribbon * graphGaussianCeiling height ribbon + periodTerminalAreaAllowance piece height) +
    periodTurnFarAllowance turn clock height spatial

/-- The original ribbon and far masks differ from the retained positive triangle only by their original area payments.

The true ribbon pays its entire content with the original Gaussian magnitude.
The kept-side tail uses the empty policy and retains just its independently
sampled endpoint allowance. The cap uses its existing radial midpoint tags.
-/
public theorem periodKeptTerminalMasks_sub_area_le {cut : TerminalCut (ContactPiece.turn turn) rootDepth}
    (cap : ExitTriangle (ContactPiece.turn turn) cut) (height : Sparse Rational 2) (grid spatial : Quadrature) :
    let piece := ContactPiece.turn turn
    let ribbon := periodWindowCartesianMaskArea piece piece.exitClock height grid spatial.depth
    let far := periodWindowCartesianMaskArea piece (afterExit piece clock) height grid spatial.depth
    let area := cap.areaReading (resolutionCount spatial.depth) (graphGaussianPeriodSource height grid)
    Fraction.abs ((ribbon + far) - area) ≤ periodKeptTerminalMaskAllowance turn clock height spatial.depth := by
  let piece := ContactPiece.turn turn
  let ribbon := periodWindowCartesianMaskArea piece piece.exitClock height grid spatial.depth
  let far := periodWindowCartesianMaskArea piece (afterExit piece clock) height grid spatial.depth
  let area := cap.areaReading (resolutionCount spatial.depth) (graphGaussianPeriodSource height grid)
  have ribbonPaid := periodWindowMask_sub_whole_le piece piece.exitClock height grid spatial.depth true
  dsimp only at ribbonPaid
  rw [periodWindowWholeArea_empty_eq] at ribbonPaid
  change Fraction.abs (ribbon - 0) ≤ _ at ribbonPaid
  rw [show ribbon - 0 = ribbon by ring1] at ribbonPaid
  have capPaid := periodTerminalArea_abs_le piece cap height grid (resolutionCount spatial.depth)
  have farPaid := periodTurnFarMask_sub_area_le turn clock height grid spatial.depth
  dsimp only at farPaid
  have zero : periodTurnFarArea turn clock height grid spatial.depth = 0 := by
    unfold periodTurnFarArea
    rw [kept_mode turn cap]
    rfl
  rw [zero] at farPaid
  change Fraction.abs (far - 0) ≤ _ at farPaid
  rw [show far - 0 = far by ring1] at farPaid
  change Fraction.abs ((ribbon + far) - area) ≤ _
  rw [show (ribbon + far) - area = (ribbon + -area) + far by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ribbonPaid ((abs_neg_direct _).trans_le capPaid)))
    farPaid)

variable {clock} {depth : Nat}
variable (bank : WindowBank (ContactPiece.turn turn) clock depth rootDepth)
variable (ready : ∀ index, (bank.windows.get index).Ready)

/-- The retained kept turn has one Green payment on all three independently observed original area submeshes.

The central curve retains its actual geodesic reading and separately
subtracted angular term. The outgoing central cut cancels against the
cap, leaving the original short chord and kept wall. The original
ribbon and far masks pay their independent discrepancy with the cap.
-/
public theorem periodWindowBankKeptMaskGreen_le (height : Sparse Rational 2) (grid spatial : Quadrature)
    (checked : ∀ index side, ContactWindowEdgeIdentity (bank.windowAt index (ready index)).val side)
    (cap : ExitTriangle (ContactPiece.turn turn) (periodWindowBankTerminalCut bank ready)) :
    let piece := ContactPiece.turn turn
    let cut := periodWindowBankTerminalCut bank ready
    let area := (periodWindowCartesianMaskArea piece (clock.span piece) height grid (depth + spatial.depth) +
      periodWindowCartesianMaskArea piece piece.exitClock height grid spatial.depth) +
      periodWindowCartesianMaskArea piece (afterExit piece clock) height grid spatial.depth
    let chord := (List.ofFn fun index =>
      let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
      periodChordReading height grid spatial edge.1 edge.2).sum
    let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
    let exits := periodWindowBankExit bank ready height grid spatial.depth
    let connector := periodChordReading height grid spatial cut.start cut.finish
    let wall := (cap.wall piece clock).flux spatial.depth (axisConnection height grid)
    let samples := periodWindowBankSamples bank ready
    let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
    let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
    let centralFee :=
      ((periodWindowBankAllowance bank ready height grid spatial +
        (List.ofFn fun index => periodWindowChordAllowance (bank.windowAt index (ready index)).val height grid).sum) +
        periodWindowBankAmbientAllowance bank ready height grid spatial.depth (depth + spatial.depth)) +
      Fraction.abs (periodWindowCartesianMaskCorrection piece (clock.span piece) height grid
        (depth + spatial.depth))
    let terminalFee := periodWindowBankTerminalAllowance bank ready height grid spatial cap +
      periodKeptTerminalMaskAllowance turn clock height spatial.depth
    Fraction.abs (area + (((cartesian - exits) + connector) + wall) + geodesic - angular) ≤
      centralFee + terminalFee := by
  let piece := ContactPiece.turn turn
  let cut := periodWindowBankTerminalCut bank ready
  let fine := depth + spatial.depth
  let central := periodWindowCartesianMaskArea piece (clock.span piece) height grid fine
  let ribbon := periodWindowCartesianMaskArea piece piece.exitClock height grid spatial.depth
  let far := periodWindowCartesianMaskArea piece (afterExit piece clock) height grid spatial.depth
  let gaussian := periodWindowBankArea bank ready height grid spatial.depth
  let capArea := cap.areaReading (resolutionCount spatial.depth) (graphGaussianPeriodSource height grid)
  let chord := (List.ofFn fun index =>
    let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
    periodChordReading height grid spatial edge.1 edge.2).sum
  let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
  let exits := periodWindowBankExit bank ready height grid spatial.depth
  let connector := periodChordReading height grid spatial cut.start cut.finish
  let wall := (cap.wall piece clock).flux spatial.depth (axisConnection height grid)
  let edge := ((cartesian - exits) + connector) + wall
  let samples := periodWindowBankSamples bank ready
  let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
  let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
  let correction := periodWindowCartesianMaskCorrection piece (clock.span piece) height grid fine
  let ambient := periodWindowBankAmbientArea (piece := piece) (clock := clock) (depth := depth)
    height grid spatial.depth fine
  have ambient_eq : ambient = central + correction :=
    (periodWindowBankAmbientArea_eq_refined clock depth height grid spatial.depth fine).trans
      (periodWindowAmbientMask_eq_cartesian piece (clock.span piece) height grid fine)
  have gaussianPaid := periodWindowBankArea_sub_ambient_le bank ready height grid spatial.depth fine
  have signed : central - gaussian = -(gaussian - ambient) + -correction := by rw [ambient_eq]; ring1
  have centralPaid : Fraction.abs (central - gaussian) ≤
      periodWindowBankAmbientAllowance bank ready height grid spatial.depth fine + Fraction.abs correction := by
    rw [signed]
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
      ((abs_neg_direct _).trans_le gaussianPaid) (abs_neg_direct _).le)
  have original := periodWindowBankTerminalGreen_le bank ready height grid spatial checked cap
  have terminalPaid := periodKeptTerminalMasks_sub_area_le turn clock cap height grid spatial
  change Fraction.abs (((central + ribbon) + far) + edge + geodesic - angular) ≤ _
  rw [show ((central + ribbon) + far) + edge + geodesic - angular =
    ((gaussian + capArea) + edge + geodesic - angular) + ((central - gaussian) + ((ribbon + far) - capArea)) by ring1]
  have paid := (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct original
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct centralPaid terminalPaid)))
  apply paid.trans_eq
  ring1

end Purelib.Geometry.Surfaces.Implicit.Graph
