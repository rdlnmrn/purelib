module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowChord
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminalSeam
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Attach the actual outgoing terminal triangle to its original central Green window bank -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (WindowBank FilledWindow TerminalCut ExitTriangle lastWindow_upper)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle (resolutionCount)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock} {depth : Nat}
variable (bank : WindowBank piece clock depth rootDepth) (ready : ∀ index, (bank.windows.get index).Ready)

/-- The final window index of the original nonempty dyadic bank. -/
private def finalIndex (depth : Nat) : Fin (2 ^ depth) :=
  ⟨2 ^ depth - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩

/-- The final retained window reaches the original beginning of the terminal clock bracket. -/
private theorem finalClock :
    (ClockCell.dyadicPart (clock.span piece) depth (finalIndex depth)).upper = piece.exitClock.lower := by
  apply lastWindow_upper piece clock depth (finalIndex depth)
  have nonempty : 1 ≤ (2 : Nat) ^ depth := Nat.pow_pos (by decide)
  change ¬ 2 ^ depth - 1 + 1 < 2 ^ depth
  rw [Nat.sub_add_cancel nonempty]
  exact Nat.lt_irrefl _

/-- The last checked window supplies the original terminal cut, retaining all the original attach outcomes. -/
public def periodWindowBankTerminalCut : TerminalCut piece rootDepth :=
  (bank.windowAt (finalIndex depth) (ready (finalIndex depth))).val.terminalCut piece finalClock

/-- Read the final original outgoing cut using the same physical increasing tags as the retained central boundary. -/
@[expose] public def periodWindowBankExit (height : Sparse Rational 2) (grid : Quadrature) (spatial : Nat) : Rational :=
  let last : Fin (2 ^ depth) := ⟨2 ^ depth - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩
  (bank.windowAt last (ready last)).val.exitCut piece spatial
    (axisConnection height grid (piece.port false).axis)

/-- The outgoing central Green fold is the same actual outgoing cut stored by either terminal mode. -/
public theorem periodWindowBankExit_eq_cut (height : Sparse Rational 2) (grid : Quadrature) (spatial : Nat) :
    periodWindowBankExit bank ready height grid spatial =
      (periodWindowBankTerminalCut bank ready).exitReading piece spatial
        (axisConnection height grid (piece.port false).axis) :=
  ((bank.windowAt (finalIndex depth) (ready (finalIndex depth))).val.terminalCut_exitReading piece finalClock
    spatial (axisConnection height grid (piece.port false).axis)).symm

/-- The original last bracket sample supplies a checked root at the certain clock's outgoing endpoint. -/
public def periodWindowBankExitSample : ContactFiberSample piece piece.exitClock.lower rootDepth :=
  finalClock ▸ contactWindowLastSample (bank.windowAt (finalIndex depth) (ready (finalIndex depth))).val

/-- Keep the actual native, midpoint and reversed-tag allowances for the admitted terminal triangle. -/
public def periodWindowBankTerminalAllowance (height : Sparse Rational 2) (grid spatial : Quadrature)
    (cap : ExitTriangle piece (periodWindowBankTerminalCut bank ready)) : Rational :=
  let final := (bank.windowAt (finalIndex depth) (ready (finalIndex depth))).val
  ((periodTerminalGreen cap height grid spatial).val + periodTerminalMidpointAllowance cap height grid spatial) +
    Fraction.abs (periodTerminalSeamCorrection piece clock final finalClock cap height grid spatial.depth)

/-- The actual last cut cancels when the genuine positive terminal triangle is attached.

The remaining cap terms are the genuine midpoint Gaussian area, the
original short connector chord, and the original kept wall portion.
The central true-curve term and its exact angular subtraction use the
same original lower-bracket samples as the retained central windows.
-/
public theorem periodWindowBankTerminalGreen_le (height : Sparse Rational 2) (grid spatial : Quadrature)
    (checked : ∀ index side, ContactWindowEdgeIdentity (bank.windowAt index (ready index)).val side)
    (cap : ExitTriangle piece (periodWindowBankTerminalCut bank ready)) :
    let samples := periodWindowBankSamples bank ready
    let chord := (List.ofFn fun index =>
      let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
      periodChordReading height grid spatial edge.1 edge.2).sum
    let gaussian := periodWindowBankArea bank ready height grid spatial.depth
    let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
    let exit := periodWindowBankExit bank ready height grid spatial.depth
    let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
    let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
    let terminal := periodWindowBankTerminalCut bank ready
    let area := cap.areaReading (resolutionCount spatial.depth) (graphGaussianPeriodSource height grid)
    let connector := periodChordReading height grid spatial terminal.start terminal.finish
    let wall := (cap.wall piece clock).flux spatial.depth (axisConnection height grid)
    Fraction.abs ((gaussian + area) + ((cartesian - exit) + connector + wall) + geodesic - angular) ≤
      (periodWindowBankAllowance bank ready height grid spatial +
        (List.ofFn fun index => periodWindowChordAllowance (bank.windowAt index (ready index)).val height grid).sum) +
      periodWindowBankTerminalAllowance bank ready height grid spatial cap := by
  let final := (bank.windowAt (finalIndex depth) (ready (finalIndex depth))).val
  let samples := periodWindowBankSamples bank ready
  let chord := (List.ofFn fun index =>
    let edge := contactWindowEdge (bank.windowAt index (ready index)).val 0
    periodChordReading height grid spatial edge.1 edge.2).sum
  let gaussian := periodWindowBankArea bank ready height grid spatial.depth
  let cartesian := periodWindowBankBoundary bank ready height grid spatial - chord
  let exit := periodWindowBankExit bank ready height grid spatial.depth
  let geodesic := contactDyadicTurning piece height grid (clock.span piece) depth rootDepth samples
  let angular := contactDyadicAngular piece height grid (clock.span piece) depth rootDepth samples
  let terminal := periodWindowBankTerminalCut bank ready
  let area := cap.areaReading (resolutionCount spatial.depth) (graphGaussianPeriodSource height grid)
  let connector := periodChordReading height grid spatial terminal.start terminal.finish
  let wall := (cap.wall piece clock).flux spatial.depth (axisConnection height grid)
  let boundary := periodTerminalBoundary piece clock final finalClock cap height grid spatial spatial.depth
  have cancels : exit + boundary = connector + wall :=
    periodTerminalBoundary_add_exit piece clock final finalClock cap height grid spatial spatial.depth
  have central := periodWindowBankGreen_turning_le bank ready height grid spatial checked
  have capPaid := periodTerminalGreen_sewn piece clock final finalClock cap height grid spatial
  change Fraction.abs ((gaussian + area) + ((cartesian - exit) + connector + wall) + geodesic - angular) ≤ _
  rw [show (cartesian - exit) + connector + wall = cartesian + boundary by
    calc
      _ = cartesian - exit + (connector + wall) := by ring1
      _ = _ := by rw [← cancels]; ring1]
  rw [show (gaussian + area) + (cartesian + boundary) + geodesic - angular =
    (gaussian + cartesian + geodesic - angular) + (area + boundary) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct central capPaid)

end Purelib.Geometry.Surfaces.Implicit.Graph
