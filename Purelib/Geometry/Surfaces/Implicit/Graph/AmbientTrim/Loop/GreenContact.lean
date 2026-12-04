module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindow
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminalSeam
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Add the original Green readings of the central windows and retained terminal cap -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear (sum_add sum_zero)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Interval (Bounds)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow ExitTriangle)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle (resolutionCount)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable (piece : ContactPiece cell contactDepth) (clock : piece.Clock)

/-- Sum the original signed area and native directed Green readings of the retained central windows. -/
public theorem periodContactWindowsGreen (windows : List ((window : Bounds) × FilledWindow piece window rootDepth))
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    Fraction.abs ((windows.map fun row => periodContactWindowArea row.2 height grid spatial.depth).sum +
      (windows.map fun row => periodContactWindowBoundary row.2 height grid spatial).sum) ≤
      (windows.map fun row => (periodContactWindowGreen row.2 height grid spatial).val).sum := by
  let area (row : (window : Bounds) × FilledWindow piece window rootDepth) :=
    periodContactWindowArea row.2 height grid spatial.depth
  let boundary (row : (window : Bounds) × FilledWindow piece window rootDepth) :=
    periodContactWindowBoundary row.2 height grid spatial
  let fee (row : (window : Bounds) × FilledWindow piece window rootDepth) :=
    (periodContactWindowGreen row.2 height grid spatial).val
  have paid := sum_sub_le (fun row => area row + boundary row) (fun _ => 0) fee windows (fun row _ => by
    have localPaid := (periodContactWindowGreen row.2 height grid spatial).property.2
    have same : area row + boundary row - 0 = area row + boundary row := by ring1
    rw [same]
    exact localPaid)
  rw [sum_zero, sum_add] at paid
  have same : (windows.map area).sum + (windows.map boundary).sum - 0 =
      (windows.map area).sum + (windows.map boundary).sum := by ring1
  rw [same] at paid
  exact paid

/-- Add the exact positive terminal triangle contribution to the original Green reading of the central windows.

The window contributions keep their original directed tags. The actual
terminal midpoint and Cartesian tags use separate, additive allowances
for their actual same-cell retag discrepancy and exact reversed endpoint correction.
-/
public theorem periodContactGreen_sewn
    (windows : List ((window : Bounds) × FilledWindow piece window rootDepth))
    {window : Bounds} (finalWindow : FilledWindow piece window rootDepth) (atEnd : window.upper = piece.exitClock.lower)
    (saved : ExitTriangle piece (finalWindow.terminalCut piece atEnd))
    (height : Sparse Rational 2) (grid spatial : Quadrature) :
    Fraction.abs (((windows.map fun row => periodContactWindowArea row.2 height grid spatial.depth).sum +
        saved.areaReading (resolutionCount spatial.depth) (graphGaussianPeriodSource height grid)) +
      ((windows.map fun row => periodContactWindowBoundary row.2 height grid spatial).sum +
        periodTerminalBoundary piece clock finalWindow atEnd saved height grid spatial spatial.depth)) ≤
      (windows.map fun row => (periodContactWindowGreen row.2 height grid spatial).val).sum +
        (((periodTerminalGreen saved height grid spatial).val +
          periodTerminalMidpointAllowance saved height grid spatial) +
          Fraction.abs
            (periodTerminalSeamCorrection piece clock finalWindow atEnd saved height grid spatial.depth)) := by
  let windowArea := (windows.map fun row => periodContactWindowArea row.2 height grid spatial.depth).sum
  let windowBoundary := (windows.map fun row => periodContactWindowBoundary row.2 height grid spatial).sum
  let terminalArea := saved.areaReading (resolutionCount spatial.depth) (graphGaussianPeriodSource height grid)
  let terminalBoundary := periodTerminalBoundary piece clock finalWindow atEnd saved height grid spatial spatial.depth
  change Fraction.abs ((windowArea + terminalArea) + (windowBoundary + terminalBoundary)) ≤ _
  rw [show (windowArea + terminalArea) + (windowBoundary + terminalBoundary) =
    (windowArea + windowBoundary) + (terminalArea + terminalBoundary) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (periodContactWindowsGreen piece windows height grid spatial)
    (periodTerminalGreen_sewn piece clock finalWindow atEnd saved height grid spatial))

end Purelib.Geometry.Surfaces.Implicit.Graph
