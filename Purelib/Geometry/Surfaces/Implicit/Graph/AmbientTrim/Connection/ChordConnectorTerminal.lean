module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnector
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillTerminalSides
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.AreaBounds
import Purelib.Tactic.Ring

/-! # The terminal cap's unchanged physical boundary and original returning-cut cancellation -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow TerminalCut ExitTriangle tubeBox pivotSpan)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable (piece : ContactPiece cell contactDepth) (clock : piece.Clock) {window : Bounds}
variable (finalWindow : FilledWindow piece window rootDepth) (atEnd : window.upper = piece.exitClock.lower)
variable (saved : ExitTriangle piece (finalWindow.terminalCut piece atEnd))

/-- Read the actual positive coordinate coefficient on the literal Cartesian triangle wall and return cut. -/
@[expose] public def axisConnection (height : Sparse Rational 2) (grid : Quadrature) (axis : Axis) (tag : Canonical) :
    Rational :=
  contactConnectionAlong height grid tag (fiberPoint axis 0 1)

/-- The terminal triangle's three directed terms use the actual chord, retained Cartesian wall and returning cut.

The returning seam keeps the exact tags of the last certain chart with
opposed orientation. Its common physical coefficient is evaluated on
the same original induced metric and rational period grid.
-/
@[expose] public def periodTerminalBoundary (height : Sparse Rational 2) (grid spatial : Quadrature) (sideDepth : Nat) :
    Rational :=
  let cut := finalWindow.terminalCut piece atEnd
  periodChordReading height grid spatial cut.start cut.finish +
    (saved.wall piece clock).flux sideDepth (axisConnection height grid) -
    finalWindow.exitCut piece sideDepth (axisConnection height grid (piece.port false).axis)

/-- Once the true common cut cancels, the finite directed boundary contains exactly the outgoing chord and kept wall. -/
public theorem periodTerminalBoundary_add_exit (height : Sparse Rational 2) (grid spatial : Quadrature)
    (sideDepth : Nat) :
    let cut := finalWindow.terminalCut piece atEnd
    finalWindow.exitCut piece sideDepth (axisConnection height grid (piece.port false).axis) +
        periodTerminalBoundary piece clock finalWindow atEnd saved height grid spatial sideDepth =
      periodChordReading height grid spatial cut.start cut.finish +
        (saved.wall piece clock).flux sideDepth (axisConnection height grid) := by
  unfold periodTerminalBoundary
  dsimp only
  ring1

/-- The terminal ribbon pays the surviving non-Cartesian flux while the exact original wall remains in sewing. -/
public theorem periodTerminalBoundary_sub_wall_le (height : Sparse Rational 2) (grid spatial : Quadrature)
    (sideDepth : Nat) :
    let cut := finalWindow.terminalCut piece atEnd
    Fraction.abs (finalWindow.exitCut piece sideDepth (axisConnection height grid (piece.port false).axis) +
        periodTerminalBoundary piece clock finalWindow atEnd saved height grid spatial sideDepth -
        (saved.wall piece clock).flux sideDepth (axisConnection height grid)) ≤
      periodConnectorAllowance height grid (tubeBox piece piece.exitClock (pivotSpan piece)) cut.start cut.finish := by
  let cut := finalWindow.terminalCut piece atEnd
  let chord := periodChordReading height grid spatial cut.start cut.finish
  let wall := (saved.wall piece clock).flux sideDepth (axisConnection height grid)
  dsimp only
  rw [periodTerminalBoundary_add_exit]
  change Fraction.abs (chord + wall - wall) ≤ _
  rw [show chord + wall - wall = chord by ring1]
  exact periodConnector_abs_le height grid spatial _ cut.start cut.finish
    cut.vertices_inside.1 cut.vertices_inside.2.1

/-- The computed original signed Gaussian density pays the exact terminal triangle on the same retained ribbon. -/
@[expose] public def periodTerminalAreaAllowance (height : Sparse Rational 2) : Rational :=
  let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
  boxContent ribbon * graphGaussianCeiling height ribbon * (1 / 2)

/-- The actual weighted original Gaussian area of the retained triangle is paid without a supplied source bound. -/
public theorem periodTerminalArea_abs_le {cut : TerminalCut piece rootDepth} (triangle : ExitTriangle piece cut)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    Fraction.abs (triangle.areaReading depth (graphGaussianPeriodSource height grid)) ≤
      periodTerminalAreaAllowance piece height :=
  triangle.areaReading_abs_le depth _ (graphGaussianCeiling_nonneg height _) (fun _ inside =>
    graphGaussianPeriodSource_abs_le height grid _ inside)

end Purelib.Geometry.Surfaces.Implicit.Graph
