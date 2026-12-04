module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminalGreen
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenCartesian
-- Compare original physical terminal vertices, side intervals, and directed folds literally.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillTerminal
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillTerminalSides
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillCut
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.Side
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminal
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Preserve the original terminal triangle's Green boundary while attaching its Cartesian seam -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Interval (Bounds)
open Interval.Bisection (lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow TerminalCut ExitTriangle point coordinate pivotSpan timeAt keptPivotSpan
  directedCut cutReading)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle (resolutionCount)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable (piece : ContactPiece cell contactDepth) (clock : piece.Clock) {window : Bounds}
variable (finalWindow : FilledWindow piece window rootDepth) (atEnd : window.upper = piece.exitClock.lower)
variable (saved : ExitTriangle piece (finalWindow.terminalCut piece atEnd))

/-- The exact terminal returning pivot interval uses the original last central root bracket midpoint. -/
private def returnSpan (cut : TerminalCut piece rootDepth) : Bounds :=
  keptPivotSpan piece (Interval.Bisection.midpoint cut.anchor.interval)
    ⟨cut.within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans cut.within.2⟩

/-- The original side orientation reads the literal first and last terminal wall vertices. -/
private theorem wallDirected {cut : TerminalCut piece rootDepth} (cap : ExitTriangle piece cut) :
    let side := cap.wall piece clock
    (if side.increasing then side.point side.span.lower else side.point side.span.upper) = cut.finish ∧
      (if side.increasing then side.point side.span.upper else side.point side.span.lower) = cut.corner := by
  let side := cap.wall piece clock
  change (if side.increasing then side.point side.span.lower else side.point side.span.upper) = _ ∧ _
  have orientation : side.increasing = !piece.forwardClock := cap.wall_increasing piece clock
  rw [orientation]
  let span := cap.wallWindow piece
  have geometry : side.span = orientedRange piece.forwardClock span := rfl
  have endpoints := cap.wall_endpoints piece clock
  rw [geometry]
  cases forward : piece.forwardClock
  · have physicalStart :
        (orientedRange false span).lower = coordinate piece (timeAt piece cut.finish) := by
      unfold coordinate
      rw [forward]
      rfl
    have physicalLast : (orientedRange false span).upper = coordinate piece piece.exitClock.lower := by
      unfold coordinate
      rw [forward]
      rfl
    change side.point (orientedRange false span).lower = _ ∧ side.point (orientedRange false span).upper = _
    rw [physicalStart, physicalLast]
    exact endpoints
  · have physicalStart :
        (orientedRange true span).upper = coordinate piece (timeAt piece cut.finish) := by
      unfold coordinate
      rw [forward]
      rfl
    have physicalLast : (orientedRange true span).lower = coordinate piece piece.exitClock.lower := by
      unfold coordinate
      rw [forward]
      rfl
    change side.point (orientedRange true span).upper = _ ∧ side.point (orientedRange true span).lower = _
    rw [physicalStart, physicalLast]
    exact endpoints

/-- The triangle's returning edge traverses the same kept pivot interval from wall to root. -/
private theorem returnDirected (cut : TerminalCut piece rootDepth) :
    let axis := (piece.port false).axis
    let across := coordinate piece piece.exitClock.lower
    let span := returnSpan piece cut
    let increasing := (piece.port false).rising
    (if increasing then fiberPoint axis across span.lower else fiberPoint axis across span.upper) = cut.corner ∧
      (if increasing then fiberPoint axis across span.upper else fiberPoint axis across span.lower) = cut.start := by
  dsimp only
  unfold returnSpan keptPivotSpan TerminalCut.corner TerminalCut.keptPivot TerminalCut.start point
  cases (piece.port false).rising <;> exact ⟨rfl, rfl⟩

/-- The sewing-compatible returning cut is exactly the negative of the original outgoing chart cut. -/
private theorem returnRead (cut : TerminalCut piece rootDepth) (height : Sparse Rational 2) (grid : Quadrature)
    (depth : Nat) :
    periodAxisReading height grid (piece.port false).axis (coordinate piece piece.exitClock.lower)
      (returnSpan piece cut) (piece.port false).rising depth =
        -cut.exitReading piece depth (axisConnection height grid (piece.port false).axis) := by
  unfold periodAxisReading TerminalCut.exitReading directedCut cutReading returnSpan
  let rising := (piece.port false).rising
  let reading := ClockCell.taggedReading (ClockCell.dyadic (returnSpan piece cut) depth)
    (fun parameter => axisConnection height grid (piece.port false).axis
      (fiberPoint (piece.port false).axis (coordinate piece piece.exitClock.lower) parameter))
  change orientedValue rising reading = -orientedValue (!rising) reading
  cases rising <;>
    simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- The exact endpoint correction of the actual terminal wall and original returning cut. -/
public def periodTerminalSeamCorrection (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) : Rational :=
  let cut := finalWindow.terminalCut piece atEnd
  let wall := saved.wall piece clock
  periodAxisCorrection height grid wall.axis wall.clock wall.span wall.increasing depth +
    periodAxisCorrection height grid (piece.port false).axis (coordinate piece piece.exitClock.lower)
      (returnSpan piece cut) (piece.port false).rising depth

attribute [local irreducible] axisConnection periodChordReading in
/-- The physical sewn terminal boundary differs from the genuine native Green boundary by the exact endpoint terms. -/
public theorem periodTerminalBoundary_green_eq (height : Sparse Rational 2) (grid spatial : Quadrature) :
    graphMappedBoundary Box.unit height saved.triangle.radialExpressions grid spatial =
      periodTerminalBoundary piece clock finalWindow atEnd saved height grid spatial spatial.depth +
        periodTerminalSeamCorrection piece clock finalWindow atEnd saved height grid spatial.depth := by
  let cut := finalWindow.terminalCut piece atEnd
  let wall := saved.wall piece clock
  have wallEnds := wallDirected piece clock saved
  have returnEnds := returnDirected piece cut
  have wallRead := periodAxisChord_eq height grid spatial wall.axis wall.clock wall.span wall.increasing
  have returnChord := periodAxisChord_eq height grid spatial (piece.port false).axis
    (coordinate piece piece.exitClock.lower) (returnSpan piece cut) (piece.port false).rising
  dsimp only at wallRead returnChord wallEnds returnEnds
  change (if wall.increasing then fiberPoint wall.axis wall.clock wall.span.lower else
      fiberPoint wall.axis wall.clock wall.span.upper) = cut.finish ∧ _ at wallEnds
  have wallEnd : (if wall.increasing then fiberPoint wall.axis wall.clock wall.span.upper else
      fiberPoint wall.axis wall.clock wall.span.lower) = cut.corner := wallEnds.2
  rw [wallEnds.1, wallEnd] at wallRead
  rw [returnEnds.1, returnEnds.2, returnRead piece cut,
    finalWindow.terminalCut_exitReading piece atEnd] at returnChord
  rw [graphMappedBoundary_triangle_eq]
  change periodChordReading height grid spatial cut.start cut.finish +
    periodChordReading height grid spatial cut.finish cut.corner +
    periodChordReading height grid spatial cut.corner cut.start = _
  rw [wallRead, returnChord]
  unfold periodTerminalBoundary periodTerminalSeamCorrection periodAxisReading FillingSide.flux FillingSide.point
  dsimp only [cut, wall]
  ring1

/-- The genuine terminal triangle midpoint area and existing sewn sides have a single additive Green payment.

The three terms pay native Green, anchor-to-midpoint differences, and
the two exact original reversed-tag endpoint corrections, respectively.
-/
public theorem periodTerminalGreen_sewn (height : Sparse Rational 2) (grid spatial : Quadrature) :
    Fraction.abs (saved.areaReading (resolutionCount spatial.depth) (graphGaussianPeriodSource height grid) +
        periodTerminalBoundary piece clock finalWindow atEnd saved height grid spatial spatial.depth) ≤
      ((periodTerminalGreen saved height grid spatial).val +
        periodTerminalMidpointAllowance saved height grid spatial) +
        Fraction.abs (periodTerminalSeamCorrection piece clock finalWindow atEnd saved height grid spatial.depth) := by
  let area := saved.areaReading (resolutionCount spatial.depth) (graphGaussianPeriodSource height grid)
  let boundary := periodTerminalBoundary piece clock finalWindow atEnd saved height grid spatial spatial.depth
  let mapped := graphMappedBoundary Box.unit height saved.triangle.radialExpressions grid spatial
  let correction := periodTerminalSeamCorrection piece clock finalWindow atEnd saved height grid spatial.depth
  have readback : mapped = boundary + correction :=
    periodTerminalBoundary_green_eq piece clock finalWindow atEnd saved height grid spatial
  have split : area + boundary = area + mapped + (-correction) := by rw [readback]; ring1
  change Fraction.abs (area + boundary) ≤ _
  rw [split]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
    (periodTerminalGreen_midpoint saved height grid spatial) (abs_neg_direct _).le)

end Purelib.Geometry.Surfaces.Implicit.Graph
