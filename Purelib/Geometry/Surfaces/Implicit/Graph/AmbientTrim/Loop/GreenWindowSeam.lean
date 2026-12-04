module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowDirected
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.Side
-- Read the unchanged original tags of the two cuts, the physical wall, and the checked four-edge word.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenCartesian
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillCut
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Sew the original directed window Green reading to the kept physical tags -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Interval (Bounds)
open Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow coordinate pivotSpan point keptPivotSpan directedCut cutReading)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {window : Bounds} (saved : FilledWindow piece window rootDepth)
variable (clock : piece.Clock) (inside : window.Refines (clock.fullSpan piece))

/-- Orient a retained pivot span using the unchanged original bracket. -/
private def windowCutSpan (leaving : Bool) : Bounds :=
  if leaving then keptPivotSpan piece (midpoint saved.last.interval)
    ⟨saved.lastWithin.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans saved.lastWithin.2⟩
  else keptPivotSpan piece (midpoint saved.tube.anchor.interval)
    ⟨saved.tube.within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans saved.tube.within.2⟩

/-- The exact increasing-coordinate endpoints of the retained exit cut give the original directed edge. -/
private theorem exit_edge :
    let axis := (piece.port false).axis
    let fixed := coordinate piece window.upper
    let span := windowCutSpan saved true
    let increasing := !(piece.port false).rising
    ((if increasing then fiberPoint axis fixed span.lower else fiberPoint axis fixed span.upper),
      (if increasing then fiberPoint axis fixed span.upper else fiberPoint axis fixed span.lower)) =
        contactWindowEdge saved 1 := by
  dsimp only
  unfold contactWindowEdge windowCutSpan keptPivotSpan point
  cases (piece.port false).rising <;> rfl

/-- The returning boundary orientation of the entry cut uses the same original partition. -/
private theorem entry_edge :
    let axis := (piece.port false).axis
    let fixed := coordinate piece window.lower
    let span := windowCutSpan saved false
    let increasing := (piece.port false).rising
    ((if increasing then fiberPoint axis fixed span.lower else fiberPoint axis fixed span.upper),
      (if increasing then fiberPoint axis fixed span.upper else fiberPoint axis fixed span.lower)) =
        contactWindowEdge saved 3 := by
  dsimp only
  unfold contactWindowEdge windowCutSpan keptPivotSpan point
  cases (piece.port false).rising <;> rfl

/-- The kept wall returns along the original physical face from the last retained clock to the first one. -/
private theorem wall_edge :
    let wall := saved.longitudinal piece clock inside
    ((if wall.increasing then wall.point wall.span.lower else wall.point wall.span.upper),
      (if wall.increasing then wall.point wall.span.upper else wall.point wall.span.lower)) =
      contactWindowEdge saved 2 := by
  let wall := saved.longitudinal piece clock inside
  let kept := if (piece.port false).rising then (pivotSpan piece).lower else (pivotSpan piece).upper
  have sideAt (time : Rational) : wall.point (coordinate piece time) = point piece time kept := by
    have original := saved.longitudinal_point piece clock inside time
    have side : faceCoordinate (piece.port false).axis cell.sample.box (!(piece.port false).rising) = kept := by
      unfold kept
      cases (piece.port false).rising <;> rfl
    rw [side] at original
    exact original
  have direction : wall.increasing = !piece.forwardClock := saved.longitudinal_increasing piece clock inside
  have span : wall.span = orientedRange piece.forwardClock window := rfl
  change ((if wall.increasing then wall.point wall.span.lower else wall.point wall.span.upper),
    (if wall.increasing then wall.point wall.span.upper else wall.point wall.span.lower)) = _
  rw [direction, span]
  have first : contactWindowEdge saved 2 = (point piece window.upper kept, point piece window.lower kept) := rfl
  rw [first]
  cases forward : piece.forwardClock
  · have firstClock : (orientedRange false window).lower = coordinate piece window.upper := by
      unfold coordinate
      rw [forward]
      rfl
    have lastClock : (orientedRange false window).upper = coordinate piece window.lower := by
      unfold coordinate
      rw [forward]
      rfl
    change (wall.point (orientedRange false window).lower, wall.point (orientedRange false window).upper) = _
    rw [firstClock, lastClock, sideAt, sideAt]
  · have firstClock : (orientedRange true window).upper = coordinate piece window.upper := by
      unfold coordinate
      rw [forward]
      rfl
    have lastClock : (orientedRange true window).lower = coordinate piece window.lower := by
      unfold coordinate
      rw [forward]
      rfl
    change (wall.point (orientedRange true window).upper, wall.point (orientedRange true window).lower) = _
    rw [firstClock, lastClock, sideAt, sideAt]

/-- The original three Cartesian side corrections retain their exact physical endpoints and spans. -/
public def periodContactWindowSeamCorrection (height : Sparse Rational 2) (grid : Quadrature)
    (depth : Nat) : Rational :=
  let axis := (piece.port false).axis
  let rising := (piece.port false).rising
  let wall := saved.longitudinal piece clock inside
  periodAxisCorrection height grid axis (coordinate piece window.upper) (windowCutSpan saved true) (!rising) depth +
    periodAxisCorrection height grid wall.axis wall.clock wall.span wall.increasing depth +
    periodAxisCorrection height grid axis (coordinate piece window.lower) (windowCutSpan saved false) rising depth

/-- Keep the affine contact chord and the original increasing-coordinate tags on the three Cartesian edges. -/
@[expose] public def periodContactWindowSewnBoundary (height : Sparse Rational 2)
    (grid spatial : Quadrature) : Rational :=
  let chord := contactWindowEdge saved 0
  let coefficient := axisConnection height grid
  let cutRead := coefficient (piece.port false).axis
  periodChordReading height grid spatial chord.1 chord.2 + saved.exitCut piece spatial.depth cutRead +
    (saved.longitudinal piece clock inside).flux spatial.depth coefficient + saved.entryCut piece spatial.depth cutRead

/-- The checked window preserves the same signed original chord, cuts and wall with exact endpoint allowances.

The directed chart tags and shared Cartesian tags are distinct finite
observations. The three displayed physical endpoint corrections account
for precisely the reversed tag intervals, without replacing the actual
original side coefficients or interval owners.
-/
public theorem periodContactWindowBoundary_sewn_eq (height : Sparse Rational 2) (grid spatial : Quadrature)
    (checked : ∀ side, ContactWindowEdgeIdentity saved side) :
    periodContactWindowBoundary saved height grid spatial =
      periodContactWindowSewnBoundary saved clock inside height grid spatial +
        periodContactWindowSeamCorrection saved clock inside height grid spatial.depth := by
  let axis := (piece.port false).axis
  let rising := (piece.port false).rising
  let wall := saved.longitudinal piece clock inside
  let depth := spatial.depth
  let read := axisConnection height grid
  have exiting := periodAxisChord_eq height grid spatial axis (coordinate piece window.upper)
    (windowCutSpan saved true) (!rising)
  have entering := periodAxisChord_eq height grid spatial axis (coordinate piece window.lower)
    (windowCutSpan saved false) rising
  have wallRead := periodAxisChord_eq height grid spatial wall.axis wall.clock wall.span wall.increasing
  dsimp only at exiting entering wallRead
  have exitEdge := exit_edge saved
  have entryEdge := entry_edge saved
  have wallEdge := wall_edge saved clock inside
  dsimp only at exitEdge entryEdge wallEdge
  have exitFirst := congrArg Prod.fst exitEdge
  have exitLast := congrArg Prod.snd exitEdge
  have entryFirst := congrArg Prod.fst entryEdge
  have entryLast := congrArg Prod.snd entryEdge
  dsimp only [Prod.fst, Prod.snd] at exitFirst exitLast entryFirst entryLast
  rw [exitFirst, exitLast] at exiting
  rw [entryFirst, entryLast] at entering
  change periodChordReading height grid spatial
    (if wall.increasing then wall.point wall.span.lower else wall.point wall.span.upper)
    (if wall.increasing then wall.point wall.span.upper else wall.point wall.span.lower) = _ at wallRead
  have wallFirst := congrArg Prod.fst wallEdge
  have wallLast := congrArg Prod.snd wallEdge
  dsimp only [Prod.fst, Prod.snd] at wallFirst wallLast
  rw [wallFirst, wallLast] at wallRead
  have exitPaid : periodAxisReading height grid axis (coordinate piece window.upper)
      (windowCutSpan saved true) (!rising) depth = saved.exitCut piece depth (read axis) := rfl
  have entryPaid : periodAxisReading height grid axis (coordinate piece window.lower)
      (windowCutSpan saved false) rising depth = saved.entryCut piece depth (read axis) := by
    unfold periodAxisReading FilledWindow.entryCut directedCut cutReading
    let raw := ClockCell.taggedReading (ClockCell.dyadic (windowCutSpan saved false) depth)
      (fun parameter => read axis (fiberPoint axis (coordinate piece window.lower) parameter))
    change orientedValue rising raw = -orientedValue (!rising) raw
    cases rising <;>
      simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
        ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1
  have wallPaid : periodAxisReading height grid wall.axis wall.clock wall.span wall.increasing depth =
      wall.flux depth read := rfl
  rw [exitPaid] at exiting
  rw [entryPaid] at entering
  rw [wallPaid] at wallRead
  rw [periodContactWindowBoundary_edges saved height grid spatial checked]
  let chord (side : Fin 4) :=
    periodChordReading height grid spatial (contactWindowEdge saved side).1 (contactWindowEdge saved side).2
  change chord 0 + (chord 1 + (chord 2 + (chord 3 + 0))) = _
  unfold chord
  rw [exiting, wallRead, entering]
  unfold periodContactWindowSewnBoundary periodContactWindowSeamCorrection
  dsimp only [axis, rising, wall, depth, read]
  ring1

/-- The original signed window area and the actual sewn side tags have a checked combined Green payment. -/
public theorem periodContactWindowGreen_sewn (height : Sparse Rational 2) (grid spatial : Quadrature)
    (checked : ∀ side, ContactWindowEdgeIdentity saved side) :
    Fraction.abs (periodContactWindowArea saved height grid spatial.depth +
      periodContactWindowSewnBoundary saved clock inside height grid spatial) ≤
      (periodContactWindowGreen saved height grid spatial).val +
        Fraction.abs (periodContactWindowSeamCorrection saved clock inside height grid spatial.depth) := by
  let area := periodContactWindowArea saved height grid spatial.depth
  let sewn := periodContactWindowSewnBoundary saved clock inside height grid spatial
  let mapped := periodContactWindowBoundary saved height grid spatial
  let correction := periodContactWindowSeamCorrection saved clock inside height grid spatial.depth
  have readback : mapped = sewn + correction := periodContactWindowBoundary_sewn_eq saved clock inside height grid
    spatial checked
  change Fraction.abs (area + sewn) ≤ _
  rw [show area + sewn = area + mapped + (-correction) by rw [readback]; ring1]
  exact (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (periodContactWindowGreen saved height grid spatial).property.2
      (abs_neg_direct _).le)

end Purelib.Geometry.Surfaces.Implicit.Graph
