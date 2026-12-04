module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillTerminalSides
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.ClockSplit
-- The readback identifies the literal increasing Cartesian tags of both original edges.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.Side
import Purelib.Tactic.Ring

/-! # The original Cartesian walls after one admitted turn's exit bracket -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Partition renaming Interval → Cell

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth) (clock : piece.Clock)

/-- The actual original rectangle after the upper edge of the terminal bracket. -/
@[expose] public def afterExitBox : Box := tubeBox piece (afterExit piece clock) (pivotSpan piece)

/-- Unorient the contained interval onto its original complete physical coordinate. -/
private theorem unorient_refines (forward : Bool) {span part : Bounds}
    (inside : part.Refines (orientedRange forward span)) : (orientedRange forward part).Refines span := by
  cases forward
  · have first := Arithmetic.neg_le_neg_direct inside.2
    have last := Arithmetic.neg_le_neg_direct inside.1
    change -(-span.lower) ≤ -part.upper at first
    change -part.lower ≤ -(-span.upper) at last
    rw [neg_neg] at first last
    exact ⟨first, last⟩
  · exact inside

/-- The signed far clock remains on the original physical transverse interval. -/
private theorem afterExitSpan_refines : (orientedRange piece.forwardClock (afterExit piece clock)).Refines
    (axisSpan (piece.port false).axis.other cell.sample.box) :=
  unorient_refines piece.forwardClock
    ⟨clock.within.1.trans (clock.ordered.trans piece.exitClock.valid), le_rfl⟩

/-- The tail rectangle keeps the whole original pivot interval at every transverse value. -/
private theorem afterExitBox_pivot : axisSpan (piece.port false).axis (afterExitBox piece clock) = pivotSpan piece := by
  let horizontal := orientedRange piece.forwardClock (afterExit piece clock)
  let vertical := pivotSpan piece
  unfold afterExitBox tubeBox
  change axisSpan _ (match (piece.port false).axis with
    | .x => ⟨vertical.lower, vertical.upper, horizontal.lower, horizontal.upper, vertical.valid, horizontal.valid⟩
    | .y => ⟨horizontal.lower, horizontal.upper, vertical.lower, vertical.upper, horizontal.valid, vertical.valid⟩) =
      vertical
  cases (piece.port false).axis <;> rfl

/-- The tail rectangle keeps the exact shortened original physical clock interval. -/
private theorem afterExitBox_across : axisSpan (piece.port false).axis.other (afterExitBox piece clock) =
    orientedRange piece.forwardClock (afterExit piece clock) := by
  let horizontal := orientedRange piece.forwardClock (afterExit piece clock)
  let vertical := pivotSpan piece
  unfold afterExitBox tubeBox
  change axisSpan _ (match (piece.port false).axis with
    | .x => ⟨vertical.lower, vertical.upper, horizontal.lower, horizontal.upper, vertical.valid, horizontal.valid⟩
    | .y => ⟨horizontal.lower, horizontal.upper, vertical.lower, vertical.upper, horizontal.valid, vertical.valid⟩) =
      horizontal
  cases (piece.port false).axis <;> rfl

/-- The second coordinate swap recovers the original physical axis. -/
private theorem axis_other_other (axis : Axis) : axis.other.other = axis := by
  cases axis <;> rfl

/-- An untouched longitudinal outside face of the actual far rectangle, with its original leaf owner. -/
public def afterExitWall (upper : Bool) : FillingSide cell.sample.box :=
  ⟨(piece.port false).axis.other, upper, orientedRange piece.forwardClock (afterExit piece clock),
    afterExitSpan_refines piece clock⟩

/-- The final transverse face is already an original face of the source leaf. -/
public def afterExitFace : FillingSide cell.sample.box :=
  FillingSide.ofBoxFace cell.sample.box (piece.port false).axis piece.forwardClock

/-- The whole far rectangle contributes only its genuine three exterior original leaf-side occurrences. -/
@[expose] public def afterExitSides : List (FillingSide cell.sample.box) :=
  [afterExitWall piece clock false, afterExitFace piece, afterExitWall piece clock true]

/-- Matching physical axis, original fixed coordinate, support and direction preserve every weighted tag. -/
private theorem flux_eq {first last : Box} (a : FillingSide first) (b : FillingSide last)
    (axis : a.axis = b.axis) (clock : a.clock = b.clock) (span : a.span = b.span) (sign : a.increasing = b.increasing)
    (depth : Nat) (coefficient : Axis → Canonical → Rational) :
    a.flux depth coefficient = b.flux depth coefficient := by
  unfold FillingSide.flux FillingSide.point
  rw [axis, clock, span, sign]

/-- The far rectangle uses the same physical tags as the two original longitudinal faces. -/
public theorem afterExitWall_flux (upper : Bool) (depth : Nat) (coefficient : Axis → Canonical → Rational) :
    (afterExitWall piece clock upper).flux depth coefficient =
      (FillingSide.ofBoxFace (afterExitBox piece clock) (piece.port false).axis.other upper).flux
        depth coefficient := by
  apply flux_eq
  · rfl
  · change faceCoordinate (piece.port false).axis.other.other cell.sample.box upper =
      faceCoordinate (piece.port false).axis.other.other (afterExitBox piece clock) upper
    rw [axis_other_other]
    unfold faceCoordinate
    rw [afterExitBox_pivot piece clock]
    rfl
  · exact (afterExitBox_across piece clock).symm
  · rfl

/-- The final signed clock endpoint is the same physical endpoint of the whole original leaf. -/
private theorem farFinish (forward : Bool) (whole tail : Bounds)
    (same : tail.upper = (orientedRange forward whole).upper) :
    (if forward then whole.upper else whole.lower) =
      (if forward then (orientedRange forward tail).upper else (orientedRange forward tail).lower) := by
  cases forward
  · change tail.upper = -whole.lower at same
    change whole.lower = -tail.upper
    rw [same, neg_neg]
  · exact same.symm

/-- The original final face retains the same pivot span and final physical coordinate. -/
public theorem afterExitFace_flux (depth : Nat) (coefficient : Axis → Canonical → Rational) :
    (afterExitFace piece).flux depth coefficient =
      (FillingSide.ofBoxFace (afterExitBox piece clock) (piece.port false).axis piece.forwardClock).flux
        depth coefficient := by
  apply flux_eq
  · rfl
  · change faceCoordinate (piece.port false).axis.other cell.sample.box piece.forwardClock =
      faceCoordinate (piece.port false).axis.other (afterExitBox piece clock) piece.forwardClock
    unfold faceCoordinate
    rw [afterExitBox_across piece clock]
    exact farFinish piece.forwardClock _ _ rfl
  · exact (afterExitBox_pivot piece clock).symm
  · rfl

/-- The first far physical side lies at the exact original outer bracket endpoint. -/
private theorem farStart (forward : Bool) (tail : Bounds) :
    (if !forward then (orientedRange forward tail).upper else (orientedRange forward tail).lower) =
      orientedValue forward tail.lower := by
  cases forward <;> rfl

variable {piece} {rootDepth : Nat}

/-- The actual discarded-corner continuation exposes both remaining ribbon walls and the genuine far faces. -/
@[expose] public def TerminalCut.discardedOuterSides (cut : TerminalCut piece rootDepth) :
    List (FillingSide cell.sample.box) :=
  cut.discardedRemainder piece clock :: cut.ribbonKeptWall piece clock :: afterExitSides piece clock

/-- The actual entering face of the far rectangle cancels exactly the full ribbon's outgoing physical pivot tags. -/
public theorem ribbonExit_add_afterExitEntry (cut : TerminalCut piece rootDepth)
    (depth : Nat) (coefficient : Axis → Canonical → Rational) :
    cut.ribbonExitReading piece depth (coefficient (piece.port false).axis) +
      (FillingSide.ofBoxFace (afterExitBox piece clock) (piece.port false).axis (!piece.forwardClock)).flux
        depth coefficient = 0 := by
  let axis := (piece.port false).axis
  let side := FillingSide.ofBoxFace (afterExitBox piece clock) axis (!piece.forwardClock)
  have axis_eq : side.axis = axis := rfl
  have span_eq : side.span = pivotSpan piece := afterExitBox_pivot piece clock
  have fixed : side.clock = coordinate piece piece.exitClock.upper := by
    change faceCoordinate axis.other (afterExitBox piece clock) (!piece.forwardClock) = _
    unfold faceCoordinate
    rw [afterExitBox_across piece clock]
    exact farStart piece.forwardClock (afterExit piece clock)
  have opposed : side.increasing = (piece.port false).rising := by
    unfold side FillingSide.increasing FillingSide.ofBoxFace ContactPiece.forwardClock
    dsimp only [axis]
    cases (piece.port false).axis <;> cases (piece.port false).rising <;> rfl
  unfold TerminalCut.ribbonExitReading
  change _ + side.flux depth coefficient = 0
  unfold FillingSide.flux FillingSide.point
  rw [axis_eq, span_eq, fixed, opposed]
  let value := Cell.taggedReading (Cell.dyadic (pivotSpan piece) depth)
    (fun pivot => coefficient axis (Clock.point piece piece.exitClock.upper pivot))
  change orientedValue (!(piece.port false).rising) value + orientedValue (piece.port false).rising value = 0
  cases (piece.port false).rising
  · change value + -value = 0
    ring1
  · change -value + value = 0
    ring1

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
