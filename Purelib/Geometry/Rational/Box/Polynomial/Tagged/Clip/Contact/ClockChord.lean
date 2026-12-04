module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.ClockSupport
-- The projected port axes and oriented sides reduce to the original sweep and turn selectors.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Strict forward clock of the original port chord -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (lower_le_midpoint midpoint_le_upper)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}

/-- Any original port parameter has the exact original transverse face coordinate. -/
private theorem point_transverse {box : Box} (port : ContactPort model box) (parameter : Rational) :
    port.axis.other.read (port.point parameter) = port.clock := by
  unfold ContactPort.point
  cases port with
  | mk pivot upper rising bracket => cases pivot <;> rfl

/-- Any original port parameter is the exact coordinate along that face. -/
private theorem point_pivot {box : Box} (port : ContactPort model box) (parameter : Rational) :
    port.axis.read (port.point parameter) = parameter := by
  unfold ContactPort.point
  cases port with
  | mk pivot upper rising bracket => cases pivot <;> rfl

/-- An original bracket strictly inside its face puts the actual midpoint strictly inside. -/
private theorem midpoint_strict {box : Box} (port : ContactPort model box) (placed : port.Placed) :
    (axisSpan port.axis box).lower < rootMidpoint port.bracket.interval ∧
      rootMidpoint port.bracket.interval < (axisSpan port.axis box).upper :=
  ⟨placed.1.trans_le (lower_le_midpoint _), (midpoint_le_upper _).trans_lt placed.2⟩

/-- The oriented sweep moves strictly from the first to the last transverse face. -/
private theorem oriented_faces (span : Bounds) (proper : span.lower < span.upper) (forward : Bool) :
    orientedValue forward (if !forward then span.upper else span.lower) <
      orientedValue forward (if forward then span.upper else span.lower) := by
  cases forward
  · exact Arithmetic.neg_lt_neg_direct proper
  · exact proper

/-- The chord between actual wall parameters advances through the same original incoming clock.

The exit parameter must be strictly within its original face. The
coordinate across the entering face does not depend on its parameter.
-/
public theorem portChord_forwardAt (piece : ContactPiece cell depth) (first last : Rational)
    (placed : (axisSpan (piece.port true).axis cell.sample.box).lower < last ∧
      last < (axisSpan (piece.port true).axis cell.sample.box).upper) :
    orientedValue piece.forwardClock ((piece.port false).axis.other.read ((piece.port false).point first)) <
      orientedValue piece.forwardClock ((piece.port false).axis.other.read ((piece.port true).point last)) := by
  rw [point_transverse]
  change piece.entryClock <
    orientedValue piece.forwardClock ((piece.port false).axis.other.read ((piece.port true).point last))
  cases piece with
  | sweep pivot arc =>
    let piece : ContactPiece cell depth := .sweep pivot arc
    have sameAxes : (piece.port false).axis.other = (piece.port true).axis.other := rfl
    change piece.entryClock <
      orientedValue piece.forwardClock ((piece.port false).axis.other.read ((piece.port true).point last))
    rw [sameAxes, point_transverse]
    have forward : piece.forwardClock = arc.sweep.increasingClock := by
      cases pivot <;> rfl
    let span := axisSpan pivot.other cell.sample.box
    have proper : span.lower < span.upper := by
      cases pivot
      · exact arc.sweep.proper.2
      · exact arc.sweep.proper.1
    have sides : piece.entryClock =
        orientedValue piece.forwardClock (if !arc.sweep.increasingClock then span.upper else span.lower) := by
      rfl
    have exitFace : (piece.port true).clock = (if arc.sweep.increasingClock then span.upper else span.lower) := by
      rfl
    rw [sides, exitFace, forward]
    exact oriented_faces span proper arc.sweep.increasingClock
  | turn observed =>
    let piece : ContactPiece cell depth := .turn observed
    let exit := piece.port true
    change piece.entryClock < orientedValue piece.forwardClock ((piece.port false).axis.other.read (exit.point last))
    have axis : exit.axis = (piece.port false).axis.other := by
      dsimp only [piece, exit, port, ContactTurn.exitAxis]
      cases observed.turn.entryAxis <;> rfl
    have coordinate : (piece.port false).axis.other.read (exit.point last) = last := by
      rw [← axis]
      exact point_pivot exit last
    let span := axisSpan exit.axis cell.sample.box
    have lower : span.lower < last :=
      placed.1
    have upper : last < span.upper :=
      placed.2
    have extent : piece.clockExtent = orientedRange piece.forwardClock span := by
      change orientedRange piece.forwardClock (axisSpan (piece.port false).axis.other cell.sample.box) = _
      rw [← axis]
    rw [turnEntryClock_eq_lower observed, coordinate]
    change piece.clockExtent.lower < orientedValue piece.forwardClock (last)
    rw [extent]
    cases piece.forwardClock
    · exact Arithmetic.neg_lt_neg_direct upper
    · exact lower

/-- The actual exit tag lies strictly beyond the actual entry tag in the original signed clock.

A sweep spans the two distinct original transverse faces. A turn keeps the
whole exit bracket strictly inside its original side, so its midpoint is also
strictly beyond the entry face. The argument uses the original root bracket
and does not require its root to be rational.
-/
public theorem portChord_forward (piece : ContactPiece cell depth) (placed : (piece.port true).Placed) :
    orientedValue piece.forwardClock ((piece.port false).axis.other.read (piece.port false).tag) <
      orientedValue piece.forwardClock ((piece.port false).axis.other.read (piece.port true).tag) :=
  piece.portChord_forwardAt _ _ (midpoint_strict _ placed)

/-- The nonzero signed direction along the original outgoing port's transverse axis. -/
@[expose] public def outgoingClock (piece : ContactPiece cell depth) : Bool :=
  let exit := piece.port true
  match exit.axis with
  | .x => exit.rising
  | .y => !exit.rising

/-- The original outgoing tangent heads toward the same lower or upper face as the checked exit. -/
public theorem outgoingClock_eq_upper (piece : ContactPiece cell depth) :
    piece.outgoingClock = (piece.port true).upper := by
  cases piece with
  | sweep pivot arc =>
    unfold outgoingClock port ContactArc.directedSide FiberSweep.increasingClock
    cases pivot <;> rfl
  | turn observed =>
    unfold outgoingClock port ContactTurn.exitAxis ContactTurn.entryAxis ContactTurn.minimumEntryAxis
    cases mode : observed.turn.keptCorner <;> cases horizontal : observed.turn.horizontal.rising <;>
      cases vertical : observed.turn.vertical.rising <;>
      simp only [-eq_self, Axis.other, ContactTurn.sideUpper, TurnDirection.cornerUpper, mode, horizontal, vertical,
        ite_eq_left (rfl : true = true), ite_eq_left (rfl : false = false),
        ite_eq_right (by decide +kernel : ¬ (false : Bool) = true),
        ite_eq_right (by decide +kernel : ¬ (true : Bool) = false)] <;> rfl

/-- The same actual wall chord advances through its original outgoing clock.

The source and target parameters lie strictly within their original
faces. Either original transverse direction remains unchanged.
-/
public theorem portChord_outgoingAt (piece : ContactPiece cell depth) (entry exit : Rational)
    (firstPlaced : (axisSpan (piece.port false).axis cell.sample.box).lower < entry ∧
      entry < (axisSpan (piece.port false).axis cell.sample.box).upper)
    (lastPlaced : (axisSpan (piece.port true).axis cell.sample.box).lower < exit ∧
      exit < (axisSpan (piece.port true).axis cell.sample.box).upper) :
    orientedValue piece.outgoingClock ((piece.port true).axis.other.read ((piece.port false).point entry)) <
      orientedValue piece.outgoingClock ((piece.port true).axis.other.read ((piece.port true).point exit)) := by
  cases piece with
  | sweep pivot arc =>
    let piece : ContactPiece cell depth := .sweep pivot arc
    have orientation : piece.outgoingClock = piece.forwardClock := by cases pivot <;> rfl
    have axes : (piece.port true).axis = (piece.port false).axis := rfl
    change orientedValue piece.outgoingClock ((piece.port true).axis.other.read ((piece.port false).point entry)) <
      orientedValue piece.outgoingClock ((piece.port true).axis.other.read ((piece.port true).point exit))
    rw [orientation, axes]
    exact piece.portChord_forwardAt entry exit lastPlaced
  | turn observed =>
    let piece : ContactPiece cell depth := .turn observed
    let first := piece.port false
    let last := piece.port true
    change orientedValue piece.outgoingClock (last.axis.other.read (first.point entry)) <
      orientedValue piece.outgoingClock (last.axis.other.read (last.point exit))
    have axis : last.axis.other = first.axis := by
      have next := congrArg Axis.other (turn_exit_face observed).1
      exact next.trans (by cases first.axis <;> rfl)
    have readStart : last.axis.other.read (first.point entry) = entry :=
      (congrArg (fun pivot => pivot.read (first.point entry)) axis).trans (point_pivot first entry)
    let span := axisSpan first.axis cell.sample.box
    have lower : span.lower < entry :=
      firstPlaced.1
    have upper : entry < span.upper :=
      firstPlaced.2
    rw [readStart, point_transverse, outgoingClock_eq_upper]
    have clock : last.clock = (if last.upper then span.upper else span.lower) := by
      unfold ContactPort.clock faceCoordinate
      rw [axis]
    rw [clock]
    cases last.upper
    · exact Arithmetic.neg_lt_neg_direct lower
    · exact upper

/-- The original spatial chord also advances in the signed transverse coordinate of its outgoing port.

The adjacent-face case uses the whole retained entry bracket, and a sweep
uses its exact opposite-face interval. The two actual endpoints and their
derivative orientation remain the same original arc.
-/
public theorem portChord_outgoing (piece : ContactPiece cell depth) (placed : ContactWord.Placed ⟨cell, piece⟩) :
    orientedValue piece.outgoingClock ((piece.port true).axis.other.read (piece.port false).tag) <
      orientedValue piece.outgoingClock ((piece.port true).axis.other.read (piece.port true).tag) :=
  piece.portChord_outgoingAt _ _ (midpoint_strict _ placed.1) (midpoint_strict _ placed.2)

/-- The same original signed wall keeps the same signed transverse axis when entering the next original arc. -/
public theorem seamClock_eq_of_direction {other : ClipCell model source} {later : Nat} (first : ContactPiece cell depth)
    (last : ContactPiece other later) (axes : (first.port true).axis = (last.port false).axis)
    (sign : (first.port true).rising = (last.port false).rising) :
    first.outgoingClock = last.forwardClock ∧ (first.port true).axis.other = (last.port false).axis.other := by
  have orientation : first.outgoingClock = last.forwardClock := by
    unfold outgoingClock forwardClock
    dsimp only
    rw [axes, sign]
    rfl
  exact ⟨orientation, congrArg Axis.other axes⟩

/-- An actual matching port key keeps the same signed transverse axis when entering the next original arc. -/
public theorem seamClock_eq {other : ClipCell model source} {later : Nat} (first : ContactPiece cell depth)
    (last : ContactPiece other later) (same : (first.port true).key = (last.port false).key) :
    first.outgoingClock = last.forwardClock ∧ (first.port true).axis.other = (last.port false).axis.other := by
  have selected := (first.port true).direction_eq_of_key_eq (last.port false) same
  exact first.seamClock_eq_of_direction last selected.1 selected.2

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece
