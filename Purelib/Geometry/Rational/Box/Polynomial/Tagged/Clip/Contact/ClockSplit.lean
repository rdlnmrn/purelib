module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Box
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.ClockSupport
-- Both original sweep port bodies specify the literal opposite faces of the original leaf.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Clock
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform
import Purelib.Tactic.Ring

/-! # One genuine area mesh on the original central, exit and far contact windows -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (piece : ContactPiece cell depth)

/-- Split an interval at one actual retained coordinate. -/
private abbrev beforeCut (span : Bounds) (cut : Rational) (inside : span.Contains cut) : Bounds :=
  ⟨span.lower, cut, inside.1⟩

/-- Retain the other side of the same actual retained coordinate. -/
private abbrev afterCut (span : Bounds) (cut : Rational) (inside : span.Contains cut) : Bounds :=
  ⟨cut, span.upper, inside.2⟩

/-- Read one original physical rectangle from its transverse and pivot axes. -/
private abbrev rectangle (axis : Axis) (forward : Bool) (span pivot : Bounds) : Box :=
  let across := orientedRange forward span
  match axis with
  | .x => ⟨pivot.lower, pivot.upper, across.lower, across.upper, pivot.valid, across.valid⟩
  | .y => ⟨across.lower, across.upper, pivot.lower, pivot.upper, across.valid, pivot.valid⟩

/-- A signed transverse cut combines the two existing meshes in physical order. -/
private def transverseCut (axis : Axis) (forward : Bool) (span pivot : Bounds)
    (cut : Rational) (inside : span.Contains cut)
    (first : Mesh (rectangle axis forward (beforeCut span cut inside) pivot))
    (last : Mesh (rectangle axis forward (afterCut span cut inside) pivot)) :
    Mesh (rectangle axis forward span pivot) := by
  cases axis <;> cases forward
  · exact .horizontal (-cut) ⟨Arithmetic.neg_le_neg_direct inside.2, Arithmetic.neg_le_neg_direct inside.1⟩ last first
  · exact .horizontal cut inside first last
  · exact .vertical (-cut) ⟨Arithmetic.neg_le_neg_direct inside.2, Arithmetic.neg_le_neg_direct inside.1⟩ last first
  · exact .vertical cut inside first last

/-- Refolding at a physical cut adds the exact two displayed readings in original signed order. -/
private theorem transverseCut_reading (axis : Axis) (forward : Bool) (span pivot : Bounds)
    (cut : Rational) (inside : span.Contains cut)
    (first : Mesh (rectangle axis forward (beforeCut span cut inside) pivot))
    (last : Mesh (rectangle axis forward (afterCut span cut inside) pivot)) (density : Canonical → Rational) :
    (transverseCut axis forward span pivot cut inside first last).reading density =
      first.reading density + last.reading density := by
  cases axis <;> cases forward
  · exact Fraction.Field.add_comm _ _
  · rfl
  · exact Fraction.Field.add_comm _ _
  · rfl

/-- A full signed contact chart rectangle is exactly the original Cartesian area leaf. -/
public theorem tubeBox_clockExtent_eq :
    tubeBox piece piece.clockExtent (pivotSpan piece) = cell.sample.box := by
  unfold tubeBox ContactPiece.clockExtent pivotSpan
  cases axis : (piece.port false).axis <;> cases forward : piece.forwardClock
  · exact Box.ext rfl rfl (neg_neg _) (neg_neg _)
  · rfl
  · exact Box.ext (neg_neg _) (neg_neg _) rfl rfl
  · rfl

/-- The signed clock of an admitted original arc starts on its actual first physical leaf face. -/
public theorem entryClock_eq_lower : piece.entryClock = piece.clockExtent.lower := by
  cases piece with
  | turn observed => exact turnEntryClock_eq_lower observed
  | sweep axis arc =>
    unfold ContactPiece.entryClock ContactPiece.clockExtent
    cases axis <;> cases rising : arc.sweep.rising <;>
      simp only [-eq_self, ContactPiece.forwardClock, ContactPiece.port, ContactPort.clock,
        ContactArc.directedSide, FiberSweep.increasingClock, rising,
        ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> rfl

/-- The opposite-face sweep has a stationary exit bracket on the original last clock face. -/
public theorem sweepExit_eq_upper (axis : Axis) (arc : ContactArc cell axis depth) :
    let piece := ContactPiece.sweep axis arc
    piece.exitClock = ⟨piece.clockExtent.upper, piece.clockExtent.upper, le_rfl⟩ := by
  let piece := ContactPiece.sweep axis arc
  have same : axisIndex (piece.port false).axis = axisIndex (piece.port true).axis := rfl
  change piece.exitClock = _
  unfold ContactPiece.exitClock
  dsimp only
  rw [ite_eq_left same]
  unfold ContactPiece.clockExtent
  cases axis <;> cases rising : arc.sweep.rising <;>
    simp only [-eq_self, piece, ContactPiece.forwardClock, ContactPiece.port, ContactPort.clock,
      ContactArc.directedSide, FiberSweep.increasingClock, rising,
      ite_eq_left (rfl : (true : Bool) = true)] <;> rfl

/-- The original full clock tail after the upper end of the exit bracket. -/
@[expose] public def afterExit (clock : piece.Clock) : Bounds :=
  ⟨piece.exitClock.upper, piece.clockExtent.upper, clock.within.2⟩

/-- The original upper exit is an actual cut of the same whole signed clock. -/
private theorem upper_inside (clock : piece.Clock) : piece.clockExtent.Contains piece.exitClock.upper :=
  ⟨clock.within.1.trans (clock.ordered.trans piece.exitClock.valid), clock.within.2⟩

/-- The original lower exit is an actual cut of the first part of that signed clock. -/
private theorem lower_inside (clock : piece.Clock) :
    (beforeCut piece.clockExtent piece.exitClock.upper (upper_inside piece clock)).Contains piece.exitClock.lower :=
  ⟨clock.within.1.trans clock.ordered, piece.exitClock.valid⟩

/-- Equal ordered endpoints identify the exact retained bounds, including proof fields. -/
private theorem bounds_eq {first last : Bounds}
    (lower : first.lower = last.lower) (upper : first.upper = last.upper) : first = last := by
  cases first
  cases last
  cases lower
  cases upper
  rfl

/-- The first physical interval has the original central endpoints when the entry is at the first leaf face. -/
private theorem prefix_eq_span (clock : piece.Clock) (entry : piece.entryClock = piece.clockExtent.lower) :
    beforeCut (beforeCut piece.clockExtent piece.exitClock.upper (upper_inside piece clock))
        piece.exitClock.lower (lower_inside piece clock) = clock.span piece := by
  exact @bounds_eq
    (beforeCut (beforeCut piece.clockExtent piece.exitClock.upper (upper_inside piece clock))
      piece.exitClock.lower (lower_inside piece clock)) (clock.span piece) entry.symm rfl

/-- The second original interval is exactly the retained uncertain exit bracket. -/
private theorem suffix_eq_exit (clock : piece.Clock) :
    afterCut (beforeCut piece.clockExtent piece.exitClock.upper (upper_inside piece clock))
        piece.exitClock.lower (lower_inside piece clock) = piece.exitClock := by
  exact @bounds_eq
    (afterCut (beforeCut piece.clockExtent piece.exitClock.upper (upper_inside piece clock))
      piece.exitClock.lower (lower_inside piece clock)) piece.exitClock rfl rfl

/-- Transport one mesh between identical original rectangles. -/
private def transportMesh {first last : Box} (same : first = last) (mesh : Mesh first) : Mesh last :=
  same ▸ mesh

/-- Transporting one mesh between identical rectangles retains its signed reading. -/
private theorem reading_transport {first last : Box} (same : first = last)
    (mesh : Mesh first) (density : Canonical → Rational) :
    (transportMesh same mesh).reading density = mesh.reading density := by
  cases same
  rfl

/-- Refine the exact original Cartesian area leaf on its central, exit and far-tail intervals.

The mesh keeps ordinary Cartesian lower tags on each subrectangle. Its
two cuts use the actual retained rational exit bracket, while the
central interval begins on the checked original first leaf face.
-/
public def exitAreaMesh (clock : piece.Clock) (centralDepth ribbonDepth tailDepth : Nat) : Mesh cell.sample.box :=
  let axis := (piece.port false).axis
  let forward := piece.forwardClock
  let pivot := pivotSpan piece
  let first := beforeCut piece.clockExtent piece.exitClock.upper (upper_inside piece clock)
  let central : Mesh (rectangle axis forward (clock.span piece) pivot) := uniform _ centralDepth
  let ribbon : Mesh (rectangle axis forward piece.exitClock pivot) := uniform _ ribbonDepth
  let tail : Mesh (rectangle axis forward (afterExit piece clock) pivot) := uniform _ tailDepth
  let joined := transverseCut axis forward first pivot piece.exitClock.lower (lower_inside piece clock)
    (transportMesh (congrArg (fun span => rectangle axis forward span pivot)
      (prefix_eq_span piece clock (entryClock_eq_lower piece)).symm) central)
    (transportMesh (congrArg (fun span => rectangle axis forward span pivot)
      (suffix_eq_exit piece clock).symm) ribbon)
  transportMesh (tubeBox_clockExtent_eq piece) (transverseCut axis forward piece.clockExtent pivot
    piece.exitClock.upper (upper_inside piece clock) joined tail)

/-- The three original Cartesian area readings are exactly a local retagging of the original leaf. -/
public theorem exitAreaMesh_reading (clock : piece.Clock) (centralDepth ribbonDepth tailDepth : Nat)
    (density : Canonical → Rational) :
    (exitAreaMesh piece clock centralDepth ribbonDepth tailDepth).reading density =
      ((uniform (tubeBox piece (clock.span piece) (pivotSpan piece)) centralDepth).reading density +
        (uniform (tubeBox piece piece.exitClock (pivotSpan piece)) ribbonDepth).reading density) +
      (uniform (tubeBox piece (afterExit piece clock) (pivotSpan piece)) tailDepth).reading density := by
  unfold exitAreaMesh
  dsimp only
  refine (reading_transport (tubeBox_clockExtent_eq piece) _ density).trans ?_
  refine (transverseCut_reading _ _ _ _ _ _ _ _ density).trans ?_
  refine congrArg (· + _) ((transverseCut_reading _ _ _ _ _ _ _ _ density).trans ?_)
  exact congrArg₂ (· + ·) (reading_transport _ _ density) (reading_transport _ _ density)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
