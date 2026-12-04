module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordCell
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameSchedule
-- Retain the original weighted sum and use its existing finite error fold.
-- The same dyadic window owner gives the exact next and final clock equations.
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Partition.Interval.Dyadic.Refinement
import Purelib.Integration.Partition.Interval.Chain
import Purelib.Tactic.Ring

/-! # The calibrated chord bank on every original central and terminal schedule cell -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Interval (Bounds)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

namespace FrameDyadic

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}
variable {span : Bounds} {depth rootDepth : Nat}
variable (samples : ContactDyadicSamples piece span depth rootDepth)
variable (endpoint : Σ resolution : Nat, ContactFiberSample piece span.upper resolution)

/-- The original indexed cell and its closed time bounds have the same starting clock. -/
public theorem startClock (span : Bounds) (depth : Nat) (index : Fin (2 ^ depth)) :
    (ClockCell.dyadicCell span depth index).start = (ClockCell.dyadicPart span depth index).lower :=
  congrArg ClockCell.start (ClockCell.dyadicCell_eq_part span depth index)

/-- Proof-only clock transport preserves the exact bracket midpoint tag. -/
public theorem tagCast {first last : Rational} (same : first = last)
    (sample : ContactFiberSample piece first rootDepth) :
    (show ContactFiberSample piece last rootDepth from same ▸ sample).midpointTag = sample.midpointTag := by
  cases same
  rfl

/-- An original cell adopts its exact scheduled left tag and its actual successive right tag.

The final right endpoint is part of the supplied schedule, potentially
with an independent root depth. Only proof transport changes any index.
-/
@[expose] public def cellAt (index : Fin (2 ^ depth)) :
    ContactFrameCell piece (ClockCell.dyadicPart span depth index) :=
  let first := samples index
  let last : Σ resolution, ContactFiberSample piece (ClockCell.dyadicPart span depth index).upper resolution :=
    if next : index.val + 1 < 2 ^ depth then
      let following : Fin (2 ^ depth) := ⟨index.val + 1, next⟩
      let same := (ContactPiece.Clock.nextLower span depth index next).trans (startClock span depth following).symm
      ⟨rootDepth, same.symm ▸ samples following⟩
    else
      let same := ContactPiece.Clock.finalUpper span depth index next
      ⟨endpoint.1, same.symm ▸ endpoint.2⟩
  ⟨rootDepth, last.1, startClock span depth index ▸ first, last.2⟩

attribute [local irreducible] contactClockFramedAngular in
/-- The calibrated sample keeps the same original weighted schedule tag. -/
private theorem cellAt_angular (height : Sparse Rational 2) (grid : Quadrature) (index : Fin (2 ^ depth)) :
    (cellAt samples endpoint index).angular height grid =
      (ClockCell.dyadicCell span depth index).signedLength *
        contactClockFramedAngular piece height grid (samples index).midpointTag := by
  unfold ContactFrameCell.angular
  change (ClockCell.dyadicPart span depth index).width *
    contactClockFramedAngular piece height grid
      ((startClock span depth index : _) ▸ samples index : ContactFiberSample piece
        (ClockCell.dyadicPart span depth index).lower rootDepth).midpointTag = _
  rw [tagCast, ClockCell.dyadicCell_signedLength]

/-- The original indexed cell attempts preserve the exact same left and right samples. -/
public abbrev Attempts (height : Sparse Rational 2) (grid chordClock : Quadrature) :=
  DependentVector (fun index : Fin (2 ^ depth) => (cellAt samples endpoint index).Check height grid chordClock)

/-- Try all original cells without adding distinct midpoints to the schedule. -/
public def read (height : Sparse Rational 2) (grid chordClock : Quadrature) (clock : piece.Clock)
    (within : span.Refines (clock.fullSpan piece)) : Attempts samples endpoint height grid chordClock :=
  DependentVector.ofFn fun index =>
    let part := ClockCell.dyadicPart_refines span depth index
    (cellAt samples endpoint index).read height grid chordClock clock
      ⟨within.1.trans part.1, part.2.trans within.2⟩

variable {samples endpoint} {height : Sparse Rational 2} {grid chordClock : Quadrature}
variable (actual : Attempts samples endpoint height grid chordClock)

/-- Every original cell has a checked local observation. -/
public abbrev Ready := ∀ index, (actual.get index).ready?.isSome = true

/-- Read the original cached chord values in their exact dyadic index order. -/
@[expose] public def chord (ready : Ready actual) : Rational :=
  sumFin fun index => ((actual.get index).ready?.get (ready index)).chord

/-- Read the same cached local allowances on exactly those original cells. -/
public def fee (ready : Ready actual) : Rational :=
  sumFin fun index => ((actual.get index).ready?.get (ready index)).fee

/-- The entire retained dyadic span pays the sum of its own checked local allowances. -/
private theorem paid (ready : Ready actual) :
    Fraction.abs (chord actual ready - framedDyadic height grid span depth rootDepth samples) ≤ fee actual ready := by
  unfold chord framedDyadic fee
  apply sum_gap_le
  intro index
  rw [← cellAt_angular samples endpoint height grid index]
  exact ((actual.get index).ready?.get (ready index)).paid

end FrameDyadic

namespace ContactArcSchedule

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)

open Purelib.Data.Fin (Check)

/-- The terminal schedule's first actual tag uses the original central finish clock. -/
public theorem terminalFirstClock (index : Fin (2 ^ terminalDepth)) (initial : index.val = 0) :
    (ClockCell.dyadicCell saved.terminal.span terminalDepth index).start = (clock.span piece).upper := by
  have bound : 0 < (ClockCell.dyadic saved.terminal.span terminalDepth).length := by
    rw [ClockCell.dyadic_count]
    exact Nat.pow_pos (by decide)
  rcases index with ⟨position, valid⟩
  change position = 0 at initial
  subst position
  rw [ClockCell.dyadicCell_get]
  change ((ClockCell.dyadic saved.terminal.span terminalDepth)[0]'bound).start = _
  exact ((ClockCell.dyadic_chain saved.terminal.span terminalDepth).first_start bound).trans saved.terminal.start

/-- The central final endpoint is the same first terminal sample, including its original root depth. -/
@[expose] public def centralChordEnd :
    Σ resolution : Nat, ContactFiberSample piece (clock.span piece).upper resolution :=
  let first : Fin (2 ^ terminalDepth) := ⟨0, Nat.pow_pos (by decide)⟩
  ⟨terminalRoot, saved.terminalFirstClock first rfl ▸ saved.terminal.samples first⟩

/-- The final terminal endpoint retains the schedule's already checked original right root. -/
@[expose] public def terminalChordEnd :
    Σ resolution : Nat, ContactFiberSample piece saved.terminal.span.upper resolution :=
  ⟨terminalRoot, saved.terminal.finish⟩

variable (height : Sparse Rational 2) (grid chordClock : Quadrature)

/-- Each original central and terminal cell retains its own actual bounded chord attempt. -/
public abbrev ChordAttempts :=
  FrameDyadic.Attempts saved.central saved.centralChordEnd height grid chordClock ×
    FrameDyadic.Attempts saved.terminal.samples saved.terminalChordEnd height grid chordClock

/-- Build both bound banks from the actual original central and terminal schedules. -/
public def readChords : saved.ChordAttempts height grid chordClock :=
  ⟨FrameDyadic.read saved.central saved.centralChordEnd height grid chordClock clock
      ⟨le_rfl, piece.exitClock.valid⟩,
    FrameDyadic.read saved.terminal.samples saved.terminalChordEnd height grid chordClock clock
      ⟨clock.ordered.trans saved.terminal.within.1, saved.terminal.within.2⟩⟩

variable {saved height grid chordClock} (readings : saved.ChordAttempts height grid chordClock)

/-- Both finite original spans have every local chord comparison. -/
public abbrev ChordReady := FrameDyadic.Ready readings.1 ∧ FrameDyadic.Ready readings.2

/-- Decide readiness on the stored original cell attempts without requesting new observations. -/
public def chordReadyDecidable : Decidable (ChordReady readings) :=
  match Check.check (fun index : Fin (2 ^ clockDepth) => (readings.1.get index).ready?.isSome = true) with
  | .invalid index failed => .isFalse (fun ready => failed (ready.1 index))
  | .valid central =>
    match Check.check (fun index : Fin (2 ^ terminalDepth) => (readings.2.get index).ready?.isSome = true) with
    | .invalid index failed => .isFalse (fun ready => failed (ready.2 index))
    | .valid terminal => .isTrue ⟨central, terminal⟩

/-- The actual framed affine chord reading includes the same two original clock spans. -/
@[expose] public def chordReading (ready : ChordReady readings) : Rational :=
  FrameDyadic.chord readings.1 ready.1 + FrameDyadic.chord readings.2 ready.2

/-- The central and terminal frame chord allowances retain the same exact occurrence count. -/
public def chordFee (ready : ChordReady readings) : Rational :=
  FrameDyadic.fee readings.1 ready.1 + FrameDyadic.fee readings.2 ready.2

/-- Both original spans contribute to the paid angular-to-chord comparison for the same arc. -/
public theorem chordReading_sub_le (ready : ChordReady readings) :
    Fraction.abs (chordReading readings ready - saved.framedAngular height grid) ≤ chordFee readings ready := by
  let centralChord := FrameDyadic.chord readings.1 ready.1
  let terminalChord := FrameDyadic.chord readings.2 ready.2
  let centralAngle := framedDyadic height grid (clock.span piece) clockDepth rootDepth saved.central
  let terminalAngle := framedDyadic height grid saved.terminal.span terminalDepth terminalRoot saved.terminal.samples
  change Fraction.abs (centralChord + terminalChord - (centralAngle + terminalAngle)) ≤ _
  rw [show centralChord + terminalChord - (centralAngle + terminalAngle) =
    (centralChord - centralAngle) + (terminalChord - terminalAngle) by ring1]
  exact (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (FrameDyadic.paid readings.1 ready.1) (FrameDyadic.paid readings.2 ready.2))

end ContactArcSchedule

end Purelib.Geometry.Surfaces.Implicit.Graph
