module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordSchedule
-- The fixed occurrence fold uses the existing finite comparison on those same indices.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameSchedule
import Purelib.Data.Fin.Check
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The complete original contact schedule's finite angular-to-chord comparison -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} {cycle : Cycle seen} {clocks : Clocks cycle}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (schedules : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot)
variable (grid chordClock : Quadrature)

/-- Every original ordered arc keeps all its central and terminal chord checks. -/
public abbrev FrameChordAttempts :=
  DependentVector (fun index : Fin cycle.word.length => (schedules index).ChordAttempts height grid chordClock)

variable {schedules grid chordClock} (actual : FrameChordAttempts schedules grid chordClock)

/-- Every original cell of every original arc has a paid comparison. -/
public abbrev FrameChordReady := ∀ index, ContactArcSchedule.ChordReady (actual.get index)

/-- The signed full-turn chord readings follow the same original arc order. -/
@[expose] public def framedChordReading (ready : FrameChordReady actual) : Rational :=
  sumFin fun index => ContactArcSchedule.chordReading (actual.get index) (ready index)

/-- Pay precisely the same retained central and terminal chord observations. -/
public def framedChordFee (ready : FrameChordReady actual) : Rational :=
  sumFin fun index => ContactArcSchedule.chordFee (actual.get index) (ready index)

/-- The whole original framed angular observation pays the complete genuine affine chord schedule. -/
public theorem framedChordReading_sub_le (ready : FrameChordReady actual) :
    Fraction.abs (framedChordReading actual ready - scheduleFramedAngular schedules grid) ≤
      framedChordFee actual ready := by
  unfold framedChordReading scheduleFramedAngular framedChordFee
  exact sum_gap_le _ _ _ (fun index => ContactArcSchedule.chordReading_sub_le (actual.get index) (ready index))

/-- The same whole chord schedule pays the native angular observation with the original calibration fee.

Each original cell contributes once to its own chord fee. The separate
dyadic metric calibration term uses the same ordered central and terminal
samples and the same selected period parameter.
-/
public theorem framedChordReading_sub_original_le (ready : FrameChordReady actual) :
    Fraction.abs (framedChordReading actual ready - scheduleAngular grid cycle clocks schedules) ≤
      framedChordFee actual ready + (1 / 2 : Rational) ^ grid.depth * scheduleFrameErrorCoefficient schedules grid := by
  let chord := framedChordReading actual ready
  let framed := scheduleFramedAngular schedules grid
  let native := scheduleAngular grid cycle clocks schedules
  change Fraction.abs (chord - native) ≤ _
  rw [show chord - native = (chord - framed) + (framed - native) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct (framedChordReading_sub_le actual ready)
    (scheduleFramedAngular_sub_le schedules grid))

set_option genInjectivity false in
/-- A whole-loop finite outcome preserves every original attempt, including every unresolved cell. -/
public inductive FrameChordOutcome (schedules : ClockSchedules cycle clocks clockDepth rootDepth
    terminalDepth terminalRoot) (grid chordClock : Quadrature)
  | unresolved (attempts : FrameChordAttempts schedules grid chordClock)
      (original : ∀ index, attempts.get index = (schedules index).readChords height grid chordClock)
      (arc : Fin cycle.word.length) (failed : ¬ ContactArcSchedule.ChordReady (attempts.get arc))
  | ready (attempts : FrameChordAttempts schedules grid chordClock)
      (original : ∀ index, attempts.get index = (schedules index).readChords height grid chordClock)
      (checked : FrameChordReady attempts)

/-- Compare all original angular cells to their actual affine chords under the supplied chord clock.

Every bounded attempt is made once and retained. A failure identifies an
original arc and leaves both of its literal phase banks available for the
specific unresolved tube or displacement check. A ready result adopts
each same paid observation and applies the whole original occurrence fold.
-/
public def readFrameChords (schedules : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot)
    (grid chordClock : Quadrature) : FrameChordOutcome schedules grid chordClock :=
  let observe (index : Fin cycle.word.length) := (schedules index).readChords height grid chordClock
  let attempts : FrameChordAttempts schedules grid chordClock := DependentVector.ofFn observe
  match @Check.check _ (fun index => ContactArcSchedule.ChordReady (attempts.get index))
      (fun index => ContactArcSchedule.chordReadyDecidable (attempts.get index)) with
  | .invalid arc failed => .unresolved attempts (DependentVector.ofFn_get observe) arc failed
  | .valid checked => .ready attempts (DependentVector.ofFn_get observe) checked

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
