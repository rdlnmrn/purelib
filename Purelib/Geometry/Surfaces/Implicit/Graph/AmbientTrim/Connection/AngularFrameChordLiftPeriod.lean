module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftRows
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordCycle
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Period
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftRowsClock
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed period clock for the actual completed original affine contact word -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords (WordInputs)

namespace ContactChordRow

variable {level height : Sparse Rational 2} {grid : Quadrature}
variable (rows : List (ContactChordRow level height grid))

/-- Read the genuine same affine chord kernels on the shared original unit clock. -/
@[expose] public def taggedReading (clock : Quadrature) : Rational :=
  (rows.map fun row => ContactChordRow.readChord row clock).sum

/-- Compare two actual unit-clock readings by the sum of the original affine chord moduli.

Each retained occurrence contributes its own short-chord rate. In
particular, subdividing the central or terminal word does not multiply
an unchanged port chord's rate by the number of new occurrences.
-/
public def clockSlopeSum : {slope : Rational // 0 ≤ slope ∧ ∀ first last : Quadrature,
    Fraction.abs (taggedReading rows first - taggedReading rows last) ≤
      slope * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)} :=
  WordInputs.clockSlopeSum rows ContactChordRow.readChord ContactChordRow.clockSlope

variable (winding : Int)
variable (closed : ∃ anchor,
  PathEndpoints (fun row => (scan row).traversal.initial.direction)
    (fun row => (scan row).traversal.terminal.direction) rows anchor anchor)
variable (turn_eq : Lifted.sum unitPositive (fun row => (scan row).traversal.turn) rows =
  Lifted.integerTurns unitPositive winding)

/-- The exact framed affine reading has a constructive period and chord tag cutoff.

Every nonempty original word uses its actual first directed occurrence
as the constructive anchor. A zero-length word has no tags and zero
integer lifted winding by the same bounded signed-word theorem.
-/
public def periodClockCutoff (radius : Rational) (positive : 0 < radius) :
    {depth : Nat × Nat // ∀ (reference clock : Quadrature), depth.1 ≤ reference.depth → depth.2 ≤ clock.depth →
      Fraction.abs (taggedReading rows clock - (winding : Rational) * (4 * reference.read 1))
        ≤ radius} :=
  WordInputs.periodClockCutoff rows ContactChordRow.readChord ContactChordRow.prepared ContactChordRow.scan
    ContactChordRow.defined ContactChordRow.readChord_eq (clockSlopeSum rows) winding closed turn_eq
    radius positive

/-- The actual affine chord kernels are normalized by the same full-turn scale as the original contact readings. -/
@[expose] public def normalizedReading (clock : Quadrature) : Rational :=
  (grid.read 1 / grid.fullTurnDenominator) * taggedReading rows clock

/-- A paid common period and chord clock bounds the cyclic affine reading in original full-turn units. -/
public def normalizedCutoff (radius : Rational) (positive : 0 < radius) :
    {depth : Nat × Nat // ∀ (clock : Quadrature), depth.1 ≤ grid.depth → depth.2 ≤ clock.depth →
      Fraction.abs (normalizedReading rows clock - (winding : Rational)) ≤ radius} :=
  WordInputs.normalizedCutoff rows ContactChordRow.readChord ContactChordRow.prepared ContactChordRow.scan
    ContactChordRow.defined ContactChordRow.readChord_eq (clockSlopeSum rows) winding closed turn_eq
    grid radius positive

end ContactChordRow

namespace ContactLoop

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} {cycle : Cycle seen} {clocks : Clocks cycle}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable {schedules : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot}
variable {grid : Quadrature} (words : FramedWords schedules grid)

/-- Read the original affine chord kernels for the same literal-key contact cycle. -/
public def framedRowsTaggedReading (clock : Quadrature) : Rational :=
  ContactChordRow.taggedReading (framedRows words) clock

/-- The exact literal-key cycle uses the original ordered sum of chord clock moduli. -/
public def framedRowsClockSlope : {slope : Rational // 0 ≤ slope ∧ ∀ first last : Quadrature,
    Fraction.abs (framedRowsTaggedReading words first - framedRowsTaggedReading words last) ≤
      slope * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)} :=
  ContactChordRow.clockSlopeSum (framedRows words)

/-- A paid bound for the literal-key cycle's unnormalized complete directed affine row word. -/
public def framedRowsPeriodClockCutoff (radius : Rational) (positive : 0 < radius) :
    {depth : Nat × Nat // ∀ (reference clock : Quadrature), depth.1 ≤ reference.depth → depth.2 ≤ clock.depth →
      Fraction.abs (framedRowsTaggedReading words clock - (cycle.tangentWinding : Rational) * (4 * reference.read 1))
        ≤ radius} :=
  ContactChordRow.periodClockCutoff (framedRows words) cycle.tangentWinding
    (framedRows_closed words) (framedRows_turn words) radius positive

/-- The literal-key cycle uses the actual normalization of its original frame grid. -/
@[expose] public def framedRowsReading (clock : Quadrature) : Rational :=
  ContactChordRow.normalizedReading (framedRows words) clock

/-- Bound the same independently chosen clocks in normalized complete turns for the literal-key cycle. -/
public def framedRowsNormalizedCutoff (radius : Rational) (positive : 0 < radius) :
    {depth : Nat × Nat // ∀ (clock : Quadrature), depth.1 ≤ grid.depth → depth.2 ≤ clock.depth →
      Fraction.abs (framedRowsReading words clock - (cycle.tangentWinding : Rational)) ≤ radius} :=
  ContactChordRow.normalizedCutoff (framedRows words) cycle.tangentWinding
    (framedRows_closed words) (framedRows_turn words) radius positive

/-- Pay the actual native angular reading with its original affine bank and checked signed whole-word period.

The measured difference between the completed port-to-port word and the
central and terminal schedule remains explicit. It can be bounded or
paid on the same original inputs and independent chord clock.
-/
public def scheduleAngularWindingCutoff {chordClock : Quadrature}
    (actual : FrameChordAttempts schedules grid chordClock) (ready : FrameChordReady actual)
    (radius : Rational) (positive : 0 < radius) :
    {depth : Nat × Nat // depth.1 ≤ grid.depth → depth.2 ≤ chordClock.depth →
      Fraction.abs (scheduleAngular grid cycle clocks schedules - (cycle.tangentWinding : Rational)) ≤
        framedChordFee actual ready + (1 / 2 : Rational) ^ grid.depth * scheduleFrameErrorCoefficient schedules grid +
          Fraction.abs (framedChordReading actual ready - framedRowsReading words chordClock) + radius} := by
  let cutoff := framedRowsNormalizedCutoff words radius positive
  refine ⟨cutoff.val, ?_⟩
  intro enoughPeriod enoughClock
  let native := scheduleAngular grid cycle clocks schedules
  let chord := framedChordReading actual ready
  let closedReading := framedRowsReading words chordClock
  let turn : Rational := cycle.tangentWinding
  have nativePaid := (Bounds.Abs.abs_sub_comm_direct native chord).trans_le
    (framedChordReading_sub_original_le actual ready)
  have closedPaid := cutoff.property chordClock enoughPeriod enoughClock
  change Fraction.abs (native - turn) ≤ _
  rw [show native - turn = ((native - chord) + (chord - closedReading)) + (closedReading - turn) by ring1]
  apply (Bounds.Abs.abs_add_le_direct _ _).trans
  exact Arithmetic.add_le_add_direct
    ((Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct nativePaid le_rfl)) closedPaid

end ContactLoop

end Purelib.Geometry.Surfaces.Implicit.Graph
