module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftCycle
-- Reuse the original indexed lifted sum on exactly the same cached word bank.
public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Curve.Scan
public import Purelib.Topology.Chain.PathBoundary
-- The row export reads the original structurally indexed word and exact endpoint direction owner.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftWord
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentFrameGridCycle
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Analytic rows on the same exact signed affine contact word -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison (RaySquare)
open Purelib.Geometry.Rational.Plane.Turn.Differential
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- One directed original affine chord retains its two physical tags and both exact raw and calibrated scans. -/
public abbrev ContactChordRow (level height : Sparse Rational 2) (grid : Quadrature) :=
  (ends : Canonical × Canonical) × ContactChordSquare level height grid ends.1 ends.2

namespace ContactChordRow

variable {level height : Sparse Rational 2} {grid : Quadrature} (row : ContactChordRow level height grid)

/-- The genuine constant-one original affine curve between the calibrated endpoint rays. -/
public def curve : RationalCurve :=
  chordCurve (contactFrameJet level height grid row.1.1).1 (contactFrameJet level height grid row.1.2).1

/-- Prepare the original unit parameter of the same affine curve. -/
public def prepared : Prepared (curve row) 0 1 := Prepared.ofCurve (curve row) 0 1

/-- The analytic representation adopts the original ray clearance and the same complete signed geometry. -/
public def scan : Comparison (prepared row).edge 1 :=
  chordCurveScan (prepared row) row.2.imaginary row.2.pivot row.2.cPos row.2.dPos

/-- Both analytic endpoint directions and the complete lifted turn retain the original geometric scan. -/
public theorem scan_readback :
    (scan row).traversal.initial.direction = (RaySquare.framed row.2).traversal.initial.direction ∧
    (scan row).traversal.terminal.direction = (RaySquare.framed row.2).traversal.terminal.direction ∧
    (scan row).traversal.turn = (RaySquare.framed row.2).traversal.turn :=
  chordCurveScan_readback (prepared row) (RaySquare.framed row.2) row.2.imaginary row.2.pivot
    row.2.cPos row.2.dPos

/-- The same two actual calibrated rays supply the original unit curve denominator certificate. -/
public theorem defined (time : Rational) : (curve row).denominatorAt time ≠ 0 :=
  chordCurve_defined _ _ time

/-- The analytic row keeps the exact original affine chord reading on every supplied clock. -/
public theorem taggedReading_eq (clock : Quadrature) :
    chordReading (contactFrameJet level height grid row.1.1).1 (contactFrameJet level height grid row.1.2).1 clock =
      Purelib.Integration.Partition.Interval.taggedReading clock.cells
        (fun time => ((prepared row).turningCoefficient 1 time).re) :=
  chordReading_eq_curve (contactFrameJet level height grid row.1.1).1
    (contactFrameJet level height grid row.1.2).1 (prepared row) clock

/-- The original analytic initial ray is precisely the calibrated direction of its retained first physical tag. -/
private theorem startDirection : (scan row).traversal.initial.direction =
    frameRawDirection (contactFrameJet level height grid row.1.1).1 := by
  let a := (contactFrameJet level height grid row.1.1).1
  let b := (contactFrameJet level height grid row.1.2).1
  let saved := RaySquare.framed row.2
  have clock := saved.start_eq.trans (Comparison.raySegment_unit a b).1
  have original := frameRawDirection_sample saved.traversal.initial
  have actual := (congrArg (value (Comparison.raySegment a b) 1) clock).trans (Comparison.raySegment_start_value a b)
  exact (scan_readback row).1.trans (original.symm.trans (congrArg frameRawDirection actual))

/-- The original analytic final ray is precisely the calibrated direction of its retained last physical tag. -/
private theorem finishDirection : (scan row).traversal.terminal.direction =
    frameRawDirection (contactFrameJet level height grid row.1.2).1 := by
  let a := (contactFrameJet level height grid row.1.1).1
  let b := (contactFrameJet level height grid row.1.2).1
  let saved := RaySquare.framed row.2
  have clock := saved.stop_eq.trans (Comparison.raySegment_unit a b).2
  have original := frameRawDirection_sample saved.traversal.terminal
  have actual := (congrArg (value (Comparison.raySegment a b) 1) clock).trans (Comparison.raySegment_finish_value a b)
  exact (scan_readback row).2.1.trans (original.symm.trans (congrArg frameRawDirection actual))

/-- A closed row word on actual physical tags closes at the same calibrated direction. -/
public theorem directionCycle {rows : List (ContactChordRow level height grid)} {anchor : Canonical}
    (path : PathEndpoints (fun item => item.1.1) (fun item => item.1.2) rows anchor anchor) :
    ∃ direction : Direction (1 : Rational),
      PathEndpoints (fun item => (scan item).traversal.initial.direction)
        (fun item => (scan item).traversal.terminal.direction) rows direction direction :=
  ⟨_, framePath_mapVertices (fun point => frameRawDirection (contactFrameJet level height grid point).1) path
    startDirection finishDirection⟩

/-- Read the complete signed cut count of the same original affine scans. -/
public def signedWinding (rows : List (ContactChordRow level height grid)) : Int :=
  ((rows.map fun item => (scan item).traversal.crossings)).foldl Int.add 0

/-- The calibrated affine chord uses the positive unit quadratic parameter. -/
public theorem unitPositive : (0 : Rational) < 1 := by decide +kernel

/-- On a closed directed row list, the full lifted turn is precisely its signed cut count. -/
public theorem turn_eq_winding {rows : List (ContactChordRow level height grid)} {anchor : Direction 1}
    (path : PathEndpoints (fun item => (scan item).traversal.initial.direction)
      (fun item => (scan item).traversal.terminal.direction) rows anchor anchor) :
    Lifted.sum unitPositive (fun item => (scan item).traversal.turn) rows =
      Lifted.integerTurns unitPositive (signedWinding rows) := by
  have reading := Comparison.sum_initial_compose_turn scan unitPositive rows path
  exact Lifted.compose_left_cancel _ _ _ reading

end ContactChordRow

namespace ContactChordWord

variable {level height : Sparse Rational 2} {grid : Quadrature} {last : Canonical}

/-- Read the same original chronological chord occurrences as a finite list of tagged analytic rows. -/
@[expose] public def rows : {first : Canonical} → {inside : List Canonical} →
    ContactChordWord level height grid last first inside → List (ContactChordRow level height grid)
  | first, [], actual => [⟨⟨first, last⟩, actual⟩]
  | first, next :: _, ⟨actual, later⟩ => ⟨⟨first, next⟩, actual⟩ :: rows later

variable {first : Canonical} {inside : List Canonical}

/-- Exact original endpoint incidence holds for the entire analytic chord list before any projection to directions. -/
public theorem rows_path (actual : ContactChordWord level height grid last first inside) :
    PathEndpoints (fun row : ContactChordRow level height grid => row.1.1) (fun row => row.1.2)
      (rows actual) first last := by
  induction inside generalizing first with
  | nil => exact .cons (.nil _)
  | cons _ _ retained => exact .cons (retained actual.2)

attribute [local irreducible] contactFrameJet in
/-- The compact chronological analytic row list computes the same exact signed lifted turn. -/
public theorem rows_turn (actual : ContactChordWord level height grid last first inside) :
    Lifted.sum (by decide +kernel) (fun row => (ContactChordRow.scan row).traversal.turn) (rows actual) =
      framedTurn actual := by
  induction inside generalizing first with
  | nil =>
    let row : ContactChordRow level height grid := ⟨⟨first, last⟩, actual⟩
    exact (Lifted.sum_singleton (by decide +kernel : (0 : Rational) < 1)
      (fun item : ContactChordRow level height grid => (ContactChordRow.scan item).traversal.turn) row).trans
      (ContactChordRow.scan_readback row).2.2
  | cons middle _ retained =>
    let row : ContactChordRow level height grid := ⟨⟨first, middle⟩, actual.1⟩
    exact congrArg₂ Lifted.compose (ContactChordRow.scan_readback row).2.2 (retained actual.2)

end ContactChordWord

namespace ContactLoop

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} {cycle : Cycle seen} {clocks : Clocks cycle}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable {schedules : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot}
variable {grid : Quadrature} (words : FramedWords schedules grid)

/-- The complete analytic chord list retains every original directed arc's same observations in cycle order. -/
@[expose] public def framedRows : List (ContactChordRow (ambientTrimPolynomial height normal ambient) height grid) :=
  (List.ofFn fun index : Fin cycle.word.length => index).flatMap
    (fun index => ContactChordWord.rows (words.get index))

/-- Expanding actual original paths into their retained subpaths preserves the same endpoint incidence. -/
private theorem expandPath {Item Row : Type} {first last : Item → Canonical} {origin finish : Canonical}
    {rows : List Item} (path : PathEndpoints first last rows origin finish)
    (fiber : Item → List Row) (start stop : Row → Canonical)
    (inside : ∀ item, PathEndpoints start stop (fiber item) (first item) (last item)) :
    PathEndpoints start stop (rows.flatMap fiber) origin finish := by
  induction path with
  | nil anchor => exact .nil _
  | @cons head tail finish middle retained => exact (inside head).append retained

/-- The exported analytic chord rows close at their actual original calibrated port directions. -/
public theorem framedRows_closed : ∃ anchor,
    PathEndpoints (fun row => (ContactChordRow.scan row).traversal.initial.direction)
      (fun row => (ContactChordRow.scan row).traversal.terminal.direction) (framedRows words) anchor anchor := by
  obtain ⟨anchor, keyPath⟩ := seen.closedWord_path cycle.closed
  obtain ⟨tag, tagPath⟩ := ContactWord.tagCycle keyPath
  have actual := expandPath tagPath.indexed (fun index => ContactChordWord.rows (words.get index))
    (fun row => row.1.1) (fun row => row.1.2) (fun index => ContactChordWord.rows_path (words.get index))
  let direction := fun point => frameRawDirection (contactFrameJet (ambientTrimPolynomial height normal ambient)
    height grid point).1
  exact ⟨direction tag, framePath_mapVertices direction actual ContactChordRow.startDirection
    ContactChordRow.finishDirection⟩

/-- The exported actual unit scans have the exact signed winding of the original contact cycle. -/
public theorem framedRows_turn :
    Lifted.sum (by decide +kernel) (fun row => (ContactChordRow.scan row).traversal.turn) (framedRows words) =
      Lifted.integerTurns (by decide +kernel) cycle.tangentWinding := by
  let read := fun row : ContactChordRow (ambientTrimPolynomial height normal ambient) height grid =>
    (ContactChordRow.scan row).traversal.turn
  let positive : (0 : Rational) < 1 := by decide +kernel
  let indices := List.ofFn (fun index : Fin cycle.word.length => index)
  let fiber := fun index : Fin cycle.word.length => ContactChordWord.rows (words.get index)
  change Lifted.sum positive read (indices.flatMap fiber) = _
  rw [Lifted.sum_flatMap]
  exact (Lifted.sum_congr positive indices _ _ (fun index _ => ContactChordWord.rows_turn (words.get index))).trans
    (framedWordTurn_eq_winding schedules grid words)

end ContactLoop

end Purelib.Geometry.Surfaces.Implicit.Graph
