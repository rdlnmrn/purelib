module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Arc
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Discover
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Signed geodesic readings of the discovered original ambient contact cycle -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (add add_contains constant hull hull_contains_left hull_contains_right)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

set_option genInjectivity false in
/-- One actual checked root-clock schedule of an original arc. -/
public inductive ContactArcReading (height : Sparse Rational 2) (grid : Quadrature)
    {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}
    (piece : ContactPiece cell depth) (clockDepth rootDepth : Nat)
  | badOrder (failed : ¬ piece.entryClock ≤ piece.exitClock.lower)
  | badExtent (failed : ¬ (piece.clockExtent.lower ≤ piece.entryClock ∧
      piece.exitClock.upper ≤ piece.clockExtent.upper))
  | fibers (clock : piece.Clock) (rows : List (ContactFiberRow piece rootDepth))
      (sameRows : rows = contactFiberRows piece clock clockDepth rootDepth)
      (reading : Option Rational) (sameReading : reading = contactFiberReading piece height grid rows)

/-- Retain the original finite fiber partition and the actual signed fold, including unresolved rows. -/
public def readContactArc (height : Sparse Rational 2) (grid : Quadrature)
    {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}
    (piece : ContactPiece cell depth) (clockDepth rootDepth : Nat) :
    ContactArcReading height grid piece clockDepth rootDepth :=
  match piece.checkClock with
  | .orderUnresolved failed => .badOrder failed
  | .extentUnresolved failed => .badExtent failed
  | .admitted clock =>
    let rows := contactFiberRows piece clock clockDepth rootDepth
    .fibers clock rows rfl (contactFiberReading piece height grid rows) rfl

namespace ContactArcReading

variable {height : Sparse Rational 2} {grid : Quadrature} {level : Sparse Rational 2} {source}
variable {cell : ClipCell level source} {depth : Nat} {piece : ContactPiece cell depth} {clockDepth rootDepth : Nat}

/-- The actual completed signed arc value and its original central and terminal enclosure. -/
public def result : ContactArcReading height grid piece clockDepth rootDepth → Option (Rational × Bounds)
  | .fibers clock _ _ (some value) _ => some (value, contactArcTurningEnclosure piece height grid clock)
  | _ => none

/-- Count all original fiber attempts retained at the requested finite resolution. -/
public def sampleCount : ContactArcReading height grid piece clockDepth rootDepth → Nat
  | .fibers _ rows _ _ _ => rows.length
  | _ => 0

/-- The successful central fold lies in the original directed arc enclosure, using a zero-width terminal reading. -/
private theorem zeroTail (clock : piece.Clock) (value : Rational)
    (observed : contactFiberReading piece height grid
      (contactFiberRows piece clock clockDepth rootDepth) = some value) :
    (contactArcTurningEnclosure piece height grid clock).Contains value := by
  let terminal := piece.exitClock
  let tail : Bounds := ⟨terminal.lower, terminal.lower, le_rfl⟩
  let tag := ContactPiece.Clock.point piece piece.entryClock (ContactPiece.Clock.pivotSpan piece).lower
  have original : cell.sample.box.Contains tag :=
    ContactPiece.Clock.point_inside piece clock ⟨le_rfl, clock.ordered.trans terminal.valid⟩
      ⟨le_rfl, (ContactPiece.Clock.pivotSpan piece).valid⟩
  have bound := contactFiberReading_paid piece height grid clock clockDepth rootDepth 0 value observed
    tail ⟨le_rfl, terminal.valid⟩ (fun _ => tag) (fun _ _ => original)
  have noTail : ClockCell.taggedReading (ClockCell.dyadic tail 0)
      (fun _ => contactClockTurning height piece grid tag) = 0 := by
    change (terminal.lower - terminal.lower) * contactClockTurning height piece grid tag + 0 = 0
    ring1
  rw [noTail, show value + 0 = value by ring1] at bound
  exact bound

/-- An arc's exact retained result certifies its own enclosure. -/
public theorem result_contains (observed : ContactArcReading height grid piece clockDepth rootDepth)
    {value : Rational} {enclosure : Bounds} (actual : observed.result = some (value, enclosure)) :
    enclosure.Contains value := by
  cases observed with
  | badOrder _ => cases actual
  | badExtent _ => cases actual
  | fibers clock rows sameRows reading sameReading =>
    cases reading with
    | none => cases actual
    | some original =>
      have admitted : contactFiberReading piece height grid (contactFiberRows piece clock clockDepth rootDepth) =
          some original := by
        rw [← sameRows, ← sameReading]
      have paid := zeroTail clock original admitted
      have same := Option.some.inj actual
      cases same
      exact paid

end ContactArcReading

namespace ContactLoop

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)} {bank : PieceBank clip depth}
variable {seed : Fin bank.rows.length} {table : List bank.Endpoints}

set_option genInjectivity false in
/-- The original directed cycle selected by the same retained clip discovery. -/
public structure Cycle (seen : bank.Discovery seed table) where
  /-- The original ordered contact occurrence indices. -/
  order : List (Fin bank.rows.length)
  /-- The actual admitted directed contact arcs in that order. -/
  word : ContactWord (ambientTrimPolynomial height normal ambient) source depth
  /-- The original discovery returned this closed path and same indexed arcs. -/
  closed : seen.closedWord? = some (order, word)

/-- Project the original closed word while retaining its proof-bearing discovery. -/
public def ofDiscovery (seen : bank.Discovery seed table) : Option (Cycle seen) :=
  match observed : seen.closedWord? with
  | none => none
  | some (order, word) => some ⟨order, word, observed⟩

variable {seen : bank.Discovery seed table} (geometry : Cycle seen) (grid : Quadrature)

set_option genInjectivity false in
/-- Carry the actual signed result of one original arc at the selected loop resolution. -/
public structure Row (clockDepth rootDepth : Nat) where
  /-- The original ambient-trim clip cell carrying this contact arc. -/
  cell : ClipCell (ambientTrimPolynomial height normal ambient) source
  /-- The actual directed contact piece on that cell. -/
  piece : ContactPiece cell depth
  /-- The retained root-clock schedule and reading on that contact piece. -/
  reading : ContactArcReading height grid piece clockDepth rootDepth

set_option genInjectivity false in
/-- The original loop's ordered arc attempts, with both numerical resolutions explicitly retained. -/
public structure Reading (clockDepth rootDepth : Nat) where
  /-- Every original arc has a position, including a failed clock or bracket attempt. -/
  rows : List (Row (height := height) (normal := normal) (ambient := ambient)
    (source := source) (depth := depth) grid clockDepth rootDepth)
  /-- The ordered attempts come from the actual discovered word. -/
  rows_eq : rows = geometry.word.map (fun arc => ⟨arc.1, arc.2, readContactArc height grid arc.2 clockDepth rootDepth⟩)

/-- Read each original directed arc in the same loop order under one period grid. -/
public def read (clockDepth rootDepth : Nat) : Reading geometry grid clockDepth rootDepth :=
  ⟨geometry.word.map (fun arc => ⟨arc.1, arc.2, readContactArc height grid arc.2 clockDepth rootDepth⟩), rfl⟩

namespace Reading

variable {geometry grid} {clockDepth rootDepth : Nat} (saved : Reading geometry grid clockDepth rootDepth)

/-- Sum original arc contributions in the same directed word and add all their signed enclosures. -/
private def sumRows : List (Row (height := height) (normal := normal) (ambient := ambient)
    (source := source) (depth := depth) grid clockDepth rootDepth) → Option (Rational × Bounds)
  | [] => some (0, constant 0)
  | row :: tail => do
    let first ← row.reading.result
    let last ← sumRows tail
    pure (first.1 + last.1, add first.2 last.2)

/-- Every original completed row pays its own contribution in the original signed sum. -/
private theorem sumRows_contains : ∀ (rows : List (Row (height := height) (normal := normal) (ambient := ambient)
    (source := source) (depth := depth) grid clockDepth rootDepth)) (value : Rational)
    (enclosure : Bounds), sumRows rows = some (value, enclosure) → enclosure.Contains value
  | [], value, enclosure, actual => by
    have same := Option.some.inj actual
    cases same
    exact ⟨le_rfl, le_rfl⟩
  | row :: tail, value, enclosure, actual => by
    dsimp only [sumRows] at actual
    cases first : row.reading.result with
    | none => rw [first] at actual; cases actual
    | some pair =>
      rw [first] at actual
      cases last : sumRows tail with
      | none => rw [last] at actual; cases actual
      | some rest =>
        rw [last] at actual
        have same := Option.some.inj actual
        have paid := add_contains _ _ (row.reading.result_contains first) (sumRows_contains tail _ _ last)
        cases same
        exact paid

/-- The actual signed loop value and the sum of the original directed arc enclosures. -/
public def result : Option (Rational × Bounds) := sumRows saved.rows

/-- A successfully retained loop value belongs to the sum of its original certified enclosures. -/
public theorem result_contains {value : Rational} {enclosure : Bounds}
    (actual : saved.result = some (value, enclosure)) : enclosure.Contains value :=
  sumRows_contains saved.rows value enclosure actual

/-- Count the retained numerical root attempts in the original ordered loop. -/
public def sampleCount : Nat := (saved.rows.map fun row => row.reading.sampleCount).sum

/-- The exact discrepancy of two completed finite schedules is bounded in their common rational envelope. -/
public theorem sub_le {lastClock lastRoot : Nat} (last : Reading geometry grid lastClock lastRoot)
    {firstValue lastValue : Rational} {firstRange lastRange : Bounds}
    (firstResult : saved.result = some (firstValue, firstRange))
    (lastResult : last.result = some (lastValue, lastRange)) :
    Fraction.abs (firstValue - lastValue) ≤ (hull firstRange lastRange).width :=
  Bounds.abs_sub_le_width (hull_contains_left firstRange lastRange (saved.result_contains firstResult))
    (hull_contains_right firstRange lastRange (last.result_contains lastResult))

end Reading

end ContactLoop

end Purelib.Geometry.Surfaces.Implicit.Graph
