module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPath
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureConnection
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Connection chords over the exact retained finite trim clock paths -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading.AngularPath

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Sample (ConnectionChord)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3} {patch : Patch equation box normal}
variable {firstClock : Bool} {direction : SolveDirection patch trim firstClock} {request : ReadingRequest patch trim}
variable {solve : Bounds} {finish : Rational} {last : AngularNode direction request solve finish}
variable {grid : Quadrature}

/-- The slope cached at this exact original clock node. -/
public abbrev SlopeAt {time : Rational} (node : AngularNode direction request solve time) :=
  {value : Point Rational // value = node.sample.connectionSlope}

set_option genInjectivity false in
/-- One certified connection chord together with its matched starting and ending node slope caches. -/
public structure ConnectionStep {startTime finishTime : Rational}
    (node : AngularNode direction request solve startTime)
    (after : AngularNode direction request solve finishTime) where
  /-- Retained slope cache at the starting node. -/
  source : SlopeAt node
  /-- Retained slope cache at the ending node. -/
  target : SlopeAt after
  /-- Certified connection chord between the two adjacent node samples. -/
  chord : ConnectionChord node.sample after.sample
  /-- The chord starts at the retained starting slope cache. -/
  source_eq : chord.source = source.val
  /-- The chord ends at the retained ending slope cache. -/
  target_eq : chord.target = target.val

set_option genInjectivity false in
/-- The exact first-axis slope chords on the original finite clock path.

Successive chords share a single slope cache at their actual common
clock. Every original quadrature interval contributes one signed
chord and its separately retained retagging allowance.
-/
public inductive ConnectionPath :
    {cells : List ClockCell} → {reading : Reading direction request solve cells} →
    {first : AngularNode direction request solve (firstClockOf finish cells)} →
    (path : AngularPath last grid reading first) → SlopeAt first → (Rational × Rational) → Type where
  /-- The empty suffix retains the actual final node's original slope. -/
  | done (value : SlopeAt last) : ConnectionPath (.done : AngularPath last grid .done last) value (0, 0)
  /-- The next chord starts at the original current node and ends at the exact later starting slope. -/
  | next {cell : ClockCell} {tail : List ClockCell}
      {inside : (box.axis (clockAxis normal firstClock)).Contains cell.start}
      {sample : Sample direction request solve cell.start inside} {rest : Reading direction request solve tail}
      {node : AngularNode direction request solve cell.start} {same : node.sample = sample}
      {after : AngularNode direction request solve (firstClockOf finish tail)}
      {shared : firstClockOf finish tail = cell.finish}
      {compared : Sample.AngularChordOutcome node.sample after.sample grid}
      {later : AngularPath last grid rest after}
      (step : ConnectionStep node after)
      {tailTotals : Rational × Rational} (remaining : ConnectionPath later step.target tailTotals) :
      ConnectionPath (.next node same shared compared later) step.source
        (step.chord.chord + tailTotals.1, step.chord.allowance + tailTotals.2)

/-- Read each original node slope once and use the exact resulting value in both adjacent chords. -/
public def readConnectionPath :
    {cells : List ClockCell} → {reading : Reading direction request solve cells} →
    {first : AngularNode direction request solve (firstClockOf finish cells)} →
    (path : AngularPath last grid reading first) →
    (source : SlopeAt first) × (totals : Rational × Rational) × ConnectionPath path source totals
  | _, _, _, .done =>
    let source := last.sample.connectionSlope
    ⟨⟨source, rfl⟩, (0, 0), .done ⟨source, rfl⟩⟩
  | _, _, _, .next node _ _ _ later =>
    let remaining := readConnectionPath later
    let source := node.sample.connectionSlope
    let target := remaining.1
    let chord := node.sample.checkConnectionChord _ source rfl target.val target.property
    let totals := remaining.2.1
    ⟨⟨source, rfl⟩, (chord.chord + totals.1, chord.allowance + totals.2),
      .next ⟨⟨source, rfl⟩, target, chord, chord.source_eq, chord.target_eq.trans target.property.symm⟩
        remaining.2.2⟩

namespace ConnectionPath

/-- Every original connection tag differs from the corresponding slope chord within the retained total allowance. -/
public theorem gap_le {cells : List ClockCell} {reading : Reading direction request solve cells}
    {first : AngularNode direction request solve (firstClockOf finish cells)}
    {path : AngularPath last grid reading first} {source : SlopeAt first} {totals : Rational × Rational}
    (saved : ConnectionPath path source totals)
    {terms : TurningTerms} (observed : reading.totals = some terms) :
    Fraction.abs (terms.connection - totals.1) ≤ totals.2 := by
  induction saved generalizing terms with
  | done _ =>
    rw [Reading.totals_done] at observed
    cases Option.some.inj observed
    change Fraction.abs ((0 : Rational) - 0) ≤ 0
    decide +kernel
  | @next cell tail inside sample rest node same after shared compared later step tailTotals
      remaining ih =>
    rw [Reading.totals_next] at observed
    cases suffix : rest.totals with
    | none =>
      rw [suffix] at observed
      exact Bool.noConfusion (congrArg Option.isSome observed)
    | some suffixTerms =>
      rw [suffix] at observed
      have termRead : ClockCell.taggedReading [cell] (fun _ => sample.terms.connection) +
          suffixTerms.connection = terms.connection :=
        congrArg TurningTerms.connection (Option.some.inj observed)
      have weighted : ClockCell.taggedReading [cell] (fun _ => sample.terms.connection) =
          (cell.finish - cell.start) * sample.terms.connection := by
        change (cell.finish - cell.start) * sample.terms.connection + 0 = _
        ring1
      let firstChord := step.chord.chord
      let firstFee := step.chord.allowance
      let firstRate := node.sample.terms.connection
      have firstBound : Fraction.abs ((firstClockOf finish tail - cell.start) * firstRate - firstChord) ≤
          firstFee := step.chord.paid
      have firstRead : firstRate = sample.terms.connection :=
        congrArg (fun original => original.terms.connection) same
      rw [shared, firstRead] at firstBound
      have tailBound := ih suffix
      change Fraction.abs (terms.connection - (firstChord + tailTotals.1)) ≤ firstFee + tailTotals.2
      rw [← termRead, weighted]
      rw [show (cell.finish - cell.start) * sample.terms.connection + suffixTerms.connection -
          (firstChord + tailTotals.1) = ((cell.finish - cell.start) * sample.terms.connection - firstChord) +
            (suffixTerms.connection - tailTotals.1) by ring1]
      exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstBound tailBound)

end ConnectionPath
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Reading.AngularPath
