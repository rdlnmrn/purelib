module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureTerminal
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Word
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # One original signed reader for opposite and adjacent implicit trim arcs -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Boundary (ReadingRequest SolveDirection TurningTerms)

variable {equation trim : Sparse Rational 3}

/-- Use the original entering wall in the positive chart orientation to choose the adjacent arc clock. -/
private def adjacentClock {box : Box} {normal : Fin 3} {patch : Patch equation box normal}
    {slopes : Boundary.Slopes patch trim} {observed : Boundary.Observation slopes}
    (walls : Boundary.Adjacent observed) : Bool :=
  let ascending := Differential.boundaryForward false slopes.first
  if walls.first.upper then ascending else !ascending

/-- Choose the physical clock of the original retained arc in the positive chart orientation.

Opposite walls fix the original clock directly. In the adjacent case
the clock starts on the normalized entering wall. The original face
incidence itself still uses the orientation of the ambient equation.
-/
public def readingClock (arc : ChartArc equation trim) : Bool :=
  match arc.source with
  | .opposite (crossing := crossing) _ => (crossing.faceSlice false).boundaryClock
  | .adjacent (saved := walls) _ => adjacentClock walls

/-- The opposite reader's cyclic axis is its same retained physical clock. -/
private theorem crossing_clock {box : Box} {normal axis : Fin 3} {patch : Patch equation box normal}
    {heights : Bool → Bounds} {tests : TrimCell.Tests patch trim axis heights}
    (crossing : TrimCell.Crossing tests) :
    clockAxis normal (crossing.faceSlice false).boundaryClock = crossing.clockAxis := by
  unfold Slice.boundaryClock
  change clockAxis normal (decide (axis ≠ (graphAxes normal).t)) = crossing.clockAxis
  unfold TrimCell.Crossing.clockAxis
  by_cases first : axis = (graphAxes normal).t
  · rw [ite_eq_left first, decide_eq_false (fun different => different first)]
    rfl
  · rw [ite_eq_right first, decide_eq_true first]
    rfl

/-- Read the original single solve sign used by the selected physical clock. -/
public def readingDirection (arc : ChartArc equation trim) : SolveDirection arc.patch trim arc.readingClock := by
  cases arc with
  | mk box normal patch source =>
    cases source with
    | @opposite axis heights tests crossing _ =>
      let slice := crossing.faceSlice false
      exact ⟨slice.ranges, slice.solvingAxis_eq.symm ▸ slice.orientation⟩
    | @adjacent slopes observed walls firstSpan lastSpan first last _ =>
      exact slopes.forClock (adjacentClock walls)

/-- The whole opposite clock or the certified central part of the original adjacent arc. -/
public def readingSpan (arc : ChartArc equation trim) : Bounds :=
  match arc.source with
  | .opposite (crossing := crossing) _ => arc.box.axis crossing.clockAxis
  | .adjacent (saved := walls) (first := first) (last := last) _ =>
    match adjacentClock walls with
    | false => walls.centralSpan false last
    | true => walls.centralSpan true first

/-- Every original quadrature clock lies in the same retained chart. -/
public theorem readingSpan_refines (arc : ChartArc equation trim) :
    arc.readingSpan.Refines (arc.box.axis (clockAxis arc.normal arc.readingClock)) := by
  cases arc with
  | mk box normal patch source =>
    cases source with
    | @opposite axis heights tests crossing _ =>
      dsimp only [readingSpan, readingClock]
      rw [crossing_clock]
      exact ⟨le_rfl, le_rfl⟩
    | @adjacent slopes observed walls firstSpan lastSpan first last _ =>
      dsimp only [readingSpan, readingClock]
      cases read : adjacentClock walls
      · exact walls.centralSpan_refines false last
      · exact walls.centralSpan_refines true first

/-- An adjacent clock retains the original unobserved terminal span at the selected wall. -/
public def terminalSpan (arc : ChartArc equation trim) : Option Bounds :=
  match arc.source with
  | .opposite _ => none
  | .adjacent (saved := walls) (firstSpan := first) (lastSpan := last) _ =>
    match adjacentClock walls with
    | false => some last
    | true => some first

/-- The signed weighted cells on the exact original chart and clock span. -/
public abbrev Reading (arc : ChartArc equation trim) (request : ReadingRequest arc.patch trim) :=
  Boundary.Reading arc.readingDirection request (arc.box.axis (solvingAxis arc.normal arc.readingClock))
    (ClockCell.dyadic arc.readingSpan request.clockDepth)

/-- Read the actual original arc at finite dyadic tags with its retained single solve sign.

A stopped reading retains the exact original typed sign or refinement
failure. The signed values use the positive chart direction, as do the
induced area and polygon terms.
-/
public def inspectReading (arc : ChartArc equation trim) (request : ReadingRequest arc.patch trim) :
    arc.Reading request :=
  Boundary.inspectReading arc.readingDirection request arc.readingSpan
    (arc.box.axis (solvingAxis arc.normal arc.readingClock)) arc.readingSpan_refines ⟨le_rfl, le_rfl⟩

/-- The two signed omitted-tail fees apply to the same retained original terminal span. -/
public def terminalAllowance (arc : ChartArc equation trim) (request : ReadingRequest arc.patch trim) :
    Rational × Rational :=
  match arc.terminalSpan with
  | none => (0, 0)
  | some span =>
    let rates := arc.readingDirection.prepareRates request
    (span.width * rates.geodesic, span.width * rates.connection)

/-- Both terminal allowances use nonnegative clock widths and magnitude ceilings. -/
public theorem terminalAllowance_nonneg (arc : ChartArc equation trim) (request : ReadingRequest arc.patch trim) :
    0 ≤ (arc.terminalAllowance request).1 ∧ 0 ≤ (arc.terminalAllowance request).2 := by
  unfold terminalAllowance
  cases arc.terminalSpan with
  | none => exact ⟨le_rfl, le_rfl⟩
  | some span =>
    let rate := arc.readingDirection.prepareRates request
    exact ⟨Arithmetic.mul_nonneg_direct span.width_nonneg rate.geodesic_nonneg,
      Arithmetic.mul_nonneg_direct span.width_nonneg rate.connection_nonneg⟩

/-- Charge any completed original reading within this arc's retained terminal span to its two fees. -/
public theorem terminalTotals_le (arc : ChartArc equation trim) (request : ReadingRequest arc.patch trim)
    {exit : Bounds} (selected : arc.terminalSpan = some exit) (span : Bounds) (inside : span.Refines exit)
    (reading : Boundary.Reading arc.readingDirection request
      (arc.box.axis (solvingAxis arc.normal arc.readingClock)) (ClockCell.dyadic span request.clockDepth))
    {total : TurningTerms} (success : reading.totals = some total) :
    Fraction.abs total.geodesic ≤ (arc.terminalAllowance request).1 ∧
      Fraction.abs total.connection ≤ (arc.terminalAllowance request).2 := by
  rw [terminalAllowance, selected]
  exact reading.totals_le_within span exit inside success

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc
