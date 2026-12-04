module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation

/-! # Oriented boundary admission and shared brackets on original clip contacts -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Surfaces.Implicit (StrictSign)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- The unsuccessful directional test retains the exact intervals and failed condition. -/
public inductive SweepFailure (model : Sparse Rational 2) (box : Box) (axis : Axis) where
  /-- The original interval cannot exclude a zero directional derivative. -/
  | derivative (ranges : FiberRanges model box axis) (possible : ranges.secants.Contains 0)
  /-- The directed pivot faces do not yet certify strict bracketing throughout the cell. -/
  | faces (ranges : FiberRanges model box axis) (rising : Bool)
      (regular : 0 < (orientedRange rising ranges.secants).lower)
      (unproved : ¬ ((orientedRange rising (ranges.faces false)).upper < 0 ∧
        0 < (orientedRange rising (ranges.faces true)).lower))

/-- Check full original pivot faces and interval-certified regularity in one direction. -/
public def inspectSweep (model : Sparse Rational 2) (box : Box) (axis : Axis) (proper : box.Proper) :
    SweepFailure model box axis ⊕ FiberSweep model box axis :=
  let ranges := FiberRanges.ofBox model box axis
  let faces (rising : Bool) (regular : 0 < (orientedRange rising ranges.secants).lower) :=
    if bracketed : (orientedRange rising (ranges.faces false)).upper < 0 ∧
        0 < (orientedRange rising (ranges.faces true)).lower then
      .inr ⟨proper, ranges, rising, regular, bracketed⟩
    else .inl (.faces ranges rising regular bracketed)
  match StrictSign.check ranges.secants with
  | .possible unclear => .inl (.derivative ranges unclear)
  | .signed (.positive observed) => faces true observed
  | .signed (.negative observed) => faces false ((show (0 : Rational) = -0 by decide +kernel).trans_lt
      (Arithmetic.neg_lt_neg_direct observed))

set_option genInjectivity false in
/-- The two original edge brackets of a certified contour portion in a retained leaf.

The selected normal axis fixes the genuine transverse clock and
orientation. Both brackets use the same original clip evaluator and
the specified finite depth, with the original leaf as their owner.
-/
public structure ContactArc {model : Sparse Rational 2} {source} (cell : ClipCell model source)
    (axis : Axis) (depth : Nat) where
  /-- The original leaf was classified as a potential contact. -/
  contact : cell.unresolved = true
  /-- The actual original directed fiber witness. -/
  sweep : FiberSweep model cell.sample.box axis
  /-- The retained crossing on the lower transverse side. -/
  lower : Bracket (fiberValue model axis sweep.rising (axisSpan axis.other cell.sample.box).lower) 0
  /-- The retained crossing on the upper transverse side. -/
  upper : Bracket (fiberValue model axis sweep.rising (axisSpan axis.other cell.sample.box).upper) 0
  /-- The lower crossing uses the original lower coordinate and actual bisection. -/
  lower_eq : lower = sweep.bracket _ ⟨le_rfl, (axisSpan axis.other cell.sample.box).valid⟩ depth
  /-- The upper crossing uses the original upper coordinate and actual bisection. -/
  upper_eq : upper = sweep.bracket _ ⟨(axisSpan axis.other cell.sample.box).valid, le_rfl⟩ depth

namespace ContactArc

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {axis : Axis} {depth : Nat}

/-- Read the original two endpoint brackets at the requested depth. -/
@[expose] public def ofSweep (cell : ClipCell model source) (contact : cell.unresolved = true)
    (sweep : FiberSweep model cell.sample.box axis) (depth : Nat) : ContactArc cell axis depth :=
  let clock := axisSpan axis.other cell.sample.box
  ⟨contact, sweep, sweep.bracket clock.lower ⟨le_rfl, clock.valid⟩ depth,
    sweep.bracket clock.upper ⟨clock.valid, le_rfl⟩ depth, rfl, rfl⟩

variable (saved : ContactArc cell axis depth)

/-- The original directed contour's entry and exit use the chosen clock orientation. -/
public def endpoints : Bounds × Bounds :=
  if saved.sweep.increasingClock then (saved.lower.interval, saved.upper.interval)
  else (saved.upper.interval, saved.lower.interval)

/-- Identical original fiber inputs compute the same exact parameter bracket. -/
public theorem interval_eq_of_inputs (model : Sparse Rational 2) (axis : Axis)
    (firstSign lastSign : Bool) (firstClock lastClock : Rational) (firstAxis lastAxis : Bounds)
    (sign : firstSign = lastSign) (clock : firstClock = lastClock) (axisEq : firstAxis = lastAxis)
    (firstBelow : fiberValue model axis firstSign firstClock firstAxis.lower ≤ 0)
    (firstAbove : 0 ≤ fiberValue model axis firstSign firstClock firstAxis.upper)
    (lastBelow : fiberValue model axis lastSign lastClock lastAxis.lower ≤ 0)
    (lastAbove : 0 ≤ fiberValue model axis lastSign lastClock lastAxis.upper) (depth : Nat) :
    (Bracket.latest ((Bracket.ofInterval _ 0 firstAxis firstBelow firstAbove).refine depth)).interval =
      (Bracket.latest ((Bracket.ofInterval _ 0 lastAxis lastBelow lastAbove).refine depth)).interval := by
  cases sign
  cases clock
  cases axisEq
  rfl

/-- Two admitted cells on the same full original edge certify the same derivative orientation. -/
public theorem shared_rising {other : ClipCell model source} {later : Nat} (next : ContactArc other axis later)
    (pivotEq : axisSpan axis cell.sample.box = axisSpan axis other.sample.box)
    (seam : (axisSpan axis.other cell.sample.box).upper = (axisSpan axis.other other.sample.box).lower) :
    saved.sweep.rising = next.sweep.rising := by
  let previousClock := axisSpan axis.other cell.sample.box
  let nextClock := axisSpan axis.other other.sample.box
  let previousPivot := axisSpan axis cell.sample.box
  let nextPivot := axisSpan axis other.sample.box
  let tag := fiberPoint axis previousClock.upper previousPivot.lower
  have located : cell.sample.box.Contains tag :=
    fiberPoint_mem ⟨previousClock.valid, le_rfl⟩ ⟨le_rfl, previousPivot.valid⟩
  have also : other.sample.box.Contains tag := by
    have sameClock : previousClock.upper = nextClock.lower := seam
    have samePivot : previousPivot.lower = nextPivot.lower := congrArg Bounds.lower pivotEq
    unfold tag
    rw [sameClock, samePivot]
    exact fiberPoint_mem ⟨le_rfl, nextClock.valid⟩ ⟨le_rfl, nextPivot.valid⟩
  have first := saved.sweep.orientedDerivative_pos located
  have last := next.sweep.orientedDerivative_pos also
  have opposite (value : Rational) (positive : 0 < value) (negative : 0 < -value) : False :=
    ((Arithmetic.neg_lt_neg_direct positive).trans_le
      ((show (0 : Rational) = -0 by decide +kernel).symm ▸ negative.le)).false
  cases firstSign : saved.sweep.rising <;> cases lastSign : next.sweep.rising
  · rfl
  · rw [firstSign] at first
    rw [lastSign] at last
    exact False.elim (opposite _ last first)
  · rw [firstSign] at first
    rw [lastSign] at last
    exact False.elim (opposite _ first last)
  · rfl

/-- Adjacent admitted cells retain the identical computed bracket on their full shared edge. -/
public theorem shared_interval {other : ClipCell model source} (next : ContactArc other axis depth)
    (samePivot : axisSpan axis cell.sample.box = axisSpan axis other.sample.box)
    (seam : (axisSpan axis.other cell.sample.box).upper = (axisSpan axis.other other.sample.box).lower) :
    saved.upper.interval = next.lower.interval := by
  rw [saved.upper_eq, next.lower_eq]
  unfold FiberSweep.bracket FiberSweep.initial
  exact interval_eq_of_inputs model axis _ _ _ _ _ _ (saved.shared_rising next samePivot seam) seam samePivot
    _ _ _ _ depth

/-- A neighboring cell can independently refine its bracket on the same original crossing edge. -/
public theorem shared_interval_refines {other : ClipCell model source} {later : Nat}
    (next : ContactArc other axis later) (finer : depth ≤ later)
    (samePivot : axisSpan axis cell.sample.box = axisSpan axis other.sample.box)
    (seam : (axisSpan axis.other cell.sample.box).upper = (axisSpan axis.other other.sample.box).lower) :
    next.lower.interval.Refines saved.upper.interval := by
  let comparable := ContactArc.ofSweep other next.contact next.sweep depth
  have equal := saved.shared_interval comparable samePivot seam
  rw [equal, comparable.lower_eq, next.lower_eq]
  exact (next.sweep.initial (axisSpan axis.other other.sample.box).lower
    ⟨le_rfl, (axisSpan axis.other other.sample.box).valid⟩).refine_latest_refines_between finer

end ContactArc

set_option genInjectivity false in
/-- A finite boundary check on one exact original clip observation occurrence. -/
public inductive ContactOutcome {model : Sparse Rational 2} {source} (cell : ClipCell model source) (depth : Nat) where
  /-- The original interval has strict sign and has no contact to admit. -/
  | resolved (evidence : cell.unresolved = false)
  /-- The original leaf has collapsed parameter width. -/
  | collapsed (contact : cell.unresolved = true) (evidence : ¬ cell.sample.box.Proper)
  /-- An original oriented portion with both original bracketed edge occurrences. -/
  | admitted (axis : Axis) (arc : ContactArc cell axis depth)
  /-- Neither direction yielded the required local transverse data at this attempt. -/
  | unresolved (contact : cell.unresolved = true)
      (horizontal : SweepFailure model cell.sample.box .x) (vertical : SweepFailure model cell.sample.box .y)

/-- Inspect the retained occurrence without recomputing its original clipping range. -/
public def ClipCell.inspectContact {model : Sparse Rational 2} {source} (cell : ClipCell model source) (depth : Nat) :
    ContactOutcome cell depth :=
  if contact : cell.unresolved = true then
    let box := cell.sample.box
    if proper : box.xLower < box.xUpper ∧ box.yLower < box.yUpper then
      match inspectSweep model box .x proper with
      | .inr sweep => .admitted .x (.ofSweep cell contact sweep depth)
      | .inl xFailure =>
        match inspectSweep model box .y proper with
        | .inr sweep => .admitted .y (.ofSweep cell contact sweep depth)
        | .inl yFailure => .unresolved contact xFailure yFailure
    else .collapsed contact proper
  else .resolved (match selected : cell.unresolved with
    | false => rfl
    | true => False.elim (contact selected))

/-- Return every original potential contact with its independent local boundary outcome. -/
public def ClipObservation.inspectContacts {root : Box} {mesh : Mesh root} {source} {model : Sparse Rational 2}
    {original : Observation mesh source} (saved : ClipObservation original model) (depth : Nat) :
    List (Σ cell : ClipCell model source, ContactOutcome cell depth) :=
  saved.unresolvedCells.map fun cell => ⟨cell, cell.inspectContact depth⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
