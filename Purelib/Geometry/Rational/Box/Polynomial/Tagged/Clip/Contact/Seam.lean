module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact
import Purelib.Data.Rat.Interval.Bisection.Bracket.Intersection
import Purelib.Tactic.Ring

/-! # A shared original contact across nested or overlapping parameter edges -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {axis : Axis}
variable {first last : ClipCell model source} {firstDepth lastDepth : Nat}

/-- The original transverse coordinate of the selected actual box side. -/
@[expose] public def sideClock (_arc : ContactArc first axis firstDepth) (upper : Bool) : Rational :=
  faceCoordinate axis.other first.sample.box upper

/-- Read the original bracket on the selected actual box side. -/
@[expose] public def sideBracket (arc : ContactArc first axis firstDepth) :
    (upper : Bool) → Bracket (fiberValue model axis arc.sweep.rising (arc.sideClock upper)) 0
  | false => arc.lower
  | true => arc.upper

/-- Select a geometric side by the actual direction of the admitted boundary. -/
@[expose] public def directedSide (arc : ContactArc first axis firstDepth) (exit : Bool) : Bool :=
  if exit then arc.sweep.increasingClock else !arc.sweep.increasingClock

/-- The side clock belongs to its own transverse interval. -/
public theorem sideClock_inside (arc : ContactArc first axis firstDepth) (upper : Bool) :
    (axisSpan axis.other first.sample.box).Contains (arc.sideClock upper) := by
  cases upper
  · exact ⟨le_rfl, (axisSpan axis.other first.sample.box).valid⟩
  · exact ⟨(axisSpan axis.other first.sample.box).valid, le_rfl⟩

/-- The actual chosen bracket lies in the original edge's pivot span. -/
public theorem sideBracket_refines (arc : ContactArc first axis firstDepth) (upper : Bool) :
    (arc.sideBracket upper).interval.Refines (axisSpan axis first.sample.box) := by
  cases upper
  · unfold sideBracket
    rw [arc.lower_eq]
    exact (arc.sweep.initial _ (arc.sideClock_inside false)).refine_latest_refines firstDepth
  · unfold sideBracket
    rw [arc.upper_eq]
    exact (arc.sweep.initial _ (arc.sideClock_inside true)).refine_latest_refines firstDepth

/-- The strict interior of the common side contains the entire original bracket when both endpoint tests pass. -/
@[expose] public def StrictlyInside (inside outer : Bounds) : Prop :=
  outer.lower < inside.lower ∧ inside.upper < outer.upper

/-- Decide strict endpoint placement using its two original scalar inequalities. -/
public instance (inside outer : Bounds) : Decidable (StrictlyInside inside outer) :=
  inferInstanceAs (Decidable (outer.lower < inside.lower ∧ inside.upper < outer.upper))

/-- Strict placement identifies a checked original closed-span refinement as well. -/
public theorem StrictlyInside.refines {inside outer : Bounds} (placed : StrictlyInside inside outer) :
    inside.Refines outer := ⟨placed.1.le, placed.2.le⟩

/-- A candidate common side is fixed by its clock, opposite box sides and strict endpoint placement.

Each independent finite bracket lies strictly inside both original side
spans. These checks include a coarse edge paired with an actual finer
subedge and exclude an unseparated encounter with a subedge corner.
-/
@[expose] public def Aligned (left : ContactArc first axis firstDepth) (firstUpper : Bool)
    (right : ContactArc last axis lastDepth) (lastUpper : Bool) : Prop :=
  let firstSpan := axisSpan axis first.sample.box
  let lastSpan := axisSpan axis last.sample.box
  let firstBracket := (left.sideBracket firstUpper).interval
  let lastBracket := (right.sideBracket lastUpper).interval
  left.sideClock firstUpper = right.sideClock lastUpper ∧ firstUpper ≠ lastUpper ∧
    StrictlyInside firstBracket firstSpan ∧ StrictlyInside firstBracket lastSpan ∧
    StrictlyInside lastBracket firstSpan ∧ StrictlyInside lastBracket lastSpan

/-- Check the exact common collinear side and both original bracket placements. -/
public instance (left : ContactArc first axis firstDepth) (firstUpper : Bool)
    (right : ContactArc last axis lastDepth) (lastUpper : Bool) :
    Decidable (Aligned left firstUpper right lastUpper) := by
  unfold Aligned
  infer_instance

namespace Aligned

variable {left : ContactArc first axis firstDepth} {right : ContactArc last axis lastDepth}
variable {firstUpper lastUpper : Bool} (shared : Aligned left firstUpper right lastUpper)
include shared

/-- The retained parameter is admitted in both side spans, so the actual derivative signs agree. -/
public theorem rising_eq : left.sweep.rising = right.sweep.rising := by
  let parameter := (left.sideBracket firstUpper).interval.lower
  let atLeft := fiberPoint axis (left.sideClock firstUpper) parameter
  let atRight := fiberPoint axis (right.sideClock lastUpper) parameter
  have leftPlaced := shared.2.2.1.refines
  have rightPlaced := shared.2.2.2.1.refines
  have insideLeft : (axisSpan axis first.sample.box).Contains parameter :=
    ⟨leftPlaced.1, (left.sideBracket firstUpper).interval.valid.trans leftPlaced.2⟩
  have insideRight : (axisSpan axis last.sample.box).Contains parameter :=
    ⟨rightPlaced.1, (left.sideBracket firstUpper).interval.valid.trans rightPlaced.2⟩
  have firstSign := left.sweep.orientedDerivative_pos (fiberPoint_mem (left.sideClock_inside firstUpper) insideLeft)
  have lastSign := right.sweep.orientedDerivative_pos (fiberPoint_mem (right.sideClock_inside lastUpper) insideRight)
  have same : atLeft = atRight := congrArg (fun clock => fiberPoint axis clock parameter) shared.1
  change 0 < orientedValue left.sweep.rising (clipDerivative model axis atLeft) at firstSign
  change 0 < orientedValue right.sweep.rising (clipDerivative model axis atRight) at lastSign
  rw [← same] at lastSign
  have different (value : Rational) (positive : 0 < value) (negative : 0 < -value) : False :=
    ((Arithmetic.neg_lt_neg_direct positive).trans_le
      ((show (0 : Rational) = -0 by decide +kernel).symm ▸ negative.le)).false
  cases h : left.sweep.rising <;> cases k : right.sweep.rising
  · rfl
  · rw [h] at firstSign
    rw [k] at lastSign
    exact False.elim (different _ lastSign firstSign)
  · rw [h] at firstSign
    rw [k] at lastSign
    exact False.elim (different _ firstSign lastSign)
  · rfl

/-- Matched brackets evaluate exactly the same original oriented fiber at the same parameter. -/
public theorem value_eq (parameter : Rational) :
    fiberValue model axis left.sweep.rising (left.sideClock firstUpper) parameter =
    fiberValue model axis right.sweep.rising (right.sideClock lastUpper) parameter :=
  congrArg₂ (fun rising clock => fiberValue model axis rising clock parameter) shared.rising_eq shared.1

/-- Each original bracket's earlier endpoint lies before the other original upper endpoint.

Both signed comparisons use strict monotonicity of the same original
fiber at the actual independently computed midpoint schedules.
-/
public theorem overlaps :
    (left.sideBracket firstUpper).interval.lower ≤ (right.sideBracket lastUpper).interval.upper ∧
    (right.sideBracket lastUpper).interval.lower ≤ (left.sideBracket firstUpper).interval.upper := by
  exact (left.sideBracket firstUpper).overlaps (right.sideBracket lastUpper)
    (axisSpan axis first.sample.box) shared.2.2.1.refines shared.2.2.2.2.1.refines shared.value_eq
    (left.sweep.strict_mono (left.sideClock_inside firstUpper))

/-- The common root bracket is the exact intersection of the two original observations.

Its endpoint values are taken from the source that already observed the
selected maximum lower or minimum upper endpoint.
-/
public def intersection :
    Bracket (fiberValue model axis left.sweep.rising (left.sideClock firstUpper)) 0 := by
  exact (left.sideBracket firstUpper).intersection (right.sideBracket lastUpper) shared.value_eq shared.overlaps

/-- The common bracket refines both actual original retained brackets. -/
public theorem intersection_refines :
    shared.intersection.interval.Refines (left.sideBracket firstUpper).interval ∧
      shared.intersection.interval.Refines (right.sideBracket lastUpper).interval := by
  exact (left.sideBracket firstUpper).intersection_refines (right.sideBracket lastUpper) shared.value_eq shared.overlaps

end Aligned

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc
