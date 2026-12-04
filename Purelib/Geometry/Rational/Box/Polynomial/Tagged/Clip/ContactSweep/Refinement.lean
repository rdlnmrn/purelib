module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Seam
-- Replay uses the same original bracket equality by evaluator, clock, and pivot span.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact
-- The outer readback compares the actual original directed sweep port.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation

/-! # Original directed sweep incidence under a transverse box cut -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {model : Sparse Rational 2} {source}
variable {cell lowCell highCell : ClipCell model source} {axis : Axis} {depth lowDepth highDepth : Nat}
variable (parent : ContactArc cell axis depth)
variable (low : ContactArc lowCell axis lowDepth) (high : ContactArc highCell axis highDepth)

/-- A transverse cut keeps the full original pivot and partitions the original transverse interval. -/
@[expose] public def Partitions : Prop :=
  axisSpan axis cell.sample.box = axisSpan axis lowCell.sample.box ∧
  axisSpan axis cell.sample.box = axisSpan axis highCell.sample.box ∧
  parent.sideClock false = low.sideClock false ∧
  low.sideClock true = high.sideClock false ∧ high.sideClock true = parent.sideClock true

/-- The two actual child boxes determine the original cut by five exact scalar comparisons. -/
public instance : Decidable (parent.Partitions low high) := by unfold Partitions; infer_instance

/-- Same original side and pivot span force the same orientation of the polynomial fiber. -/
private theorem rising_eq_of_side {nextCell : ClipCell model source} {nextDepth : Nat}
    (next : ContactArc nextCell axis nextDepth) (upper nextUpper : Bool)
    (span : axisSpan axis cell.sample.box = axisSpan axis nextCell.sample.box)
    (clock : parent.sideClock upper = next.sideClock nextUpper) : parent.sweep.rising = next.sweep.rising := by
  let pivot := (axisSpan axis cell.sample.box).lower
  let tag := fiberPoint axis (parent.sideClock upper) pivot
  have left := parent.sweep.orientedDerivative_pos (tag := tag)
    (fiberPoint_mem (parent.sideClock_inside upper) ⟨le_rfl, (axisSpan axis cell.sample.box).valid⟩)
  have right := next.sweep.orientedDerivative_pos
    (fiberPoint_mem (next.sideClock_inside nextUpper)
      (show (axisSpan axis nextCell.sample.box).Contains pivot from
        span ▸ ⟨le_rfl, (axisSpan axis cell.sample.box).valid⟩))
  have atNext : fiberPoint axis (next.sideClock nextUpper) pivot = tag :=
    congrArg (fun time => fiberPoint axis time pivot) clock.symm
  rw [atNext] at right
  have opposite (value : Rational) (positive : 0 < value) (negative : 0 < -value) : False :=
    ((Arithmetic.neg_lt_neg_direct positive).trans_le
      ((show (0 : Rational) = -0 by decide +kernel).symm ▸ negative.le)).false
  cases first : parent.sweep.rising <;> cases second : next.sweep.rising
  · rfl
  · rw [first] at left
    rw [second] at right
    exact False.elim (opposite _ right left)
  · rw [first] at left
    rw [second] at right
    exact False.elim (opposite _ left right)
  · rfl

/-- Both endpoint calculations use the same original bisection initial data at their shared depth. -/
private theorem replay_side_eq {nextCell : ClipCell model source} {nextDepth : Nat}
    (next : ContactArc nextCell axis nextDepth) (upper nextUpper : Bool)
    (span : axisSpan axis cell.sample.box = axisSpan axis nextCell.sample.box)
    (clock : parent.sideClock upper = next.sideClock nextUpper) :
    (parent.sideBracket upper).interval =
      ((ContactArc.ofSweep nextCell next.contact next.sweep depth).sideBracket nextUpper).interval := by
  let atDepth := ContactArc.ofSweep nextCell next.contact next.sweep depth
  have replay {rootCell : ClipCell model source} (arc : ContactArc rootCell axis depth) (face : Bool) :
      arc.sideBracket face = arc.sweep.bracket _ (arc.sideClock_inside face) depth := by
    cases face
    · exact arc.lower_eq
    · exact arc.upper_eq
  change (parent.sideBracket upper).interval = (atDepth.sideBracket nextUpper).interval
  rw [replay parent, replay atDepth]
  unfold FiberSweep.bracket FiberSweep.initial
  exact interval_eq_of_inputs model axis _ _ _ _ _ _
    (parent.rising_eq_of_side next upper nextUpper span clock) clock span _ _ _ _ depth

set_option genInjectivity false in
/-- Two actual child sweep arcs with a checked shared original root port. -/
public structure TransverseCut where
  /-- The actual child boxes cover the parent transverse clock with the same pivot. -/
  partitions : parent.Partitions low high
  /-- Independently retained child brackets lie strictly inside both copies of the actual cut edge. -/
  common : Aligned low true high false

set_option genInjectivity false in
/-- A transverse cut check retains the child inputs and any unresolved geometric comparison. -/
public inductive TransverseCutCheck
  | ready (cut : parent.TransverseCut low high)
  | partitionUnresolved (unproved : ¬ parent.Partitions low high)
  | seamUnresolved (partitions : parent.Partitions low high) (unproved : ¬ Aligned low true high false)

/-- Verify the actual child boxes and their independently observed original root intervals. -/
public def checkTransverseCut : parent.TransverseCutCheck low high :=
  if partitions : parent.Partitions low high then
    if shared : Aligned low true high false then .ready ⟨partitions, shared⟩
    else .seamUnresolved partitions shared
  else .partitionUnresolved partitions

namespace TransverseCut

variable {parent low high} (cut : parent.TransverseCut low high)

include cut in
/-- The lower child has the same original polynomial pivot orientation as the parent. -/
public theorem low_rising : low.sweep.rising = parent.sweep.rising :=
  (parent.rising_eq_of_side low false false cut.partitions.1 cut.partitions.2.2.1).symm

include cut in
/-- The upper child has the same original polynomial pivot orientation as the parent. -/
public theorem high_rising : high.sweep.rising = parent.sweep.rising :=
  (parent.rising_eq_of_side high true true cut.partitions.2.1 cut.partitions.2.2.2.2.symm).symm

include cut in
/-- Each actual child tangent traverses the original clock in the same direction as the parent. -/
public theorem direction :
    low.sweep.increasingClock = parent.sweep.increasingClock ∧
      high.sweep.increasingClock = parent.sweep.increasingClock := by
  have earlier := cut.low_rising
  have later := cut.high_rising
  cases axis
  · exact ⟨earlier, later⟩
  · exact ⟨congrArg Bool.not earlier, congrArg Bool.not later⟩

include cut in
/-- The two children replay the exact original outside brackets when read at the parent depth. -/
public theorem outer_replay :
    (parent.sideBracket false).interval =
        ((ContactArc.ofSweep lowCell low.contact low.sweep depth).sideBracket false).interval ∧
    (parent.sideBracket true).interval =
        ((ContactArc.ofSweep highCell high.contact high.sweep depth).sideBracket true).interval :=
  ⟨parent.replay_side_eq low false false cut.partitions.1 cut.partitions.2.2.1,
    parent.replay_side_eq high true true cut.partitions.2.1 cut.partitions.2.2.2.2.symm⟩

include cut in
/-- Every original parent fiber is covered by at least one of the two actual child clocks. -/
public theorem clock_cover (time : Rational) :
    (axisSpan axis.other cell.sample.box).Contains time ↔
      (axisSpan axis.other lowCell.sample.box).Contains time ∨
        (axisSpan axis.other highCell.sample.box).Contains time := by
  change (parent.sideClock false ≤ time ∧ time ≤ parent.sideClock true) ↔
    (low.sideClock false ≤ time ∧ time ≤ low.sideClock true) ∨
      (high.sideClock false ≤ time ∧ time ≤ high.sideClock true)
  rw [cut.partitions.2.2.1, cut.partitions.2.2.2.1, cut.partitions.2.2.2.2]
  constructor
  · intro inside
    by_cases lower : time ≤ high.sideClock false
    · exact .inl ⟨inside.1, lower⟩
    · exact .inr ⟨(Arithmetic.lt_of_not_ge_direct lower).le, inside.2⟩
  · intro inside
    cases inside with
    | inl first =>
      have after : high.sideClock false ≤ parent.sideClock true :=
        (axisSpan axis.other highCell.sample.box).valid.trans_eq cut.partitions.2.2.2.2
      exact ⟨first.1, first.2.trans after⟩
    | inr last =>
      have before : low.sideClock false ≤ high.sideClock false :=
        (axisSpan axis.other lowCell.sample.box).valid.trans_eq cut.partitions.2.2.2.1
      exact ⟨before.trans last.1, last.2⟩

include cut in
/-- Every original parent point on a covered fiber is present in its actual lower or upper child box. -/
public theorem fiber_cover {time pivot : Rational}
    (clock : (axisSpan axis.other cell.sample.box).Contains time)
    (inside : (axisSpan axis cell.sample.box).Contains pivot) :
    lowCell.sample.box.Contains (fiberPoint axis time pivot) ∨
      highCell.sample.box.Contains (fiberPoint axis time pivot) := by
  cases (cut.clock_cover time).mp clock with
  | inl first => exact .inl (fiberPoint_mem first (cut.partitions.1 ▸ inside))
  | inr last => exact .inr (fiberPoint_mem last (cut.partitions.2.1 ▸ inside))

include cut in
/-- On every covered clock, each child bisects the same original polynomial over the same pivot as the parent.

At any common finite depth the complete displayed parameter bracket is
the same, even when no rational point on the level is available.
-/
public theorem fiber_replay {time : Rational} (inside : (axisSpan axis.other cell.sample.box).Contains time)
    (steps : Nat) :
    (∀ atLow : (axisSpan axis.other lowCell.sample.box).Contains time,
      (parent.sweep.bracket time inside steps).interval = (low.sweep.bracket time atLow steps).interval) ∧
    (∀ atHigh : (axisSpan axis.other highCell.sample.box).Contains time,
      (parent.sweep.bracket time inside steps).interval = (high.sweep.bracket time atHigh steps).interval) := by
  unfold FiberSweep.bracket FiberSweep.initial
  exact ⟨fun _ => interval_eq_of_inputs model axis _ _ _ _ _ _ cut.low_rising.symm rfl cut.partitions.1 _ _ _ _ steps,
    fun _ => interval_eq_of_inputs model axis _ _ _ _ _ _ cut.high_rising.symm rfl cut.partitions.2.1 _ _ _ _ steps⟩

include cut in
/-- Independently deeper actual children have outer intervals inside the corresponding original parent brackets. -/
public theorem outer_refines (first : depth ≤ lowDepth) (last : depth ≤ highDepth) :
    (low.sideBracket false).interval.Refines (parent.sideBracket false).interval ∧
    (high.sideBracket true).interval.Refines (parent.sideBracket true).interval := by
  have lower := cut.outer_replay.1
  have upper := cut.outer_replay.2
  rw [lower, upper]
  change low.lower.interval.Refines _ ∧ high.upper.interval.Refines _
  rw [low.lower_eq, high.upper_eq]
  exact ⟨(low.sweep.initial _ (low.sideClock_inside false)).refine_latest_refines_between first,
    (high.sweep.initial _ (high.sideClock_inside true)).refine_latest_refines_between last⟩

/-- Only the shared child cut edge uses the intersection of the two independently read brackets. -/
public def joint : Bracket (fiberValue model axis low.sweep.rising (low.sideClock true)) 0 :=
  cut.common.intersection

/-- The common cut bracket is a refinement of both original child observations. -/
public theorem joint_within :
    cut.joint.interval.Refines (low.sideBracket true).interval ∧
      cut.joint.interval.Refines (high.sideBracket false).interval :=
  cut.common.intersection_refines

/-- The actual internal root sample belongs to both retained child bracket intervals on their common clock. -/
public theorem joint_midpoint :
    (low.sideBracket true).interval.Contains (rootMidpoint cut.joint.interval) ∧
      (high.sideBracket false).interval.Contains (rootMidpoint cut.joint.interval) :=
  ⟨⟨cut.joint_within.1.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans cut.joint_within.1.2⟩,
    ⟨cut.joint_within.2.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans cut.joint_within.2.2⟩⟩

/-- Both children read the exact same physical point on the original transverse cut. -/
public theorem joint_point_eq :
    fiberPoint axis (low.sideClock true) (rootMidpoint cut.joint.interval) =
      fiberPoint axis (high.sideClock false) (rootMidpoint cut.joint.interval) :=
  congrArg (fun time => fiberPoint axis time (rootMidpoint cut.joint.interval)) cut.common.1

/-- The two actual original children are read in the direction of the parent's boundary tangent. -/
public def order (_cut : parent.TransverseCut low high) : List Bool :=
  if parent.sweep.increasingClock then [false, true] else [true, false]

/-- Read the original arc and tagged child for each ordered child selector. -/
public def child (_cut : parent.TransverseCut low high) :
    Bool → Σ childDepth : Nat, Σ childCell : ClipCell model source, ContactArc childCell axis childDepth
  | false => ⟨lowDepth, lowCell, low⟩
  | true => ⟨highDepth, highCell, high⟩

/-- The port chosen on the same original parent face, with its original finite data. -/
private def parentPort (upper : Bool) : ContactPort model cell.sample.box :=
  ⟨axis, upper, parent.sweep.rising, parent.sideBracket upper⟩

/-- The exact physical exterior sample or the common internal sample of the lower or upper child. -/
public def sideTag (upperChild upperFace : Bool) : Canonical :=
  if upperChild = upperFace then (parentPort (parent := parent) upperFace).tag
  else fiberPoint axis (low.sideClock true) (rootMidpoint cut.joint.interval)

/-- The two outer samples are exactly the child's side readings replayed at the original parent depth. -/
public theorem outer_tag_replay :
    cut.sideTag false false =
      fiberPoint axis (low.sideClock false)
        (rootMidpoint ((ContactArc.ofSweep lowCell low.contact low.sweep depth).sideBracket false).interval) ∧
    cut.sideTag true true =
      fiberPoint axis (high.sideClock true)
        (rootMidpoint ((ContactArc.ofSweep highCell high.contact high.sweep depth).sideBracket true).interval) := by
  constructor
  · change fiberPoint axis (parent.sideClock false) (rootMidpoint (parent.sideBracket false).interval) = _
    exact congrArg₂ (fiberPoint axis) cut.partitions.2.2.1 (congrArg rootMidpoint cut.outer_replay.1)
  · change fiberPoint axis (parent.sideClock true) (rootMidpoint (parent.sideBracket true).interval) = _
    exact congrArg₂ (fiberPoint axis) cut.partitions.2.2.2.2.symm (congrArg rootMidpoint cut.outer_replay.2)

/-- The ordered child starts at its corresponding original outer or shared port. -/
public def start (upperChild : Bool) : Canonical :=
  cut.sideTag upperChild (!parent.sweep.increasingClock)

/-- The ordered child ends at its corresponding original outer or shared port. -/
public def finish (upperChild : Bool) : Canonical :=
  cut.sideTag upperChild parent.sweep.increasingClock

/-- The actual original two-child word occupies exactly the ordered parent start, new joint and parent finish. -/
public theorem path :
    PathEndpoints cut.start cut.finish cut.order
      ((ContactPiece.sweep axis parent).port false).tag ((ContactPiece.sweep axis parent).port true).tag := by
  have originalTag (exit : Bool) :
      ((ContactPiece.sweep axis parent).port exit).tag =
        (parentPort (parent := parent) (parent.directedSide exit)).tag := by
    rfl
  rw [originalTag false, originalTag true]
  change PathEndpoints cut.start cut.finish cut.order
    (parentPort (parent := parent) (!parent.sweep.increasingClock)).tag
    (parentPort (parent := parent) parent.sweep.increasingClock).tag
  unfold order start finish sideTag
  cases forward : parent.sweep.increasingClock
  · exact .cons (.cons (.nil _))
  · exact .cons (.cons (.nil _))

end TransverseCut
end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc
