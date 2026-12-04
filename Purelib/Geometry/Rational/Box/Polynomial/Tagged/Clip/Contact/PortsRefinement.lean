module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
public import Purelib.Data.Rat.Interval.SplitTransport
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-! # Shared root refinement and supported lifts on original contact faces -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPort

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper lower_lt_midpoint midpoint_lt_upper)
open Interval.Bisection renaming midpoint → rootMidpoint
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {box : Box} (port : ContactPort model box)

/-- Refine the retained original port bracket, on the original polynomial and fixed side coordinate. -/
@[expose] public def refinedBracket (steps : Nat) : Bracket (fiberValue model port.axis port.rising port.clock) 0 :=
  Bracket.latest (port.bracket.refine steps)

/-- The retained original port bracket contains the later root enclosure. -/
public theorem refinedBracket_within (steps : Nat) :
    (port.refinedBracket steps).interval.Refines port.bracket.interval :=
  port.bracket.refine_latest_refines steps

/-- The two endpoints of a rational interval determine its retained carrier. -/
private theorem bounds_eq {left right : Bounds} (lower : left.lower = right.lower) (upper : left.upper = right.upper) :
    left = right := by
  cases left
  cases right
  cases lower
  cases upper
  rfl

/-- For one original polynomial map, the stored parameter bounds determine the bisection state. -/
private theorem bracket_eq {steps : Nat} {first last : Rational → Rational} (mapEq : first = last)
    (left : Bracket first 0) (right : Bracket last 0) (same : left.interval = right.interval) :
    (Bracket.latest (left.refine steps)).interval = (Bracket.latest (right.refine steps)).interval := by
  cases mapEq
  cases left with
  | mk leftBounds leftLow leftHigh leftLo leftHi leftBelow leftAbove =>
    cases right with
    | mk rightBounds rightLow rightHigh rightLo rightHi rightBelow rightAbove =>
      dsimp only at same
      cases same
      cases leftLo
      cases leftHi
      cases rightLo
      cases rightHi
      rfl

/-- Actual matching port keys refine to literally the same root enclosure at every finite depth.

This applies when either original face is a proper subedge of the other.
Both refinements use the same polynomial and the same retained fiber, not
a fresh bracket over either cell's full pivot interval.
-/
public theorem refinedBracket_eq_of_key_eq {nextBox : Box} (next : ContactPort model nextBox)
    (same : port.key = next.key) (steps : Nat) :
    (port.refinedBracket steps).interval = (next.refinedBracket steps).interval := by
  have direction := port.direction_eq_of_key_eq next same
  have clockEq : port.clock = next.clock := congrArg Key.clock same
  have mapEq : fiberValue model port.axis port.rising port.clock = fiberValue model next.axis next.rising next.clock :=
    by rw [direction.1, direction.2, clockEq]
  have intervalEq : port.bracket.interval = next.bracket.interval :=
    bounds_eq (congrArg Key.lower same) (congrArg Key.upper same)
  exact bracket_eq mapEq port.bracket next.bracket intervalEq

/-- The actual finite nonlinear port representative in its original bracket. -/
@[expose] public def refinedTag (steps : Nat) : Canonical :=
  port.point (rootMidpoint (port.refinedBracket steps).interval)

/-- Actual adjacent ports retain one common geometric representative at every root refinement. -/
public theorem refinedTag_eq_of_key_eq {nextBox : Box} (next : ContactPort model nextBox)
    (same : port.key = next.key) (steps : Nat) : port.refinedTag steps = next.refinedTag steps := by
  have axis := (port.direction_eq_of_key_eq next same).1
  have clockEq : port.clock = next.clock := congrArg Key.clock same
  unfold refinedTag point
  calc
    _ = fiberPoint next.axis port.clock (rootMidpoint (port.refinedBracket steps).interval) :=
      congrArg (fun pivot => fiberPoint pivot port.clock (rootMidpoint (port.refinedBracket steps).interval)) axis
    _ = _ := congrArg₂ (fiberPoint next.axis) clockEq
      (congrArg rootMidpoint (port.refinedBracket_eq_of_key_eq next same steps))

/-- Transport within the recorded root band and fix its complement. -/
@[expose] public def onBand (span : Bounds) (source target parameter : Rational) : Rational :=
  if span.Contains parameter then Interval.SplitTransport.onBounds span source target parameter else parameter

/-- Move the retained midpoint to its refined representative inside the actual shared root band.

The lift fixes every point outside the original root enclosure, including
unmatched coarse face portions. The forward direction follows the retained
parameter order of the original face.
-/
@[expose] public def lift (steps : Nat) (parameter : Rational) : Rational :=
  let span := port.bracket.interval
  onBand span (rootMidpoint span) (rootMidpoint (port.refinedBracket steps).interval) parameter

/-- Undo the same shared face lift on its original root band. -/
public def liftBack (steps : Nat) (parameter : Rational) : Rational :=
  let span := port.bracket.interval
  onBand span (rootMidpoint (port.refinedBracket steps).interval) (rootMidpoint span) parameter

/-- Contacts with the same actual key agree pointwise on the original face transport.

Their larger physical pivot spans may differ. Both use exactly the same
retained root band, and both fix all parameters outside it.
-/
public theorem lift_eq_of_key_eq {nextBox : Box} (next : ContactPort model nextBox) (same : port.key = next.key)
    (steps : Nat) (parameter : Rational) : port.lift steps parameter = next.lift steps parameter := by
  have original : port.bracket.interval = next.bracket.interval :=
    bounds_eq (congrArg Key.lower same) (congrArg Key.upper same)
  have refined := port.refinedBracket_eq_of_key_eq next same steps
  unfold lift
  dsimp only
  rw [original, refined]

/-- The lift fixes every rational parameter outside the shared original root enclosure. -/
public theorem lift_fixed {parameter : Rational} (clear : ¬ port.bracket.interval.Contains parameter) (steps : Nat) :
    port.lift steps parameter = parameter := by
  unfold lift onBand
  dsimp only
  rw [ite_eq_right clear]

/-- A nondegenerate original root band has interior original and refined split points. -/
private theorem split_inside (steps : Nat) (positive : port.bracket.interval.lower < port.bracket.interval.upper) :
    (port.bracket.interval.lower < rootMidpoint port.bracket.interval ∧
      rootMidpoint port.bracket.interval < port.bracket.interval.upper) ∧
    (port.bracket.interval.lower < rootMidpoint (port.refinedBracket steps).interval ∧
      rootMidpoint (port.refinedBracket steps).interval < port.bracket.interval.upper) := by
  have width : 0 < (port.refinedBracket steps).interval.width := by
    induction steps with
    | zero => exact Arithmetic.sub_pos_direct positive
    | succ steps earlier =>
      change 0 < (Bracket.latest (port.bracket.refine (steps + 1))).interval.width
      rw [Bracket.refine_latest_succ, Bracket.bisect_width]
      exact Arithmetic.mul_pos_direct (by decide +kernel) earlier
  have proper : (port.refinedBracket steps).interval.lower < (port.refinedBracket steps).interval.upper :=
    Arithmetic.lt_of_sub_pos_direct width
  have within := port.refinedBracket_within steps
  exact ⟨⟨lower_lt_midpoint _ positive, midpoint_lt_upper _ positive⟩,
    ⟨within.1.trans_lt (lower_lt_midpoint _ proper), (midpoint_lt_upper _ proper).trans_le within.2⟩⟩

open Interval.SplitTransport in
/-- The supported lift fixes the original bracket endpoints and moves the original midpoint to the refined one. -/
public theorem lift_readback (steps : Nat) (proper : port.bracket.interval.lower < port.bracket.interval.upper) :
    port.lift steps port.bracket.interval.lower = port.bracket.interval.lower ∧
      port.lift steps port.bracket.interval.upper = port.bracket.interval.upper ∧
      port.lift steps (rootMidpoint port.bracket.interval) = rootMidpoint (port.refinedBracket steps).interval := by
  have splits := port.split_inside steps proper
  have exactLift := onBounds_readback (target := rootMidpoint (port.refinedBracket steps).interval)
    port.bracket.interval splits.1
  have low : port.bracket.interval.Contains port.bracket.interval.lower := ⟨le_rfl, port.bracket.interval.valid⟩
  have high : port.bracket.interval.Contains port.bracket.interval.upper := ⟨port.bracket.interval.valid, le_rfl⟩
  have mid : port.bracket.interval.Contains (rootMidpoint port.bracket.interval) :=
    ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  unfold lift onBand
  dsimp only
  rw [ite_eq_left low, ite_eq_left high, ite_eq_left mid]
  exact exactLift

open Interval.SplitTransport in
/-- Exchanging the band splits inverts the original supported transport on the whole side. -/
public theorem onBand_reverse (span : Bounds) {source target parameter : Rational}
    (src : span.lower < source ∧ source < span.upper) (dst : span.lower < target ∧ target < span.upper) :
    onBand span target source (onBand span source target parameter) = parameter := by
  unfold onBand
  by_cases inside : span.Contains parameter
  · rw [ite_eq_left inside, ite_eq_left (onBounds_inside span src dst inside)]
    exact onBounds_reverse span src dst
  · rw [ite_eq_right inside, ite_eq_right inside]

/-- The shared lift and its reverse restore every rational face coordinate exactly. -/
public theorem lift_inverse (steps : Nat) (proper : port.bracket.interval.lower < port.bracket.interval.upper)
    (parameter : Rational) :
    port.liftBack steps (port.lift steps parameter) = parameter ∧
      port.lift steps (port.liftBack steps parameter) = parameter := by
  have splits := port.split_inside steps proper
  exact ⟨onBand_reverse _ splits.1 splits.2, onBand_reverse _ splits.2 splits.1⟩

open Interval.SplitTransport in
/-- The shared lift keeps the original orientation along the whole physical face. -/
public theorem lift_increasing (steps : Nat) (proper : port.bracket.interval.lower < port.bracket.interval.upper)
    {first last : Rational} (order : first < last) : port.lift steps first < port.lift steps last := by
  let span := port.bracket.interval
  have splits := port.split_inside steps proper
  unfold lift onBand
  dsimp only
  by_cases before : span.Contains first
  · rw [ite_eq_left before]
    by_cases after : span.Contains last
    · rw [ite_eq_left after]
      exact onBounds_increasing span splits.1 splits.2 order
    · rw [ite_eq_right after]
      have outside : span.upper < last :=
        Arithmetic.lt_of_not_ge_direct fun high => after ⟨before.1.trans order.le, high⟩
      exact (onBounds_inside span splits.1 splits.2 before).2.trans_lt outside
  · rw [ite_eq_right before]
    by_cases after : span.Contains last
    · rw [ite_eq_left after]
      have outside : first < span.lower :=
        Arithmetic.lt_of_not_ge_direct fun low => before ⟨low, order.le.trans after.2⟩
      exact outside.trans_le (onBounds_inside span splits.1 splits.2 after).1
    · rw [ite_eq_right after]
      exact order

/-- The physical point at the lifted original midpoint is the same refined port tag. -/
public theorem lift_tag (steps : Nat) (proper : port.bracket.interval.lower < port.bracket.interval.upper) :
    port.point (port.lift steps (rootMidpoint port.bracket.interval)) = port.refinedTag steps :=
  congrArg port.point (port.lift_readback steps proper).2.2

/-- The affine interpolation of the two original root representatives. -/
private def interpolatedPivot (steps : Nat) (weight : Rational) : Rational :=
  let first := rootMidpoint port.bracket.interval
  first + weight * (rootMidpoint (port.refinedBracket steps).interval - first)

/-- The supported original port lift at a rational fraction of its target displacement. -/
public def liftAt (steps : Nat) (weight parameter : Rational) : Rational :=
  onBand port.bracket.interval (rootMidpoint port.bracket.interval) (port.interpolatedPivot steps weight) parameter

/-- Reverse the supported lift at exactly the same rational fraction. -/
public def liftBackAt (steps : Nat) (weight parameter : Rational) : Rational :=
  onBand port.bracket.interval (port.interpolatedPivot steps weight) (rootMidpoint port.bracket.interval) parameter

/-- Every interpolated target belongs strictly to the same actual root band. -/
private theorem interpolatedPivot_inside (steps : Nat)
    (proper : port.bracket.interval.lower < port.bracket.interval.upper) {weight : Rational}
    (within : 0 ≤ weight ∧ weight ≤ 1) :
    port.bracket.interval.lower < port.interpolatedPivot steps weight ∧
      port.interpolatedPivot steps weight < port.bracket.interval.upper := by
  have splits := port.split_inside steps proper
  let first := rootMidpoint port.bracket.interval
  let last := rootMidpoint (port.refinedBracket steps).interval
  have retained := Box.coordinate_between
    (lower := min first last) (upper := max first last)
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩ ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ within
  have low : port.bracket.interval.lower < min first last := by
    rcases Basic.le_total first last with order | order
    · rw [Basic.min_eq_left order]
      exact splits.1.1
    · rw [Basic.min_eq_right order]
      exact splits.2.1
  have high : max first last < port.bracket.interval.upper := by
    rcases Basic.le_total first last with order | order
    · rw [Basic.max_eq_right order]
      exact splits.2.2
    · rw [Basic.max_eq_left order]
      exact splits.1.2
  exact ⟨low.trans_le retained.1, retained.2.trans_lt high⟩

open Interval.SplitTransport in
/-- A supported map whose target split is unchanged fixes every original parameter. -/
private theorem onBand_self (span : Bounds) {source parameter : Rational}
    (inside : span.lower < source ∧ source < span.upper) : onBand span source source parameter = parameter := by
  unfold onBand
  by_cases entered : span.Contains parameter
  · rw [ite_eq_left entered]
    let moved := onBounds span source source parameter
    have inverse : onBounds span source source moved = parameter := onBounds_reverse span inside inside
    refine Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct ?_) (Arithmetic.le_of_not_gt_direct ?_)
    · intro after
      have changed := onBounds_increasing span inside inside after
      change moved < onBounds span source source moved at changed
      rw [inverse] at changed
      exact after.2 changed.le
    · intro before
      have changed := onBounds_increasing span inside inside before
      change onBounds span source source moved < moved at changed
      rw [inverse] at changed
      exact before.2 changed.le
  · rw [ite_eq_right entered]

/-- Matching original ports have the same supported lift at every interpolation fraction. -/
public theorem liftAt_eq_of_key_eq {nextBox : Box} (next : ContactPort model nextBox) (same : port.key = next.key)
    (steps : Nat) (weight parameter : Rational) :
    port.liftAt steps weight parameter = next.liftAt steps weight parameter := by
  have original : port.bracket.interval = next.bracket.interval := port.refinedBracket_eq_of_key_eq next same 0
  have refined := port.refinedBracket_eq_of_key_eq next same steps
  unfold liftAt interpolatedPivot
  dsimp only
  rw [original, refined]

/-- Matching original port parameters describe the identical physical point. -/
public theorem point_eq_of_key_eq {nextBox : Box} (next : ContactPort model nextBox) (same : port.key = next.key)
    (parameter : Rational) : port.point parameter = next.point parameter :=
  congrArg₂ (fun axis clock => fiberPoint axis clock parameter) (port.direction_eq_of_key_eq next same).1
    (congrArg Key.clock same)

/-- The interpolated lift starts at the identity on the whole original face. -/
public theorem liftAt_zero (steps : Nat) (proper : port.bracket.interval.lower < port.bracket.interval.upper)
    (parameter : Rational) : port.liftAt steps 0 parameter = parameter := by
  have same : port.interpolatedPivot steps 0 = rootMidpoint port.bracket.interval := by
    unfold interpolatedPivot
    dsimp only
    ring1
  unfold liftAt
  rw [same]
  exact onBand_self _ (port.split_inside steps proper).1

/-- The interpolated lift ends at the same supported port lift used by its original mates. -/
public theorem liftAt_one (steps : Nat) (parameter : Rational) :
    port.liftAt steps 1 parameter = port.lift steps parameter := by
  have same : port.interpolatedPivot steps 1 = rootMidpoint (port.refinedBracket steps).interval := by
    unfold interpolatedPivot
    dsimp only
    ring1
  unfold liftAt lift
  dsimp only
  rw [same]

/-- At every time the port lift fixes the complement of the same original root band. -/
public theorem liftAt_fixed (steps : Nat) (weight : Rational) {parameter : Rational}
    (clear : ¬ port.bracket.interval.Contains parameter) : port.liftAt steps weight parameter = parameter := by
  unfold liftAt onBand
  rw [ite_eq_right clear]

open Interval.SplitTransport in
/-- A pair of supported split transports keeps every originally contained physical parameter. -/
public theorem onBand_inside {span outer : Bounds} {source target parameter : Rational}
    (support : span.Refines outer)
    (src : span.lower < source ∧ source < span.upper) (dst : span.lower < target ∧ target < span.upper)
    (contained : outer.Contains parameter) : outer.Contains (onBand span source target parameter) := by
  unfold onBand
  by_cases moved : span.Contains parameter
  · rw [ite_eq_left moved]
    have inBand := onBounds_inside span src dst moved
    exact ⟨support.1.trans inBand.1, inBand.2.trans support.2⟩
  · rw [ite_eq_right moved]
    exact contained

/-- Every intermediate lift and its reverse stay on the same original physical side span. -/
public theorem liftAt_inside (steps : Nat) (proper : port.bracket.interval.lower < port.bracket.interval.upper)
    {weight parameter : Rational} (time : 0 ≤ weight ∧ weight ≤ 1)
    (within : port.bracket.interval.Refines (axisSpan port.axis box))
    (contained : (axisSpan port.axis box).Contains parameter) :
    (axisSpan port.axis box).Contains (port.liftAt steps weight parameter) ∧
      (axisSpan port.axis box).Contains (port.liftBackAt steps weight parameter) := by
  have first := (port.split_inside steps proper).1
  have last := port.interpolatedPivot_inside steps proper time
  exact ⟨onBand_inside within first last contained, onBand_inside within last first contained⟩

/-- Each intermediate face lift is exactly inverted by its intermediate reverse. -/
public theorem liftAt_inverse (steps : Nat) (proper : port.bracket.interval.lower < port.bracket.interval.upper)
    {weight : Rational} (time : 0 ≤ weight ∧ weight ≤ 1) (parameter : Rational) :
    port.liftBackAt steps weight (port.liftAt steps weight parameter) = parameter ∧
      port.liftAt steps weight (port.liftBackAt steps weight parameter) = parameter := by
  have first := (port.split_inside steps proper).1
  have last := port.interpolatedPivot_inside steps proper time
  exact ⟨onBand_reverse _ first last, onBand_reverse _ last first⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPort
