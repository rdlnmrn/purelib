module

public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder
public import Purelib.Approximation.Gaussian.Name.RealInterval
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
public import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
import Purelib.Approximation.Gaussian.Geometric.Coherent.Tail
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Approximation.Gaussian.Sequence.Name.Exact

/-!
# Strict order from disjoint rational interval certificates

The original named states already retain all candidate interval bounds. A
positive gap between the rational endpoints gives a strict real-coordinate
comparison using those exact states and no further sampling request.
-/

public section

open Purelib.Data.Rat.Fraction.Order

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation.Gaussian.Name.RealInterval
open Purelib.Data.Rat

/-- Separated rational interval bounds give a strict comparison of the same original coherent channels.

Each containment concerns all possible readings at the original named
state. The returned comparison keeps those exact states and the rational
gap between the original first upper and second lower endpoints.
-/
def ofIntervals {first second : CoherentNamed} (left right : Interval.Bounds)
    (firstInside : Contains left first.name) (secondInside : Contains right second.name)
    (separated : left.upper < right.lower) :
    { result : Strict first second // result.firstState = first.name.state ∧
      result.secondState = second.name.state ∧ result.gap = right.lower - left.upper } := by
  let result : Strict first second := by
    refine ⟨first.name.state, (fun possible => possible), second.name.state, (fun possible => possible),
      right.lower - left.upper, Arithmetic.sub_pos_direct separated, ?_⟩
    intro x y firstPossible secondPossible
    have firstBounds := (firstInside firstPossible).2
    have secondBounds := (secondInside secondPossible).2
    exact Arithmetic.sub_le_sub_direct secondBounds.1 firstBounds.2
  exact ⟨result, rfl, rfl, rfl⟩

/-- Independent samples past the two retained comparison states pay the original strict gap. -/
theorem gap_le_sample_sub {a b : Gaussian.Sequence.ApproximationData}
    (order : Strict (CoherentNamed.ofApproximation a) (CoherentNamed.ofApproximation b))
    {i j : Nat} (left : (show Nat from order.firstState) ≤ i) (right : (show Nat from order.secondState) ≤ j) :
    order.gap ≤ (b.sample j).re - (a.sample i).re :=
  order.lower ⟨i, left, rfl⟩ ⟨j, right, rfl⟩

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict.IntervalSampler

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The original channel's real-axis projection as a coherent sample channel. -/
@[expose] def projected (input : CoherentNamed) : CoherentNamed :=
  CoherentNamed.ofApproximation (RealProjection.source input).toApproximation

/-- The original operationally real channel agrees with its actual projected sampler. -/
def projected_equivalent (input : CoherentNamed) (real : NamedEquivalent input.name input.conj.name) :
    NamedEquivalent input.name (projected input).name :=
  RealProjection.equivalent input real

/-- The exact channel of one rational real-axis endpoint. -/
@[expose] def endpoint (value : Fraction.Rational) : CoherentNamed := Coherence.exact (⟨value, 0⟩ : Canonical)

/-- The paid lower-endpoint comparison with the original projected sampler. -/
abbrev LowerPayment (bounds : Rat.Interval.Bounds) (input : CoherentNamed)
    (real : NamedEquivalent input.name input.conj.name) (lower : Strict (endpoint bounds.lower) input) :=
  SecondResult lower (projected_equivalent input real)

/-- The paid upper-endpoint comparison with the original projected sampler. -/
abbrev UpperPayment (bounds : Rat.Interval.Bounds) (input : CoherentNamed)
    (real : NamedEquivalent input.name input.conj.name) (upper : Strict input (endpoint bounds.upper)) :=
  FirstResult upper (projected_equivalent input real)

/-- Both original paid interval comparisons and their common real-sampler floor.

The strict comparisons, realness proof and original input remain indices.
The two alignments retain their actual finite requests; the floor is the
maximum of their own projected-sampler states.
-/
structure Selection (bounds : Rat.Interval.Bounds) (input : CoherentNamed)
    (real : NamedEquivalent input.name input.conj.name) (lower : Strict (endpoint bounds.lower) input)
    (upper : Strict input (endpoint bounds.upper)) where
  /-- The original lower comparison transported to the same projected sampler. -/
  lowerPaid : LowerPayment bounds input real lower
  /-- The exact lower transport is retained. -/
  lowerPaid_eq : lowerPaid = lower.replaceSecond (projected_equivalent input real)
  /-- The original upper comparison transported to the same projected sampler. -/
  upperPaid : UpperPayment bounds input real upper
  /-- The exact upper transport is retained. -/
  upperPaid_eq : upperPaid = upper.replaceFirst (projected_equivalent input real)
  /-- A common index at or beyond both actual sampler states. -/
  floor : Nat
  /-- The floor is computed from the two original retained transports. -/
  floor_eq : floor = max (show Nat from lowerPaid.2.val.secondState) (show Nat from upperPaid.2.val.firstState)

constructive_injectivity Selection

/-- Pay both strict comparisons and retain the resulting common sampler floor. -/
def select (bounds : Rat.Interval.Bounds) (input : CoherentNamed)
    (real : NamedEquivalent input.name input.conj.name) (lower : Strict (endpoint bounds.lower) input)
    (upper : Strict input (endpoint bounds.upper)) : Selection bounds input real lower upper := by
  let lowerPaid := lower.replaceSecond (projected_equivalent input real)
  let upperPaid := upper.replaceFirst (projected_equivalent input real)
  let floor := max (show Nat from lowerPaid.2.val.secondState) (show Nat from upperPaid.2.val.firstState)
  exact ⟨lowerPaid, rfl, upperPaid, rfl, floor, rfl⟩

/-- Every original projected sample after the selected floor lies inside the rational interval. -/
theorem sandwich {bounds : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name} {lower : Strict (endpoint bounds.lower) input}
    {upper : Strict input (endpoint bounds.upper)} (selected : Selection bounds input real lower upper)
    (index : Nat) (after : selected.floor ≤ index) :
    bounds.Contains ((RealProjection.source input).sample index).re := by
  have lowerAfter : (show Nat from selected.lowerPaid.2.val.secondState) ≤ index := by
    have floor : (show Nat from selected.lowerPaid.2.val.secondState) ≤ selected.floor := by
      rewrite [selected.floor_eq, Nat.Order.max_eq_natMax]
      exact Nat.Order.le_max_left _ _
    exact floor.trans after
  have upperAfter : (show Nat from selected.upperPaid.2.val.firstState) ≤ index := by
    have floor : (show Nat from selected.upperPaid.2.val.firstState) ≤ selected.floor := by
      rewrite [selected.floor_eq, Nat.Order.max_eq_natMax]
      exact Nat.Order.le_max_right _ _
    exact floor.trans after
  have lowerPoint : (endpoint bounds.lower).name.process.Possible selected.lowerPaid.2.val.firstState
      (⟨bounds.lower, 0⟩ : Canonical) := by
    change (⟨bounds.lower, 0⟩ : Canonical) = _
    rfl
  have upperPoint : (endpoint bounds.upper).name.process.Possible selected.upperPaid.2.val.secondState
      (⟨bounds.upper, 0⟩ : Canonical) := by
    change (⟨bounds.upper, 0⟩ : Canonical) = _
    rfl
  have lowerSample : (projected input).name.process.Possible selected.lowerPaid.2.val.secondState
      ((RealProjection.source input).sample index) := by
    change ∃ later : Nat, (show Nat from selected.lowerPaid.2.val.secondState) ≤ later ∧ _ = _
    exact ⟨index, lowerAfter, rfl⟩
  have upperSample : (projected input).name.process.Possible selected.upperPaid.2.val.firstState
      ((RealProjection.source input).sample index) := by
    change ∃ later : Nat, (show Nat from selected.upperPaid.2.val.firstState) ≤ later ∧ _ = _
    exact ⟨index, upperAfter, rfl⟩
  have lowerBound := selected.lowerPaid.2.val.lower lowerPoint lowerSample
  have upperBound := selected.upperPaid.2.val.lower upperSample upperPoint
  change selected.lowerPaid.2.val.gap ≤ ((RealProjection.source input).sample index).re - bounds.lower at lowerBound
  change selected.upperPaid.2.val.gap ≤ bounds.upper - ((RealProjection.source input).sample index).re at upperBound
  exact ⟨Arithmetic.le_of_sub_nonneg_direct (selected.lowerPaid.2.val.positive.le.trans lowerBound),
    Arithmetic.le_of_sub_nonneg_direct (selected.upperPaid.2.val.positive.le.trans upperBound)⟩

/-- Strict bracketing persists on three independently sampled equivalent channels.

A single finite floor suffices in either orientation, even when both endpoint values vary with their indices. -/
def betweenSampleFloor {a x b : CoherentNamed} (sa sx sb : Sequence.ApproximationData)
    (ea : NamedEquivalent a.name sa.toNamed) (ex : NamedEquivalent x.name sx.toNamed)
    (eb : NamedEquivalent b.name sb.toNamed)
    (signs : (Strict a x × Strict x b) ⊕ (Strict x a × Strict b x)) :
    {floor : Nat // ∀ {i j k : Nat}, floor ≤ i → floor ≤ j → floor ≤ k →
      ((sa.sample i).re < (sx.sample j).re ∧ (sx.sample j).re < (sb.sample k).re) ∨
      ((sb.sample k).re < (sx.sample j).re ∧ (sx.sample j).re < (sa.sample i).re)} := by
  have ordered {l r : CoherentNamed} (sl sr : Sequence.ApproximationData)
      (el : NamedEquivalent l.name sl.toNamed) (er : NamedEquivalent r.name sr.toNamed) (h : Strict l r) :
      {n : Nat // ∀ {i j : Nat}, n ≤ i → n ≤ j → (sl.sample i).re < (sr.sample j).re} := by
    let left := (h.replaceFirst (target := CoherentNamed.ofApproximation sl) el).2.val
    let both := (left.replaceSecond (target := CoherentNamed.ofApproximation sr) er).2.val
    refine ⟨Nat.max both.firstState both.secondState, fun hi hj => ?_⟩
    exact Arithmetic.lt_of_sub_pos_direct (both.positive.trans_le (both.gap_le_sample_sub
      ((Nat.Order.le_max_left ..).trans hi) ((Nat.Order.le_max_right ..).trans hj)))
  cases signs with
  | inl forward =>
    obtain ⟨low, hl⟩ := ordered sa sx ea ex forward.1
    obtain ⟨high, hh⟩ := ordered sx sb ex eb forward.2
    exact ⟨Nat.max low high, fun hi hj hk => .inl ⟨hl ((Nat.Order.le_max_left ..).trans hi)
      ((Nat.Order.le_max_left ..).trans hj), hh ((Nat.Order.le_max_right ..).trans hj)
      ((Nat.Order.le_max_right ..).trans hk)⟩⟩
  | inr reverse =>
    obtain ⟨low, hl⟩ := ordered sb sx eb ex reverse.2
    obtain ⟨high, hh⟩ := ordered sx sa ex ea reverse.1
    exact ⟨Nat.max low high, fun hi hj hk => .inr ⟨hl ((Nat.Order.le_max_left ..).trans hk)
      ((Nat.Order.le_max_left ..).trans hj), hh ((Nat.Order.le_max_right ..).trans hj)
      ((Nat.Order.le_max_right ..).trans hi)⟩⟩

/-- A strictly bracketed channel has arbitrarily late projected samples between the two endpoint values.

Either orientation is allowed. The comparisons select a common finite floor after which the
projected sampler stays between the same two rational values. -/
theorem cofinal_between {input : CoherentNamed} (real : NamedEquivalent input.name input.conj.name)
    {a b : Fraction.Rational}
    (signs : (Strict (endpoint a) input × Strict input (endpoint b)) ⊕
      (Strict input (endpoint a) × Strict (endpoint b) input)) (start : Nat) :
    ∃ j, start ≤ j ∧
      (let x := ((RealProjection.source input).sample j).re; (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)) := by
  have ordered {lo hi : Fraction.Rational} (lower : Strict (endpoint lo) input) (upper : Strict input (endpoint hi)) :
      ∃ j, start ≤ j ∧ lo ≤ ((RealProjection.source input).sample j).re ∧
        ((RealProjection.source input).sample j).re ≤ hi := by
    let order := lower.trans upper
    have gap := order.lower (x := (⟨lo, 0⟩ : Canonical)) (y := (⟨hi, 0⟩ : Canonical)) rfl rfl
    let bounds : Rat.Interval.Bounds := ⟨lo, hi, Arithmetic.le_of_sub_nonneg_direct
      (order.positive.le.trans gap)⟩
    let selected := select bounds input real lower upper
    exact ⟨Nat.max start selected.floor, Nat.Order.le_max_left .., sandwich selected _ (Nat.Order.le_max_right ..)⟩
  cases signs with
  | inl forward =>
    obtain ⟨j, later, between⟩ := ordered forward.1 forward.2
    exact ⟨j, later, .inl between⟩
  | inr reverse =>
    obtain ⟨j, later, between⟩ := ordered reverse.2 reverse.1
    exact ⟨j, later, .inr between⟩

/-- The actual selected finite tail of the original real-axis projection. -/
def source {bounds : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name} {lower : Strict (endpoint bounds.lower) input}
    {upper : Strict input (endpoint bounds.upper)} (selected : Selection bounds input real lower upper) :
    GeometricApproximation := (RealProjection.source input).drop selected.floor

/-- The original input agrees with the exact selected tail, preserving its paid projection. -/
def equivalent {bounds : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name} {lower : Strict (endpoint bounds.lower) input}
    {upper : Strict input (endpoint bounds.upper)} (selected : Selection bounds input real lower upper) :
    NamedEquivalent input.name (source selected).toApproximation.toNamed := by
  exact (RealProjection.equivalent input real).trans
    (((RealProjection.source input).drop_equivalent selected.floor).toNamed)

/-- Every candidate of the selected original projection tail lies in the closed interval. -/
theorem contains {bounds : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name} {lower : Strict (endpoint bounds.lower) input}
    {upper : Strict input (endpoint bounds.upper)} (selected : Selection bounds input real lower upper) :
    Name.RealInterval.Contains bounds (source selected).toApproximation.toNamed := by
  apply Name.RealInterval.ofSamples
  intro index
  change (((RealProjection.source input).drop selected.floor).sample index).im = 0 ∧
    bounds.Contains (((RealProjection.source input).drop selected.floor).sample index).re
  rewrite [GeometricApproximation.drop_sample]
  exact ⟨RealProjection.source_sample_im input _, sandwich selected _ (Nat.le_add_right _ _)⟩

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict.IntervalSampler

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict.IntervalSampler

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)

/-- A strict lower endpoint or an operational equality to the original input. -/
abbrev LowerWeak (bounds : Rat.Interval.Bounds) (input : CoherentNamed) :=
  Strict (endpoint bounds.lower) input ⊕ NamedEquivalent (endpoint bounds.lower).name input.name

/-- A strict upper endpoint or an operational equality to the original input. -/
abbrev UpperWeak (bounds : Rat.Interval.Bounds) (input : CoherentNamed) :=
  Strict input (endpoint bounds.upper) ⊕ NamedEquivalent input.name (endpoint bounds.upper).name

/-- One selected closed-interval source with the original weak comparison branches.

Equality retains the supplied endpoint comparison. A strict interior retains
both original orders and the complete paid sampler selection.
-/
inductive WeakSelection (bounds : Rat.Interval.Bounds) (input : CoherentNamed)
    (real : NamedEquivalent input.name input.conj.name) : Type 2 where
  /-- The lower endpoint equals the original input, and the supplied upper comparison is retained. -/
  | lower (equal : NamedEquivalent (endpoint bounds.lower).name input.name) (upper : UpperWeak bounds input)
  /-- The lower comparison is strict and the original input equals the upper endpoint. -/
  | upper (lower : Strict (endpoint bounds.lower) input)
      (equal : NamedEquivalent input.name (endpoint bounds.upper).name)
  /-- Both comparisons are strict, with their actual selected paid sampler. -/
  | interior (lower : Strict (endpoint bounds.lower) input) (upper : Strict input (endpoint bounds.upper))
      (selected : Selection bounds input real lower upper)

constructive_injectivity WeakSelection

/-- Select the actual endpoint or paid interior branch from the two original weak comparisons. -/
def selectWeak (bounds : Rat.Interval.Bounds) (input : CoherentNamed)
    (real : NamedEquivalent input.name input.conj.name) (lower : LowerWeak bounds input)
    (upper : UpperWeak bounds input) : WeakSelection bounds input real :=
  match lower with
  | .inr equal => .lower equal upper
  | .inl strict =>
    match upper with
    | .inr equal => .upper strict equal
    | .inl upperStrict => .interior strict upperStrict (select bounds input real strict upperStrict)

/-- The finite geometric source selected by the retained weak-comparison branch. -/
def weakSource {bounds : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name} : WeakSelection bounds input real → GeometricApproximation
  | .lower _ _ => (endpoint bounds.lower).nativeTail 0
  | .upper _ _ => (endpoint bounds.upper).nativeTail 0
  | .interior _ _ selected => source selected

/-- The original input agrees with the exact source of its retained weak branch. -/
def weakEquivalent {bounds : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name} (selected : WeakSelection bounds input real) :
    NamedEquivalent input.name (weakSource selected).toApproximation.toNamed := by
  cases selected with
  | lower equal _ =>
    exact equal.symm.trans ((endpoint bounds.lower).nativeTail_agrees 0)
  | upper _ equal =>
    exact equal.trans ((endpoint bounds.upper).nativeTail_agrees 0)
  | interior _ _ selected =>
    exact equivalent selected

/-- Every candidate of the retained weak-branch source belongs to the original closed interval. -/
theorem weakContains {bounds : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name} (selected : WeakSelection bounds input real) :
    Name.RealInterval.Contains bounds (weakSource selected).toApproximation.toNamed := by
  cases selected with
  | lower _ _ =>
    change Name.RealInterval.Contains bounds ((endpoint bounds.lower).nativeTail 0).toApproximation.toNamed
    apply Name.RealInterval.ofSamples
    intro index
    have sampleEq : ((endpoint bounds.lower).nativeTail 0).sample index = (⟨bounds.lower, 0⟩ : Canonical) := by
      rewrite [CoherentNamed.nativeTail_sample]
      change (Name.Sampling.approximation (Name.Basic.Named.exact (⟨bounds.lower, 0⟩ : Canonical))).sample
        (0 + index) = _
      exact Sequence.Name.Exact.exactNamedSample _ _
    rewrite [sampleEq]
    exact ⟨rfl, le_rfl, bounds.valid⟩
  | upper _ _ =>
    change Name.RealInterval.Contains bounds ((endpoint bounds.upper).nativeTail 0).toApproximation.toNamed
    apply Name.RealInterval.ofSamples
    intro index
    have sampleEq : ((endpoint bounds.upper).nativeTail 0).sample index = (⟨bounds.upper, 0⟩ : Canonical) := by
      rewrite [CoherentNamed.nativeTail_sample]
      change (Name.Sampling.approximation (Name.Basic.Named.exact (⟨bounds.upper, 0⟩ : Canonical))).sample
        (0 + index) = _
      exact Sequence.Name.Exact.exactNamedSample _ _
    rewrite [sampleEq]
    exact ⟨rfl, bounds.valid, le_rfl⟩
  | interior _ _ selected =>
    exact contains selected

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict.IntervalSampler

end
