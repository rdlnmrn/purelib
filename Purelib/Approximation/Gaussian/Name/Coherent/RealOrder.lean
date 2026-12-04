module

public import Purelib.Approximation.Gaussian.Name.Coherent.Based
public import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Strict real-coordinate comparison of coherent channels

The relation retains actual input states and a positive rational separation
between their possible readings. Transitivity pays a finite coherence request
at each of the two original middle states.
-/

public section
namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence.Observation (Request)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

set_option genInjectivity false in
/-- A strict real-coordinate gap between two original coherent channels.

Both retained process states preserve their own named input states. Every
pair of candidates at those states satisfies the same positive rational gap.
-/
structure Strict (first second : CoherentNamed) where
  /-- The actual retained first input state. -/
  firstState : first.name.process.State
  /-- Every first-state candidate was possible at the original first input. -/
  firstPersists : ∀ {value : Canonical}, first.name.process.Possible firstState value →
    first.name.process.Possible first.name.state value
  /-- The actual retained second input state. -/
  secondState : second.name.process.State
  /-- Every second-state candidate was possible at the original second input. -/
  secondPersists : ∀ {value : Canonical}, second.name.process.Possible secondState value →
    second.name.process.Possible second.name.state value
  /-- The retained rational separation. -/
  gap : Rational
  /-- The separation is strictly positive. -/
  positive : 0 < gap
  /-- Every pair of original candidates pays the displayed real-coordinate gap. -/
  lower : ∀ {x y : Canonical}, first.name.process.Possible firstState x →
    second.name.process.Possible secondState y → gap ≤ y.re - x.re

constructive_injectivity Strict

namespace Strict

/-- Compose two strict real-coordinate gaps through the same original middle channel.

The middle input states need not coincide. Each is independently refined to
the same positive semantic allowance; coherence bounds their actual witness
displacement. The result keeps the original outer states and a quarter of the
sum of the original gaps.
-/
def trans {first middle last : CoherentNamed} (before : Strict first middle) (after : Strict middle last) :
    Strict first last := by
  let total := before.gap + after.gap
  have totalPositive : 0 < total :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct before.positive after.positive.le
  have quarterPositive := Bounds.Quarter.quarter_pos totalPositive
  let target := (total / 4) ^ 2 / 8
  have targetPositive : 0 < target := Bounds.Quarter.eighth_pos
    (Arithmetic.pow_pos_direct quarterPositive 2)
  let left := middle.based before.secondState
  let right := middle.based after.firstState
  let leftRequest := Request.build left target targetPositive
  let rightRequest := Request.build right target targetPositive
  have leftPossible : middle.name.process.Possible before.secondState leftRequest.reading.value :=
    leftRequest.reading.state.persists leftRequest.reading.possible
  have rightPossible : middle.name.process.Possible after.firstState rightRequest.reading.value :=
    rightRequest.reading.state.persists rightRequest.reading.possible
  have leftPaid : middle.coherent.allowance leftRequest.reading.state.source < target := leftRequest.allowance_lt
  have rightPaid : middle.coherent.allowance rightRequest.reading.state.source < target := rightRequest.allowance_lt
  have close := middle.coherent.possible_close leftRequest.reading.possible rightRequest.reading.possible
  have square : (leftRequest.reading.value.re - rightRequest.reading.value.re) ^ 2 ≤ (total / 4) ^ 2 := by
    calc
      _ ≤ Basic.normSq (leftRequest.reading.value - rightRequest.reading.value) :=
        Coordinates.re_sub_sq_le_basic_normSq _ _
      _ ≤ 4 * (middle.coherent.allowance leftRequest.reading.state.source +
          middle.coherent.allowance rightRequest.reading.state.source) := close
      _ ≤ 4 * (target + target) := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct leftPaid.le rightPaid.le) (by decide)
      _ = (total / 4) ^ 2 := Bounds.Quarter.eight_eighths _
  have middleBound := (Bounds.Square.signed_bounds_of_sq_le_sq quarterPositive.le square).2
  have quarterLe : total / 4 ≤ total - total / 4 := by
    have nonnegative := Arithmetic.add_le_add_direct quarterPositive.le quarterPositive.le
    have shifted := Arithmetic.add_le_add_right_direct nonnegative (total / 4)
    calc
      total / 4 = (0 + 0) + total / 4 := by ring1
      _ ≤ (total / 4 + total / 4) + total / 4 := shifted
      _ = (total / 4) * 4 - total / 4 := by ring1
      _ = total - total / 4 := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne total 4 (by decide)]
        rfl
  refine ⟨before.firstState, before.firstPersists, after.secondState, after.secondPersists,
    total / 4, quarterPositive, ?_⟩
  intro x y firstPossible lastPossible
  have paired := Arithmetic.add_le_add_direct
    (before.lower firstPossible leftPossible) (after.lower rightPossible lastPossible)
  have reduced := Arithmetic.sub_le_sub_direct paired middleBound
  have same : (leftRequest.reading.value.re - x.re) + (y.re - rightRequest.reading.value.re) -
      (leftRequest.reading.value.re - rightRequest.reading.value.re) = y.re - x.re := by ring1
  rewrite [same] at reduced
  exact quarterLe.trans reduced

end Strict
end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence.Observation (Request)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- A coherent channel cannot have a strict real-coordinate gap from itself.

The two original states are refined independently. Coherence bounds their
retained witnesses more tightly than the supplied positive gap permits.
-/
theorem false_of_self {input : CoherentNamed} (comparison : Strict input input) : False := by
  have quarterPositive := Bounds.Quarter.quarter_pos comparison.positive
  let target := (comparison.gap / 4) ^ 2 / 8
  have targetPositive : 0 < target := Bounds.Quarter.eighth_pos
    (Arithmetic.pow_pos_direct quarterPositive 2)
  let first := input.based comparison.firstState
  let second := input.based comparison.secondState
  let firstRequest := Request.build first target targetPositive
  let secondRequest := Request.build second target targetPositive
  have firstPossible : input.name.process.Possible comparison.firstState firstRequest.reading.value :=
    firstRequest.reading.state.persists firstRequest.reading.possible
  have secondPossible : input.name.process.Possible comparison.secondState secondRequest.reading.value :=
    secondRequest.reading.state.persists secondRequest.reading.possible
  have firstPaid : input.coherent.allowance firstRequest.reading.state.source < target := firstRequest.allowance_lt
  have secondPaid : input.coherent.allowance secondRequest.reading.state.source < target := secondRequest.allowance_lt
  have close := input.coherent.possible_close secondRequest.reading.possible firstRequest.reading.possible
  have square : (secondRequest.reading.value.re - firstRequest.reading.value.re) ^ 2 ≤
      (comparison.gap / 4) ^ 2 := by
    calc
      _ ≤ Basic.normSq (secondRequest.reading.value - firstRequest.reading.value) :=
        Coordinates.re_sub_sq_le_basic_normSq _ _
      _ ≤ 4 * (input.coherent.allowance secondRequest.reading.state.source +
          input.coherent.allowance firstRequest.reading.state.source) := close
      _ ≤ 4 * (target + target) := Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct secondPaid.le firstPaid.le) (by decide)
      _ = (comparison.gap / 4) ^ 2 := Bounds.Quarter.eight_eighths _
  have upper := (Bounds.Square.signed_bounds_of_sq_le_sq quarterPositive.le square).2
  have positiveHalf : 0 ≤ comparison.gap / 2 :=
    (Fraction.Order.Field.div_pos_direct comparison.positive (by decide)).le
  have smaller : comparison.gap / 4 < comparison.gap := by
    have add := Arithmetic.add_le_add_direct positiveHalf (show comparison.gap / 4 ≤ _ from le_rfl)
    have quarterLe : comparison.gap / 4 ≤ comparison.gap / 2 + comparison.gap / 4 := by
      simpa only [Fraction.Field.zero_add] using add
    exact lt_of_le_of_lt quarterLe (Bounds.Quarter.half_add_quarter_lt comparison.positive)
  have impossible := (comparison.lower firstPossible secondPossible).trans upper
  exact (not_lt_of_ge impossible) smaller

/-- No strict real-coordinate comparison can relate a coherent channel to itself. -/
theorem not_self (input : CoherentNamed) : ¬ Nonempty (Strict input input) := by
  intro existsGap
  cases existsGap with
  | intro comparison => exact comparison.false_of_self

/-- Opposite strict real-coordinate gaps between the same original channels are impossible. -/
theorem not_reverse {first second : CoherentNamed} (forward : Strict first second) :
    ¬ Nonempty (Strict second first) := by
  intro existsReverse
  cases existsReverse with
  | intro reverse => exact (forward.trans reverse).false_of_self

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Negating both original channels reverses their strict real-coordinate order.

The same positive gap and original operand states are retained. Each
negated candidate carries the source candidate that supplied its negation.
-/
@[expose] def reverseNeg {first second : CoherentNamed} (original : Strict first second) :
    Strict second.neg first.neg where
  firstState := original.secondState
  firstPersists := by
    intro value possible
    change ∃ source : Canonical, second.name.process.Possible original.secondState source ∧ value = -source at possible
    obtain ⟨source, present, equal⟩ := possible
    change ∃ source : Canonical, second.name.process.Possible second.name.state source ∧ value = -source
    exact ⟨source, original.secondPersists present, equal⟩
  secondState := original.firstState
  secondPersists := by
    intro value possible
    change ∃ source : Canonical, first.name.process.Possible original.firstState source ∧ value = -source at possible
    obtain ⟨source, present, equal⟩ := possible
    change ∃ source : Canonical, first.name.process.Possible first.name.state source ∧ value = -source
    exact ⟨source, original.firstPersists present, equal⟩
  gap := original.gap
  positive := original.positive
  lower := by
    intro x y firstPossible secondPossible
    change ∃ source : Canonical, second.name.process.Possible original.secondState source ∧ x = -source at firstPossible
    change ∃ source : Canonical, first.name.process.Possible original.firstState source ∧ y = -source at secondPossible
    obtain ⟨right, rightPossible, rfl⟩ := firstPossible
    obtain ⟨left, leftPossible, rfl⟩ := secondPossible
    have bound := original.lower leftPossible rightPossible
    calc
      original.gap ≤ right.re - left.re := bound
      _ = (-left).re - (-right).re := by
        change right.re - left.re = -left.re - -right.re
        ring1

/-- Reversal by negation retains both original states and the same positive gap. -/
theorem reverseNeg_readback {first second : CoherentNamed} (original : Strict first second) :
    original.reverseNeg.firstState = original.secondState ∧
      original.reverseNeg.secondState = original.firstState ∧ original.reverseNeg.gap = original.gap :=
  ⟨rfl, rfl, rfl⟩

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

namespace Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence.Observation (Request)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_antitone)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)

/-- The squared semantic allowance paying one quarter of a positive strict gap. -/
@[expose] def samplingBudget (gap : Rational) : Rational := (gap / 4) ^ 2 / 8

/-- A positive strict gap gives a positive sampling budget. -/
theorem samplingBudget_positive {gap : Rational} (positive : 0 < gap) : 0 < samplingBudget gap :=
  Bounds.Quarter.eighth_pos (Arithmetic.pow_pos_direct (Bounds.Quarter.quarter_pos positive) 2)

/-- Compute the original channel's finite sampling floor for a semantic allowance. -/
@[expose] def samplingFloor (channel : CoherentNamed) (target : Rational) : Nat :=
  Search.firstQuarterBelow 1 0 (channel.coherent.accuracyRequest target)

/-- Every sample at or after the computed floor pays the requested semantic allowance. -/
theorem samplingFloor_allowance (channel : CoherentNamed) (target : Rational) (positive : 0 < target)
    (index : Nat) (later : samplingFloor channel target ≤ index) :
    channel.coherent.allowance (Process.Sampling.stateAt channel.name.process channel.name.state index) < target := by
  have requestPositive := channel.coherent.accuracyRequest_pos positive
  have found := Search.firstQuarterBelow_accurate 1 (by decide) 0
    (channel.coherent.accuracyRequest target) requestPositive
  have smaller := (quarterRadius_antitone (by decide) later).trans_lt found
  change Process.Sampling.refinementTarget index < channel.coherent.accuracyRequest target at smaller
  exact channel.coherent.stateAt_allowance_lt channel.name.state index target positive smaller

/-- A paid based reading and an original sample beyond the floor differ by at most one quarter-gap. -/
private theorem sample_close (channel : CoherentNamed) (state : channel.name.process.State)
    (gap : Rational) (positive : 0 < gap)
    (request : Request (channel.based state) (samplingBudget gap))
    (index : Nat) (later : samplingFloor channel (samplingBudget gap) ≤ index) :
    ((Name.Sampling.approximation channel.name).sample index).re - request.reading.value.re ≤ gap / 4 ∧
      -(gap / 4) ≤ ((Name.Sampling.approximation channel.name).sample index).re - request.reading.value.re := by
  have paid := samplingFloor_allowance channel (samplingBudget gap) (samplingBudget_positive positive) index later
  have requestPaid : channel.coherent.allowance request.reading.state.source < samplingBudget gap :=
    request.allowance_lt
  have close := channel.coherent.possible_close
    (Process.Sampling.witnessAt_possible channel.name.process channel.name.state index)
    request.reading.possible
  have square : (((Name.Sampling.approximation channel.name).sample index).re -
      request.reading.value.re) ^ 2 ≤ (gap / 4) ^ 2 := by
    calc
      _ ≤ normSq ((Name.Sampling.approximation channel.name).sample index - request.reading.value) :=
        Coordinates.re_sub_sq_le_basic_normSq _ _
      _ ≤ 4 * (channel.coherent.allowance
            (Process.Sampling.stateAt channel.name.process channel.name.state index) +
          channel.coherent.allowance request.reading.state.source) := close
      _ ≤ 4 * (samplingBudget gap + samplingBudget gap) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct paid.le requestPaid.le) (by decide)
      _ = (gap / 4) ^ 2 := Bounds.Quarter.eight_eighths _
  let signed := Bounds.Square.signed_bounds_of_sq_le_sq (Bounds.Quarter.quarter_pos positive).le square
  exact ⟨signed.2, signed.1⟩

set_option genInjectivity false in
/-- The actual two paid comparison-state requests and original sampling floors for a strict gap.

Both finite requests retain their selected original states and semantic
accuracy. Every pair of original named samples beyond the stored floors has
real-coordinate gap at least half the original positive rational gap.
-/
structure PaidReadings {first second : CoherentNamed} (strict : Strict first second) where
  /-- The original first comparison state receives the retained finite request. -/
  firstRequest : Request (first.based strict.firstState) (samplingBudget strict.gap)
  /-- The first request is computed at the original selected state. -/
  firstRequest_eq : firstRequest = Request.build (first.based strict.firstState)
    (samplingBudget strict.gap) (samplingBudget_positive strict.positive)
  /-- The original second comparison state receives the retained finite request. -/
  secondRequest : Request (second.based strict.secondState) (samplingBudget strict.gap)
  /-- The second request is computed at the original selected state. -/
  secondRequest_eq : secondRequest = Request.build (second.based strict.secondState)
    (samplingBudget strict.gap) (samplingBudget_positive strict.positive)
  /-- The actual first original-name sample floor. -/
  firstFloor : Nat
  /-- The first floor is computed from the first original coherence certificate. -/
  firstFloor_eq : firstFloor = samplingFloor first (samplingBudget strict.gap)
  /-- The actual second original-name sample floor. -/
  secondFloor : Nat
  /-- The second floor is computed from the second original coherence certificate. -/
  secondFloor_eq : secondFloor = samplingFloor second (samplingBudget strict.gap)
  /-- Every pair of later original samples exposes at least half the original positive gap. -/
  separated : ∀ firstIndex secondIndex, firstFloor ≤ firstIndex → secondFloor ≤ secondIndex →
    strict.gap / 2 ≤ ((Name.Sampling.approximation second.name).sample secondIndex).re -
      ((Name.Sampling.approximation first.name).sample firstIndex).re

constructive_injectivity PaidReadings

/-- Compute finite requests and original sampling floors that expose the strict separation. -/
def paidReadings {first second : CoherentNamed} (strict : Strict first second) : PaidReadings strict := by
  let target := samplingBudget strict.gap
  have positive : 0 < target := samplingBudget_positive strict.positive
  let firstRequest := Request.build (first.based strict.firstState) target positive
  let secondRequest := Request.build (second.based strict.secondState) target positive
  let firstFloor := samplingFloor first target
  let secondFloor := samplingFloor second target
  refine ⟨firstRequest, rfl, secondRequest, rfl, firstFloor, rfl, secondFloor, rfl, ?_⟩
  intro firstIndex secondIndex firstLater secondLater
  have firstPossible : first.name.process.Possible strict.firstState firstRequest.reading.value :=
    firstRequest.reading.state.persists firstRequest.reading.possible
  have secondPossible : second.name.process.Possible strict.secondState secondRequest.reading.value :=
    secondRequest.reading.state.persists secondRequest.reading.possible
  have originalGap := strict.lower firstPossible secondPossible
  have firstClose := sample_close first strict.firstState strict.gap strict.positive firstRequest firstIndex firstLater
  have secondClose := sample_close second strict.secondState strict.gap strict.positive
    secondRequest secondIndex secondLater
  have combined := Arithmetic.add_le_add_direct
    (Arithmetic.sub_le_sub_direct originalGap firstClose.1) secondClose.2
  have halves : strict.gap / 2 + strict.gap / 2 = strict.gap := by
    calc
      _ = (strict.gap / 2) * 2 := by ring1
      _ = strict.gap := Bounds.Quarter.half_mul_two strict.gap
  calc
    strict.gap / 2 = (strict.gap / 2 + strict.gap / 2) - strict.gap / 2 := by ring1
    _ = strict.gap - strict.gap / 2 := by rewrite [halves]; rfl
    _ = strict.gap - (strict.gap / 4 + strict.gap / 4) := by
      rewrite [Bounds.Quarter.two_quarters]; rfl
    _ = (strict.gap - strict.gap / 4) + -(strict.gap / 4) := by ring1
    _ ≤ _ := combined
    _ = ((Name.Sampling.approximation second.name).sample secondIndex).re -
        ((Name.Sampling.approximation first.name).sample firstIndex).re := by ring1

end Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict

end
