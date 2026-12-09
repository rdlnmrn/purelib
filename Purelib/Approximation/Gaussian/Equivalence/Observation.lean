module

public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Sequence
public import Purelib.Approximation.Gaussian.Process.Observation
public import Purelib.Approximation.Gaussian.Name.Coherent.Based
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Approximation.Gaussian.Name.Coherent.Request
import Purelib.Approximation.Gaussian.Process.Based
import Purelib.Approximation.Gaussian.Enclosure.Ball.Distance
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Division.Cancellation
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Retained observations and original operational comparisons

Retained finite observations extend original operational sample comparisons
to their actual possible candidates using the same cached witnesses and
spreads. Retained readings keep their original named processes, states and
visible radii. Their based views and computed tail comparison preserve both
input observations and supply the actual sample caches used by each bound.
-/

public section

namespace Purelib.Approximation.Gaussian.Equivalence.Comparison

open Purelib
open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction

variable {left right : Named} {leftStart rightStart : Nat} {target : Fraction.Rational}

/-- Every candidate of the exact retained right observation pays its spread against the original left sample. -/
theorem candidate_right_distance_le
    (comparison : Comparison (Name.Sampling.approximation left) (Name.Sampling.approximation right)
      leftStart rightStart target)
    {leftIndex rightIndex : Nat} (leftAfter : comparison.leftIndex ≤ leftIndex)
    (rightAfter : comparison.rightIndex ≤ rightIndex)
    (observed : Approximation.Observation Canonical (fun first last => Norm.Basic.normSq (first - last)))
    (cache : observed = right.process.observation
      (Process.Sampling.stateAt right.process right.state rightIndex))
    {candidate : Canonical} (possible : observed.Possible candidate) :
    Norm.Basic.normSq (candidate - (Name.Sampling.approximation left).sample leftIndex) ≤
      2 * (observed.spread + target) := by
  have witness : observed.witness = (Name.Sampling.approximation right).sample rightIndex := by
    rewrite [cache]
    rfl
  have spread := observed.pairwise possible observed.witness_possible
  have close := comparison.close leftAfter rightAfter
  rewrite [Norm.Bounds.normSq_sub_symm] at close
  have error : candidate - (Name.Sampling.approximation left).sample leftIndex =
      (candidate - observed.witness) +
        (observed.witness - (Name.Sampling.approximation left).sample leftIndex) := by ring1
  rewrite [error]
  exact (Norm.Bounds.normSq_add_le_two _ _).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct spread (by rewrite [witness]; exact close.le))
      (by decide +kernel : (0 : Fraction.Rational) ≤ 2))

/-- Every candidate of the exact retained left observation pays its spread against the original right sample. -/
theorem candidate_left_distance_le
    (comparison : Comparison (Name.Sampling.approximation left) (Name.Sampling.approximation right)
      leftStart rightStart target)
    {leftIndex rightIndex : Nat} (leftAfter : comparison.leftIndex ≤ leftIndex)
    (rightAfter : comparison.rightIndex ≤ rightIndex)
    (observed : Approximation.Observation Canonical (fun first last => Norm.Basic.normSq (first - last)))
    (cache : observed = left.process.observation
      (Process.Sampling.stateAt left.process left.state leftIndex))
    {candidate : Canonical} (possible : observed.Possible candidate) :
    Norm.Basic.normSq (candidate - (Name.Sampling.approximation right).sample rightIndex) ≤
      2 * (observed.spread + target) := by
  have witness : observed.witness = (Name.Sampling.approximation left).sample leftIndex := by
    rewrite [cache]
    rfl
  have spread := observed.pairwise possible observed.witness_possible
  have close := comparison.close leftAfter rightAfter
  have error : candidate - (Name.Sampling.approximation right).sample rightIndex =
      (candidate - observed.witness) +
        (observed.witness - (Name.Sampling.approximation right).sample rightIndex) := by ring1
  rewrite [error]
  exact (Norm.Bounds.normSq_add_le_two _ _).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct spread (by rewrite [witness]; exact close.le))
      (by decide +kernel : (0 : Fraction.Rational) ≤ 2))

/-- Independent candidates of both cached observations pay their separate spreads and actual comparison target. -/
theorem candidates_distance_le
    (comparison : Comparison (Name.Sampling.approximation left) (Name.Sampling.approximation right)
      leftStart rightStart target)
    {leftIndex rightIndex : Nat} (leftAfter : comparison.leftIndex ≤ leftIndex)
    (rightAfter : comparison.rightIndex ≤ rightIndex)
    (first last : Approximation.Observation Canonical (fun first last => Norm.Basic.normSq (first - last)))
    (firstCache : first = left.process.observation
      (Process.Sampling.stateAt left.process left.state leftIndex))
    (lastCache : last = right.process.observation
      (Process.Sampling.stateAt right.process right.state rightIndex))
    {firstCandidate lastCandidate : Canonical}
    (firstPossible : first.Possible firstCandidate) (lastPossible : last.Possible lastCandidate) :
    Norm.Basic.normSq (firstCandidate - lastCandidate) ≤
      2 * (first.spread + 2 * (last.spread + target)) := by
  have witness : first.witness = (Name.Sampling.approximation left).sample leftIndex := by
    rewrite [firstCache]
    rfl
  have firstBound := first.pairwise firstPossible first.witness_possible
  rewrite [witness] at firstBound
  have lastBound := comparison.candidate_right_distance_le leftAfter rightAfter last lastCache lastPossible
  rewrite [Norm.Bounds.normSq_sub_symm] at lastBound
  exact (Norm.Bounds.normSq_sub_le_via firstCandidate
    ((Name.Sampling.approximation left).sample leftIndex) lastCandidate).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct firstBound lastBound)
        (by decide +kernel : (0 : Fraction.Rational) ≤ 2))

end Purelib.Approximation.Gaussian.Equivalence.Comparison

namespace Purelib.Approximation.Gaussian.Equivalence.Observation

open Purelib.Approximation.Rational.Geometric

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction

/-- An actual finite possible reading and cached visible radius at an original named-process state. -/
structure Reading (original : CoherentNamed) where
  /-- The actual state of the original retained process. -/
  state : original.name.process.State
  /-- The actual original Gaussian reading at this state. -/
  value : Canonical
  /-- The reading is possible at that exact original state. -/
  possible : original.name.process.Possible state value
  /-- The cached visible squared radius of that same state. -/
  radius : Rational
  /-- The cached radius belongs to the exact original state and process. -/
  radius_eq : radius = (original.name.process.ball state).radiusSq

constructive_injectivity Reading

namespace Reading

/-- Retain an actual original reading and compute its visible state radius once. -/
@[expose] def retain (original : CoherentNamed) (state : original.name.process.State) (value : Canonical)
    (possible : original.name.process.Possible state value) : Reading original :=
  ⟨state, value, possible, (original.name.process.ball state).radiusSq, rfl⟩

/-- Adopt the original state, witness and radius from a complete cached process observation.

The supplied ball and possible witness are used directly. No process
refinement, ball callback or witness callback is executed by this view.
-/
@[expose] def ofObservation (original : CoherentNamed) (state : original.name.process.State)
    (observation : Process.Observation original.name.process state) : Reading original :=
  ⟨state, observation.witness.val, observation.witness.property, observation.ball.radiusSq,
    congrArg Enclosure.Ball.radiusSq observation.ballEq⟩

/-- Every original possible reading is the complete original retain construction at its own supplied state and value. -/
theorem eq_retain {original : CoherentNamed} (reading : Reading original) :
    reading = retain original reading.state reading.value reading.possible := by
  cases reading with
  | mk state value possible radius radiusEq =>
      cases radiusEq
      rfl

/-- The cached radius of an actual original process state is nonnegative. -/
theorem radius_nonnegative {original : CoherentNamed} (reading : Reading original) : 0 ≤ reading.radius := by
  rewrite [reading.radius_eq]
  exact (original.name.process.ball reading.state).radiusSq_nonneg

/-- The actual two operand readings at one original sum state and their exact sum value.

The two complete readings keep their own original coherent names. Their
state identities point to the two literal components of the supplied sum
reading, and their values add to that same retained sum value.
-/
abbrev SumParts (left right : CoherentNamed) (sum : Reading (left.add right)) :=
  { readings : Reading left × Reading right //
    readings.1.state = sum.state.1 ∧ readings.2.state = sum.state.2 ∧
      sum.value = readings.1.value + readings.2.value }

/-- An actual original reading is close to every original sample whose semantic request is sufficiently small.

The reading and sample remain possible at their actual original states.
Both semantic allowances are paid independently; no visible-radius bound
is substituted for the process's semantic allowance.
-/
theorem sample_distance_le {original : CoherentNamed} {target : Rational}
    (reading : Reading original) (positive : 0 < target)
    (paidReading : original.coherent.allowance reading.state < target) (index : Nat)
    (small : Process.Sampling.refinementTarget index < original.coherent.accuracyRequest target) :
    Norm.Basic.normSq (reading.value - (Name.Sampling.approximation original.name).sample index) ≤
      8 * target := by
  have late := original.coherent.stateAt_allowance_lt original.name.state index target positive small
  have close := original.coherent.possible_close reading.possible
    (Process.Sampling.witnessAt_possible original.name.process original.name.state index)
  have paid := Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 4)
    (Order.Arithmetic.add_lt_add_direct paidReading late)
  have grouped : (4 : Rational) * (target + target) = 8 * target := by ring1
  exact close.trans (paid.le.trans_eq grouped)

/-- An actual finite comparison controls two independently paid original readings.

The retained comparison may include a nonzero spatial error. Explicit
finite searches place both original samples beyond its selected indices
and pay both semantic allowances before the three-leg distance bound.
-/
theorem distance_le {left right : CoherentNamed} {leftTarget rightTarget target : Rational}
    (first : Reading left) (last : Reading right)
    (firstPositive : 0 < leftTarget) (lastPositive : 0 < rightTarget)
    (firstPaid : left.coherent.allowance first.state < leftTarget)
    (lastPaid : right.coherent.allowance last.state < rightTarget) {leftStart rightStart : Nat}
    (comparison : Equivalence.Comparison (Name.Sampling.approximation left.name)
      (Name.Sampling.approximation right.name) leftStart rightStart target) :
    Norm.Basic.normSq (first.value - last.value) ≤
      32 * (leftTarget + rightTarget) + 4 * target := by
  let leftIndex := Search.firstQuarterBelow 1 comparison.leftIndex
    (left.coherent.accuracyRequest leftTarget)
  let rightIndex := Search.firstQuarterBelow 1 comparison.rightIndex
    (right.coherent.accuracyRequest rightTarget)
  have leftAfter := Search.firstQuarterBelow_ge 1 comparison.leftIndex
    (left.coherent.accuracyRequest leftTarget)
  have rightAfter := Search.firstQuarterBelow_ge 1 comparison.rightIndex
    (right.coherent.accuracyRequest rightTarget)
  have leftBound := first.sample_distance_le firstPositive firstPaid leftIndex
    (Search.firstQuarterBelow_accurate 1 (by decide) comparison.leftIndex
      (left.coherent.accuracyRequest leftTarget) (left.coherent.accuracyRequest_pos firstPositive))
  have rightBound := last.sample_distance_le lastPositive lastPaid rightIndex
    (Search.firstQuarterBelow_accurate 1 (by decide) comparison.rightIndex
      (right.coherent.accuracyRequest rightTarget) (right.coherent.accuracyRequest_pos lastPositive))
  let leftSample := (Name.Sampling.approximation left.name).sample leftIndex
  let rightSample := (Name.Sampling.approximation right.name).sample rightIndex
  have middle := (comparison.close leftAfter rightAfter).le
  have decomposition : first.value - last.value =
      (first.value - leftSample) + ((leftSample - rightSample) + (rightSample - last.value)) := by
    ring1
  have lastBound : Norm.Basic.normSq (rightSample - last.value) ≤ 8 * rightTarget := by
    rewrite [Norm.Bounds.normSq_sub_symm]
    exact rightBound
  have inner := (Norm.Bounds.normSq_add_le_two (leftSample - rightSample)
    (rightSample - last.value)).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct middle lastBound) (by decide))
  have outer := (Norm.Bounds.normSq_add_le_two (first.value - leftSample)
    ((leftSample - rightSample) + (rightSample - last.value))).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct leftBound inner) (by decide))
  have firstScaled : (16 : Rational) * leftTarget ≤ 32 * leftTarget :=
    Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 16) (n := 32) (by decide)) firstPositive.le
  rewrite [decomposition]
  calc
    _ ≤ 2 * (8 * leftTarget + 2 * (target + 8 * rightTarget)) := outer
    _ = 16 * leftTarget + (32 * rightTarget + 4 * target) := by ring1
    _ ≤ 32 * leftTarget + (32 * rightTarget + 4 * target) :=
      Order.Arithmetic.add_le_add_direct firstScaled (Order.Basic.le_refl _)
    _ = _ := by ring1

/-- Readings on equivalent names differ by at most 32 times their two actual squared allowances.

For any positive rational slack the equivalence supplies a finite comparison. Taking
one sixty-eighth of that slack pays both allowance requests and the comparison error.
-/
theorem distance_le_of_equivalent {left right : CoherentNamed} (first : Reading left) (last : Reading right)
    (agreement : NamedEquivalent left.name right.name) :
    Norm.Basic.normSq (first.value - last.value) ≤
      32 * (left.coherent.allowance first.state + right.coherent.allowance last.state) := by
  apply Norm.SharpTriangle.rat_le_of_forall_add_pos
  intro slack positive
  let delta := slack / 68
  have hd : 0 < delta := Order.Field.div_pos_direct positive
    (Fraction.Cast.Order.natCast_pos_direct (n := 68) (by decide))
  have enlarge (a : Rational) : a < a + delta := by
    calc
      a = a + 0 := by ring1
      _ < a + delta := Order.Arithmetic.add_lt_add_left_direct hd a
  let l := left.coherent.allowance first.state
  let r := right.coherent.allowance last.state
  have paid := first.distance_le last
    ((left.coherent.allowance_nonneg _).trans_lt (enlarge l))
    ((right.coherent.allowance_nonneg _).trans_lt (enlarge r)) (enlarge l) (enlarge r)
    (agreement.compare 0 0 delta hd)
  exact paid.trans_eq (calc
    32 * ((l + delta) + (r + delta)) + 4 * delta = 32 * (l + r) + delta * 68 := by ring1
    _ = _ := congrArg (fun z => 32 * (l + r) + z) (Fraction.Field.div_mul_cancel_of_ne slack 68
      (Fraction.Cast.Order.natCast_pos_direct (n := 68) (by decide)).ne'))

/-- A paid reading of an exact scalar product is bounded by an actual finite comparison of its retained factor.

The same original factor comparison is multiplied by the displayed scalar.
The supplied reading pays its own semantic allowance, and the exact zero
reading supplies the other endpoint without another process refinement.
The bound keeps the input comparison's nonzero error explicitly.
-/
theorem mul_zero_normSq_le (coefficient : Canonical) (value : CoherentNamed)
    (reading : Reading ((CoherentNamed.Coherence.exact coefficient).mul value))
    {target : Rational} (positive : 0 < target)
    (paidReading : ((CoherentNamed.Coherence.exact coefficient).mul value).coherent.allowance reading.state < target)
    (upper : Rational)
    (comparison : Equivalence.Comparison (Name.Sampling.approximation value.name)
      (Name.Sampling.approximation (CoherentNamed.Coherence.exact 0).name) 0 0 (upper + target)) :
    Norm.Basic.normSq reading.value ≤
      64 * target + 4 * (4 * (Norm.Basic.normSq coefficient * (upper + target)) + target) := by
  let zero := Reading.retain (CoherentNamed.Coherence.exact 0)
    (CoherentNamed.Coherence.exact 0).name.state 0 rfl
  have zeroPaid : (CoherentNamed.Coherence.exact 0).coherent.allowance zero.state < target := positive
  let multiplied := Name.Coherent.Arithmetic.Product.Congruence.compare_exact_mul_zero
    coefficient value comparison 0 target positive
  have paid := reading.distance_le zero positive positive paidReading zeroPaid multiplied
  change Norm.Basic.normSq (reading.value - 0) ≤
    32 * (target + target) + 4 * (4 * (Norm.Basic.normSq coefficient * (upper + target)) + target) at paid
  rewrite [Data.Gaussian.Basic.sub_zero] at paid
  have grouped : (32 : Rational) * (target + target) = 64 * target := by ring1
  rewrite [grouped] at paid
  exact paid

/-- Multiply one actual retained reading by an exact scalar without refining its state.

The product keeps the supplied right state and its possible value. Its
left state is the original terminating scalar state. Its exact visible
product radius consumes the supplied cached right radius without reading
that original process ball again.
-/
def exact_mul {original : CoherentNamed} (reading : Reading original) (coefficient : Canonical) :
    Reading ((CoherentNamed.Coherence.exact coefficient).mul original) := by
  refine ⟨((CoherentNamed.Coherence.exact coefficient).name.state, reading.state),
    coefficient * reading.value, ⟨coefficient, reading.value, rfl, reading.possible, rfl⟩,
    4 * (Norm.Basic.normSq coefficient * reading.radius), ?_⟩
  change _ = 4 * ((0 : Rational) * Norm.Basic.normSq (original.name.process.ball reading.state).center +
    Norm.Basic.normSq coefficient * (original.name.process.ball reading.state).radiusSq) +
      2 * (0 * (original.name.process.ball reading.state).radiusSq)
  rewrite [← reading.radius_eq]
  ring1

/-- Exact scalar multiplication retains the actual supplied whole right state. -/
theorem exact_mul_state {original : CoherentNamed} (reading : Reading original) (coefficient : Canonical) :
    (reading.exact_mul coefficient).state =
      ((CoherentNamed.Coherence.exact coefficient).name.state, reading.state) := by
  unfold exact_mul
  rfl

/-- Exact scalar multiplication reads the actual supplied value without another witness selection. -/
theorem exact_mul_value {original : CoherentNamed} (reading : Reading original) (coefficient : Canonical) :
    (reading.exact_mul coefficient).value = coefficient * reading.value := by
  unfold exact_mul
  rfl

/-- The original exact scalar-product radius consumes the supplied cached right radius. -/
theorem exact_mul_radius {original : CoherentNamed} (reading : Reading original) (coefficient : Canonical) :
    (reading.exact_mul coefficient).radius = 4 * (Norm.Basic.normSq coefficient * reading.radius) := by
  unfold exact_mul
  rfl

/-- The cached scalar product is the complete original paired-state retained reading, including its exact radius. -/
theorem exact_mul_retain {original : CoherentNamed} (reading : Reading original) (coefficient : Canonical) :
    reading.exact_mul coefficient =
      retain ((CoherentNamed.Coherence.exact coefficient).mul original)
        ((CoherentNamed.Coherence.exact coefficient).name.state, reading.state) (coefficient * reading.value)
        ⟨coefficient, reading.value, rfl, reading.possible, rfl⟩ := by
  exact (reading.exact_mul coefficient).eq_retain

/-- The original product coherence has its actual scalar specialization at the unchanged retained right state. -/
theorem exact_mul_allowance {original : CoherentNamed} (reading : Reading original) (coefficient : Canonical) :
    ((CoherentNamed.Coherence.exact coefficient).mul original).coherent.allowance
      (reading.exact_mul coefficient).state =
        4 * (original.coherent.allowance reading.state * original.coherent.allowance reading.state +
          Norm.Basic.normSq coefficient * original.coherent.allowance reading.state) := by
  change Process.Coherence.Basic.Coherent.productAllowance (Norm.Basic.normSq coefficient)
    original.name.process.centerBound 0 (original.coherent.allowance reading.state) = _
  unfold Process.Coherence.Basic.Coherent.productAllowance Process.Coherence.Basic.Coherent.productBase
  ring1

/-- A common finite scalar ceiling pays every exact product of the same retained reading.

The original right allowance is paid below one and below the displayed
positive target divided by the actual ceiling. The full original product
allowance, including its quadratic term, is bounded without refinement.
-/
theorem exact_mul_paid {original : CoherentNamed} (reading : Reading original) (coefficient : Canonical)
    {upper budget target : Rational} (ceiling : Norm.Basic.normSq coefficient ≤ upper)
    (paid : original.coherent.allowance reading.state < budget) (unit : budget ≤ 1)
    (payment : budget * (4 * (1 + upper)) < target) :
    ((CoherentNamed.Coherence.exact coefficient).mul original).coherent.allowance
      (reading.exact_mul coefficient).state < target := by
  let value := original.coherent.allowance reading.state
  have nonnegative : 0 ≤ value := original.coherent.allowance_nonneg reading.state
  have square := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (paid.le.trans unit) nonnegative
  rewrite [Fraction.Field.one_mul] at square
  have product := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct ceiling nonnegative
  have added := Order.Arithmetic.add_le_add_direct square product
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct added (by decide : (0 : Rational) ≤ 4)
  have upperNonnegative : 0 ≤ upper := (Norm.Basic.normSq_nonneg coefficient).trans ceiling
  have factorPositive : 0 < 4 * (1 + upper) := Order.Arithmetic.mul_pos_direct (by decide)
    (Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) upperNonnegative)
  have last := Order.Arithmetic.mul_lt_mul_of_pos_right_direct paid factorPositive
  rewrite [exact_mul_allowance]
  have grouped : 4 * (value + upper * value) = value * (4 * (1 + upper)) := by ring1
  exact (scaled.trans_eq grouped).trans_lt (last.trans payment)

/-- An actual guarded constant-numerator quotient is close to that scalar times one supplied reciprocal reading.

The same original denominator and apartness guard appear on both sides.
Original quotient cancellation factors the scalar operationally; both
actual semantic allowances and the comparison accuracy are paid separately.
The supplied reciprocal reading is consumed without another request.
-/
theorem exact_div_distance_le (coefficient : Canonical) (denominator : CoherentNamed)
    (apart : Name.Basic.Named.Apart denominator.name)
    (reading : Reading (CoherentNamed.div (CoherentNamed.Coherence.exact coefficient) denominator apart))
    (reciprocal : Reading (CoherentNamed.div (CoherentNamed.Coherence.exact 1) denominator apart))
    {sourceTarget productTarget accuracy : Rational} (sourcePositive : 0 < sourceTarget)
    (productPositive : 0 < productTarget) (accuracyPositive : 0 < accuracy)
    (sourcePaid : (CoherentNamed.div (CoherentNamed.Coherence.exact coefficient) denominator apart).coherent.allowance
      reading.state < sourceTarget)
    (productPaid : ((CoherentNamed.Coherence.exact coefficient).mul
      (CoherentNamed.div (CoherentNamed.Coherence.exact 1) denominator apart)).coherent.allowance
        (reciprocal.exact_mul coefficient).state < productTarget) :
    Norm.Basic.normSq (reading.value - coefficient * reciprocal.value) ≤
      32 * (sourceTarget + productTarget) + 4 * accuracy := by
  let scalar := CoherentNamed.Coherence.exact coefficient
  let one := CoherentNamed.Coherence.exact 1
  have remove := Name.Coherent.Division.Equivalence.coherentDiv_respects
    (scalar.mul one) scalar denominator denominator apart apart
    (Arithmetic.Mul.coherentMul_one_right scalar) (Equivalence.NamedEquivalent.refl _)
  have factored := remove.symm.trans (Division.Cancellation.coherentDiv_mul_left scalar one denominator apart)
  let comparison := factored.compare 0 0 accuracy accuracyPositive
  have estimate := reading.distance_le (reciprocal.exact_mul coefficient)
    sourcePositive productPositive sourcePaid productPaid comparison
  rewrite [exact_mul_value] at estimate
  exact estimate

/-- Add the actual two original readings, retaining their paired state and cached radius. -/
@[expose] def add {left right : CoherentNamed} (first : Reading left) (last : Reading right) :
    Reading (left.add right) :=
  ⟨(first.state, last.state), first.value + last.value,
    ⟨first.value, last.value, first.possible, last.possible, rfl⟩,
    2 * (first.radius + last.radius),
    congrArg₂ (fun a b : Rational => 2 * (a + b)) first.radius_eq last.radius_eq⟩

/-- The sum at the original paired state retains twice the two semantic allowances. -/
theorem add_allowance {left right : CoherentNamed} (first : Reading left) (last : Reading right) :
    (left.add right).coherent.allowance (first.add last).state =
      2 * (left.coherent.allowance first.state + right.coherent.allowance last.state) := rfl

end Reading

/-- Two actual original readings with their own semantic allowances and a paid squared distance. -/
structure PaidPair (left right : CoherentNamed) (target : Rational) where
  /-- The first original reading. -/
  first : Reading left
  /-- The last original reading. -/
  last : Reading right
  /-- The first original process's semantic allowance attains the request. -/
  first_paid : left.coherent.allowance first.state < target
  /-- The last original process's semantic allowance attains the request. -/
  last_paid : right.coherent.allowance last.state < target
  /-- The exact squared distance between the two actual readings. -/
  distance : Rational
  /-- The recorded distance is that of the two original observations. -/
  distance_eq : distance = Norm.Basic.normSq (first.value - last.value)
  /-- The displayed distance attains the requested allowance. -/
  distance_paid : distance < target

/-- Sum two original paid pairs while keeping the given original component observations. -/
def PaidPair.add {left right extraLeft extraRight : CoherentNamed} {firstTarget lastTarget : Rational}
    (first : PaidPair left right firstTarget) (last : PaidPair extraLeft extraRight lastTarget) :
    PaidPair (left.add extraLeft) (right.add extraRight) (2 * (firstTarget + lastTarget)) := by
  let firstSum := first.first.add last.first
  let lastSum := first.last.add last.last
  have firstPaid : (left.add extraLeft).coherent.allowance firstSum.state < 2 * (firstTarget + lastTarget) := by
    rw [Reading.add_allowance]
    exact Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel)
      (Order.Arithmetic.add_lt_add_direct first.first_paid last.first_paid)
  have lastPaid : (right.add extraRight).coherent.allowance lastSum.state < 2 * (firstTarget + lastTarget) := by
    rw [Reading.add_allowance]
    exact Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel)
      (Order.Arithmetic.add_lt_add_direct first.last_paid last.last_paid)
  let diff := Norm.Basic.normSq (firstSum.value - lastSum.value)
  have exactSum : firstSum.value - lastSum.value =
      (first.first.value - first.last.value) + (last.first.value - last.last.value) := by
    change (_ + _) - (_ + _) = _
    ring1
  have bound : diff ≤ 2 * (first.distance + last.distance) := by
    dsimp only [diff]
    rw [exactSum, first.distance_eq, last.distance_eq]
    exact Norm.Bounds.normSq_add_le_two _ _
  exact ⟨firstSum, lastSum, firstPaid, lastPaid, diff, rfl, bound.trans_lt
    (Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel)
      (Order.Arithmetic.add_lt_add_direct first.distance_paid last.distance_paid))⟩

/-- The summed pair reads the exact sums of the two original component values. -/
theorem PaidPair.add_values {left right extraLeft extraRight : CoherentNamed} {firstTarget lastTarget : Rational}
    (first : PaidPair left right firstTarget) (last : PaidPair extraLeft extraRight lastTarget) :
    (first.add last).first.value = first.first.value + last.first.value ∧
      (first.add last).last.value = first.last.value + last.last.value := ⟨rfl, rfl⟩

/-- Enlarge a paid pair's target, retaining its same original states and exactly the same distance. -/
def PaidPair.weaken {left right : CoherentNamed} {first last : Rational}
    (value : PaidPair left right first) (bound : first ≤ last) : PaidPair left right last :=
  ⟨value.first, value.last, value.first_paid.trans_le bound, value.last_paid.trans_le bound,
    value.distance, value.distance_eq, value.distance_paid.trans_le bound⟩

/-- An enlarged target keeps both complete original process readings. -/
theorem PaidPair.weaken_readings {left right : CoherentNamed} {first last : Rational}
    (value : PaidPair left right first) (bound : first ≤ last) :
    (value.weaken bound).first = value.first ∧ (value.weaken bound).last = value.last := ⟨rfl, rfl⟩

/-- Arbitrarily accurate paid original readings induce an operational comparison of the two original processes.

Each positive request pays one original observation per process. Canonical
sample depths meet both original starts and each process's own semantic
accuracy controller. Coherence compares every later sample to the same
retained observation, so the computed indices bound the whole two tails.
-/
def PaidPair.equivalent {left right : CoherentNamed}
    (produce : ∀ target, 0 < target → Nonempty (PaidPair left right target)) :
    NamedEquivalent left.name right.name := by
  constructor
  intro leftStart rightStart target positive
  let allowance := target / 64
  have allowancePositive : 0 < allowance :=
    Fraction.Order.Field.div_pos_direct positive (by decide +kernel)
  let leftSelection := Search.Selection.build 1 (by decide +kernel) leftStart
    (left.coherent.accuracyRequest allowance) (left.coherent.accuracyRequest_pos allowancePositive)
  let rightSelection := Search.Selection.build 1 (by decide +kernel) rightStart
    (right.coherent.accuracyRequest allowance) (right.coherent.accuracyRequest_pos allowancePositive)
  refine ⟨leftSelection.stage, rightSelection.stage, leftSelection.lower, rightSelection.lower, ?_⟩
  intro leftIndex rightIndex leftLater rightLater
  obtain ⟨saved⟩ := produce allowance allowancePositive
  let a := (Name.Sampling.approximation left.name).sample leftIndex
  let b := saved.first.value
  let c := saved.last.value
  let d := (Name.Sampling.approximation right.name).sample rightIndex
  have first : Norm.Basic.normSq (a - b) ≤ 8 * allowance := by
    rw [Norm.Bounds.normSq_sub_symm]
    exact saved.first.sample_distance_le allowancePositive saved.first_paid leftIndex
      (leftSelection.later_accurate leftLater)
  have last : Norm.Basic.normSq (c - d) ≤ 8 * allowance :=
    saved.last.sample_distance_le allowancePositive saved.last_paid rightIndex
      (rightSelection.later_accurate rightLater)
  have middle : Norm.Basic.normSq (b - c) < allowance := saved.distance_eq.symm.trans_lt saved.distance_paid
  have rightGap : Norm.Basic.normSq (b - d) ≤ 2 * (allowance + 8 * allowance) :=
    (Norm.Bounds.normSq_sub_le_via b c d).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct middle.le last) (by decide +kernel))
  change Norm.Basic.normSq (a - d) < target
  calc
    _ ≤ 2 * (Norm.Basic.normSq (a - b) + Norm.Basic.normSq (b - d)) := Norm.Bounds.normSq_sub_le_via _ _ _
    _ ≤ 2 * (8 * allowance + 2 * (allowance + 8 * allowance)) :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct first rightGap) (by decide +kernel)
    _ = allowance * 52 := by ring1
    _ < allowance * 64 := Order.Arithmetic.mul_lt_mul_of_pos_left_direct allowancePositive (by decide +kernel)
    _ = target := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)

/-- A paid finite reading request on one original coherent named process.

The actual original state is refined once at the retained common visible
and semantic request. The reading and its radius consume that same state
and its actual finite witness. -/
structure Request (original : CoherentNamed) (target : Rational) where
  /-- The original named owner retained as executable data. -/
  owner : CoherentNamed
  /-- The retained owner is the original request input. -/
  owner_eq : owner = original
  /-- The original requested visible radius is positive. -/
  positive : 0 < target
  /-- The cached common visible and semantic request. -/
  tolerance : Rational
  /-- The tolerance belongs to the original coherent request procedure. -/
  tolerance_eq : tolerance = Name.Coherent.Request.channelTarget original target
  /-- The cached original request tolerance is positive. -/
  tolerance_positive : 0 < tolerance
  /-- The actual original state selected by the retained request. -/
  reading : Reading original
  /-- The reading uses the actual original process refinement. -/
  state_eq : reading.state = original.name.process.refine original.name.state tolerance tolerance_positive
  /-- The cached value is the actual witness at that same original state. -/
  value_eq : reading.value = (original.name.process.witness reading.state).val
  /-- The actual original requested reading's visible radius pays the request. -/
  radius_lt : reading.radius < target

constructive_injectivity Request

namespace Request

/-- Transport the same whole original paid Request along an exact equality of its displayed targets. -/
@[expose] def transportTarget {original : CoherentNamed} {first last : Rational}
    (request : Request original first) (same : first = last) : Request original last :=
  Eq.mp (congrArg (Request original) same) request

/-- Equal-target transport preserves the complete original supplied Request and all its retained fields. -/
theorem transportTarget_heq {original : CoherentNamed} {first last : Rational}
    (request : Request original first) (same : first = last) : HEq (request.transportTarget same) request := by
  unfold transportTarget
  exact cast_heq _ _

/-- Transporting a Request to its own target retains that same whole original supplied Request literally. -/
theorem transportTarget_self {original : CoherentNamed} {target : Rational} (request : Request original target) :
    request.transportTarget rfl = request :=
  (rfl)

/-- Exact target transport reads the same original retained whole reading and state. -/
theorem transportTarget_reading {original : CoherentNamed} {first last : Rational}
    (request : Request original first) (same : first = last) : (request.transportTarget same).reading =
      request.reading := by
  cases same
  rfl

/-- Refine one original state and materialize its same-state reading together with retained executable data.

The materializer must return the original finite witness value at that
state. The actual reading and payload are evaluated together once; all
request fields consume that same materialized reading.
-/
@[inline] private def materialize (original : CoherentNamed) (target : Rational) (positive : 0 < target)
    (Payload : Reading original → Type)
    (retain : (state : original.name.process.State) →
      (reading : Reading original) ×
        { _payload : Payload reading //
          reading.state = state ∧ reading.value = (original.name.process.witness reading.state).val }) :
    (request : Request original target) × Payload request.reading := by
  let tolerance := Name.Coherent.Request.channelTarget original target
  have tolerancePositive := Name.Coherent.Request.channelTarget_pos original positive
  let state := original.name.process.refine original.name.state tolerance tolerancePositive
  let retained := retain state
  let reading := retained.1
  have accurate := original.name.process.accurate original.name.state tolerance tolerancePositive
  have paid : reading.radius < target := by
    rewrite [reading.radius_eq, retained.2.property.1]
    exact accurate.trans (Name.Coherent.Request.channelTarget_lt_target original positive)
  exact ⟨⟨original, rfl, positive, tolerance, rfl, tolerancePositive, reading,
    retained.2.property.1, retained.2.property.2, paid⟩, retained.2.val⟩

/-- Refine once and read the actual witness through a certified reader at the selected original state.

The reader supplies the same original witness pointwise. The common tolerance,
selected state and visible radius still come from the same materializer. -/
def buildWithWitness (original : CoherentNamed) (target : Rational) (positive : 0 < target)
    (read : (state : original.name.process.State) →
      {value : Canonical // value = (original.name.process.witness state).val}) :
    Request original target :=
  (materialize original target positive (fun _ => Unit) (fun state =>
    let value := read state
    have possible := value.property.symm ▸ (original.name.process.witness state).property
    let reading := Reading.retain original state value.val possible
    ⟨reading, ⟨(), rfl, value.property⟩⟩)).1

/-- Refine one original named state and retain its actual finite possible reading and paid radius. -/
def build (original : CoherentNamed) (target : Rational) (positive : 0 < target) : Request original target :=
  buildWithWitness original target positive (fun state => ⟨(original.name.process.witness state).val, rfl⟩)

/-- A certified reader preserves the complete original request and reading. -/
theorem buildWithWitness_eq (original : CoherentNamed) (target : Rational) (positive : 0 < target)
    (read : (state : original.name.process.State) →
      {value : Canonical // value = (original.name.process.witness state).val}) :
    buildWithWitness original target positive read = build original target positive := by
  let tolerance := Name.Coherent.Request.channelTarget original target
  let state := original.name.process.refine original.name.state tolerance
    (Name.Coherent.Request.channelTarget_pos original positive)
  let assemble (value : {value : Canonical // value = (original.name.process.witness state).val}) :
      Request original target :=
    let reading := Reading.retain original state value.val
      (value.property.symm ▸ (original.name.process.witness state).property)
    have accurate := original.name.process.accurate original.name.state tolerance
      (Name.Coherent.Request.channelTarget_pos original positive)
    ⟨original, rfl, positive, tolerance, rfl, Name.Coherent.Request.channelTarget_pos original positive,
      reading, rfl, value.property,
      accurate.trans (Name.Coherent.Request.channelTarget_lt_target original positive)⟩
  change assemble (read state) = assemble ⟨(original.name.process.witness state).val, rfl⟩
  exact congrArg assemble (Subtype.ext (read state).property)

/-- Refine an original sequence-backed name and read its selected sample only once.

The selected sequence index, sample and scalar radius are the same as in
`build`. Reading the scalar radius directly avoids rebuilding the original
sample center through the process ball callback.
-/
def buildApproximation (approximation : Sequence.ApproximationData) (target : Rational) (positive : 0 < target) :
    Request (CoherentNamed.ofApproximation approximation) target :=
  let original := CoherentNamed.ofApproximation approximation
  (materialize original target positive (fun _ => Unit) (fun state =>
    let index : Nat := state
    let reading : Reading original :=
      ⟨state, approximation.sample index, approximation.sample_possible index, approximation.radiusSq index, rfl⟩
    ⟨reading, ⟨(), rfl, rfl⟩⟩)).1

/-- The sequence specialization preserves the complete original request and selected reading. -/
theorem buildApproximation_eq (approximation : Sequence.ApproximationData) (target : Rational)
    (positive : 0 < target) :
    buildApproximation approximation target positive =
      build (CoherentNamed.ofApproximation approximation) target positive := (rfl)

/-- Refine an original request and retain the complete observation used by its reading.

The single refinement supplies both the paid request and its dependent process
observation. The reading consumes that observation's actual cached ball and
witness, including their original state identities.
-/
def buildObserved (original : CoherentNamed) (target : Rational) (positive : 0 < target) :
    (request : Request original target) ×
      { observed : Process.Observation original.name.process request.reading.state //
        request.reading = Reading.ofObservation original request.reading.state observed } :=
  materialize original target positive
    (fun reading => { observed : Process.Observation original.name.process reading.state //
      reading = Reading.ofObservation original reading.state observed }) (fun state => by
        let observed := Process.Observation.build original.name.process state
        let reading := Reading.ofObservation original state observed
        have valueEq : reading.value = (original.name.process.witness reading.state).val :=
          congrArg Subtype.val observed.witnessEq
        exact ⟨reading, ⟨⟨observed, rfl⟩, rfl, valueEq⟩⟩)

/-- Refine the original sum once and retain its two actual operand readings from that same paired state.

Each original operand witness and visible radius is computed once. The
saved sum reading uses those same values and radii, while the payload keeps
both full readings, their original states and their literal sum identity.
-/
def buildSum (left right : CoherentNamed) (target : Rational) (positive : 0 < target) :
    (request : Request (left.add right) target) × Reading.SumParts left right request.reading :=
  materialize (left.add right) target positive (Reading.SumParts left right) (fun state => by
    let firstWitness := left.name.process.witness state.1
    let lastWitness := right.name.process.witness state.2
    let first := Reading.retain left state.1 firstWitness.val firstWitness.property
    let last := Reading.retain right state.2 lastWitness.val lastWitness.property
    let sum := first.add last
    exact ⟨sum, ⟨⟨⟨first, last⟩, rfl, rfl, rfl⟩, rfl, rfl⟩⟩)

/-- Retaining the original operand readings preserves the complete original sum request. -/
theorem buildSum_request (left right : CoherentNamed) (target : Rational) (positive : 0 < target) :
    (buildSum left right target positive).1 = build (left.add right) target positive := by
  unfold buildSum build materialize
  rfl

/-- The same retained paid request also meets its original semantic allowance target. -/
theorem allowance_lt {original : CoherentNamed} {target : Rational} (request : Request original target) :
    original.coherent.allowance request.reading.state < target := by
  rewrite [request.state_eq]
  apply original.coherent.refine_accurate original.name.state target request.positive
    request.tolerance request.tolerance_positive
  rewrite [request.tolerance_eq]
  exact Name.Coherent.Request.channelTarget_lt_allowanceRequest original request.positive

/-- A paid original reading is close to every original sample whose semantic request is sufficiently small.

The retained original request supplies its actual reading and semantic
allowance. The sample pays its own original semantic allowance separately.
-/
theorem sample_distance_le {original : CoherentNamed} {target : Rational}
    (request : Request original target) (index : Nat)
    (small : Process.Sampling.refinementTarget index < original.coherent.accuracyRequest target) :
    Norm.Basic.normSq (request.reading.value - (Name.Sampling.approximation original.name).sample index) ≤
      8 * target :=
  request.reading.sample_distance_le request.positive request.allowance_lt index small

/-- An actual finite comparison controls two independently paid original readings.

The original requests supply their own actual readings and semantic
allowances. The finite comparison retains its independent selected starts
and nonzero operational error target.
-/
theorem distance_le {left right : CoherentNamed} {leftTarget rightTarget target : Rational}
    (first : Request left leftTarget) (last : Request right rightTarget) {leftStart rightStart : Nat}
    (comparison : Equivalence.Comparison (Name.Sampling.approximation left.name)
      (Name.Sampling.approximation right.name) leftStart rightStart target) :
    Norm.Basic.normSq (first.reading.value - last.reading.value) ≤
      32 * (leftTarget + rightTarget) + 4 * target :=
  first.reading.distance_le last.reading first.positive last.positive first.allowance_lt last.allowance_lt comparison

end Request

/-- Request two actual semantically paid original readings from an existing operational comparison. -/
def PaidPair.request {left right : CoherentNamed} (equivalent : NamedEquivalent left.name right.name)
    (target : Rational) (positive : 0 < target) : PaidPair left right target := by
  let portion := target / 128
  have portionPositive : 0 < portion := Fraction.Order.Field.div_pos_direct positive (by decide +kernel)
  let first := Request.build left portion portionPositive
  let last := Request.build right portion portionPositive
  let tail := equivalent.compare 0 0 (target / 16) (Fraction.Order.Field.div_pos_direct positive (by decide +kernel))
  let distance := Norm.Basic.normSq (first.reading.value - last.reading.value)
  have bounded := first.reading.distance_le last.reading portionPositive portionPositive first.allowance_lt
    last.allowance_lt tail
  have paid : distance < target := by
    calc
      _ ≤ 32 * (portion + portion) + 4 * (target / 16) := bounded
      _ = target * (32 * ((128 : Rational)⁻¹ + (128 : Rational)⁻¹) + 4 * (16 : Rational)⁻¹) := by
        dsimp only [portion]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = target * (3 / 4) := congrArg (fun scale : Rational => target * scale) (by decide +kernel)
      _ < target * 1 := Order.Arithmetic.mul_lt_mul_of_pos_left_direct positive (by decide +kernel)
      _ = _ := Fraction.Field.mul_one_direct _
  have portionLe : portion ≤ target := by
    change target / 128 ≤ target
    rw [Fraction.Field.div_eq_mul_inv_direct]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel) positive.le).trans_eq
      (Fraction.Field.mul_one_direct _)
  exact ⟨first.reading, last.reading, first.allowance_lt.trans_le portionLe, last.allowance_lt.trans_le portionLe,
    distance, rfl, paid⟩

/-- Pay an original reading against its operationally equivalent exact Gaussian value.

The original process is refined once, and the returned value is its
actual witness at that state. The exact side already has zero allowance.
A later sampling comparison is used only to prove the distance at the
original requested tolerance.
-/
def PaidPair.requestExact {left : CoherentNamed} (value : Canonical)
    (equivalent : NamedEquivalent left.name (CoherentNamed.Coherence.exact value).name)
    (target : Rational) (positive : 0 < target) : PaidPair left (CoherentNamed.Coherence.exact value) target := by
  let portion := target / 8
  let lateTarget := target / 64
  let comparisonTarget := target / 32
  have portionPositive : 0 < portion := Order.Field.div_pos_direct positive (by decide)
  have latePositive : 0 < lateTarget := Order.Field.div_pos_direct positive (by decide +kernel)
  have comparisonPositive : 0 < comparisonTarget := Order.Field.div_pos_direct positive (by decide +kernel)
  let first := Request.build left portion portionPositive
  let exactName := CoherentNamed.Coherence.exact value
  let last := Reading.retain exactName exactName.name.state value rfl
  let compared := equivalent.compare 0 0 comparisonTarget comparisonPositive
  let accuracy := left.coherent.accuracyRequest lateTarget
  let index := Search.firstQuarterBelow 1 compared.leftIndex accuracy
  have indexAfter := Search.firstQuarterBelow_ge 1 compared.leftIndex accuracy
  have indexAccurate := Search.firstQuarterBelow_accurate 1 (by decide) compared.leftIndex accuracy
    (left.coherent.accuracyRequest_pos latePositive)
  have latePaid := left.coherent.stateAt_allowance_lt left.name.state index lateTarget latePositive indexAccurate
  let sample := (Name.Sampling.approximation left.name).sample index
  have firstGap : Norm.Basic.normSq (first.reading.value - sample) ≤ target * (9 / 16) := by
    have close := left.coherent.possible_close first.reading.possible
      (Process.Sampling.witnessAt_possible left.name.process left.name.state index)
    have bound := Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 4)
      (Order.Arithmetic.add_lt_add_direct first.allowance_lt latePaid)
    exact close.trans (bound.le.trans_eq (show (4 : Rational) * (portion + lateTarget) = target * (9 / 16) by
      dsimp only [portion, lateTarget]
      calc
        _ = target * (4 * ((8 : Rational)⁻¹ + (64 : Rational)⁻¹)) := by
          rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          ring1
        _ = _ := congrArg (fun scale : Rational => target * scale) (by decide +kernel)))
  have lastGap : Norm.Basic.normSq (sample - value) ≤ target * (32 : Rational)⁻¹ := by
    have comparedAt := (compared.close indexAfter (Nat.le_refl compared.rightIndex)).le
    change Norm.Basic.normSq (sample - (Name.Sampling.approximation exactName.name).sample compared.rightIndex) ≤
      comparisonTarget at comparedAt
    have exactAt : (Name.Sampling.approximation exactName.name).sample compared.rightIndex = value := rfl
    rewrite [exactAt] at comparedAt
    exact comparedAt.trans_eq (Fraction.Field.div_eq_mul_inv_direct _ _)
  have portionLe : portion ≤ target := by
    change target / 8 ≤ target
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide +kernel) positive.le).trans_eq
      (Fraction.Field.mul_one_direct _)
  refine ⟨first.reading, last, first.allowance_lt.trans_le portionLe, positive,
    Norm.Basic.normSq (first.reading.value - last.value), rfl, ?_⟩
  change Norm.Basic.normSq (first.reading.value - value) < target
  have difference : first.reading.value - value = (first.reading.value - sample) + (sample - value) := by ring1
  rewrite [difference]
  have weighted := Norm.Bounds.normSq_add_le_weighted (1 / 4) (by decide)
    (first.reading.value - sample) (sample - value)
  have scaled := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct firstGap (by decide : (0 : Rational) ≤ 1 / 4 + 1))
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct lastGap (by decide : (0 : Rational) ≤ (1 / 4 + 1) / (1 / 4)))
  apply (weighted.trans (scaled.trans_eq ?_)).trans_lt
    ((Order.Arithmetic.mul_lt_mul_of_pos_left_direct positive (by decide +kernel : (55 / 64 : Rational) < 1)).trans_eq
      (Fraction.Field.mul_one_direct _))
  calc
    _ = target * ((1 / 4 + 1) * (9 / 16) + ((1 / 4 + 1) / (1 / 4)) * (32 : Rational)⁻¹) := by ring1
    _ = target * (55 / 64) := congrArg (fun scale : Rational => target * scale) (by decide +kernel)

namespace Reading.SumParts

/-- Each actual operand state's semantic allowance is bounded by its original sum allowance. -/
private theorem operand_allowances {left right : CoherentNamed}
    (sum : Reading (left.add right)) (parts : Reading.SumParts left right sum) :
    left.coherent.allowance parts.val.1.state ≤ (left.add right).coherent.allowance sum.state ∧
      right.coherent.allowance parts.val.2.state ≤ (left.add right).coherent.allowance sum.state := by
  let first := left.coherent.allowance sum.state.1
  let last := right.coherent.allowance sum.state.2
  have firstNonnegative : 0 ≤ first := left.coherent.allowance_nonneg _
  have lastNonnegative : 0 ≤ last := right.coherent.allowance_nonneg _
  have sumNonnegative := Order.Arithmetic.add_le_add_direct firstNonnegative lastNonnegative
  rewrite [Fraction.Field.zero_add] at sumNonnegative
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (by decide : (1 : Rational) ≤ 2) sumNonnegative
  rewrite [Fraction.Field.one_mul] at scaled
  have firstBound := Order.Arithmetic.add_le_add_direct (Order.Basic.le_refl first) lastNonnegative
  rewrite [Fraction.Field.add_comm first 0, Fraction.Field.zero_add] at firstBound
  have lastBound := Order.Arithmetic.add_le_add_direct firstNonnegative (Order.Basic.le_refl last)
  rewrite [Fraction.Field.zero_add] at lastBound
  constructor
  · rewrite [parts.property.1]
    exact firstBound.trans scaled
  · rewrite [parts.property.2.1]
    exact lastBound.trans scaled

/-- The left retained operand meets the semantic target paid by the same actual original sum request. -/
theorem left_allowance_lt {left right : CoherentNamed} {target : Rational}
    {request : Request (left.add right) target} (parts : Reading.SumParts left right request.reading) :
    left.coherent.allowance parts.val.1.state < target :=
  (operand_allowances request.reading parts).1.trans_lt request.allowance_lt

/-- The right retained operand meets the semantic target paid by the same actual original sum request. -/
theorem right_allowance_lt {left right : CoherentNamed} {target : Rational}
    {request : Request (left.add right) target} (parts : Reading.SumParts left right request.reading) :
    right.coherent.allowance parts.val.2.state < target :=
  (operand_allowances request.reading parts).2.trans_lt request.allowance_lt

/-- The visible radius of the left actual operand is bounded by its own paid semantic allowance. -/
theorem left_radius_lt {left right : CoherentNamed} {target : Rational}
    {request : Request (left.add right) target} (parts : Reading.SumParts left right request.reading) :
    parts.val.1.radius < target := by
  rewrite [parts.val.1.radius_eq]
  exact (left.coherent.ball_radius_le _).trans_lt (left_allowance_lt parts)

/-- The visible radius of the right actual operand is bounded by its own paid semantic allowance. -/
theorem right_radius_lt {left right : CoherentNamed} {target : Rational}
    {request : Request (left.add right) target} (parts : Reading.SumParts left right request.reading) :
    parts.val.2.radius < target := by
  rewrite [parts.val.2.radius_eq]
  exact (right.coherent.ball_radius_le _).trans_lt (right_allowance_lt parts)

end Reading.SumParts

/-- One retained input side of an observation comparison, with its owner, reading and based future view. -/
structure ComparisonSide {original : CoherentNamed} (reading : Reading original) where
  /-- The original observation, including its actual state, reading and radius cache. -/
  observation : Reading original
  /-- The retained observation is the original input observation. -/
  observation_eq : observation = reading
  /-- The original named owner as executable data. -/
  owner : CoherentNamed
  /-- The retained owner is the original input owner. -/
  owner_eq : owner = original
  /-- The cached refinement-future view of its actual original observation state. -/
  based : CoherentNamed
  /-- The view is based at the exact original observation state. -/
  based_eq : based = original.based reading.state

constructive_injectivity ComparisonSide

/-- One deferred sample cache linked to a retained based view and selected tail index. -/
structure ComparisonSample (based : CoherentNamed) (index : Nat) where
  /-- The deferred cache of the sample at the actual selected comparison index. -/
  cache : Thunk Canonical
  /-- The deferred sample comes from that same original based view and retained index. -/
  cache_eq : cache.get = (Name.Sampling.approximation based.name).sample index

constructive_injectivity ComparisonSample

/-- Retained finite tail comparison of two based views together with deferred caches of both selected samples. -/
structure ComparisonTail (leftBased rightBased : CoherentNamed) (target : Rational) where
  /-- The actual retained finite tail comparison of these same based views. -/
  comparison : Equivalence.Comparison (Name.Sampling.approximation leftBased.name)
    (Name.Sampling.approximation rightBased.name) 0 0 target
  /-- The deferred left sample cache at the selected left comparison index. -/
  leftSample : ComparisonSample leftBased comparison.leftIndex
  /-- The deferred right sample cache at the selected right comparison index. -/
  rightSample : ComparisonSample rightBased comparison.rightIndex

constructive_injectivity ComparisonTail

/-- A cached finite operational comparison of two original possible readings.

Both original named owners and the actual relation procedure are retained.
The two based views retain their original states, and the computed tail
comparison supplies the exact sample indices and sample readings used in
the quantitative bound on the original reading difference. -/
structure Comparison {left right : CoherentNamed} (leftReading : Reading left) (rightReading : Reading right)
    (target : Rational) where
  /-- The retained left input observation, owner and based refinement-future view. -/
  leftSide : ComparisonSide leftReading
  /-- The retained right input observation, owner and based refinement-future view. -/
  rightSide : ComparisonSide rightReading
  /-- The actual original operational relation procedure. -/
  equivalent : NamedEquivalent left.name right.name
  /-- The retained finite tail comparison and deferred sample caches for both based views. -/
  tailData : ComparisonTail leftSide.based rightSide.based target
  /-- The actual retained difference of the original two readings. -/
  residual : Canonical
  /-- The residual belongs to the original observations. -/
  residual_eq : residual = leftReading.value - rightReading.value
  /-- The cached comparison budget from the actual original radii and tail target. -/
  bound : Rational
  /-- The bound consumes the same original radii and original requested comparison target. -/
  bound_eq : bound = 16 * (leftReading.radius + rightReading.radius) + 4 * target
  /-- The actual original reading difference obeys the retained computed comparison bound. -/
  residual_le : Norm.Basic.normSq residual ≤ bound

constructive_injectivity Comparison

namespace Comparison

/-- The original left observation, including its actual state, reading and radius cache. -/
@[expose] def leftObservation {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) : Reading left :=
  comparison.leftSide.observation

/-- The retained left observation is the original input observation. -/
theorem leftObservation_eq {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    comparison.leftObservation = first :=
  comparison.leftSide.observation_eq

/-- The original right observation, including its actual state, reading and radius cache. -/
@[expose] def rightObservation {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) : Reading right :=
  comparison.rightSide.observation

/-- The retained right observation is the original input observation. -/
theorem rightObservation_eq {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    comparison.rightObservation = last :=
  comparison.rightSide.observation_eq

/-- The original left named owner as executable data. -/
@[expose] def leftOwner {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) : CoherentNamed :=
  comparison.leftSide.owner

/-- The retained left owner is the original input owner. -/
theorem leftOwner_eq {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    comparison.leftOwner = left :=
  comparison.leftSide.owner_eq

/-- The original right named owner as executable data. -/
@[expose] def rightOwner {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) : CoherentNamed :=
  comparison.rightSide.owner

/-- The retained right owner is the original input owner. -/
theorem rightOwner_eq {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    comparison.rightOwner = right :=
  comparison.rightSide.owner_eq

/-- The cached left refinement-future view of its actual original observation state. -/
@[expose] def leftBased {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) : CoherentNamed :=
  comparison.leftSide.based

/-- The left view is based at the exact original observation state. -/
theorem leftBased_eq {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    comparison.leftBased = left.based first.state :=
  comparison.leftSide.based_eq

/-- The cached right refinement-future view of its actual original observation state. -/
@[expose] def rightBased {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) : CoherentNamed :=
  comparison.rightSide.based

/-- The right view is based at the exact original observation state. -/
theorem rightBased_eq {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    comparison.rightBased = right.based last.state :=
  comparison.rightSide.based_eq

/-- The actual retained finite tail comparison of these same based views. -/
@[expose] def tail {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    Equivalence.Comparison (Name.Sampling.approximation comparison.leftBased.name)
      (Name.Sampling.approximation comparison.rightBased.name) 0 0 target :=
  comparison.tailData.comparison

/-- The deferred cache of the sample at the actual selected left comparison index. -/
@[expose] def leftSampleCache {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) : Thunk Canonical :=
  comparison.tailData.leftSample.cache

/-- The deferred left sample comes from that same original based view and retained index. -/
theorem leftSampleCache_eq {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    comparison.leftSampleCache.get =
      (Name.Sampling.approximation comparison.leftBased.name).sample comparison.tail.leftIndex :=
  comparison.tailData.leftSample.cache_eq

/-- The deferred cache of the sample at the actual selected right comparison index. -/
@[expose] def rightSampleCache {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) : Thunk Canonical :=
  comparison.tailData.rightSample.cache

/-- The deferred right sample comes from that same original based view and retained index. -/
theorem rightSampleCache_eq {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    comparison.rightSampleCache.get =
      (Name.Sampling.approximation comparison.rightBased.name).sample comparison.tail.rightIndex :=
  comparison.tailData.rightSample.cache_eq

/-- Read the exact sample at the retained left index, evaluating it once on first access. -/
@[expose] def leftSample {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) : Canonical :=
  comparison.leftSampleCache.get

/-- Read the exact sample at the retained right index, evaluating it once on first access. -/
@[expose] def rightSample {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) : Canonical :=
  comparison.rightSampleCache.get

/-- The left readback is the actual based sample at the original selected index. -/
theorem leftSample_eq {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    comparison.leftSample = (Name.Sampling.approximation comparison.leftBased.name).sample
      comparison.tail.leftIndex :=
  comparison.leftSampleCache_eq

/-- The right readback is the actual based sample at the original selected index. -/
theorem rightSample_eq {left right : CoherentNamed} {first : Reading left} {last : Reading right}
    {target : Rational} (comparison : Comparison first last target) :
    comparison.rightSample = (Name.Sampling.approximation comparison.rightBased.name).sample
      comparison.tail.rightIndex :=
  comparison.rightSampleCache_eq

/-- Both original observation radii and the actual tail target bound the unchanged original reading difference. -/
theorem reading_error_le {left right : CoherentNamed} {leftReading : Reading left}
    {rightReading : Reading right} {target : Rational} (comparison : Comparison leftReading rightReading target) :
    Norm.Basic.normSq (leftReading.value - rightReading.value) ≤
      16 * (leftReading.radius + rightReading.radius) + 4 * target := by
  have paid := comparison.residual_le
  rewrite [comparison.residual_eq, comparison.bound_eq] at paid
  exact paid

/-- Independent original reading requests pay their own state radii in the same retained finite comparison. -/
theorem requested_error_lt {left right : CoherentNamed} {leftTarget rightTarget target : Rational}
    (leftRequest : Request left leftTarget) (rightRequest : Request right rightTarget)
    (comparison : Comparison leftRequest.reading rightRequest.reading target) :
    Norm.Basic.normSq (leftRequest.reading.value - rightRequest.reading.value) <
      16 * (leftTarget + rightTarget) + 4 * target :=
  comparison.reading_error_le.trans_lt
    (Order.Arithmetic.add_lt_add_right_direct
      (Order.Arithmetic.mul_lt_mul_of_pos_left_direct
        (by decide +kernel : (0 : Rational) < 16)
        (Order.Arithmetic.add_lt_add_direct leftRequest.radius_lt rightRequest.radius_lt)) _)

/-- A sample from a based view remains possible at its original observation state. -/
private theorem based_sample_possible (original : CoherentNamed) (state : original.name.process.State)
    (index : Nat) : original.name.process.Possible state
      ((Name.Sampling.approximation (original.based state).name).sample index) :=
  Process.Based.based_initial_persists original.name.process state
    (Process.Sampling.witnessAt_possible (original.based state).name.process
      (original.based state).name.state index)

/-- The retained left comparison sample is possible in the SAME original left observation state. -/
theorem leftSample_possible {left right : CoherentNamed} {leftReading : Reading left}
    {rightReading : Reading right} {target : Rational} (comparison : Comparison leftReading rightReading target) :
    left.name.process.Possible leftReading.state comparison.leftSample := by
  let index : Nat := comparison.tail.leftIndex
  have sample : comparison.leftSample =
      (Name.Sampling.approximation (left.based leftReading.state).name).sample index :=
    comparison.leftSample_eq.trans (congrArg (fun original : CoherentNamed =>
      (Name.Sampling.approximation original.name).sample index) comparison.leftBased_eq)
  rewrite [sample]
  exact based_sample_possible left leftReading.state index

/-- The retained right comparison sample is possible in the SAME original right observation state. -/
theorem rightSample_possible {left right : CoherentNamed} {leftReading : Reading left}
    {rightReading : Reading right} {target : Rational} (comparison : Comparison leftReading rightReading target) :
    right.name.process.Possible rightReading.state comparison.rightSample := by
  let index : Nat := comparison.tail.rightIndex
  have sample : comparison.rightSample =
      (Name.Sampling.approximation (right.based rightReading.state).name).sample index :=
    comparison.rightSample_eq.trans (congrArg (fun original : CoherentNamed =>
      (Name.Sampling.approximation original.name).sample index) comparison.rightBased_eq)
  rewrite [sample]
  exact based_sample_possible right rightReading.state index

/-- The two actual selected comparison samples pay the original retained operational tail request. -/
theorem sample_distance_lt {left right : CoherentNamed} {leftReading : Reading left}
    {rightReading : Reading right} {target : Rational} (comparison : Comparison leftReading rightReading target) :
    Norm.Basic.normSq (comparison.leftSample - comparison.rightSample) < target := by
  rewrite [comparison.leftSample_eq, comparison.rightSample_eq]
  exact comparison.tail.close (Nat.le_refl _) (Nat.le_refl _)

/-- The original two state radii and actual finite tail comparison control the original reading difference. -/
private theorem reading_bound {left right : CoherentNamed} (leftReading : Reading left) (rightReading : Reading right)
    (leftSample rightSample : Canonical) (target : Rational)
    (leftPossible : left.name.process.Possible leftReading.state leftSample)
    (rightPossible : right.name.process.Possible rightReading.state rightSample)
    (close : Norm.Basic.normSq (leftSample - rightSample) < target) :
    Norm.Basic.normSq (leftReading.value - rightReading.value) ≤
      16 * (leftReading.radius + rightReading.radius) + 4 * target := by
  have leftBound := Enclosure.Ball.Distance.normSq_sub_le_four_radiusSq
    (left.name.process.possible_inside leftReading.possible) (left.name.process.possible_inside leftPossible)
  have rightBound := Enclosure.Ball.Distance.normSq_sub_le_four_radiusSq
    (right.name.process.possible_inside rightPossible) (right.name.process.possible_inside rightReading.possible)
  rewrite [← leftReading.radius_eq] at leftBound
  rewrite [← rightReading.radius_eq] at rightBound
  have decomposition : leftReading.value - rightReading.value =
      (leftReading.value - leftSample) + ((leftSample - rightSample) + (rightSample - rightReading.value)) := by ring1
  rewrite [decomposition]
  have inner := (Norm.Bounds.normSq_add_le_two _ _).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct close.le rightBound) (by decide))
  have total := (Norm.Bounds.normSq_add_le_two _ _).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct leftBound inner) (by decide))
  have upper : 8 * leftReading.radius ≤ 16 * leftReading.radius :=
    Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) leftReading.radius_nonnegative
  calc
    _ ≤ 2 * (4 * leftReading.radius + 2 * (target + 4 * rightReading.radius)) := total
    _ = 8 * leftReading.radius + (16 * rightReading.radius + 4 * target) := by ring1
    _ ≤ 16 * leftReading.radius + (16 * rightReading.radius + 4 * target) :=
      Order.Arithmetic.add_le_add_direct upper (Order.Basic.le_refl _)
    _ = _ := by ring1

/-- Retain both exact future sample computations and the original residual and comparison allowance. -/
private def ofBasedTail {left right : CoherentNamed} (leftReading : Reading left) (rightReading : Reading right)
    (equivalent : NamedEquivalent left.name right.name) (target : Rational) (leftBased rightBased : CoherentNamed)
    (leftOriginal : leftBased = left.based leftReading.state)
    (rightOriginal : rightBased = right.based rightReading.state)
    (tail : Equivalence.Comparison (Name.Sampling.approximation leftBased.name)
      (Name.Sampling.approximation rightBased.name) 0 0 target) : Comparison leftReading rightReading target := by
  let leftCache := Thunk.mk fun _ => (Name.Sampling.approximation leftBased.name).sample tail.leftIndex
  let rightCache := Thunk.mk fun _ => (Name.Sampling.approximation rightBased.name).sample tail.rightIndex
  let residual := leftReading.value - rightReading.value
  let bound := 16 * (leftReading.radius + rightReading.radius) + 4 * target
  have leftPossible : left.name.process.Possible leftReading.state leftCache.get := by
    let index : Nat := tail.leftIndex
    have same : leftCache.get = (Name.Sampling.approximation (left.based leftReading.state).name).sample index :=
      congrArg (fun owner : CoherentNamed => (Name.Sampling.approximation owner.name).sample index) leftOriginal
    rw [same]
    exact based_sample_possible left leftReading.state index
  have rightPossible : right.name.process.Possible rightReading.state rightCache.get := by
    let index : Nat := tail.rightIndex
    have same : rightCache.get = (Name.Sampling.approximation (right.based rightReading.state).name).sample index :=
      congrArg (fun owner : CoherentNamed => (Name.Sampling.approximation owner.name).sample index) rightOriginal
    rw [same]
    exact based_sample_possible right rightReading.state index
  have estimate := reading_bound leftReading rightReading leftCache.get rightCache.get target leftPossible rightPossible
    (tail.close (Nat.le_refl _) (Nat.le_refl _))
  exact ⟨⟨leftReading, rfl, left, rfl, leftBased, leftOriginal⟩,
    ⟨rightReading, rfl, right, rfl, rightBased, rightOriginal⟩,
    equivalent, ⟨tail, ⟨leftCache, rfl⟩, ⟨rightCache, rfl⟩⟩, residual, rfl, bound, rfl, estimate⟩

/-- Compute one retained finite comparison of the two actual original observations. -/
def build {left right : CoherentNamed} (leftReading : Reading left) (rightReading : Reading right)
    (equivalent : NamedEquivalent left.name right.name) (target : Rational) (positive : 0 < target) :
    Comparison leftReading rightReading target :=
  let leftBased := left.based leftReading.state
  let rightBased := right.based rightReading.state
  let basedEquivalent := (left.basedEquivalent leftReading.state).symm.trans
    (equivalent.trans (right.basedEquivalent rightReading.state))
  let tail := basedEquivalent.compare 0 0 target positive
  ofBasedTail leftReading rightReading equivalent target leftBased rightBased rfl rfl tail

/-- The two original balls and reading difference bound every pair of their based future samples. -/
@[expose] def enclosureTailBound {left right : CoherentNamed}
    (first : Reading left) (last : Reading right) : Rational :=
  8 * first.radius + 4 * Norm.Basic.normSq (first.value - last.value) + 16 * last.radius

/-- Two original possible points pay the retained observation-enclosure bound. -/
private theorem enclosure_distance_le {left right : CoherentNamed} (first : Reading left) (last : Reading right)
    (p q : Canonical) (pPossible : left.name.process.Possible first.state p)
    (qPossible : right.name.process.Possible last.state q) :
    Norm.Basic.normSq (p - q) ≤ enclosureTailBound first last := by
  have pPaid := Enclosure.Ball.Distance.normSq_sub_le_four_radiusSq
    (left.name.process.possible_inside pPossible) (left.name.process.possible_inside first.possible)
  have qPaid := Enclosure.Ball.Distance.normSq_sub_le_four_radiusSq
    (right.name.process.possible_inside last.possible) (right.name.process.possible_inside qPossible)
  rw [← first.radius_eq] at pPaid
  rw [← last.radius_eq] at qPaid
  have inner := (Norm.Bounds.normSq_add_le_two (first.value - last.value) (last.value - q)).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct
        (Order.Basic.le_refl (Norm.Basic.normSq (first.value - last.value))) qPaid) (by decide +kernel))
  have outer := (Norm.Bounds.normSq_add_le_two (p - first.value) ((first.value - last.value) + (last.value - q))).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct pPaid inner) (by decide +kernel))
  have difference : p - q = (p - first.value) + ((first.value - last.value) + (last.value - q)) := by ring1
  rw [difference]
  exact outer.trans_eq (by rw [enclosureTailBound]; ring1)

/-- Compare the original observations immediately when their saved enclosures pay the requested whole tail.

The exact based owners and operational relation are retained. Each original
future sample remains possible in its same observation ball, so zero and zero
are already valid tail indices.
-/
def buildOfEnclosures {left right : CoherentNamed} (first : Reading left) (last : Reading right)
    (equivalent : NamedEquivalent left.name right.name) (target : Rational)
    (paid : enclosureTailBound first last < target) : Comparison first last target :=
  let leftBased := left.based first.state
  let rightBased := right.based last.state
  let tail : Equivalence.Comparison (Name.Sampling.approximation leftBased.name)
      (Name.Sampling.approximation rightBased.name) 0 0 target :=
    ⟨0, 0, Nat.le_refl _, Nat.le_refl _, fun {i j} _ _ =>
      (enclosure_distance_le first last _ _ (based_sample_possible left first.state i)
        (based_sample_possible right last.state j)).trans_lt paid⟩
  ofBasedTail first last equivalent target leftBased rightBased rfl rfl tail

/-- The comparison's own retained observation values obey the same two actual request targets and accuracy budget. -/
theorem observations_distance_le {left right : CoherentNamed} {leftTarget rightTarget target : Rational}
    (first : Request left leftTarget) (last : Request right rightTarget)
    (comparison : Comparison first.reading last.reading target) :
    Norm.Basic.normSq (comparison.leftObservation.value - comparison.rightObservation.value) ≤
      16 * (leftTarget + rightTarget) + 4 * target := by
  rewrite [comparison.leftObservation_eq, comparison.rightObservation_eq]
  exact (requested_error_lt first last comparison).le

end Comparison

end Purelib.Approximation.Gaussian.Equivalence.Observation

end
