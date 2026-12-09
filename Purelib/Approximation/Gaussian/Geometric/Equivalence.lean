module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
public import Purelib.Approximation.Gaussian.Sequence.Equivalence
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Fraction

/-!
# Operational comparison from geometric sample residuals

An explicit geometrically shrinking distance between corresponding samples
compares both original finite-request approximations. A common retained
index controls independent later readings through the second stream's
original movement bound, without selecting a completed value.
-/

public section

namespace Purelib.Approximation.Gaussian.Geometric.GeometricApproximation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Nat
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Rational.Geometric

/-- Interchange the middle entries of a scalar difference of differences. -/
private theorem sub_sub_interchange (first second third fourth : Gaussian.Basic.Canonical) :
    (first - second) - (third - fourth) = (first - third) - (second - fourth) := by ring1

/-- Canonical geometric resampling retains operational agreement with the same original input name. -/
@[expose] def ofNamed_equivalent (input : Name.Basic.Named) :
    NamedEquivalent (GeometricApproximation.ofNamed input).toApproximation.toNamed input :=
  ((Sequence.Name.Equivalence.named_toSamplingNamed input).trans
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq
        (Name.Sampling.approximation input) (GeometricApproximation.ofNamed input).toApproximation
        (by intro index; rfl)))).symm

/-- Compare a retained geometric sampler with the original name it samples.

The supplied sampler is the actual value produced from the name. Its
complete readback transports each sample equality, so the comparison
consumes that sampler without constructing another geometric sampler.
-/
def ofNamed_equivalent_of_value (input : Name.Basic.Named)
    (output : {value : GeometricApproximation // value = GeometricApproximation.ofNamed input}) :
    NamedEquivalent output.val.toApproximation.toNamed input :=
  ((Sequence.Name.Equivalence.named_toSamplingNamed input).trans
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq
        (Name.Sampling.approximation input) output.val.toApproximation (by
          intro index
          exact (congrArg (fun value : GeometricApproximation => value.sample index) output.property).symm)))).symm

/-- An operational comparison of emitted names compares their original geometric sample programs.

The two canonical sampling comparisons retain the original approximation
owners and transport the supplied named comparison back to their samples.
-/
@[expose] def equivalent_of_named (first second : GeometricApproximation)
    (equivalent : NamedEquivalent first.toApproximation.toNamed second.toApproximation.toNamed) :
    Equivalent first.toApproximation second.toApproximation :=
  Equivalent.trans (Equivalent.symm (Equivalent.toNamed_sampling first.toApproximation))
    (Equivalent.trans equivalent (Equivalent.toNamed_sampling second.toApproximation))

/-- Subtracting the same exact Gaussian constant preserves a retained geometric comparison.

Both displayed comparison indices and start bounds are reused. Cancellation
of the shared constant leaves the original scalar sample-distance bound.
-/
@[expose] def sub_exact_equivalent (first second : GeometricApproximation)
    (constant : Gaussian.Basic.Canonical)
    (equivalent : Equivalent first.toApproximation second.toApproximation) :
    Equivalent (first.sub (GeometricApproximation.exact constant)).toApproximation
      (second.sub (GeometricApproximation.exact constant)).toApproximation where
  compare := by
    intro firstStart secondStart target positive
    let comparison := equivalent.compare firstStart secondStart target positive
    exact
      { leftIndex := comparison.leftIndex
        rightIndex := comparison.rightIndex
        left_ge := comparison.left_ge
        right_ge := comparison.right_ge
        close := by
          intro firstLater secondLater firstOrder secondOrder
          change Gaussian.Norm.Basic.normSq
            ((first.sample firstLater - constant) - (second.sample secondLater - constant)) < target
          have scalar : (first.sample firstLater - constant) - (second.sample secondLater - constant) =
              first.sample firstLater - second.sample secondLater := by ring1
          rw [scalar]
          exact comparison.close firstOrder secondOrder }

/-- Subtracting operationally equivalent geometric operands preserves both original synchronized difference programs.

The two operand comparisons pay separate quarter-tolerance budgets. Their
computed maximum indices retain both starting bounds and cover independent
later readings of the actual difference streams.
-/
def sub_equivalent (firstLeft secondLeft firstRight secondRight : GeometricApproximation)
    (left : Equivalent firstLeft.toApproximation secondLeft.toApproximation)
    (right : Equivalent firstRight.toApproximation secondRight.toApproximation) :
    Equivalent (firstLeft.sub firstRight).toApproximation (secondLeft.sub secondRight).toApproximation where
  compare := by
    intro firstStart secondStart target positive
    let allowance := target / 4
    have allowancePositive : 0 < allowance := Fraction.Order.Field.div_pos_direct positive (by decide)
    let leftComparison := left.compare firstStart secondStart allowance allowancePositive
    let rightComparison := right.compare firstStart secondStart allowance allowancePositive
    refine
      { leftIndex := max leftComparison.leftIndex rightComparison.leftIndex
        rightIndex := max leftComparison.rightIndex rightComparison.rightIndex
        left_ge := leftComparison.left_ge.trans (Order.le_max_left _ _)
        right_ge := leftComparison.right_ge.trans (Order.le_max_left _ _)
        close := ?_ }
    intro firstLater secondLater firstOrder secondOrder
    have leftClose := leftComparison.close ((Order.le_max_left _ _).trans firstOrder)
      ((Order.le_max_left _ _).trans secondOrder)
    have rightClose := rightComparison.close ((Order.le_max_right _ _).trans firstOrder)
      ((Order.le_max_right _ _).trans secondOrder)
    change Gaussian.Norm.Basic.normSq
      ((firstLeft.sample firstLater - firstRight.sample firstLater) -
        (secondLeft.sample secondLater - secondRight.sample secondLater)) < target
    rw [sub_sub_interchange]
    have scalarTarget : 2 * (allowance + allowance) = target := by
      calc
        _ = (target / 4) * 4 := by dsimp only [allowance]; ring1
        _ = target := Fraction.Field.div_mul_cancel_of_ne target 4 (by decide)
    exact (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans_lt
      ((Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
        (Order.Arithmetic.add_lt_add_direct leftClose rightClose)).trans_eq scalarTarget)

/-- Two independent later readings of the same geometric stream have one common finite movement bound. -/
theorem samples_sub_le (source : GeometricApproximation) {floor first second : Nat}
    (firstOrder : floor ≤ first) (secondOrder : floor ≤ second) :
    Gaussian.Norm.Basic.normSq (source.sample first - source.sample second) ≤
      4 * quarterRadius source.errorScale floor := by
  have reverse : Gaussian.Norm.Basic.normSq (source.sample floor - source.sample second) ≤
      quarterRadius source.errorScale floor := by
    have difference : source.sample floor - source.sample second = -(source.sample second - source.sample floor) :=
      by ring1
    rw [difference, Gaussian.Norm.Basic.normSq_neg]
    exact source.later_close secondOrder
  exact ((Gaussian.Norm.Bounds.normSq_sub_le_via _ _ _).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct (source.later_close firstOrder) reverse) (by decide))).trans_eq
        (by ring1)

/-- One common reading bounds every pair of later samples of two original geometric streams.

The retained movement scales pay the two independent later indices.
Equality at the single displayed floor supplies this finite bound; it
does not assert operational equivalence at arbitrary tolerances.
-/
theorem samples_sub_le_of_sample_eq (first second : GeometricApproximation) {floor leftLater rightLater : Nat}
    (same : first.sample floor = second.sample floor)
    (leftOrder : floor ≤ leftLater) (rightOrder : floor ≤ rightLater) :
    Gaussian.Norm.Basic.normSq (first.sample leftLater - second.sample rightLater) ≤
      quarterRadius (2 * (first.errorScale + second.errorScale)) floor := by
  have reverse : Gaussian.Norm.Basic.normSq (first.sample floor - second.sample rightLater) ≤
      quarterRadius second.errorScale floor := by
    rewrite [same, Gaussian.Norm.Bounds.normSq_sub_symm]
    exact second.later_close rightOrder
  have bound := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (first.sample leftLater) (first.sample floor) (second.sample rightLater)).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct (first.later_close leftOrder) reverse) (by decide))
  have scale : 2 * (quarterRadius first.errorScale floor + quarterRadius second.errorScale floor) =
      quarterRadius (2 * (first.errorScale + second.errorScale)) floor := by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1
  exact bound.trans_eq scale

/-- Construct one paid finite comparison from a common reading of the original geometric streams.

The supplied floor pays this particular squared tolerance through both
retained movement scales. The returned indices also respect the two
requested starts and compare every independent later reading.
-/
def comparison_of_sample_eq (first second : GeometricApproximation) (floor leftStart rightStart : Nat)
    (target : Fraction.Rational) (same : first.sample floor = second.sample floor)
    (accurate : quarterRadius (2 * (first.errorScale + second.errorScale)) floor < target) :
    Comparison first.toApproximation second.toApproximation leftStart rightStart target where
  leftIndex := max floor leftStart
  rightIndex := max floor rightStart
  left_ge := Order.le_max_right _ _
  right_ge := Order.le_max_right _ _
  close := fun leftOrder rightOrder =>
    (samples_sub_le_of_sample_eq first second same
      ((Order.le_max_left _ _).trans leftOrder) ((Order.le_max_left _ _).trans rightOrder)).trans_lt accurate

/-- Pay a finite comparison using a retained upper bound on the first stream's movement scale.

The common reading and paid stage concern the same two original sample
programs. Replacing the first scale by its retained upper bound changes
only the tolerance payment; the original comparison keeps both requested
starts and every independent later reading.
-/
def comparison_of_sample_eq_of_errorScale_le (first second : GeometricApproximation)
    (scale : Fraction.Rational) (bounded : first.errorScale ≤ scale)
    (floor leftStart rightStart : Nat) (target : Fraction.Rational)
    (same : first.sample floor = second.sample floor)
    (accurate : quarterRadius (2 * (scale + second.errorScale)) floor < target) :
    Comparison first.toApproximation second.toApproximation leftStart rightStart target :=
  comparison_of_sample_eq first second floor leftStart rightStart target same
    ((quarterRadius_scale_mono
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Order.Arithmetic.add_le_add_direct bounded (Fraction.Order.Basic.le_refl second.errorScale))
        (show (0 : Fraction.Rational) ≤ 2 by decide)) floor).trans_lt accurate)

/-- An eventual equal-index distance bound compares the independent tails of the original samplers.

Only the second stream pays for moving between indices. The first sampler needs no geometric rate.
-/
def equivalent_of_eventual_close (first : Sequence.ApproximationData) (second : GeometricApproximation)
    (close : ∀ target : Fraction.Rational, 0 < target →
      {floor : Nat // ∀ n, floor ≤ n → Gaussian.Norm.Basic.normSq (first.sample n - second.sample n) < target}) :
    Equivalent first second.toApproximation where
  compare := by
    intro leftStart rightStart target positive
    let tolerance := target / 10
    have ht : 0 < tolerance := Order.Field.div_pos_direct positive (by decide)
    let residual := close tolerance ht
    let floor := Search.firstQuarterBelow second.errorScale rightStart tolerance
    have paid := Search.firstQuarterBelow_accurate second.errorScale second.errorScale_nonneg rightStart tolerance ht
    refine ⟨max leftStart (max residual.val floor), floor, Order.le_max_left _ _,
      Search.firstQuarterBelow_ge .., ?_⟩
    intro i j hi hj
    have later := (Order.le_max_right leftStart (max residual.val floor)).trans hi
    have hiFloor := (Order.le_max_right residual.val floor).trans later
    have drift := (second.samples_sub_le hiFloor hj).trans_lt
      (Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide) paid)
    have difference := Gaussian.Norm.Bounds.normSq_sub_le_via (first.sample i) (second.sample i) (second.sample j)
    exact (difference.trans_lt (Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide)
      (Order.Arithmetic.add_lt_add_direct (residual.property i ((Order.le_max_left _ _).trans later)) drift))).trans_eq
      ((by ring1 : 2 * (tolerance + 4 * tolerance) = tolerance * 10).trans
        (Fraction.Field.div_mul_cancel_of_ne target 10 (by decide)))

/-- A geometrically shrinking scalar sample residual compares both original finite-request approximations.

The supplied residual refers to the same index in both retained streams.
The comparison keeps both requested starts and uses the second stream's
movement certificate to cover independently supplied later indices.
-/
@[expose] def equivalent_of_residual (first second : GeometricApproximation) (scale : Fraction.Rational)
    (nonnegative : 0 ≤ scale)
    (residual : ∀ index, Gaussian.Norm.Basic.normSq (first.sample index - second.sample index) ≤
      quarterRadius scale index) : Equivalent first.toApproximation second.toApproximation where
  compare := by
    intro firstStart secondStart target positive
    let combined := 2 * (scale + 4 * second.errorScale)
    have tailNonnegative : 0 ≤ 4 * second.errorScale := Order.Arithmetic.mul_nonneg_direct
      (show (0 : Fraction.Rational) ≤ 4 by decide) second.errorScale_nonneg
    have sumNonnegative : 0 ≤ scale + 4 * second.errorScale :=
      (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct nonnegative tailNonnegative)
    have combinedNonnegative : 0 ≤ combined := Order.Arithmetic.mul_nonneg_direct
      (show (0 : Fraction.Rational) ≤ 2 by decide) sumNonnegative
    let floor := Search.firstQuarterBelow combined (max firstStart secondStart) target
    have accurate := Search.firstQuarterBelow_accurate combined combinedNonnegative
      (max firstStart secondStart) target positive
    have extended := Search.firstQuarterBelow_ge combined (max firstStart secondStart) target
    exact
      { leftIndex := floor
        rightIndex := floor
        left_ge := (Order.le_max_left firstStart secondStart).trans extended
        right_ge := (Order.le_max_right firstStart secondStart).trans extended
        close := by
          intro firstLater secondLater firstOrder secondOrder
          have atFirst := (residual firstLater).trans
            (quarterRadius_antitone nonnegative firstOrder)
          have between := second.samples_sub_le firstOrder secondOrder
          have bound := (Gaussian.Norm.Bounds.normSq_sub_le_via
            (first.sample firstLater) (second.sample firstLater) (second.sample secondLater)).trans
              (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
                (Order.Arithmetic.add_le_add_direct atFirst between) (by decide))
          have scalar : 2 * (quarterRadius scale floor +
              4 * quarterRadius second.errorScale floor) = quarterRadius combined floor := by
            rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
            ring1
          exact (bound.trans_eq scalar).trans_lt accurate }

end Purelib.Approximation.Gaussian.Geometric.GeometricApproximation
