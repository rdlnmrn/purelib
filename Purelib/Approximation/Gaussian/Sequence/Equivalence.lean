module
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Sequence.Constant
import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Outside
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Approximation.Gaussian.Sequence

import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
namespace Purelib.Approximation.Gaussian.Sequence.Equivalence

open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Sequence

public section

/-!
# Finite coherence of progressive transcendental outputs

The local exponential and logarithm algorithms first build limit-free
`Approximation` sidechannels.  Their CCL processes are therefore coherent by
construction.  This module propagates that certificate through global dyadic
range reduction, repeated squaring, and the finite correction arithmetic.

These are statements about every finite rational process branch.  They do not
assert that a completed exponential or logarithm value has been selected.
-/

open Purelib.Approximation

/-- Approximations with identical displayed samples are operationally equivalent, irrespective of their conservative
error bookkeeping. -/
@[expose] def approximationEquivalentOfSamplesEq (left right : ApproximationData)
    (samples : ∀ index, left.sample index = right.sample index) :
    Gaussian.Equivalence.Equivalent left right where
  compare := by
    intro leftStart rightStart target positive
    let comparison :=
      (Equivalent.refl left).compare
        leftStart rightStart target positive
    exact
      { leftIndex := comparison.leftIndex
        rightIndex := comparison.rightIndex
        left_ge := comparison.left_ge
        right_ge := comparison.right_ge
        close := by
          intro leftLater rightLater leftOrder rightOrder
          rw [← samples rightLater]
          exact comparison.close leftOrder rightOrder }

open Purelib.Data.Gaussian
open Purelib.Data.Rat

/-- Arbitrarily late pairs of close samples suffice for operational equivalence.

Each stream answers one ordinary accuracy request. The two late witnesses may have different
indices and are used only to prove the tail estimate at the returned stages. -/
def equivalent_of_cofinal_samples (left right : ApproximationData)
    (close : ∀ (start : Nat) (tolerance : Fraction.Rational), 0 < tolerance →
      ∃ i j, start ≤ i ∧ start ≤ j ∧ Norm.Basic.normSq (left.sample i - right.sample j) ≤ tolerance) :
    Equivalent left right where
  compare leftStart rightStart target positive := by
    let tolerance := target / 10
    have pos : 0 < tolerance := Fraction.Order.Field.div_pos_direct positive (by decide)
    let first := (Equivalent.refl left).compare leftStart leftStart tolerance pos
    let last := (Equivalent.refl right).compare rightStart rightStart tolerance pos
    refine ⟨first.leftIndex, last.rightIndex, first.left_ge, last.right_ge, ?_⟩
    intro a b ha hb
    obtain ⟨i, j, hi, hj, middle⟩ := close (Nat.max first.rightIndex last.leftIndex) tolerance pos
    have front := first.close ha ((Purelib.Data.Nat.Order.le_max_left ..).trans hi)
    have back := last.close ((Purelib.Data.Nat.Order.le_max_right ..).trans hj) hb
    have total := Norm.Bounds.normSq_sub_le_weighted_sum (left.sample a) (left.sample i) (right.sample j)
      (right.sample b) _ tolerance tolerance (le_refl _) middle back.le
    have bound := Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Fraction.Rational) < 2)
      (Fraction.Order.Arithmetic.add_lt_add_right_direct front (2 * (tolerance + tolerance)))
    exact (total.trans_lt bound).trans_eq ((by ring1 : 2 * (tolerance + 2 * (tolerance + tolerance)) =
      tolerance * 10).trans (Fraction.Field.div_mul_cancel_of_ne target 10 (by decide)))

/-- Compare an original approximation with an exact constant from its geometric sample bounds.

The coefficient-computed finite search selects an index no earlier than the
original left start. Every later original sample meets the requested tolerance;
the right constant retains its own independent starting index.
-/
@[expose] def equivalent_constant (approximation : ApproximationData)
    (value : Purelib.Data.Gaussian.Basic.Canonical)
    (scale : Purelib.Data.Rat.Fraction.Rational) (nonnegative : 0 ≤ scale)
    (samples : ∀ index, Purelib.Data.Gaussian.Norm.Basic.normSq
      (approximation.sample index - value) ≤
        quarterRadius scale index) :
    Gaussian.Equivalence.Equivalent approximation (Constant.constantApproximation value) where
  compare firstStart secondStart target targetPositive := by
    let index := Search.firstQuarterBelow scale firstStart target
    exact
      { leftIndex := index
        rightIndex := secondStart
        left_ge := Search.firstQuarterBelow_ge scale firstStart target
        right_ge := Nat.le_refl secondStart
        close := by
          intro firstLater secondLater firstOrder secondOrder
          change Purelib.Data.Gaussian.Norm.Basic.normSq
            (approximation.sample firstLater - value) < target
          exact (samples firstLater).trans_lt
            ((quarterRadius_antitone nonnegative firstOrder).trans_lt
              (Search.firstQuarterBelow_accurate scale nonnegative
                firstStart target targetPositive)) }

/-- Compare an original approximation with a constant using a geometric bound valid after one retained stage.

The computed index follows both the caller's original start and the retained
bound's floor. Every later original sample meets the tolerance, while the
right constant keeps its own independent starting stage.
-/
@[expose] def equivalent_constant_after (approximation : ApproximationData)
    (value : Purelib.Data.Gaussian.Basic.Canonical) (floor : Nat)
    (scale : Purelib.Data.Rat.Fraction.Rational) (nonnegative : 0 ≤ scale)
    (samples : ∀ index, floor ≤ index → Purelib.Data.Gaussian.Norm.Basic.normSq
      (approximation.sample index - value) ≤ quarterRadius scale index) :
    Gaussian.Equivalence.Equivalent approximation (Constant.constantApproximation value) where
  compare firstStart secondStart target positive := by
    let start := max firstStart floor
    have firstLe : firstStart ≤ start := by
      change firstStart ≤ max firstStart floor
      rewrite [Purelib.Data.Nat.Order.max_eq_natMax]
      exact Purelib.Data.Nat.Order.le_max_left _ _
    have floorLe : floor ≤ start := by
      change floor ≤ max firstStart floor
      rewrite [Purelib.Data.Nat.Order.max_eq_natMax]
      exact Purelib.Data.Nat.Order.le_max_right _ _
    let index := Search.firstQuarterBelow scale start target
    have startLe := Search.firstQuarterBelow_ge scale start target
    exact
      { leftIndex := index
        rightIndex := secondStart
        left_ge := firstLe.trans startLe
        right_ge := Nat.le_refl secondStart
        close := by
          intro firstLater secondLater firstOrder secondOrder
          change Purelib.Data.Gaussian.Norm.Basic.normSq (approximation.sample firstLater - value) < target
          exact (samples firstLater (floorLe.trans (startLe.trans firstOrder))).trans_lt
            ((quarterRadius_antitone nonnegative firstOrder).trans_lt
              (Search.firstQuarterBelow_accurate scale nonnegative start target positive)) }

end

end Purelib.Approximation.Gaussian.Sequence.Equivalence

public section

namespace Purelib.Approximation.Gaussian.Equivalence

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Rational

/-- An exact Gaussian reading equivalent to a program contained in one closed box belongs to that same box.

If its finite membership test failed, the original outside side would give
a positive squared-distance floor for every sample. One comparison at that
floor contradicts the retained finite operational equivalence.
-/
theorem Equivalent.exact_inside_box {source : ApproximationData} {point : Gaussian.Basic.Canonical}
    (equivalent : Equivalent source (Sequence.Constant.constantApproximation point))
    (box : Purelib.Geometry.Rational.Box) (contained : ∀ index, box.Contains (source.sample index)) :
    box.Contains point := by
  by_cases inside : box.Contains point
  · exact inside
  · let side := box.outsideSide inside
    let comparison := equivalent.compare 0 0 side.margin side.margin_pos
    have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
    change Gaussian.Norm.Basic.normSq (source.sample comparison.leftIndex - point) < side.margin at close
    exact (not_lt_of_ge (side.margin_le_normSq_sub (contained comparison.leftIndex)) close).elim

/-- Programs whose actual samples lie in positively separated boxes cannot be operationally equivalent.

The original box separation supplies a positive coordinate gap. A finite
comparison at its squared gap would contradict the distance between the
same two actual retained samples.
-/
theorem Equivalent.not_of_separated {first second : ApproximationData}
    {firstBox secondBox : Purelib.Geometry.Rational.Box}
    (firstInside : ∀ index, firstBox.Contains (first.sample index))
    (secondInside : ∀ index, secondBox.Contains (second.sample index))
    (separated : firstBox.Separated secondBox) : Equivalent first second → False := by
  intro equivalent
  let certificate := Purelib.Geometry.Rational.Box.separationCertificate separated
  let comparison := equivalent.compare 0 0 (certificate.gap ^ 2)
    (Fraction.Order.Arithmetic.pow_pos_direct certificate.positive 2)
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  exact not_lt_of_ge (certificate.lower (firstInside comparison.leftIndex) (secondInside comparison.rightIndex)) close

/-- Geometrically shrinking residuals identify the original samples with the displayed constant.

The finite quarter-radius search advances the original left starting index
until its retained residual allowance is below the requested tolerance.
Every later original sample obeys that same bound; the constant right
process keeps the caller's original starting index.
-/
@[expose] def Equivalent.of_geometric_residual (source : ApproximationData)
    (value : Gaussian.Basic.Canonical) (scale : Fraction.Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, Gaussian.Norm.Basic.normSq (source.sample index - value) ≤
      quarterRadius scale index) :
    Equivalent source (Constant.constantApproximation value) :=
  Sequence.Equivalence.equivalent_constant source value scale nonnegative residual

/-- A geometric residual compares a sample stream to its exact value at one common stage.

The finite search starts beyond both requests. Both output indices are the same,
and the original residual controls every subsequent sample.
-/
@[expose] def Equivalent.of_geometric_residual_common (source : ApproximationData)
    (value : Gaussian.Basic.Canonical) (scale : Fraction.Rational) (nonnegative : 0 ≤ scale)
    (residual : ∀ index, Gaussian.Norm.Basic.normSq (source.sample index - value) ≤
      quarterRadius scale index) :
    Equivalent source (Constant.constantApproximation value) where
  compare left right target positive := by
    let start := max left right
    let comparison := (Equivalent.of_geometric_residual source value scale nonnegative residual).compare
      start right target positive
    have leftLe : left ≤ start := by
      change left ≤ max left right
      rw [Purelib.Data.Nat.Order.max_eq_natMax]
      exact Purelib.Data.Nat.Order.le_max_left _ _
    have rightLe : right ≤ start := by
      change right ≤ max left right
      rw [Purelib.Data.Nat.Order.max_eq_natMax]
      exact Purelib.Data.Nat.Order.le_max_right _ _
    exact ⟨comparison.leftIndex, comparison.leftIndex, leftLe.trans comparison.left_ge,
      rightLe.trans comparison.left_ge,
      fun le _ => comparison.close (rightLater := comparison.rightIndex) le (Nat.le_refl comparison.rightIndex)⟩

end Purelib.Approximation.Gaussian.Equivalence
