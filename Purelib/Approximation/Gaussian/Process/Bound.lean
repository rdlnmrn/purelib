module

public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

public import Purelib.Approximation.Bound.Process
public import Purelib.Approximation.Gaussian.Process.Basic
public import Purelib.Approximation.Gaussian.Enclosure.Ball.RationalInterval
public import Purelib.Approximation.Rational.Request.Square
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Rational bound processes as Gaussian realizations

The original state and interval controller supply real-axis possibilities
and balls. A positive squared-error request is translated to an explicit
rational gap request, without a root or completed value.
-/

public section

namespace Purelib.Approximation.BoundProcess

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian.Enclosure.Ball
open Purelib.Approximation.Rational.Request

/-- Realize an original rational enclosure process in Gaussian balls using its same retained states and requests.

The stored interval supplies the real-axis witness and its genuine width
supplies the squared radius. Refinement calls the original controller at
the computed rational gap target and retains its original resulting state.
-/
@[expose] def toGaussian (process : BoundProcess) : Gaussian.Process where
  State := process.State
  ball state := RationalInterval.ballOfBound (process.bound state)
  Possible state value := ∃ candidate : Rational,
    (process.bound state).Contains candidate ∧ value = RationalEmbedding.realPoint candidate
  witness state := ⟨RationalEmbedding.realPoint (process.bound state).sample,
    (process.bound state).sample, (process.bound state).sample_contains, rfl⟩
  refine state target positive := process.request state (Square.gapTarget target) (Square.gapTarget_pos positive)
  centerBound := 2 * (Norm.Basic.normSq (RationalEmbedding.realPoint (process.bound process.initial).sample) +
    (process.bound process.initial).width ^ 2)
  laws := by
    exact
      { possible_inside := by
          intro state value possible
          obtain ⟨candidate, inside, original⟩ := possible
          cases original
          exact RationalInterval.ballOfBound_contains inside
        refine_persists := by
          intro state target positive value possible
          obtain ⟨candidate, inside, original⟩ := possible
          exact ⟨candidate, (process.request_refines state _ (Square.gapTarget_pos positive)).contains inside,
            original⟩
        accurate := fun state target positive => Square.square_lt_target_of_gap_lt
          (process.bound (process.request state (Square.gapTarget target) (Square.gapTarget_pos positive))).width_nonneg
          positive (process.accurate state (Square.gapTarget target) (Square.gapTarget_pos positive))
        centerBound_nonneg := Arithmetic.mul_nonneg_direct (by decide)
          ((show (0 : Rational) = 0 + 0 by decide).trans_le
            (Arithmetic.add_le_add_direct (Norm.Basic.normSq_nonneg _) (Arithmetic.sq_nonneg_direct _)))
        center_bounded := fun state => RationalInterval.ballOfBound_center_bounded (process.refinesInitial state) }

/-- The realization reads the rational ball of the same retained original bound at the supplied state. -/
theorem toGaussian_ball (process : BoundProcess) (state : process.State) :
    process.toGaussian.ball state = RationalInterval.ballOfBound (process.bound state) := rfl

/-- Realization refinement invokes exactly the original request on the same state and computed rational target. -/
theorem toGaussian_refine (process : BoundProcess) (state : process.State) (target : Rational)
    (positive : 0 < target) :
    process.toGaussian.refine state target positive =
      process.request state (Square.gapTarget target) (Square.gapTarget_pos positive) := rfl

/-- A retained rational interval member gives a genuine possible real-axis reading of the realization. -/
theorem toGaussian_possible (process : BoundProcess) (state : process.State) (candidate : Rational)
    (inside : (process.bound state).Contains candidate) :
    process.toGaussian.Possible state (RationalEmbedding.realPoint candidate) := ⟨candidate, inside, rfl⟩

/-- Every realization possibility has its actual real coordinate in the original interval and zero imaginary part. -/
theorem toGaussian_possible_coordinates (process : BoundProcess) (state : process.State) (value : Basic.Canonical)
    (possible : process.toGaussian.Possible state value) :
    (process.bound state).Contains value.re ∧ value.im = 0 := by
  obtain ⟨candidate, inside, original⟩ := possible
  cases original
  exact ⟨inside, rfl⟩

open Purelib.Data.Rat
open Purelib.Approximation.Gaussian (Process)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Nat
open Purelib.Data.Rat.Bounds.Square

/-- Negating the retained bounds preserves the same original finite sampling trajectory. -/
private theorem neg_stateAt (process : BoundProcess) (start : process.State) (index : Nat) :
    Process.Sampling.stateAt process.neg.toGaussian start index =
      Process.Sampling.stateAt process.toGaussian start index := by
  induction index with
  | zero => rfl
  | succ index retained =>
      exact congrArg
        (fun state => process.toGaussian.refine state (Process.Sampling.refinementTarget (index + 1))
          (Process.Sampling.refinementTarget_pos (index + 1))) retained

/-- The actual two lower-endpoint samples differ under negation by exactly the original interval width. -/
private theorem neg_sampling_gap (process : BoundProcess) (index : Nat) :
    (((Sampling.approximation ⟨process.neg.toGaussian, process.initial⟩).sample index).re +
      ((Sampling.approximation ⟨process.toGaussian, process.initial⟩).sample index).re) ^ 2 =
      (process.bound (Process.Sampling.stateAt process.toGaussian process.initial index)).width ^ 2 := by
  change ((-(process.bound (Process.Sampling.stateAt process.neg.toGaussian process.initial index)).upper +
    (process.bound (Process.Sampling.stateAt process.toGaussian process.initial index)).lower) ^ 2) = _
  rewrite [neg_stateAt]
  dsimp only [Purelib.Data.Rat.Interval.width]
  ring1

/-- Genuine independently paid width gaps transport a saved comparison to both original negated bound realizations.

The original state and request controllers are unchanged. Each negative
realization samples the old upper endpoint with its sign reversed, so two
explicit quarter horizons pay the separate endpoint gaps. The existing
comparison indices are retained through constructive maximum synchronization;
no pointwise negation of the old lower sample is assumed.
-/
def neg_comparison (first last : BoundProcess) {leftStart rightStart : Nat}
    (epsilon : Rational) (positive : 0 < epsilon)
    (original : Comparison
      (Sampling.approximation ⟨first.toGaussian, first.initial⟩)
      (Sampling.approximation ⟨last.toGaussian, last.initial⟩)
      leftStart rightStart (epsilon / 16)) :
    Comparison
      (Sampling.approximation ⟨first.neg.toGaussian, first.initial⟩)
      (Sampling.approximation ⟨last.neg.toGaussian, last.initial⟩)
      leftStart rightStart epsilon := by
  let portion := epsilon / 16
  have sixteenPositive : (0 : Rational) < 16 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)
  have portionPositive : 0 < portion := Field.div_pos_direct positive sixteenPositive
  let leftHorizon := Search.firstQuarterBelow 1 leftStart portion
  let rightHorizon := Search.firstQuarterBelow 1 rightStart portion
  refine ⟨Nat.max original.leftIndex leftHorizon, Nat.max original.rightIndex rightHorizon,
    original.left_ge.trans (Order.le_max_left _ _), original.right_ge.trans (Order.le_max_left _ _), ?_⟩
  intro leftLater rightLater leftOrder rightOrder
  have leftOriginal := (Order.le_max_left original.leftIndex leftHorizon).trans leftOrder
  have rightOriginal := (Order.le_max_left original.rightIndex rightHorizon).trans rightOrder
  have leftWidthOrder := (Order.le_max_right original.leftIndex leftHorizon).trans leftOrder
  have rightWidthOrder := (Order.le_max_right original.rightIndex rightHorizon).trans rightOrder
  have leftWidth : (first.bound
      (Process.Sampling.stateAt first.toGaussian first.initial leftLater)).width ^ 2 < portion :=
    (Process.Sampling.stateAt_accurate first.toGaussian first.initial leftLater).trans_le
      (quarterRadius_antitone (by decide : (0 : Rational) ≤ 1) leftWidthOrder) |>.trans
        (Search.firstQuarterBelow_accurate 1 (by decide) leftStart portion portionPositive)
  have rightWidth : (last.bound
      (Process.Sampling.stateAt last.toGaussian last.initial rightLater)).width ^ 2 < portion :=
    (Process.Sampling.stateAt_accurate last.toGaussian last.initial rightLater).trans_le
      (quarterRadius_antitone (by decide : (0 : Rational) ≤ 1) rightWidthOrder) |>.trans
        (Search.firstQuarterBelow_accurate 1 (by decide) rightStart portion portionPositive)
  let leftReading := (Sampling.approximation ⟨first.toGaussian, first.initial⟩).sample leftLater
  let rightReading := (Sampling.approximation ⟨last.toGaussian, last.initial⟩).sample rightLater
  let leftNegative := (Sampling.approximation ⟨first.neg.toGaussian, first.initial⟩).sample leftLater
  let rightNegative := (Sampling.approximation ⟨last.neg.toGaussian, last.initial⟩).sample rightLater
  have leftGap : (leftNegative.re + leftReading.re) ^ 2 < portion :=
    (neg_sampling_gap first leftLater).trans_lt leftWidth
  have rightGap : (rightNegative.re + rightReading.re) ^ 2 < portion :=
    (neg_sampling_gap last rightLater).trans_lt rightWidth
  have leftImaginary : leftReading.im = 0 := rfl
  have rightImaginary : rightReading.im = 0 := rfl
  have leftNegativeImaginary : leftNegative.im = 0 := rfl
  have rightNegativeImaginary : rightNegative.im = 0 := rfl
  have middleOriginal := original.close leftOriginal rightOriginal
  have middleReading : Norm.Basic.normSq (leftReading - rightReading) =
      (leftReading.re - rightReading.re) ^ 2 := by
    change (_ - _) ^ 2 + (_ - _) ^ 2 = _
    rewrite [leftImaginary, rightImaginary]
    ring1
  have middleGap : (leftReading.re - rightReading.re) ^ 2 < portion :=
    middleReading.symm.trans_lt middleOriginal
  have scalar := Boundary.add_sq_le_three (leftNegative.re + leftReading.re)
    (-(leftReading.re - rightReading.re)) (-(rightNegative.re + rightReading.re))
  have split : Norm.Basic.normSq (leftNegative - rightNegative) =
      ((leftNegative.re + leftReading.re) +
        -(leftReading.re - rightReading.re) + -(rightNegative.re + rightReading.re)) ^ 2 := by
    change (_ - _) ^ 2 + (_ - _) ^ 2 = _
    rewrite [leftNegativeImaginary, rightNegativeImaginary]
    ring1
  have middleSquare : (-(leftReading.re - rightReading.re)) ^ 2 =
      (leftReading.re - rightReading.re) ^ 2 := by ring1
  have lastSquare : (-(rightNegative.re + rightReading.re)) ^ 2 =
      (rightNegative.re + rightReading.re) ^ 2 := by ring1
  rewrite [middleSquare, lastSquare] at scalar
  have errors := Arithmetic.add_lt_add_direct (Arithmetic.add_lt_add_direct leftGap middleGap) rightGap
  have paid := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 3) errors
  have sevenPositive := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 7) portionPositive
  have shifted := Arithmetic.add_lt_add_right_direct sevenPositive (3 * (portion + portion + portion))
  have allocation : 3 * (portion + portion + portion) < epsilon :=
    (show 3 * (portion + portion + portion) = 0 + 3 * (portion + portion + portion) by ring1).trans_lt
      (shifted.trans_eq (by
        dsimp only [portion]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        calc
          _ = epsilon * ((16 : Rational) * (16 : Rational)⁻¹) := by ring1
          _ = epsilon := by rewrite [Fraction.Field.mul_inv_cancel _ sixteenPositive.ne']; ring1))
  exact split.trans_lt (scalar.trans_lt (paid.trans allocation))

end Purelib.Approximation.BoundProcess
