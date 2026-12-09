module

public import Purelib.Data.Gaussian.Coordinates.Rotation
import Purelib.Data.Fin.Cardinality
import Purelib.Data.Fin.Check
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Quantitative rational projection of a finite configuration

The integer slopes from zero through the number of ordered pairs form a
fixed finite search. Two slopes at least one apart cannot both give a
small projected reading of the same separated pair. The search therefore
selects a slope with a uniform strict gap at all distinct original indices.
-/

namespace Purelib.Data.Gaussian.Coordinates.Rotation

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Basic (Canonical)
open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Product
open Norm.Basic (normSq)

/-- Uniform projection clearance paid by a positive distance floor for the original configuration. -/
@[expose] public def separationAccuracy (count : Nat) (distance : Rational) : Rational :=
  distance / (4 * (2 + 2 * ((count * count : Nat) : Rational)))

/-- The rational upper bound on the finite candidate slopes is nonnegative. -/
private theorem slopeBound_nonnegative (count : Nat) :
    (0 : Rational) ≤ ((count * count : Nat) : Rational) :=
  Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)

/-- The displayed accuracy denominator is positive. -/
private theorem accuracyDenominator_positive (count : Nat) :
    (0 : Rational) < 4 * (2 + 2 * ((count * count : Nat) : Rational)) := by
  have twoPositive : (0 : Rational) < 2 := by decide +kernel
  have extra := Arithmetic.mul_nonneg_direct twoPositive.le (slopeBound_nonnegative count)
  have lower := Arithmetic.add_le_add_direct (le_refl (2 : Rational)) extra
  rw [show (2 : Rational) + 0 = 2 by ring1] at lower
  exact Arithmetic.mul_pos_direct (by decide +kernel) (twoPositive.trans_le lower)

/-- The common strict projected clearance is positive when the original distance floor is positive. -/
public theorem separationAccuracy_positive (count : Nat) {distance : Rational} (positive : 0 < distance) :
    0 < separationAccuracy count distance :=
  Field.div_pos_direct positive (accuracyDenominator_positive count)

/-- Two nearby real projections bound both original coordinates.

The second slope is at least one above the first. Subtracting their two
readings bounds the imaginary difference. Subtracting the first slope's
imaginary contribution from its reading bounds the real difference.
-/
private theorem coordinates_le_of_two_close {first second limit small : Rational} (point : Canonical)
    (firstNonnegative : 0 ≤ first) (firstBound : first ≤ limit) (limitNonnegative : 0 ≤ limit)
    (step : 1 ≤ second - first) (smallPositive : 0 < small)
    (firstClose : Fraction.abs (rotate first point).re ≤ small)
    (secondClose : Fraction.abs (rotate second point).re ≤ small) :
    Fraction.abs point.re ≤ (2 + 2 * limit) * small ∧
      Fraction.abs point.im ≤ (2 + 2 * limit) * small := by
  rw [rotate_real] at firstClose secondClose
  have stepPositive := (show (0 : Rational) < 1 by decide +kernel).trans_le step
  have imaginary : Fraction.abs point.im ≤ 2 * small := by
    calc
      Fraction.abs point.im = 1 * Fraction.abs point.im := by ring1
      _ ≤ (second - first) * Fraction.abs point.im :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct step (Arithmetic.abs_nonneg_direct _)
      _ = Fraction.abs ((second - first) * point.im) := by
        rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative stepPositive.le]
      _ = Fraction.abs ((point.re + second * point.im) + -(point.re + first * point.im)) :=
        congrArg Fraction.abs (by ring1)
      _ ≤ Fraction.abs (point.re + second * point.im) + Fraction.abs (point.re + first * point.im) := by
        rw [← Bounds.Abs.abs_neg_direct (point.re + first * point.im)]
        exact Bounds.Abs.abs_add_le_direct _ _
      _ ≤ small + small := Arithmetic.add_le_add_direct secondClose firstClose
      _ = 2 * small := by ring1
  have limitProduct := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) limitNonnegative
  have limitLower : (2 : Rational) ≤ 2 + 2 * limit := by
    have added := Arithmetic.add_le_add_direct (le_refl (2 : Rational)) limitProduct
    rwa [show (2 : Rational) + 0 = 2 by ring1] at added
  constructor
  · calc
      Fraction.abs point.re = Fraction.abs ((point.re + first * point.im) + -(first * point.im)) :=
        congrArg Fraction.abs (by ring1)
      _ ≤ Fraction.abs (point.re + first * point.im) + Fraction.abs (first * point.im) := by
        rw [← Bounds.Abs.abs_neg_direct (first * point.im)]
        exact Bounds.Abs.abs_add_le_direct _ _
      _ = Fraction.abs (point.re + first * point.im) + first * Fraction.abs point.im := by
        rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative firstNonnegative]
      _ ≤ small + limit * (2 * small) := Arithmetic.add_le_add_direct firstClose
        (Arithmetic.mul_le_mul_direct firstBound imaginary (Arithmetic.abs_nonneg_direct _) limitNonnegative)
      _ ≤ small + small + limit * (2 * small) := by
        have raised := Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (le_refl small) smallPositive.le) (le_refl (limit * (2 * small)))
        rwa [show small + 0 = small by ring1] at raised
      _ = (2 + 2 * limit) * small := by ring1
  · exact imaginary.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct limitLower smallPositive.le)

/-- A separated vector cannot have a small reading at two distinct finite candidate slopes. -/
private theorem close_candidate_unique {count : Nat} (point : Canonical) {distance : Rational}
    (distancePositive : 0 < distance) (apart : distance ^ 2 ≤ normSq point)
    (first second : Fin (count * count + 1))
    (firstClose : Fraction.abs (rotate (first.val : Rational) point).re ≤ separationAccuracy count distance)
    (secondClose : Fraction.abs (rotate (second.val : Rational) point).re ≤ separationAccuracy count distance) :
    first = second := by
  have not_lt (left right : Fin (count * count + 1))
      (leftClose : Fraction.abs (rotate (left.val : Rational) point).re ≤ separationAccuracy count distance)
      (rightClose : Fraction.abs (rotate (right.val : Rational) point).re ≤ separationAccuracy count distance) :
      ¬ left.val < right.val := by
    intro ordered
    let limit : Rational := ((count * count : Nat) : Rational)
    let accuracy := separationAccuracy count distance
    have leftNonnegative : (0 : Rational) ≤ (left.val : Rational) :=
      Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
    have leftBound : (left.val : Rational) ≤ limit :=
      Fraction.Cast.Order.natCast_le_direct (Nat.le_of_lt_succ left.isLt)
    have oneStep := Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_of_lt ordered)
    change ((left.val + 1 : Nat) : Rational) ≤ (right.val : Rational) at oneStep
    rw [Fraction.Cast.natCast_add_direct] at oneStep
    have step : (1 : Rational) ≤ (right.val : Rational) - (left.val : Rational) := by
      have shifted := Arithmetic.sub_le_sub_right_direct oneStep (left.val : Rational)
      rwa [show (left.val : Rational) + ((1 : Nat) : Rational) - (left.val : Rational) = 1 by ring1] at shifted
    have coordinates := coordinates_le_of_two_close point leftNonnegative leftBound
      (slopeBound_nonnegative count) step (separationAccuracy_positive count distancePositive) leftClose rightClose
    let quarter : Rational := 1 / 4
    have cancelsQuarter : quarter * 4 = 1 := by decide +kernel
    have scale : (2 + 2 * limit) * accuracy = quarter * distance := by
      have cancellation := Fraction.Field.div_mul_cancel_of_ne distance (4 * (2 + 2 * limit))
        (accuracyDenominator_positive count).ne'
      change accuracy * (4 * (2 + 2 * limit)) = distance at cancellation
      calc
        (2 + 2 * limit) * accuracy = (quarter * 4) * ((2 + 2 * limit) * accuracy) := by
          rw [cancelsQuarter]
          ring1
        _ = quarter * (accuracy * (4 * (2 + 2 * limit))) := by ring1
        _ = quarter * distance := congrArg (fun value : Rational => quarter * value) cancellation
    change Fraction.abs point.re ≤ (2 + 2 * limit) * accuracy ∧
      Fraction.abs point.im ≤ (2 + 2 * limit) * accuracy at coordinates
    rw [scale] at coordinates
    have realSquare := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct point.re) coordinates.1 2
    have imagSquare := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct point.im) coordinates.2 2
    rw [Bounds.Abs.abs_sq_direct] at realSquare imagSquare
    have bound : normSq point ≤ (quarter * distance) ^ 2 + (quarter * distance) ^ 2 :=
      Arithmetic.add_le_add_direct realSquare imagSquare
    have strict : (quarter * distance) ^ 2 + (quarter * distance) ^ 2 < distance ^ 2 := by
      have squarePositive := Arithmetic.mul_pos_direct distancePositive distancePositive
      have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct
        (show quarter ^ 2 + quarter ^ 2 < 1 by decide +kernel) squarePositive
      rw [show (quarter ^ 2 + quarter ^ 2) * (distance * distance) =
          (quarter * distance) ^ 2 + (quarter * distance) ^ 2 by ring1,
        show (1 : Rational) * (distance * distance) = distance ^ 2 by ring1] at scaled
      exact scaled
    exact strict.2 (apart.trans bound)
  exact Fin.ext (Nat.le_antisymm
    (Nat.le_of_not_gt (not_lt second first secondClose firstClose))
    (Nat.le_of_not_gt (not_lt first second firstClose secondClose)))

/-- Test an ordered pair of original indices at one bounded candidate slope. -/
private def pairClear {count : Nat} (points : Fin count → Canonical) (distance : Rational)
    (candidate : Fin (count * count + 1)) (pair : Fin (count * count)) : Prop :=
  Code.left pair = Code.right pair ∨ separationAccuracy count distance <
    Fraction.abs (rotate (candidate.val : Rational) (points (Code.left pair) - points (Code.right pair))).re

/-- The pair predicate uses just the original finite equality and rational comparison. -/
private instance {count : Nat} (points : Fin count → Canonical) (distance : Rational)
    (candidate : Fin (count * count + 1)) : DecidablePred (pairClear points distance candidate) :=
  fun pair => by
    unfold pairClear
    infer_instance

/-- Evaluate all original ordered pairs and retain the first failed index if there is one. -/
private def failingPair {count : Nat} (points : Fin count → Canonical) (distance : Rational)
    (candidate : Fin (count * count + 1)) : Option (Fin (count * count)) :=
  match Check.check (pairClear points distance candidate) with
  | .valid _ => none
  | .invalid index _ => some index

/-- A returned failing index violates the actual original pair predicate. -/
private theorem failingPair_bad {count : Nat} (points : Fin count → Canonical) (distance : Rational)
    (candidate : Fin (count * count + 1)) {pair : Fin (count * count)}
    (found : failingPair points distance candidate = some pair) : ¬ pairClear points distance candidate pair := by
  unfold failingPair at found
  cases result : Check.check (pairClear points distance candidate) with
  | valid _ =>
      rw [result] at found
      change none = some pair at found
      exact (Option.some_ne_none pair found.symm).elim
  | invalid index rejected =>
      rw [result] at found
      change some index = some pair at found
      cases Option.some.inj found
      exact rejected

/-- The successful pair check supplies clearance at every original ordered pair. -/
private theorem failingPair_allClear {count : Nat} (points : Fin count → Canonical) (distance : Rational)
    (candidate : Fin (count * count + 1)) (clear : failingPair points distance candidate = none) :
    ∀ pair, pairClear points distance candidate pair := by
  unfold failingPair at clear
  cases result : Check.check (pairClear points distance candidate) with
  | valid checked => exact checked
  | invalid index _ =>
      rw [result] at clear
      change some index = none at clear
      exact (Option.some_ne_none index clear).elim

/-- Retain the value and readback of a computed present option. -/
private def retainedValue {α : Type} (value : Option α) (present : value ≠ none) :
    {entry : α // value = some entry} :=
  match value with
  | some entry => ⟨entry, rfl⟩
  | none => (present rfl).elim

/-- Choose one rational projection separating every distinct original observation.

The original points have a common positive squared-distance lower bound.
Among the first `count²+1` natural-number slopes, a rejected slope identifies
one of `count²` ordered pairs. Two rejections cannot identify the same pair.
The retained successful slope gives a strict quantitative projection gap.
-/
public def selectSeparatingSlope {count : Nat} (points : Fin count → Canonical) (distance : Rational)
    (positive : 0 < distance)
    (apart : ∀ left right, left ≠ right → distance ^ 2 ≤ normSq (points left - points right)) :
    {candidate : Fin (count * count + 1) // ∀ left right, left ≠ right → separationAccuracy count distance <
      Fraction.abs (rotate (candidate.val : Rational) (points left - points right)).re} := by
  match Check.check (fun candidate : Fin (count * count + 1) =>
    failingPair points distance candidate ≠ none) with
  | .valid allFail =>
      let rejected := fun candidate =>
        retainedValue (failingPair points distance candidate) (allFail candidate)
      let map := fun candidate => (rejected candidate).val
      have injective : Function.Injective map := by
        intro first second equal
        let pair := map first
        have firstBad := failingPair_bad points distance first (rejected first).property
        have secondFound : failingPair points distance second = some pair :=
          (rejected second).property.trans (congrArg some equal.symm)
        have secondBad := failingPair_bad points distance second secondFound
        have different : Code.left pair ≠ Code.right pair := fun same => firstBad (Or.inl same)
        have firstClose := Arithmetic.le_of_not_gt_direct (fun clear => firstBad (Or.inr clear))
        have secondClose := Arithmetic.le_of_not_gt_direct (fun clear => secondBad (Or.inr clear))
        exact close_candidate_unique (points (Code.left pair) - points (Code.right pair)) positive
          (apart _ _ different) first second firstClose secondClose
      exact (Nat.not_succ_le_self _ (Purelib.Data.Fin.Cardinality.fin_card_le_of_injective_direct map injective)).elim
  | .invalid candidate succeeded =>
      have clear : failingPair points distance candidate = none := by
        cases found : failingPair points distance candidate with
        | none => rfl
        | some pair => exact (succeeded (fun impossible => Option.some_ne_none pair (found.symm.trans impossible))).elim
      refine ⟨candidate, fun left right different => ?_⟩
      have checked := failingPair_allClear points distance candidate clear (Code.encodePair (left, right))
      unfold pairClear at checked
      rw [Code.left_encode, Code.right_encode] at checked
      exact checked.elim (fun equal => (different equal).elim) id

/-- Projecting a difference is the exact difference of the two projected readings. -/
public theorem projectedDifference_eq (slope : Rational) (left right : Canonical) :
    (rotate slope (left - right)).re = (rotate slope left).re - (rotate slope right).re := by
  rw [rotate_real, rotate_real, rotate_real, Basic.sub_re, Basic.sub_im]
  ring1

end Purelib.Data.Gaussian.Coordinates.Rotation
