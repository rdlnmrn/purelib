module

public import Purelib.Approximation.Rational.Bernstein.SignSeparated.Clock
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Positive original secants near a sign-separated crossing -/

namespace Purelib.Approximation.Rational.Bernstein.SignSeparated

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)

variable {degree : Nat}
variable {coefficient : Fin (degree + 1) → Rational} {pivot : Fin (degree + 1)}

/-- Multiplication of unit-interval factors pays the sum of their absolute changes. -/
private theorem unit_mul_gap {a b c d : Rational} (bIn : 0 ≤ b ∧ b ≤ 1) (cIn : 0 ≤ c ∧ c ≤ 1) :
    Fraction.abs (a * b - c * d) ≤ Fraction.abs (a - c) + Fraction.abs (b - d) := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring1]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative bIn.1, abs_of_nonnegative cIn.1]
  have first := Arithmetic.mul_le_mul_of_nonneg_left_direct bIn.2 (Arithmetic.abs_nonneg_direct (a - c))
  have last := Arithmetic.mul_le_mul_of_nonneg_right_direct cIn.2 (Arithmetic.abs_nonneg_direct (b - d))
  exact (Arithmetic.add_le_add_direct first last).trans_eq (by ring1)

/-- Powers preserve the original closed unit interval. -/
private theorem unit_pow {value : Rational} (inside : 0 ≤ value ∧ value ≤ 1) (n : Nat) :
    0 ≤ value ^ n ∧ value ^ n ≤ 1 := by
  refine ⟨Arithmetic.pow_nonneg_direct inside.1 _, ?_⟩
  exact (Arithmetic.pow_le_pow_direct inside.1 inside.2 n).trans_eq (one_pow _)

/-- The degree pays the variation of an original power on the closed unit interval. -/
private theorem unit_pow_gap {left right : Rational} (leftIn : 0 ≤ left ∧ left ≤ 1)
    (rightIn : 0 ≤ right ∧ right ≤ 1) (degree : Nat) :
    Fraction.abs (right ^ degree - left ^ degree) ≤ (degree : Rational) * Fraction.abs (right - left) := by
  induction degree with
  | zero =>
    rw [pow_zero, pow_zero, sub_self, show ((0 : Nat) : Rational) = 0 by decide +kernel, zero_mul]
    exact Basic.le_refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have summed := (unit_mul_gap (a := right ^ n) (d := left) rightIn (unit_pow leftIn n)).trans
      (Arithmetic.add_le_add_direct ih (Basic.le_refl _))
    rw [Fraction.Cast.natCast_add_direct, show ((1 : Nat) : Rational) = 1 by decide +kernel]
    exact summed.trans_eq (by ring1)

/-- The homogeneous scale changes by at most the degree times the original clock gap. -/
public theorem clockScale_abs_sub_le (pivot : Fin (degree + 1)) {left right : Rational}
    (leftIn : 0 ≤ left ∧ left < 1) (rightIn : 0 ≤ right ∧ right < 1) :
    Fraction.abs (clockScale pivot right - clockScale pivot left) ≤
      (degree : Rational) * Fraction.abs (right - left) := by
  have remaining (time : Rational) (inside : 0 ≤ time ∧ time < 1) : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨(Arithmetic.sub_pos_direct inside.2).le, (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq
      (by ring1)⟩
  rw [clockScale_eq_power pivot leftIn.2, clockScale_eq_power pivot rightIn.2]
  refine (unit_mul_gap (unit_pow (remaining right rightIn) _) (unit_pow ⟨leftIn.1, leftIn.2.le⟩ _)).trans ?_
  have positive := unit_pow_gap ⟨leftIn.1, leftIn.2.le⟩ ⟨rightIn.1, rightIn.2.le⟩ pivot.val
  have negative := unit_pow_gap (remaining left leftIn) (remaining right rightIn) (degree - pivot.val)
  rw [show (1 - right) - (1 - left) = -(right - left) by ring1, Bounds.Abs.abs_neg_direct] at negative
  exact (Arithmetic.add_le_add_direct positive negative).trans_eq (by
    rw [← add_mul, ← Fraction.Cast.natCast_add_direct, Nat.add_sub_of_le (Nat.le_of_lt_succ pivot.isLt)])

/-- A sufficiently small original residual makes all forward original secants in the clip positive.

The positive normalization pays the first term of the product difference.
A bound for the change of its homogeneous scale pays the other term, using
the original residual at the initial clock.
-/
public theorem original_secant_floor_of_small (signs : SignSeparated coefficient pivot) (window : Bounds)
    (positive : 0 < window.lower) (beforeOne : window.upper < 1) {left right : Rational}
    (leftIn : window.Contains left) (rightIn : window.Contains right) (ordered : left ≤ right)
    (small :
      let scale := clockScaleFloor pivot window
      let floor := secantFloor coefficient pivot (ratioWindow window positive beforeOne)
      Fraction.abs (bernsteinValue coefficient left) / scale * (degree : Rational) ≤ (scale * floor) / 2) :
    let scale := clockScaleFloor pivot window
    let floor := secantFloor coefficient pivot (ratioWindow window positive beforeOne)
    (right - left) * ((scale * floor) / 2) ≤
      bernsteinValue coefficient right - bernsteinValue coefficient left := by
  let scale := clockScaleFloor pivot window
  let floor := secantFloor coefficient pivot (ratioWindow window positive beforeOne)
  let gap := right - left
  let first := (normalizedClock coefficient pivot right - normalizedClock coefficient pivot left) *
    clockScale pivot right
  let last := normalizedClock coefficient pivot left * (clockScale pivot right - clockScale pivot left)
  have leftLower := positive.trans_le leftIn.1
  have rightLower := positive.trans_le rightIn.1
  have leftUpper := leftIn.2.trans_lt beforeOne
  have rightUpper := rightIn.2.trans_lt beforeOne
  have gapNonnegative := Arithmetic.sub_nonneg_direct ordered
  have normalizedFloor := signs.affineSecantFloor_positive window positive beforeOne
  have rise := signs.affineSecantFloor_le window positive beforeOne leftIn rightIn ordered
  have firstBound : gap * (scale * floor) ≤ first := by
    exact (show gap * (scale * floor) = (gap * floor) * scale by ring1).trans_le
      (Arithmetic.mul_le_mul_direct rise (clockScaleFloor_le pivot window positive beforeOne rightIn)
        (clockScaleFloor_pos pivot window positive beforeOne).le
        ((Arithmetic.mul_nonneg_direct gapNonnegative normalizedFloor.le).trans rise))
  have normalizedBound := normalizedClock_abs_le_of_residual (coefficient := coefficient)
    pivot window positive beforeOne leftIn (Basic.le_refl _)
  have scaleBound := clockScale_abs_sub_le pivot ⟨leftLower.le, leftUpper⟩ ⟨rightLower.le, rightUpper⟩
  rw [abs_of_nonnegative gapNonnegative] at scaleBound
  have lastBound : Fraction.abs last ≤ gap * ((scale * floor) / 2) := by
    change Fraction.abs (normalizedClock coefficient pivot left *
      (clockScale pivot right - clockScale pivot left)) ≤ _
    rw [abs_mul_direct]
    refine (Arithmetic.mul_le_mul_direct normalizedBound scaleBound
      (Arithmetic.abs_nonneg_direct _) ((Arithmetic.abs_nonneg_direct _).trans normalizedBound)).trans ?_
    calc
      _ = gap * (Fraction.abs (bernsteinValue coefficient left) / scale * (degree : Rational)) := by ring1
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct small gapNonnegative
  have lowerLast := Arithmetic.neg_le_neg_direct ((Basic.le_max_right last (-last)).trans lastBound)
  rw [neg_neg] at lowerLast
  have original : bernsteinValue coefficient right - bernsteinValue coefficient left = first + last := by
    rw [bernsteinValue_eq_clock coefficient pivot rightLower rightUpper,
      bernsteinValue_eq_clock coefficient pivot leftLower leftUpper]
    dsimp only [first, last]
    ring1
  rw [original]
  let half := (scale * floor) / 2
  have doubled : half * 2 = scale * floor :=
    Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
  calc
    gap * half = gap * (half * 2) + -(gap * half) := by ring1
    _ = gap * (scale * floor) + -(gap * half) :=
      congrArg (fun value => gap * value + -(gap * half)) doubled
    _ ≤ first + last := Arithmetic.add_le_add_direct firstBound lowerLast

end Purelib.Approximation.Rational.Bernstein.SignSeparated
