module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Whole-cell control of original circle restoring coordinates

The actual restoring quotient and its original quotient-rule derivative
have uniform displacement and quadratic-remainder bounds on each guarded
unit source cell. These concern the same retained rational expression,
without replacing the restoring map by a polynomial approximation.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- Unit source parameters preserve the actual nonnegative relative interval and its half-denominator floor. -/
private theorem unit_bounds {anchor stop parameter : Rational}
    (_anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    0 ≤ stop * parameter ∧ stop * parameter ≤ 1 / 3 ∧ 1 / 2 ≤ 1 - anchor * (stop * parameter) := by
  have nonnegative := Arithmetic.mul_nonneg_direct stopLower lower
  have timeUpper : stop * parameter ≤ 1 / 3 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct upper stopLower).trans
      ((show stop * 1 = stop by ring1).trans_le stopUpper)
  have product : anchor * (stop * parameter) ≤ 1 / 3 :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct anchorUpper nonnegative).trans
      ((show 1 * (stop * parameter) = stop * parameter by ring1).trans_le timeUpper)
  have floor := Arithmetic.sub_le_sub_left_direct product (1 : Rational)
  exact ⟨nonnegative, timeUpper, (show (1 / 2 : Rational) ≤ 1 - 1 / 3 by decide).trans floor⟩

/-- The original unit-anchor Jacobian numerator is nonnegative and at most two. -/
private theorem numerator_bounds {anchor : Rational} (lower : 0 ≤ anchor) (upper : anchor ≤ 1) :
    0 ≤ 1 + anchor ^ 2 ∧ 1 + anchor ^ 2 ≤ 2 := by
  have nonnegative := Arithmetic.sq_nonneg_direct anchor
  have bounded := Arithmetic.pow_le_pow_direct lower upper 2
  rewrite [one_pow] at bounded
  refine ⟨(Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) nonnegative).le, ?_⟩
  calc
    _ = anchor ^ 2 + 1 := by ring1
    _ ≤ 1 + 1 := Arithmetic.add_le_add_right_direct bounded 1
    _ = _ := by decide

/-- A nonnegative quotient reads its explicit ceiling from the same positive denominator floor. -/
private theorem quotient_bounds {numerator denominator floor ceiling : Rational}
    (nonnegative : 0 ≤ numerator) (positive : 0 < floor) (denominatorLower : floor ≤ denominator)
    (ceilingNonnegative : 0 ≤ ceiling) (numeratorUpper : numerator ≤ ceiling * floor) :
    0 ≤ numerator / denominator ∧ numerator / denominator ≤ ceiling := by
  have denominatorPositive := positive.trans_le denominatorLower
  refine ⟨Field.div_nonneg_direct nonnegative denominatorPositive.le, ?_⟩
  apply (Field.div_le_iff_pos denominatorPositive).mpr
  exact numeratorUpper.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorLower ceilingNonnegative)

/-- The original restoring denominator retains its half floor at every original unit-cell point. -/
theorem restore_unit_denominator {anchor stop parameter : Rational}
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    1 / 2 ≤ 1 - anchor * (stop * parameter) :=
  (unit_bounds anchorLower anchorUpper stopLower stopUpper lower upper).2.2

/-- The exact restoring difference has a uniformly bounded original unit-cell secant coefficient. -/
private theorem secant_bounds {anchor stop first second : Rational}
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) :
    0 ≤ (1 + anchor ^ 2) * stop /
        ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second))) ∧
      (1 + anchor ^ 2) * stop /
        ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second))) ≤ 8 := by
  have firstFloor := restore_unit_denominator anchorLower anchorUpper stopLower stopUpper firstLower firstUpper
  have secondFloor := restore_unit_denominator anchorLower anchorUpper stopLower stopUpper secondLower secondUpper
  have denominatorLower : (1 / 4 : Rational) ≤
      (1 - anchor * (stop * first)) * (1 - anchor * (stop * second)) := by
    exact (show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide).trans_le
      (Arithmetic.mul_le_mul_direct firstFloor secondFloor (by decide)
        ((show (0 : Rational) ≤ 1 / 2 by decide).trans firstFloor))
  have numerator := numerator_bounds anchorLower anchorUpper
  have numeratorUpper : (1 + anchor ^ 2) * stop ≤ 2 :=
    (Arithmetic.mul_le_mul_direct numerator.2 (stopUpper.trans (by decide)) stopLower (by decide)).trans_eq
      (show (2 : Rational) * 1 = 2 by decide)
  exact quotient_bounds (Arithmetic.mul_nonneg_direct numerator.1 stopLower) (by decide) denominatorLower
    (by decide) (numeratorUpper.trans_eq (show (2 : Rational) = 8 * (1 / 4) by decide))

/-- The same original restoring map has a uniformly bounded displacement on the actual guarded unit source cell. -/
theorem restore_unit_displacement (change : RationalPolynomial) {anchor stop first second : Rational}
    (same : change = restore anchor) (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) :
    Norm.Basic.normSq (change.eval (Cast.Path.ofCoordinate (stop * first)) -
      change.eval (Cast.Path.ofCoordinate (stop * second))) ≤ 64 * (first - second) ^ 2 := by
  cases same
  have firstFloor := restore_unit_denominator anchorLower anchorUpper stopLower stopUpper firstLower firstUpper
  have secondFloor := restore_unit_denominator anchorLower anchorUpper stopLower stopUpper secondLower secondUpper
  have firstPositive := (show (0 : Rational) < 1 / 2 by decide).trans_le firstFloor
  have secondPositive := (show (0 : Rational) < 1 / 2 by decide).trans_le secondFloor
  rewrite [restore_eval _ _ firstPositive.ne', restore_eval _ _ secondPositive.ne']
  have difference := restore_difference anchor (stop * second) (stop * first)
    secondPositive.ne' firstPositive.ne'
  have factor : (anchor + stop * first) / (1 - anchor * (stop * first)) -
      (anchor + stop * second) / (1 - anchor * (stop * second)) =
      ((1 + anchor ^ 2) * stop /
        ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)))) * (first - second) := by
    rewrite [difference, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change (((anchor + stop * first) / (1 - anchor * (stop * first)) -
    (anchor + stop * second) / (1 - anchor * (stop * second))) ^ 2 + (0 - 0 : Rational) ^ 2) ≤ _
  rewrite [factor]
  have bounds := secant_bounds anchorLower anchorUpper stopLower stopUpper firstLower firstUpper secondLower secondUpper
  have square := Arithmetic.pow_le_pow_direct bounds.1 bounds.2 2
  calc
    _ = (((1 + anchor ^ 2) * stop /
      ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)))) ^ 2) * (first - second) ^ 2 := by ring1
    _ ≤ 8 ^ 2 * (first - second) ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct square (Arithmetic.sq_nonneg_direct _)
    _ = _ := by ring1

/-- The same original quotient derivative has a uniformly bounded actual unit-cell tangent. -/
theorem restore_unit_tangent (change : RationalPolynomial) {anchor stop parameter : Rational}
    (same : change = restore anchor) (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Norm.Basic.normSq
      (change.derivativeEval (Cast.Path.ofCoordinate (stop * parameter)) * (⟨stop, 0⟩ : Canonical)) ≤ 64 := by
  cases same
  have floor := restore_unit_denominator anchorLower anchorUpper stopLower stopUpper lower upper
  have positive := (show (0 : Rational) < 1 / 2 by decide).trans_le floor
  have bounds := secant_bounds anchorLower anchorUpper stopLower stopUpper lower upper lower upper
  have square := Arithmetic.pow_le_pow_direct bounds.1 bounds.2 2
  rewrite [restore_derivative _ _ positive.ne']
  have readback : Norm.Basic.normSq
      ((RationalEmbedding.PolynomialEmbedding.coordinate
        ((1 + anchor ^ 2) / (1 - anchor * (stop * parameter)) ^ 2)) * (⟨stop, 0⟩ : Canonical)) =
      ((1 + anchor ^ 2) * stop /
        ((1 - anchor * (stop * parameter)) * (1 - anchor * (stop * parameter)))) ^ 2 := by
    rewrite [Norm.Basic.normSq_mul]
    change (((1 + anchor ^ 2) / (1 - anchor * (stop * parameter)) ^ 2) ^ 2 + (0 : Rational) ^ 2) *
      (stop ^ 2 + (0 : Rational) ^ 2) = _
    rewrite [pow_two (1 - anchor * (stop * parameter)), Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [readback]
  exact square.trans_eq (by ring1)

/-- The same retained restoring quotient has its exact first-order unit-cell remainder. -/
private theorem remainder_factor (anchor stop first second : Rational)
    (firstNonzero : 1 - anchor * (stop * first) ≠ 0)
    (secondNonzero : 1 - anchor * (stop * second) ≠ 0) :
    (anchor + stop * first) / (1 - anchor * (stop * first)) -
      (anchor + stop * second) / (1 - anchor * (stop * second)) -
      ((1 + anchor ^ 2) / (1 - anchor * (stop * second)) ^ 2) * stop * (first - second) =
    ((1 + anchor ^ 2) * anchor * stop ^ 2 /
      ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)) ^ 2)) * (first - second) ^ 2 := by
  have squareNonzero := Fraction.Field.mul_ne_zero_direct secondNonzero secondNonzero
  have productNonzero := Fraction.Field.mul_ne_zero_direct firstNonzero squareNonzero
  have difference := restore_difference anchor (stop * second) (stop * first) secondNonzero firstNonzero
  rewrite [difference]
  apply Fraction.Field.mul_right_cancel_of_ne productNonzero
  have firstCancel := Fraction.Field.div_mul_cancel_of_ne
    ((1 + anchor ^ 2) * (stop * first - stop * second))
    ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)))
    (Fraction.Field.mul_ne_zero_direct firstNonzero secondNonzero)
  have secondCancel := Fraction.Field.div_mul_cancel_of_ne (1 + anchor ^ 2)
    ((1 - anchor * (stop * second)) ^ 2) (by rewrite [pow_two]; exact squareNonzero)
  have thirdCancel := Fraction.Field.div_mul_cancel_of_ne ((1 + anchor ^ 2) * anchor * stop ^ 2)
    ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)) ^ 2)
    (by rewrite [pow_two]; exact productNonzero)
  calc
    _ = (((1 + anchor ^ 2) * (stop * first - stop * second) /
        ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)))) *
          ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)))) *
            (1 - anchor * (stop * second)) -
      (((1 + anchor ^ 2) / (1 - anchor * (stop * second)) ^ 2) *
        (1 - anchor * (stop * second)) ^ 2) * stop * (first - second) *
          (1 - anchor * (stop * first)) := by ring1
    _ = (1 + anchor ^ 2) * (stop * first - stop * second) * (1 - anchor * (stop * second)) -
        (1 + anchor ^ 2) * stop * (first - second) * (1 - anchor * (stop * first)) := by
      rewrite [firstCancel, secondCancel]
      rfl
    _ = ((1 + anchor ^ 2) * anchor * stop ^ 2) * (first - second) ^ 2 := by ring1
    _ = (((1 + anchor ^ 2) * anchor * stop ^ 2 /
        ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)) ^ 2)) *
          ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)) ^ 2)) *
            (first - second) ^ 2 := (congrArg (fun value => value * (first - second) ^ 2) thirdCancel).symm
    _ = _ := by ring1

/-- The actual original coordinate remainder reads its same exact scalar quotient factor. -/
private theorem remainder_readback (anchor stop first second : Rational)
    (firstNonzero : 1 - anchor * (stop * first) ≠ 0)
    (secondNonzero : 1 - anchor * (stop * second) ≠ 0) :
    ((restore anchor).eval (Cast.Path.ofCoordinate (stop * first)) -
      (restore anchor).eval (Cast.Path.ofCoordinate (stop * second)) -
      ((restore anchor).derivativeEval (Cast.Path.ofCoordinate (stop * second)) * (⟨stop, 0⟩ : Canonical)) *
        (⟨first - second, 0⟩ : Canonical)) =
    (⟨((1 + anchor ^ 2) * anchor * stop ^ 2 /
      ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)) ^ 2)) *
        (first - second) ^ 2, 0⟩ : Canonical) := by
  rewrite [restore_eval _ _ firstNonzero, restore_eval _ _ secondNonzero,
    restore_derivative _ _ secondNonzero]
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
      RationalEmbedding.PolynomialEmbedding.coordinate]
  · calc
      _ = (anchor + stop * first) / (1 - anchor * (stop * first)) -
          (anchor + stop * second) / (1 - anchor * (stop * second)) -
          ((1 + anchor ^ 2) / (1 - anchor * (stop * second)) ^ 2) * stop * (first - second) := by ring1
      _ = _ := remainder_factor anchor stop first second firstNonzero secondNonzero
  · ring1

/-- The actual original quotient derivative supplies a uniform second-order remainder on its guarded source cell. -/
theorem restore_unit_remainder (change : RationalPolynomial) {anchor stop first second : Rational}
    (same : change = restore anchor) (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) :
    Norm.Basic.normSq (change.eval (Cast.Path.ofCoordinate (stop * first)) -
      change.eval (Cast.Path.ofCoordinate (stop * second)) -
      (change.derivativeEval (Cast.Path.ofCoordinate (stop * second)) * (⟨stop, 0⟩ : Canonical)) *
        (⟨first - second, 0⟩ : Canonical)) ≤ 256 * (first - second) ^ 4 := by
  cases same
  have firstFloor := restore_unit_denominator anchorLower anchorUpper stopLower stopUpper firstLower firstUpper
  have secondFloor := restore_unit_denominator anchorLower anchorUpper stopLower stopUpper secondLower secondUpper
  have firstPositive := (show (0 : Rational) < 1 / 2 by decide).trans_le firstFloor
  have secondPositive := (show (0 : Rational) < 1 / 2 by decide).trans_le secondFloor
  have numerator := numerator_bounds anchorLower anchorUpper
  have stopOne : stop ≤ 1 := stopUpper.trans (by decide)
  have stopSquare := Arithmetic.pow_le_pow_direct stopLower stopOne 2
  rewrite [one_pow] at stopSquare
  have numeratorNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct numerator.1 anchorLower) (Arithmetic.sq_nonneg_direct stop)
  have numeratorUpper : (1 + anchor ^ 2) * anchor * stop ^ 2 ≤ 2 := by
    have first := Arithmetic.mul_le_mul_direct numerator.2 anchorUpper anchorLower (by decide : (0 : Rational) ≤ 2)
    have second := Arithmetic.mul_le_mul_direct first stopSquare (Arithmetic.sq_nonneg_direct stop)
      (by decide : (0 : Rational) ≤ 2 * 1)
    exact second.trans_eq (by decide)
  have secondSquare := Arithmetic.pow_le_pow_direct (show (0 : Rational) ≤ 1 / 2 by decide) secondFloor 2
  have denominatorLower : (1 / 8 : Rational) ≤
      (1 - anchor * (stop * first)) * (1 - anchor * (stop * second)) ^ 2 :=
    (show (1 / 8 : Rational) = (1 / 2) * (1 / 2) ^ 2 by decide).trans_le
      (Arithmetic.mul_le_mul_direct firstFloor secondSquare (by decide) firstPositive.le)
  have bounds := quotient_bounds numeratorNonnegative (show (0 : Rational) < 1 / 8 by decide) denominatorLower
    (show (0 : Rational) ≤ 16 by decide) (numeratorUpper.trans_eq (show (2 : Rational) = 16 * (1 / 8) by decide))
  have square := Arithmetic.pow_le_pow_direct bounds.1 bounds.2 2
  rewrite [remainder_readback anchor stop first second firstPositive.ne' secondPositive.ne']
  change ((_ * (first - second) ^ 2) ^ 2 + (0 : Rational) ^ 2) ≤ _
  calc
    _ = (((1 + anchor ^ 2) * anchor * stop ^ 2 /
      ((1 - anchor * (stop * first)) * (1 - anchor * (stop * second)) ^ 2)) ^ 2) * (first - second) ^ 4 := by ring1
    _ ≤ 16 ^ 2 * (first - second) ^ 4 :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct square
        (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct (first - second)) 2 |>.trans_eq (by ring1))
    _ = _ := by ring1

/-- The real coordinate of the original restoring map on its retained unit-parameter window. -/
@[expose] def windowValue (anchor stop time : Rational) : Rational :=
  (anchor + stop * time) / (1 - anchor * (stop * time))

/-- The actual unit-parameter tangent of the same original restoring window. -/
@[expose] def windowTangent (anchor stop time : Rational) : Rational :=
  ((1 + anchor ^ 2) / (1 - anchor * (stop * time)) ^ 2) * stop

/-- The original unit window starts at its same retained anchor. -/
theorem window_zero (anchor stop : Rational) : windowValue anchor stop 0 = anchor := by
  dsimp only [windowValue]
  rewrite [Fraction.Field.mul_zero_direct, Fraction.Field.mul_zero_direct]
  have numerator : anchor + 0 = anchor := by ring1
  have denominator : (1 : Rational) - 0 = 1 := by ring1
  rewrite [numerator, denominator]
  exact (Fraction.Field.mul_one_direct (anchor / 1)).symm.trans
    (Fraction.Field.div_mul_cancel_of_ne anchor 1 (by decide))

/-- The original unit window finishes at its actual restored relative endpoint. -/
theorem window_one (anchor stop : Rational) :
    windowValue anchor stop 1 = (anchor + stop) / (1 - anchor * stop) := by
  dsimp only [windowValue]
  rewrite [Fraction.Field.mul_one_direct]
  rfl

/-- The original denominator is nonzero throughout the same bounded restoring window. -/
private theorem window_guard {anchor stop time : Rational}
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (lower : 0 ≤ time) (upper : time ≤ 1) : 1 - anchor * (stop * time) ≠ 0 :=
  ((show (0 : Rational) < 1 / 2 by decide).trans_le
    (restore_unit_denominator anchorLower anchorUpper stopLower stopUpper lower upper)).ne'

/-- The scalar window reads the same actual original rational restoring expression. -/
theorem window_value {anchor stop time : Rational}
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (restore anchor).eval (Cast.Path.ofCoordinate (stop * time)) = (⟨windowValue anchor stop time, 0⟩ : Canonical) :=
  restore_eval anchor (stop * time) (window_guard anchorLower anchorUpper stopLower stopUpper lower upper)

/-- The scalar window tangent reads the same original quotient-rule derivative and retained source span. -/
theorem window_derivative {anchor stop time : Rational}
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (restore anchor).derivativeEval (Cast.Path.ofCoordinate (stop * time)) * (⟨stop, 0⟩ : Canonical) =
      (⟨windowTangent anchor stop time, 0⟩ : Canonical) := by
  rewrite [restore_derivative anchor (stop * time)
    (window_guard anchorLower anchorUpper stopLower stopUpper lower upper)]
  dsimp only [RationalEmbedding.PolynomialEmbedding.coordinate]
  apply Basic.ext
  · change _ * stop - 0 * 0 = _
    dsimp only [windowTangent]
    ring1
  · change _ * 0 + 0 * stop = 0
    ring1

/-- Bounded original restoring windows remain in the original whole-quarter parameter interval. -/
theorem window_inside {anchor stop time : Rational}
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (endpoint : (anchor + stop) / (1 - anchor * stop) ≤ 1)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ windowValue anchor stop time ∧ windowValue anchor stop time ≤ 1 := by
  have floor := restore_unit_denominator anchorLower anchorUpper stopLower stopUpper lower upper
  have positive := (show (0 : Rational) < 1 / 2 by decide).trans_le floor
  have timeLower := Arithmetic.mul_nonneg_direct stopLower lower
  have timeUpper : stop * time ≤ stop :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct upper stopLower).trans_eq (by ring1)
  constructor
  · apply Field.div_nonneg_direct _ positive.le
    exact (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct anchorLower timeLower)
  · exact (restore_mono timeUpper positive
      (restore_denominator_pos anchorLower anchorUpper stopUpper)).trans endpoint

/-- The actual scalar window tangent has squared bound sixty-four on the retained original domain. -/
theorem window_tangent_bound {anchor stop time : Rational}
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3) (lower : 0 ≤ time) (upper : time ≤ 1) :
    windowTangent anchor stop time ^ 2 ≤ 64 := by
  have actual := restore_unit_tangent (restore anchor) rfl anchorLower anchorUpper stopLower stopUpper lower upper
  rewrite [window_derivative anchorLower anchorUpper stopLower stopUpper lower upper] at actual
  have scalar : Norm.Basic.normSq (⟨windowTangent anchor stop time, 0⟩ : Canonical) =
      windowTangent anchor stop time ^ 2 := by
    change windowTangent anchor stop time ^ 2 + 0 ^ 2 = _
    ring1
  exact scalar.symm.trans_le actual

/-- Scalar window displacements retain the actual original quotient secant bound. -/
theorem window_displacement {anchor stop x y : Rational}
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (windowValue anchor stop x - windowValue anchor stop y) ^ 2 ≤ 64 * (x - y) ^ 2 := by
  have actual := restore_unit_displacement (restore anchor) rfl anchorLower anchorUpper stopLower stopUpper
    xLower xUpper yLower yUpper
  rewrite [window_value anchorLower anchorUpper stopLower stopUpper xLower xUpper,
    window_value anchorLower anchorUpper stopLower stopUpper yLower yUpper] at actual
  have scalar : Norm.Basic.normSq ((⟨windowValue anchor stop x, 0⟩ : Canonical) -
      ⟨windowValue anchor stop y, 0⟩) = (windowValue anchor stop x - windowValue anchor stop y) ^ 2 := by
    change (windowValue anchor stop x - windowValue anchor stop y) ^ 2 + (0 - 0) ^ 2 = _
    ring1
  exact scalar.symm.trans_le actual

/-- Scalar window remainders retain the genuine original quadratic quotient-rule bound. -/
theorem window_remainder {anchor stop x y : Rational}
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (xLower : 0 ≤ x) (xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
    (windowValue anchor stop x - windowValue anchor stop y - windowTangent anchor stop y * (x - y)) ^ 2 ≤
      256 * (x - y) ^ 4 := by
  have actual := restore_unit_remainder (restore anchor) rfl anchorLower anchorUpper stopLower stopUpper
    xLower xUpper yLower yUpper
  rewrite [window_value anchorLower anchorUpper stopLower stopUpper xLower xUpper,
    window_value anchorLower anchorUpper stopLower stopUpper yLower yUpper,
    window_derivative anchorLower anchorUpper stopLower stopUpper yLower yUpper] at actual
  have scalar : Norm.Basic.normSq ((⟨windowValue anchor stop x, 0⟩ : Canonical) -
      ⟨windowValue anchor stop y, 0⟩ - (⟨windowTangent anchor stop y, 0⟩ : Canonical) * ⟨x - y, 0⟩) =
      (windowValue anchor stop x - windowValue anchor stop y - windowTangent anchor stop y * (x - y)) ^ 2 := by
    change (_ - _ - (_ * (x - y) - 0 * 0)) ^ 2 + (0 - 0 - (_ * 0 + 0 * (x - y))) ^ 2 = _
    ring1
  exact scalar.symm.trans_le actual

/-- The genuine original window tangent pulls the same circle kernel back to the retained relative coefficient. -/
theorem window_kernel {anchor stop time : Rational}
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨stop * (kernel.eval (Cast.Path.ofCoordinate (time * stop))).re, 0⟩ : Canonical) =
      kernel.eval (Cast.Path.ofCoordinate (windowValue anchor stop time)) *
        (⟨windowTangent anchor stop time, 0⟩ : Canonical) := by
  rewrite [kernel_eval, kernel_eval]
  dsimp only [RationalEmbedding.PolynomialEmbedding.coordinate]
  apply Basic.ext
  · change stop * (2 / (1 + (time * stop) ^ 2)) = _ * windowTangent anchor stop time - 0 * 0
    rewrite [show time * stop = stop * time by ring1]
    have actual := kernel_restore anchor (stop * time)
      (window_guard anchorLower anchorUpper stopLower stopUpper lower upper)
    calc
      _ = stop * (((1 + anchor ^ 2) / (1 - anchor * (stop * time)) ^ 2) *
        (2 / (1 + windowValue anchor stop time ^ 2))) := congrArg (stop * ·) actual.symm
      _ = _ := by dsimp only [windowTangent]; ring1
  · change 0 = _ * 0 + 0 * windowTangent anchor stop time
    ring1

/-- The explicit inverse coordinate lies in the same positive restoring window and reads its supplied point.

The actual relative parameter is divided by the retained positive source
span. Its interval bounds follow from the original relative map, while
that same map's inverse law proves the restoring denominator and value.
-/
theorem window_preimage {anchor stop time : Rational}
    (anchorLower : 0 ≤ anchor) (stopPositive : 0 < stop)
    (endpointPositive : 0 < 1 - anchor * stop)
    (lower : anchor ≤ time) (upper : time ≤ (anchor + stop) / (1 - anchor * stop)) :
    let parameter := ((time - anchor) / (1 + anchor * time)) / stop
    0 ≤ parameter ∧ parameter ≤ 1 ∧ 1 - anchor * (stop * parameter) ≠ 0 ∧
      windowValue anchor stop parameter = time := by
  let source := (time - anchor) / (1 + anchor * time)
  let parameter := source / stop
  have timeLower : 0 ≤ time := anchorLower.trans lower
  have denominatorPositive := relative_denominator_pos anchorLower timeLower
  have sourceLower : 0 ≤ source :=
    Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct lower) denominatorPositive.le
  have restoredDefined := restore_defined anchor stop endpointPositive.ne'
  have relativeDefined :
      (relative anchor).Defined ((restore anchor).eval (Cast.Path.ofCoordinate stop)) := by
    rewrite [restore_eval anchor stop endpointPositive.ne']
    exact relative_defined _ _ (relative_restore_denominator anchor stop endpointPositive.ne')
  have endpointRead := relative_restore anchor stop endpointPositive.ne'
  rewrite [RationalPolynomial.compose_eval _ _ _ restoredDefined relativeDefined,
    restore_eval anchor stop endpointPositive.ne'] at endpointRead
  change (relative anchor).eval (Cast.Path.ofCoordinate ((anchor + stop) / (1 - anchor * stop))) =
    Cast.Path.ofCoordinate stop at endpointRead
  rewrite [relative_eval _ _ (relative_restore_denominator anchor stop endpointPositive.ne')] at endpointRead
  have endpointRelative := congrArg Basic.re endpointRead
  change (((anchor + stop) / (1 - anchor * stop)) - anchor) /
    (1 + anchor * ((anchor + stop) / (1 - anchor * stop))) = stop at endpointRelative
  have sourceUpper : source ≤ stop := (relative_mono anchorLower timeLower upper).trans_eq endpointRelative
  have normalized : stop * parameter = source :=
    (show stop * parameter = parameter * stop by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne source stop stopPositive.ne')
  have inverse := restore_relative_scalar anchor time denominatorPositive.ne'
  refine ⟨Field.div_nonneg_direct sourceLower stopPositive.le, ?_, ?_, ?_⟩
  · apply (Field.div_le_iff_pos stopPositive).mpr
    exact sourceUpper.trans_eq (Fraction.Field.one_mul stop).symm
  · change 1 - anchor * (stop * parameter) ≠ 0
    rewrite [normalized]
    exact inverse.1
  · change windowValue anchor stop parameter = time
    dsimp only [windowValue]
    rewrite [normalized]
    exact inverse.2

end Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
