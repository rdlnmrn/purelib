module

public import Purelib.Calculus.Linear.Euler.Intervals
import Purelib.Algebra.FiniteSum.Prefix.Blocks
import Purelib.Algebra.Recurrence.Affine
import Purelib.Calculus.Linear.Euler.Blocks
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite Euler amplification on the original ordered coefficient samples -/

public section

namespace Purelib.Calculus.Linear.Euler

open Purelib.Algebra.FiniteSum.Prefix
open Purelib.Algebra.Recurrence
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.Gaussian

/-- Multiply the actual one-step norm factors in the original Euler traversal order.

The recurrence uses each original coefficient and its associated width
through the given finite prefix.
-/
def traceAmplification {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (widths : Nat → Rational) (count : Nat) : Rational :=
  Affine.iterate (fun index => (widths index + 1) * (1 + widths index * ((size : Rational) *
    Norm.matrix (coefficients index)))) (fun _ => 0) 1 count

/-- The empty traversal has unit amplification. -/
theorem traceAmplification_zero {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (widths : Nat → Rational) : traceAmplification coefficients widths 0 = 1 := (rfl)

/-- Extend the original amplification by the actual next coefficient and width. -/
theorem traceAmplification_succ {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (widths : Nat → Rational) (count : Nat) :
    traceAmplification coefficients widths (count + 1) =
      ((widths count + 1) * (1 + widths count * ((size : Rational) * Norm.matrix (coefficients count)))) *
        traceAmplification coefficients widths count := by
  unfold traceAmplification
  rw [Affine.iterate_succ]
  ring1

/-- Nonnegative widths give a nonnegative actual norm factor. -/
private theorem factor_nonnegative {size : Nat} (coefficients : Matrix Canonical size)
    (width : Rational) (nonnegative : 0 ≤ width) :
    0 ≤ (width + 1) * (1 + width * ((size : Rational) * Norm.matrix coefficients)) := by
  have one : (0 : Rational) ≤ 1 := by decide +kernel
  have coefficient := mul_nonneg_direct (Cast.Order.natCast_le_direct (m := 0) (Nat.zero_le size))
    (Norm.matrix_nonnegative coefficients)
  have zero : (0 : Rational) = 0 + 0 := by decide +kernel
  exact mul_nonneg_direct (zero.trans_le (add_le_add_direct nonnegative one))
    (zero.trans_le (add_le_add_direct one (mul_nonneg_direct nonnegative coefficient)))

/-- The original finite amplification is nonnegative for any nonnegative retained widths. -/
theorem traceAmplification_nonnegative {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (widths : Nat → Rational) (count : Nat) (nonnegative : ∀ index, index < count → 0 ≤ widths index) :
    0 ≤ traceAmplification coefficients widths count := by
  induction count with
  | zero => rw [traceAmplification_zero]; decide +kernel
  | succ count previous =>
      rw [traceAmplification_succ]
      exact mul_nonneg_direct (factor_nonnegative _ _ (nonnegative count (Nat.lt_succ_self count)))
        (previous (fun index before => nonnegative index (Nat.lt_trans before (Nat.lt_succ_self count))))

/-- The actual Euler trace is bounded by its original norm times its computed amplification. -/
theorem trace_norm_le_amplification {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (widths : Nat → Rational) (initial : Vec Canonical size) (count : Nat)
    (positive : ∀ index, index < count → 0 < widths index) :
    Norm.vector (trace coefficients widths initial count) ≤
      traceAmplification coefficients widths count * Norm.vector initial := by
  induction count with
  | zero => rw [trace_zero, traceAmplification_zero, Field.one_mul]
  | succ count previous =>
      let factor := (widths count + 1) * (1 + widths count * ((size : Rational) *
        Norm.matrix (coefficients count)))
      have widthPositive := positive count (Nat.lt_succ_self count)
      rw [trace_succ, traceAmplification_succ]
      have prior := previous (fun index before => positive index (Nat.lt_trans before (Nat.lt_succ_self count)))
      exact (step_norm_le _ _ widthPositive _).trans ((mul_le_mul_of_nonneg_left_direct prior
        (factor_nonnegative _ _ widthPositive.le)).trans_eq (show factor *
          (traceAmplification coefficients widths count * Norm.vector initial) = _ by ring1))

/-- The same original coefficient and width sequence carries the difference of both input vectors. -/
private theorem trace_sub {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (widths : Nat → Rational) (first last : Vec Canonical size) (count : Nat) :
    trace coefficients widths (zipWith (· - ·) first last) count =
      zipWith (· - ·) (trace coefficients widths first count) (trace coefficients widths last count) := by
  induction count with
  | zero => rfl
  | succ count previous =>
      rw [trace_succ, previous, step_sub, ← trace_succ, ← trace_succ]

/-- Two executions of the same original finite Euler suffix pay its actual accumulated amplification. -/
theorem trace_difference_le_amplification {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (widths : Nat → Rational) (first last : Vec Canonical size) (count : Nat)
    (positive : ∀ index, index < count → 0 < widths index) :
    Norm.vector (zipWith (· - ·) (trace coefficients widths first count) (trace coefficients widths last count)) ≤
      traceAmplification coefficients widths count * Norm.vector (zipWith (· - ·) first last) :=
  (congrArg Norm.vector (trace_sub coefficients widths first last count)).symm.trans_le
    (trace_norm_le_amplification coefficients widths _ count positive)

/-- Amplification reads only the actual finite width prefix. -/
theorem traceAmplification_eq_of_widths {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (first last : Nat → Rational) (count : Nat) (same : ∀ index, index < count → first index = last index) :
    traceAmplification coefficients first count = traceAmplification coefficients last count := by
  induction count with
  | zero => rw [traceAmplification_zero, traceAmplification_zero]
  | succ count previous =>
      rw [traceAmplification_succ, traceAmplification_succ, same count (Nat.lt_succ_self count)]
      exact congrArg (fun value : Rational =>
        ((last count + 1) * (1 + last count * ((size : Rational) * Norm.matrix (coefficients count)))) * value)
        (previous (fun index before => same index (Nat.lt_trans before (Nat.lt_succ_self count))))

/-- A unit-range width pays the actual step factor from the fixed norm ceiling. -/
private theorem factor_le_intervalRate {size : Nat} (coefficients : Matrix Canonical size)
    (width ceiling : Rational) (nonnegative : 0 ≤ width) (unit : width ≤ 1)
    (bounded : Norm.matrix coefficients ≤ ceiling) :
    (width + 1) * (1 + width * ((size : Rational) * Norm.matrix coefficients)) ≤
      1 + intervalRate size ceiling * width := by
  let factor := (width + 1) * (1 + width * ((size : Rational) * Norm.matrix coefficients))
  have correction := mul_nonneg_direct nonnegative (factor_nonnegative coefficients width nonnegative)
  have oneStep : factor ≤ 1 + growth coefficients width :=
    le_of_sub_nonneg_direct (correction.trans_eq (by dsimp only [factor, growth]; ring1))
  exact oneStep.trans (add_le_add_direct (Order.Basic.le_refl _) (growth_le coefficients width ceiling
    nonnegative unit bounded))

/-- Constant widths and a fixed matrix ceiling bound every actual prefix factor by a common power. -/
private theorem traceAmplification_le_power {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (width ceiling : Rational) (nonnegativeCeiling : 0 ≤ ceiling) (widthNonnegative : 0 ≤ width)
    (unit : width ≤ 1) (count : Nat) (bounded : ∀ index, index < count → Norm.matrix (coefficients index) ≤ ceiling) :
    traceAmplification coefficients (fun _ => width) count ≤ (1 + intervalRate size ceiling * width) ^ count := by
  have baseNonnegative : 0 ≤ 1 + intervalRate size ceiling * width :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (add_le_add_direct (by decide +kernel) (mul_nonneg_direct
        (intervalRate_nonnegative size ceiling nonnegativeCeiling) widthNonnegative))
  induction count with
  | zero => rw [traceAmplification_zero, pow_zero]
  | succ count previous =>
      have earlier := previous (fun index before => bounded index (Nat.lt_trans before (Nat.lt_succ_self count)))
      have latest := factor_le_intervalRate (coefficients count) width ceiling widthNonnegative unit
        (bounded count (Nat.lt_succ_self count))
      rw [traceAmplification_succ, pow_succ]
      exact (mul_le_mul_direct latest earlier
        (traceAmplification_nonnegative coefficients (fun _ => width) count (fun _ _ => widthNonnegative))
        baseNonnegative).trans_eq (Field.mul_comm _ _)

/-- Any positive refinement of the computed unit grid has one uniform amplification per coarse block.

A prefix can span multiple units. Its actual coefficient list is retained
at its original indices, and the bound depends only on the number of units
and the fixed coefficient ceiling. Shifted suffixes use the same bound on
their own shorter lists at the same width.
-/
theorem traceAmplification_le_unitGrid {size : Nat} (coefficients : Nat → Matrix Canonical size)
    (ceiling : Rational) (nonnegativeCeiling : 0 ≤ ceiling) (refinement : Nat) (positive : 0 < refinement)
    (units count : Nat) (fits : count ≤ units * (intervalCount size ceiling nonnegativeCeiling * refinement))
    (bounded : ∀ index, index < count → Norm.matrix (coefficients index) ≤ ceiling) :
    let coarse := intervalCount size ceiling nonnegativeCeiling
    let width : Rational := 1 / ((coarse * refinement : Nat) : Rational)
    traceAmplification coefficients (fun _ => width) count ≤ (2 : Rational) ^ (units * coarse) := by
  let coarse := intervalCount size ceiling nonnegativeCeiling
  let fine := coarse * refinement
  let width : Rational := 1 / (fine : Rational)
  let rate := intervalRate size ceiling * width
  have finePositive := Nat.mul_pos (intervalCount_positive size ceiling nonnegativeCeiling) positive
  have widthPositive : 0 < width := Order.Field.div_pos_direct (by decide +kernel)
    (Cast.Order.natCast_pos_direct finePositive)
  have rateNonnegative : 0 ≤ rate :=
    mul_nonneg_direct (intervalRate_nonnegative size ceiling nonnegativeCeiling) widthPositive.le
  have small : (refinement : Rational) * rate ≤ (1 / 2 : Rational) := by
    calc
      _ = intervalRate size ceiling * coordinateSum (fun _ => width) refinement := by
        rw [coordinateSum_constant]
        dsimp only [rate]
        ring1
      _ = intervalRate size ceiling * (1 / (coarse : Rational)) := by
        rw [reciprocalWidth_sum coarse refinement positive]
      _ ≤ _ := (intervalCount_growth_lt size ceiling nonnegativeCeiling).le
  have within : count ≤ refinement * (units * coarse) := by
    rw [Nat.mul_comm refinement (units * coarse)]
    exact (Nat.mul_assoc units coarse refinement) ▸ fits
  exact (traceAmplification_le_power coefficients width ceiling nonnegativeCeiling widthPositive.le
    (reciprocalWidth_le_one fine finePositive) count bounded).trans
      (Affine.uniform_power_le rate refinement (units * coarse) count rateNonnegative small within)

end Purelib.Calculus.Linear.Euler

end
