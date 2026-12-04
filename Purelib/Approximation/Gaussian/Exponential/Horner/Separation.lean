module

public import Purelib.Approximation.Gaussian.Exponential.Horner.Sequence
public import Purelib.Approximation.Gaussian.Sequence.Constant
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Exponential.Horner.SecondRelative.Factorization
import Purelib.Approximation.Gaussian.Exponential.Horner.Relative.Factorization
import Purelib.Data.Gaussian.Norm.OneAdd
import Purelib.Tactic.Ring

/-!
# Local separation of original finite exponential samples

The original relative Horner remainder supplies a uniform inverse bound on
the quarter disk. It transfers an actual exponential channel's finite unit
comparison to zero comparison of the same retained input channel. Both
channels and their original same-stage sample relation remain supplied.
-/

public section

namespace Purelib.Approximation.Gaussian.Exponential.Horner

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg normSq_zero)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat.Fraction
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Sequence (ApproximationData)
open Purelib.Approximation.Gaussian.Sequence

/-- The same finite relative exponential differs from one by at most the input quadrance. -/
private theorem relative_sub_one_normSq_le {point : Canonical} (unit : normSq point ≤ 1) (depth : Nat) :
    normSq (Relative.Sample.expRelSample point depth - 1) ≤ normSq point := by
  cases depth with
  | zero =>
      change normSq ((1 : Canonical) - 1) ≤ normSq point
      rewrite [Purelib.Data.Gaussian.Basic.sub_self, normSq_zero]
      exact normSq_nonneg point
  | succ depth =>
      rw [SecondRelative.Factorization.expRelSample_succ_sub_one_factor, normSq_mul]
      exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (SecondRelative.Sample.expSecondRelSample_bounded unit depth) (normSq_nonneg point)).trans_eq
          (Field.mul_one_direct _)

/-- The original relative exponential has quadrance at least one quarter on the quarter disk. -/
private theorem relative_normSq_lower {point : Canonical} (disk : normSq point ≤ 1 / 4) (depth : Nat) :
    (1 / 4 : Rational) ≤ normSq (Relative.Sample.expRelSample point depth) := by
  have small := (relative_sub_one_normSq_le (disk.trans (by decide)) depth).trans disk
  have lower := OneAdd.one_add_normSq_lower small
  have actual : 1 + (Relative.Sample.expRelSample point depth - 1) = Relative.Sample.expRelSample point depth := by
    ring1
  rw [actual] at lower
  exact lower

/-- Every original finite exponential sample on the quarter disk controls its same input's quadrance.

The bound follows from its exact original relative factorization and a
strictly positive lower quadrance, independently of the truncation depth.
-/
theorem sample_normSq_le_four_sub_one {point : Canonical} (disk : normSq point ≤ 1 / 4) (depth : Nat) :
    normSq point ≤ 4 * normSq (Sample.sample point depth - 1) := by
  have lower := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (relative_normSq_lower disk depth)
    (normSq_nonneg point)
  calc
    normSq point = normSq point * ((4 : Rational) * (1 / 4)) := by
      rw [show (4 : Rational) * (1 / 4) = 1 by decide, Field.mul_one_direct]
    _ = 4 * (normSq point * (1 / 4 : Rational)) := by ring1
    _ ≤ 4 * (normSq point * normSq (Relative.Sample.expRelSample point depth)) :=
      Order.Arithmetic.mul_le_mul_of_nonneg_left_direct lower (by decide)
    _ = _ := by rw [Relative.Factorization.expSample_sub_one_factor, normSq_mul]

/-- Reflect a retained original exponential channel's unit comparison to its same small input channel's zero comparison.

The supplied sample equation identifies both original channels at their
actual depths. Every comparison calls the supplied output comparison once
at one quarter of the requested tolerance and adopts its selected indices.
-/
@[expose] def reflect_unit (input output : ApproximationData) (depths : Nat → Nat)
    (disk : ∀ index, normSq (input.sample index) ≤ 1 / 4)
    (samples : ∀ index, output.sample index = Sample.sample (input.sample index) (depths index))
    (unit : Equivalent output Constant.oneApproximation) :
    Equivalent input (Constant.constantApproximation 0) where
  compare := by
    intro leftStart rightStart target positive
    let compared := unit.compare leftStart rightStart (target / 4)
      (Purelib.Data.Rat.Bounds.Quarter.quarter_pos positive)
    refine ⟨compared.leftIndex, compared.rightIndex, compared.left_ge, compared.right_ge, ?_⟩
    intro leftLater rightLater leftOrder rightOrder
    have close := compared.close leftOrder rightOrder
    rw [samples leftLater, Constant.one_sample] at close
    have inverse := sample_normSq_le_four_sub_one (disk leftLater) (depths leftLater)
    have estimate := inverse.trans_lt
      (Order.Arithmetic.mul_lt_mul_of_pos_left_direct (show (0 : Rational) < 4 by decide) close)
    have paid : (4 : Rational) * (target / 4) = target := by
      rw [Field.mul_comm (4 : Rational), Field.div_mul_cancel_of_ne target 4 (by decide)]
    rw [paid] at estimate
    change normSq (input.sample leftLater - 0) < target
    rewrite [Purelib.Data.Gaussian.Basic.sub_zero]
    exact estimate

/-- The reflected comparison retains the exact two indices selected by its supplied original output comparison. -/
theorem reflect_unit_indices (input output : ApproximationData) (depths : Nat → Nat)
    (disk : ∀ index, normSq (input.sample index) ≤ 1 / 4)
    (samples : ∀ index, output.sample index = Sample.sample (input.sample index) (depths index))
    (unit : Equivalent output Constant.oneApproximation)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    let original := unit.compare leftStart rightStart (target / 4)
      (Purelib.Data.Rat.Bounds.Quarter.quarter_pos positive)
    let reflected := (reflect_unit input output depths disk samples unit).compare leftStart rightStart target positive
    (reflected.leftIndex, reflected.rightIndex) = (original.leftIndex, original.rightIndex) := rfl

/-- An original exact-input exponential approximation equal to one on the quarter disk has input zero.

The actual finite samples and retained operational comparison supply the
claim. The statement is local to this original rational input disk.
-/
theorem zero_of_approximation_unit {point : Canonical} (disk : normSq point ≤ 1 / 4)
    (unit : Equivalent (Sequence.approximation point (disk.trans (by decide))) Constant.oneApproximation) :
    point = 0 :=
  (reflect_unit (Constant.constantApproximation point) _ (fun index => index) (fun _ => disk)
    (fun _ => rfl) unit).constant_samples_eq point 0 (fun _ => rfl) (fun _ => rfl)

end Purelib.Approximation.Gaussian.Exponential.Horner

end
