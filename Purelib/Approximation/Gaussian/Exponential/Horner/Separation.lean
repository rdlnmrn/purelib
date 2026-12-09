module

public import Purelib.Approximation.Gaussian.Exponential.Horner.Relative.Sample
public import Purelib.Approximation.Gaussian.Exponential.Horner.Sequence
public import Purelib.Approximation.Gaussian.Sequence.Constant
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Exponential.Horner.Relative.Factorization
import Purelib.Approximation.Gaussian.Exponential.Horner.Bounds
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Gaussian.Scale
import Purelib.Tactic.Ring

/-!
# Local separation of original finite exponential samples

The original relative Horner remainder supplies a uniform inverse bound on
the closed unit disk. It transfers an actual exponential channel's finite unit
comparison to zero comparison of the same retained input channel. Both
channels and their original same-stage sample relation remain supplied.
-/

public section

namespace Purelib.Approximation.Gaussian.Exponential.Horner

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg normSq_zero)
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat.Fraction
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Sequence (ApproximationData)
open Purelib.Approximation.Gaussian.Sequence

/-- The real part of the quadratic relative exponential has room for the remaining Horner tail. -/
private theorem quadratic_margin (z : Canonical) (unit : normSq z ≤ 1) :
    (1 / 2 + 1 / 12 : Rational) ≤ 1 + (1 / 2) * z.re + (1 / 6) * (z.re ^ 2 - z.im ^ 2) := by
  have slack := Order.Arithmetic.sub_nonneg_direct unit
  change 0 ≤ 1 - (z.re ^ 2 + z.im ^ 2) at slack
  have paid := _root_.add_nonneg (Order.Arithmetic.sq_nonneg_direct (4 * z.re + 3))
    (Order.Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8) slack)
  have whole : (28 : Rational) ≤ 48 + 24 * z.re + 8 * (z.re ^ 2 - z.im ^ 2) := by
    apply Order.Arithmetic.le_of_sub_nonneg_direct
    apply (_root_.add_nonneg paid (by decide : (0 : Rational) ≤ 3)).trans_eq
    ring1
  calc
    _ = (1 / 48 : Rational) * 28 := by decide +kernel
    _ ≤ _ := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct whole (by decide +kernel : (0 : Rational) ≤ 1 / 48)
    _ = _ := by
      simp only [mul_add, ← _root_.mul_assoc]
      rw [show (1 / 48 : Rational) * 48 = 1 by decide +kernel, show (1 / 48 : Rational) * 24 = 1 / 2 by decide +kernel,
        show (1 / 48 : Rational) * 8 = 1 / 6 by decide +kernel]

/-- Beyond the quadratic term, the relative sample's error has magnitude at most one twelfth. -/
private theorem relative_tail (z : Canonical) (unit : normSq z ≤ 1) (n : Nat) :
    let tail := Basic.horner z 4 n
    let error := Scale.scale (1 / 6) (z * (z * (tail - 1)))
    normSq error ≤ (1 / 12 : Rational) ^ 2 := by
  have left {v : Canonical} : normSq (z * v) ≤ normSq v := by
    rw [normSq_mul]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct unit (normSq_nonneg v)).trans_eq (_root_.one_mul _)
  have tail : normSq (Basic.horner z 4 n - 1) ≤ 1 / 4 := by
    cases n with
    | zero => rw [Basic.horner_zero, Purelib.Data.Gaussian.Basic.sub_self, normSq_zero]; decide
    | succ n =>
      have cancel (v : Canonical) : 1 + v - 1 = v := by ring1
      rw [Basic.horner_succ, Basic.step_eq, cancel, Scale.normSq_scale]
      exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (left.trans (Bounds.horner_bounded z unit n 5 (by decide))) (Order.Arithmetic.sq_nonneg_direct _)).trans_eq
          (by decide +kernel)
  dsimp only
  rw [Scale.normSq_scale]
  exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (left.trans (left.trans tail))
    (Order.Arithmetic.sq_nonneg_direct _)).trans_eq (by decide +kernel)

/-- Every relative exponential sample on the closed unit disk has real part at least one half.
For depths at least two, the quadratic term pays the error of the remaining finite Horner program. -/
theorem relative_real_lower {z : Canonical} (unit : normSq z ≤ 1) (depth : Nat) :
    (1 / 2 : Rational) ≤ (Relative.Sample.expRelSample z depth).re := by
  match depth with
  | 0 => exact (by decide : (1 / 2 : Rational) ≤ 1)
  | 1 =>
    have real := Order.Arithmetic.neg_le_of_sq_le_sq_direct (by decide : (0 : Rational) ≤ 1)
      ((Coordinates.re_sq_le_normSq z).trans (unit.trans_eq (by decide : (1 : Rational) = 1 ^ 2)))
    rw [Relative.Sample.expRelSample, Basic.horner_succ, Basic.horner_zero, Basic.step_eq, mul_one,
      Gaussian.Basic.add_re, Scale.scale_re]
    exact (show (1 / 2 : Rational) = 1 + (1 / 2) * (-1) by decide).trans_le
      (Order.Arithmetic.add_le_add_direct le_rfl
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct real (by decide)))
  | n + 2 =>
    let tail := Basic.horner z 4 n
    let error := Scale.scale (1 / 6) (z * (z * (tail - 1)))
    have lower := Order.Arithmetic.neg_le_of_sq_le_sq_direct (by decide : (0 : Rational) ≤ 1 / 12)
      ((Coordinates.re_sq_le_normSq error).trans (relative_tail z unit n))
    have value : (Relative.Sample.expRelSample z (n + 2)).re =
        1 + (1 / 2) * z.re + (1 / 6) * (z.re ^ 2 - z.im ^ 2) + error.re := by
      rw [Relative.Sample.expRelSample, Basic.horner_succ, Basic.step_eq, Basic.horner_succ, Basic.step_eq]
      change (1 + Scale.scale (1 / 2) (z * (1 + Scale.scale (1 / 3) (z * tail)))).re = _
      simp only [error, Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re,
        Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Scale.scale_re, Scale.scale_im,
        Gaussian.Basic.one_re, Gaussian.Basic.one_im]
      rw [show (1 / 6 : Rational) = (1 / 2) * (1 / 3) by decide]
      ring1
    rw [value]
    exact (show (1 / 2 : Rational) = (1 / 2 + 1 / 12) + -(1 / 12) by decide).trans_le
      (Order.Arithmetic.add_le_add_direct (quadratic_margin z unit) lower)

/-- The relative exponential has quadrance at least one quarter on the closed unit disk. -/
private theorem relative_normSq_lower {point : Canonical} (disk : normSq point ≤ 1) (depth : Nat) :
    (1 / 4 : Rational) ≤ normSq (Relative.Sample.expRelSample point depth) :=
  (show (1 / 4 : Rational) = (1 / 2 : Rational) ^ 2 by decide).trans_le
    ((Order.Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 2)
      (relative_real_lower disk depth) 2).trans (Coordinates.re_sq_le_normSq _))

/-- Every original finite exponential sample on the closed unit disk controls its same input's quadrance.

The bound follows from its exact original relative factorization and a
strictly positive lower quadrance, independently of the truncation depth.
-/
theorem sample_normSq_le_four_sub_one {point : Canonical} (disk : normSq point ≤ 1) (depth : Nat) :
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

/-- Reflect the original exponential channel’s unit comparison to its unit-disk input channel’s zero comparison.

The supplied sample equation identifies both original channels at their
actual depths. Every comparison calls the supplied output comparison once
at one quarter of the requested tolerance and adopts its selected indices.
-/
@[expose] def reflect_unit (input output : ApproximationData) (depths : Nat → Nat)
    (disk : ∀ index, normSq (input.sample index) ≤ 1)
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
    (disk : ∀ index, normSq (input.sample index) ≤ 1)
    (samples : ∀ index, output.sample index = Sample.sample (input.sample index) (depths index))
    (unit : Equivalent output Constant.oneApproximation)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    let original := unit.compare leftStart rightStart (target / 4)
      (Purelib.Data.Rat.Bounds.Quarter.quarter_pos positive)
    let reflected := (reflect_unit input output depths disk samples unit).compare leftStart rightStart target positive
    (reflected.leftIndex, reflected.rightIndex) = (original.leftIndex, original.rightIndex) := rfl

/-- An original exact-input exponential approximation equal to one on the closed unit disk has input zero.

The actual finite samples and retained operational comparison supply the
claim. The statement is local to this original rational input disk.
-/
theorem zero_of_approximation_unit {point : Canonical} (disk : normSq point ≤ 1)
    (unit : Equivalent (Sequence.approximation point disk) Constant.oneApproximation) :
    point = 0 :=
  (reflect_unit (Constant.constantApproximation point) _ (fun index => index) (fun _ => disk)
    (fun _ => rfl) unit).constant_samples_eq point 0 (fun _ => rfl) (fun _ => rfl)

end Purelib.Approximation.Gaussian.Exponential.Horner

end
