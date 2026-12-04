module
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Rat.Fraction
public import Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Basic
import Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Bounds
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

public section

/-!
# Finite complex logarithm on a reduced Gaussian-rational disk

For a displayed Gaussian rational `z` with `normSq z <= 1/9`, this module
computes finite truncations of

`2 z (1 + z^2/3 + z^4/5 + ...)`.

The ellipsis is descriptive only.  The implementation is a finite Horner
recurrence indexed by a natural depth.  The input is already the reduced
argument `(u - 1) / (u + 1)`; constructing that quotient, proving its
denominator apart, and selecting a logarithm branch are handled separately.
-/

namespace Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample

open Purelib

open Purelib.Approximation.Gaussian.Logarithm.Local

open Purelib.Data.Gaussian

open Purelib.Data.Gaussian.RationalEmbedding

open Purelib.Data.Rat

/-- Compute the canonical Gaussian square of a reduced logarithm argument.

The original Gaussian product supplies the canonical square without choosing a
new argument or logarithm branch. -/
@[expose] def squaredArgument (z : Basic.Canonical) : Basic.Canonical :=
  Basic.canonical (z * z)

/-- The canonical reduced squared argument equals the original argument multiplied by itself. -/
theorem squaredArgument_eq (z : Basic.Canonical) : squaredArgument z = z * z :=
  Basic.canonical_eq _

/-- Squaring preserves the one-ninth quadrance disk for the reduced logarithm argument. -/
theorem squaredArgument_bound {z : Basic.Canonical} (zBound : Norm.Basic.normSq z ≤
  1 / 9) :
    Norm.Basic.normSq (squaredArgument z) ≤ 1 / 9 := by
  rw [squaredArgument_eq, Norm.Basic.normSq_mul]
  calc
    Norm.Basic.normSq z * Norm.Basic.normSq z ≤ (1 / 9 :
      Fraction.Rational) * (1 / 9) :=
      Arithmetic.mul_le_mul_direct zBound zBound
        (Norm.Basic.normSq_nonneg z) (by decide)
    _ ≤ 1 / 9 := by decide

/-- Compute twice the displayed reduced Gaussian argument.

The original rational scalar two multiplies the same Gaussian argument before
canonical readback. -/
@[expose] def outputFactor (z : Basic.Canonical) : Basic.Canonical :=
  Basic.canonical (ComplexLog.scalar 2 * z)

/-- The canonical output factor equals the rational scalar two times the original reduced argument. -/
theorem outputFactor_eq (z : Basic.Canonical) : outputFactor z = ComplexLog.scalar 2 * z :=
  Basic.canonical_eq _

/-- A reduced argument with quadrance at most one ninth gives an output factor with quadrance at most one. -/
theorem outputFactor_bound {z : Basic.Canonical} (zBound : Norm.Basic.normSq z ≤ 1
  / 9) :
    Norm.Basic.normSq (outputFactor z) ≤ 1 := by
  rw [outputFactor_eq, Norm.Basic.normSq_mul, RationalEmbedding.normSq_scalar]
  calc
    (2 : Fraction.Rational) ^ 2 * Norm.Basic.normSq z ≤ 4 * (1 / 9 : Fraction.Rational) := by
      rw [show (2 : Fraction.Rational) ^ 2 = 4 by decide]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct zBound
        (by decide)
    _ ≤ 1 := by decide

/-- The output factor's quadrance is at most four ninths on the displayed reduced disk. -/
theorem outputFactor_bound_four_ninth {z : Basic.Canonical}
    (zBound : Norm.Basic.normSq z ≤ 1 / 9) :
    Norm.Basic.normSq (outputFactor z) ≤ 4 / 9 := by
  rw [outputFactor_eq, Norm.Basic.normSq_mul, RationalEmbedding.normSq_scalar]
  calc
    (2 : Fraction.Rational) ^ 2 * Norm.Basic.normSq z ≤ 4 * (1 / 9 : Fraction.Rational) := by
      rw [show (2 : Fraction.Rational) ^ 2 = 4 by decide]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct zBound
        (by decide)
    _ = 4 / 9 := by decide

/-- Compute the canonical finite Gaussian logarithm Horner sample.

It multiplies twice the original reduced argument by the retained finite Horner value at its squared argument and
starting coefficient index one. -/
@[expose] def sample (z : Basic.Canonical) (depth : Nat) : Basic.Canonical :=
  Basic.canonical (outputFactor z * Basic.horner (squaredArgument z) 1 depth)

/-- The canonical logarithm sample equals its output factor times the displayed finite Horner value. -/
theorem sample_eq (z : Basic.Canonical) (depth : Nat) :
    sample z depth = outputFactor z * Basic.horner (squaredArgument z) 1 depth :=
  Basic.canonical_eq _

/-- Every finite sample of a nonnegative imaginary reduced argument retains at least its input height.

The original Horner factor has real coordinate at least one half. The
actual output factor is twice the same pure-imaginary input, so its
imaginary product has the displayed uniform lower bound at every depth.
-/
theorem im_le_sample_im {z : Basic.Canonical} (zBound : Norm.Basic.normSq z ≤ 1 / 9)
    (real_zero : z.re = 0) (imaginary_nonnegative : 0 ≤ z.im) (depth : Nat) :
    z.im ≤ (sample z depth).im := by
  have lower := Bounds.half_le_horner_re (squaredArgument_bound zBound) depth 1 (by decide)
  have product := Arithmetic.mul_le_mul_of_nonneg_left_direct lower
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 2) imaginary_nonnegative)
  have half : (2 : Fraction.Rational) * (1 / 2) = 1 := by decide
  have input : (2 * z.im) * (1 / 2 : Fraction.Rational) = z.im := by
    calc
      (2 * z.im) * (1 / 2 : Fraction.Rational) = (2 * (1 / 2)) * z.im := by ring1
      _ = z.im := by rewrite [half, Fraction.Field.one_mul]; rfl
  rewrite [input] at product
  have output : (sample z depth).im =
      (2 * z.im) * (Basic.horner (squaredArgument z) 1 depth).re := by
    rewrite [sample_eq, outputFactor_eq, Basic.mul_im, Basic.mul_re, Basic.mul_im]
    dsimp only [ComplexLog.scalar]
    rewrite [real_zero]
    ring1
  rewrite [output]
  exact product

/-- Every finite logarithm sample on the one-ninth reduced disk has squared norm at most four. -/
theorem sample_bounded {z : Basic.Canonical} (zBound : Norm.Basic.normSq z ≤ 1 / 9)
    (depth : Nat) : Norm.Basic.normSq (sample z depth) ≤ 4 := by
  rw [sample_eq, Norm.Basic.normSq_mul]
  calc
    Norm.Basic.normSq (outputFactor z) *
        Norm.Basic.normSq (Basic.horner (squaredArgument z) 1 depth) ≤ 1 * 4 :=
      Arithmetic.mul_le_mul_direct
        (outputFactor_bound zBound)
        (Bounds.horner_bound (squaredArgument_bound zBound) depth 1 (by decide))
        (Norm.Basic.normSq_nonneg _)
        (Fraction.Cast.Order.natCast_pos_direct
          (n := 1) (by decide)).le
    _ = 4 := Fraction.Field.one_mul _

/-- Sharper bound: every displayed local complex-log truncation lies in the closed unit disk. -/
theorem sample_bounded_one {z : Basic.Canonical} (zBound : Norm.Basic.normSq z ≤ 1
  / 9)
    (depth : Nat) : Norm.Basic.normSq (sample z depth) ≤ 1 := by
  rw [sample_eq, Norm.Basic.normSq_mul]
  calc
    Norm.Basic.normSq (outputFactor z) *
        Norm.Basic.normSq (Basic.horner (squaredArgument z) 1 depth) ≤
      (4 / 9 : Fraction.Rational) * (9 / 4) :=
        Arithmetic.mul_le_mul_direct
          (outputFactor_bound_four_ninth zBound)
          (Bounds.horner_bound_nine_four (squaredArgument_bound zBound)
            depth 1 (by decide))
          (Norm.Basic.normSq_nonneg _) (by decide)
    _ = 1 := by decide

/-- Every finite local logarithm sample has quadrance at most nine times its original reduced input's quadrance.

The estimate retains the actual finite Horner depth. The original
nine-fourths bound for its Horner factor supplies the estimate even when a
smaller input disk is available inside the admitted one-ninth disk.
-/
theorem sample_normSq_le_nine {z : Basic.Canonical} (zBound : Norm.Basic.normSq z ≤ 1 / 9)
    (depth : Nat) : Norm.Basic.normSq (sample z depth) ≤ 9 * Norm.Basic.normSq z := by
  rw [sample_eq, Norm.Basic.normSq_mul, outputFactor_eq, Norm.Basic.normSq_mul,
    RationalEmbedding.normSq_scalar, show (2 : Fraction.Rational) ^ 2 = 4 by decide]
  calc
    (4 * Norm.Basic.normSq z) * Norm.Basic.normSq (Basic.horner (squaredArgument z) 1 depth) ≤
        (4 * Norm.Basic.normSq z) * (9 / 4) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Bounds.horner_bound_nine_four (squaredArgument_bound zBound) depth 1 (by decide))
        (Arithmetic.mul_nonneg_direct (by decide) (Norm.Basic.normSq_nonneg z))
    _ = (4 * (9 / 4 : Fraction.Rational)) * Norm.Basic.normSq z := by ring1
    _ = 9 * Norm.Basic.normSq z := by rw [show (4 : Fraction.Rational) * (9 / 4) = 9 by decide]

/-- Later logarithm Horner samples obey the earlier quarter-power bound.

The retained index ordering supplies its exact natural difference. Factoring the
same finite Horner readings bounds their squared distance by five times the
earlier quarter-power. -/
theorem sample_later_close {z : Basic.Canonical} (zBound : Norm.Basic.normSq z ≤ 1
  / 9)
    {earlier later : Nat} (order : earlier ≤ later) :
    Norm.Basic.normSq (sample z later - sample z earlier) ≤
      5 * (1 / 4 : Fraction.Rational) ^ earlier := by
  let extra := later - earlier
  have laterRead : later = earlier + extra :=
    (Data.Nat.Subtraction.add_sub_of_le order).symm
  rw [laterRead]
  rw [sample_eq, sample_eq]
  have identity :
      outputFactor z * Basic.horner (squaredArgument z) 1 (earlier + extra) -
          outputFactor z * Basic.horner (squaredArgument z) 1 earlier =
        outputFactor z *
          (Basic.horner (squaredArgument z) 1 (earlier + extra) -
            Basic.horner (squaredArgument z) 1 earlier) := by
    apply Basic.ext <;>
      simp only [Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im] <;> ring1
  rw [identity, Norm.Basic.normSq_mul]
  calc
    Norm.Basic.normSq (outputFactor z) *
        Norm.Basic.normSq
          (Basic.horner (squaredArgument z) 1 (earlier + extra) -
            Basic.horner (squaredArgument z) 1 earlier) ≤
        (4 / 9 : Fraction.Rational) *
          (10 * (1 / 4 : Fraction.Rational) ^ earlier) := by
      apply Arithmetic.mul_le_mul_direct
      · rw [outputFactor_eq, Norm.Basic.normSq_mul, RationalEmbedding.normSq_scalar]
        calc
          (2 : Fraction.Rational) ^ 2 * Norm.Basic.normSq z ≤ 4 * (1 / 9 : Fraction.Rational) :=
            by
            rw [show (2 : Fraction.Rational) ^ 2 = 4 by decide]
            exact Arithmetic.mul_le_mul_of_nonneg_left_direct
              zBound (by decide)
          _ = 4 / 9 := by decide
      · exact Bounds.horner_add_depth_close (squaredArgument_bound zBound)
          earlier extra 1 (by decide)
      · exact Norm.Basic.normSq_nonneg _
      · decide
    _ ≤ 5 * (1 / 4 : Fraction.Rational) ^ earlier := by
      have powerNonnegative :
          0 ≤ (1 / 4 : Fraction.Rational) ^ earlier :=
        Arithmetic.pow_nonneg_direct (by decide) earlier
      calc
        (4 / 9 : Fraction.Rational) *
            (10 * (1 / 4 : Fraction.Rational) ^ earlier) =
            (40 / 9 : Fraction.Rational) * (1 / 4 : Fraction.Rational) ^ earlier := by
          calc
            (4 / 9 : Fraction.Rational) *
                (10 * (1 / 4 : Fraction.Rational) ^ earlier) =
                ((4 / 9 : Fraction.Rational) * 10) *
                  (1 / 4 : Fraction.Rational) ^ earlier := by
              rw [Fraction.Field.mul_assoc]
            _ = (40 / 9 : Fraction.Rational) *
                  (1 / 4 : Fraction.Rational) ^ earlier := by
              rw [show (4 / 9 : Fraction.Rational) * 10 = 40 / 9 by
                rw [Fraction.Field.div_eq_mul_inv_direct,
                  Fraction.Field.div_eq_mul_inv_direct]
                ring1]
        _ ≤ 5 * (1 / 4 : Fraction.Rational) ^ earlier :=
          Arithmetic.mul_le_mul_of_nonneg_right_direct
            (by
              apply (Field.div_le_iff_pos
                (Fraction.Cast.Order.natCast_pos_direct
                  (n := 9) (by decide))).2
              calc
                (40 : Fraction.Rational) ≤ 45 :=
                  Fraction.Cast.Order.natCast_le_direct (by decide)
                _ = 5 * 9 := by ring1)
            powerNonnegative
end Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample

end
