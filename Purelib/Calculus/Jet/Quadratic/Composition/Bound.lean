module

public import Purelib.Calculus.Jet.Quadratic.Bounds
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Gaussian.Norm.Bounds
public import Mathlib.Algebra.Field.Defs
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

/-!
# Quadratic composition on retained bounded increments

The original increment bound controls inner displacement through its slope
and quadratic factor. A supplied displacement sensitivity then transports
the outer remainder, retaining both original certificates and their exact
composed values, slope and remainder.
-/

public section

namespace Purelib.Calculus.Jet.Quadratic.Basic.Certificate

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Rat

/-- Compute a displacement sensitivity using the retained upper bound on increment quadrance. -/
@[expose] def sensitivityAt {increment : Basic.Canonical} (certificate : Certificate increment)
    (bound : Fraction.Rational) : Fraction.Rational :=
  2 * (Basic.Canonical.normSq certificate.slope + certificate.factor * bound)

/-- A nonnegative increment bound gives a nonnegative retained displacement sensitivity. -/
theorem sensitivityAt_nonnegative {increment : Basic.Canonical} (certificate : Certificate increment)
    {bound : Fraction.Rational} (nonnegative : 0 ≤ bound) : 0 ≤ certificate.sensitivityAt bound :=
  Order.Arithmetic.mul_nonneg_direct (by decide)
    ((Fraction.Field.zero_add 0).symm.trans_le (Order.Arithmetic.add_le_add_direct
      (Basic.Canonical.normSq_nonneg certificate.slope)
      (Order.Arithmetic.mul_nonneg_direct certificate.factor_nonneg nonnegative)))

/-- The exact original displacement is bounded by its retained sensitivity on any bounded increment disk. -/
theorem movement_le_of_increment_bound {increment : Basic.Canonical} (certificate : Certificate increment)
    {bound : Fraction.Rational} (within : Basic.Canonical.normSq increment ≤ bound) :
    Basic.Canonical.normSq (certificate.output - certificate.base) ≤
      certificate.sensitivityAt bound * Basic.Canonical.normSq increment := by
  have identity : certificate.output - certificate.base = increment * certificate.slope + certificate.remainder := by
    calc
      certificate.output - certificate.base =
          (certificate.output - certificate.base - increment * certificate.slope) + increment * certificate.slope :=
        (sub_add_cancel _ _).symm
      _ = increment * certificate.slope + certificate.remainder := by
        rw [certificate.expansion, Basic.Canonical.add_comm]
  have squareBound : Basic.Canonical.normSq increment ^ 2 ≤ bound * Basic.Canonical.normSq increment := by
    rw [pow_two]
    exact Order.Arithmetic.mul_le_mul_of_nonneg_right_direct within (Basic.Canonical.normSq_nonneg increment)
  have remainderBound := certificate.remainder_le.trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squareBound certificate.factor_nonneg)
  rw [identity]
  have triangle := Norm.Bounds.normSq_add_le_two (increment * certificate.slope) certificate.remainder
  rw [Norm.Basic.normSq_eq_canonical, Norm.Basic.normSq_eq_canonical, Norm.Basic.normSq_eq_canonical,
    Basic.Canonical.normSq_mul] at triangle
  exact triangle.trans ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) remainderBound) (by decide)).trans_eq
      (by unfold sensitivityAt; ring1))

/-- Compose the original certificates using a retained bound on inner displacement.

The slope and remainder are their actual chain-rule products and sum.
The supplied nonnegative sensitivity controls the outer displacement and
therefore computes the same compositional quadratic factor.
-/
@[expose] def composeWithSensitivity {increment : Basic.Canonical} (inner : Certificate increment)
    (outer : Certificate (inner.output - inner.base)) (sensitivity : Fraction.Rational)
    (sensitivity_nonnegative : 0 ≤ sensitivity)
    (movement : Basic.Canonical.normSq (inner.output - inner.base) ≤
      sensitivity * Basic.Canonical.normSq increment) : Certificate increment := by
  let factor := 2 *
    (Basic.Canonical.normSq outer.slope * inner.factor + outer.factor * sensitivity ^ 2)
  let remainder := inner.remainder * outer.slope + outer.remainder
  have factorNonnegative : 0 ≤ factor := by
    dsimp only [factor]
    exact Order.Arithmetic.mul_nonneg_direct (by decide)
      ((Fraction.Field.zero_add 0).symm.trans_le (Order.Arithmetic.add_le_add_direct
        (Order.Arithmetic.mul_nonneg_direct
          (Basic.Canonical.normSq_nonneg outer.slope) inner.factor_nonneg)
        (Order.Arithmetic.mul_nonneg_direct outer.factor_nonneg
          (Order.Arithmetic.pow_nonneg_direct
            sensitivity_nonnegative 2))))
  refine
    { base := outer.base
      slope := inner.slope * outer.slope
      output := outer.output
      remainder := remainder
      expansion := ?_
      factor := factor
      factor_nonneg := factorNonnegative
      remainder_le := ?_ }
  · dsimp only [remainder]
    rw [← outer.expansion, ← inner.expansion]
    apply Basic.ext <;>
      simp only [Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im] <;> ring1
  · have innerMovement := movement
    have movementSquare :
        Basic.Canonical.normSq (inner.output - inner.base) ^ 2 ≤
          (sensitivity * Basic.Canonical.normSq increment) ^ 2 :=
      Order.Arithmetic.pow_le_pow_direct
        (Basic.Canonical.normSq_nonneg (inner.output - inner.base)) innerMovement 2
    have firstBound :
        Basic.Canonical.normSq (inner.remainder * outer.slope) ≤
          (Basic.Canonical.normSq outer.slope * inner.factor) * Basic.Canonical.normSq increment ^ 2 := by
      rw [Basic.Canonical.normSq_mul]
      calc
        Basic.Canonical.normSq inner.remainder * Basic.Canonical.normSq outer.slope ≤
            (inner.factor * Basic.Canonical.normSq increment ^ 2) *
              Basic.Canonical.normSq outer.slope :=
          Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
            inner.remainder_le (Basic.Canonical.normSq_nonneg outer.slope)
        _ = (Basic.Canonical.normSq outer.slope * inner.factor) *
            Basic.Canonical.normSq increment ^ 2 := by ring1
    have secondBound : Basic.Canonical.normSq outer.remainder ≤
        (outer.factor * sensitivity ^ 2) * Basic.Canonical.normSq increment ^ 2 := by
      calc
        Basic.Canonical.normSq outer.remainder ≤
            outer.factor * Basic.Canonical.normSq (inner.output - inner.base) ^ 2 :=
          outer.remainder_le
        _ ≤ outer.factor * (sensitivity * Basic.Canonical.normSq increment) ^ 2 :=
          Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
            movementSquare outer.factor_nonneg
        _ = (outer.factor * sensitivity ^ 2) *
            Basic.Canonical.normSq increment ^ 2 := by ring1
    dsimp only [remainder, factor]
    calc
      Basic.Canonical.normSq (inner.remainder * outer.slope + outer.remainder) ≤
          2 * (Basic.Canonical.normSq (inner.remainder * outer.slope) +
            Basic.Canonical.normSq outer.remainder) := by
              simpa only [Norm.Basic.normSq_eq_canonical] using
                Norm.Bounds.normSq_add_le_two (inner.remainder * outer.slope) outer.remainder
      _ ≤ 2 *
          (((Basic.Canonical.normSq outer.slope * inner.factor) *
              Basic.Canonical.normSq increment ^ 2) +
            ((outer.factor * sensitivity ^ 2) *
              Basic.Canonical.normSq increment ^ 2)) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Order.Arithmetic.add_le_add_direct firstBound secondBound) (by decide)
      _ = 2 *
          (Basic.Canonical.normSq outer.slope * inner.factor +
            outer.factor * sensitivity ^ 2) * Basic.Canonical.normSq increment ^ 2 := by
        ring1

/-- Compose the same original certificates on an arbitrary retained bound for increment quadrance. -/
@[expose] def composeOnBound {increment : Basic.Canonical} (inner : Certificate increment)
    (outer : Certificate (inner.output - inner.base)) (bound : Fraction.Rational)
    (within : Basic.Canonical.normSq increment ≤ bound) : Certificate increment :=
  inner.composeWithSensitivity outer (inner.sensitivityAt bound)
    (inner.sensitivityAt_nonnegative ((Basic.Canonical.normSq_nonneg increment).trans within))
    (inner.movement_le_of_increment_bound within)

end Purelib.Calculus.Jet.Quadratic.Basic.Certificate
