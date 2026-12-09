module

import Purelib.Data.Rat.Fraction
public import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Field
import Init.Prelude
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Projective.Homography.Norm

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Approximation.Gaussian.Sequence.Geometric


open Purelib.Data.Rat

section
@[expose] public section

/-!
# Automatic finite transport for progressive quadratic traces

The semantic trace layer records five Gaussian-rational sequences with one
geometric modulus and one centre bound.  This file proves that the elementary
finite channel algebra computes new moduli and bounds.  Multiplication and
composition can consequently synthesize their `Trace.Transport` records;
callers no longer have to restate continuity as an external premise.

Reciprocal transport is intentionally not inferred from pointwise
nonzeroness.  Its constructive interface, added below, requires a displayed
positive lower quadrance valid at every finite stage.
-/

namespace Purelib.Approximation.Gaussian.Sequence.Geometric.Channel
section Channel

/-- A displayed positive lower quadrance is precisely the finite evidence needed to transport a reciprocal channel. -/
def reciprocal {source : Nat →
  Data.Gaussian.Basic.Canonical} (channel : Channel source)
    (lower : Fraction.Rational) (lowerPositive : 0 < lower)
    (lowerBound : ∀ index, lower ≤ Basic.normSq (source index)) :
    Channel (fun index => Data.Gaussian.Field.inv (source index)) where
  errorScale := channel.errorScale * (lower⁻¹ * lower⁻¹)
  errorScale_nonneg :=
    Fraction.Order.Arithmetic.mul_nonneg_direct channel.errorScale_nonneg
      (Fraction.Order.Arithmetic.mul_nonneg_direct
        (Fraction.Order.Field.inv_pos_direct lowerPositive).le
        (Fraction.Order.Field.inv_pos_direct lowerPositive).le)
  later_close := by
    intro earlier later order
    rw [← Data.Gaussian.Field.inv_eq, ← Data.Gaussian.Field.inv_eq]
    have bound := Geometry.Projective.Homography.normSq_inv_sub_inv_le lowerPositive lowerPositive
      (lowerBound later) (lowerBound earlier)
    have factor := Fraction.Order.Arithmetic.mul_nonneg_direct (Fraction.Order.Field.inv_pos_direct lowerPositive).le
      (Fraction.Order.Field.inv_pos_direct lowerPositive).le
    exact bound.trans ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (channel.later_close order)
      factor).trans_eq (quarterRadius_mul _ _ _))
  centerBound := lower⁻¹
  centerBound_nonneg :=
    (Fraction.Order.Field.inv_pos_direct lowerPositive).le
  bounded := by
    intro index
    have nonzero : source index ≠ 0 := by
      intro zero
      have bound := lowerBound index
      rw [zero, Basic.normSq_zero] at bound
      exact (not_le_of_gt lowerPositive) bound
    change Basic.normSq (Data.Gaussian.Field.inv (source index)) ≤ lower⁻¹
    rw [Data.Gaussian.Field.normSq_inv _ nonzero]
    exact Fraction.Order.Field.inv_le_inv_of_pos_direct lowerPositive
      (lowerBound index)

end Channel

end Purelib.Approximation.Gaussian.Sequence.Geometric.Channel

end
