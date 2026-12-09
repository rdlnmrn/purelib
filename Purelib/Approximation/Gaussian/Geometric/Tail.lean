module

import Purelib.Data.Gaussian.Norm.Bounds

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Sequence.Tail
public import Purelib.Data.Nat.Order
public import Purelib.Approximation.Gaussian.Sequence.Equivalence

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Retained geometric tails

A finite floor clamps sampling indices while preserving the original sample
function, conservative geometric scale and disk bound. Its operational
comparison with the original approximation uses the same cofinal requests.
-/

public section

namespace Purelib.Approximation.Gaussian.Geometric.GeometricApproximation

open Purelib
open Purelib.Data.Nat
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Rational.Geometric

/-- Clamp geometric sample indices to a retained floor while preserving the original scale and disk bound. -/
@[expose] def tail (source : GeometricApproximation) (floor : Nat) : GeometricApproximation where
  sample index := source.sample (max floor index)
  errorScale := source.errorScale
  errorScale_nonneg := source.errorScale_nonneg
  later_close := by
    intro earlier later order
    have sampleOrder : max floor earlier ≤ max floor later := by
      rw [Order.max_eq_natMax, Order.max_eq_natMax]
      exact Order.max_le_max (Nat.le_refl floor) order
    have indexOrder : earlier ≤ max floor earlier :=
      (Order.max_eq_natMax floor earlier).symm ▸ Order.le_max_right floor earlier
    exact (source.later_close sampleOrder).trans (quarterRadius_antitone source.errorScale_nonneg indexOrder)
  centerBound := source.centerBound
  centerBound_nonneg := source.centerBound_nonneg
  sample_bounded index := source.sample_bounded (max floor index)

/-- A geometric tail reads the same original sample at the retained maximum index. -/
theorem tail_sample (source : GeometricApproximation) (floor index : Nat) :
    (source.tail floor).sample index = source.sample (max floor index) := rfl

/-- A geometric tail is operationally equivalent to its original finite-request approximation.

The original approximation's cofinal tail comparison supplies the requests.
Pointwise equality bridges its retained radius schedule to the conservative
geometric schedule without changing any sampled values.
-/
@[expose] def tail_equivalent (source : GeometricApproximation) (floor : Nat) :
    Equivalent source.toApproximation (source.tail floor).toApproximation :=
  (source.toApproximation.tail_equivalent floor).trans
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq (source.toApproximation.tail floor)
      (source.tail floor).toApproximation (by intro index; rfl))

/-- Two independently chosen observations beyond one retained floor satisfy that same original movement allowance. -/
theorem samples_sub_of_floor_le (source : GeometricApproximation) (floor first last : Nat)
    (firstLater : floor ≤ first) (lastLater : floor ≤ last) :
    Purelib.Data.Gaussian.Norm.Basic.normSq (source.sample first - source.sample last) ≤
      quarterRadius source.errorScale floor := by
  by_cases ordered : first ≤ last
  · exact (Purelib.Data.Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le
      ((source.later_close ordered).trans (quarterRadius_antitone source.errorScale_nonneg firstLater))
  · exact (source.later_close (Nat.le_of_not_ge ordered)).trans
      (quarterRadius_antitone source.errorScale_nonneg lastLater)

/-- A single anchor and its movement allowance bound the quadrance of every later sample from below. -/
theorem normSq_lower_of_anchor (source : GeometricApproximation) {anchor index : Nat} (later : anchor ≤ index) :
    Data.Gaussian.Norm.Basic.normSq (source.sample anchor) / 2 - quarterRadius source.errorScale anchor ≤
      Data.Gaussian.Norm.Basic.normSq (source.sample index) := by
  apply (Data.Rat.Fraction.Order.Arithmetic.sub_le_iff_le_add_direct).2
  have triangle := (Data.Rat.Fraction.Order.Arithmetic.sub_le_iff_le_add_direct).1
    (Data.Gaussian.Norm.Bounds.half_normSq_sub_le_normSq_sub (source.sample anchor) (source.sample index))
  have movement := source.samples_sub_of_floor_le anchor anchor index (Nat.le_refl _) later
  exact (triangle.trans (Data.Rat.Fraction.Order.Arithmetic.add_le_add_right_direct movement _)).trans_eq (add_comm _ _)

end Purelib.Approximation.Gaussian.Geometric.GeometricApproximation
