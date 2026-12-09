module

public import Purelib.Approximation.Gaussian.Sequence
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Nat.Order

/-!
# Retained tails of finite Gaussian sample approximations

A finite base index clamps later requests while retaining the original
samples, bounds and refinement operation. Cofinality supplies the finite
operational comparison with the original approximation.
-/

public section

namespace Purelib.Approximation.Gaussian.Sequence.ApproximationData

open Purelib.Data.Nat
open Purelib.Approximation.Gaussian.Equivalence

/-- Clamp every sample index to a retained finite base index.

The approximation reuses the original samples, bounds and refinement procedure through max, preserving an executable
total state type. -/
@[expose] def tail (source : ApproximationData) (base : Nat) : ApproximationData where
  sample index := source.sample (max base index)
  radiusSq index := source.radiusSq (max base index)
  radiusSq_nonneg index := source.radiusSq_nonneg (max base index)
  later_close := by
    intro earlier later order
    apply source.later_close
    rewrite [Order.max_eq_natMax, Order.max_eq_natMax]
    exact Order.max_le_max (Nat.le_refl base) order
  refineIndex current target positive :=
    source.refineIndex (max base current) target positive
  refineIndex_ge := by
    intro current target positive
    apply Nat.le_trans _ (source.refineIndex_ge (max base current) target positive)
    rewrite [Order.max_eq_natMax]
    exact Order.le_max_right base current
  refineIndex_accurate := by
    intro current target positive
    have baseLe : base ≤ source.refineIndex (max base current) target positive :=
      Nat.le_trans
        ((Order.max_eq_natMax base current).symm ▸ Order.le_max_left base current)
        (source.refineIndex_ge (max base current) target positive)
    have maximumReadback :
        max base (source.refineIndex (max base current) target positive) =
          source.refineIndex (max base current) target positive := by
      change (if base ≤ source.refineIndex (max base current) target positive then
          source.refineIndex (max base current) target positive else base) = _
      exact ite_eq_left baseLe
    rewrite [maximumReadback]
    exact source.refineIndex_accurate (max base current) target positive
  centerBound := source.centerBound
  centerBound_nonneg := source.centerBound_nonneg
  sample_bounded index := source.sample_bounded (max base index)

/-- A tailed approximation reads the original sample at the maximum of base and requested index. -/
theorem tail_sample (source : ApproximationData) (base index : Nat) :
    (tail source base).sample index = source.sample (max base index) := rfl

/-- A clamped tail retains the original center bound exactly. -/
theorem tail_centerBound (source : ApproximationData) (base : Nat) :
    (source.tail base).centerBound = source.centerBound := rfl

/-- A finite clamped tail is operationally equivalent to its original sample approximation.

The comparison uses the original finite request with its right start at or
beyond the retained base. Later tail samples are actual original samples. -/
@[expose] def tail_equivalent (source : ApproximationData) (base : Nat) :
    Equivalent source (source.tail base) where
  compare := by
    intro leftStart rightStart target positive
    let original := (Equivalent.refl source).compare leftStart (max base rightStart) target positive
    exact
      { leftIndex := original.leftIndex
        rightIndex := original.rightIndex
        left_ge := original.left_ge
        right_ge := ((Order.max_eq_natMax base rightStart).symm ▸ Order.le_max_right base rightStart).trans
          original.right_ge
        close := by
          intro leftLater rightLater leftOrder rightOrder
          change Purelib.Data.Gaussian.Norm.Basic.normSq
            (source.sample leftLater - source.sample (max base rightLater)) < target
          exact original.close leftOrder
            (rightOrder.trans ((Order.max_eq_natMax base rightLater).symm ▸ Order.le_max_right base rightLater)) }

end Purelib.Approximation.Gaussian.Sequence.ApproximationData
