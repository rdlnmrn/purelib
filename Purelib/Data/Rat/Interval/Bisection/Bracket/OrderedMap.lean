module

public import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Ordered original inverse brackets for two pointwise ordered maps -/

namespace Purelib.Data.Rat.Interval.Bisection.Bracket

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {first last : Rational → Rational} {target : Rational}

/-- A right or equal ordering of two original inverse brackets persists after a simultaneous step. -/
private theorem bisect_order (low : Bracket first target) (high : Bracket last target)
    (ordered : ∀ point, first point ≤ last point)
    (before : low.interval = high.interval ∨ high.interval.upper ≤ low.interval.lower) :
    low.bisect.interval = high.bisect.interval ∨ high.bisect.interval.upper ≤ low.bisect.interval.lower := by
  rcases before with same | separated
  · let pivot := midpoint low.interval
    have pivot_eq : midpoint high.interval = pivot := congrArg midpoint same.symm
    by_cases yesHigh : last pivot ≤ target
    · have yesLow := (ordered pivot).trans yesHigh
      have actualHigh : last (midpoint high.interval) ≤ target := (congrArg last pivot_eq).symm ▸ yesHigh
      dsimp only [bisect]
      rw [dite_eq_left yesLow, dite_eq_left actualHigh]
      exact .inl ((Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
        ⟨pivot_eq.symm, congrArg Interval.Bounds.upper same⟩)
    · have actualHigh : ¬ last (midpoint high.interval) ≤ target := fun accepted =>
        yesHigh ((congrArg last pivot_eq) ▸ accepted)
      by_cases yesLow : first pivot ≤ target
      · dsimp only [bisect]
        rw [dite_eq_left yesLow, dite_eq_right actualHigh]
        exact .inr pivot_eq.le
      · dsimp only [bisect]
        rw [dite_eq_right yesLow, dite_eq_right actualHigh]
        exact .inl ((Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
          ⟨congrArg Interval.Bounds.lower same, pivot_eq.symm⟩)
  · exact .inr (high.bisect_refines.2.trans (separated.trans low.bisect_refines.1))

/-- Increasing the source map moves the retained inside marker weakly to the left.

The two original finite computations begin on the same parameter span.
At each stage the intervals agree or their interiors are already ordered
and disjoint. Equal midpoint values use the original right-half convention.
-/
public theorem refine_lower_of_le (low : Bracket first target) (high : Bracket last target)
    (same : low.interval = high.interval) (ordered : ∀ point, first point ≤ last point) (depth : Nat) :
    (latest (high.refine depth)).interval.lower ≤ (latest (low.refine depth)).interval.lower := by
  have comparison : ∀ index : Nat,
      (latest (low.refine index)).interval = (latest (high.refine index)).interval ∨
        (latest (high.refine index)).interval.upper ≤ (latest (low.refine index)).interval.lower := by
    intro index
    induction index with
    | zero =>
      rw [refine_latest_zero, refine_latest_zero]
      exact .inl same
    | succ index retained =>
      rw [refine_latest_succ, refine_latest_succ]
      exact bisect_order _ _ ordered retained
  rcases comparison depth with equal | separated
  · exact (congrArg Interval.Bounds.lower equal).symm.le
  · exact (latest (high.refine depth)).interval.valid.trans separated

end Purelib.Data.Rat.Interval.Bisection.Bracket
