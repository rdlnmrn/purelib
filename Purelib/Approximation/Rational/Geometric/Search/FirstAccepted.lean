module

public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Compare paid geometric search stages -/

namespace Purelib.Approximation.Rational.Geometric.Search

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_scale_mono)
open Purelib.Data.Rat.Fraction (Rational)

/-- The original finite scan returns no later than any requested candidate that pays the target. -/
private theorem scanFirstBelow_le_paid (scale target : Rational) {later : Nat}
    (paid : quarterRadius scale later < target) :
    ∀ current fuel, current ≤ later → scanFirstBelow scale target current fuel ≤ later
  | current, 0, ordered => ordered
  | current, fuel + 1, ordered => by
      rw [scanFirstBelow]
      split
      · exact ordered
      · rename_i insufficient
        have advanced : current + 1 ≤ later := by
          cases Nat.lt_or_eq_of_le ordered with
          | inl earlier => exact earlier
          | inr same => exact (insufficient (same.symm ▸ paid)).elim
        exact scanFirstBelow_le_paid scale target paid (current + 1) fuel advanced

/-- The actual retained paid selection comes no later than a candidate that pays its original target. -/
public theorem Selection.stage_le_of_accurate {scale target : Rational} {current later : Nat}
    (selection : Selection scale current target) (ordered : current ≤ later)
    (paid : quarterRadius scale later < target) : selection.stage ≤ later := by
  rw [selection.stage_eq]
  exact scanFirstBelow_le_paid scale target paid current selection.fuel ordered

/-- A selection with a larger scale and a tighter target pays the first selection by its own retained stage. -/
public theorem Selection.stage_le_of_dominates {smallScale largeScale loose tight : Rational}
    {firstStart lastStart : Nat} (first : Selection smallScale firstStart loose)
    (last : Selection largeScale lastStart tight) (starts : firstStart ≤ lastStart)
    (scales : smallScale ≤ largeScale) (targets : tight ≤ loose) : first.stage ≤ last.stage :=
  first.stage_le_of_accurate (Nat.le_trans starts last.lower)
    (lt_of_le_of_lt (quarterRadius_scale_mono scales last.stage)
      (lt_of_lt_of_le (last.later_accurate (Nat.le_refl last.stage)) targets))

end Purelib.Approximation.Rational.Geometric.Search
