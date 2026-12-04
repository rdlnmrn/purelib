module

public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Order of the actual finite quarter-radius search -/

public section

namespace Purelib.Approximation.Rational.Geometric.Search

open Purelib.Data.Rat.Fraction (Rational)

/-- The bounded scan stops at or before any adequate later stage.

A failed test can proceed to the next stage only if the adequate stage
lies strictly after the current one. Exhausting the scan also satisfies
the claimed upper bound. -/
private theorem scanFirstBelow_le_of_accurate (scale target : Rational) {stage : Nat}
    (accurate : quarterRadius scale stage < target) :
    ∀ current fuel, current ≤ stage → scanFirstBelow scale target current fuel ≤ stage
  | current, 0, ordered => ordered
  | current, fuel + 1, ordered => by
      rw [scanFirstBelow]
      split
      · exact ordered
      · rename_i failed
        exact scanFirstBelow_le_of_accurate scale target accurate (current + 1) fuel
          (Nat.lt_of_le_of_ne ordered (fun same => failed (same.symm ▸ accurate)))

/-- A weaker positive tolerance needs no later canonical search stage than the original request. -/
theorem firstQuarterBelow_anti_target (scale : Rational) (scaleNonnegative : 0 ≤ scale)
    (current : Nat) {strict weak : Rational} (strictPositive : 0 < strict) (ordered : strict ≤ weak) :
    firstQuarterBelow scale current weak ≤ firstQuarterBelow scale current strict := by
  have paid := firstQuarterBelow_accurate scale scaleNonnegative current strict strictPositive
  rw [firstQuarterBelow_eq_scan scale current weak]
  exact scanFirstBelow_le_of_accurate scale weak (paid.trans_le ordered) current _
    (firstQuarterBelow_ge scale current strict)

/-- An adequate stage above the original start bounds the stage returned by the original search. -/
theorem firstQuarterBelow_le_of_accurate (scale target : Rational) {start stage : Nat}
    (ordered : start ≤ stage) (paid : quarterRadius scale stage < target) :
    firstQuarterBelow scale start target ≤ stage := by
  rw [firstQuarterBelow_eq_scan]
  exact scanFirstBelow_le_of_accurate scale target paid start _ ordered

/-- Continuing the original search at a smaller positive target gives its direct result at that target.

Both searches reach their respective first adequate stages. The earlier
selected stage lies below the tighter search result, so the two tight
searches have the same first adequate stage. -/
theorem firstQuarterBelow_continue (scale : Rational) (scaleNonnegative : 0 ≤ scale)
    (start : Nat) {strict weak : Rational} (strictPositive : 0 < strict) (ordered : strict ≤ weak) :
    firstQuarterBelow scale (firstQuarterBelow scale start weak) strict =
      firstQuarterBelow scale start strict := by
  have before := firstQuarterBelow_anti_target scale scaleNonnegative start strictPositive ordered
  have direct := firstQuarterBelow_accurate scale scaleNonnegative start strict strictPositive
  have later := firstQuarterBelow_accurate scale scaleNonnegative
    (firstQuarterBelow scale start weak) strict strictPositive
  have startLe := (firstQuarterBelow_ge scale start weak).trans
    (firstQuarterBelow_ge scale (firstQuarterBelow scale start weak) strict)
  exact Nat.le_antisymm
    (firstQuarterBelow_le_of_accurate scale strict before direct)
    (firstQuarterBelow_le_of_accurate scale strict startLe later)

end Purelib.Approximation.Rational.Geometric.Search

end
