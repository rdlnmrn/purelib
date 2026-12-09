module

public import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Reversal of a strict crossing

The second original segment is reversed without changing the retained point or
first parameter. Resolved decisions on independently retained attempts agree.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement.DiagonalCrossing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.Crossing.Chain (point)

/-- Reverse the second segment while retaining the crossing and first parameter.

The second parameter is complemented, including for endpoints and collapsed
segments; the affine reading remains the original retained coordinate.
-/
@[expose] def reverseSecond {a b c d : Canonical} (value : DiagonalCrossing a b c d) :
    DiagonalCrossing a d c b := by
  have bounds := reverse_bounds value.secondTime value.secondLower value.secondUpper
  have reading := reverse_point (point b) (point d) value.secondTime
  exact ⟨value.crossing, value.first,
    ⟨1 - value.secondTime, bounds.1, bounds.2, (value.second_eq.trans reading).symm⟩⟩

/-- Reversal preserves both strict interior bounds of each segment parameter. -/
theorem reverseSecond_strict {a b c d : Canonical} (value : DiagonalCrossing a b c d)
    (strict : value.Strict) : value.reverseSecond.Strict := by
  refine ⟨strict.1, strict.2.1, Arithmetic.sub_pos_direct strict.2.2.2, ?_⟩
  apply Arithmetic.lt_of_sub_pos_direct
  change 0 < 1 - (1 - value.secondTime)
  have same : (1 : Rational) - (1 - value.secondTime) = value.secondTime := by ring1
  rw [same]
  exact strict.2.2.1

/-- The crossing indicator of a retained strict decision; unresolved is zero. -/
@[expose] def StrictDecision.weight {a b c d : Canonical} {work : Attempt a b c d} :
    StrictDecision work → Nat
  | .crossing _ _ => 1
  | .excluded _ => 0
  | .unresolved _ => 0

/-- Resolved strict decisions agree after reversing the second original segment.

The attempts and their intersection results may be independently retained. The
proof transfers actual strict witnesses against the opposite exclusion; it does
not identify the attempts or their computed witnesses.
-/
theorem StrictDecision.weight_reverseSecond {a b c d : Canonical}
    {work : Attempt a b c d} {reversedWork : Attempt a d c b}
    (left : StrictDecision work) (right : StrictDecision reversedWork)
    (leftResolved : left.Resolved) (rightResolved : right.Resolved) :
    left.weight = right.weight := by
  cases left with
  | crossing value strict =>
    cases right with
    | crossing _ _ => rfl
    | excluded reject => exact False.elim (reject value.reverseSecond (value.reverseSecond_strict strict))
    | unresolved _ => exact False.elim rightResolved
  | excluded reject =>
    cases right with
    | crossing value strict => exact False.elim (reject value.reverseSecond (value.reverseSecond_strict strict))
    | excluded _ => rfl
    | unresolved _ => exact False.elim rightResolved
  | unresolved _ => exact False.elim leftResolved

/-- Complete decisions on the actual retained attempts have symmetric crossing weights. -/
theorem Attempt.strictComplete_weight_reverseSecond {a b c d : Canonical}
    (work : Attempt a b c d) (result : Intersection work)
    (reversedWork : Attempt a d c b) (reversedResult : Intersection reversedWork) :
    (work.strictComplete result).val.weight = (reversedWork.strictComplete reversedResult).val.weight :=
  StrictDecision.weight_reverseSecond _ _ (work.strictComplete result).property
    (reversedWork.strictComplete reversedResult).property

end Purelib.Geometry.Triangles.BoxRefinement.DiagonalCrossing
