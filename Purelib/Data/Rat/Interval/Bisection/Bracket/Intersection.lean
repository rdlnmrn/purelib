module

public import Purelib.Data.Rat.Interval.Bisection.Bracket

/-! # Common enclosures from independent brackets on the same rational map -/

namespace Purelib.Data.Rat.Interval.Bisection.Bracket

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {firstMap lastMap : Rational → Rational} {target : Rational}

/-- Independent brackets on the same strictly increasing map cannot pass one another.

Both intervals are contained in a common parameter domain. Agreement is
pointwise, so the retained original bracket maps need no equality of functions.
-/
public theorem overlaps (before : Bracket firstMap target) (after : Bracket lastMap target)
    (domain : Bounds) (firstInside : before.interval.Refines domain) (lastInside : after.interval.Refines domain)
    (value_eq : ∀ parameter, firstMap parameter = lastMap parameter)
    (monotone : ∀ {a b}, domain.Contains a → domain.Contains b → a < b → firstMap a < firstMap b) :
    before.interval.lower ≤ after.interval.upper ∧ after.interval.lower ≤ before.interval.upper := by
  have inside (span : Bounds) (refines : span.Refines domain) :
      domain.Contains span.lower ∧ domain.Contains span.upper :=
    ⟨⟨refines.1, span.valid.trans refines.2⟩, ⟨refines.1.trans span.valid, refines.2⟩⟩
  have firstEnds := inside before.interval firstInside
  have lastEnds := inside after.interval lastInside
  constructor
  · apply Arithmetic.le_of_not_gt_direct
    intro ordered
    have falseOrder := monotone lastEnds.2 firstEnds.1 ordered
    rw [value_eq after.interval.upper, ← after.upper_eq, ← before.lower_eq] at falseOrder
    exact falseOrder.2 (before.below.trans after.above)
  · apply Arithmetic.le_of_not_gt_direct
    intro ordered
    have falseOrder := monotone firstEnds.2 lastEnds.1 ordered
    rw [value_eq after.interval.lower, ← before.upper_eq, ← after.lower_eq] at falseOrder
    exact falseOrder.2 (after.below.trans before.above)

/-- Intersect two already overlapping brackets and reuse their actual signed endpoint observations.

The retained maximum lower and minimum upper values come from their
original brackets. Their two evaluators agree at every original parameter.
-/
public def intersection (before : Bracket firstMap target) (after : Bracket lastMap target)
    (value_eq : ∀ parameter, firstMap parameter = lastMap parameter)
    (overlap : before.interval.lower ≤ after.interval.upper ∧ after.interval.lower ≤ before.interval.upper) :
    Bracket firstMap target := by
  let span : Bounds := ⟨max before.interval.lower after.interval.lower, min before.interval.upper after.interval.upper,
    Basic.max_le (Basic.le_min before.interval.valid overlap.1)
      (Basic.le_min overlap.2 after.interval.valid)⟩
  let lowerValue := if before.interval.lower ≤ after.interval.lower then after.lowerValue else before.lowerValue
  let upperValue := if before.interval.upper ≤ after.interval.upper then before.upperValue else after.upperValue
  refine Bracket.ofValues span lowerValue upperValue ?_ ?_ ?_ ?_
  · change lowerValue = firstMap
      (max before.interval.lower after.interval.lower)
    unfold lowerValue
    by_cases selected : before.interval.lower ≤ after.interval.lower
    · rw [ite_eq_left selected, Basic.max_eq_right selected]
      exact after.lower_eq.trans (value_eq _).symm
    · rw [ite_eq_right selected, Basic.max_eq_left (Arithmetic.lt_of_not_ge_direct selected).le]
      exact before.lower_eq
  · change upperValue = firstMap
      (min before.interval.upper after.interval.upper)
    unfold upperValue
    by_cases selected : before.interval.upper ≤ after.interval.upper
    · rw [ite_eq_left selected, Basic.min_eq_left selected]
      exact before.upper_eq
    · rw [ite_eq_right selected, Basic.min_eq_right (Arithmetic.lt_of_not_ge_direct selected).le]
      exact after.upper_eq.trans (value_eq _).symm
  · unfold lowerValue
    by_cases selected : before.interval.lower ≤ after.interval.lower
    · rw [ite_eq_left selected]; exact after.below
    · rw [ite_eq_right selected]; exact before.below
  · unfold upperValue
    by_cases selected : before.interval.upper ≤ after.interval.upper
    · rw [ite_eq_left selected]; exact before.above
    · rw [ite_eq_right selected]; exact after.above

/-- The common enclosure takes exactly the larger lower and smaller upper parameter. -/
public theorem intersection_endpoints (before : Bracket firstMap target) (after : Bracket lastMap target)
    (value_eq : ∀ parameter, firstMap parameter = lastMap parameter)
    (overlap : before.interval.lower ≤ after.interval.upper ∧ after.interval.lower ≤ before.interval.upper) :
    let shared := before.intersection after value_eq overlap
    shared.interval.lower = max before.interval.lower after.interval.lower ∧
      shared.interval.upper = min before.interval.upper after.interval.upper :=
  ⟨rfl, rfl⟩

/-- The exact common bracket refines both original parameter intervals. -/
public theorem intersection_refines (before : Bracket firstMap target) (after : Bracket lastMap target)
    (value_eq : ∀ parameter, firstMap parameter = lastMap parameter)
    (overlap : before.interval.lower ≤ after.interval.upper ∧ after.interval.lower ≤ before.interval.upper) :
    let shared := before.intersection after value_eq overlap
    shared.interval.Refines before.interval ∧ shared.interval.Refines after.interval :=
  ⟨⟨Basic.le_max_left _ _, Basic.min_le_left _ _⟩, ⟨Basic.le_max_right _ _, Basic.min_le_right _ _⟩⟩

end Purelib.Data.Rat.Interval.Bisection.Bracket
