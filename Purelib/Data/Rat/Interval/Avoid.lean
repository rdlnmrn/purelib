module

public import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.List.FilterMap
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.SmallWidth
import Purelib.Tactic.Ring

/-! # Select a rational interior coordinate avoiding a finite original list -/

namespace Purelib.Data.Rat.Interval

open Purelib.Data.List.FilterMap (mem_filterMap)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Fraction (Rational)
open Fraction.Order

/-- Select a rational strictly inside the original interval and distinct from the listed coordinates.

The selected displacement lies below the interval width and the first
positive gap from the lower endpoint. Every displayed forbidden value at
or below that endpoint already differs from the interior selection.
-/
public def Bounds.avoid (bounds : Bounds) (proper : bounds.lower < bounds.upper)
    (forbidden : List Rational) :
    {selected : Rational // bounds.lower < selected ∧ selected < bounds.upper ∧
      ∀ value ∈ forbidden, selected ≠ value} := by
  let gap (value : Rational) : Option Rational :=
    if bounds.lower < value then some (value - bounds.lower) else none
  let gaps := forbidden.filterMap gap
  have positive : ∀ width ∈ gaps, 0 < width := by
    intro width member
    obtain ⟨value, _, same⟩ := mem_filterMap.mp member
    unfold gap at same
    split at same
    · exact (Option.some.inj same) ▸ Arithmetic.sub_pos_direct ‹bounds.lower < value›
    · cases same
  let span := min (bounds.upper - bounds.lower) (positiveMinimum gaps)
  have spanPositive : 0 < span := Basic.lt_min (Arithmetic.sub_pos_direct proper) (positiveMinimum_pos gaps positive)
  let step := SmallWidth.shrinkingWidth 1 span
  have stepPositive : 0 < step := SmallWidth.shrinkingWidth_pos (by decide +kernel) spanPositive
  have strict : step < span :=
    (show step = 1 * step by ring1).trans_lt
      (SmallWidth.coefficient_mul_shrinkingWidth_lt (by decide +kernel) spanPositive)
  let selected := bounds.lower + step
  have above : bounds.lower < selected :=
    (show bounds.lower = bounds.lower + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct stepPositive bounds.lower)
  have below : selected < bounds.upper :=
    (Arithmetic.add_lt_add_left_direct (strict.trans_le (Basic.min_le_left _ _)) bounds.lower).trans_eq (by ring1)
  refine ⟨selected, above, below, ?_⟩
  intro value member same
  have valueAbove := above.trans_eq same
  have valueGap : value - bounds.lower ∈ gaps := mem_filterMap.mpr
    ⟨value, member, by unfold gap; rw [ite_eq_left valueAbove]⟩
  have before : selected < value :=
    (Arithmetic.add_lt_add_left_direct
      (strict.trans_le ((Basic.min_le_right _ _).trans (positiveMinimum_le_of_mem valueGap)))
      bounds.lower).trans_eq (by ring1)
  exact before.2 same.symm.le

end Purelib.Data.Rat.Interval
