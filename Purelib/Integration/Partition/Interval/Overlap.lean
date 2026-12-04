module

public import Purelib.Integration.Partition.Length
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Rat.Linear

/-! # Exact length of an intersection of ordered rational intervals -/

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The nonnegative common length of two original closed intervals. -/
@[expose] public def overlap (left right : Interval) : Rational :=
  max 0 (min left.finish right.finish - max left.start right.start)

/-- Swapping the two original intervals preserves their common length. -/
public theorem overlap_comm (left right : Interval) : left.overlap right = right.overlap left := by
  unfold overlap
  have finish : min left.finish right.finish = min right.finish left.finish :=
    Basic.le_antisymm _ _ (Basic.le_min (Basic.min_le_right _ _) (Basic.min_le_left _ _))
      (Basic.le_min (Basic.min_le_right _ _) (Basic.min_le_left _ _))
  rw [finish, Basic.max_comm left.start right.start]

/-- Common interval length is nonnegative. -/
public theorem overlap_nonnegative (left right : Interval) : 0 ≤ left.overlap right :=
  Basic.le_max_left _ _

/-- Each forward interval bounds the length of the overlap with it. -/
public theorem overlap_le_length (left right : Interval) (ordered : left.start ≤ left.finish) :
    left.overlap right ≤ left.signedLength :=
  Basic.max_le (Arithmetic.sub_nonneg_direct ordered)
    (Arithmetic.sub_le_sub_direct (Basic.min_le_left _ _) (Basic.le_max_left _ _))

/-- Clamping to one of two forward intervals computes their common length.

A child wholly on one side gives zero. An intersecting child retains the
larger starting point and the smaller finishing point as its new endpoints.
-/
public theorem overlap_eq_clampedLength (left right : Interval)
    (leftOrdered : left.start ≤ left.finish) (rightOrdered : right.start ≤ right.finish) :
    left.overlap right = left.clampedLength right := by
  by_cases before : right.finish ≤ left.start
  · have nonpositive : min left.finish right.finish - max left.start right.start ≤ 0 :=
      Boundary.sub_nonpositive_iff.mpr ((Basic.min_le_right _ _).trans (before.trans (Basic.le_max_left _ _)))
    exact (Basic.max_eq_left nonpositive).trans (left.clamp_child_before right leftOrdered rightOrdered before).symm
  by_cases after : left.finish ≤ right.start
  · have nonpositive : min left.finish right.finish - max left.start right.start ≤ 0 :=
      Boundary.sub_nonpositive_iff.mpr ((Basic.min_le_left _ _).trans (after.trans (Basic.le_max_right _ _)))
    exact (Basic.max_eq_left nonpositive).trans (left.clamp_child_after right leftOrdered rightOrdered after).symm
  have lower := (Arithmetic.lt_of_not_ge_direct before).le
  have upper := (Arithmetic.lt_of_not_ge_direct after).le
  have startRead : left.clamp right.start = max left.start right.start := by
    unfold clamp
    rw [Basic.min_eq_right upper]
  have finishRead : left.clamp right.finish = min left.finish right.finish := by
    unfold clamp
    rw [Basic.max_eq_right (Basic.le_min leftOrdered lower)]
  have ends : max left.start right.start ≤ min left.finish right.finish :=
    Basic.max_le (Basic.le_min leftOrdered lower) (Basic.le_min upper rightOrdered)
  unfold overlap clampedLength signedLength
  rw [Basic.max_eq_right (Arithmetic.sub_nonneg_direct ends), startRead, finishRead]

/-- A positive common length exposes the same explicit point in both original intervals. -/
public theorem overlap_point (left right : Interval) (positive : 0 < left.overlap right) :
    let point := max left.start right.start
    (left.start ≤ point ∧ point ≤ left.finish) ∧ (right.start ≤ point ∧ point ≤ right.finish) := by
  have ends : max left.start right.start ≤ min left.finish right.finish := by
    by_cases ordered : max left.start right.start ≤ min left.finish right.finish
    · exact ordered
    have nonpositive := Boundary.sub_nonpositive_iff.mpr (Arithmetic.lt_of_not_ge_direct ordered).le
    change 0 < max 0 (min left.finish right.finish - max left.start right.start) at positive
    rw [Basic.max_eq_left nonpositive] at positive
    exact (positive.2 positive.1).elim
  exact ⟨⟨Basic.le_max_left _ _, ends.trans (Basic.min_le_left _ _)⟩,
    ⟨Basic.le_max_right _ _, ends.trans (Basic.min_le_right _ _)⟩⟩

/-- The original clamped lengths telescope over the full retained target chain. -/
public theorem Chain.overlap_sum_clamped {start finish : Rational} {cells : List Interval}
    (chain : Chain start finish cells) (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (interval : Interval) (intervalOrdered : interval.start ≤ interval.finish) :
    (cells.map interval.overlap).sum = interval.clampedLength ⟨start, finish⟩ := by
  rw [sum_congr interval.overlap interval.clampedLength cells (fun cell member =>
    overlap_eq_clampedLength interval cell intervalOrdered (ordered cell member)), sum_clampedLength]
  exact chain.lengthSum_mapEndpoints interval.clamp

/-- Intersecting each original cell of a covering chain exhausts the retained interval length.

The proof uses the exact ordered chain and clamps each original endpoint.
It also covers zero-length intervals and chains with repeated endpoints.
-/
public theorem Chain.overlap_sum {start finish : Rational} {cells : List Interval}
    (chain : Chain start finish cells) (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (interval : Interval) (intervalOrdered : interval.start ≤ interval.finish)
    (lower : start ≤ interval.start) (upper : interval.finish ≤ finish) :
    (cells.map interval.overlap).sum = interval.signedLength := by
  rw [chain.overlap_sum_clamped ordered interval intervalOrdered]
  unfold clampedLength
  rw [interval.clamp_before intervalOrdered start lower, interval.clamp_after intervalOrdered finish upper]

end Purelib.Integration.Partition.Interval
