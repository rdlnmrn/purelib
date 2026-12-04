module

public import Purelib.Integration.Partition.Interval.Reading
public import Purelib.Integration.Partition.Interval.Dyadic
public import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.List.Fold
import Purelib.Data.List.Map

/-! # Signed range folds over original dyadic interval readings -/

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (leftHalf rightHalf lower_le_midpoint midpoint_le_upper)
open Purelib.Data.Rat.Interval.Arithmetic (add add_contains scale)

/-- Integrate the signed envelopes of the actual dyadic cells of the supplied span.

Each leaf range is evaluated once. Its two endpoints receive the original
cell width before the signed sums are combined at each original midpoint.
-/
@[expose] public def dyadicEnclosure (range : Bounds → Bounds) : (span : Bounds) → Nat → Bounds
  | span, 0 => scale span.width (range span)
  | span, depth + 1 =>
      add (dyadicEnclosure range (leftHalf span) depth) (dyadicEnclosure range (rightHalf span) depth)

/-- The original signed enclosure contains all finer dyadic observations of the same source.

The pointwise bounds apply over each original closed cell. Each later
group keeps the same original cell mass and the original directed clock.
-/
public theorem dyadicEnclosure_contains (source : Rational → Rational) (range : Bounds → Bounds)
    (span : Bounds) (depth extra : Nat)
    (correct : ∀ cell : Bounds, cell.Refines span → ∀ time, cell.Contains time → (range cell).Contains (source time)) :
    (dyadicEnclosure range span depth).Contains (taggedReading (dyadic span (depth + extra)) source) := by
  induction depth generalizing span with
  | zero =>
    rw [Nat.zero_add, dyadicEnclosure]
    unfold scale

    have each : ∀ cell ∈ dyadic span extra,
        (range span).lower ≤ source cell.start ∧ source cell.start ≤ (range span).upper := by
      intro cell member
      exact correct span ⟨le_rfl, le_rfl⟩ cell.start (dyadic_contained span extra member).1
    have bounded := (dyadic_chain span extra).taggedReading_bounds (dyadic_ordered span extra) source each
    exact ⟨(Basic.min_le_left _ _).trans bounded.1, bounded.2.trans (Basic.le_max_right _ _)⟩
  | succ elapsed previous =>
    rw [Nat.succ_add, dyadic_split, dyadicEnclosure]
    unfold taggedReading
    rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
    have left : (leftHalf span).Refines span := ⟨le_rfl, midpoint_le_upper span⟩
    have right : (rightHalf span).Refines span := ⟨lower_le_midpoint span, le_rfl⟩
    exact add_contains _ _
      (previous (leftHalf span) (fun cell nested time inside =>
        correct cell ⟨left.1.trans nested.1, nested.2.trans left.2⟩ time inside))
      (previous (rightHalf span) (fun cell nested time inside =>
        correct cell ⟨right.1.trans nested.1, nested.2.trans right.2⟩ time inside))

end Purelib.Integration.Partition.Interval
