module

public import Purelib.Integration.Partition.Interval.Dyadic
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.List.Reverse
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Finite reversal of the original tagged interval readings -/

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.List
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds.Abs
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (leftHalf rightHalf)

/-- Reversing a list preserves the sum of the same mapped rational values. -/
private theorem sum_map_reverse {α : Type} (read : α → Rational) (items : List α) :
    (items.reverse.map read).sum = (items.map read).sum := by
  induction items with
  | nil => rfl
  | cons head tail retained =>
    rw [Reverse.reverse_cons, Map.map_append,
      Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, retained]
    change (tail.map read).sum + (read head + 0) = read head + (tail.map read).sum
    ring1

/-- A reflected dyadic reading uses the actual finishing tags of the reflected target span. -/
public theorem taggedReading_reflect_between (source target : Bounds) (depth : Nat) (center : Rational)
    (first : center - source.upper = target.lower) (last : center - source.lower = target.upper)
    (read : Rational → Rational) :
    taggedReading (dyadic source depth) (fun time => read (center - time)) =
      ((dyadic target depth).map fun cell => cell.signedLength * read cell.finish).sum := by
  let cells := dyadic source depth
  let finish (cell : ClockCell) := cell.signedLength * read cell.finish
  let start (cell : ClockCell) := cell.signedLength * read (center - cell.start)
  have same := dyadic_reflection source target depth center first last
  calc
    _ = (cells.reverse.map start).sum := (sum_map_reverse start cells).symm
    _ = ((cells.reverse.map (reflection center)).map finish).sum := by
      rw [Map.map_map]
      apply sum_congr
      intro cell _
      change (cell.finish - cell.start) * read (center - cell.start) =
        ((center - cell.start) - (center - cell.finish)) * read (center - cell.start)
      ring1
    _ = _ := congrArg (fun intervals : List ClockCell => (intervals.map finish).sum) same

/-- A decreasing coordinate clock reads the upper endpoints of the actual forward occurrences. -/
public theorem taggedReading_reflect (span : Bounds) (depth : Nat) (read : Rational → Rational) :
    taggedReading (dyadic span depth) (fun time => read (span.lower + span.upper - time)) =
      ((dyadic span depth).map fun cell => cell.signedLength * read cell.finish).sum :=
  taggedReading_reflect_between span span depth _ (by ring1) (by ring1) read

/-- Change a forward-coordinate fold from its starting tags to its finishing tags. -/
public theorem taggedReading_sub_finish_le (span : Bounds) (depth : Nat) (read : Rational → Rational)
    (slope : Rational)
    (close : ∀ start finish, span.Contains start → span.Contains finish →
      Fraction.abs (read start - read finish) ≤ slope * Fraction.abs (start - finish)) :
    Fraction.abs (taggedReading (dyadic span depth) read -
      ((dyadic span depth).map fun cell => cell.signedLength * read cell.finish).sum) ≤
        span.width * (slope * (span.width * (1 / 2 : Rational) ^ depth)) := by
  exact (dyadic_chain span depth).weightedReading_sub_le (dyadic_ordered span depth)
    (fun cell => read cell.start) (fun cell => read cell.finish) (fun cell member => by
      have bounds := dyadic_contained span depth member
      have estimate := close cell.start cell.finish bounds.1 bounds.2
      rwa [abs_sub_comm_direct cell.start cell.finish,
        abs_of_nonnegative (Arithmetic.sub_nonneg_direct (dyadic_ordered span depth cell member)),
        show cell.finish - cell.start = cell.signedLength by rfl, dyadic_signedLength span depth member]
        at estimate)

/-- A reversed signed reading cancels the exact paired finish tags of the original forward clock.

Both sums retain the same dyadic occurrences and their original weights.
The reversed low anchor reads its partner's upper endpoint.
-/
public theorem taggedReading_reverse_eq_neg_finish (span : Bounds) (depth : Nat) (first last : Rational → Rational)
    (reversed : ∀ time, span.Contains time → last time = -first (span.lower + span.upper - time)) :
    taggedReading (dyadic span depth) last =
      -((dyadic span depth).map fun cell => cell.signedLength * first cell.finish).sum := by
  let cells := dyadic span depth
  let backwards (time : Rational) := first (span.lower + span.upper - time)
  have same : taggedReading cells last = taggedReading cells (fun time => (-1 : Rational) * backwards time + 0) := by
    apply taggedReading_congr
    intro cell member
    rw [reversed cell.start (dyadic_contained span depth member).1]
    change -backwards cell.start = (-1 : Rational) * backwards cell.start + 0
    ring1
  have zeros : taggedReading cells (fun _ => 0) = 0 := by
    unfold taggedReading
    exact (sum_congr _ _ cells (fun _ _ => Fraction.Field.mul_zero_direct _)).trans (sum_zero cells)
  rw [same, taggedReading_linear, zeros, taggedReading_reflect]
  ring1

/-- The original low-tag reversal discrepancy is paid by the true same-side variation and original width.

The sum generally compares different tags. The certified slope pays their
actual separation at the dyadic interval width.
-/
public theorem taggedReading_add_reverse_le (span : Bounds) (depth : Nat) (first last : Rational → Rational)
    (reversed : ∀ time, span.Contains time → last time = -first (span.lower + span.upper - time))
    (slope : Rational)
    (close : ∀ start finish, span.Contains start → span.Contains finish →
      Fraction.abs (first start - first finish) ≤ slope * Fraction.abs (start - finish)) :
    Fraction.abs (taggedReading (dyadic span depth) first + taggedReading (dyadic span depth) last) ≤
      span.width * (slope * (span.width * (1 / 2 : Rational) ^ depth)) := by
  rw [taggedReading_reverse_eq_neg_finish span depth first last reversed]
  exact taggedReading_sub_finish_le span depth first slope close

/-- Each original endpoint difference pays the full retained signed reversal discrepancy. -/
public theorem taggedReading_add_reverse_le_cells (span : Bounds) (depth : Nat)
    (first last : Rational → Rational)
    (reversed : ∀ time, span.Contains time → last time = -first (span.lower + span.upper - time)) :
    Fraction.abs (taggedReading (dyadic span depth) first + taggedReading (dyadic span depth) last) ≤
      ((dyadic span depth).map fun cell => cell.signedLength * Fraction.abs (first cell.start - first cell.finish)).sum
    := by
  rw [taggedReading_reverse_eq_neg_finish span depth first last reversed]
  exact Purelib.Data.List.Rat.sum_sub_le (fun cell : ClockCell => cell.signedLength * first cell.start)
    (fun cell => cell.signedLength * first cell.finish)
    (fun cell => cell.signedLength * Fraction.abs (first cell.start - first cell.finish))
    (dyadic span depth) (fun cell member => by
      have positive : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (dyadic_ordered span depth cell member)
      rw [show cell.signedLength * first cell.start - cell.signedLength * first cell.finish =
        cell.signedLength * (first cell.start - first cell.finish) by ring1,
        abs_mul_direct, abs_of_nonnegative positive])

/-- Finishing tags minus starting tags on an equal-width chain telescope to its original endpoints. -/
private theorem Chain.finish_reading_sub_eq {first last : Rational} {cells : List Interval}
    (chain : Chain first last cells) (read : Rational → Rational) (step : Rational)
    (uniform : ∀ cell ∈ cells, cell.signedLength = step) :
    ((cells.map fun cell => cell.signedLength * read cell.finish).sum - taggedReading cells read) =
      step * (read last - read first) := by
  induction chain with
  | nil point =>
      change (0 : Rational) - 0 = step * (read point - read point)
      ring1
  | @cons start middle finish tail rest ih =>
      have width := uniform ⟨start, middle⟩ List.mem_cons_self
      have retained := ih (fun cell member => uniform cell (List.mem_cons_of_mem _ member))
      change ((middle - start) * read middle + (tail.map fun cell => cell.signedLength * read cell.finish).sum) -
        ((middle - start) * read start + taggedReading tail read) = step * (read finish - read start)
      calc
        _ = (middle - start) * (read middle - read start) +
            ((tail.map fun cell => cell.signedLength * read cell.finish).sum - taggedReading tail read) := by ring1
        _ = _ := by
          change middle - start = step at width
          rw [width, retained]
          ring1

/-- A reflected low-tag reading differs from its target low tags by the exact endpoint correction. -/
public theorem taggedReading_reflect_between_sub_eq (source target : Bounds) (depth : Nat) (center : Rational)
    (first : center - source.upper = target.lower) (last : center - source.lower = target.upper)
    (read : Rational → Rational) :
    taggedReading (dyadic source depth) (fun time => read (center - time)) -
      taggedReading (dyadic target depth) read =
        (target.width * (1 / 2 : Rational) ^ depth) * (read target.upper - read target.lower) := by
  rw [taggedReading_reflect_between source target depth center first last]
  exact (dyadic_chain target depth).finish_reading_sub_eq read _ (fun _ member =>
    dyadic_signedLength target depth member)

/-- For a reflection-invariant integrand the two half readings differ by one exact endpoint correction.

The full dyadic depth is one greater than the right half depth. The left
half's actual starting tags reflect to the right half's finishing tags.
-/
public theorem taggedReading_even_sub_double_eq (span : Bounds) (depth : Nat) (read : Rational → Rational)
    (even : ∀ time, read (span.lower + span.upper - time) = read time) :
    taggedReading (dyadic span (depth + 1)) read - 2 * taggedReading (dyadic (rightHalf span) depth) read =
      ((rightHalf span).width * (1 / 2 : Rational) ^ depth) * (read span.upper - read (rightHalf span).lower) := by
  let center := span.lower + span.upper
  have first : center - (leftHalf span).upper = (rightHalf span).lower := by
    let middle := Purelib.Data.Rat.Interval.Bisection.midpoint span
    change center - middle = middle
    have twice : middle * 2 = center := by
      unfold middle Purelib.Data.Rat.Interval.Bisection.midpoint center
      exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
    rw [← twice]
    ring1
  have last : center - (leftHalf span).lower = (rightHalf span).upper := by
    change span.lower + span.upper - span.lower = span.upper
    ring1
  have half := taggedReading_reflect_between_sub_eq (leftHalf span) (rightHalf span) depth center first last read
  have retained : taggedReading (dyadic (leftHalf span) depth) (fun time => read (center - time)) =
      taggedReading (dyadic (leftHalf span) depth) read :=
    taggedReading_congr _ (fun cell _ => even cell.start)
  rw [retained] at half
  rw [dyadic_split]
  have split : taggedReading (dyadic (leftHalf span) depth ++ dyadic (rightHalf span) depth) read =
      taggedReading (dyadic (leftHalf span) depth) read + taggedReading (dyadic (rightHalf span) depth) read := by
    unfold taggedReading
    rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
  rw [split]
  change _ = ((rightHalf span).width * (1 / 2 : Rational) ^ depth) *
    (read (rightHalf span).upper - read (rightHalf span).lower)
  rw [← half]
  ring1

/-- Reflected dyadic readings differ from forward readings by the exact weighted endpoint difference.

The reflected starting tags become the original finishing tags. Equal
dyadic widths allow their signed difference to telescope, for any
original rational integrand on the retained interval.
-/
public theorem taggedReading_reflect_sub_eq (span : Bounds) (depth : Nat) (read : Rational → Rational) :
    taggedReading (dyadic span depth) (fun time => read (span.lower + span.upper - time)) -
        taggedReading (dyadic span depth) read =
      (span.width * (1 / 2 : Rational) ^ depth) * (read span.upper - read span.lower) := by
  exact taggedReading_reflect_between_sub_eq span span depth _ (by ring1) (by ring1) read

/-- The two opposite left-tag readings retain the exact signed endpoint correction.

The reversed tags are the forward finish tags. Equal widths telescope
their difference from the forward start tags.
-/
public theorem taggedReading_add_reverse_eq (span : Bounds) (depth : Nat) (first last : Rational → Rational)
    (reversed : ∀ time, span.Contains time → last time = -first (span.lower + span.upper - time)) :
    taggedReading (dyadic span depth) first + taggedReading (dyadic span depth) last =
      (span.width * (1 / 2 : Rational) ^ depth) * (first span.lower - first span.upper) := by
  rw [taggedReading_reverse_eq_neg_finish span depth first last reversed]
  have difference := taggedReading_reflect_sub_eq span depth first
  rw [taggedReading_reflect] at difference
  have reverseSign (low high : Rational) : low + -high = -(high - low) := by ring1
  rw [reverseSign, difference]
  ring1

end Purelib.Integration.Partition.Interval
