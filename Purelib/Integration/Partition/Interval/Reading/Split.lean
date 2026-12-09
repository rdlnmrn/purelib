module
import Purelib.Data.Rat.Interval.Partition.Chain

public import Purelib.Integration.Partition.Interval.Reading
public import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed dyadic readings on exact affine and split clocks -/

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.List
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (leftHalf rightHalf midpoint_le_upper
  midpoint_sub_lower_eq_half_width leftHalf_width)

/-- Affine clock transport applies the exact scale to each original tagged weight. -/
public theorem taggedReading_dyadic_affine (source target : Bounds) (depth : Nat)
    (read : Rational → Rational) (offset scale : Rational)
    (first : offset + scale * source.lower = target.lower)
    (last : offset + scale * source.upper = target.upper) :
    taggedReading (dyadic target depth) read =
      scale * taggedReading (dyadic source depth) (fun time => read (offset + scale * time)) := by
  unfold taggedReading
  rw [← dyadic_affine source target depth offset scale first last, Map.map_map,
    Fraction.Field.mul_comm scale, ← sum_mul_right]
  apply sum_congr
  intro cell _
  change ((offset + scale * cell.finish) - (offset + scale * cell.start)) *
      read (offset + scale * cell.start) = (cell.finish - cell.start) *
        read (offset + scale * cell.start) * scale
  ring1

/-- A single original cut splits its tagged clock with an explicit error for independently refined tags.

The comparison joins the two actual forward partitions and pays the
motion between original overlapping tags by the sum of their widths.
-/
public theorem taggedReading_split_error (span : Bounds) {cut : Rational} (inside : span.Contains cut)
    (depth firstDepth lastDepth : Nat) (read : Rational → Rational) (slope : Rational) (nonnegative : 0 ≤ slope)
    (localBound : ∀ first last, span.Contains first → span.Contains last →
      Fraction.abs (read first - read last) ≤ slope * Fraction.abs (first - last)) :
    let first : Bounds := ⟨span.lower, cut, inside.1⟩
    let last : Bounds := ⟨cut, span.upper, inside.2⟩
    Fraction.abs (taggedReading (dyadic first firstDepth) read + taggedReading (dyadic last lastDepth) read -
      taggedReading (dyadic span depth) read) ≤
      span.width * (slope * (span.width * ((1 / 2 : Rational) ^ depth +
        max ((1 / 2 : Rational) ^ firstDepth) ((1 / 2 : Rational) ^ lastDepth)))) := by
  let first : Bounds := ⟨span.lower, cut, inside.1⟩
  let last : Bounds := ⟨cut, span.upper, inside.2⟩
  let region : Interval := ⟨span.lower, span.upper⟩
  let left := dyadic first firstDepth
  let right := dyadic last lastDepth
  let whole := dyadic span depth
  let splitWidth := span.width * max ((1 / 2 : Rational) ^ firstDepth) ((1 / 2 : Rational) ^ lastDepth)
  let wholeWidth := span.width * (1 / 2 : Rational) ^ depth
  have leadRefines : first.Refines span := ⟨le_rfl, inside.2⟩
  have tailRefines : last.Refines span := ⟨inside.1, le_rfl⟩
  have ordered (part : Bounds) (refines : part.Refines span) (stage : Nat) (cell : Interval)
      (member : cell ∈ dyadic part stage) :
      region.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ region.finish := by
    have limits := dyadic_contained part stage member
    exact ⟨refines.1.trans limits.1.1, dyadic_ordered part stage cell member, limits.2.2.trans refines.2⟩
  have splitOrdered (cell : Interval) (member : cell ∈ left ++ right) :
      region.start ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ region.finish := by
    rcases Membership.mem_append.mp member with belongs | belongs
    · exact ordered first leadRefines firstDepth cell belongs
    · exact ordered last tailRefines lastDepth cell belongs
  have splitStep (cell : Interval) (member : cell ∈ left ++ right) :
      cell.signedLength ≤ splitWidth := by
    have within (part : Bounds) (refines : part.Refines span) (stage : Nat)
        (member : cell ∈ dyadic part stage)
        (stageLe : (1 / 2 : Rational) ^ stage ≤
          max ((1 / 2 : Rational) ^ firstDepth) ((1 / 2 : Rational) ^ lastDepth)) :
        cell.signedLength ≤ splitWidth := by
      rw [dyadic_signedLength part stage member]
      have widthLe : part.width ≤ span.width := Arithmetic.sub_le_sub_direct refines.2 refines.1
      exact Arithmetic.mul_le_mul_direct widthLe stageLe
        (Arithmetic.pow_nonneg_direct (by decide +kernel) _) span.width_nonneg
    rcases Membership.mem_append.mp member with belongs | belongs
    · exact within first leadRefines firstDepth belongs (Basic.le_max_left _ _)
    · exact within last tailRefines lastDepth belongs (Basic.le_max_right _ _)
  have comparison := ((dyadic_chain first firstDepth).append (dyadic_chain last lastDepth)).taggedReading_sub_le
    (region := region) (dyadic_chain span depth) span.valid splitOrdered (ordered span ⟨le_rfl, le_rfl⟩ depth)
    read (error := slope * (wholeWidth + splitWidth)) (fun a aMem b bMem overlap => by
      have ap := splitOrdered a aMem
      have bp := ordered span ⟨le_rfl, le_rfl⟩ depth b bMem
      have source := localBound a.start b.start ⟨ap.1, ap.2.1.trans ap.2.2⟩ ⟨bp.1, bp.2.1.trans bp.2.2⟩
      have distance := abs_sub_start_le ap.2.1 bp.2.1 overlap
      have lengths := Arithmetic.add_le_add_direct (splitStep a aMem)
        (((dyadic_signedLength span depth bMem).trans (show _ = wholeWidth from rfl)).le)
      have paid := distance.trans (lengths.trans_eq (Fraction.Field.add_comm _ _))
      exact source.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct paid nonnegative))
  have sum : taggedReading (left ++ right) read = taggedReading left read + taggedReading right read := by
    unfold taggedReading
    rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
  change Fraction.abs (taggedReading left read + taggedReading right read - taggedReading whole read) ≤ _
  rw [← sum]
  exact comparison.trans_eq (by dsimp only [region, signedLength, Bounds.width, wholeWidth, splitWidth]; ring1)

/-- Vanishing weighted tag terms give zero on the same original intervals. -/
private theorem taggedReading_zero_of (cells : List Interval) (read : Rational → Rational)
    (zero : ∀ cell ∈ cells, cell.signedLength * read cell.start = 0) : taggedReading cells read = 0 := by
  unfold taggedReading
  exact (sum_congr _ (fun _ => 0) cells zero).trans (sum_zero cells)

/-- A dyadic lower-endpoint change has exactly one original cell's weight.

The claim also covers a stationary interval, where all its original
tag occurrences have zero weight.
-/
public theorem taggedReading_eq_lower (span : Bounds) (depth : Nat) (read : Rational → Rational)
    (zero : ∀ tag, span.Contains tag → span.lower < tag → read tag = 0) :
    taggedReading (dyadic span depth) read =
      (span.width * (1 / 2 : Rational) ^ depth) * read span.lower := by
  induction depth generalizing span with
  | zero =>
    change span.width * read span.lower + 0 = span.width * (1 / 2 : Rational) ^ 0 * read span.lower
    ring1
  | succ depth induction =>
    by_cases proper : span.lower < span.upper
    · let first := leftHalf span
      let last := rightHalf span
      have left := induction first (fun tag belongs later =>
        zero tag ⟨belongs.1, belongs.2.trans (midpoint_le_upper span)⟩ later)
      have positive := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct proper)
        (by decide +kernel : (0 : Rational) < 1 / 2)
      have strict : span.lower < Purelib.Data.Rat.Interval.Bisection.midpoint span := by
        apply Arithmetic.lt_of_sub_pos_direct
        change 0 < (span.lower + span.upper) / 2 - span.lower
        rw [midpoint_sub_lower_eq_half_width]
        exact positive
      have right := taggedReading_zero_of (dyadic last depth) read (fun cell member => by
        have inside := (dyadic_contained last depth member).1
        have past : span.lower < cell.start := strict.trans_le inside.1
        rw [zero cell.start ⟨past.le, inside.2⟩ past]
        ring1)
      rw [dyadic_split]
      unfold taggedReading
      rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
      change taggedReading (dyadic first depth) read + taggedReading (dyadic last depth) read = _
      rw [left, right]
      change first.width * (1 / 2 : Rational) ^ depth * read span.lower + 0 = _
      rw [leftHalf_width span, Fraction.Field.div_eq_mul_inv_direct,
        show (2 : Rational)⁻¹ = 1 / 2 by decide +kernel]
      ring1
    · have fixed := Basic.le_antisymm _ _ span.valid (Arithmetic.le_of_not_gt_direct proper)
      have widthZero : span.width = 0 := by
        unfold Bounds.width
        rw [fixed]
        ring1
      rw [taggedReading_zero_of _ _ (fun cell member => by
        rw [dyadic_signedLength span (depth + 1) member, widthZero]
        ring1), widthZero]
      ring1

/-- A change confined to the upper endpoint has zero weight at original increasing left tags. -/
public theorem taggedReading_eq_zero_at_upper (span : Bounds) (depth : Nat) (read : Rational → Rational)
    (zero : ∀ tag, span.Contains tag → tag < span.upper → read tag = 0) :
    taggedReading (dyadic span depth) read = 0 := by
  apply taggedReading_zero_of
  intro cell member
  have inside := dyadic_contained span depth member
  by_cases earlier : cell.start < span.upper
  · rw [zero cell.start inside.1 earlier]
    ring1
  · have atEnd := Basic.le_antisymm _ _ inside.1.2 (Arithmetic.le_of_not_gt_direct earlier)
    have noWidth := Basic.le_antisymm _ _ (inside.2.2.trans (atEnd ▸ le_rfl)) (dyadic_ordered span depth cell member)
    unfold signedLength
    rw [noWidth]
    ring1

end Purelib.Integration.Partition.Interval
