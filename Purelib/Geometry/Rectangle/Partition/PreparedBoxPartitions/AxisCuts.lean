module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Exact axis cuts of the original midpoint subdivision

The interior cut word retains each midpoint between the two original
half-interval words. The closed word includes the two original ends.
-/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib.Data.List
open Purelib.Data.Rat

/-- Enumerate the interior midpoint cuts of a dyadically subdivided interval in increasing order. -/
def interiorAxis : Nat → Coordinate → Coordinate → List Coordinate
  | 0, _, _ => []
  | depth + 1, lower, upper =>
      let center := midpoint lower upper
      interiorAxis depth lower center ++ center :: interiorAxis depth center upper

/-- Enumerate the complete original dyadic axis, including both closed endpoints. -/
def closedAxis (depth : Nat) (lower upper : Coordinate) : List Coordinate :=
  lower :: (interiorAxis depth lower upper ++ [upper])

/-- Each original interior cut belongs strictly between the original ends of a proper interval. -/
theorem interiorAxis_strict {lower upper point : Coordinate} (depth : Nat) (proper : lower < upper)
    (member : point ∈ interiorAxis depth lower upper) : lower < point ∧ point < upper := by
  induction depth generalizing lower upper with
  | zero => nomatch member
  | succ depth previous =>
      let center := midpoint lower upper
      have left : lower < center := half_proper proper false
      have right : center < upper := half_proper proper true
      rcases Membership.mem_append.mp member with before | remaining
      · obtain ⟨lowerBound, upperBound⟩ := previous left before
        exact ⟨lowerBound, upperBound.trans right⟩
      rcases Membership.mem_cons.mp remaining with equal | after
      · exact ⟨left.trans_eq equal.symm, equal.trans_lt right⟩
      · obtain ⟨lowerBound, upperBound⟩ := previous right after
        exact ⟨left.trans lowerBound, upperBound⟩

/-- A proper dyadic axis has no repeated interior cuts. -/
theorem interiorAxis_nodup {lower upper : Coordinate} (depth : Nat) (proper : lower < upper) :
    (interiorAxis depth lower upper).Nodup := by
  induction depth generalizing lower upper with
  | zero => exact .nil
  | succ depth previous =>
      let center := midpoint lower upper
      have left : lower < center := half_proper proper false
      have right : center < upper := half_proper proper true
      apply Nodup.nodup_append (previous left)
      · exact .cons (fun point member same => (interiorAxis_strict depth right member).1.2 same.symm.le)
          (previous right)
      · intro first before last after same
        have beforeCenter := (interiorAxis_strict depth left before).2
        rcases Membership.mem_cons.mp after with atCenter | after
        · exact beforeCenter.2 (same.trans atCenter).symm.le
        · have afterCenter := (interiorAxis_strict depth right after).1
          exact beforeCenter.2 ((afterCenter.trans_eq same.symm).le)

/-- A depth-`depth` dyadic interval has exactly one fewer interior cuts than its number of intervals. -/
theorem interiorAxis_length (depth : Nat) (lower upper : Coordinate) :
    (interiorAxis depth lower upper).length = 2 ^ depth - 1 := by
  induction depth generalizing lower upper with
  | zero => rfl
  | succ depth previous =>
      rewrite [interiorAxis, Append.length_append, List.length_cons, previous, previous, Nat.pow_succ]
      have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide)
      omega0

/-- The complete original dyadic axis contains both ends and the original interior word. -/
theorem mem_closedAxis_iff (depth : Nat) (lower upper point : Coordinate) :
    point ∈ closedAxis depth lower upper ↔ point = lower ∨ point ∈ interiorAxis depth lower upper ∨ point = upper :=
  Membership.mem_cons.trans (or_congr Iff.rfl (Membership.mem_append.trans
    (or_congr Iff.rfl Membership.mem_singleton)))

/-- Zero-depth axis members are exactly its original two endpoints. -/
theorem mem_closedAxis_zero (lower upper point : Coordinate) :
    point ∈ closedAxis 0 lower upper ↔ point = lower ∨ point = upper := by
  constructor
  · intro member
    rcases (mem_closedAxis_iff 0 lower upper point).mp member with first | inside | last
    · exact .inl first
    · nomatch inside
    · exact .inr last
  · intro endpoint
    exact (mem_closedAxis_iff 0 lower upper point).mpr
      (endpoint.elim Or.inl (fun last => .inr (.inr last)))

/-- At the next depth, the closed axis is the union of the two original closed halves.

The common midpoint may be read from either half. Both membership
directions retain the exact original midpoint and half-interval words.
-/
theorem mem_closedAxis_succ (depth : Nat) (lower upper point : Coordinate) :
    point ∈ closedAxis (depth + 1) lower upper ↔
      ∃ high : Bool, point ∈ closedAxis depth (halfLower lower upper high) (halfUpper lower upper high) := by
  let center := midpoint lower upper
  let left := mem_closedAxis_iff depth lower center point
  let right := mem_closedAxis_iff depth center upper point
  let whole := mem_closedAxis_iff (depth + 1) lower upper point
  constructor
  · intro member
    rcases whole.mp member with atLower | interior | atUpper
    · exact ⟨false, left.mpr (.inl atLower)⟩
    · rcases Membership.mem_append.mp interior with low | remaining
      · exact ⟨false, left.mpr (.inr (.inl low))⟩
      · rcases Membership.mem_cons.mp remaining with mid | high
        · exact ⟨false, left.mpr (.inr (.inr mid))⟩
        · exact ⟨true, right.mpr (.inr (.inl high))⟩
    · exact ⟨true, right.mpr (.inr (.inr atUpper))⟩
  · rintro ⟨high, member⟩
    cases high with
    | false =>
        rcases left.mp member with atLower | low | mid
        · exact whole.mpr (.inl atLower)
        · exact whole.mpr (.inr (.inl (Membership.mem_append.mpr (.inl low))))
        · exact whole.mpr (.inr (.inl (Membership.mem_append.mpr
            (.inr (Membership.mem_cons.mpr (.inl mid))))))
    | true =>
        rcases right.mp member with mid | high | atUpper
        · exact whole.mpr (.inr (.inl (Membership.mem_append.mpr
            (.inr (Membership.mem_cons.mpr (.inl mid))))))
        · exact whole.mpr (.inr (.inl (Membership.mem_append.mpr
            (.inr (Membership.mem_cons.mpr (.inr high))))))
        · exact whole.mpr (.inr (.inr atUpper))

/-- A proper closed axis has exactly the dyadic interval count plus one distinct coordinate. -/
theorem closedAxis_length (depth : Nat) (lower upper : Coordinate) :
    (closedAxis depth lower upper).length = 2 ^ depth + 1 := by
  unfold closedAxis
  rewrite [List.length_cons, Append.length_append, interiorAxis_length]
  change (2 ^ depth - 1 + 1) + 1 = 2 ^ depth + 1
  have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide)
  omega0

/-- Closing a proper original interior axis introduces two distinct endpoints. -/
theorem closedAxis_nodup {lower upper : Coordinate} (depth : Nat) (proper : lower < upper) :
    (closedAxis depth lower upper).Nodup := by
  refine .cons ?_ (Nodup.nodup_append (interiorAxis_nodup depth proper) (Nodup.nodup_singleton upper) ?_)
  · intro other member equal
    rcases Membership.mem_append.mp member with inside | last
    · exact (interiorAxis_strict depth proper inside).1.2 equal.symm.le
    · exact proper.2 (equal.trans (Membership.mem_singleton.mp last)).symm.le
  · intro first member last lastMember equal
    have atUpper := equal.trans (Membership.mem_singleton.mp lastMember)
    exact (interiorAxis_strict depth proper member).2.2 atUpper.symm.le

/-- Strictly between the original endpoints, membership in the closed axis is exactly an original interior cut. -/
theorem mem_interiorAxis_iff (depth : Nat) (lower upper point : Coordinate) (proper : lower < upper) :
    point ∈ interiorAxis depth lower upper ↔ point ∈ closedAxis depth lower upper ∧ lower < point ∧ point < upper := by
  constructor
  · intro member
    exact ⟨(mem_closedAxis_iff depth lower upper point).mpr (.inr (.inl member)),
      interiorAxis_strict depth proper member⟩
  · rintro ⟨member, lowerBound, upperBound⟩
    rcases (mem_closedAxis_iff depth lower upper point).mp member with atLower | inside | atUpper
    · exact (lowerBound.2 atLower.le).elim
    · exact inside
    · exact (upperBound.2 atUpper.symm.le).elim

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
