module

public import Purelib.Integration.Partition.Unit.Basic
import Purelib.Data.List.Membership
import Purelib.Data.List.Pairwise

/-! # Normalize a strictly directed unit-interval chain with its exact cache -/

namespace Purelib.Integration.Partition.Unit.Normalized

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration.Partition (Interval)

/-- The retained intermediate endpoints of a directed list of intervals. -/
private def intermediateCuts : List Interval → List Rational
  | [] => []
  | [_] => []
  | head :: next :: tail => head.finish :: intermediateCuts (next :: tail)

/-- The tail of a strict chain never decreases its first endpoint. -/
private theorem directed {intervals : List Interval} {start finish : Rational}
    (chain : Interval.Chain start finish intervals)
    (positive : ∀ interval ∈ intervals, interval.start < interval.finish) : start ≤ finish := by
  induction chain with
  | nil point => exact Basic.le_refl _
  | cons tail next =>
    exact (positive _ (List.Mem.head _)).le.trans
      (next (fun interval member => positive interval (List.Mem.tail _ member)))

/-- The exact intermediate endpoints of a strict chain are sorted and reconstruct its interval list. -/
private theorem intermediateCuts_exact {intervals : List Interval} {start finish : Rational}
    (chain : Interval.Chain start finish intervals) (proper : start < finish)
    (positive : ∀ interval ∈ intervals, interval.start < interval.finish) :
    intervals = Interval.intervalsBetween start finish (intermediateCuts intervals) ∧
      (intermediateCuts intervals).Pairwise (· < ·) ∧
      (∀ cut ∈ intermediateCuts intervals, start < cut ∧ cut < finish) := by
  induction chain with
  | nil point => exact (_root_.lt_irrefl _ proper).elim
  | @cons start middle finish tail rest next =>
    cases tail with
    | nil =>
      cases rest
      exact ⟨rfl, .nil, fun _ impossible => nomatch impossible⟩
    | cons head remaining =>
      have tailPositive : ∀ interval ∈ head :: remaining, interval.start < interval.finish :=
        fun interval member => positive interval (List.Mem.tail _ member)
      have after : middle < finish := by
        cases rest with
        | cons final =>
          exact (tailPositive _ (List.Mem.head _)).trans_le
            (directed final (fun interval member => tailPositive interval (List.Mem.tail _ member)))
      obtain ⟨exactTail, sorted, inside⟩ := next after tailPositive
      have before : start < middle := positive _ (List.Mem.head _)
      refine ⟨congrArg (List.cons ⟨start, middle⟩) exactTail, ?_, ?_⟩
      · exact .cons (fun cut member => (inside cut member).1) sorted
      · intro cut member
        rcases Membership.mem_cons.mp member with same | later
        · exact same ▸ ⟨before, after⟩
        · have bounds := inside cut later
          exact ⟨before.trans bounds.1, bounds.2⟩

/-- Keep the exact ordered intervals of a strictly directed chain from zero to one.

The intermediate endpoint word is computed from the retained intervals.
Strict positivity derives ordering and excludes repeated endpoints, so
the original interval cache can be used without sorting or rebuilding it.
-/
public def ofChain (intervals : List Interval) (chain : Interval.Chain 0 1 intervals)
    (positive : ∀ interval ∈ intervals, interval.start < interval.finish) :
    { value : Normalized // value.intervals = intervals } :=
  let read := intermediateCuts_exact chain (by decide +kernel) positive
  ⟨⟨intermediateCuts intervals, read.2.1, read.2.2, intervals, read.1⟩, rfl⟩

end Purelib.Integration.Partition.Unit.Normalized
