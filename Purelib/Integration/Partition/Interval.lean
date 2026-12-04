module
import Purelib.Data.List.Filter
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership

import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Order.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Rational endpoint intervals and exact chains

An interval retains two rational endpoints without assuming orientation.
The finite chain between a supplied cut list retains every adjacent endpoint,
with exact length, membership and no-interior-cut certificates.
-/

namespace Purelib.Integration.Partition

open Purelib.Data.List
open Purelib.Data.Rat

public section
@[expose] public section
set_option genInjectivity false in
/-- An ordered pair of rational endpoint readings without an ordering assumption. -/
structure Interval where
  /-- The retained starting endpoint. -/ start : Fraction.Rational
  /-- The retained finishing endpoint. -/ finish : Fraction.Rational
deriving DecidableEq

constructive_injectivity Interval

end

namespace Interval.mk

end Interval.mk

namespace Interval.mk

end Interval.mk

namespace Interval

/-- Require an interval to have positive length inside the closed unit interval.

The starting endpoint is nonnegative, the finishing endpoint is at most one,
and the two retained endpoints are strictly ordered. -/
@[expose] def Valid (interval : Interval) : Prop :=
  0 ≤ interval.start ∧ interval.start < interval.finish ∧ interval.finish ≤ 1

end Interval

namespace Interval

/-- Join the supplied endpoints through every successive retained cut.

Each interval starts where its predecessor finishes. The last interval ends
at the supplied final endpoint, including when the cut list is empty. -/
@[expose] def intervalsBetween (start finish : Fraction.Rational) : List Fraction.Rational → List Interval
  | [] => [⟨start, finish⟩]
  | cut :: tail => ⟨start, cut⟩ :: Interval.intervalsBetween cut finish tail

end Interval

namespace Interval

/-- An exact endpoint chain connecting the supplied start and finish through the retained interval list.

Consecutive intervals share the same intermediate endpoint; orientation and monotonicity are separate conditions. -/
inductive Chain : Fraction.Rational → Fraction.Rational → List Interval → Prop
  /-- The empty interval list chains a point to itself. -/ | nil (point : Fraction.Rational) :
    Interval.Chain point point []
  /-- Prepend an interval ending at the exact start of the retained tail chain. -/ | cons {start middle finish :
    Fraction.Rational} {tail : List Interval}
      (rest : Interval.Chain middle finish tail) :
        Interval.Chain start finish (⟨start, middle⟩ :: tail)

end Interval

namespace Interval

/-- The intervals between any retained cut list form an exact chain from start to finish. -/
theorem intervalsBetween_chain (start finish : Fraction.Rational) : ∀ cuts,
    Chain start finish (intervalsBetween start finish cuts)
  | [] => .cons (.nil finish)
  | cut :: tail => .cons (Interval.intervalsBetween_chain cut finish tail)

end Interval

namespace Interval

/-- A cut list produces exactly one more interval than its length. -/
theorem intervalsBetween_length (start finish : Fraction.Rational) : ∀ cuts,
    (intervalsBetween start finish cuts).length = cuts.length + 1
  | [] => rfl
  | cut :: tail => by
      change (intervalsBetween cut finish tail).length + 1 = (tail.length + 1) + 1
      rw [Interval.intervalsBetween_length]

end Interval

namespace Interval

/-- A common lower bound for the start and all cuts bounds every interval start.

Each starting endpoint is the supplied start or a retained cut. A common
non-strict lower bound is therefore preserved along the exact finite chain. -/
theorem intervalsBetween_lower {bound finish : Fraction.Rational} :
    ∀ {cuts : List Fraction.Rational} {start : Fraction.Rational},
      bound ≤ start → (∀ cut ∈ cuts, bound ≤ cut) →
      ∀ interval ∈ intervalsBetween start finish cuts, bound ≤ interval.start
  | [], start, lower, _, interval, member => by
      have equal : interval = ⟨start, finish⟩ :=
        (Membership.mem_cons.mp member).resolve_right (fun impossible => by nomatch impossible)
      exact equal ▸ lower
  | cut :: tail, start, lower, bounds, interval, member => by
      rcases Membership.mem_cons.mp member with atHead | inTail
      · exact atHead ▸ lower
      · exact Interval.intervalsBetween_lower (bounds cut List.mem_cons_self)
          (fun other otherMember => bounds other (List.mem_cons_of_mem cut otherMember))
          interval inTail

end Interval

namespace Interval

/-- Every resulting finish endpoint is the supplied final endpoint or a retained cut.

The chain retains the input cut order and uses each cut as an intermediate
finish. Its final interval ends at the supplied final endpoint. -/
theorem intervalsBetween_finish (start finish : Fraction.Rational) : ∀ cuts,
    ∀ interval ∈ intervalsBetween start finish cuts,
      interval.finish = finish ∨ interval.finish ∈ cuts
  | [], interval, member => by
      have equal : interval = ⟨start, finish⟩ :=
        (Membership.mem_cons.mp member).resolve_right (fun impossible => by nomatch impossible)
      exact Or.inl (congrArg Interval.finish equal)
  | cut :: tail, interval, member => by
      rcases Membership.mem_cons.mp member with atHead | inTail
      · exact Or.inr (atHead ▸ List.mem_cons_self)
      · rcases intervalsBetween_finish cut finish tail interval inTail with last | interior
        · exact Or.inl last
        · exact Or.inr (List.mem_cons_of_mem cut interior)

end Interval

namespace Interval

/-- No retained cut lies inside an adjacent interval of a strictly increasing list.

The interval endpoints are consecutive retained cuts or the supplied outer
endpoints. Strict pairwise order excludes every other retained cut from its interior. -/
theorem intervalsBetween_no_cut (start finish : Fraction.Rational) : ∀ {cuts},
    cuts.Pairwise (· < ·) → ∀ {cut}, cut ∈ cuts →
    ∀ {interval}, interval ∈ intervalsBetween start finish cuts →
      ¬(interval.start < cut ∧ cut < interval.finish)
  | [], _, _, member, _, _, _ => by nomatch member
  | head :: tail, sorted, cut, member, interval, inIntervals, between => by
      rcases Membership.mem_cons.mp inIntervals with atHead | inTail
      · have belowHead : cut < head := by simpa only [atHead] using between.2
        rcases Membership.mem_cons.mp member with atCut | cutInTail
        · exact lt_irrefl head (atCut ▸ belowHead)
        · exact lt_asymm belowHead ((List.pairwise_cons.mp sorted).1 cut cutInTail)
      · rcases Membership.mem_cons.mp member with atHead | cutInTail
        · have lower : head ≤ interval.start :=
            intervalsBetween_lower (show head ≤ head from le_rfl)
              (fun other otherMember => ((List.pairwise_cons.mp sorted).1 other otherMember).le)
              interval inTail
          exact (not_lt_of_ge lower) (atHead ▸ between.1)
        · exact Interval.intervalsBetween_no_cut head finish (List.pairwise_cons.mp
            sorted).2
            cutInTail inTail between

end Interval

end

end Purelib.Integration.Partition

public section

namespace Purelib.Integration.Partition.Interval

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.List

/-- Splitting the original cut list at one retained cut preserves both exact ordered interval blocks. -/
theorem intervalsBetween_split (start middle finish : Rational) (before after : List Rational) :
    intervalsBetween start finish (before ++ middle :: after) =
      intervalsBetween start middle before ++ intervalsBetween middle finish after := by
  induction before generalizing start with
  | nil => rfl
  | cons head tail retained =>
      change (⟨start, head⟩ : Interval) :: intervalsBetween head finish (tail ++ middle :: after) =
        ⟨start, head⟩ :: (intervalsBetween head middle tail ++ intervalsBetween middle finish after)
      exact congrArg (fun intervals => (⟨start, head⟩ : Interval) :: intervals) (retained head)

/-- Cutting a strictly sorted retained request selects exactly its original prefix and suffix interval cuts. -/
theorem filtered_cuts_split (start middle finish : Rational) (before after : List Rational)
    (sorted : (before ++ middle :: after).Pairwise (· < ·))
    (inside : ∀ value ∈ before ++ middle :: after, start < value ∧ value < finish) :
    (before ++ middle :: after).filter (fun value => decide (start < value ∧ value < middle)) = before ∧
      (before ++ middle :: after).filter (fun value => decide (middle < value ∧ value < finish)) = after := by
  have parts := Pairwise.split_append sorted
  have afterLess : ∀ value ∈ after, middle < value := by
    cases parts.2.1 with
    | cons headRelated _ => exact headRelated
  have beforeLess : ∀ value ∈ before, value < middle :=
    fun value member => parts.2.2 value member middle (List.Mem.head _)
  have beforeInside : ∀ value ∈ before, start < value ∧ value < finish :=
    fun value member => inside value (Membership.mem_append.mpr (.inl member))
  have afterInside : ∀ value ∈ after, start < value ∧ value < finish :=
    fun value member => inside value (Membership.mem_append.mpr (.inr (List.Mem.tail middle member)))
  have keep (values : List Rational) (predicate : Rational → Bool)
      (accepted : ∀ value ∈ values, predicate value = true) : values.filter predicate = values := by
    induction values with
    | nil => rfl
    | cons head tail retained =>
        rewrite [Filter.filter_cons_of_pos (accepted head (List.Mem.head _))]
        exact congrArg (List.cons head) (retained (fun value member => accepted value (List.Mem.tail head member)))
  have drop (values : List Rational) (predicate : Rational → Bool)
      (rejected : ∀ value ∈ values, ¬predicate value = true) : values.filter predicate = [] := by
    induction values with
    | nil => rfl
    | cons head tail retained =>
        rewrite [Filter.filter_cons_of_neg (rejected head (List.Mem.head _))]
        exact retained (fun value member => rejected value (List.Mem.tail head member))
  have firstPrefix : before.filter (fun value => decide (start < value ∧ value < middle)) = before :=
    keep _ _ (fun value member => decide_eq_true ⟨(beforeInside value member).1, beforeLess value member⟩)
  have firstSuffix : (middle :: after).filter
      (fun value => decide (start < value ∧ value < middle)) = [] := by
    apply drop
    intro value member selected
    have below := (of_decide_eq_true selected).2
    cases member with
    | head => exact below.2 (Fraction.Order.Basic.le_refl middle)
    | tail _ member => exact below.2 (afterLess value member).le
  have lastPrefix : before.filter (fun value => decide (middle < value ∧ value < finish)) = [] := by
    apply drop
    intro value member selected
    exact (beforeLess value member).2 (of_decide_eq_true selected).1.le
  have lastSuffix : (middle :: after).filter
      (fun value => decide (middle < value ∧ value < finish)) = after := by
    rewrite [Filter.filter_cons_of_neg (head := middle) (by
      intro selected
      exact (of_decide_eq_true selected).1.2 (Fraction.Order.Basic.le_refl middle))]
    exact keep _ _ (fun value member => decide_eq_true ⟨afterLess value member, (afterInside value member).2⟩)
  constructor
  · rewrite [Filter.filter_append, firstPrefix, firstSuffix]
    exact Append.append_nil before
  · rewrite [Filter.filter_append, lastPrefix, lastSuffix]
    rfl

/-- A fine retained cut request refines the exact coarse interval word into its original contiguous child blocks.

Both requests are strictly sorted inside the displayed endpoints, and each
coarse cut is an actual fine-cut occurrence. Every block uses the same
original fine request filtered by that parent's strict endpoints; the
identity preserves the complete ordered fine interval list.
-/
theorem intervalsBetween_refine (start finish : Rational) (coarse fine : List Rational)
    (coarseSorted : coarse.Pairwise (· < ·))
    (coarseInside : ∀ value ∈ coarse, start < value ∧ value < finish)
    (fineSorted : fine.Pairwise (· < ·))
    (fineInside : ∀ value ∈ fine, start < value ∧ value < finish)
    (included : ∀ value ∈ coarse, value ∈ fine) :
    intervalsBetween start finish fine = (intervalsBetween start finish coarse).flatMap
      (fun parent => intervalsBetween parent.start parent.finish
        (fine.filter (fun value => decide (parent.start < value ∧ value < parent.finish)))) := by
  have keep (values : List Rational) (predicate : Rational → Bool)
      (accepted : ∀ value ∈ values, predicate value = true) : values.filter predicate = values := by
    induction values with
    | nil => rfl
    | cons head tail retained =>
        rewrite [Filter.filter_cons_of_pos (accepted head (List.Mem.head _))]
        exact congrArg (List.cons head) (retained (fun value member => accepted value (List.Mem.tail head member)))
  induction coarse generalizing start fine with
  | nil =>
      change intervalsBetween start finish fine =
        intervalsBetween start finish (fine.filter (fun value => decide (start < value ∧ value < finish))) ++ []
      have original := keep fine _ (fun value member => decide_eq_true (fineInside value member))
      rewrite [original]
      exact (Append.append_nil _).symm
  | cons cut tail retained =>
      cases coarseSorted with
      | cons cutBefore tailSorted =>
          rcases Membership.split_of_mem (included cut (List.Mem.head _)) with ⟨before, after, fineOriginal⟩
          cases fineOriginal
          have filters := filtered_cuts_split start cut finish before after fineSorted fineInside
          have parts := Pairwise.split_append fineSorted
          have afterSorted : after.Pairwise (· < ·) := by
            cases parts.2.1 with
            | cons _ ordered => exact ordered
          have afterInside : ∀ value ∈ after, cut < value ∧ value < finish := by
            intro value member
            have below : cut < value := by
              cases parts.2.1 with
              | cons related _ => exact related value member
            exact ⟨below, (fineInside value
              (Membership.mem_append.mpr (.inr (List.Mem.tail cut member)))).2⟩
          have tailInside : ∀ value ∈ tail, cut < value ∧ value < finish :=
            fun value member => ⟨cutBefore value member, (coarseInside value (List.Mem.tail cut member)).2⟩
          have tailIncluded : ∀ value ∈ tail, value ∈ after := by
            intro value member
            have selected : value ∈ (before ++ cut :: after).filter
                (fun point => decide (cut < point ∧ point < finish)) :=
              Filter.mem_filter.mpr ⟨included value (List.Mem.tail cut member),
                decide_eq_true (tailInside value member)⟩
            rewrite [filters.2] at selected
            exact selected
          have tailEqual := retained cut after tailSorted tailInside afterSorted afterInside tailIncluded
          have tailView : (intervalsBetween cut finish tail).flatMap
              (fun parent => intervalsBetween parent.start parent.finish
                ((before ++ cut :: after).filter
                  (fun value => decide (parent.start < value ∧ value < parent.finish)))) =
              (intervalsBetween cut finish tail).flatMap
                (fun parent => intervalsBetween parent.start parent.finish
                  (after.filter (fun value => decide (parent.start < value ∧ value < parent.finish)))) := by
            apply Flatten.flatMap_congr_direct
            intro parent member
            have lower : cut ≤ parent.start := intervalsBetween_lower (Basic.le_refl cut)
              (fun value member => (cutBefore value member).le) parent member
            have upper : parent.finish ≤ finish := by
              rcases intervalsBetween_finish cut finish tail parent member with last | cutMember
              · rewrite [last]
                exact Basic.le_refl finish
              · exact (tailInside parent.finish cutMember).2.le
            let whole : Rational → Bool := fun value => decide (cut < value ∧ value < finish)
            let child : Rational → Bool := fun value => decide (parent.start < value ∧ value < parent.finish)
            have tests (value : Rational) : (whole value && child value) = child value := by
              by_cases inside : parent.start < value ∧ value < parent.finish
              · have inWhole : cut < value ∧ value < finish :=
                  ⟨⟨Basic.le_trans _ _ _ lower inside.1.1,
                    fun reverse => inside.1.2 (Basic.le_trans _ _ _ reverse lower)⟩,
                    ⟨Basic.le_trans _ _ _ inside.2.1 upper,
                      fun reverse => inside.2.2 (Basic.le_trans _ _ _ upper reverse)⟩⟩
                change (decide (cut < value ∧ value < finish) &&
                  decide (parent.start < value ∧ value < parent.finish)) =
                  decide (parent.start < value ∧ value < parent.finish)
                rewrite [decide_eq_true inside, decide_eq_true inWhole]
                rfl
              · change (whole value && decide (parent.start < value ∧ value < parent.finish)) =
                  decide (parent.start < value ∧ value < parent.finish)
                rewrite [decide_eq_false inside]
                cases whole value <;> rfl
            have cutView : (before ++ cut :: after).filter child = after.filter child :=
              (Filter.filter_congr (fun value => whole value && child value) child tests _).symm.trans
                ((Filter.filter_and_eq_filter_filter _ whole child).trans
                  (congrArg (fun values => values.filter child) filters.2))
            exact congrArg (intervalsBetween parent.start parent.finish) cutView
          change intervalsBetween start finish (before ++ cut :: after) =
            intervalsBetween start cut ((before ++ cut :: after).filter
              (fun value => decide (start < value ∧ value < cut))) ++ _
          rewrite [intervalsBetween_split, filters.1]
          exact congrArg (List.append (intervalsBetween start cut before)) (tailEqual.trans tailView.symm)

/-- Every cached interval endpoint satisfies any property retained by both original bounds and every actual cut. -/
theorem intervalsBetween_endpoints (condition : Rational → Prop) (finish : Rational) :
    ∀ (cuts : List Rational) (start : Rational), condition start → condition finish →
      (∀ value ∈ cuts, condition value) →
      ∀ interval ∈ intervalsBetween start finish cuts, condition interval.start ∧ condition interval.finish
  | [], start, initial, terminal, _, interval, member => by
      cases member with
      | head => exact ⟨initial, terminal⟩
      | tail _ impossible => nomatch impossible
  | cut :: tail, start, initial, terminal, inside, interval, member => by
      cases member with
      | head => exact ⟨initial, inside cut (List.Mem.head _)⟩
      | tail _ inTail =>
          exact intervalsBetween_endpoints condition finish tail cut (inside cut (List.Mem.head _)) terminal
            (fun value member => inside value (List.Mem.tail cut member)) interval inTail

end Purelib.Integration.Partition.Interval

end
