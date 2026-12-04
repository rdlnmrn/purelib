module
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Tactic.Ring

public import Purelib.Integration.Partition.Interval
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.List.Reverse
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Retained occurrence prefixes and adjacent interval endpoints

The original chain constructors determine the starting coordinate of every
actual prefix and the shared endpoints of consecutive original occurrences.
Every indexed reading retains its original list and explicit finite bound.
-/

public section

namespace Purelib.Integration.Partition.Interval.Chain

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List

/-- Removing the actual first interval leaves the same retained tail starting at its exact finish. -/
theorem tail {start finish : Rational} {first : Interval} {remaining : List Interval} :
    Chain start finish (first :: remaining) → Chain first.finish finish remaining
  | .cons rest => rest

/-- Consecutive actual finite readings of one original point family retain their exact endpoint chain. -/
theorem ofFn (point : Nat → Rational) : ∀ count,
    Chain (point 0) (point count)
      (List.ofFn (fun index : Fin count => (⟨point index.val, point (index.val + 1)⟩ : Interval)))
  | 0 => .nil _
  | count + 1 => by
    rewrite [Purelib.Data.List.OfFn.Basic.ofFn_succ]
    exact .cons (ofFn (fun index => point (index + 1)) count)

/-- A chain between distinct original endpoints has at least one actual retained interval occurrence. -/
theorem nonempty {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) (different : start ≠ finish) : 0 < intervals.length := by
  cases intervals with
  | nil => cases chain; exact False.elim (different rfl)
  | cons interval remaining => exact Nat.zero_lt_succ _

/-- The original first occurrence starts at the actual chain's retained initial endpoint. -/
theorem first_start {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) (nonempty : 0 < intervals.length) :
    (intervals[0]'nonempty).start = start := by
  cases intervals with
  | nil => nomatch nonempty
  | cons interval remaining =>
      cases interval with
      | mk first last =>
          cases chain
          rfl

/-- The first bounded interval starts at the original chain's retained initial endpoint. -/
theorem start_eq {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) (bound : 0 < intervals.length) :
    (intervals[0]'bound).start = start :=
  first_start chain bound

/-- The actual prefix before a retained occurrence chains the original start to that same occurrence's start. -/
theorem take_to_start {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) (index : Nat) (bound : index < intervals.length) :
    Chain start (intervals[index]'bound).start (intervals.take index) := by
  induction intervals generalizing start index with
  | nil => nomatch bound
  | cons interval remaining induction =>
      cases interval with
      | mk first last =>
          cases chain with
          | cons rest =>
              cases index with
              | zero => exact .nil start
              | succ index => exact .cons (induction rest index (Nat.lt_of_succ_lt_succ bound))

/-- Consecutive retained occurrences meet at the original chain's same actual endpoint. -/
theorem adjacent {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) (index : Nat) (bound : index + 1 < intervals.length) :
    (intervals[index]'(Nat.lt_trans (Nat.lt_succ_self index) bound)).finish =
      (intervals[index + 1]'bound).start := by
  induction intervals generalizing start index with
  | nil => nomatch bound
  | cons interval remaining induction =>
      cases interval with
      | mk first last =>
          cases chain with
          | cons rest =>
              cases index with
              | zero => exact (first_start rest (Nat.lt_of_succ_lt_succ bound)).symm
              | succ index => exact induction rest index (Nat.lt_of_succ_lt_succ bound)

/-- The actual last bounded occurrence finishes at the original chain's retained terminal endpoint. -/
theorem last_finish {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) (index : Nat) (bound : index < intervals.length)
    (last : index + 1 = intervals.length) : (intervals[index]'bound).finish = finish := by
  induction intervals generalizing start index with
  | nil => nomatch bound
  | cons interval remaining induction =>
      cases interval with
      | mk first lastPoint =>
          cases chain with
          | cons rest =>
              cases index with
              | zero =>
                  cases remaining with
                  | nil => cases rest; rfl
                  | cons next tail => simp only [List.length_cons] at last; omega0
              | succ index =>
                  exact induction rest index (Nat.lt_of_succ_lt_succ bound) (Nat.succ.inj last)

/-- The final bounded interval finishes at the original chain's retained terminal endpoint. -/
theorem finish_eq {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) (index : Nat)
    (bound : index < intervals.length) (last : index + 1 = intervals.length) :
    (intervals[index]'bound).finish = finish :=
  last_finish chain index bound last

/-- Read a bounded endpoint from the same original interval inventory and its retained terminal value.

Every nonterminal position reads the original interval's starting field.
The final position reads the supplied terminal value; the chain laws below
derive its agreement with each original finish, including an empty chain.
-/
@[expose] def endpoint (intervals : List Interval) (finish : Rational)
    (index : Fin (intervals.length + 1)) : Rational :=
  if inside : index.val < intervals.length then (intervals[index.val]'inside).start else finish

/-- Each bounded original occurrence reads its own retained starting endpoint. -/
theorem endpoint_start (intervals : List Interval) (finish : Rational) (index : Fin intervals.length) :
    endpoint intervals finish index.castSucc = (intervals[index.val]'index.isLt).start := by
  dsimp only [endpoint]
  rewrite [dite_eq_left (show index.castSucc.val < intervals.length from index.isLt)]
  rfl

/-- The final bounded position reads the same supplied terminal value. -/
theorem endpoint_last (intervals : List Interval) (finish : Rational) :
    endpoint intervals finish (Fin.last intervals.length) = finish := by
  dsimp only [endpoint, Fin.last]
  rewrite [dite_eq_right (Nat.lt_irrefl intervals.length)]
  rfl

/-- The first endpoint of an actual original chain is its retained initial value, including the empty chain. -/
theorem endpoint_initial {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) :
    endpoint intervals finish ⟨0, Nat.zero_lt_succ _⟩ = start := by
  cases intervals with
  | nil => cases chain; rfl
  | cons interval remaining =>
      have actual := endpoint_start (interval :: remaining) finish ⟨0, Nat.zero_lt_succ _⟩
      exact actual.trans (first_start chain (Nat.zero_lt_succ _))

/-- Every original occurrence finishes at the same next bounded endpoint, as derived from the actual chain.

The last occurrence uses the retained terminal value; every other occurrence
uses the next original interval's starting field and its genuine adjacency.
-/
theorem endpoint_finish {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) (index : Fin intervals.length) :
    endpoint intervals finish index.succ = (intervals[index.val]'index.isLt).finish := by
  by_cases next : index.val + 1 < intervals.length
  · have actual : endpoint intervals finish index.succ = (intervals[index.val + 1]'next).start := by
      dsimp only [endpoint, Fin.succ]
      rewrite [dite_eq_left next]
      rfl
    exact actual.trans (adjacent chain index.val next).symm
  · have last : index.val + 1 = intervals.length := by omega0
    have actual : endpoint intervals finish index.succ = finish := by
      dsimp only [endpoint, Fin.succ]
      rewrite [dite_eq_right next]
      rfl
    exact actual.trans (last_finish chain index.val index.isLt last).symm

/-- The actual endpoint occurrences of a retained chain have the same inventory after including its two outer endpoints.

Each displayed interval contributes its original start and finish. The
chain constructors match adjacent endpoints, and the finite permutation
retains every repeated occurrence without imposing an orientation.
-/
theorem endpoint_permutation {Endpoint : Type u} (reading : Rational → Endpoint)
    {start finish : Rational} {intervals : List Interval} (chain : Chain start finish intervals) :
    List.Perm (reading start :: intervals.map (fun interval => reading interval.finish))
      (reading finish :: intervals.map (fun interval => reading interval.start)) := by
  induction chain with
  | nil point => exact Permutation.refl _
  | @cons first middle last remaining rest retained =>
      exact (List.Perm.cons (reading first) retained).trans (List.Perm.swap (reading last) (reading first) _)

/-- Two original interval chains concatenate at their actual shared endpoint, retaining every ordered occurrence. -/
theorem append {start middle finish : Rational} {first second : List Interval}
    (left : Chain start middle first) (right : Chain middle finish second) :
    Chain start finish (first ++ second) := by
  induction first generalizing start with
  | nil => cases left; exact right
  | cons interval remaining retained =>
      cases interval with
      | mk initial terminal =>
          cases left with
          | cons rest => exact .cons (retained rest)

/-- Every stationary retained interval reads the original chain's same endpoint.

The hypothesis concerns each actual displayed interval's two scalar
endpoints. Structural induction follows the original chain and its
bounded occurrence, retaining the ordered interval list unchanged.
-/
theorem stationary_readback {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals)
    (stationary : ∀ interval ∈ intervals, interval.start = interval.finish)
    (index : Nat) (bound : index < intervals.length) :
    (intervals[index]'bound).start = start ∧ (intervals[index]'bound).finish = start := by
  induction intervals generalizing start index with
  | nil => nomatch bound
  | cons interval remaining retained =>
      cases interval with
      | mk first middle =>
          cases chain with
          | cons rest =>
              have same := stationary _ List.mem_cons_self
              cases index with
              | zero => exact ⟨rfl, same.symm⟩
              | succ index =>
                  have original := retained rest
                    (fun interval member => stationary interval (List.mem_cons_of_mem _ member))
                    index (Nat.lt_of_succ_lt_succ bound)
                  exact ⟨original.1.trans same.symm, original.2.trans same.symm⟩

/-- Reversing the actual occurrence order and both endpoints gives the opposite original chain.

The displayed interval list is retained through its actual reverse and
map operations. Structural induction appends the reversed original head
to the genuine reversed tail; no endpoint or coverage witness is selected.
-/
theorem reverse {start finish : Rational} {intervals : List Interval}
    (chain : Chain start finish intervals) :
    Chain finish start (intervals.reverse.map (fun interval => (⟨interval.finish, interval.start⟩ : Interval))) := by
  induction intervals generalizing start finish with
  | nil => cases chain; exact .nil _
  | cons interval remaining retained =>
      cases interval with
      | mk first middle =>
          cases chain with
          | cons rest =>
              rewrite [Reverse.reverse_cons, Map.map_append]
              exact append (retained rest) (.cons (.nil _))

/-- Two actual equal-length chains with the same initial point and uniform step retain the same interval list.

Both step hypotheses concern the endpoints of every displayed original
interval. The original chain constructors identify the first endpoints;
equal step values identify the next endpoints before structural recursion.
-/
theorem eq_of_uniform_step {start firstFinish secondFinish step : Rational}
    {first second : List Interval} (left : Chain start firstFinish first)
    (right : Chain start secondFinish second) (lengths : first.length = second.length)
    (leftStep : ∀ interval ∈ first, interval.finish = interval.start + step)
    (rightStep : ∀ interval ∈ second, interval.finish = interval.start + step) : first = second := by
  induction first generalizing start second with
  | nil =>
      cases second with
      | nil => rfl
      | cons head tail => nomatch lengths
  | cons interval remaining retained =>
      cases second with
      | nil => nomatch lengths
      | cons other rest =>
          cases interval with
          | mk first middle =>
              cases left with
              | cons leftTail =>
                  cases other with
                  | mk second next =>
                      cases right with
                      | cons rightTail =>
                          have firstStep := leftStep _ List.mem_cons_self
                          have secondStep := rightStep _ List.mem_cons_self
                          have same : middle = next := firstStep.trans secondStep.symm
                          cases same
                          have tailEq := retained leftTail rightTail (Nat.succ.inj lengths)
                            (fun interval member => leftStep interval (List.mem_cons_of_mem _ member))
                            (fun interval member => rightStep interval (List.mem_cons_of_mem _ member))
                          exact congrArg (fun values => (⟨start, middle⟩ : Interval) :: values) tailEq

end Purelib.Integration.Partition.Interval.Chain

public section

namespace Purelib.Integration.Partition.Interval.Chain

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List

/-- Signed affine coordinates preserve an original interval chain and its exact first-order bounds.

Each original interval supplies its own signed width. The endpoint chain,
secant identity and vanishing affine remainder are derived from
those same endpoints, including reversed or collapsed intervals. No order
or positivity of the widths is required.
-/
theorem affine_data {Item : Type} (intervals : Item → Interval) (items : List Item)
    {first last : Rational} (chain : Chain first last (items.map intervals)) :
    Chain first last (items.map (fun item =>
      (⟨(intervals item).start + ((intervals item).finish - (intervals item).start) * 0,
        (intervals item).start + ((intervals item).finish - (intervals item).start) * 1⟩ : Interval))) ∧
    (∀ item (x y : Rational),
      (intervals item).start + ((intervals item).finish - (intervals item).start) * x -
        ((intervals item).start + ((intervals item).finish - (intervals item).start) * y) =
          ((intervals item).finish - (intervals item).start) * (x - y)) ∧
    (∀ item (x y : Rational),
      (intervals item).start + ((intervals item).finish - (intervals item).start) * x -
        ((intervals item).start + ((intervals item).finish - (intervals item).start) * y) -
          ((intervals item).finish - (intervals item).start) * (x - y) = 0) := by
  have endpoints (item) :
      (⟨(intervals item).start + ((intervals item).finish - (intervals item).start) * 0,
        (intervals item).start + ((intervals item).finish - (intervals item).start) * 1⟩ : Interval) =
        intervals item := by
    apply congrArg₂ Interval.mk
    · ring1
    · ring1
  refine ⟨(Map.map_congr_left (fun item _ => endpoints item)).symm ▸ chain, ?_, ?_⟩
  · intro item x y
    ring1
  · intro item x y
    ring1

end Purelib.Integration.Partition.Interval.Chain

end
