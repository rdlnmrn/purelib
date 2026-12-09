module

public import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Permutation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Primitive readings distinguish the occurrences of a finite oriented edge
list after loops and opposite pairs have been excluded. Vertex indicator
primitives detect a retained direction positively and every absent direction
nonpositively. Removing the same detected occurrence constructs an exact
reordering, retaining multiplicities without a permutation assumption. -/

namespace Purelib.Topology.Polygon.Stokes

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Topology.Mesh
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)

variable {count : Nat}

/-- Read the two endpoint indicators of one original directed edge at a supplied vertex. -/
private def probe (selected : OrientedEdge count) (vertex : Fin count) : PrimitivePoint :=
  ⟨if vertex = selected.start then 1 else 0, if vertex = selected.finish then 1 else 0⟩

/-- Multiplying two Gaussian endpoint indicators detects their complete ordered endpoint pair. -/
private theorem indicator_mul (first last source target : Fin count) :
    ((if first = source then 1 else 0) * (if last = target then 1 else 0) : Gaussian.Basic.Canonical) =
      if first = source ∧ last = target then 1 else 0 := by
  by_cases starts : first = source
  · by_cases finishes : last = target
    · rewrite [ite_eq_left starts, ite_eq_left finishes, ite_eq_left ⟨starts, finishes⟩]
      decide
    · rewrite [ite_eq_left starts, ite_eq_right finishes, ite_eq_right (fun yes => finishes yes.2)]
      decide
  · by_cases finishes : last = target
    · rewrite [ite_eq_right starts, ite_eq_left finishes, ite_eq_right (fun yes => starts yes.1)]
      decide
    · rewrite [ite_eq_right starts, ite_eq_right finishes, ite_eq_right (fun yes => starts yes.1)]
      decide

/-- An endpoint probe reads the forward occurrence indicator minus the opposite occurrence indicator. -/
private theorem probe_value (selected current : OrientedEdge count) :
    edgeArea (probe selected current.start) (probe selected current.finish) =
      (if current.start = selected.start ∧ current.finish = selected.finish then 1 else 0) -
        (if current.finish = selected.start ∧ current.start = selected.finish then 1 else 0) := by
  unfold edgeArea probe
  rewrite [indicator_mul, indicator_mul]
  rfl

/-- A non-loop edge has a unit positive reading in its own endpoint probe. -/
private theorem probe_self (selected : OrientedEdge count) (nonloop : selected.start ≠ selected.finish) :
    edgeArea (probe selected selected.start) (probe selected selected.finish) = 1 := by
  rewrite [probe_value, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun yes => nonloop yes.2)]
  decide

/-- An edge different from the probed opposite direction has nonnegative real probe reading. -/
private theorem probe_nonnegative (selected current : OrientedEdge count) (different : current ≠ selected.reverse) :
    0 ≤ (edgeArea (probe selected current.start) (probe selected current.finish)).re := by
  have opposite : ¬ (current.finish = selected.start ∧ current.start = selected.finish) :=
    fun yes => different (EdgeCancellation.edge_eq_of_endpoints yes.2 yes.1)
  rewrite [probe_value, ite_eq_right opposite]
  by_cases forward : current.start = selected.start ∧ current.finish = selected.finish
  · rewrite [ite_eq_left forward]
    decide
  · rewrite [ite_eq_right forward]
    decide

/-- An edge different from the probed original direction has nonpositive real probe reading. -/
private theorem probe_nonpositive (selected current : OrientedEdge count) (different : current ≠ selected) :
    (edgeArea (probe selected current.start) (probe selected current.finish)).re ≤ 0 := by
  have forward : ¬ (current.start = selected.start ∧ current.finish = selected.finish) :=
    fun yes => different (EdgeCancellation.edge_eq_of_endpoints yes.1 yes.2)
  rewrite [probe_value, ite_eq_right forward]
  by_cases opposite : current.finish = selected.start ∧ current.start = selected.finish
  · rewrite [ite_eq_left opposite]
    decide
  · rewrite [ite_eq_right opposite]
    decide

/-- A finite list with no occurrence opposite to the selected direction has nonnegative total real probe reading. -/
private theorem probe_sum_nonnegative (selected : OrientedEdge count) (edges : List (OrientedEdge count))
    (missing : selected.reverse ∉ edges) : 0 ≤ (edgeListArea (probe selected) edges).re := by
  induction edges with
  | nil => change (0 : Fraction.Rational) ≤ 0; decide
  | cons head tail ih =>
      have different : head ≠ selected.reverse := fun same => missing (same ▸ List.mem_cons_self)
      have headBound := probe_nonnegative selected head different
      have tailBound := ih (fun member => missing (List.mem_cons_of_mem _ member))
      change 0 ≤ (edgeArea (probe selected head.start) (probe selected head.finish) +
        edgeListArea (probe selected) tail).re
      rewrite [Gaussian.Basic.add_re]
      have added := Fraction.Order.Arithmetic.add_le_add_direct headBound tailBound
      exact added

/-- A finite list missing the selected direction has nonpositive total real probe reading. -/
private theorem probe_sum_nonpositive (selected : OrientedEdge count) (edges : List (OrientedEdge count))
    (missing : selected ∉ edges) : (edgeListArea (probe selected) edges).re ≤ 0 := by
  induction edges with
  | nil => change (0 : Fraction.Rational) ≤ 0; decide
  | cons head tail ih =>
      have different : head ≠ selected := fun same => missing (same ▸ List.mem_cons_self)
      have headBound := probe_nonpositive selected head different
      have tailBound := ih (fun member => missing (List.mem_cons_of_mem _ member))
      change (edgeArea (probe selected head.start) (probe selected head.finish) +
        edgeListArea (probe selected) tail).re ≤ 0
      rewrite [Gaussian.Basic.add_re]
      have added := Fraction.Order.Arithmetic.add_le_add_direct headBound tailBound
      exact added

/-- A reduced list beginning with a non-loop edge has strictly positive real reading in that edge's own probe. -/
private theorem probe_sum_positive (head : OrientedEdge count) (tail : List (OrientedEdge count))
    (nonloop : head.start ≠ head.finish)
    (reduced : (head :: tail).Pairwise (fun first last => first ≠ last.reverse)) :
    0 < (edgeListArea (probe head) (head :: tail)).re := by
  have missing : head.reverse ∉ tail := by
    intro member
    have different := (List.pairwise_cons.mp reduced).1 head.reverse member
    exact different (OrientedEdge.reverse_reverse head).symm
  have tailBound := probe_sum_nonnegative head tail missing
  change 0 < (edgeArea (probe head head.start) (probe head head.finish) +
    edgeListArea (probe head) tail).re
  rewrite [Gaussian.Basic.add_re, probe_self head nonloop]
  exact Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) tailBound

/-- A non-loop leading occurrence in a reduced list must occur in any list with all the same primitive readings. -/
private theorem head_member_of_readings (head : OrientedEdge count) (tail other : List (OrientedEdge count))
    (nonloop : head.start ≠ head.finish)
    (reduced : (head :: tail).Pairwise (fun first last => first ≠ last.reverse))
    (same : ∀ points : Fin count → PrimitivePoint,
      edgeListArea points (head :: tail) = edgeListArea points other) : head ∈ other := by
  by_cases member : head ∈ other
  · exact member
  · have positive := probe_sum_positive head tail nonloop reduced
    have nonpositive := probe_sum_nonpositive head other member
    have reading := congrArg (fun value : Gaussian.Basic.Canonical => value.re) (same (probe head))
    rewrite [reading] at positive
    exact (positive.2 nonpositive).elim

/-- Flattening an indexed finite path family adds the same complete retained path readings in original index order. -/
public theorem edgeListArea_flatten_ofFn {size : Nat} (points : Fin count → PrimitivePoint)
    (paths : Fin size → List (OrientedEdge count)) :
    edgeListArea points (List.ofFn paths).flatten =
      sumFin (fun index => edgeListArea points (paths index)) := by
  induction size with
  | zero => rfl
  | succ size ih =>
      rewrite [OfFn.Basic.ofFn_succ, List.flatten_cons, edgeListArea_append,
        sumFin_succ, ih]
      rfl

namespace EdgeReordering

/-- A permutation of the original edge occurrences gives an exact adjacent-swap reordering.

Constructor induction preserves every occurrence and its multiplicity.
The two permutation conventions reverse the arguments of an adjacent
swap; their original list orders otherwise remain unchanged.
-/
public theorem ofPerm {left right : List (OrientedEdge count)} (ordering : List.Perm left right) :
    EdgeReordering left right := by
  induction ordering with
  | nil => exact .nil
  | cons head ordering ih => exact .cons head ih
  | swap first second tail => exact .swap second first tail
  | trans first second ihFirst ihSecond => exact .trans ihFirst ihSecond

/-- An exact edge-occurrence reordering gives a permutation of the same original lists. -/
public theorem toPerm {left right : List (OrientedEdge count)} (ordering : EdgeReordering left right) :
    List.Perm left right := by
  induction ordering with
  | nil => exact .nil
  | cons head ordering ih => exact .cons head ih
  | swap first second tail => exact .swap second first tail
  | trans first second ihFirst ihSecond => exact .trans ihFirst ihSecond

/-- Reordering original edge occurrences preserves the absence of duplicates. -/
public theorem nodup {left right : List (OrientedEdge count)} (ordering : EdgeReordering left right)
    (unique : left.Nodup) : right.Nodup := Permutation.nodup ordering.toPerm unique

/-- Reverse an exact occurrence reordering while retaining its same two original edge lists. -/
public theorem symm {left right : List (OrientedEdge count)} (ordering : EdgeReordering left right) :
    EdgeReordering right left := by
  induction ordering with
  | nil => exact .nil
  | cons head ordering ih => exact .cons head ih
  | swap first second tail => exact .swap second first tail
  | trans first second ihFirst ihSecond => exact .trans ihSecond ihFirst

/-- An exact occurrence reordering preserves the complete retained edge count. -/
public theorem length_eq {left right : List (OrientedEdge count)} (ordering : EdgeReordering left right) :
    left.length = right.length := by
  induction ordering with
  | nil => rfl
  | cons head ordering ih => exact congrArg Nat.succ ih
  | swap first second tail => rfl
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- An exact occurrence reordering preserves and reflects membership of every original edge. -/
public theorem mem_iff {left right : List (OrientedEdge count)} (ordering : EdgeReordering left right)
    (edge : OrientedEdge count) : edge ∈ left ↔ edge ∈ right := by
  induction ordering with
  | nil => exact Iff.rfl
  | cons head ordering ih =>
      exact Membership.mem_cons.trans ((or_congr Iff.rfl ih).trans Membership.mem_cons.symm)
  | swap first second tail =>
      constructor
      · intro member
        rcases Membership.mem_cons.mp member with same | remaining
        · exact List.mem_cons_of_mem _ (Membership.mem_cons.mpr (.inl same))
        · rcases Membership.mem_cons.mp remaining with same | remaining
          · exact Membership.mem_cons.mpr (.inl same)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ remaining)
      · intro member
        rcases Membership.mem_cons.mp member with same | remaining
        · exact List.mem_cons_of_mem _ (Membership.mem_cons.mpr (.inl same))
        · rcases Membership.mem_cons.mp remaining with same | remaining
          · exact Membership.mem_cons.mpr (.inl same)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ remaining)
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- Equal primitive readings determine an exact reordering of finite loop-free lists without opposite pairs.

Both lists retain their original edge occurrences and may have repeated
occurrences in the same direction. Endpoint indicator primitives locate
each leading occurrence, and removing that same occurrence retains all
remaining readings. Structural recursion supplies the reordering with no
successful-search or occurrence-correspondence premise.
-/
public theorem of_readings (left right : List (OrientedEdge count))
    (leftNonloop : ∀ edge ∈ left, edge.start ≠ edge.finish)
    (rightNonloop : ∀ edge ∈ right, edge.start ≠ edge.finish)
    (leftReduced : left.Pairwise (fun first last => first ≠ last.reverse))
    (rightReduced : right.Pairwise (fun first last => first ≠ last.reverse))
    (same : ∀ points : Fin count → PrimitivePoint, edgeListArea points left = edgeListArea points right) :
    EdgeReordering left right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => exact .nil
      | cons head tail =>
          have member := head_member_of_readings head tail [] (rightNonloop head List.mem_cons_self)
            rightReduced (fun points => (same points).symm)
          exact (List.not_mem_nil member).elim
  | cons head tail ih =>
      have member := head_member_of_readings head tail right (leftNonloop head List.mem_cons_self) leftReduced same
      rcases Membership.split_of_mem member with ⟨before, after, split⟩
      subst right
      have moved := EdgeCancellation.EdgeReordering.move_head head before after
      have tailReadings : ∀ points : Fin count → PrimitivePoint,
          edgeListArea points tail = edgeListArea points (before ++ after) := by
        intro points
        have whole := (same points).trans (edgeListArea_reordering points moved).symm
        change edgeArea (points head.start) (points head.finish) + edgeListArea points tail =
          edgeArea (points head.start) (points head.finish) + edgeListArea points (before ++ after) at whole
        exact _root_.add_left_cancel whole
      have tailNonloop : ∀ edge ∈ tail, edge.start ≠ edge.finish :=
        fun edge included => leftNonloop edge (List.mem_cons_of_mem _ included)
      have remainingNonloop : ∀ edge ∈ before ++ after, edge.start ≠ edge.finish := by
        intro edge included
        rcases Membership.mem_append.mp included with beforeMember | afterMember
        · exact rightNonloop edge (Membership.mem_append.mpr (.inl beforeMember))
        · exact rightNonloop edge (Membership.mem_append.mpr (.inr (List.mem_cons_of_mem _ afterMember)))
      have remainingReduced := Pairwise.pairwise_remove_middle rightReduced
      exact (EdgeReordering.cons head (ih (before ++ after) tailNonloop remainingNonloop
        (List.pairwise_cons.mp leftReduced).2 remainingReduced tailReadings)).trans moved

end EdgeReordering

end Purelib.Topology.Polygon.Stokes
