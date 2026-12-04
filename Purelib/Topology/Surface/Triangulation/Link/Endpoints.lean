module

import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Nodup
public import Purelib.Topology.Surface.Triangulation.Link.Preparation
public import Purelib.Data.List.Chain
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.List.GetD
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega

/-!
# Actual endpoints of checked vertex links

The first and last corners are read directly from the same retained nonempty
order. Actual gluing adjacency identifies the only possible missing incoming
or outgoing step. A closed order has a successor at every original incident
corner, while a boundary path has its two actual absent endpoint steps.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.OccurrenceIncidence.VertexLink

open Purelib.Topology.Polygon
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : OccurrenceIncidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- The original checked link has a strictly positive retained corner count. -/
theorem length_pos (link : checked.VertexLink vertex order) : 0 < order.corners.length := by
  cases same : order.corners with
  | nil => exact False.elim (link.nonempty same)
  | cons head tail => exact Nat.zero_lt_succ tail.length

/-- Read the first actual corner of the same original nonempty checked link. -/
@[expose] def first (link : checked.VertexLink vertex order) : Corner owner :=
  order.corners[0]'link.length_pos

/-- The retained final coordinate of the same original nonempty checked link. -/
@[expose] def lastIndex (link : checked.VertexLink vertex order) : Fin order.corners.length :=
  ⟨order.corners.length - 1, by have positive := link.length_pos; omega0⟩

/-- The final coordinate's successor equals the length of that same retained original link. -/
theorem lastIndex_succ (link : checked.VertexLink vertex order) :
    link.lastIndex.val + 1 = order.corners.length := by
  have positive := link.length_pos
  change order.corners.length - 1 + 1 = order.corners.length
  omega0

/-- Read the final actual corner of the same original nonempty checked link. -/
@[expose] def last (link : checked.VertexLink vertex order) : Corner owner :=
  order.corners[link.lastIndex.val]'link.lastIndex.isLt

/-- The first retained original corner belongs to that same original vertex. -/
theorem first_vertex (link : checked.VertexLink vertex order) : link.first.vertex = vertex :=
  link.atVertex ⟨0, link.length_pos⟩

/-- The last retained original corner belongs to that same original vertex. -/
theorem last_vertex (link : checked.VertexLink vertex order) : link.last.vertex = vertex :=
  link.atVertex link.lastIndex

/-- The final bounded reading agrees with the original list's last-entry operation for every fallback. -/
theorem last_eq_getLastD (link : checked.VertexLink vertex order) (fallback : Corner owner) :
    link.last = order.corners.getLastD fallback :=
  Purelib.Data.List.getElem_eq_getLastD _ _ link.lastIndex.isLt link.lastIndex_succ fallback

/-- Each retained nonterminal coordinate follows the actual original gluing successor. -/
theorem successor_at (link : checked.VertexLink vertex order) (index : Fin order.corners.length)
    (following : index.val + 1 < order.corners.length) :
    checked.successor (order.corners[index.val]'index.isLt) =
      some (order.corners[index.val + 1]'following) := by
  have adjacent := link.adjacent index
  unfold OccurrenceIncidence.Adjacent at adjacent
  rewrite [dite_eq_left following] at adjacent
  exact adjacent

/-- The same original retained corner order is an inductive chain of actual successor steps. -/
theorem chain (link : checked.VertexLink vertex order) :
    order.corners.IsChain (fun first next => checked.successor first = some next) :=
  Chain.of_steps order.corners (fun index following => link.successor_at index following)

/-- Construct an original checked vertex link from its same retained occurrence chain and endpoint certificates. -/
theorem ofChain (nonempty : order.corners ≠ []) (unique : order.corners.Nodup)
    (atVertex : ∀ index, order.AtVertex vertex index) (covered : ∀ index, order.Covered vertex index)
    (chain : order.corners.IsChain (fun first next => checked.successor first = some next))
    (endpoints : checked.Endpoints order) : checked.VertexLink vertex order := by
  refine ⟨nonempty, unique, atVertex, covered, ?_, endpoints⟩
  intro index
  unfold OccurrenceIncidence.Adjacent
  split
  · rename_i following
    exact Chain.step chain index following
  · exact True.intro

/-- A closed original checked link connects its actual final corner back to its actual first corner. -/
theorem successor_last_of_closed (link : checked.VertexLink vertex order) (closed : order.closed = true) :
    checked.successor link.last = some link.first := by
  cases cornersEq : order.corners with
  | nil => exact False.elim (link.nonempty cornersEq)
  | cons head tail =>
      have firstEq : link.first = head := List.getElem_of_eq (i := 0) cornersEq link.length_pos
      have lastEq := link.last_eq_getLastD head
      rewrite [cornersEq, List.getLastD_cons] at lastEq
      have endpoints := link.endpoints
      unfold OccurrenceIncidence.Endpoints at endpoints
      rewrite [cornersEq, closed] at endpoints
      change checked.successor (tail.getLastD head) = some head at endpoints
      rewrite [lastEq, firstEq]
      exact endpoints

/-- A boundary link's first incoming and last outgoing steps are both absent in the actual original gluing. -/
theorem endpoints_of_path (link : checked.VertexLink vertex order) (boundary : order.closed = false) :
    checked.predecessor link.first = none ∧ checked.successor link.last = none := by
  cases cornersEq : order.corners with
  | nil => exact False.elim (link.nonempty cornersEq)
  | cons head tail =>
      have firstEq : link.first = head := List.getElem_of_eq (i := 0) cornersEq link.length_pos
      have lastEq := link.last_eq_getLastD head
      rewrite [cornersEq, List.getLastD_cons] at lastEq
      have endpoints := link.endpoints
      unfold OccurrenceIncidence.Endpoints at endpoints
      rewrite [cornersEq, boundary] at endpoints
      change checked.predecessor head = none ∧ checked.successor (tail.getLastD head) = none at endpoints
      rewrite [firstEq, lastEq]
      exact endpoints

/-- Every original incident corner of a closed checked link has an actual successor. -/
theorem successor_present_of_closed (link : checked.VertexLink vertex order) (closed : order.closed = true)
    (corner : Corner owner) (incident : corner.vertex = vertex) :
    ∃ next, checked.successor corner = some next := by
  have covered := link.covered corner.code
  unfold LinkOrder.Covered at covered
  rewrite [Corner.ofCode_code] at covered
  rcases Membership.getElem_of_mem (covered incident) with ⟨index, bound, located⟩
  by_cases following : index + 1 < order.corners.length
  · exact ⟨order.corners[index + 1]'following, located ▸ link.successor_at ⟨index, bound⟩ following⟩
  · have terminal : index + 1 = order.corners.length := by omega0
    have lastEq := Purelib.Data.List.getElem_eq_getLastD order.corners index bound terminal corner
    have same := located.symm.trans (lastEq.trans (link.last_eq_getLastD corner).symm)
    refine ⟨link.first, ?_⟩
    rewrite [same]
    exact link.successor_last_of_closed closed

/-- An original incident corner with no outgoing link step is the last actual retained corner. -/
theorem eq_last_of_successor_none (link : checked.VertexLink vertex order) (corner : Corner owner)
    (incident : corner.vertex = vertex) (absent : checked.successor corner = none) : corner = link.last := by
  have covered := link.covered corner.code
  unfold LinkOrder.Covered at covered
  rewrite [Corner.ofCode_code] at covered
  rcases Membership.getElem_of_mem (covered incident) with ⟨index, bound, located⟩
  by_cases following : index + 1 < order.corners.length
  · have step := link.successor_at ⟨index, bound⟩ following
    rewrite [located, absent] at step
    cases step
  · have terminal : index + 1 = order.corners.length := by omega0
    exact located.symm.trans ((Purelib.Data.List.getElem_eq_getLastD order.corners index bound terminal corner).trans
      (link.last_eq_getLastD corner).symm)

/-- An original incident corner with no incoming link step is the first actual retained corner. -/
theorem eq_first_of_predecessor_none (link : checked.VertexLink vertex order) (corner : Corner owner)
    (incident : corner.vertex = vertex) (absent : checked.predecessor corner = none) : corner = link.first := by
  have covered := link.covered corner.code
  unfold LinkOrder.Covered at covered
  rewrite [Corner.ofCode_code] at covered
  rcases Membership.getElem_of_mem (covered incident) with ⟨index, bound, located⟩
  cases index with
  | zero => exact located.symm
  | succ index =>
      have previousBound : index < order.corners.length := Nat.lt_trans (Nat.lt_succ_self index) bound
      have step := link.successor_at ⟨index, previousBound⟩ bound
      rewrite [located] at step
      have recovered := checked.predecessor_successor _ _ step
      rewrite [absent] at recovered
      cases recovered

/-- An original incident corner with no outgoing step belongs to a boundary path, not a closed link. -/
theorem path_of_successor_none (link : checked.VertexLink vertex order) (corner : Corner owner)
    (incident : corner.vertex = vertex) (absent : checked.successor corner = none) : order.closed = false := by
  cases closed : order.closed with
  | false => rfl
  | true =>
      rcases link.successor_present_of_closed closed corner incident with ⟨next, step⟩
      rewrite [absent] at step
      cases step

/-- An original incident corner with no incoming step belongs to a boundary path. -/
theorem path_of_predecessor_none (link : checked.VertexLink vertex order) (corner : Corner owner)
    (incident : corner.vertex = vertex) (absent : checked.predecessor corner = none) : order.closed = false := by
  have firstEq := link.eq_first_of_predecessor_none corner incident absent
  cases closed : order.closed with
  | false => rfl
  | true =>
      have step := checked.predecessor_successor link.last link.first (link.successor_last_of_closed closed)
      rewrite [← firstEq, absent] at step
      cases step

open Purelib.Data.Fin (Bijection) in
/-- Actual predecessor readings permute the same original bounded occurrences of a validated closed link. -/
theorem predecessor_permutation (link : checked.VertexLink vertex order) (closed : order.closed = true)
    (next : Fin order.corners.length → Fin order.corners.length)
    (original : ∀ index, checked.predecessor (order.corners[index.val]'index.isLt) =
      some (order.corners[(next index).val]'(next index).isLt)) :
    List.Perm ((List.ofFn (fun index : Fin order.corners.length => index)).map next)
      (List.ofFn (fun index : Fin order.corners.length => index)) := by
  let following (index : Fin order.corners.length) : Fin order.corners.length :=
    if available : index.val + 1 < order.corners.length then ⟨index.val + 1, available⟩
    else ⟨0, link.length_pos⟩
  have forward (index : Fin order.corners.length) :
      checked.successor (order.corners[index.val]'index.isLt) =
        some (order.corners[(following index).val]'(following index).isLt) := by
    dsimp only [following]
    split
    · rename_i available
      exact link.successor_at index available
    · rename_i unavailable
      have final : index = link.lastIndex := by
        apply Fin.ext
        have bound := index.isLt
        have last := link.lastIndex_succ
        omega0
      change checked.successor (order.corners[index.val]'index.isLt) = some link.first
      have corner := congrArg (fun position : Fin order.corners.length =>
        order.corners[position.val]'position.isLt) final
      exact (congrArg checked.successor corner).trans (link.successor_last_of_closed closed)
  have positions (left right : Fin order.corners.length)
      (same : order.corners[left.val]'left.isLt = order.corners[right.val]'right.isLt) : left = right :=
    Fin.ext (Nodup.getElem_index_injective link.unique left.isLt right.isLt same)
  have backward_forward (index : Fin order.corners.length) : following (next index) = index := by
    have actual := checked.successor_predecessor _ _ (original index)
    have supplied := forward (next index)
    exact positions _ _ (Option.some.inj (supplied.symm.trans actual))
  have forward_backward (index : Fin order.corners.length) : next (following index) = index := by
    have actual := checked.predecessor_successor _ _ (forward index)
    have supplied := original (following index)
    exact positions _ _ (Option.some.inj (supplied.symm.trans actual))
  let retained : Bijection order.corners.length order.corners.length :=
    ⟨next, following, backward_forward, forward_backward⟩
  have ordering := retained.ofFn_perm (fun index => index)
  rewrite [OfFn.Basic.map_ofFn]
  exact ordering

end Purelib.Topology.Surface.Triangulation.OccurrenceIncidence.VertexLink

namespace Purelib.Topology.Surface.Triangulation.VertexLink

open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- Construct an original checked vertex link from its same retained occurrence chain and endpoint certificates. -/
theorem ofChain (nonempty : order.corners ≠ []) (unique : order.corners.Nodup)
    (atVertex : ∀ index, order.AtVertex vertex index) (covered : ∀ index, order.Covered vertex index)
    (chain : order.corners.IsChain (fun first next => checked.successor first = some next))
    (endpoints : order.Endpoints checked) : VertexLink checked vertex order :=
  OccurrenceIncidence.VertexLink.ofChain nonempty unique atVertex covered chain endpoints

end Purelib.Topology.Surface.Triangulation.VertexLink

end
