module

public import Purelib.Topology.Surface.Triangulation.Link.Preparation
import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Data.List.Filter
import Purelib.Data.List.GetD
import Purelib.Data.List.Membership
import Purelib.Data.List.Search
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation

/-! # Completeness of successor-generated vertex links -/

public section

namespace Purelib.Topology.Surface.Triangulation.VertexLink

open Purelib.Topology.Polygon
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- Select the original incident occurrences in their face order. -/
private def incidentCorners (owner : Stokes.Triangulation vertexCount faceCount) (vertex : Fin vertexCount) :
    List (Corner owner) :=
  (List.ofFn (Corner.ofCode owner)).filter (fun corner => decide (corner.vertex = vertex))

/-- A selected occurrence belongs to the original index exactly when its vertex does. -/
private theorem mem_incident {corner : Corner owner} :
    corner ∈ incidentCorners owner vertex ↔ corner.vertex = vertex := by
  constructor
  · intro member
    exact of_decide_eq_true (Filter.mem_filter.mp member).2
  · intro equal
    exact Filter.mem_filter.mpr
      ⟨OfFn.Basic.mem_ofFn.mpr ⟨corner.code, corner.ofCode_code⟩, decide_eq_true equal⟩

/-- The incident count computed by the walk is the length of any checked order. -/
private theorem incident_length (link : VertexLink checked vertex order) :
    (incidentCorners owner vertex).length = order.corners.length := by
  apply Permutation.length_eq
  apply Permutation.of_nodup_mem_iff
  · apply Filter.pairwise_filter
    apply OfFn.Nodup.nodup_ofFn_of_injective
    intro first second same
    exact (Corner.code_ofCode owner first).symm.trans
      ((congrArg Corner.code same).trans (Corner.code_ofCode owner second))
  · exact link.unique
  · intro corner
    constructor
    · intro member
      have covered := link.covered corner.code
      unfold LinkOrder.Covered at covered
      rewrite [Corner.ofCode_code] at covered
      exact covered (mem_incident.mp member)
    · intro member
      exact mem_incident.mpr (link.member_vertex corner member)

/-- A chain is exactly the bounded successor walk from its head. -/
private theorem follow_chain {corners : List (Corner owner)}
    (chain : corners.IsChain (fun first last => checked.successor first = some last)) :
    (Incidence.linkOrderUsing.follow checked) corners.length corners.head? = corners := by
  induction chain with
  | nil => rfl
  | singleton first => rfl
  | cons_cons adjacent tail retained =>
      change _ :: (Incidence.linkOrderUsing.follow checked) (_ :: _).length (checked.successor _) = _
      rewrite [adjacent]
      exact congrArg (List.cons _) retained

/-- The first boundary gap in the finite incident bank names the original path's first corner. -/
private theorem boundaryStart (link : VertexLink checked vertex order) (boundary : order.closed = false) :
    (incidentCorners owner vertex).find? (fun corner => (checked.predecessor corner).isNone) =
      some link.first := by
  let absent := fun corner => (checked.predecessor corner).isNone
  cases found : (incidentCorners owner vertex).find? absent with
  | none =>
      have rejected := Search.find?_eq_none.mp found link.first (mem_incident.mpr link.first_vertex)
      have selected : absent link.first = true := by
        change (checked.toOccurrenceIncidence.predecessor link.first).isNone = true
        rw [(link.endpoints_of_path boundary).1]
        rfl
      exact False.elim (Bool.noConfusion (rejected.symm.trans selected))
  | some corner =>
      have incident := mem_incident.mp (Search.find?_eq_some_mem_certificate found)
      have selected := Search.find?_eq_some_accepts_certificate found
      have gap : checked.predecessor corner = none := Option.eq_none_of_isNone selected
      exact congrArg some (link.eq_first_of_predecessor_none corner incident gap)

/-- An exhaustive original open vertex path is recovered in its exact order. -/
theorem linkOrder_eq_of_path (link : VertexLink checked vertex order) (boundary : order.closed = false) :
    checked.linkOrder vertex = order := by
  change (match (incidentCorners owner vertex).find? _ with
    | some start => LinkOrder.path
        ((Incidence.linkOrderUsing.follow checked) (incidentCorners owner vertex).length (some start))
    | none => _) = _
  rw [boundaryStart link boundary, incident_length link]
  have first : order.corners.head? = some link.first := by
    cases same : order.corners with
    | nil => exact False.elim (link.nonempty same)
    | cons head tail => exact congrArg some (List.getElem_of_eq (i := 0) same link.length_pos).symm
  change LinkOrder.path ((Incidence.linkOrderUsing.follow checked) order.corners.length (some link.first)) = order
  rw [← first, follow_chain link.chain]
  cases order with
  | mk closed corners =>
      change closed = false at boundary
      cases boundary
      rfl

/-- A closed successor chain keeps its final step back to its displayed head. -/
private def Closes (checked : Incidence gluing) : List (Corner owner) → Prop
  | [] => False
  | first :: rest => (first :: rest).IsChain (fun left right => checked.successor left = some right) ∧
      checked.successor (rest.getLastD first) = some first

/-- A closed checked link is a successor chain with its original closing step. -/
private theorem closes (link : VertexLink checked vertex order) (closed : order.closed = true) :
    Closes checked order.corners := by
  cases same : order.corners with
  | nil => exact False.elim (link.nonempty same)
  | cons first rest =>
      have head := List.getElem_of_eq (i := 0) same link.length_pos
      have last := link.last_eq_getLastD first
      rw [same, List.getLastD_cons] at last
      refine ⟨same ▸ link.chain, ?_⟩
      exact (congrArg checked.successor last.symm).trans ((link.successor_last_of_closed closed).trans
        (congrArg some head))

/-- Moving one original head to the end reads the same closed successor chain in cyclic order. -/
private theorem closes_move_head {first : Corner owner} {rest : List (Corner owner)}
    (closed : Closes checked (first :: rest)) : Closes checked (rest ++ [first]) := by
  cases rest with
  | nil => exact closed
  | cons next tail =>
      change (first :: next :: tail).IsChain (fun left right => checked.successor left = some right) ∧
        checked.successor ((next :: tail).getLastD first) = some first at closed
      rw [List.getLastD_cons] at closed
      rcases closed with ⟨chain, back⟩
      cases chain with
      | cons_cons step retained =>
          change ((next :: tail) ++ [first]).IsChain (fun left right => checked.successor left = some right) ∧
            checked.successor ((tail ++ [first]).getLastD next) = some next
          rw [getLastD_append_cons]
          exact ⟨Chain.append retained (.singleton first) back, step⟩

/-- Rebase a closed chain at the same original occurrence, moving the preceding entries to the end. -/
private theorem closes_rotate (before : List (Corner owner)) (seed : Corner owner)
    (suffix : List (Corner owner)) (closed : Closes checked (before ++ seed :: suffix)) :
    Closes checked ((seed :: suffix) ++ before) := by
  induction before generalizing suffix with
  | nil =>
      rw [List.append_nil]
      exact closed
  | cons first rest retained =>
      have rotated := closes_move_head closed
      have next : Closes checked (rest ++ seed :: (suffix ++ [first])) := by
        rw [← List.cons_append, ← List.append_assoc]
        exact rotated
      have result := retained (suffix ++ [first]) next
      rw [← List.cons_append, List.append_assoc] at result
      exact result

/-- The rebased original closed chain certifies an order on the same original incident corners. -/
private theorem ofClosingChain (link : VertexLink checked vertex order)
    {seed : Corner owner} {rest : List (Corner owner)}
    (same : List.Perm (seed :: rest) order.corners) (closed : Closes checked (seed :: rest)) :
    VertexLink checked vertex (LinkOrder.cycle (seed :: rest)) := by
  apply ofChain (fun empty => by cases empty) (Permutation.nodup same.symm link.unique)
  · intro index
    change ((seed :: rest)[index.val]'index.isLt).vertex = vertex
    exact link.member_vertex _ ((Permutation.mem_iff same _).mp (List.getElem_mem index.isLt))
  · intro index incident
    exact (Permutation.mem_iff same _).mpr (link.covered index incident)
  · exact closed.1
  · exact closed.2

/-- A closed link has no incoming gap among its original incident corners. -/
private theorem boundaryStart_none (link : VertexLink checked vertex order) (closed : order.closed = true) :
    (incidentCorners owner vertex).find? (fun corner => (checked.predecessor corner).isNone) = none := by
  apply Search.find?_eq_none.mpr
  intro corner member
  cases selected : (checked.predecessor corner).isNone with
  | false => rfl
  | true =>
      have gap : checked.predecessor corner = none := Option.eq_none_of_isNone selected
      have boundary := link.path_of_predecessor_none corner (mem_incident.mp member) gap
      rw [closed] at boundary
      cases boundary

/-- The successor-generated order admits a checked link whenever the original vertex admits one.

An open order is recovered exactly. A closed order starts at the chosen
original incident corner and retains the same closed chain after rotation.
-/
theorem linkOrder_valid (link : VertexLink checked vertex order) :
    VertexLink checked vertex (checked.linkOrder vertex) := by
  cases kind : order.closed with
  | false => exact (link.linkOrder_eq_of_path kind).symm ▸ link
  | true =>
      have noGap := boundaryStart_none link kind
      have length := incident_length link
      cases head : (incidentCorners owner vertex).head? with
      | none =>
          cases listEq : incidentCorners owner vertex with
          | nil =>
              have positive := link.length_pos
              rw [← length, listEq] at positive
              exact False.elim (Nat.not_lt_zero 0 positive)
          | cons first remaining =>
              rw [listEq] at head
              cases head
      | some seed =>
          have member : seed ∈ incidentCorners owner vertex := by
            cases listEq : incidentCorners owner vertex with
            | nil =>
                rw [listEq] at head
                cases head
            | cons first remaining =>
                rw [listEq] at head
                exact (Option.some.inj head) ▸ List.Mem.head remaining
          have covered := link.covered seed.code
          unfold LinkOrder.Covered at covered
          rw [Corner.ofCode_code] at covered
          obtain ⟨before, suffix, original⟩ := Membership.split_of_mem (covered (mem_incident.mp member))
          have source : Closes checked (before ++ seed :: suffix) := original ▸ closes link kind
          have cyclic := closes_rotate before seed suffix source
          have reordered : List.Perm ((seed :: suffix) ++ before) order.corners := by
            rw [original]
            have swapped := Permutation.append_swap (seed :: suffix) before []
            rwa [List.append_nil, List.append_nil] at swapped
          have chain : ((seed :: suffix) ++ before).IsChain
              (fun left right => checked.successor left = some right) := cyclic.1
          have generated : checked.linkOrder vertex = LinkOrder.cycle ((seed :: suffix) ++ before) := by
            change (match (incidentCorners owner vertex).find? _ with
              | some start => _
              | none => LinkOrder.cycle
                  (Incidence.linkOrderUsing.follow checked (incidentCorners owner vertex).length
                    (incidentCorners owner vertex).head?)) = _
            rw [noGap, length, ← Permutation.length_eq reordered, head]
            exact congrArg LinkOrder.cycle (follow_chain chain)
          exact generated.symm ▸ ofClosingChain link reordered cyclic

end Purelib.Topology.Surface.Triangulation.VertexLink
