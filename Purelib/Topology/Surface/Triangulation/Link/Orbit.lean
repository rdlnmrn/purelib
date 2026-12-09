module

import Purelib.Topology.Surface.Triangulation.Link.Endpoints
public import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Topology.Surface.Triangulation.Incidence
public import Purelib.Topology.Surface.Triangulation.Link.Preparation
public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.Fin.Bijection.Orbit
public import Purelib.Data.Fin.Check
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.GetD
import Purelib.Tactic.QuotientFreeOmega

/-!
# Checked vertex links from retained corner orbits

The same stored corner rotation is read once at its actual bounded nodes.
A true absent outgoing step cuts that original list into a boundary path;
otherwise it remains a cycle. Exhaustive incident coverage and uniqueness
of an absent step are genuine local hypotheses, separate from Euler data.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Data.Fin (Bijection Check)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

namespace Incidence

/-- The actual finite successor check on every bounded node of the same retained corner orbit. -/
abbrev OrbitSteps (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    {start : Fin (faceCount * 3)} (orbit : Bijection.Orbit (checked.rotation boundary) start) :=
  Check (fun index : Fin orbit.length => checked.successor (Corner.ofCode owner (orbit.node index)) ≠ none)

/-- Check original outgoing steps on the supplied retained orbit, keeping its actual first absent coordinate. -/
def orbitSteps (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    {start : Fin (faceCount * 3)} (orbit : Bijection.Orbit (checked.rotation boundary) start) :
    checked.OrbitSteps boundary orbit :=
  Check.check (fun index : Fin orbit.length => checked.successor (Corner.ofCode owner (orbit.node index)) ≠ none)

/-- An actual missing original successor closes into an original corner with missing predecessor. -/
private theorem predecessor_closedSuccessor_of_none (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length) (corner : Corner owner)
    (absent : checked.successor corner = none) :
    checked.predecessor (checked.closedSuccessor boundary corner) = none := by
  obtain ⟨index, located⟩ := checked.slot_boundary_of_successor_none corner absent
  have original := checked.corner_slot corner
  rewrite [located] at original
  rewrite [← original, checked.closedSuccessor_boundary]
  dsimp only [predecessor, OccurrenceIncidence.predecessor]
  rewrite [Corner.previous_next]
  exact checked.mate_of_boundary _ _ (checked.slot_corner (.boundary (boundary.backward index)))

/-- A real retained orbit step is the same original closed successor corner. -/
private theorem orbit_node_next (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    {start : Fin (faceCount * 3)} (orbit : Bijection.Orbit (checked.rotation boundary) start)
    (index : Fin orbit.length) :
    Corner.ofCode owner (orbit.node (orbit.nextIndex index)) =
      checked.closedSuccessor boundary (Corner.ofCode owner (orbit.node index)) := by
  have reached := congrArg (Corner.ofCode owner) (orbit.node_nextIndex index)
  rewrite [checked.rotation_forward, Corner.ofCode_code] at reached
  exact reached

end Incidence

namespace LinkOrder

/-- Build an original cycle or boundary path from the same retained orbit and its actual finite successor check.

A successful all-present check retains the original node order. A true
absent coordinate cuts only that same stored list after the failed step;
no replacement orbit, geometry or occurrence search is constructed.
-/
@[inline] def ofOrbit (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    {start : Fin (faceCount * 3)} (orbit : Bijection.Orbit (checked.rotation boundary) start)
    (steps : checked.OrbitSteps boundary orbit) : LinkOrder owner :=
  match steps with
  | .valid _ => cycle (orbit.nodes.map (Corner.ofCode owner))
  | .invalid cut _ => path ((orbit.nodesAfter cut).map (Corner.ofCode owner))

end LinkOrder

namespace VertexLink

/-- Injectivity of the original corner-code reader preserves distinct retained node occurrences. -/
private theorem ofCode_injective : Function.Injective (Corner.ofCode owner) := by
  intro first last equal
  have codes := congrArg Corner.code equal
  rewrite [Corner.code_ofCode, Corner.code_ofCode] at codes
  exact codes

/-- The actual final-to-initial step supplies the endpoint condition of the same original cycle. -/
private theorem cycle_endpoints (checked : Incidence gluing) (corners : List (Corner owner))
    (positive : 0 < corners.length)
    (closed : checked.successor (corners[corners.length - 1]'(by omega0)) =
      some (corners[0]'positive)) : (LinkOrder.cycle corners).Endpoints checked := by
  cases original : corners with
  | nil => rewrite [original] at positive; cases positive
  | cons first remaining =>
      have firstRead := List.getElem_of_eq (i := 0) original positive
      have lastRead := getElem_eq_getLastD corners (corners.length - 1) (by omega0) (by omega0) first
      have actualLast : corners.getLastD first = remaining.getLastD first :=
        (congrArg (fun values : List (Corner owner) => values.getLastD first) original).trans List.getLastD_cons
      have lastReading := lastRead.trans actualLast
      change checked.successor (remaining.getLastD first) = some first
      exact (congrArg checked.successor lastReading.symm).trans
        (closed.trans (congrArg some firstRead))

/-- The two actual missing steps supply the endpoint condition of the same original boundary path. -/
private theorem path_endpoints (checked : Incidence gluing) (corners : List (Corner owner))
    (positive : 0 < corners.length) (first : checked.predecessor (corners[0]'positive) = none)
    (last : checked.successor (corners[corners.length - 1]'(by omega0)) = none) :
    (LinkOrder.path corners).Endpoints checked := by
  cases original : corners with
  | nil => rewrite [original] at positive; cases positive
  | cons head remaining =>
      have firstRead := List.getElem_of_eq (i := 0) original positive
      have lastRead := getElem_eq_getLastD corners (corners.length - 1) (by omega0) (by omega0) head
      have actualLast : corners.getLastD head = remaining.getLastD head :=
        (congrArg (fun values : List (Corner owner) => values.getLastD head) original).trans List.getLastD_cons
      have lastReading := lastRead.trans actualLast
      change checked.predecessor head = none ∧ checked.successor (remaining.getLastD head) = none
      exact ⟨(congrArg checked.predecessor firstRead.symm).trans first,
        (congrArg checked.successor lastReading.symm).trans last⟩

/-- A nonmissing original successor is the same original closed rotation step. -/
private theorem successor_of_present (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length) (corner : Corner owner)
    (present : checked.successor corner ≠ none) :
    checked.successor corner = some (checked.closedSuccessor boundary corner) := by
  cases observed : checked.successor corner with
  | none => exact False.elim (present observed)
  | some next => exact congrArg some (checked.closedSuccessor_of_successor boundary observed).symm

/-- A wholly internal retained orbit gives a genuine exhaustive original closed vertex link. -/
private theorem cycle_of_orbit (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    {start : Fin (faceCount * 3)} (orbit : Bijection.Orbit (checked.rotation boundary) start)
    (vertex : Fin vertexCount)
    (atVertex : ∀ code ∈ orbit.nodes, (Corner.ofCode owner code).vertex = vertex)
    (covered : ∀ corner : Corner owner, corner.vertex = vertex → corner.code ∈ orbit.nodes)
    (present : ∀ index : Fin orbit.length, checked.successor (Corner.ofCode owner (orbit.node index)) ≠ none) :
    VertexLink checked vertex (LinkOrder.cycle (orbit.nodes.map (Corner.ofCode owner))) := by
  let corners := orbit.nodes.map (Corner.ofCode owner)
  have length : corners.length = orbit.length := (Map.length_map _ _).trans orbit.nodes_length
  have positive : 0 < corners.length := length.symm ▸ orbit.positive
  have read (index : Fin orbit.length) (bound : index.val < corners.length) :
      corners[index.val]'bound = Corner.ofCode owner (orbit.node index) :=
    Map.getElem_map _ _ index.val (orbit.nodes_length.symm ▸ index.isLt) bound
  apply VertexLink.ofChain
  · intro empty
    change corners = [] at empty
    rewrite [empty] at positive
    cases positive
  · exact Nodup.nodup_map_of_injective ofCode_injective orbit.nodes_unique
  · intro index
    have located := Map.getElem_map (Corner.ofCode owner) orbit.nodes index.val
      (by rewrite [orbit.nodes_length]; exact length ▸ index.isLt) index.isLt
    exact (congrArg Corner.vertex located).trans (atVertex _ (List.getElem_mem _))
  · intro code incident
    have retained := covered (Corner.ofCode owner code) incident
    rewrite [Corner.code_ofCode] at retained
    exact Map.mem_map_of_mem retained
  · apply Chain.of_steps corners
    intro index following
    have within : index.val < orbit.length := length ▸ index.isLt
    have nextBound : index.val + 1 < orbit.length := length ▸ following
    let current : Fin orbit.length := ⟨index.val, within⟩
    have nextIndex : orbit.nextIndex current = ⟨index.val + 1, nextBound⟩ := by
      dsimp only [Bijection.Orbit.nextIndex]
      rewrite [dite_eq_left nextBound]
      rfl
    have next := checked.orbit_node_next boundary orbit current
    rewrite [nextIndex] at next
    have actual := successor_of_present checked boundary (Corner.ofCode owner (orbit.node current)) (present current)
    rewrite [← next] at actual
    exact (congrArg checked.successor (read current index.isLt)).trans
      (actual.trans (congrArg some (read ⟨index.val + 1, nextBound⟩ following).symm))
  · apply cycle_endpoints checked corners positive
    let last : Fin orbit.length := ⟨orbit.length - 1, by have pos := orbit.positive; omega0⟩
    have nextIndex : orbit.nextIndex last = ⟨0, orbit.positive⟩ := by
      dsimp only [Bijection.Orbit.nextIndex]
      rewrite [dite_eq_right (show ¬ last.val + 1 < orbit.length by
        change ¬ orbit.length - 1 + 1 < orbit.length
        have pos := orbit.positive
        omega0)]
      rfl
    have next := checked.orbit_node_next boundary orbit last
    rewrite [nextIndex] at next
    have actual := successor_of_present checked boundary (Corner.ofCode owner (orbit.node last)) (present last)
    rewrite [← next] at actual
    have terminal : corners.length - 1 = last.val := congrArg (fun size => size - 1) length
    have lastRead : corners[corners.length - 1]'(by omega0) = Corner.ofCode owner (orbit.node last) :=
      (getElem_congr rfl terminal (by omega0)).trans (read last (length.symm ▸ last.isLt))
    exact (congrArg checked.successor lastRead).trans
      (actual.trans (congrArg some (read ⟨0, orbit.positive⟩ positive).symm))

/-- A genuine absent retained step cuts the same original orbit into an exhaustive boundary-vertex link. -/
private theorem path_of_orbit (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    {start : Fin (faceCount * 3)} (orbit : Bijection.Orbit (checked.rotation boundary) start)
    (vertex : Fin vertexCount)
    (atVertex : ∀ code ∈ orbit.nodes, (Corner.ofCode owner code).vertex = vertex)
    (covered : ∀ corner : Corner owner, corner.vertex = vertex → corner.code ∈ orbit.nodes)
    (missingUnique : ∀ first ∈ orbit.nodes, ∀ last ∈ orbit.nodes,
      checked.successor (Corner.ofCode owner first) = none →
      checked.successor (Corner.ofCode owner last) = none → first = last)
    (cut : Fin orbit.length) (absent : checked.successor (Corner.ofCode owner (orbit.node cut)) = none) :
    VertexLink checked vertex (LinkOrder.path ((orbit.nodesAfter cut).map (Corner.ofCode owner))) := by
  let nodes := orbit.nodesAfter cut
  let corners := nodes.map (Corner.ofCode owner)
  have nodesLength : nodes.length = orbit.length := orbit.nodesAfter_length cut
  have length : corners.length = orbit.length := (Map.length_map _ _).trans nodesLength
  have positive : 0 < corners.length := length.symm ▸ orbit.positive
  have nodesPositive : 0 < nodes.length := nodesLength.symm ▸ orbit.positive
  have read (index : Nat) (bound : index < corners.length) (nodeBound : index < nodes.length) :
      corners[index]'bound = Corner.ofCode owner (nodes[index]'nodeBound) :=
    Map.getElem_map _ _ index nodeBound bound
  have cutMember : orbit.node cut ∈ orbit.nodes := (orbit.mem_nodes _).mpr ⟨cut, rfl⟩
  apply VertexLink.ofChain
  · intro empty
    change corners = [] at empty
    rewrite [empty] at positive
    cases positive
  · exact Nodup.nodup_map_of_injective ofCode_injective (orbit.nodesAfter_unique cut)
  · intro index
    have nodeBound : index.val < nodes.length := by
      rewrite [nodesLength]
      exact length ▸ index.isLt
    exact (congrArg Corner.vertex (read index.val index.isLt nodeBound)).trans
      (atVertex _ ((orbit.mem_nodesAfter cut _).mp (List.getElem_mem nodeBound)))
  · intro code incident
    have retained := covered (Corner.ofCode owner code) incident
    rewrite [Corner.code_ofCode] at retained
    exact Map.mem_map_of_mem ((orbit.mem_nodesAfter cut code).mpr retained)
  · apply Chain.of_steps corners
    intro index following
    have within : index.val < orbit.length := length ▸ index.isLt
    have nextBound : index.val + 1 < orbit.length := length ▸ following
    have nodeBound : index.val < nodes.length := nodesLength.symm ▸ within
    have nextNodeBound : index.val + 1 < nodes.length := nodesLength.symm ▸ nextBound
    have present : checked.successor (Corner.ofCode owner (nodes[index.val]'nodeBound)) ≠ none := by
      intro missing
      have same := missingUnique (nodes[index.val]'nodeBound)
        ((orbit.mem_nodesAfter cut _).mp (List.getElem_mem nodeBound)) (orbit.node cut) cutMember missing absent
      have finalBound : orbit.length - 1 < nodes.length := by
        rewrite [nodesLength]
        have pos := orbit.positive
        omega0
      have sameReading : nodes[index.val]'nodeBound = nodes[orbit.length - 1]'finalBound :=
        same.trans (orbit.nodesAfter_last cut).symm
      have sameIndex := Nodup.getElem_index_injective (orbit.nodesAfter_unique cut) nodeBound finalBound sameReading
      omega0
    have reached := congrArg (Corner.ofCode owner) (orbit.nodesAfter_step cut ⟨index.val, within⟩ nextBound)
    rewrite [checked.rotation_forward, Corner.ofCode_code] at reached
    have actual := successor_of_present checked boundary (Corner.ofCode owner (nodes[index.val]'nodeBound)) present
    rewrite [← reached] at actual
    exact (congrArg checked.successor (read index.val index.isLt nodeBound)).trans
      (actual.trans (congrArg some (read (index.val + 1) following nextNodeBound).symm))
  · apply path_endpoints checked corners positive
    · have firstRead := (read 0 positive nodesPositive).trans
        (congrArg (Corner.ofCode owner) (orbit.nodesAfter_first cut))
      have next := checked.orbit_node_next boundary orbit cut
      have actual := firstRead.trans next
      exact (congrArg checked.predecessor actual).trans
        (checked.predecessor_closedSuccessor_of_none boundary _ absent)
    · have finalBound : orbit.length - 1 < nodes.length := by
        rewrite [nodesLength]
        have pos := orbit.positive
        omega0
      have cornerBound : orbit.length - 1 < corners.length := by
        rewrite [length]
        have pos := orbit.positive
        omega0
      have finalRead := (read (orbit.length - 1) cornerBound finalBound).trans
        (congrArg (Corner.ofCode owner) (orbit.nodesAfter_last cut))
      have indexEqual : corners.length - 1 = orbit.length - 1 := congrArg (fun size => size - 1) length
      have originalRead : corners[corners.length - 1]'(by omega0) =
          corners[orbit.length - 1]'cornerBound := getElem_congr rfl indexEqual (by omega0)
      exact (congrArg checked.successor (originalRead.trans finalRead)).trans absent

/-- The original retained successor check constructs a genuine exhaustive vertex cycle or boundary path.

Every retained node's actual vertex and full incident coverage are supplied
by the same original rotation geometry. Genuine uniqueness of an absent
outgoing step cuts exactly one boundary gap; the all-present branch closes
by the retained first-return law. No proposed link, turn or Euler equation
is accepted as a premise.
-/
theorem ofOrbit (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    {start : Fin (faceCount * 3)} (orbit : Bijection.Orbit (checked.rotation boundary) start)
    (steps : checked.OrbitSteps boundary orbit) (vertex : Fin vertexCount)
    (atVertex : ∀ code ∈ orbit.nodes, (Corner.ofCode owner code).vertex = vertex)
    (covered : ∀ corner : Corner owner, corner.vertex = vertex → corner.code ∈ orbit.nodes)
    (missingUnique : ∀ first ∈ orbit.nodes, ∀ last ∈ orbit.nodes,
      checked.successor (Corner.ofCode owner first) = none →
      checked.successor (Corner.ofCode owner last) = none → first = last) :
    VertexLink checked vertex (LinkOrder.ofOrbit checked boundary orbit steps) := by
  cases steps with
  | valid present => exact cycle_of_orbit checked boundary orbit vertex atVertex covered present
  | invalid cut missing =>
      have absent : checked.successor (Corner.ofCode owner (orbit.node cut)) = none := by
        cases observed : checked.successor (Corner.ofCode owner (orbit.node cut)) with
        | none => rfl
        | some next => exact False.elim (missing (fun impossible => by
            have contradiction := observed.symm.trans impossible
            cases contradiction))
      exact path_of_orbit checked boundary orbit vertex atVertex covered missingUnique cut absent

end VertexLink

end Purelib.Topology.Surface.Triangulation

end
