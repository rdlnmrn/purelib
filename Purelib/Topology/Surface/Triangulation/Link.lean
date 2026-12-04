module

public import Purelib.Topology.Surface.Triangulation.Occurrence
public import Purelib.Data.Fin.Bijection.Orbit
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Topology.Polygon.Stokes

/-!
# Actual corner steps in original vertex links

The checked gluing maps each original corner's outgoing edge to its retained
original cell slot. Crossing an internal cell uses its opposite slot and the
same backward table. Boundary slots have no mate. Successor and predecessor
steps follow those actual face corners and preserve the same original vertex.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Incidence

open Purelib.Topology.Polygon
open OccurrenceIncidence (Source)
open Purelib.Data.Fin (Bijection)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- Cross the original outgoing edge to its opposite internal-cell corner; a boundary cell has no mate. -/
abbrev mate (checked : Incidence gluing) (original : Corner owner) : Option (Corner owner) :=
  checked.toOccurrenceIncidence.mate original

/-- An original boundary slot explains the absence of an opposite incident face occurrence. -/
theorem mate_of_boundary (checked : Incidence gluing) (original : Corner owner) (index : Fin owner.boundary.length)
    (boundary : checked.slot original = .boundary index) : checked.mate original = none :=
  checked.toOccurrenceIncidence.mate_of_boundary original index boundary

/-- An original internal slot crosses to the opposite occurrence of that same retained cell. -/
theorem mate_of_internal (checked : Incidence gluing) (original : Corner owner)
    (index : Fin owner.internalEdges.length) (reversed : Bool)
    (internal : checked.slot original = .interior index reversed) :
    checked.mate original = some (checked.corner (.interior index (!reversed))) :=
  checked.toOccurrenceIncidence.mate_of_internal original index reversed internal

/-- The corner of an original internal slot is paired with the corner of its retained opposite slot. -/
theorem mate_internal_corner (checked : Incidence gluing) (index : Fin owner.internalEdges.length) (reversed : Bool) :
    checked.mate (checked.corner (.interior index reversed)) = some (checked.corner (.interior index (!reversed))) :=
  checked.toOccurrenceIncidence.mate_internal_corner index reversed

/-- Crossing an internal cell reverses the actual original oriented edge. -/
theorem mate_edge (checked : Incidence gluing) (original paired : Corner owner)
    (matched : checked.mate original = some paired) : paired.edge = original.edge.reverse :=
  checked.toOccurrenceIncidence.mate_edge original paired matched

/-- The internal-cell mate returns the original corner when crossed back through the same cell. -/
theorem mate_twice (checked : Incidence gluing) (original paired : Corner owner)
    (matched : checked.mate original = some paired) : checked.mate paired = some original :=
  checked.toOccurrenceIncidence.mate_twice original paired matched

/-- Distinct original face vertices prevent an internal occurrence from being its own mate. -/
theorem mate_ne (checked : Incidence gluing) (original paired : Corner owner)
    (matched : checked.mate original = some paired) : paired ≠ original := by
  intro same
  cases same
  have reversed := checked.mate_edge original original matched
  have endpoints := congrArg Stokes.OrientedEdge.start reversed
  exact Corner.edge_nonloop checked.distinctFaces original endpoints

/-- The next vertex of the opposite oriented occurrence is the original corner's retained vertex. -/
theorem mate_next_vertex (checked : Incidence gluing) (original paired : Corner owner)
    (matched : checked.mate original = some paired) : paired.next.vertex = original.vertex :=
  checked.toOccurrenceIncidence.mate_next_vertex original paired matched

/-- Cross the outgoing edge and advance in its actual opposite face, keeping the same original vertex. -/
abbrev successor (checked : Incidence gluing) (original : Corner owner) : Option (Corner owner) :=
  checked.toOccurrenceIncidence.successor original

variable {certificate : Prop} [OccurrenceIncidence.Source gluing certificate]

set_option genInjectivity false in
/-- One original occurrence successor retains its bounded cell, orientation and cached endpoints. -/
structure Crossing (checked : certificate) (source target : Corner owner) where
  /-- The original internal cell position. -/
  cell : Fin owner.internalEdges.length
  /-- The original source orientation in that cell. -/
  reversed : Bool
  /-- The original source is read from that same cached slot. -/
  source_eq : (Source.occurrence (gluing := gluing) checked).corner
    (.interior cell reversed) = source
  /-- The target follows the cached opposite occurrence. -/
  target_eq : ((Source.occurrence (gluing := gluing) checked).corner
    (.interior cell (!reversed))).next = target

constructive_injectivity Crossing

namespace Crossing

/-- A crossing's cell and orientation are exactly its original source slot. -/
theorem slot_eq {checked : certificate} {source target : Corner owner}
    (crossing : Crossing checked source target) :
    (Source.occurrence (gluing := gluing) checked).slot source = .interior crossing.cell crossing.reversed :=
  (congrArg (Source.occurrence (gluing := gluing) checked).slot crossing.source_eq).symm.trans
    ((Source.occurrence (gluing := gluing) checked).slot_corner _)

/-- Read the retained original cell of an actual successor from its source slot. -/
@[expose] def ofSuccessor (checked : certificate) {source target : Corner owner}
    (stepped : (Source.occurrence (gluing := gluing) checked).successor source = some target) :
    Crossing checked source target :=
  match located : (Source.occurrence (gluing := gluing) checked).slot source with
  | .boundary _ => False.elim (by
      have absent : (Source.occurrence (gluing := gluing) checked).successor source = none := by
        unfold OccurrenceIncidence.successor OccurrenceIncidence.mate
        rewrite [located]
        rfl
      cases absent.symm.trans stepped)
  | .interior cell reversed =>
      { cell := cell
        reversed := reversed
        source_eq := (congrArg (Source.occurrence (gluing := gluing) checked).corner located).symm.trans
          ((Source.occurrence (gluing := gluing) checked).corner_slot source)
        target_eq := by
          have reached := stepped
          unfold OccurrenceIncidence.successor OccurrenceIncidence.mate at reached
          rewrite [located] at reached
          exact congrArg (fun value : Option (Corner owner) => value.getD target) reached }

end Crossing

/-- Cross the incoming edge from the original previous corner to its actual opposite occurrence. -/
abbrev predecessor (checked : Incidence gluing) (original : Corner owner) : Option (Corner owner) :=
  checked.toOccurrenceIncidence.predecessor original

/-- Every actual successor link step keeps the same original retained surface vertex. -/
theorem successor_vertex (checked : Incidence gluing) (original next : Corner owner)
    (stepped : checked.successor original = some next) : next.vertex = original.vertex :=
  checked.toOccurrenceIncidence.successor_vertex original next stepped

/-- Every actual predecessor link step keeps the same original retained surface vertex. -/
theorem predecessor_vertex (checked : Incidence gluing) (original previous : Corner owner)
    (stepped : checked.predecessor original = some previous) : previous.vertex = original.vertex :=
  checked.toOccurrenceIncidence.predecessor_vertex original previous stepped

/-- A successor step is reversed by the actual incoming-edge predecessor step. -/
theorem predecessor_successor (checked : Incidence gluing) (original next : Corner owner)
    (stepped : checked.successor original = some next) : checked.predecessor next = some original :=
  checked.toOccurrenceIncidence.predecessor_successor original next stepped

/-- A predecessor step is reversed by the actual outgoing-edge successor step. -/
theorem successor_predecessor (checked : Incidence gluing) (original previous : Corner owner)
    (stepped : checked.predecessor original = some previous) : checked.successor previous = some original :=
  checked.toOccurrenceIncidence.successor_predecessor original previous stepped

/-- An absent original outgoing link step is explained by its actual retained boundary slot. -/
theorem slot_boundary_of_successor_none (checked : Incidence gluing) (original : Corner owner)
    (absent : checked.successor original = none) : ∃ index, checked.slot original = Slot.boundary index := by
  cases located : checked.slot original with
  | boundary index => exact ⟨index, rfl⟩
  | interior index reversed =>
      change (checked.mate original).map Corner.next = none at absent
      rewrite [checked.mate_of_internal original index reversed located] at absent
      cases absent

/-- An absent original incoming link step is explained by its previous corner's actual boundary slot. -/
theorem slot_boundary_of_predecessor_none (checked : Incidence gluing) (original : Corner owner)
    (absent : checked.predecessor original = none) :
    ∃ index, checked.slot original.previous = Slot.boundary index := by
  cases located : checked.slot original.previous with
  | boundary index => exact ⟨index, rfl⟩
  | interior index reversed =>
      change checked.mate original.previous = none at absent
      rewrite [checked.mate_of_internal original.previous index reversed located] at absent
      cases absent

/-- Close an actual missing outgoing link step using the supplied original boundary predecessor.

Internal steps return the original successor result directly. A genuine
boundary slot uses the same supplied boundary permutation and original
corner table. The next corner follows that retained preceding boundary
edge; no endpoint search or second incidence owner is constructed.
-/
def closedSuccessor (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (original : Corner owner) : Corner owner :=
  match observed : checked.successor original with
  | some following => following
  | none =>
      match located : checked.slot original with
      | .boundary index => (checked.corner (.boundary (boundary.backward index))).next
      | .interior index reversed => False.elim (by
          change (checked.mate original).map Corner.next = none at observed
          rewrite [checked.mate_of_internal original index reversed located] at observed
          cases observed)

/-- Close an actual missing incoming link step using the supplied original boundary successor.

Internal steps return the original predecessor result. A genuine previous
boundary edge uses the supplied permutation's forward map and the same
original corner table, retaining the exact boundary occurrence index.
-/
def closedPredecessor (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (original : Corner owner) : Corner owner :=
  match observed : checked.predecessor original with
  | some preceding => preceding
  | none =>
      match located : checked.slot original.previous with
      | .boundary index => checked.corner (.boundary (boundary.forward index))
      | .interior index reversed => False.elim (by
          change checked.mate original.previous = none at observed
          rewrite [checked.mate_of_internal original.previous index reversed located] at observed
          cases observed)

/-- Closing preserves each already present original successor result. -/
theorem closedSuccessor_of_successor (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    {original following : Corner owner} (stepped : checked.successor original = some following) :
    checked.closedSuccessor boundary original = following := by
  dsimp only [closedSuccessor]
  split
  · rename_i reached observed
    exact Option.some.inj (observed.symm.trans stepped)
  · rename_i absent
    have impossible := absent.symm.trans stepped
    cases impossible

/-- Closing preserves each already present original predecessor result. -/
theorem closedPredecessor_of_predecessor (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    {original preceding : Corner owner} (stepped : checked.predecessor original = some preceding) :
    checked.closedPredecessor boundary original = preceding := by
  dsimp only [closedPredecessor]
  split
  · rename_i reached observed
    exact Option.some.inj (observed.symm.trans stepped)
  · rename_i absent
    have impossible := absent.symm.trans stepped
    cases impossible

/-- An original boundary corner closes through its same supplied preceding boundary edge. -/
theorem closedSuccessor_boundary (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (index : Fin owner.boundary.length) :
    checked.closedSuccessor boundary (checked.corner (.boundary index)) =
      (checked.corner (.boundary (boundary.backward index))).next := by
  have absent : checked.successor (checked.corner (.boundary index)) = none := by
    dsimp only [successor, OccurrenceIncidence.successor]
    rewrite [checked.toOccurrenceIncidence.mate_of_boundary _ index (checked.slot_corner (.boundary index))]
    rfl
  dsimp only [closedSuccessor]
  split
  · rename_i reached observed
    have impossible := absent.symm.trans observed
    cases impossible
  · split
    · rename_i selected located
      have same := Slot.boundary.inj (located.symm.trans (checked.slot_corner (.boundary index)))
      exact congrArg (fun chosen => (checked.corner (.boundary (boundary.backward chosen))).next) same
    · rename_i selected reversed located
      have impossible := located.symm.trans (checked.slot_corner (.boundary index))
      nomatch impossible

/-- The next corner of an original boundary edge closes backwards through the supplied following edge. -/
theorem closedPredecessor_boundary_next (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (index : Fin owner.boundary.length) :
    checked.closedPredecessor boundary (checked.corner (.boundary index)).next =
      checked.corner (.boundary (boundary.forward index)) := by
  have previous : (checked.corner (.boundary index)).next.previous = checked.corner (.boundary index) :=
    Corner.previous_next _
  have absent : checked.predecessor (checked.corner (.boundary index)).next = none := by
    dsimp only [predecessor, OccurrenceIncidence.predecessor]
    rewrite [previous]
    exact checked.mate_of_boundary _ index (checked.slot_corner (.boundary index))
  dsimp only [closedPredecessor]
  split
  · rename_i reached observed
    have impossible := absent.symm.trans observed
    cases impossible
  · split
    · rename_i selected located
      have selectedSlot := congrArg checked.slot previous
      have same := Slot.boundary.inj (located.symm.trans
        (selectedSlot.trans (checked.slot_corner (.boundary index))))
      exact congrArg (fun chosen => checked.corner (.boundary (boundary.forward chosen))) same
    · rename_i selected reversed located
      have selectedSlot := congrArg checked.slot previous
      have impossible := located.symm.trans (selectedSlot.trans (checked.slot_corner (.boundary index)))
      nomatch impossible

/-- The closed original predecessor undoes the closed successor on every retained corner. -/
theorem closedPredecessor_closedSuccessor (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (original : Corner owner) :
    checked.closedPredecessor boundary (checked.closedSuccessor boundary original) = original := by
  cases observed : checked.successor original with
  | some following =>
      rewrite [checked.closedSuccessor_of_successor boundary observed]
      exact checked.closedPredecessor_of_predecessor boundary
        (checked.predecessor_successor original following observed)
  | none =>
      obtain ⟨index, located⟩ := checked.slot_boundary_of_successor_none original observed
      have same := (congrArg checked.corner located).symm.trans (checked.corner_slot original)
      rewrite [← same, checked.closedSuccessor_boundary, checked.closedPredecessor_boundary_next,
        boundary.forward_backward]
      rfl

/-- The closed original successor undoes the closed predecessor on every retained corner. -/
theorem closedSuccessor_closedPredecessor (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (original : Corner owner) :
    checked.closedSuccessor boundary (checked.closedPredecessor boundary original) = original := by
  cases observed : checked.predecessor original with
  | some preceding =>
      rewrite [checked.closedPredecessor_of_predecessor boundary observed]
      exact checked.closedSuccessor_of_successor boundary (checked.successor_predecessor original preceding observed)
  | none =>
      obtain ⟨index, located⟩ := checked.slot_boundary_of_predecessor_none original observed
      have previous := (congrArg checked.corner located).symm.trans (checked.corner_slot original.previous)
      have same := (congrArg Corner.next previous).trans (Corner.next_previous original)
      rewrite [← same, checked.closedPredecessor_boundary_next, checked.closedSuccessor_boundary,
        boundary.backward_forward]
      rfl

/-- Retain the actual boundary-closed original corner rotation as an executable finite bijection.

Both maps reuse the existing original successor and predecessor branches.
The supplied original boundary permutation closes their genuine missing
steps. Corner code readbacks transport the two proved inverse laws to
the same original bounded face-corner carrier.
-/
def rotation (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length) :
    Bijection (faceCount * 3) (faceCount * 3) where
  forward := fun index => (checked.closedSuccessor boundary (Corner.ofCode owner index)).code
  backward := fun index => (checked.closedPredecessor boundary (Corner.ofCode owner index)).code
  backward_forward := by
    intro index
    rewrite [Corner.ofCode_code, checked.closedPredecessor_closedSuccessor, Corner.code_ofCode]
    rfl
  forward_backward := by
    intro index
    rewrite [Corner.ofCode_code, checked.closedSuccessor_closedPredecessor, Corner.code_ofCode]
    rfl

/-- The retained rotation's forward map reads the same original closed successor corner code. -/
theorem rotation_forward (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (index : Fin (faceCount * 3)) :
    (checked.rotation boundary).forward index =
      (checked.closedSuccessor boundary (Corner.ofCode owner index)).code := by rfl

/-- The retained rotation's inverse map reads the same original closed predecessor corner code. -/
theorem rotation_backward (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (index : Fin (faceCount * 3)) :
    (checked.rotation boundary).backward index =
      (checked.closedPredecessor boundary (Corner.ofCode owner index)).code := by rfl

/-- Genuine original boundary endpoint meetings make the closed successor preserve the actual vertex.

The internal branch is the original incidence successor. At a missing
step, the supplied boundary permutation's actual finish/start equation
identifies the same retained preceding boundary edge and vertex.
-/
theorem closedSuccessor_vertex (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (meeting : ∀ index : Fin owner.boundary.length,
      (owner.boundary[(boundary.forward index).val]'(boundary.forward index).isLt).start =
        (owner.boundary[index.val]'index.isLt).finish)
    (original : Corner owner) : (checked.closedSuccessor boundary original).vertex = original.vertex := by
  cases observed : checked.successor original with
  | some following =>
      exact (congrArg Corner.vertex (checked.closedSuccessor_of_successor boundary observed)).trans
        (checked.successor_vertex original following observed)
  | none =>
      obtain ⟨index, located⟩ := checked.slot_boundary_of_successor_none original observed
      have same := (congrArg checked.corner located).symm.trans (checked.corner_slot original)
      rewrite [← same, checked.closedSuccessor_boundary]
      have first := congrArg Stokes.OrientedEdge.start (checked.corner_edge (.boundary index))
      have last := congrArg Stokes.OrientedEdge.finish
        (checked.corner_edge (.boundary (boundary.backward index)))
      have joined := meeting (boundary.backward index)
      rewrite [boundary.forward_backward] at joined
      exact last.trans (joined.symm.trans first.symm)

/-- The inverse closed step preserves the same actual vertex under the genuine original boundary meetings. -/
theorem closedPredecessor_vertex (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (meeting : ∀ index : Fin owner.boundary.length,
      (owner.boundary[(boundary.forward index).val]'(boundary.forward index).isLt).start =
        (owner.boundary[index.val]'index.isLt).finish)
    (original : Corner owner) : (checked.closedPredecessor boundary original).vertex = original.vertex := by
  have same := checked.closedSuccessor_vertex boundary meeting (checked.closedPredecessor boundary original)
  rewrite [checked.closedSuccessor_closedPredecessor] at same
  exact same.symm

/-- The retained bounded corner rotation preserves its original vertex under actual boundary endpoint meetings. -/
theorem rotation_vertex (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (meeting : ∀ index : Fin owner.boundary.length,
      (owner.boundary[(boundary.forward index).val]'(boundary.forward index).isLt).start =
        (owner.boundary[index.val]'index.isLt).finish)
    (index : Fin (faceCount * 3)) :
    (Corner.ofCode owner ((checked.rotation boundary).forward index)).vertex = (Corner.ofCode owner index).vertex := by
  rewrite [checked.rotation_forward, Corner.ofCode_code]
  exact checked.closedSuccessor_vertex boundary meeting (Corner.ofCode owner index)

/-- Every actual finite iterate of the retained closed corner rotation preserves its original mesh vertex. -/
theorem rotation_iterate_vertex (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (meeting : ∀ index : Fin owner.boundary.length,
      (owner.boundary[(boundary.forward index).val]'(boundary.forward index).isLt).start =
        (owner.boundary[index.val]'index.isLt).finish)
    (steps : Nat) (index : Fin (faceCount * 3)) :
    (Corner.ofCode owner (Bijection.iterateForward (checked.rotation boundary) steps index)).vertex =
      (Corner.ofCode owner index).vertex := by
  induction steps with
  | zero => rfl
  | succ steps retained =>
      exact (checked.rotation_vertex boundary meeting
        (Bijection.iterateForward (checked.rotation boundary) steps index)).trans retained

/-- Every actual node of a supplied retained corner-rotation orbit has its original start vertex. -/
theorem rotation_orbit_vertex (checked : Incidence gluing)
    (boundary : Bijection owner.boundary.length owner.boundary.length)
    (meeting : ∀ index : Fin owner.boundary.length,
      (owner.boundary[(boundary.forward index).val]'(boundary.forward index).isLt).start =
        (owner.boundary[index.val]'index.isLt).finish)
    {start : Fin (faceCount * 3)} (orbit : Bijection.Orbit (checked.rotation boundary) start)
    (entry : Fin (faceCount * 3)) (member : entry ∈ orbit.nodes) :
    (Corner.ofCode owner entry).vertex = (Corner.ofCode owner start).vertex := by
  obtain ⟨index, located⟩ := (orbit.mem_nodes entry).mp member
  have actual := (congrArg (fun code => (Corner.ofCode owner code).vertex) located).symm
  exact actual.trans ((congrArg (fun code => (Corner.ofCode owner code).vertex) (orbit.node_eq index)).trans
    (checked.rotation_iterate_vertex boundary meeting index.val start))

end Purelib.Topology.Surface.Triangulation.Incidence
