module

public import Purelib.Topology.Surface.Triangulation.FaceRegion.Induced
public import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Compact gluing from the exact original slots of an induced face region -/

namespace Purelib.Topology.Surface.Triangulation.RegionProposal.Selection.Induced

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Bijection)
open Purelib.Data.List
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

variable {vertices faces : Nat} {owner : Triangulation vertices faces}
  {gluing : Gluing owner} {member : Fin faces → Prop} [DecidablePred member]
  {selected : Selection owner member} {checked : Incidence gluing} (patch : Induced selected checked)

/-- A compact corner reads the same original selected face and cyclic position. -/
@[expose] public def originalCorner (corner : Corner patch.triangulation) : Corner owner :=
  ⟨selected.proposal.face corner.face, corner.position⟩

/-- Compact position labels read the exact original vertex of this same corner. -/
public theorem originalCorner_vertex (corner : Corner patch.triangulation) :
    selected.proposal.vertex corner.vertex = (patch.originalCorner corner).vertex := by
  change selected.proposal.vertex
      (SewnPrimitiveFaces.corner (patch.triangulation.faces corner.face) corner.position) = _
  rw [patch.faces_eq]
  exact selected.accepted.faceReadback corner.face corner.position

/-- The compact oriented corner edge has the exact original directed endpoints. -/
public theorem originalCorner_edge (corner : Corner patch.triangulation) :
    corner.edge.map selected.proposal.vertex = (patch.originalCorner corner).edge :=
  EdgeCancellation.edge_eq_of_endpoints (patch.originalCorner_vertex corner) (patch.originalCorner_vertex corner.next)

/-- A kept compact pair reads the same bounded original pair index at its retained position. -/
public def originalPair (index : Fin patch.triangulation.internalEdges.length) : Fin owner.internalEdges.length :=
  (checked.selectedPairs member).get ⟨index.val, patch.internal_length ▸ index.isLt⟩

/-- A compact slot keeps either its exposed original side or its original internal pair and orientation. -/
@[expose] public def originalSlot : Slot patch.triangulation → Slot owner
  | .boundary index => patch.boundarySlot index
  | .interior index side => .interior (patch.originalPair index) side

/-- The retained compact forward pair reads the same original directed edge. -/
private theorem forward_edge (index : Fin patch.triangulation.internalEdges.length) :
    (patch.triangulation.internalEdges.get index).map selected.proposal.vertex =
      (Slot.interior (patch.originalPair index) false : Slot owner).edge := by
  let pairs := checked.selectedPairs member
  let forward := fun pair => (Slot.interior pair false : Slot owner).edge
  let relabel := OrientedEdge.map selected.proposal.vertex
  have originalIndex : index.val < pairs.length := patch.internal_length ▸ index.isLt
  have first : index.val < (patch.triangulation.internalEdges.map relabel).length := by
    rw [Map.length_map]
    exact index.isLt
  have last : index.val < (pairs.map forward).length := by
    rw [Map.length_map]
    exact originalIndex
  exact (Map.getElem_map relabel _ index.val index.isLt first).symm.trans
    ((getElem_congr patch.pairs_eq rfl first).trans (Map.getElem_map forward _ _ originalIndex last))

/-- Each compact slot reads its actual original oriented edge under the checked vertex relabeling. -/
public theorem originalSlot_edge (slot : Slot patch.triangulation) :
    slot.edge.map selected.proposal.vertex = (patch.originalSlot slot).edge := by
  cases slot with
  | boundary index => exact patch.boundarySlot_edge index
  | interior index side =>
    cases side
    · exact patch.forward_edge index
    · exact congrArg OrientedEdge.reverse (patch.forward_edge index)

/-- Mapping a finite list of fibers keeps its exact ordered source fibers. -/
private theorem map_words {Item First Last : Type} (fiber : Item → List First) (read : First → Last) :
    ∀ items : List Item, (items.flatMap fiber).map read = items.flatMap (fun item => (fiber item).map read)
  | [] => rfl
  | head :: tail => by
    rw [Flatten.flatMap_cons, Map.map_append, Flatten.flatMap_cons, map_words fiber read tail]

/-- The exact original perimeter and kept pair slots, in compact slot-code order. -/
private def slotWord (checked : Incidence gluing) (member : Fin faces → Prop) [DecidablePred member] :
    List (Slot owner) := checked.selectedBoundary member ++ checked.selectedPairSlots member

/-- The original slot bank has the exact compact boundary order. -/
private theorem boundary_word : (Slot.boundaryOccurrences patch.triangulation).map patch.originalSlot =
    checked.selectedBoundary member := by
  let boundary := checked.selectedBoundary member
  unfold Slot.boundaryOccurrences
  rw [OfFn.Basic.map_ofFn]
  have read : List.ofFn (fun index : Fin patch.triangulation.boundary.length => patch.boundarySlot index) =
      List.ofFn (fun index : Fin patch.triangulation.boundary.length =>
        boundary.get (Fin.cast patch.boundary_length index)) :=
    OfFn.Basic.ofFn_congr patch.boundarySlot_get
  exact read.trans ((OfFn.Basic.ofFn_cast patch.boundary_length boundary.get).trans (OfFn.Basic.ofFn_getElem boundary))

/-- The two exact orientations of every kept pair use the same original slot-code block. -/
private theorem pairs_word : ((Slot.internalPairs patch.triangulation).flatMap (fun pair => [pair.1, pair.2])).map
    patch.originalSlot = checked.selectedPairSlots member := by
  let pairs := checked.selectedPairs member
  have read : List.ofFn patch.originalPair = pairs :=
    (OfFn.Basic.ofFn_cast patch.internal_length pairs.get).trans (OfFn.Basic.ofFn_getElem pairs)
  unfold Slot.internalPairs
  rw [map_words]
  let row (index : Fin patch.triangulation.internalEdges.length) :
      Slot patch.triangulation × Slot patch.triangulation := (.interior index false, .interior index true)
  have rows : List.ofFn row = (List.ofFn (fun index => index)).map row :=
    (OfFn.Basic.map_ofFn (function := fun index => index) (transform := row)).symm
  rw [rows, Flatten.flatMap_map]
  change (List.ofFn (fun index : Fin patch.triangulation.internalEdges.length => index)).flatMap
      (fun index => ([.interior (patch.originalPair index) false, .interior (patch.originalPair index) true] :
        List (Slot owner))) =
    pairs.flatMap (fun pair => ([.interior pair false, .interior pair true] : List (Slot owner)))
  calc
    _ = ((List.ofFn (fun index : Fin patch.triangulation.internalEdges.length => index)).map
         patch.originalPair).flatMap (fun pair => ([.interior pair false, .interior pair true] : List (Slot owner))) :=
      (Flatten.flatMap_map _ patch.originalPair _).symm
    _ = _ := by
      rw [OfFn.Basic.map_ofFn]
      exact congrArg (fun indices => indices.flatMap (fun pair =>
        ([.interior pair false, .interior pair true] : List (Slot owner)))) read

/-- Enumerating compact slot codes reads the retained original perimeter and paired word exactly. -/
private theorem slotWord_eq : (slotWord checked member) =
    List.ofFn (fun code => patch.originalSlot (Slot.ofCode patch.triangulation code)) := by
  calc
    _ = (List.ofFn (Slot.ofCode patch.triangulation)).map patch.originalSlot := by
      rw [Slot.occurrences_eq, Map.map_append, patch.boundary_word, patch.pairs_word]
      rfl
    _ = _ := OfFn.Basic.map_ofFn (function := Slot.ofCode patch.triangulation)
      (transform := patch.originalSlot)

/-- The original slot word read from compact faces in their face-code order. -/
private def faceWord : List (Slot owner) :=
  List.ofFn (fun code => checked.slot (patch.originalCorner (Corner.ofCode patch.triangulation code)))

/-- Each compact face occurrence has an exact and distinct selected original slot. -/
private theorem faceWord_perm : List.Perm patch.faceWord (slotWord checked member) := by
  have unique : patch.faceWord.Nodup := by
    apply OfFn.Nodup.nodup_ofFn_of_injective
    intro first last same
    have inherited := (checked.corner_slot _).symm.trans ((congrArg checked.corner same).trans (checked.corner_slot _))
    have faces := selected.accepted.facesUnique (congrArg Corner.face inherited)
    have positions := congrArg (fun corner : Corner owner => corner.position) inherited
    have corners : Corner.ofCode patch.triangulation first = Corner.ofCode patch.triangulation last :=
      Corner.ext faces positions
    exact (Corner.code_ofCode patch.triangulation first).symm.trans
      ((congrArg Corner.code corners).trans (Corner.code_ofCode patch.triangulation last))
  apply List.Perm.trans ?_ (checked.selected_occurrence_permutation member)
  apply Permutation.of_nodup_mem_iff unique (checked.selectedSlots_unique member)
  intro slot
  constructor
  · intro done
    obtain ⟨code, read⟩ := OfFn.Basic.mem_ofFn.mp done
    apply (checked.mem_selectedSlots member slot).mpr
    have inherits := (congrArg checked.corner read).symm.trans (checked.corner_slot _)
    rw [inherits]
    exact selected.accepted.inside (Corner.ofCode patch.triangulation code).face
  · intro present
    have inside := (checked.mem_selectedSlots member slot).mp present
    obtain ⟨face, original⟩ := selected.accepted.covers (checked.corner slot).face inside
    let compact : Corner patch.triangulation := ⟨face, (checked.corner slot).position⟩
    have source : patch.originalCorner compact = checked.corner slot := Corner.ext original rfl
    apply OfFn.Basic.mem_ofFn.mpr
    refine ⟨compact.code, ?_⟩
    rw [Corner.ofCode_code, source, checked.slot_corner]

/-- The two slot words retain an executable bounded bijection that preserves the original slot key. -/
private def maps :
    { result : Bijection (selected.faceCount * 3) (slotCount patch.triangulation) //
      ∀ code, patch.originalSlot (Slot.ofCode patch.triangulation (result.forward code)) =
        checked.slot (patch.originalCorner (Corner.ofCode patch.triangulation code)) } := by
  let left := patch.faceWord
  let right := (slotWord checked member)
  let perm := patch.faceWord_perm
  have leftLength : left.length = selected.faceCount * 3 := OfFn.Basic.length_ofFn
  have rightLength : right.length = slotCount patch.triangulation :=
    (congrArg List.length patch.slotWord_eq).trans OfFn.Basic.length_ofFn
  let pair := Permutation.bijection left right perm
  let named := (Bijection.cast rightLength).comp (pair.comp (Bijection.cast leftLength.symm))
  refine ⟨named, fun code => ?_⟩
  let original := Fin.cast leftLength.symm code
  let destination := pair.forward original
  have reads : right.get destination = left.get original := Permutation.bijection_value left right perm original
  have decoded : named.forward code = Fin.cast rightLength destination := by
    unfold named
    rw [Bijection.comp_forward, Bijection.comp_forward, Bijection.cast_forward, Bijection.cast_forward]
  have outgoing := OfFn.Basic.getElem_ofFn
    (fun code => checked.slot (patch.originalCorner (Corner.ofCode patch.triangulation code))) code original.isLt
  have bound : destination.val <
      (List.ofFn (fun code => patch.originalSlot (Slot.ofCode patch.triangulation code))).length := by
    rw [OfFn.Basic.length_ofFn]
    exact (Fin.cast rightLength destination).isLt
  have viaWord : right[destination.val]'destination.isLt =
      (List.ofFn (fun code => patch.originalSlot (Slot.ofCode patch.triangulation code)))[destination.val]'bound :=
    getElem_congr patch.slotWord_eq (Eq.refl destination.val) destination.isLt
  have incoming := OfFn.Basic.getElem_ofFn
    (fun code => patch.originalSlot (Slot.ofCode patch.triangulation code))
    (Fin.cast rightLength destination) bound
  rw [decoded]
  exact incoming.symm.trans (viaWord.symm.trans (reads.trans outgoing))

/-- The original face labels make every compact triangle read three distinct vertices. -/
private theorem distinct : Corner.DistinctFaces patch.triangulation := by
  intro face
  let c : Fin 3 → Corner patch.triangulation := fun position => ⟨face, position⟩
  have read := fun position => patch.originalCorner_vertex (c position)
  have original := checked.distinctFaces (selected.proposal.face face)
  refine ⟨fun same => original.1 ((read 0).symm.trans ((congrArg selected.proposal.vertex same).trans (read 1))),
    fun same => original.2.1 ((read 1).symm.trans ((congrArg selected.proposal.vertex same).trans (read 2))),
    fun same => original.2.2 ((read 2).symm.trans ((congrArg selected.proposal.vertex same).trans (read 0)))⟩

set_option genInjectivity false in
/-- The actual compact gluing retains its original selected corner and slot identities. -/
public structure OccurrenceGluing where
  /-- The two bounded local occurrence tables on the same exact induced triangulation. -/
  gluing : Gluing patch.triangulation
  /-- Both inverse tables preserve the actual compact oriented endpoints. -/
  incidence : Incidence gluing
  /-- Every local face-side match reads the same original selected slot. -/
  slot_readback : ∀ corner, patch.originalSlot (incidence.slot corner) = checked.slot (patch.originalCorner corner)

/-- Construct checked compact incidence by pairing the two words of original slot identities. -/
public def occurrenceGluing : OccurrenceGluing patch := by
  let maps := patch.maps
  let glue := Gluing.ofMaps maps.val.forward maps.val.backward
  have forward (code : Fin (selected.faceCount * 3)) : glue.slots code = maps.val.forward code :=
    Gluing.ofMaps_slots _ _ code
  have backward (code : Fin (slotCount patch.triangulation)) : glue.corners code = maps.val.backward code :=
    Gluing.ofMaps_corners _ _ code
  have incidence : Incidence glue := Incidence.ofConditions patch.distinct (by
    intro code
    unfold Gluing.CornerInverse
    rw [forward, backward]
    exact maps.val.backward_forward code) (by
    intro code
    unfold Gluing.SlotInverse
    rw [backward, forward]
    exact maps.val.forward_backward code) (by
    intro code
    unfold Gluing.CorrectEndpoints
    rw [forward]
    let corner := Corner.ofCode patch.triangulation code
    let slot := Slot.ofCode patch.triangulation (maps.val.forward code)
    have projected : slot.edge.map selected.proposal.vertex = corner.edge.map selected.proposal.vertex :=
      (patch.originalSlot_edge slot).trans ((congrArg Slot.edge (maps.property code)).trans
        ((checked.slot_edge (patch.originalCorner corner)).trans (patch.originalCorner_edge corner).symm))
    exact ⟨selected.accepted.verticesUnique (congrArg OrientedEdge.start projected.symm),
      selected.accepted.verticesUnique (congrArg OrientedEdge.finish projected.symm)⟩)
  refine ⟨glue, incidence, fun corner => ?_⟩
  change patch.originalSlot (Slot.ofCode patch.triangulation (glue.slots corner.code)) = _
  rw [forward]
  exact (maps.property corner.code).trans
    (congrArg (fun source => checked.slot (patch.originalCorner source)) corner.ofCode_code)

namespace OccurrenceGluing

variable {patch} (receipt : OccurrenceGluing patch)

/-- The original of a recovered compact corner is the actual original corner of that same source slot. -/
public theorem corner_readback (slot : Slot patch.triangulation) :
    patch.originalCorner (receipt.incidence.corner slot) = checked.corner (patch.originalSlot slot) := by
  let corner := receipt.incidence.corner slot
  have same := receipt.slot_readback corner
  rw [receipt.incidence.slot_corner slot] at same
  exact (checked.corner_slot _).symm.trans (congrArg checked.corner same.symm)

/-- Check all actual compact vertex links, retaining the original typed topology result. -/
public def prepare :
    (orders : VectorData (LinkOrder patch.triangulation) selected.vertexCount) ×
      Manifold.Preparation receipt.gluing orders :=
  (Manifold.prepareFromIncidenceUsingCorners receipt.incidence).val

end OccurrenceGluing
end Purelib.Topology.Surface.Triangulation.RegionProposal.Selection.Induced
