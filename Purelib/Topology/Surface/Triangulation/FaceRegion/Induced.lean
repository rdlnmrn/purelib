module

public import Purelib.Topology.Surface.Triangulation.FaceRegion.Incidence
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Selection
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
public import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # The compact incidence induced by an original face selection -/

namespace Purelib.Topology.Surface.Triangulation.RegionProposal.Selection

open Purelib.Data.List
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

variable {vertices faces : Nat} {owner : Triangulation vertices faces}
  {gluing : Gluing owner} {member : Fin faces → Prop} (saved : Selection owner member)

/-- Recover the compact face of an actual selected original face. -/
private def locateFace (face : Fin faces) (selected : member face) :
    {index : Fin saved.faceCount // saved.proposal.face index = face} := by
  let names := List.ofFn saved.proposal.face
  have present : face ∈ names := OfFn.Basic.mem_ofFn.mpr (saved.accepted.covers face selected)
  let found := Membership.indexOf face names present
  have length : names.length = saved.faceCount := OfFn.Basic.length_ofFn
  have valid : found.val < saved.faceCount := length ▸ found.isLt
  let index : Fin saved.faceCount := ⟨found.val, valid⟩
  exact ⟨index, (OfFn.Basic.getElem_ofFn saved.proposal.face index found.isLt).symm.trans
    (Membership.indexOf_getElem face names present)⟩

/-- The compact corner keeps the original face name and its same cyclic slot. -/
private def original (corner : Corner saved.accepted.triangulation) : Corner owner :=
  ⟨saved.proposal.face corner.face, corner.position⟩

/-- Recover an actual selected original corner at its same compact position. -/
private def compact (corner : Corner owner) (selected : member corner.face) :
    Corner saved.accepted.triangulation :=
  ⟨(saved.locateFace corner.face selected).val, corner.position⟩

/-- The compact reading returns the chosen original corner occurrence. -/
private theorem original_compact (corner : Corner owner) (selected : member corner.face) :
    saved.original (saved.compact corner selected) = corner :=
  Corner.ext (saved.locateFace corner.face selected).property rfl

/-- Equal original corner occurrences have the same compact face and cyclic slot. -/
private theorem original_injective : Function.Injective saved.original := by
  intro first last same
  exact Corner.ext (saved.accepted.facesUnique (congrArg Corner.face same))
    (congrArg (fun corner : Corner owner => corner.position) same)

/-- Relabeling a compact oriented edge returns the same chosen original oriented edge. -/
private theorem original_edge (corner : Corner saved.accepted.triangulation) :
    corner.edge.map saved.proposal.vertex = (saved.original corner).edge := by
  have read (slot : Fin 3) :
      saved.proposal.vertex (SewnPrimitiveFaces.corner (saved.accepted.triangulation.faces corner.face) slot) =
        SewnPrimitiveFaces.corner (owner.faces (saved.proposal.face corner.face)) slot := by
    let index := corner.face
    have same : saved.accepted.triangulation.faces index = saved.proposal.triangles index :=
      (congrArg (fun tri : Triangulation saved.vertexCount saved.faceCount => tri.faces index)
        saved.accepted.incidence_eq).trans (EdgeCancellation.triangulateFaces_faces saved.proposal.triangles index)
    rw [same]
    exact saved.accepted.faceReadback corner.face slot
  exact EdgeCancellation.edge_eq_of_endpoints (read corner.position) (read (Corner.nextPosition corner.position))

/-- The exact selected slot reads its original corner in the compact bank. -/
private def slotCorner (checked : Incidence gluing) (slot : Slot owner)
    (selected : member (checked.corner slot).face) : Corner saved.accepted.triangulation :=
  saved.compact (checked.corner slot) selected

/-- The compact edge of a selected slot has precisely its original directed endpoints. -/
private theorem slotCorner_edge (checked : Incidence gluing) (slot : Slot owner)
    (selected : member (checked.corner slot).face) :
    (saved.slotCorner checked slot selected).edge.map saved.proposal.vertex = slot.edge :=
  (saved.original_edge _).trans ((congrArg Corner.edge (saved.original_compact _ selected)).trans
    (checked.corner_edge slot))

variable [DecidablePred member] (checked : Incidence gluing)

/-- Project a selected slot to its singleton compact directed edge word. -/
private def edgeWord (slot : Slot owner) : List (OrientedEdge saved.vertexCount) :=
  if selected : member (checked.corner slot).face then
    [(saved.slotCorner checked slot selected).edge]
  else []

/-- The selected-slot projection uses the same compact corner as its retained face readback. -/
private theorem edgeWord_selected (slot : Slot owner) (selected : member (checked.corner slot).face) :
    saved.edgeWord checked slot = [(saved.slotCorner checked slot selected).edge] := by
  unfold edgeWord
  rw [dite_eq_left selected]

/-- Every compact corner reaches its actual original slot through the original incidence. -/
private def sourceSlot (corner : Corner saved.accepted.triangulation) : Slot owner :=
  checked.slot (saved.original corner)

omit [DecidablePred member] in
/-- Original slot names recover the same compact corner. -/
private theorem sourceSlot_injective : Function.Injective (saved.sourceSlot checked) := by
  intro first last same
  apply saved.original_injective
  exact (checked.corner_slot _).symm.trans ((congrArg checked.corner same).trans (checked.corner_slot _))

/-- The compact face word projects to all and only the original selected slots. -/
private theorem slotWord_perm : List.Perm ((Corner.faceBlocks saved.accepted.triangulation).map
    (saved.sourceSlot checked)) (checked.selectedSlots member) := by
  apply Permutation.of_nodup_mem_iff
    (Nodup.nodup_map_of_injective (saved.sourceSlot_injective checked) (Corner.faceBlocks_unique _))
    (checked.selectedSlots_unique member)
  intro slot
  constructor
  · intro found
    obtain ⟨corner, _, read⟩ := Map.mem_map.mp found
    have original := (congrArg checked.corner read).symm.trans (checked.corner_slot (saved.original corner))
    apply (checked.mem_selectedSlots member slot).mpr
    rw [original]
    exact saved.accepted.inside corner.face
  · intro kept
    have selected := (checked.mem_selectedSlots member slot).mp kept
    let corner := saved.slotCorner checked slot selected
    have read := (congrArg checked.slot (saved.original_compact (checked.corner slot) selected)).trans
      (checked.slot_corner slot)
    exact Map.mem_map.mpr ⟨corner, corner.faceBlocks_mem, read⟩

/-- Projecting a compact face slot back to itself returns its actual directed edge. -/
private theorem edgeWord_source (corner : Corner saved.accepted.triangulation) :
    saved.edgeWord checked (saved.sourceSlot checked corner) = [corner.edge] := by
  let slot := saved.sourceSlot checked corner
  have origin : checked.corner slot = saved.original corner := checked.corner_slot _
  have selected : member (checked.corner slot).face :=
    (congrArg Corner.face origin).symm ▸ saved.accepted.inside corner.face
  have same := saved.original_injective ((saved.original_compact (checked.corner slot) selected).trans origin)
  rw [saved.edgeWord_selected checked slot selected]
  exact congrArg (fun corner : Corner saved.accepted.triangulation => [corner.edge]) same

omit [DecidablePred member] in
/-- The projected compact corner list reads exactly its displayed triangle edge occurrences. -/
private theorem corner_edges : (Corner.faceBlocks saved.accepted.triangulation).map Corner.edge =
    triangleEdgeOccurrences saved.proposal.triangles := by
  let owner := saved.accepted.triangulation
  let faces := List.ofFn (fun face : Fin saved.faceCount => face)
  have one (face : Fin saved.faceCount) : (Corner.faceEnumeration owner face).map Corner.edge =
      (saved.proposal.triangles face).boundary := by
    unfold Corner.faceEnumeration
    rw [OfFn.Basic.map_ofFn, OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, List.ofFn_zero]
    have actual : owner.faces face = saved.proposal.triangles face := by
      change saved.accepted.triangulation.faces face = _
      rw [saved.accepted.incidence_eq, EdgeCancellation.triangulateFaces_faces]
    change (owner.faces face).boundary = _
    exact congrArg OrientedTriangle.boundary actual
  change (faces.flatMap (Corner.faceEnumeration owner)).map Corner.edge = _
  have mapEdges : ∀ values : List (Fin saved.faceCount),
      (values.flatMap (Corner.faceEnumeration owner)).map Corner.edge =
        values.flatMap (fun face => (saved.proposal.triangles face).boundary) := by
    intro values
    induction values with
    | nil => rfl
    | cons face tail later => rw [Flatten.flatMap_cons, Flatten.flatMap_cons, Map.map_append, one, later]
  calc
    _ = faces.flatMap (fun face => (saved.proposal.triangles face).boundary) := mapEdges faces
    _ = (faces.map saved.proposal.triangles).flatMap OrientedTriangle.boundary :=
      (Flatten.flatMap_map OrientedTriangle.boundary saved.proposal.triangles faces).symm
    _ = _ := by
      unfold faces triangleEdgeOccurrences
      rw [OfFn.Basic.map_ofFn]
      rfl

omit [DecidablePred member] in
/-- Both exact compact orientations of a retained original pair are reverse edges. -/
private theorem pair_reverse (pair : Fin owner.internalEdges.length) (front :
    member (checked.corner (.interior pair false)).face) (back : member (checked.corner (.interior pair true)).face) :
    (saved.slotCorner checked (.interior pair true) back).edge =
      (saved.slotCorner checked (.interior pair false) front).edge.reverse := by
  have a := saved.slotCorner_edge checked (.interior pair false) front
  have b := saved.slotCorner_edge checked (.interior pair true) back
  have backwards : (Slot.interior pair true : Slot owner).edge = (Slot.interior pair false : Slot owner).edge.reverse :=
    Slot.opposite_edge pair false
  have equivalent := (b.trans backwards).trans (congrArg OrientedEdge.reverse a.symm)
  exact EdgeCancellation.edge_eq_of_endpoints (saved.accepted.verticesUnique (congrArg OrientedEdge.start equivalent))
    (saved.accepted.verticesUnique (congrArg OrientedEdge.finish equivalent))

/-- The compact original pair word preserves the actual two orientations of each retained original pair. -/
private theorem pairWord (pairs : List (Fin owner.internalEdges.length))
    (included : ∀ pair ∈ pairs, pair ∈ checked.selectedPairs member) :
    (pairs.flatMap (fun pair => ([.interior pair false, .interior pair true] : List (Slot owner)))).flatMap
      (saved.edgeWord checked) = pairedEdgeOccurrences (pairs.flatMap (fun pair =>
        saved.edgeWord checked (.interior pair false))) := by
  induction pairs with
  | nil => rfl
  | cons pair tail later =>
    have kept := (checked.mem_selectedPairs member pair).mp (included pair List.mem_cons_self)
    have reverse := saved.pair_reverse checked pair kept.1 kept.2
    have retained := later (fun other inside => included other (List.Mem.tail pair inside))
    rw [Flatten.flatMap_cons, Flatten.flatMap_append, Flatten.flatMap_cons, retained]
    rw [Flatten.flatMap_cons, Flatten.flatMap_cons, saved.edgeWord_selected _ _ kept.1,
      saved.edgeWord_selected _ _ kept.2]
    change _ :: (saved.slotCorner checked (.interior pair true) kept.2).edge :: _ = _
    rw [reverse]
    rfl

set_option genInjectivity false in
/-- One compact selected region with boundary and pairs read from the original occurrence bank. -/
public structure Induced where
  /-- The actual compact triangulation with the original selected internal pairings. -/
  triangulation : Triangulation saved.vertexCount saved.faceCount
  /-- The compact face table reads the same selected faces and original cyclic positions. -/
  faces_eq : ∀ face, triangulation.faces face = saved.proposal.triangles face
  /-- The compact boundary labels read exactly the exposed original slots, in their stored order. -/
  boundary_eq : triangulation.boundary.map (OrientedEdge.map saved.proposal.vertex) =
    (checked.selectedBoundary member).map Slot.edge
  /-- The compact internal labels read exactly the retained original forward pair slots. -/
  pairs_eq : triangulation.internalEdges.map (OrientedEdge.map saved.proposal.vertex) =
    (checked.selectedPairs member).map (fun pair => (Slot.interior pair false : Slot owner).edge)

/-- A selected slot population projects back to its exact original directed edge word. -/
private theorem project_slots (slots : List (Slot owner))
    (inside : ∀ slot ∈ slots, member (checked.corner slot).face) :
    (slots.flatMap (saved.edgeWord checked)).map (OrientedEdge.map saved.proposal.vertex) = slots.map Slot.edge := by
  induction slots with
  | nil => rfl
  | cons slot rest later =>
    have selected := inside slot List.mem_cons_self
    have tail := later (fun other member => inside other (List.Mem.tail slot member))
    rw [Flatten.flatMap_cons, saved.edgeWord_selected checked slot selected]
    change (saved.slotCorner checked slot selected).edge.map saved.proposal.vertex ::
      (rest.flatMap (saved.edgeWord checked)).map (OrientedEdge.map saved.proposal.vertex) =
        slot.edge :: rest.map Slot.edge
    exact congrArg₂ List.cons (saved.slotCorner_edge checked slot selected) tail

/-- Construct the compact triangulation using its original bounded face slots and actual pair identities.

The original two orientations remain paired precisely when both incident faces are selected.
Each exposed original slot is retained once in the boundary; the construction does not match
or merge parallel occurrences with equal endpoint labels.
-/
public def induce : Induced saved checked := by
  let perimeter := checked.selectedBoundary member
  let interior := checked.selectedPairs member
  let boundary := perimeter.flatMap (saved.edgeWord checked)
  let edges := interior.flatMap (fun pair => saved.edgeWord checked (.interior pair false))
  have projected := Permutation.flatMap (saved.edgeWord checked) (saved.slotWord_perm checked)
  have exterior := Permutation.flatMap (saved.edgeWord checked) (checked.selected_occurrence_permutation member)
  have first : ((Corner.faceBlocks saved.accepted.triangulation).map (saved.sourceSlot checked)).flatMap
      (saved.edgeWord checked) = triangleEdgeOccurrences saved.proposal.triangles := by
    rw [Flatten.flatMap_map, ← saved.corner_edges]
    induction Corner.faceBlocks saved.accepted.triangulation with
    | nil => rfl
    | cons corner tail later =>
      rw [Flatten.flatMap_cons, saved.edgeWord_source, List.map_cons]
      change corner.edge :: _ = corner.edge :: _
      exact congrArg (List.cons corner.edge) later
  have after : (checked.selectedBoundary member ++ checked.selectedPairSlots member).flatMap (saved.edgeWord checked) =
      boundary ++ pairedEdgeOccurrences edges := by
    rw [Flatten.flatMap_append]
    exact congrArg (List.append boundary) (saved.pairWord checked interior (fun _ included => included))
  have perm : List.Perm (triangleEdgeOccurrences saved.proposal.triangles) (boundary ++ pairedEdgeOccurrences edges) :=
    first ▸ after ▸ projected.trans exterior
  refine ⟨⟨saved.proposal.triangles, boundary, edges, EdgeReordering.ofPermutation perm⟩, fun _ => rfl, ?_, ?_⟩
  · exact saved.project_slots checked perimeter (fun slot found =>
      ((checked.mem_selectedBoundary member slot).mp found).1)
  · let forward := fun pair : Fin owner.internalEdges.length => (Slot.interior pair false : Slot owner)
    have read := saved.project_slots checked (interior.map forward) (fun slot found => by
      obtain ⟨pair, present, same⟩ := Map.mem_map.mp found
      exact same ▸ ((checked.mem_selectedPairs member pair).mp present).1)
    rw [Flatten.flatMap_map, Map.map_map] at read
    exact read

namespace Induced

variable {saved checked} (patch : Induced saved checked)

/-- The compact boundary has exactly the number of exposed original slots. -/
public theorem boundary_length : patch.triangulation.boundary.length = (checked.selectedBoundary member).length := by
  have counted := congrArg List.length patch.boundary_eq
  rw [Map.length_map, Map.length_map] at counted
  exact counted

/-- The compact internal bank has exactly the number of fully kept original pairs. -/
public theorem internal_length : patch.triangulation.internalEdges.length = (checked.selectedPairs member).length := by
  have counted := congrArg List.length patch.pairs_eq
  rw [Map.length_map, Map.length_map] at counted
  exact counted

/-- Read the actual original oriented slot represented by this bounded compact boundary occurrence. -/
public def boundarySlot (index : Fin patch.triangulation.boundary.length) : Slot owner :=
  (checked.selectedBoundary member).get ⟨index.val, patch.boundary_length ▸ index.isLt⟩

/-- The compact boundary slot uses the same index in the selected original perimeter bank. -/
public theorem boundarySlot_get (index : Fin patch.triangulation.boundary.length) :
    patch.boundarySlot index =
      (checked.selectedBoundary member).get ⟨index.val, patch.boundary_length ▸ index.isLt⟩ := (rfl)

/-- The bounded compact boundary occurrence reads exactly the original directed edge. -/
public theorem boundarySlot_edge (index : Fin patch.triangulation.boundary.length) :
    (patch.triangulation.boundary.get index).map saved.proposal.vertex = (patch.boundarySlot index).edge := by
  let perimeter := checked.selectedBoundary member
  let erasing := OrientedEdge.map saved.proposal.vertex
  have originalIndex : index.val < perimeter.length := patch.boundary_length ▸ index.isLt
  have leftBound : index.val < (patch.triangulation.boundary.map erasing).length := by
    rw [Map.length_map]
    exact index.isLt
  have rightBound : index.val < (perimeter.map Slot.edge).length := by
    rw [Map.length_map]
    exact originalIndex
  exact (Map.getElem_map erasing _ index.val index.isLt leftBound).symm.trans
    ((getElem_congr patch.boundary_eq rfl leftBound).trans (Map.getElem_map Slot.edge _ _ originalIndex rightBound))

/-- Every actual compact boundary occurrence exposes the same original face side. -/
public theorem boundarySlot_exposed (index : Fin patch.triangulation.boundary.length) :
    checked.Exposed member (patch.boundarySlot index) :=
  (checked.mem_selectedBoundary member _).mp (List.getElem_mem (patch.boundary_length ▸ index.isLt))

/-- Distinct boundary indices retain their distinct original slots, regardless of endpoint labels. -/
public theorem boundarySlot_injective : Function.Injective patch.boundarySlot := by
  intro first last same
  apply Fin.ext
  exact Nodup.getElem_index_injective (checked.selectedBoundary_unique member)
    (patch.boundary_length ▸ first.isLt) (patch.boundary_length ▸ last.isLt) same

/-- Every exposed original slot has its own compact boundary occurrence. -/
public theorem boundarySlot_complete (slot : Slot owner) (exposed : checked.Exposed member slot) :
    ∃ index, patch.boundarySlot index = slot := by
  obtain ⟨position, bound, read⟩ := Membership.getElem_of_mem ((checked.mem_selectedBoundary member slot).mpr exposed)
  exact ⟨⟨position, patch.boundary_length.symm ▸ bound⟩, read⟩

/-- Euler counting uses the actual compact labels and the exact selected original edge banks. -/
public theorem euler_eq : patch.triangulation.eulerCharacteristic =
    (saved.vertexCount : Int) -
      (((checked.selectedBoundary member).length + (checked.selectedPairs member).length : Nat) : Int) +
      (saved.faceCount : Int) := by
  rw [Triangulation.eulerCharacteristic, patch.boundary_length, patch.internal_length]

end Induced

end Purelib.Topology.Surface.Triangulation.RegionProposal.Selection
