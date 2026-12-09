module

public import Purelib.Topology.Surface.Cut.VertexReading
public import Purelib.Topology.Polygon.Stokes.ActiveVertices
import Purelib.Topology.Surface.Cut.BoundaryVertices
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.VertexGluing
import Purelib.Topology.Surface.Word.PairedWord
import Purelib.Topology.Surface.Word.Vertices
import Purelib.Topology.Surface.Cut.ContractedWord
import Purelib.Topology.Surface.Cut.AlphabetWitnesses
import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingForest
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Data.List.Search
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic

/-!
# The original vertex presentation of a completely paired cut polygon

The cut boundary covers every active original label. Reading any other
realization on its actual cut vertices is constant on the exact gluing
fibres. A finite first-success source selection therefore supplies the
universal factor map without quotienting or adding unused vertices.
-/

namespace Purelib.Topology.Surface.Cut.VertexModel

open Purelib
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.BoundaryWord.ProjectedEdgePairing (boundaryWord)
open Purelib.Topology.Surface.Cut.ContractedWord.ProjectedEdgePairing (contractedWord contractedWord_supported)
open Purelib.Topology.Surface.Cut.AlphabetWitnesses.ProjectedEdgePairing (boundaryWord_generator)
open Purelib.Topology.Surface.Cut.VertexReading (CutVertexReading)
open Purelib.Topology.Surface.Cut.VertexReading.CutVertexReading
open Purelib.Topology.Surface.Cut.BoundaryVertices.CutPatch
open Purelib.Topology.Surface.Cut.BoundaryVertices.SewingForest.SinglePolygon (boundary_projection_mem_iff)
open Purelib.Topology.Surface.Cut.VertexGluing.SewingForest.SinglePolygon (vertexJoin_iff)
open Purelib.Topology.Surface.Cut.VertexGluing.CutPatch (ActiveVertex boundary_vertex_active)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.VertexSewing
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord (pairedLetters)
open Purelib.Topology.Surface.Word.Vertices (WordVertexModel)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {forest : SewingForest faces}

/-- The original cut anchor occurs as an actual boundary source of the same sole polygon. -/
private theorem anchor_mem (polygon : SinglePolygon forest) :
    polygon.patch.cut.anchor ∈ polygon.patch.cut.boundary.map OrientedEdge.start := by
  cases equation : polygon.patch.cut.boundary with
  | nil =>
      have count := polygon.boundaryCount
      rewrite [equation, List.length_nil] at count
      exact (Nat.succ_ne_zero (faceCount + 1) count.symm).elim
  | cons edge tail =>
      have closed := polygon.patch.cut.closed
      rewrite [equation] at closed
      exact (congrArg (fun vertex => vertex ∈ (edge :: tail).map OrientedEdge.start)
        closed.cons_start).mpr List.mem_cons_self

/-- Read the universal cut fibres on a supported finite vertex enumeration. -/
private theorem vertexModel_of_labels {size : Nat} (polygon : SinglePolygon forest)
    (unique : (triangleEdgeOccurrences faces).Nodup)
    (nonloop : ∀ edge ∈ triangleEdgeOccurrences faces, edge.start ≠ edge.finish)
    (connected : CornerWalks.VertexConnection faces)
    (label : Fin size → Fin vertexCount) (index : Fin vertexCount → Fin size)
    (covers : ∀ vertex, ∃ face, CornerWalks.OrientedTriangle.ContainsVertex (faces face) (label vertex))
    (label_index : ∀ vertex, (∃ face, CornerWalks.OrientedTriangle.ContainsVertex (faces face) vertex) →
      label (index vertex) = vertex)
    (index_label : ∀ vertex, index (label vertex) = vertex)
    (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (complete : pairing.boundary = []) :
    Nonempty (WordVertexModel (pairedLetters (boundaryWord pairing)) size) := by
  let cut := polygon.patch.cut
  let sources := cut.boundary.map OrientedEdge.start
  have sourcePresent (vertex : Fin size) :
      ∃ source ∈ sources, cut.vertexLabels source = label vertex :=
    Map.mem_map.mp ((boundary_projection_mem_iff polygon (label vertex)).mpr (covers vertex))
  let selected := vectorOfFn fun vertex : Fin size =>
    (Search.selectIndex (fun source => cut.vertexLabels source = label vertex) sources (sourcePresent vertex)).val
  let sourceAt (vertex : Fin size) : Fin cut.count :=
    sources[(selected vertex).val]'(selected vertex).isLt
  have sourceMember (vertex : Fin size) : sourceAt vertex ∈ sources :=
    List.getElem_mem (selected vertex).isLt
  have sourceEq (vertex : Fin size) : cut.vertexLabels (sourceAt vertex) = label vertex := by
    dsimp only [sourceAt]
    have entry := vectorOfFn_apply
      (fun vertex : Fin size => (Search.selectIndex
        (fun source => cut.vertexLabels source = label vertex) sources (sourcePresent vertex)).val) vertex
    exact (congrArg (fun index : Fin sources.length =>
      cut.vertexLabels (sources[index.val]'index.isLt) = label vertex) entry).mpr
        (Search.selectIndex (fun source => cut.vertexLabels source = label vertex) sources
          (sourcePresent vertex)).property
  have sourceActive (vertex : Fin size) : ActiveVertex cut (sourceAt vertex) :=
    (Assembly.active_iff_boundary polygon.patch.assembly _).mpr (sourceMember vertex)
  have collapsed (edge : OrientedEdge cut.count) (member : edge ∈ pairing.boundary) :
      index (cut.vertexLabels edge.start) = index (cut.vertexLabels edge.finish) := by
    rewrite [complete] at member
    nomatch member
  let original := contractedWord pairing index collapsed cut.anchor cut.closed
  have supported (vertex : Fin size) : original.Supported vertex := by
    have present := contractedWord_supported pairing index collapsed cut.anchor cut.closed
      (sourceMember vertex)
    have same := (congrArg index (sourceEq vertex)).trans (index_label vertex)
    exact (congrArg original.Supported same).mp present
  refine ⟨{ toWordVertexRealization := original, covered := supported, lift := fun other => ?_ }⟩
  let reading := CutVertexReading.build (boundaryWord pairing) other cut.anchor cut.closed cut.simple
  let vertices (vertex : Fin size) := reading.values (sourceAt vertex)
  have agrees (vertex : Fin cut.count) (active : ActiveVertex cut vertex) :
      vertices (index (cut.vertexLabels vertex)) = reading.values vertex := by
    let originalLabel := cut.vertexLabels vertex
    have source : vertex ∈ sources := (Assembly.active_iff_boundary polygon.patch.assembly vertex).mp active
    have occurs := (boundary_projection_mem_iff polygon originalLabel).mp (Map.mem_map_of_mem source)
    have same := (sourceEq (index originalLabel)).trans (label_index originalLabel occurs)
    exact reading.joined_eq
      ((vertexJoin_iff polygon unique nonloop connected pairing (sourceActive (index originalLabel)) active).mpr same)
  refine { vertices := vertices, anchor_eq := ?_, edge_eq := ?_ }
  · exact (agrees cut.anchor
      ((Assembly.active_iff_boundary polygon.patch.assembly _).mpr (anchor_mem polygon))).trans reading.anchor_eq
  · intro letter member
    have retained : letter ∈ (boundaryWord pairing).letters ∧
        (!(boundaryWord pairing).alphabet.oneSided letter.index) = true := Filter.mem_filter.mp member
    have kept : (boundaryWord pairing).alphabet.oneSided letter.index = false := by
      cases equation : (boundaryWord pairing).alphabet.oneSided letter.index
      · rfl
      · have accepted := retained.2
        rewrite [equation] at accepted
        exact False.elim (Bool.noConfusion accepted)
    obtain ⟨entry, entryMember, edgeEq, letterEq⟩ := boundaryWord_generator pairing letter.index
    have edgeMember : entry.edge ∈ cut.boundary := by
      have actual := Map.mem_map_of_mem (f := BoundaryWord.CutWordEntry.edge) entryMember
      exact (congrArg (fun edges => entry.edge ∈ edges)
        (boundaryWord pairing).alphabet.edges_eq).mp actual
    have startActive : ActiveVertex cut entry.edge.start :=
      boundary_vertex_active cut edgeMember (.inl rfl)
    have finishActive : ActiveVertex cut entry.edge.finish :=
      boundary_vertex_active cut edgeMember (.inr rfl)
    have read := reading.kept entry entryMember (by rewrite [letterEq]; exact kept)
    rewrite [letterEq] at read
    change OrientedEdge.map reading.values entry.edge = other.edges letter.index at read
    let dense := fun vertex => index (cut.vertexLabels vertex)
    have actual : OrientedEdge.map vertices (OrientedEdge.map dense entry.edge) =
        OrientedEdge.map reading.values entry.edge :=
      congrArg₂ OrientedEdge.mk (agrees entry.edge.start startActive) (agrees entry.edge.finish finishActive)
    have cached : original.edges letter.index = OrientedEdge.map dense entry.edge := by
      change vectorOfFn (fun generator => OrientedEdge.map dense
        ((boundaryWord pairing).alphabet.generators generator)) letter.index = _
      exact (vectorOfFn_apply _ letter.index).trans
        (congrArg (OrientedEdge.map dense) edgeEq.symm)
    exact (congrArg (OrientedEdge.map vertices) cached).trans (actual.trans read)

public section

/-- A completely paired sole cut polygon has the original covered universal vertex model.

All original labels must occur in the given face bank. Exact directed-side
uniqueness and its actual vertex connection identify cut fibres by the
original pairing. A single finite table selects an actual boundary source
for each label; every target realization is read on the same cut boundary
and factors through that table. No new topology premise is inferred from
membership alone.
-/
theorem vertexModel_exists (polygon : SinglePolygon forest)
    (unique : (triangleEdgeOccurrences faces).Nodup)
    (nonloop : ∀ edge ∈ triangleEdgeOccurrences faces, edge.start ≠ edge.finish)
    (connected : CornerWalks.VertexConnection faces)
    (covers : ∀ vertex, ∃ index, CornerWalks.OrientedTriangle.ContainsVertex (faces index) vertex)
    (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (complete : pairing.boundary = []) :
    Nonempty (WordVertexModel (pairedLetters (boundaryWord pairing)) vertexCount) :=
  vertexModel_of_labels polygon unique nonloop connected id id covers (fun _ _ => rfl) (fun _ => rfl)
    pairing complete

/-- The original cut boundary labels agree exactly with the retained active vertex enumeration. -/
private theorem active_mem_iff {mesh : Triangulation vertexCount faceCount} (active : mesh.ActiveVertices)
    (vertex : Fin vertexCount) :
    vertex ∈ active.labels ↔ ∃ face, CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces face) vertex := by
  constructor
  · intro present
    obtain ⟨face, side, reading⟩ := (active.mem_iff vertex).mp present
    refine ⟨face, ?_⟩
    unfold OrientedTriangle.edge at reading
    split at reading
    · exact .inl reading.symm
    · split at reading
      · exact .inr (.inl reading.symm)
      · exact .inr (.inr reading.symm)
  · rintro ⟨face, first | second | third⟩
    · exact (active.mem_iff vertex).mpr ⟨face, 0, first.symm⟩
    · exact (active.mem_iff vertex).mpr ⟨face, 1, second.symm⟩
    · exact (active.mem_iff vertex).mpr ⟨face, 2, third.symm⟩

/-- The same completely paired cut has a universal vertex model on precisely its original active labels.

A bounded position in the retained enumeration reads the corresponding
cut fibre. The original oriented incidence and vertex connection identify
each such fibre before any factor is read in the bounded enumeration.
-/
theorem activeVertexModel_exists {mesh : Triangulation vertexCount faceCount} {forest : SewingForest mesh.faces}
    (polygon : SinglePolygon forest) (active : mesh.ActiveVertices)
    (unique : (triangleEdgeOccurrences mesh.faces).Nodup)
    (nonloop : ∀ edge ∈ triangleEdgeOccurrences mesh.faces, edge.start ≠ edge.finish)
    (connected : CornerWalks.VertexConnection mesh.faces)
    (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (complete : pairing.boundary = []) :
    Nonempty (WordVertexModel (pairedLetters (boundaryWord pairing)) active.labels.length) := by
  let cut := polygon.patch.cut
  let anchor := cut.vertexLabels cut.anchor
  have projected := Map.mem_map_of_mem (f := fun vertex => cut.vertexLabels vertex) (anchor_mem polygon)
  have anchorActive := (active_mem_iff active anchor).mpr ((boundary_projection_mem_iff polygon anchor).mp projected)
  let fallback := active.index anchor anchorActive
  let index (vertex : Fin vertexCount) : Fin active.labels.length :=
    letI := Membership.decideEq vertex active.labels
    if present : vertex ∈ active.labels then active.index vertex present else fallback
  have covers (position : Fin active.labels.length) :=
    (active_mem_iff active (active.original position)).mp (active.original_mem position)
  have original (vertex : Fin vertexCount) (present : vertex ∈ active.labels) :
      active.original (index vertex) = vertex := by
    dsimp only [index]
    rw [dite_eq_left present]
    exact active.original_index vertex present
  exact vertexModel_of_labels polygon unique nonloop connected active.original index covers
    (fun vertex present => original vertex ((active_mem_iff active vertex).mpr present))
    (fun position => active.original_injective (original (active.original position) (active.original_mem position)))
    pairing complete

end

end Purelib.Topology.Surface.Cut.VertexModel
