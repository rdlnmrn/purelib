module

public import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths
import Purelib.Data.List.Map
import Purelib.Topology.Mesh.TriangleSourceUniqueness
import Purelib.Topology.Polygon.Stokes.Occurrences
public import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Relabeling the original signed occurrences of a cut path -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.SewnPrimitiveFaces.PathSources

open Purelib.Data.List
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing

/-- An injective vertex map distinguishes original edges by both of their endpoints. -/
private theorem edge_map_injective {source target : Nat} (vertex : Fin source → Fin target)
    (injective : Function.Injective vertex) : Function.Injective (OrientedEdge.map vertex) :=
  fun _ _ same => congrArg₂ OrientedEdge.mk
    (injective (congrArg OrientedEdge.start same)) (injective (congrArg OrientedEdge.finish same))

/-- An exact endpoint path on the relabeled word determines all the original joins. -/
private theorem endpoints_of_map {source target : Nat} (vertex : Fin source → Fin target)
    (injective : Function.Injective vertex) {word : List (OrientedEdge source)} {first last : Fin source}
    (joined : PathEndpoints OrientedEdge.start OrientedEdge.finish (word.map (OrientedEdge.map vertex))
      (vertex first) (vertex last)) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish word first last := by
  induction word generalizing first with
  | nil =>
      have same := injective joined.nil_eq
      exact (.nil first : PathEndpoints OrientedEdge.start OrientedEdge.finish [] first first).castFinish same
  | cons edge tail ih =>
      have same := injective joined.cons_start
      exact (PathEndpoints.cons (ih joined.cons_tail)).castStart same.symm

variable {source target count : Nat} {faces : Fin count → OrientedTriangle target}
  {indices : List (Fin count)} {boundary : List (OrientedEdge target)} {patch : CutPatch faces indices boundary}
  {edges : List (OrientedEdge patch.count)} {relabeled : Fin count → OrientedTriangle source}

/-- Read each saved source face and its ordered pair of corners in the corresponding face table.

The original path cache determines the order and multiplicity of the
word. Each entry keeps its original face ordinal and traversal direction.
-/
public def wordOnFaces (sources : PathSources patch edges) (relabeled : Fin count → OrientedTriangle source) :
    List (OrientedEdge source) :=
  sources.sources.map (fun edge => edge.project relabeled)

/-- The relabeled word projects the retained source occurrences in their original order. -/
public theorem wordOnFaces_sources (sources : PathSources patch edges)
    (relabeled : Fin count → OrientedTriangle source) :
    sources.wordOnFaces relabeled = sources.sources.map (fun edge => edge.project relabeled) := by
  unfold wordOnFaces
  rfl

/-- Relabeling a triangle recovers a source edge at the same two corners. -/
private theorem source_project (vertex : Fin source → Fin target)
    (same : ∀ index, (relabeled index).map vertex = faces index) (edge : SewnPrimitiveContacts.SourceEdge count) :
    (edge.project relabeled).map vertex = edge.project faces := by
  have read (corner : Fin 3) :=
    (SewnPrimitiveFaces.corner_map vertex (relabeled edge.source) corner).symm.trans
      (congrArg (fun t => SewnPrimitiveFaces.corner t corner) (same edge.source))
  exact congrArg₂ OrientedEdge.mk (read edge.first) (read edge.last)

/-- The mapped word reads the same retained cut path in its original vertex labels. -/
public theorem wordOnFaces_project (sources : PathSources patch edges) (vertex : Fin source → Fin target)
    (same : ∀ index, (relabeled index).map vertex = faces index) :
    (sources.wordOnFaces relabeled).map (OrientedEdge.map vertex) =
      edges.map (OrientedEdge.map patch.vertexLabels) := by
  unfold wordOnFaces
  rewrite [Map.map_map]
  exact (Map.map_congr_left (fun edge _ => source_project vertex same edge)).trans sources.sources_project

/-- Every original oriented owner supplies ambient support even when read in reverse. -/
private theorem signed_member (owner : OrientedOwner patch) :
    owner.sourceEdge.project faces ∈ triangleEdgeOccurrences faces ∨
      (owner.sourceEdge.project faces).reverse ∈ triangleEdgeOccurrences faces := by
  rcases owner with ⟨edge, owner, reverse⟩
  let positive := SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge owner
  have member : positive.project faces ∈ triangleEdgeOccurrences faces :=
    TriangleSourceUniqueness.SourceEdge.member (TriangleSourceUniqueness.TriangleEdgeOwner.sourceEdge_positive owner)
  cases reverse
  · exact .inl member
  · exact .inr (Eq.mpr (congrArg (· ∈ triangleEdgeOccurrences faces)
      (positive.project faces).reverse_reverse) member)

/-- The projected cut path is supported by the retained original face occurrences.

The cached original positive owner supplies each side. The traversal
flag specifies when the same occurrence is read in reverse.
-/
public theorem projected_supported (sources : PathSources patch edges) :
    CutPath.Supported (triangleEdgeOccurrences faces) (edges.map (OrientedEdge.map patch.vertexLabels)) := by
  apply Eq.mp (congrArg (CutPath.Supported (triangleEdgeOccurrences faces)) sources.sources_project)
  intro edge member
  obtain ⟨source, occurs, equal⟩ := Map.mem_map.mp member
  have fromOwner := Eq.mp (congrArg (source ∈ ·) sources.sources_eq) occurs
  obtain ⟨owner, _, owned⟩ := Map.mem_map.mp fromOwner
  have projected := (congrArg (fun occurrence => occurrence.project faces) owned).trans equal
  exact Eq.mp (congrArg (fun occurrence => occurrence ∈ triangleEdgeOccurrences faces ∨
    occurrence.reverse ∈ triangleEdgeOccurrences faces) projected) (signed_member owner)

/-- All retained signed path occurrences are supported in the injectively relabeled face bank.

Each original signed owner supplies a positive side of its own face.
Reading the word in reverse uses the same original side with the opposite sign.
-/
public theorem wordOnFaces_supported (sources : PathSources patch edges) (vertex : Fin source → Fin target)
    (injective : Function.Injective vertex) (same : ∀ index, (relabeled index).map vertex = faces index) :
    CutPath.Supported (triangleEdgeOccurrences relabeled) (sources.wordOnFaces relabeled) := by
  let expand := OrientedEdge.map vertex
  let occurrences := triangleEdgeOccurrences relabeled
  have projectedOccurrences : occurrences.map expand = triangleEdgeOccurrences faces :=
    (triangleEdgeOccurrences_map vertex relabeled).symm.trans (triangleEdgeOccurrences_congr same)
  have reflect (edge : OrientedEdge source) (member : expand edge ∈ triangleEdgeOccurrences faces) :
      edge ∈ occurrences := by
    have image : expand edge ∈ occurrences.map expand :=
      Eq.mpr (congrArg (expand edge ∈ ·) projectedOccurrences) member
    obtain ⟨original, occurs, equal⟩ := Map.mem_map.mp image
    exact (edge_map_injective vertex injective equal) ▸ occurs
  intro edge member
  have projected : expand edge ∈ (sources.wordOnFaces relabeled).map expand := Map.mem_map_of_mem member
  have inCut := Eq.mp (congrArg (expand edge ∈ ·) (sources.wordOnFaces_project vertex same)) projected
  rcases sources.projected_supported (expand edge) inCut with forward | backward
  · exact .inl (reflect edge forward)
  · exact .inr (reflect edge.reverse
      (Eq.mpr (congrArg (· ∈ triangleEdgeOccurrences faces) (OrientedEdge.map_reverse vertex edge)) backward))

/-- Joins in the projected path are exact joins in the injectively relabeled word. -/
public theorem wordOnFaces_endpoints (sources : PathSources patch edges) (vertex : Fin source → Fin target)
    (injective : Function.Injective vertex) (same : ∀ index, (relabeled index).map vertex = faces index)
    {first last : Fin source}
    (joined : PathEndpoints OrientedEdge.start OrientedEdge.finish (edges.map (OrientedEdge.map patch.vertexLabels))
      (vertex first) (vertex last)) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (sources.wordOnFaces relabeled) first last :=
  endpoints_of_map vertex injective
    (Eq.mpr (congrArg (fun word => PathEndpoints OrientedEdge.start OrientedEdge.finish word
      (vertex first) (vertex last)) (sources.wordOnFaces_project vertex same)) joined)

end Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.SewnPrimitiveFaces.PathSources
