module

public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
public import Purelib.Topology.Surface.Sewing.SewingConnected
public import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths
public import Purelib.Topology.Surface.Cut.JumpPaths
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Map

/-! # Original retained cut paths through the source and the native disk faces -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open SewnPrimitivePaths.SewnPrimitiveFaces (PathSources)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)} (closed : DiskClosure source word)
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  (polygon : SewingConnected.SewingForest.SinglePolygon forest)

/-- The actual signed cut sources and their same bounded source or disk positions.

The native word re-embeds to the exact ordered cut source list, keeping
both corners. Its native face projections read the same original
surface path in the closed vertex bank.
-/
@[expose] def NativePath (edges : List (OrientedEdge polygon.patch.cut.count)) : Type :=
  (sources : PathSources polygon.patch.cut edges) ×
    {native : List closed.2.val.NativeSource //
      native.map closed.2.val.embedSource = sources.sources ∧
      native.map (closed.2.val.projectNative (fun row => (closed.1.get row).2.val)) =
        edges.map (VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels)}

/-- Recover ordinary source or native disk owners on the same retained cut path.

Each existing retained cut source is decoded once. Reading the original
faces of those owners projects every signed occurrence in the original
order, with the same repeated occurrences and traversal directions.
-/
def prepareNativePath (edges : List (OrientedEdge polygon.patch.cut.count))
    (supported : CutPath.Supported polygon.patch.cut.boundary edges) : NativePath closed polygon edges := by
  let family := closed.2.val
  let indexed := fun row => (closed.1.get row).2.val
  let faces := family.attachment.indexed.triangulation.faces
  let sources := PathSources.build polygon.patch.cut edges supported
  let read (edge : SourceEdge family.attachment.triangles.length) := (family.readSource edge).val
  let native := sources.sources.map read
  let embed := family.embedSource
  let project := fun edge : SourceEdge family.attachment.triangles.length => edge.project faces
  have reproduced : native.map embed = sources.sources :=
    ((Map.map_map embed read sources.sources).trans
      (Map.map_congr_left (fun edge _ => (family.readSource edge).property))).trans
      (Map.map_id sources.sources)
  have projected : native.map (family.projectNative indexed) = sources.sources.map project :=
    (Map.map_congr_left (fun edge _ => (family.embedSource_project indexed edge).symm)).trans
      ((Map.map_map project embed native).symm.trans (congrArg (List.map project) reproduced))
  exact ⟨sources, native, reproduced, projected.trans sources.sources_project⟩

/-- A projected cut path and its decoded native source word have the same ordered endpoints. -/
theorem NativePath.endpoints {edges : List (OrientedEdge polygon.patch.cut.count)}
    (native : NativePath closed polygon edges) {first last : Fin (original + count)}
    (path : PathEndpoints OrientedEdge.start OrientedEdge.finish
      (edges.map (VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels)) first last) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      (native.2.val.map (closed.2.val.projectNative (fun row => (closed.1.get row).2.val))) first last :=
  Eq.mpr (congrArg (fun word => PathEndpoints OrientedEdge.start OrientedEdge.finish word first last)
    native.2.property.2) path

/-- The actual entire cut boundary is an ordered closed word on the same native face owners.

Both occurrences of a paired cut side are kept. Closure uses the
original cut's own anchor and projected endpoint path.
-/
def prepareNativeBoundary :
    {path : NativePath closed polygon polygon.patch.cut.boundary //
      let anchor := polygon.patch.cut.vertexLabels polygon.patch.cut.anchor
      PathEndpoints OrientedEdge.start OrientedEdge.finish
        (path.2.val.map (closed.2.val.projectNative (fun row => (closed.1.get row).2.val))) anchor anchor} := by
  let cut := polygon.patch.cut
  let path := prepareNativePath closed polygon cut.boundary (fun _ member => .inl member)
  exact ⟨path, NativePath.endpoints closed polygon path
    (SewingProjection.pathEndpoints_map cut.vertexLabels cut.closed)⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

end
