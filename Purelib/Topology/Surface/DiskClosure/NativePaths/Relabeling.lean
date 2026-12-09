module

public import Purelib.Topology.Surface.DiskClosure.NativePaths.BasedChord
public import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.Relabeling
public import Purelib.Topology.Polygon.Stokes.ActiveVertices
import Purelib.Data.List.Map
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Cut.BoundaryPairs

/-! # Native signed paths in the same relabeled closed face bank -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.List
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Cut
open BoundaryWord (CutBoundaryWord)
open JumpPaths
open Purelib.Topology.Surface.Sewing

variable {original faceCount count compactCount : Nat} {source : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)} {closed : DiskClosure source words}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest}
  {edges : List (OrientedEdge polygon.patch.cut.count)}
  {faces : Fin closed.2.val.attachment.triangles.length → OrientedTriangle compactCount}

namespace NativePath

/-- The original native projected path reads every relabeled source edge in the same order.

The original retained cut path and the native decoder's two source
families preserve their common ordered face and corner list.
-/
public theorem wordOnFaces_project (path : NativePath closed polygon edges)
    (originalLabel : Fin compactCount → Fin (original + count))
    (same : ∀ index, (faces index).map originalLabel = closed.2.val.attachment.indexed.triangulation.faces index) :
    (path.1.wordOnFaces faces).map (OrientedEdge.map originalLabel) =
      path.2.val.map (closed.2.val.projectNative (fun row => (closed.1.get row).2.val)) :=
  (path.1.wordOnFaces_project originalLabel same).trans path.2.property.2.symm

/-- The actual native projection has original closed face-side support.

Every signed occurrence comes from the same cut source bank. The
native decoder's scalar readback supplies the same ordered surface word.
-/
public theorem projected_supported (path : NativePath closed polygon edges) :
    CutPath.Supported (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces)
      (path.2.val.map (closed.2.val.projectNative (fun row => (closed.1.get row).2.val))) :=
  Eq.mpr (congrArg (CutPath.Supported (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces))
    path.2.property.2) path.1.projected_supported

/-- A native endpoint path retains every join in the corresponding injectively relabeled word. -/
public theorem wordOnFaces_endpoints (path : NativePath closed polygon edges)
    (originalLabel : Fin compactCount → Fin (original + count)) (injective : Function.Injective originalLabel)
    (same : ∀ index, (faces index).map originalLabel = closed.2.val.attachment.indexed.triangulation.faces index)
    {first last : Fin compactCount}
    (joined : PathEndpoints OrientedEdge.start OrientedEdge.finish
      (path.2.val.map (closed.2.val.projectNative (fun row => (closed.1.get row).2.val)))
      (originalLabel first) (originalLabel last)) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (path.1.wordOnFaces faces) first last :=
  path.1.wordOnFaces_endpoints originalLabel injective same (Eq.mp (congrArg (fun word =>
    PathEndpoints OrientedEdge.start OrientedEdge.finish word (originalLabel first) (originalLabel last))
    path.2.property.2) joined)

end NativePath

/-- The saved chord and its two opposite stems close in the corresponding relabeled face bank.

The full ordered word comes from the original based native traversal.
The endpoint proof uses the same starting label as the original cut.
-/
public theorem basedChord_wordOnFaces
    {word : CutBoundaryWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
    (bank : ChordCycleBank word) (anchor : bank.anchor = polygon.patch.cut.anchor)
    (index : Fin word.alphabet.count) (originalLabel : Fin compactCount → Fin (original + count))
    (injective : Function.Injective originalLabel)
    (same : ∀ index, (faces index).map originalLabel = closed.2.val.attachment.indexed.triangulation.faces index)
    (base : Fin compactCount) (base_eq : originalLabel base = polygon.patch.cut.vertexLabels polygon.patch.cut.anchor) :
    let retained := prepareNativeBasedChord closed polygon bank anchor index
    PathEndpoints OrientedEdge.start OrientedEdge.finish (retained.2.2.val.1.wordOnFaces faces) base base := by
  let retained := prepareNativeBasedChord closed polygon bank anchor index
  have joined := (retained.2.2.property.1.castStart base_eq.symm).castFinish base_eq.symm
  exact retained.2.2.val.wordOnFaces_endpoints originalLabel injective same joined

/-- The cut's original anchor is an active vertex of the same closed mesh.

The nonempty original cut boundary starts at this label. Its first edge
comes from the actual closed face-side bank.
-/
private theorem cutAnchor_member (polygon : SewingConnected.SewingForest.SinglePolygon forest) :
    polygon.patch.cut.vertexLabels polygon.patch.cut.anchor ∈
      closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels := by
  let cut := polygon.patch.cut
  let mesh := closed.2.val.attachment.indexed.triangulation
  let active := mesh.enumerateActiveVertices
  have length := polygon.boundaryCount
  have path := cut.closed
  cases equation : cut.boundary with
  | nil =>
      have impossible : 0 = closed.2.val.attachment.triangles.length + 2 :=
        (congrArg List.length equation).symm.trans length
      exact (Nat.noConfusion impossible : False).elim
  | cons edge rest =>
      have joined : PathEndpoints OrientedEdge.start OrientedEdge.finish (edge :: rest) cut.anchor cut.anchor :=
        Eq.mp (congrArg (fun word => PathEndpoints OrientedEdge.start OrientedEdge.finish word cut.anchor cut.anchor)
          equation) path
      have exposed : edge ∈ cut.boundary :=
        Eq.mpr (congrArg (edge ∈ ·) equation) List.mem_cons_self
      have image : edge.map cut.vertexLabels ∈ polygon.patch.boundary :=
        Eq.mp (congrArg (edge.map cut.vertexLabels ∈ ·) cut.boundary_eq) (Map.mem_map_of_mem exposed)
      obtain ⟨face, side, occurrence⟩ :=
        (triangleEdgeOccurrences_mem_iff mesh.faces (edge.map cut.vertexLabels)).mp
          (BoundaryPairs.SewingForest.SinglePolygon.boundary_member polygon image)
      exact (active.mem_iff _).mpr ⟨face, side,
        (congrArg OrientedEdge.start occurrence).trans (congrArg cut.vertexLabels joined.cons_start).symm⟩

/-- Locate the existing cut anchor in the original closed mesh’s active vertex census. -/
public def activeCutAnchor (polygon : SewingConnected.SewingForest.SinglePolygon forest) :
    Fin closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length :=
  closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.index
    (polygon.patch.cut.vertexLabels polygon.patch.cut.anchor) (cutAnchor_member (closed := closed) polygon)

/-- Expanding the compact anchor reads the same original cut anchor label. -/
public theorem activeCutAnchor_original (polygon : SewingConnected.SewingForest.SinglePolygon forest) :
    closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original
        (activeCutAnchor (closed := closed) polygon) =
      polygon.patch.cut.vertexLabels polygon.patch.cut.anchor :=
  closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original_index _ _

/-- Every retained native based chord closes at its original active vertex index.

The original closed mesh supplies the active census and the cut supplies
its anchor. Each relabeled face still reads precisely that same original
face through the census.
-/
public theorem basedChord_wordOnActiveFaces
    {word : CutBoundaryWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
    (bank : ChordCycleBank word) (anchor : bank.anchor = polygon.patch.cut.anchor)
    (index : Fin word.alphabet.count)
    (compact : Fin closed.2.val.attachment.triangles.length →
      OrientedTriangle closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length)
    (same : ∀ index, (compact index).map
      closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.original =
        closed.2.val.attachment.indexed.triangulation.faces index) :
    let retained := prepareNativeBasedChord closed polygon bank anchor index
    PathEndpoints OrientedEdge.start OrientedEdge.finish (retained.2.2.val.1.wordOnFaces compact)
      (activeCutAnchor (closed := closed) polygon) (activeCutAnchor (closed := closed) polygon) :=
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  basedChord_wordOnFaces bank anchor index active.original active.original_injective
    same (activeCutAnchor (closed := closed) polygon) (activeCutAnchor_original polygon)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
