module

public import Purelib.Topology.Surface.DiskClosure.NativePaths.Relabeling
public import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Tactic.Ring

/-! # Cochains on the original based chord in a relabeled closed incidence -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Cut.BoundaryWord (CutBoundaryWord)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Sewing
open SewingRetraction (wordValue wordValue_append wordValue_reverse)

/-- Read a mapped oriented word with the corresponding cochain on the original word. -/
private theorem wordValue_map {source target : Nat} (label : Fin source → Fin target)
    (value : OrientedEdge target → Canonical) (edges : List (OrientedEdge source)) :
    wordValue value (edges.map (OrientedEdge.map label)) =
      wordValue (fun edge => value (edge.map label)) edges := by
  induction edges with
  | nil => rfl
  | cons edge tail read => exact congrArg (value (edge.map label) + ·) read

variable {original faceCount count compactCount : Nat} {source : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)} {closed : DiskClosure source words}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest}
  {faces : Fin closed.2.val.attachment.triangles.length → OrientedTriangle compactCount}

/-- The corresponding face-side reading agrees under the same original vertex map. -/
public theorem wordOnFaces_face_value
    (originalLabel : Fin compactCount → Fin (original + count))
    (same : ∀ index, (faces index).map originalLabel = closed.2.val.attachment.indexed.triangulation.faces index)
    (value : OrientedEdge (original + count) → Canonical)
    (index : Fin closed.2.val.attachment.triangles.length) :
    wordValue (fun edge => value (edge.map originalLabel)) (faces index).boundary =
      wordValue value (closed.2.val.attachment.indexed.triangulation.faces index).boundary :=
  (wordValue_map originalLabel value _).symm.trans
    (congrArg (wordValue value) ((faces index).map_boundary originalLabel).symm |>.trans
      (congrArg (fun triangle => wordValue value triangle.boundary) (same index)))

/-- The relabeled based chord reads the same cochain value as its original retained chord.

The original face and ordered corner readbacks identify the full based
word under the given vertex map. The two traversals of the same stem
cancel on an antisymmetric cochain, leaving the original chord interval.
-/
public theorem basedChord_wordOnFaces_value
    {word : CutBoundaryWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
    (bank : ChordCycleBank word) (anchor : bank.anchor = polygon.patch.cut.anchor)
    (index : Fin word.alphabet.count) (originalLabel : Fin compactCount → Fin (original + count))
    (same : ∀ index, (faces index).map originalLabel = closed.2.val.attachment.indexed.triangulation.faces index)
    (value : OrientedEdge (original + count) → Canonical) (anti : ∀ edge, value edge.reverse = -value edge) :
    let retained := prepareNativeBasedChord closed polygon bank anchor index
    wordValue (fun edge => value (edge.map originalLabel)) (retained.2.2.val.1.wordOnFaces faces) =
      wordValue value (bank.cycles index).path.surfaceEdges := by
  let cut := polygon.patch.cut
  let stem := (bank.coordinates index).stem cut.closed
  let cycle := bank.cycles index
  let retained := prepareNativeBasedChord closed polygon bank anchor index
  let path := retained.2.2.val.1
  let project := VertexSewing.OrientedEdge.map cut.vertexLabels
  have reverseProjection : (CutPath.reverse stem.cutEdges).map project = CutPath.reverse stem.surfaceEdges := by
    unfold CutPath.reverse
    rewrite [stem.projection_eq, ← Reverse.map_reverse project stem.cutEdges, Map.map_map, Map.map_map]
    exact Map.map_congr_left (fun edge _ => VertexSewing.OrientedEdge.map_reverse cut.vertexLabels edge)
  have projected : (path.wordOnFaces faces).map (OrientedEdge.map originalLabel) =
      (stem.surfaceEdges ++ cycle.path.surfaceEdges) ++ CutPath.reverse stem.surfaceEdges := by
    refine (path.wordOnFaces_project originalLabel same).trans ?_
    change ((stem.cutEdges ++ cycle.path.cutEdges) ++ CutPath.reverse stem.cutEdges).map project = _
    exact (Map.map_append project _ _).trans
      (congrArg₂ List.append ((Map.map_append project _ _).trans
        (congrArg₂ List.append stem.projection_eq.symm cycle.path.projection_eq.symm)) reverseProjection)
  calc
    _ = wordValue value ((path.wordOnFaces faces).map (OrientedEdge.map originalLabel)) :=
      (wordValue_map originalLabel value _).symm
    _ = wordValue value ((stem.surfaceEdges ++ cycle.path.surfaceEdges) ++ CutPath.reverse stem.surfaceEdges) :=
      congrArg (wordValue value) projected
    _ = wordValue value cycle.path.surfaceEdges := by
      rewrite [wordValue_append, wordValue_append, wordValue_reverse value anti]
      ring1

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
