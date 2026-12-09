module

public import Purelib.Topology.Surface.DiskClosure.NativePaths.Chord
public import Purelib.Topology.Surface.DiskClosure.NativePaths.Operations
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Map

/-! # The actual native chord based at its original retained cut anchor -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open CutCycleChains (ClosedCutCycle)
open SewnPrimitivePaths.SewnPrimitiveFaces (OrientedOwner)
open Purelib.Topology.Surface.Cut.BoundaryWord (CutBoundaryWord)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {original faceCount count : Nat} {source : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)} (closed : DiskClosure source words)
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  (polygon : SewingConnected.SewingForest.SinglePolygon forest)
  {word : CutBoundaryWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}

/-- The stored outgoing, middle and closed traces of the same retained chord. -/
public abbrev NativeBasedChord (bank : ChordCycleBank word) (index : Fin word.alphabet.count) :=
  let cut := polygon.patch.cut
  let stem := (bank.coordinates index).stem cut.closed
  let cycle := bank.cycles index
  (outgoing : NativePath closed polygon stem.cutEdges) ×
  (middle : NativePath closed polygon cycle.path.cutEdges) ×
  {path : NativePath closed polygon ((stem.cutEdges ++ cycle.path.cutEdges) ++ CutPath.reverse stem.cutEdges) //
    PathEndpoints OrientedEdge.start OrientedEdge.finish
      (path.2.val.map (closed.2.val.projectNative (fun row => (closed.1.get row).2.val)))
      (cut.vertexLabels cut.anchor) (cut.vertexLabels cut.anchor) ∧
    path.1.entries = (outgoing.1.entries ++ middle.1.entries) ++
      outgoing.1.entries.reverse.map OrientedOwner.reverse}

/-- Base a saved native chord at the same original cut anchor using one retained positive stem.

The incoming stem is the reversal of the exact outgoing cut and native
owners. Their ordered faces are retained in both traversals, including
any repeated occurrences. The middle path reads the original cached chord.
-/
public def prepareNativeBasedChord (bank : ChordCycleBank word)
    (anchor : bank.anchor = polygon.patch.cut.anchor) (index : Fin word.alphabet.count) :
    NativeBasedChord closed polygon bank index := by
  let cut := polygon.patch.cut
  let coordinate := bank.coordinates index
  let stem := coordinate.stem cut.closed
  let cycle := bank.cycles index
  let edges := (stem.cutEdges ++ cycle.path.cutEdges) ++ CutPath.reverse stem.cutEdges
  let project := VertexSewing.OrientedEdge.map cut.vertexLabels
  let outgoing := prepareNativePath closed polygon stem.cutEdges
    (fun edge member => .inl (coordinate.stem_positive cut.closed edge member))
  let middle := prepareNativeChord closed polygon bank index
  let outward := outgoing.append middle.val
  let path := outward.append outgoing.reverse
  have cycleRead : cycle = coordinate.cycle cut.anchor :=
    (bank.cycles_eq index).trans (congrArg (fun base => coordinate.cycle base) anchor)
  have join := congrArg cut.vertexLabels (congrArg ClosedCutCycle.start cycleRead).symm
  have toward := (SewingProjection.pathEndpoints_map cut.vertexLabels stem.endpoints).castFinish join
  have back := (SewingProjection.pathEndpoints_map cut.vertexLabels
    (CutPath.reverse_endpoints stem.endpoints)).castStart join
  let slot := cut.vertexLabels cycle.start
  have mid : PathEndpoints OrientedEdge.start OrientedEdge.finish (cycle.path.cutEdges.map project) slot slot :=
    Eq.mp (congrArg (fun word => PathEndpoints OrientedEdge.start OrientedEdge.finish word slot slot)
      middle.val.2.property.2) middle.property
  have finished : PathEndpoints OrientedEdge.start OrientedEdge.finish (edges.map project)
      (cut.vertexLabels cut.anchor) (cut.vertexLabels cut.anchor) := by
    unfold edges
    rewrite [Map.map_append, Map.map_append]
    exact (toward.append mid).append back
  exact ⟨outgoing, middle.val, ⟨path, NativePath.endpoints closed polygon path finished,
    (outward.append_entries outgoing.reverse).trans
      (congrArg₂ List.append (outgoing.append_entries middle.val) outgoing.reverse_entries)⟩⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
