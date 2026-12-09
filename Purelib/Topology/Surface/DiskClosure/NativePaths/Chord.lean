module

public import Purelib.Topology.Surface.DiskClosure.NativePaths
public import Purelib.Topology.Surface.Sewing.ChordCycleBank
public import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Chord.SourceBanks

/-! # Native closed paths of the actual capped cut's original chord coordinates -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Cut.BoundaryWord (CutBoundaryWord)
open Purelib.Topology.Surface.Chord.SourceBanks
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {original faceCount count : Nat} {source : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)} (closed : DiskClosure source words)
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  (polygon : SewingConnected.SewingForest.SinglePolygon forest)
  {word : CutBoundaryWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}

/-- Decode the retained original chord traversal into its finite or disk source faces.

The same cached chord closes at its original projected first vertex.
Every signed occurrence retains its exact original cut position and the
native owner of both ordered corners.
-/
public def prepareNativeChord (bank : ChordCycleBank word) (index : Fin word.alphabet.count) :
    let cycle := bank.cycles index
    let anchor := polygon.patch.cut.vertexLabels cycle.start
    {path : NativePath closed polygon cycle.path.cutEdges //
      PathEndpoints OrientedEdge.start OrientedEdge.finish
        (path.2.val.map (closed.2.val.projectNative (fun row => (closed.1.get row).2.val))) anchor anchor} := by
  let cycle := bank.cycles index
  let native := prepareNativePath closed polygon cycle.path.cutEdges
    (fun edge member => .inl (cycle_positive bank index edge member))
  let label := polygon.patch.cut.vertexLabels cycle.start
  have endpoints := Eq.mp (congrArg (fun edges =>
    PathEndpoints OrientedEdge.start OrientedEdge.finish edges label label) cycle.path.projection_eq) cycle.closed
  exact ⟨native, NativePath.endpoints closed polygon native endpoints⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
