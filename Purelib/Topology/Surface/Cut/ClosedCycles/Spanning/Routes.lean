module

public import Purelib.Topology.Surface.Cut.ClosedCycles.HandleValues
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Surface.Cut.BoundaryPairs
import Purelib.Topology.Surface.Cut.Spanning
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.List.Permutation
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Executable span coordinates on the original closed-cut walk -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.CyclePreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Purelib.Algebra.Ring.IntCast (cast_zero)
open Purelib.Data.List
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle triangleEdgeOccurrences)
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Cut.Spanning.CutBoundaryWord.IntegralPairing
  (SpanningCoordinates spanningOfAnnihilation)
open Purelib.Topology.Surface.Cut.Spanning.SewingForest.SinglePolygon (closed_spanning_exists)
open Purelib.Topology.Surface.Chord.Spanning.CutBoundaryWord.IntegralPairing.SpanningCoordinates (OnChords onChords)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingConnected (SewingForest.SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewingRetraction (Retraction WordRoute)
open Purelib.Topology.Surface.Sewing.VertexSewing (OrientedEdge.map)

variable {vertices faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertices}
  {forest : SewingForest faces}

/-- Compute the original closed span using its exact saved word and normal form.

The existing spanning result certifies the kernel test. Only the original
finite row solver constructs the executable coefficients.
-/
private def boundarySpan (polygon : SewingForest.SinglePolygon forest)
    (cycles : CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor)
    (unique : (triangleEdgeOccurrences faces).Nodup)
    (nonloop : ∀ edge ∈ triangleEdgeOccurrences faces, edge.start ≠ edge.finish)
    (connected : Nonempty (CornerWalks.VertexConnection faces))
    {edges : List (OrientedEdge vertices)} {anchor : Fin vertices}
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported polygon.patch.boundary edges)
    (coordinates : WordCoordinates cycles.1.word.alphabet edges) :
    SpanningCoordinates cycles.2.1.1 coordinates.totals :=
  spanningOfAnnihilation cycles.2.1.1 cycles.2.1.2.normal coordinates.totals (by
    intro values _physical kernel
    obtain ⟨connection⟩ := connected
    obtain ⟨span⟩ := closed_spanning_exists polygon unique nonloop connection cycles.1.pairing cycles.1.word
      cycles.1.word_eq cycles.2.1.1 cycles.2.1.2.normal coordinates closed supported
    have physical_zero (index : Fin cycles.1.word.alphabet.count) : span.physical index = 0 := by
      rw [span.physical_eq, cycles.1.oneSided_false index]
      rfl
    have physical : WordCoordinates.combine span.physical values = 0 :=
      (sumFin_congr (fun index => by rw [physical_zero index, cast_zero, zero_mul])).trans sumFin_zero
    have paired : WordCoordinates.combine span.coefficients
        (fun index => WordCoordinates.combine (cycles.2.1.1.paired index) values) = 0 :=
      (sumFin_congr (fun index => by
        dsimp only
        rw [kernel index (cycles.1.oneSided_false index), mul_zero])).trans sumFin_zero
    rw [span.value_eq, physical, paired]
    rfl)

set_option genInjectivity false in
/-- The original retraction, route, and executable integral span of a closed mesh walk.

Both the span and its chord interpretation retain the same saved normal
form and actual chord geometry. The route keeps the ordered original
signed face correction.
-/
structure WalkSpan (polygon : SewingForest.SinglePolygon forest)
    (cycles : CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor)
    (edges : List (OrientedEdge vertices)) where
  /-- Original face retraction of the supplied cut polygon. -/
  retraction : Retraction faces polygon.patch.faceIndices polygon.patch.boundary
  /-- The retraction is the one prepared from the saved patch. -/
  retraction_eq : retraction = Retraction.ofPatch polygon.patch
  /-- The original word is supported on the actual ordered patch-face bank. -/
  sourceSupport : CutPath.Supported (polygon.patch.faceIndices.flatMap fun index => (faces index).boundary) edges
  /-- The original supported route with its complete signed face correction. -/
  route : WordRoute faces polygon.patch.boundary edges
  /-- The route uses the saved retraction and original word. -/
  route_eq : route = retraction.word edges sourceSupport
  /-- The retained route is supported on the actual projected cut edges. -/
  routeSupport : CutPath.Supported
    (polygon.patch.cut.boundary.map (OrientedEdge.map polygon.patch.cut.vertexLabels)) route.path
  /-- Original ordered coordinates of the retracted boundary walk. -/
  coordinates : WordCoordinates cycles.1.word.alphabet route.path
  /-- The coordinates use this exact route and its same projected support. -/
  coordinates_eq : coordinates = WordCoordinates.build cycles.1.word.alphabet route.path routeSupport
  /-- Constructive integer coefficients on the actual paired rows. -/
  span : SpanningCoordinates cycles.2.1.1 coordinates.totals
  /-- The selected coefficients interpreted on the retained concrete chord bank. -/
  interpreted : OnChords span cycles.2.2.1.val

constructive_injectivity WalkSpan

/-- Prepare the signed-walk span from the original retained polygon and cycle realization. -/
def prepareWalkSpan (polygon : SewingForest.SinglePolygon forest)
    (cycles : CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor)
    (unique : (triangleEdgeOccurrences faces).Nodup)
    (nonloop : ∀ edge ∈ triangleEdgeOccurrences faces, edge.start ≠ edge.finish)
    (connected : Nonempty (CornerWalks.VertexConnection faces))
    (edges : List (OrientedEdge vertices)) {anchor : Fin vertices}
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported (triangleEdgeOccurrences faces) edges) :
    WalkSpan polygon cycles edges :=
  let retraction := Retraction.ofPatch polygon.patch
  have sourceSupport : CutPath.Supported
      (polygon.patch.faceIndices.flatMap fun index => (faces index).boundary) edges :=
    CutPath.supported_mono supported (fun edge member =>
      (Permutation.mem_iff (BoundaryPairs.SewingForest.SinglePolygon.originalEdges_coverage polygon) edge).mpr member)
  let route := retraction.word edges sourceSupport
  have routeSupport : CutPath.Supported
      (polygon.patch.cut.boundary.map (OrientedEdge.map polygon.patch.cut.vertexLabels)) route.path :=
    (congrArg (fun ambient => CutPath.Supported ambient route.path) polygon.patch.cut.boundary_eq).mpr route.supported
  let coordinates := WordCoordinates.build cycles.1.word.alphabet route.path routeSupport
  let span := boundarySpan polygon cycles unique nonloop connected (route.endpoints closed) route.supported coordinates
  ⟨retraction, rfl, sourceSupport, route, rfl, routeSupport, coordinates, rfl, span, onChords span cycles.2.2.1.val⟩

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.CyclePreparation

end
