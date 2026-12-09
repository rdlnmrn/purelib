module

public import Purelib.Topology.Surface.Cut.ClosedCycles.Spanning.Routes
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Cut.Spanning
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Chain.PathBoundary
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Gaussian.Basic

/-! # Exact handle spanning on a retained complete closed cut -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.CyclePreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_zero)
open Purelib.Algebra.Ring.IntCast (cast_zero)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle triangleEdgeOccurrences)
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Cut.Spanning.CutBoundaryWord.IntegralPairing (SpanningCoordinates)
open Purelib.Topology.Surface.Chord.Spanning
open Purelib.Topology.Surface.Chord.Spanning.CutBoundaryWord.IntegralPairing.SpanningCoordinates (OnChords)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingConnected (SewingForest.SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewingRetraction (Retraction WordRoute wordValue faceValue)
open Purelib.Topology.Surface.Sewing.VertexSewing (OrientedEdge.map)

variable {vertices faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertices}
  {forest : SewingForest faces}

/-- The same cut retracts a closed mesh word and spans its boundary route by the original signed handles.

The witnesses retain the original face retraction, boundary route,
coordinates and integral span. The edge-value law includes every signed
original face correction. Complete pairing makes the physical row zero.
-/
@[expose] def ClosedWalkSpanning (polygon : SewingForest.SinglePolygon forest)
    (cycles : CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor)
    (edges : List (OrientedEdge vertices)) : Prop :=
  ∃ (retraction : Retraction faces polygon.patch.faceIndices polygon.patch.boundary)
    (sourceSupport : CutPath.Supported (polygon.patch.faceIndices.flatMap fun index => (faces index).boundary) edges)
    (route : WordRoute faces polygon.patch.boundary edges)
    (routeSupport : CutPath.Supported
      (polygon.patch.cut.boundary.map (OrientedEdge.map polygon.patch.cut.vertexLabels)) route.path)
    (coordinates : WordCoordinates cycles.1.word.alphabet route.path)
    (span : SpanningCoordinates cycles.2.1.1 coordinates.totals)
    (interpreted : OnChords span cycles.2.2.1.val),
    retraction = Retraction.ofPatch polygon.patch ∧
    route = retraction.word edges sourceSupport ∧
    coordinates = WordCoordinates.build cycles.1.word.alphabet route.path routeSupport ∧
    (∀ column, interpreted.physical column = 0) ∧
    ∀ (value : OrientedEdge vertices → Canonical) (_anti : ∀ edge, value edge.reverse = -value edge),
      let dual := cycles.2.1.2.normal.reduction.dualForward span.coefficients
      wordValue value edges =
        sumFin (fun index : Fin cycles.2.1.2.pivots.length =>
          let pivot := cycles.2.1.2.pivots[index.val]'index.isLt
          ((-dual pivot.2 : Int) : Canonical) * CutCycleChain.edgeValue (cycles.2.2.handle index).1 value +
            ((dual pivot.1 : Int) : Canonical) * CutCycleChain.edgeValue (cycles.2.2.handle index).2 value) +
          faceValue faces value route.correction

namespace WalkSpan

variable {polygon : SewingForest.SinglePolygon forest}
  {cycles : CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor}
  {edges : List (OrientedEdge vertices)}

/-- The interpreted physical coordinate vanishes at each slot of the complete paired alphabet. -/
theorem physical_zero (result : WalkSpan polygon cycles edges) (column : Fin cycles.1.word.alphabet.count) :
    result.interpreted.physical column = 0 :=
  result.interpreted.physical_paired_zero column (cycles.1.oneSided_false column)

/-- The same executable span reads the signed saved handles and the full original face correction. -/
theorem value_eq (result : WalkSpan polygon cycles edges)
    (value : OrientedEdge vertices → Canonical) (anti : ∀ edge, value edge.reverse = -value edge) :
    let dual := cycles.2.1.2.normal.reduction.dualForward result.span.coefficients
    wordValue value edges =
      sumFin (fun index : Fin cycles.2.1.2.pivots.length =>
        let pivot := cycles.2.1.2.pivots[index.val]'index.isLt
        ((-dual pivot.2 : Int) : Canonical) * CutCycleChain.edgeValue (cycles.2.2.handle index).1 value +
          ((dual pivot.1 : Int) : Canonical) * CutCycleChain.edgeValue (cycles.2.2.handle index).2 value) +
        faceValue faces value result.route.correction := by
  have physical : WordCoordinates.combine result.interpreted.physical
      (fun column => value (OrientedEdge.map polygon.patch.cut.vertexLabels
        (cycles.1.word.alphabet.generators column))) = 0 :=
    (sumFin_congr (fun column => by rw [result.physical_zero column, cast_zero, zero_mul])).trans sumFin_zero
  have boundary := (result.coordinates.value_eq value anti).trans (result.interpreted.value_eq value anti)
  rw [physical, add_zero] at boundary
  have handles := cycles.2.2.chain_value_eq_handles result.span.coefficients value anti
  exact (result.route.value_eq value anti).trans
    (congrArg (fun reading : Canonical => reading + faceValue faces value result.route.correction)
      (boundary.trans handles))

/-- Retain the original existential spanning interface for the same complete executable witness. -/
theorem closedWalkSpanning (result : WalkSpan polygon cycles edges) : ClosedWalkSpanning polygon cycles edges :=
  ⟨result.retraction, result.sourceSupport, result.route, result.routeSupport,
    result.coordinates, result.span, result.interpreted, result.retraction_eq, result.route_eq,
    result.coordinates_eq, result.physical_zero, result.value_eq⟩

end WalkSpan

/-- Every closed word supported on the original faces has the exact signed handle decomposition.

The retained retraction uses the original face coverage. Constructive
closed-word spanning takes the saved integral and normal form, and the
actual chord bank interprets its coefficients on the projected paths.
-/
theorem closed_walk_spanning (polygon : SewingForest.SinglePolygon forest)
    (cycles : CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor)
    (unique : (triangleEdgeOccurrences faces).Nodup)
    (nonloop : ∀ edge ∈ triangleEdgeOccurrences faces, edge.start ≠ edge.finish)
    (connected : Nonempty (CornerWalks.VertexConnection faces))
    (edges : List (OrientedEdge vertices)) {anchor : Fin vertices}
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported (triangleEdgeOccurrences faces) edges) :
    ClosedWalkSpanning polygon cycles edges :=
  (prepareWalkSpan polygon cycles unique nonloop connected edges closed supported).closedWalkSpanning

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.CyclePreparation

end
