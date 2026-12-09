module
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Alternating.NormalForm.Spanning
import Purelib.LinearAlgebra.Alternating.NormalForm.Intersection
import Purelib.LinearAlgebra.Alternating.Reduction.Dual
import Purelib.LinearAlgebra.Bilinear.Integral
import Purelib.LinearAlgebra.Vector.IntCast
import Purelib.Topology.Surface.Sewing.CutCycleChains

public import Purelib.Curves.Superelliptic.Topology.Cells.Sewing.Cycles
public import Purelib.Topology.Surface.Chord.Spanning
import Purelib.Curves.Superelliptic.Topology.Cells.Sewing
import Purelib.Curves.Superelliptic.Topology.Cells.Triangles
import Purelib.Topology.Surface.Boundary.BoundaryCoordinates
import Purelib.Topology.Surface.Cut.Spanning
import Purelib.Topology.Surface.Cut.BoundaryPairs
import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Chord.PairChordCoverage
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Permutation
import Purelib.Data.Gaussian.Basic

/-!
# Spanning actual closed mesh words by the same retained chord chains

Boundary-supported words use the original integral span and its explicit
physical correction. General triangle-incidence words first use the same
saved polygon assembly's original retraction, retaining its ordered route
and every signed original face correction. All existence statements stay
in Prop, including use of the original vertex-star connection existence.
-/

namespace Purelib.Curves.Superelliptic.Curve.CellPreparation.TrianglePairs.Triangles.Sewing.Normalization.Cycles

open Purelib
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon.Stokes (OrientedEdge triangleEdgeOccurrences)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Cut.Spanning.CutBoundaryWord.IntegralPairing (SpanningCoordinates)
open Purelib.Topology.Surface.Cut.Spanning.SewingForest.SinglePolygon (closed_spanning_exists)
open Purelib.Topology.Surface.Chord.PairChordCoverage.ProjectedEdgePairing (oneSided_false_of_boundary_nil)
open Purelib.Topology.Surface.Chord.Spanning
open Purelib.Topology.Surface.Chord.Spanning.CutBoundaryWord.IntegralPairing.SpanningCoordinates (OnChords onChords)
open Purelib.Topology.Surface.Sewing.SewingRetraction (Retraction WordRoute wordValue faceValue)
open Purelib.Topology.Surface.Sewing.VertexSewing

variable {sheets : Nat} {curve : Curve sheets} {prepared : curve.CellPreparation}
  {pairs : prepared.TrianglePairs} {triangles : pairs.Triangles} {sewn : triangles.Sewing}
  {normalized : sewn.Normalization}

public section

/-- The original chord span, physical correction and value law of a retained boundary word. -/
@[expose] def BoundarySpanning (cycles : normalized.Cycles)
    {edges : List (OrientedEdge prepared.triangleVertexCount)}
    (coordinates : WordCoordinates normalized.word.alphabet edges) : Prop :=
    ∃ (span : SpanningCoordinates normalized.integral coordinates.totals)
      (interpreted : OnChords span cycles.geometry.bank),
      (∀ column, interpreted.physical column = 0) ∧
      ∀ (value : OrientedEdge prepared.triangleVertexCount → Canonical)
        (_anti : ∀ edge, value edge.reverse = -value edge),
        wordValue value edges = CutCycleChain.edgeValue interpreted.chain value +
          WordCoordinates.combine interpreted.physical
            (fun column => value (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels
              (normalized.word.alphabet.generators column)))

/-- Every same-boundary supported closed word has original chord-span witnesses on the saved cycle bank.

The physical correction is retained as its original vector and proved zero
from the actual empty boundary. The value identity still displays it;
no face correction or analytic vanishing law is silently removed.
-/
theorem boundary_spanning (cycles : normalized.Cycles)
    {edges : List (OrientedEdge prepared.triangleVertexCount)} {anchor : Fin prepared.triangleVertexCount}
    (coordinates : WordCoordinates normalized.word.alphabet edges)
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported sewn.polygon.patch.boundary edges) :
    BoundarySpanning cycles coordinates := by
  obtain ⟨connected⟩ := triangles.vertex_connection
  have nonloop := BoundaryPairs.triangleEdgeOccurrences_nonloop
    (fun index => (triangles.get index).val)
    (fun index => ⟨triangles.nonloop index 0, triangles.nonloop index 1, triangles.nonloop index 2⟩)
  obtain ⟨span⟩ := closed_spanning_exists sewn.polygon triangles.edgeOccurrences_nodup nonloop connected
    sewn.pairing normalized.word normalized.word_eq normalized.integral normalized.normal.normal
    coordinates closed supported
  let interpreted := onChords span cycles.geometry.bank
  refine ⟨span, interpreted, ?_, ?_⟩
  · intro column
    exact interpreted.physical_paired_zero column
      (oneSided_false_of_boundary_nil sewn.pairing sewn.boundary_eq_nil normalized.word normalized.word_eq column)
  · intro value anti
    exact (coordinates.value_eq value anti).trans (interpreted.value_eq value anti)

/-- The original ordered retraction, chord span and signed face correction of a retained mesh word. -/
@[expose] def ClosedWalkSpanning (cycles : normalized.Cycles)
    (edges : List (OrientedEdge prepared.triangleVertexCount)) : Prop :=
    ∃ (retraction : Retraction (fun index => (triangles.get index).val)
        sewn.polygon.patch.faceIndices sewn.polygon.patch.boundary)
      (sourceSupport : CutPath.Supported
        (sewn.polygon.patch.faceIndices.flatMap (fun index => (triangles.get index).val.boundary)) edges)
      (route : WordRoute (fun index => (triangles.get index).val) sewn.polygon.patch.boundary edges)
      (routeSupport : CutPath.Supported
        (sewn.polygon.patch.cut.boundary.map (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels)) route.path)
      (coordinates : WordCoordinates normalized.word.alphabet route.path)
      (span : SpanningCoordinates normalized.integral coordinates.totals)
      (interpreted : OnChords span cycles.geometry.bank),
      retraction = Retraction.ofPatch sewn.polygon.patch ∧
      route = retraction.word edges sourceSupport ∧
      coordinates = WordCoordinates.build normalized.word.alphabet route.path routeSupport ∧
      (∀ column, interpreted.physical column = 0) ∧
      ∀ (value : OrientedEdge prepared.triangleVertexCount → Canonical)
        (_anti : ∀ edge, value edge.reverse = -value edge),
        wordValue value edges = (CutCycleChain.edgeValue interpreted.chain value +
          WordCoordinates.combine interpreted.physical
            (fun column => value (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels
              (normalized.word.alphabet.generators column)))) +
          faceValue (fun index => (triangles.get index).val) value route.correction

/-- Every closed word in the actual original triangle bank has the retained retraction and chord decomposition.

The original retraction, route and signed coordinates are constructed once
and returned with their exact defining identities. The full signed face
correction remains in the value law for arbitrary antisymmetric readings.
-/
theorem closed_walk_spanning (cycles : normalized.Cycles)
    (edges : List (OrientedEdge prepared.triangleVertexCount)) {anchor : Fin prepared.triangleVertexCount}
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported (triangleEdgeOccurrences (fun index => (triangles.get index).val)) edges) :
    ClosedWalkSpanning cycles edges := by
  let retraction := Retraction.ofPatch sewn.polygon.patch
  have sourceSupport : CutPath.Supported
      (sewn.polygon.patch.faceIndices.flatMap (fun index => (triangles.get index).val.boundary)) edges :=
    CutPath.supported_mono supported (fun edge member =>
      (Permutation.mem_iff (BoundaryPairs.SewingForest.SinglePolygon.originalEdges_coverage sewn.polygon) edge).mpr
        member)
  let route := retraction.word edges sourceSupport
  have routeSupport : CutPath.Supported
      (sewn.polygon.patch.cut.boundary.map (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels)) route.path :=
    (congrArg (fun ambient => CutPath.Supported ambient route.path) sewn.polygon.patch.cut.boundary_eq).mpr
      route.supported
  let coordinates := WordCoordinates.build normalized.word.alphabet route.path routeSupport
  obtain ⟨span, interpreted, physicalZero, valueEq⟩ := cycles.boundary_spanning coordinates
    (route.endpoints closed) route.supported
  refine ⟨retraction, sourceSupport, route, routeSupport, coordinates, span, interpreted,
    rfl, rfl, rfl, physicalZero, ?_⟩
  intro value anti
  exact (route.value_eq value anti).trans
    (congrArg (fun reading : Canonical =>
      reading + faceValue (fun index => (triangles.get index).val) value route.correction) (valueEq value anti))

section

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr_size)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.Vector
open Purelib.LinearAlgebra.Alternating.Handle.Basic (PivotIndices)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Chord.Spanning.CutBoundaryWord.ChordCycleBank
  (chain_value_eq_pairing retained_chain_value)

/-- The saved first handle has the same component bank and original oriented normal weights. -/
private theorem first_chain_eq (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :
    cycles.first index = ⟨normalized.word.alphabet.count, cycles.geometry.bank.cycles,
      normalized.normal.normal.firstWeights (normalized.pivot index)⟩ := by
  have saved := (cycles.first_eq index).trans
    (congrArg CutCycleChains.CutCycleChain.negate (cycles.row_eq (normalized.pivot index).2))
  apply saved.trans
  apply congrArg (fun weights : Data.Vector Int normalized.word.alphabet.count =>
    (⟨normalized.word.alphabet.count, cycles.geometry.bank.cycles, weights⟩ :
      CutCycleChains.CutCycleChain sewn.polygon.patch.cut.vertexLabels
        (sewn.polygon.patch.cut.boundary.map (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels))))
  apply vector_ext
  intro column
  exact ((vectorOfFn_apply _ column).trans
    (congrArg (fun weight : Int => -weight)
      (congrArg (fun matrix => matrix (normalized.pivot index).2 column) cycles.weights_eq))).trans
        (vectorOfFn_apply _ column).symm

/-- The saved second handle has the same component bank and original first normal row. -/
private theorem last_chain_eq (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :
    cycles.last index = ⟨normalized.word.alphabet.count, cycles.geometry.bank.cycles,
      normalized.normal.normal.lastWeights (normalized.pivot index)⟩ :=
  ((cycles.last_eq index).trans (cycles.row_eq (normalized.pivot index).1)).trans
    (congrArg (fun weights : Data.Vector Int normalized.word.alphabet.count =>
      (⟨normalized.word.alphabet.count, cycles.geometry.bank.cycles, weights⟩ :
        CutCycleChains.CutCycleChain sewn.polygon.patch.cut.vertexLabels
          (sewn.polygon.patch.cut.boundary.map (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels))))
      (congrArg (fun matrix => matrix (normalized.pivot index).1) cycles.weights_eq))

/-- Equal original list positions read the same retained pivot through the saved genus bound. -/
private theorem pivot_read {normalized : sewn.Normalization}
    (original : Fin normalized.normal.pivots.length) (index : Fin curve.genusCertificate.genus)
    (same : original.val = index.val) :
    normalized.normal.pivots[original.val]'original.isLt = normalized.pivot index := by
  have indexEq : original = Fin.cast normalized.handles_eq_genus.symm index := Fin.ext same
  cases indexEq
  rfl

/-- The complete dual coordinate vector and oriented genus-handle readings of one chord combination. -/
private def HandleValues (cycles : normalized.Cycles)
    (weights : Data.Vector Int normalized.word.alphabet.count) : Prop :=
    ∃ (dual : Data.Vector Int normalized.word.alphabet.count)
      (first last : Data.Vector Int curve.genusCertificate.genus),
      dual = normalized.normal.normal.reduction.dualForward weights ∧
      (∀ index, first index = -dual (normalized.pivot index).2) ∧
      (∀ index, last index = dual (normalized.pivot index).1) ∧
      ∀ (value : OrientedEdge prepared.triangleVertexCount → Canonical)
        (_anti : ∀ edge, value edge.reverse = -value edge),
        WordCoordinates.combine weights (fun column => wordValue value
          (cycles.geometry.bank.cycles column).path.surfaceEdges) =
          sumFin (fun index : Fin curve.genusCertificate.genus =>
            (first index : Canonical) * CutCycleChain.edgeValue (cycles.first index) value +
            (last index : Canonical) * CutCycleChain.edgeValue (cycles.last index) value)

/-- Read any original chord coefficient vector in the same retained oriented handle chains. -/
private theorem chain_handle_values (cycles : normalized.Cycles)
    (weights : Data.Vector Int normalized.word.alphabet.count) :
    HandleValues cycles weights := by
  let dual := normalized.normal.normal.reduction.dualForward weights
  let first := vectorOfFn (n := curve.genusCertificate.genus) fun index => -dual (normalized.pivot index).2
  let last := vectorOfFn (n := curve.genusCertificate.genus) fun index => dual (normalized.pivot index).1
  refine ⟨dual, first, last, rfl, vectorOfFn_apply _, vectorOfFn_apply _, ?_⟩
  intro value anti
  let readings := vectorOfFn (n := normalized.word.alphabet.count) fun column =>
    value (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels (normalized.word.alphabet.generators column))
  have readingsEq := vectorOfFn_apply (fun column =>
    value (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels (normalized.word.alphabet.generators column)))
  have paired := oneSided_false_of_boundary_nil sewn.pairing sewn.boundary_eq_nil
    normalized.word normalized.word_eq
  have rawRead := chain_value_eq_pairing
    cycles.geometry.bank normalized.integral paired weights value anti readings readingsEq
  have handleRead := normalized.normal.normal.pairing_integer_handles weights readings
  have indexed :
      sumFin (fun original : Fin normalized.normal.pivots.length =>
        let pair := normalized.normal.pivots[original.val]'original.isLt
        ((-(dual pair.2) : Int) : Canonical) *
            Bilinear.Integral.pairing normalized.integral.paired (IntCast.castVector
              (normalized.normal.normal.firstWeights pair)) readings +
        ((dual pair.1 : Int) : Canonical) *
            Bilinear.Integral.pairing normalized.integral.paired (IntCast.castVector
              (normalized.normal.normal.lastWeights pair)) readings) =
      sumFin (fun index : Fin curve.genusCertificate.genus =>
        (first index : Canonical) * CutCycleChain.edgeValue (cycles.first index) value +
        (last index : Canonical) * CutCycleChain.edgeValue (cycles.last index) value) := by
    apply sumFin_congr_size normalized.handles_eq_genus _ _
    intro original index same
    let pair : PivotIndices normalized.word.alphabet.count :=
      normalized.normal.pivots[original.val]'original.isLt
    have pairEq : pair = normalized.pivot index := pivot_read original index same
    have firstCoefficient : first index = -dual (normalized.pivot index).2 := vectorOfFn_apply _ index
    have lastCoefficient : last index = dual (normalized.pivot index).1 := vectorOfFn_apply _ index
    have firstRead := retained_chain_value
      cycles.geometry.bank normalized.integral paired (cycles.first index)
      (normalized.normal.normal.firstWeights (normalized.pivot index)) (first_chain_eq cycles index)
      value anti readings readingsEq
    have lastRead := retained_chain_value
      cycles.geometry.bank normalized.integral paired (cycles.last index)
      (normalized.normal.normal.lastWeights (normalized.pivot index)) (last_chain_eq cycles index)
      value anti readings readingsEq
    have firstScalar : ((-(dual pair.2) : Int) : Canonical) = (first index : Canonical) :=
      (congrArg (fun slot : PivotIndices normalized.word.alphabet.count =>
        ((-(dual slot.2) : Int) : Canonical)) pairEq).trans
          (congrArg (fun coefficient : Int => (coefficient : Canonical)) firstCoefficient.symm)
    have lastScalar : ((dual pair.1 : Int) : Canonical) = (last index : Canonical) :=
      (congrArg (fun slot : PivotIndices normalized.word.alphabet.count =>
        ((dual slot.1 : Int) : Canonical)) pairEq).trans
          (congrArg (fun coefficient : Int => (coefficient : Canonical)) lastCoefficient.symm)
    have firstValue : Bilinear.Integral.pairing normalized.integral.paired
        (IntCast.castVector (normalized.normal.normal.firstWeights pair)) readings =
          CutCycleChain.edgeValue (cycles.first index) value :=
      (congrArg (fun slot : PivotIndices normalized.word.alphabet.count =>
        Bilinear.Integral.pairing normalized.integral.paired
          (IntCast.castVector (normalized.normal.normal.firstWeights slot)) readings) pairEq).trans firstRead.symm
    have lastValue : Bilinear.Integral.pairing normalized.integral.paired
        (IntCast.castVector (normalized.normal.normal.lastWeights pair)) readings =
          CutCycleChain.edgeValue (cycles.last index) value :=
      (congrArg (fun slot : PivotIndices normalized.word.alphabet.count =>
        Bilinear.Integral.pairing normalized.integral.paired
          (IntCast.castVector (normalized.normal.normal.lastWeights slot)) readings) pairEq).trans lastRead.symm
    exact congrArg₂ (· + ·) (congrArg₂ (· * ·) firstScalar firstValue)
      (congrArg₂ (· * ·) lastScalar lastValue)
  exact rawRead.trans (handleRead.trans indexed)

/-- The original boundary span and its complete oriented integer coefficients on the saved genus handles. -/
@[expose] def BoundaryHandleSpanning (cycles : normalized.Cycles)
    {edges : List (OrientedEdge prepared.triangleVertexCount)}
    (coordinates : WordCoordinates normalized.word.alphabet edges) : Prop :=
    ∃ (span : SpanningCoordinates normalized.integral coordinates.totals)
      (interpreted : OnChords span cycles.geometry.bank)
      (dual : Data.Vector Int normalized.word.alphabet.count)
      (first last : Data.Vector Int curve.genusCertificate.genus),
      dual = normalized.normal.normal.reduction.dualForward span.coefficients ∧
      (∀ index, first index = -dual (normalized.pivot index).2) ∧
      (∀ index, last index = dual (normalized.pivot index).1) ∧
      (∀ column, interpreted.physical column = 0) ∧
      ∀ (value : OrientedEdge prepared.triangleVertexCount → Canonical)
        (_anti : ∀ edge, value edge.reverse = -value edge),
        wordValue value edges =
          sumFin (fun index : Fin curve.genusCertificate.genus =>
            (first index : Canonical) * CutCycleChain.edgeValue (cycles.first index) value +
            (last index : Canonical) * CutCycleChain.edgeValue (cycles.last index) value) +
          WordCoordinates.combine interpreted.physical
            (fun column => value (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels
              (normalized.word.alphabet.generators column)))

/-- Every supported closed boundary word evaluates in the actual retained genus handles.

The complete dual coordinate vector and both integer handle coefficient
vectors are retained witnesses. The original corrected physical vector is
still present and is separately proved zero. Only its paired reading is
replaced by the same signed first/last saved chain readings.
-/
theorem boundary_handle_spanning (cycles : normalized.Cycles)
    {edges : List (OrientedEdge prepared.triangleVertexCount)} {anchor : Fin prepared.triangleVertexCount}
    (coordinates : WordCoordinates normalized.word.alphabet edges)
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported sewn.polygon.patch.boundary edges) :
    BoundaryHandleSpanning cycles coordinates := by
  obtain ⟨span, interpreted, physicalZero, original⟩ := cycles.boundary_spanning coordinates closed supported
  obtain ⟨dual, first, last, dualEq, firstEq, lastEq, readings⟩ := cycles.chain_handle_values span.coefficients
  refine ⟨span, interpreted, dual, first, last, dualEq, firstEq, lastEq, physicalZero, ?_⟩
  intro value anti
  apply (original value anti).trans
  apply congrArg (fun reading : Canonical => reading + WordCoordinates.combine interpreted.physical
    (fun column => value (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels
      (normalized.word.alphabet.generators column))))
  exact readings value anti

/-- The original mesh retraction and genus-handle readings with their full signed face correction. -/
@[expose] def ClosedWalkHandleSpanning (cycles : normalized.Cycles)
    (edges : List (OrientedEdge prepared.triangleVertexCount)) : Prop :=
    ∃ (retraction : Retraction (fun index => (triangles.get index).val)
        sewn.polygon.patch.faceIndices sewn.polygon.patch.boundary)
      (sourceSupport : CutPath.Supported
        (sewn.polygon.patch.faceIndices.flatMap (fun index => (triangles.get index).val.boundary)) edges)
      (route : WordRoute (fun index => (triangles.get index).val) sewn.polygon.patch.boundary edges)
      (routeSupport : CutPath.Supported
        (sewn.polygon.patch.cut.boundary.map (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels)) route.path)
      (coordinates : WordCoordinates normalized.word.alphabet route.path)
      (span : SpanningCoordinates normalized.integral coordinates.totals)
      (interpreted : OnChords span cycles.geometry.bank)
      (dual : Data.Vector Int normalized.word.alphabet.count)
      (first last : Data.Vector Int curve.genusCertificate.genus),
      retraction = Retraction.ofPatch sewn.polygon.patch ∧
      route = retraction.word edges sourceSupport ∧
      coordinates = WordCoordinates.build normalized.word.alphabet route.path routeSupport ∧
      dual = normalized.normal.normal.reduction.dualForward span.coefficients ∧
      (∀ index, first index = -dual (normalized.pivot index).2) ∧
      (∀ index, last index = dual (normalized.pivot index).1) ∧
      (∀ column, interpreted.physical column = 0) ∧
      ∀ (value : OrientedEdge prepared.triangleVertexCount → Canonical)
        (_anti : ∀ edge, value edge.reverse = -value edge),
        wordValue value edges =
          (sumFin (fun index : Fin curve.genusCertificate.genus =>
            (first index : Canonical) * CutCycleChain.edgeValue (cycles.first index) value +
            (last index : Canonical) * CutCycleChain.edgeValue (cycles.last index) value) +
          WordCoordinates.combine interpreted.physical
            (fun column => value (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels
              (normalized.word.alphabet.generators column)))) +
          faceValue (fun index => (triangles.get index).val) value route.correction

/-- Every actual closed mesh word evaluates in the same genus handles with its full original face correction.

The original boundary route and chord span are reused once. The same
signed original face indices remain in the value identity; their reading
is not set to zero without a separately established triangle law.
-/
theorem closed_walk_handle_spanning (cycles : normalized.Cycles)
    (edges : List (OrientedEdge prepared.triangleVertexCount)) {anchor : Fin prepared.triangleVertexCount}
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    (supported : CutPath.Supported (triangleEdgeOccurrences (fun index => (triangles.get index).val)) edges) :
    ClosedWalkHandleSpanning cycles edges := by
  obtain ⟨retraction, sourceSupport, route, routeSupport, coordinates, span, interpreted,
    retractionEq, routeEq, coordinatesEq, physicalZero, original⟩ :=
      cycles.closed_walk_spanning edges closed supported
  obtain ⟨dual, first, last, dualEq, firstEq, lastEq, readings⟩ := cycles.chain_handle_values span.coefficients
  refine ⟨retraction, sourceSupport, route, routeSupport, coordinates, span, interpreted,
    dual, first, last, retractionEq, routeEq, coordinatesEq, dualEq, firstEq, lastEq, physicalZero, ?_⟩
  intro value anti
  apply (original value anti).trans
  apply congrArg (fun reading : Canonical =>
    (reading + WordCoordinates.combine interpreted.physical
      (fun column => value (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels
        (normalized.word.alphabet.generators column)))) +
      faceValue (fun index => (triangles.get index).val) value route.correction)
  exact readings value anti

end

end

end Purelib.Curves.Superelliptic.Curve.CellPreparation.TrianglePairs.Triangles.Sewing.Normalization.Cycles
