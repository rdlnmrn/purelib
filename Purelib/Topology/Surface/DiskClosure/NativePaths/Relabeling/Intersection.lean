module

public import Purelib.Topology.Surface.DiskClosure.NativePaths.Relabeling.Values
public import Purelib.Topology.Surface.Cut.ClosedCycles
public import Purelib.Topology.Surface.Sewing.CutIntersection
import Purelib.Topology.Surface.Boundary.BoundaryCoordinates
import Purelib.Topology.Surface.Cut.GeneratorExtension
import Purelib.Topology.Surface.Cut.BoundaryPairs
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Topology.Surface.Chord.Spanning
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.LinearAlgebra.Vector.IntCast

/-! # The original signed chord crossing form as a cochain on relabeled closed faces -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Algebra.FiniteSum.Fin (cast_sum sumFin sumFin_congr)
open Purelib.Algebra.Ring.IntCast (intCast_mul)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.LinearAlgebra (Matrix)
open Purelib.LinearAlgebra.Bilinear
open Purelib.LinearAlgebra.Vector
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Cut
open BoundaryWord (ClosedCutWord CutBoundaryWord)
open Purelib.Topology.Surface.Chord.Spanning.CutBoundaryWord.ChordCycleBank (chain_value_eq_pairing)
open Purelib.Topology.Surface.Sewing
open SewingRetraction (wordValue)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)

/-- Evaluate the original integer pairing in the Gaussian scalar ring. -/
private theorem cast_pairing {n : Nat} (matrix : Matrix.IntegralMatrix n)
    (left right : Purelib.Data.Vector Int n) :
    ((Integral.pairing matrix left right : Int) : Canonical) =
      Integral.pairing matrix (IntCast.castVector left) (IntCast.castVector right) := by
  unfold Integral.pairing Matrix.Basic.bilinear
  simp only [Int.cast_id]
  change ((sumFin (fun i => sumFin (fun j => matrix i j * left i * right j)) : Int) : Canonical) = _
  rewrite [cast_sum]
  apply sumFin_congr
  intro row
  rewrite [cast_sum]
  apply sumFin_congr
  intro column
  rewrite [intCast_mul, intCast_mul, IntCast.castVector_apply, IntCast.castVector_apply]
  rfl

variable {original faceCount count compactCount : Nat} {source : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)} {closed : DiskClosure source words}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest}
  {faces : Fin closed.2.val.attachment.triangles.length → OrientedTriangle compactCount}

/-- Extend the retained paired generator values using the original cut potential. -/
private theorem closed_generator_cochain
    (polygon : SewingConnected.SewingForest.SinglePolygon forest)
    (pairing : {value : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary //
      value.boundary = []})
    {word : CutBoundaryWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
    (same : word = BoundaryWord.ProjectedEdgePairing.boundaryWord pairing.val)
    (paired : ∀ index, word.alphabet.oneSided index = false)
    (weights : Purelib.Data.Vector Int word.alphabet.count)
    (unique : (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces).Nodup) :
    ∃ value : OrientedEdge (original + count) → Canonical,
      (∀ edge, value edge.reverse = -value edge) ∧
      (∀ index : Fin word.alphabet.count, (weights index : Canonical) =
        value ((word.alphabet.generators index).map polygon.patch.cut.vertexLabels)) ∧
      ∀ index, wordValue value (closed.2.val.attachment.indexed.triangulation.faces index).boundary = 0 := by
  cases same
  let readings := IntCast.castVector (K := Canonical) weights
  have cutUnique : ((polygon.patch.cut.triangles.flatMap OrientedTriangle.boundary).map
      (VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels)).Nodup := by
    rewrite [← SewingProjection.triangleBoundaries_map, polygon.patch.cut.triangles_eq, Flatten.flatMap_map]
    exact BoundaryPairs.SewingForest.SinglePolygon.originalEdges_unique polygon unique
  let extension := GeneratorExtension.build polygon.patch.cut pairing.val readings cutUnique (by
    intro index physical
    exact Bool.noConfusion ((paired index).symm.trans physical))
  refine ⟨extension.readings.value, extension.value_reverse cutUnique, ?_, ?_⟩
  · intro index
    exact (IntCast.castVector_apply weights index).symm.trans (extension.generator_readback cutUnique index).symm
  · intro index
    have covered := (Permutation.mem_iff polygon.coverage index).mpr
      (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
    exact extension.face_zero cutUnique index covered

/-- Realize a right chord weight vector by a closed cochain on the corresponding compact incidence.

For every left weight vector, reading the actual relabeled based chords
with this cochain gives their original signed cut-chord intersection.
The cochain closes on each original face by the retained cut potential.
-/
public theorem basedChords_intersection
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (originalLabel : Fin compactCount → Fin (original + count))
    (same : ∀ index, (faces index).map originalLabel = closed.2.val.attachment.indexed.triangulation.faces index)
    (unique : (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces).Nodup)
    (right : Purelib.Data.Vector Int cycles.1.word.alphabet.count) :
    ∃ value : OrientedEdge compactCount → Canonical,
      (∀ edge, value edge.reverse = -value edge) ∧
      (∀ face, wordValue value (faces face).boundary = 0) ∧
      ∀ left : Purelib.Data.Vector Int cycles.1.word.alphabet.count,
        let bank := cycles.2.2.1
        WordCoordinates.combine left (fun index =>
          let chord := prepareNativeBasedChord closed polygon bank.val bank.property index
          wordValue value (chord.2.2.val.1.wordOnFaces faces)) =
          (bank.val.intersection left right : Canonical) := by
  obtain ⟨ambientValue, anti, generators, faceZero⟩ :=
    closed_generator_cochain polygon cycles.1.1 cycles.1.word_eq cycles.1.oneSided_false right unique
  let value := fun edge : OrientedEdge compactCount => ambientValue (edge.map originalLabel)
  refine ⟨value, fun edge => anti (edge.map originalLabel), ?_, ?_⟩
  · intro face
    exact (wordOnFaces_face_value originalLabel same ambientValue face).trans (faceZero face)
  · intro left
    let bank := cycles.2.2.1
    let integral := cycles.2.1.1
    have readbacks := chain_value_eq_pairing bank.val integral cycles.1.oneSided_false left ambientValue anti
      (IntCast.castVector right) (fun index => (IntCast.castVector_apply right index).trans (generators index))
    calc
      _ = WordCoordinates.combine left
          (fun index => wordValue ambientValue (bank.val.cycles index).path.surfaceEdges) :=
        sumFin_congr (fun index => congrArg ((left index : Canonical) * ·)
          (basedChord_wordOnFaces_value bank.val bank.property index originalLabel same ambientValue anti))
      _ = Integral.pairing integral.paired (IntCast.castVector left) (IntCast.castVector right) := readbacks
      _ = (bank.val.intersection left right : Canonical) :=
        (cast_pairing integral.paired left right).symm.trans
          (congrArg (fun result : Int => (result : Canonical))
            (bank.val.intersection_eq_pairing integral left right).symm)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
