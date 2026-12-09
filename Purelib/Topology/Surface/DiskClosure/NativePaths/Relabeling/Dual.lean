module

public import Purelib.Topology.Surface.DiskClosure.NativePaths.Relabeling.Intersection
public import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.Relabeling.Dual
public import Purelib.LinearAlgebra.Alternating.NormalForm.Intersection
import Purelib.Topology.Surface.Cut.BoundaryPairs.Closed
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Algebra.FiniteSum.Fin

/-! # Dual cycles of the original signed native cut chords -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Boundary.BoundaryCoordinates (WordCoordinates)
open Purelib.Topology.Surface.Cut
open BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation

variable {original faceCount count compactCount : Nat} {source : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)} {closed : DiskClosure source words}
  {compact : Triangulation compactCount closed.2.val.attachment.triangles.length}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest}

/-- Distinctness of the original three vertices follows from closed directed occurrence uniqueness. -/
private theorem original_distinct
    (unique : (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces).Nodup) :
    Corner.DistinctFaces closed.2.val.attachment.indexed.triangulation := by
  intro face
  let ambient := closed.2.val.attachment.indexed.triangulation
  have nonloop (side : Fin 3) :=
    BoundaryPairs.SewingForest.SinglePolygon.occurrence_nonloop ambient closed.2.property unique
      ((ambient.faces face).edge side)
      ((triangleEdgeOccurrences_mem_iff ambient.faces _).mpr ⟨face, side, rfl⟩)
  exact ⟨nonloop 0, nonloop 1, nonloop 2⟩

/-- Every exact compact relabeling of the closed directed face bank has distinct face vertices. -/
private theorem compactFaces_distinct
    (originalLabel : Fin compactCount → Fin (original + count))
    (same : ∀ index,
      (compact.faces index).map originalLabel = closed.2.val.attachment.indexed.triangulation.faces index)
    (unique : (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces).Nodup) :
    Corner.DistinctFaces compact := by
  intro face
  have read := same face
  have first := congrArg OrientedTriangle.first read
  have second := congrArg OrientedTriangle.second read
  have third := congrArg OrientedTriangle.third read
  have distinct := original_distinct (closed := closed) unique face
  exact ⟨fun equal => distinct.1 (first.symm.trans ((congrArg originalLabel equal).trans second)),
    fun equal => distinct.2.1 (second.symm.trans ((congrArg originalLabel equal).trans third)),
    fun equal => distinct.2.2 (third.symm.trans ((congrArg originalLabel equal).trans first))⟩

/-- Realize the right cut-chord row by a cycle on the dual edges of the exact compact incidence.

The original compact mesh supplies the two bounded incidence tables.
The dual boundary vanishes at every face. Each left native based chord
crosses the slots at its saved ordered source sides, giving the original
signed cut pairing with the right row.
-/
public theorem basedChords_dualIntersection
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (compactClosed : compact.boundary = [])
    (originalLabel : Fin compactCount → Fin (original + count))
    (same : ∀ index,
      (compact.faces index).map originalLabel = closed.2.val.attachment.indexed.triangulation.faces index)
    (unique : (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces).Nodup)
    (right : Purelib.Data.Vector Int cycles.1.word.alphabet.count) :
    ∃ incidence : {gluing : Gluing compact // Incidence gluing},
    ∃ weights : Fin compact.internalEdges.length → Canonical,
      (∀ face, incidence.property.dualBoundary weights face = 0) ∧
      ∀ left : Purelib.Data.Vector Int cycles.1.word.alphabet.count,
        let bank := cycles.2.2.1
        WordCoordinates.combine left (fun index =>
          let chord := prepareNativeBasedChord closed polygon bank.val bank.property index
          chord.2.2.val.1.dualCrossing incidence.property weights) =
          (bank.val.intersection left right : Canonical) := by
  obtain ⟨value, anti, faceZero, original⟩ :=
    basedChords_intersection (faces := compact.faces) cycles originalLabel same unique right
  let incidence := Gluing.ofTriangulation compact (compactFaces_distinct originalLabel same unique)
  let checked := incidence.property
  refine ⟨incidence, Incidence.dualWeights value, ?_, ?_⟩
  · intro face
    exact (checked.dualBoundary_dualWeights compactClosed value anti face).trans (faceZero face)
  · intro left
    let bank := cycles.2.2.1
    have distinct := original_distinct (closed := closed) unique
    exact (sumFin_congr (fun index =>
      let chord := prepareNativeBasedChord closed polygon bank.val bank.property index
      congrArg ((left index : Canonical) * ·)
        (chord.2.2.val.1.dualCrossing_eq_wordValue checked compactClosed distinct value anti))).trans
      (original left)

/-- The dual cycle of a retained normalized second row meets its first row once.

The same normalized pivot supplies both signed chord rows. The dual
weights and original compact incidence are the witnesses of the complete
signed cut pairing.
-/
public theorem handle_dualIntersection
    (cycles : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (compactClosed : compact.boundary = [])
    (originalLabel : Fin compactCount → Fin (original + count))
    (same : ∀ index,
      (compact.faces index).map originalLabel = closed.2.val.attachment.indexed.triangulation.faces index)
    (unique : (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces).Nodup)
    (index : Fin cycles.2.1.2.pivots.length) :
    let bank := cycles.2.2.1
    let normal := cycles.2.1.2
    let pivot := normal.pivots[index.val]'index.isLt
    let first := normal.normal.firstWeights pivot
    ∃ incidence : {gluing : Gluing compact // Incidence gluing},
    ∃ weights : Fin compact.internalEdges.length → Canonical,
      (∀ face, incidence.property.dualBoundary weights face = 0) ∧
      WordCoordinates.combine first (fun position =>
        let chord := prepareNativeBasedChord closed polygon bank.val bank.property position
        chord.2.2.val.1.dualCrossing incidence.property weights) = 1 := by
  let bank := cycles.2.2.1
  let normal := cycles.2.1.2
  let pivot := normal.pivots[index.val]'index.isLt
  let first := normal.normal.firstWeights pivot
  let last := normal.normal.lastWeights pivot
  obtain ⟨incidence, weights, boundary, crossings⟩ :=
    basedChords_dualIntersection cycles compactClosed originalLabel same unique last
  refine ⟨incidence, weights, boundary, (crossings first).trans ?_⟩
  have member := List.getElem_mem index.isLt
  have signed := (bank.val.intersection_eq_pairing cycles.2.1.1 first last).trans
    (normal.normal.first_last pivot pivot member member)
  exact congrArg (fun integer : Int => (integer : Canonical)) (signed.trans (ite_eq_left rfl))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
