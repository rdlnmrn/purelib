module

public import Purelib.Geometry.Triangles.BoxRefinement.FlipSideTransport
public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection

/-! # Original occurrence classification after a selected seam flip -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Classify an output side by its actual original occurrence or inserted slot.

The original occurrence keeps its original boundary parent or its bounded pair
or loop position, as well as the position and directed coordinates transported
by the selected indexed seam. No coordinate equality identifies occurrences.
-/
theorem LineSequence.OriginalIncidenceWork.flip_classify
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (selected : Fin retained.indexedSeams.1.length)
    (target : IndexedSide (retained.indexedSeams.1[selected.val]'selected.isLt).pair.flippedFaces) :
    let seam := retained.indexedSeams.1[selected.val]'selected.isLt
    (∃ side : IndexedSide work.leaves, ∃ survives : seam.SideSurvives side,
      seam.flipSide side survives = target ∧
      seam.flipPositions (.inl (side.val.source, side.val.first)) =
        .inl (target.val.source, target.val.first) ∧
      sourceCoordinates work.leaves side.val = sourceCoordinates seam.pair.flippedFaces target.val ∧
      ((∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
        (∃ index : Fin retained.indexedSeams.1.length,
          let pair := retained.indexedSeams.1[index.val]'index.isLt
          side = pair.reverseSide ∨ side = pair.forwardSide) ∨
        ∃ index : Fin retained.indexedSeams.2.length,
          side = (retained.indexedSeams.2[index.val]'index.isLt).side)) ∨
      target = seam.insertedForward ∨ target = seam.insertedReverse := by
  let seam := retained.indexedSeams.1[selected.val]'selected.isLt
  cases seam.flipSide_covers target with
  | inl original =>
    obtain ⟨side, survives, same⟩ := original
    apply Or.inl
    refine ⟨side, survives, same, ?_, ?_, retained.cover_indexed side⟩
    · have position := seam.flipSide_position side survives
      rw [same] at position
      exact position
    · exact (seam.flipSide_coordinates side survives).trans
        (congrArg (fun value : IndexedSide seam.pair.flippedFaces =>
          sourceCoordinates seam.pair.flippedFaces value.val) same)
  | inr inserted => exact Or.inr inserted

/-- Distinct surviving output occurrences retain distinct original side occurrences. -/
theorem LineSequence.OriginalIncidenceWork.flip_injective
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (selected : Fin retained.indexedSeams.1.length) (first second : IndexedSide work.leaves)
    (firstSurvives : (retained.indexedSeams.1[selected.val]'selected.isLt).SideSurvives first)
    (secondSurvives : (retained.indexedSeams.1[selected.val]'selected.isLt).SideSurvives second)
    (same : (retained.indexedSeams.1[selected.val]'selected.isLt).flipSide first firstSurvives =
      (retained.indexedSeams.1[selected.val]'selected.isLt).flipSide second secondSurvives) :
    first = second :=
  (retained.indexedSeams.1[selected.val]'selected.isLt).flipSide_injective
    first second firstSurvives secondSurvives same

end Purelib.Geometry.Triangles.BoxRefinement
