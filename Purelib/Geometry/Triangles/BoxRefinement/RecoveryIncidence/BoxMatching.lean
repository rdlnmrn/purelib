module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundaryExclusion
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.SeamCoverage

/-! # Selected occurrences in the original box refinement -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves
  LineSequence.originalIncidenceWork in
/-- Classify the exact selected crossing occurrence in the original box cuts.

A boundary occurrence retains both positions on its original triangle side.
A loop retains its original box-side support and a strict position on the
selected box target. The seam alternative names an original indexed seam and
its exact selected occurrence; it does not identify its other face with the
selected candidate's later face. -/
theorem box_selected_side_cover (box : Box) (triangle : CoordinateTriangle) (target : Fin 4)
    (selection : RecoverySelection (recoveryCandidates (boxLineSequence box triangle).leaves
      (Corners.sideStart box target) (Corners.sideFinish box target))) :
    let work := boxLineSequence box triangle
    let retained := work.originalIncidenceWork
    let side := selection.trackedSide
    (∃ original : Fin 3, side ∈ retained.boundarySides original ∧
      Nonempty (DiagonalCrossing.SegmentPosition (sourceCoordinates work.leaves side.val).1
        (sourceCoordinates [triangle] (originalBoundarySide triangle original).val).1
        (sourceCoordinates [triangle] (originalBoundarySide triangle original).val).2) ∧
      Nonempty (DiagonalCrossing.SegmentPosition (sourceCoordinates work.leaves side.val).2
        (sourceCoordinates [triangle] (originalBoundarySide triangle original).val).1
        (sourceCoordinates [triangle] (originalBoundarySide triangle original).val).2)) ∨
    (∃ index : Fin retained.indexedSeams.1.length,
      let seam := retained.indexedSeams.1[index.val]'index.isLt
      side = seam.reverseSide ∨ side = seam.forwardSide) ∨
    (∃ index : Fin retained.indexedSeams.2.length,
      let loop := retained.indexedSeams.2[index.val]'index.isLt
      side = loop.side ∧
      (∃ boxSide : Fin 4, AffineCut.level (Corners.sideStart box boxSide)
        (Corners.sideFinish box boxSide) loop.vertex = 0) ∧
      ∃ position : DiagonalCrossing.SegmentPosition loop.vertex
        (Corners.sideStart box target) (Corners.sideFinish box target),
        0 < position.time ∧ position.time < 1) := by
  let work := boxLineSequence box triangle
  let retained := work.originalIncidenceWork
  let side := selection.trackedSide
  have crossing := selection.trackedSide_spec.2.2.2
  cases retained.cover_indexed side with
  | inl boundary =>
    obtain ⟨original, member⟩ := boundary
    exact Or.inl ⟨original, member, retained.boundarySides_positions original side member⟩
  | inr internal =>
    cases internal with
    | inl seam => exact Or.inr (Or.inl seam)
    | inr looped =>
      obtain ⟨index, same⟩ := looped
      let loop := retained.indexedSeams.2[index.val]'index.isLt
      have crossed := crossing
      change StrictEdgeCrossing (Corners.sideStart box target) (Corners.sideFinish box target)
        (sourceCoordinates work.leaves side.val).1 (sourceCoordinates work.leaves side.val).2 at crossed
      rw [same] at crossed
      exact Or.inr (Or.inr ⟨index, same, retained.loop_on_box_side box index,
        loop.crossing_position _ _ crossed⟩)

end Purelib.Geometry.Triangles.BoxRefinement
