module

import Purelib.Geometry.Triangles.BoxRefinement.FlipSideTransport
import Purelib.Tactic.QuotientFreeOmega

/-! Ordinary-import regression for occurrence transport on repeated collapsed faces. -/

namespace TestPurelib.Geometry.TriangleFlipSideTransport

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

private def zero : Canonical := ⟨0, 0⟩
private def face : CoordinateTriangle := ⟨zero, zero, zero⟩
private def faces : List CoordinateTriangle := [face, face]
private def pair : EdgePair zero zero faces :=
  ⟨⟨[], face, [face], rfl, zero, .inl rfl⟩, ⟨[], face, [], rfl, zero, .inl rfl⟩⟩

private def seam : IndexedSeamPair faces := by
  change IndexedSeamPair [face, face]
  refine ⟨⟨(⟨1, 1, 2⟩, ⟨0, 2, 0⟩), rfl, ?_⟩, zero, zero, pair, ?_, ?_, rfl, rfl, rfl⟩
  · intro same
    have bad : (1 : Fin 2) = 0 := congrArg (fun edge => edge.source) same
    exact (by decide +kernel : (1 : Fin 2) ≠ 0) bad
  · apply Fin.ext
    have order := pair.faceIndices_lt
    have bound := pair.rightFaceIndex.isLt
    change pair.rightFaceIndex.val < 2 at bound
    change pair.left.faceIndex.val = 0
    omega0
  · apply Fin.ext
    have order := pair.faceIndices_lt
    have bound := pair.rightFaceIndex.isLt
    change pair.rightFaceIndex.val < 2 at bound
    change pair.rightFaceIndex.val = 1
    omega0

private theorem leftSurvives : seam.SideSurvives seam.leftNext := by
  unfold IndexedSeamPair.SideSurvives
  constructor
  · rw [seam.flipPositions_leftNext]
    intro impossible
    cases impossible
  · rw [seam.flipPositions_leftNext]
    intro impossible
    cases impossible

private theorem rightSurvives : seam.SideSurvives seam.rightNext := by
  unfold IndexedSeamPair.SideSurvives
  constructor
  · rw [seam.flipPositions_rightNext]
    intro impossible
    cases impossible
  · rw [seam.flipPositions_rightNext]
    intro impossible
    cases impossible

private def loop : IndexedLoop faces :=
  seam.leftNext.loop zero seam.leftSurvivors_coordinates.1

private theorem loopSide : loop.side = seam.leftNext :=
  IndexedSide.loop_readback _ _ _ |>.1

private theorem loopVertex : loop.vertex = zero :=
  IndexedSide.loop_readback _ _ _ |>.2

private theorem loopSurvives : seam.SideSurvives loop.side := by
  rw [loopSide]
  exact leftSurvives

private theorem flipSide_congr (first second : IndexedSide faces)
    (firstSurvives : seam.SideSurvives first) (secondSurvives : seam.SideSurvives second)
    (same : first = second) : seam.flipSide first firstSurvives = seam.flipSide second secondSurvives := by
  cases same
  rfl

/-- Repeated collapsed faces retain the chosen original occurrence and its coordinates. -/
example : seam.flipPositions (.inl (seam.leftNext.val.source, seam.leftNext.val.first)) =
      .inl ((seam.flipSide seam.leftNext leftSurvives).val.source,
        (seam.flipSide seam.leftNext leftSurvives).val.first) ∧
    sourceCoordinates faces seam.leftNext.val =
      sourceCoordinates seam.pair.flippedFaces (seam.flipSide seam.leftNext leftSurvives).val :=
  ⟨seam.flipSide_position _ _, seam.flipSide_coordinates _ _⟩

/-- The two collapsed survivors land at their distinct retained face-and-side positions. -/
example : ((seam.flipSide seam.leftNext leftSurvives).val.source,
      (seam.flipSide seam.leftNext leftSurvives).val.first) = (seam.flippedLeftIndex, 0) ∧
    ((seam.flipSide seam.rightNext rightSurvives).val.source,
      (seam.flipSide seam.rightNext rightSurvives).val.first) = (seam.flippedRightIndex, 1) :=
  ⟨Sum.inl.inj ((seam.flipSide_position _ _).symm.trans seam.flipPositions_leftNext),
    Sum.inl.inj ((seam.flipSide_position _ _).symm.trans seam.flipPositions_rightNext)⟩

/-- Both selected seam occurrences are removed even when all their coordinates coincide. -/
example : seam.flipPositions (.inl (seam.reverseSide.val.source, seam.reverseSide.val.first)) = .inr true ∧
    seam.flipPositions (.inl (seam.forwardSide.val.source, seam.forwardSide.val.first)) = .inr false :=
  ⟨seam.flipPositions_removedReverse, seam.flipPositions_removedForward⟩

/-- The actual transported loop retains the collapsed vertex and the selected side. -/
example : (loop.flip seam loopSurvives).vertex = zero ∧
    (loop.flip seam loopSurvives).side = seam.flipSide seam.leftNext leftSurvives := by
  constructor
  · exact (loop.flip_readback seam loopSurvives).1.trans loopVertex
  · exact (loop.flip_readback seam loopSurvives).2.trans
      (flipSide_congr loop.side seam.leftNext loopSurvives leftSurvives loopSide)

/-- Equality of two transported occurrences forces equality of their original positions. -/
example (same : seam.flipSide seam.leftNext leftSurvives = seam.flipSide seam.rightNext rightSurvives) :
    (seam.leftNext.val.source, seam.leftNext.val.first) =
      (seam.rightNext.val.source, seam.rightNext.val.first) :=
  seam.flipSide_position_injective _ _ _ _ same

/-- Equal transported sides identify the exact original indexed side. -/
example (same : seam.flipSide seam.leftNext leftSurvives = seam.flipSide seam.rightNext rightSurvives) :
    seam.leftNext = seam.rightNext := seam.flipSide_injective _ _ _ _ same

/-- The two removed slots are classified by their original occurrence positions. -/
example (side : IndexedSide faces) :
    (seam.flipPositions (.inl (side.val.source, side.val.first)) = .inr true ↔
      (side.val.source, side.val.first) = (seam.reverseSide.val.source, seam.reverseSide.val.first)) ∧
    (seam.flipPositions (.inl (side.val.source, side.val.first)) = .inr false ↔
      (side.val.source, side.val.first) = (seam.forwardSide.val.source, seam.forwardSide.val.first)) :=
  ⟨seam.removedSide_iff side true, seam.removedSide_iff side false⟩

end TestPurelib.Geometry.TriangleFlipSideTransport
