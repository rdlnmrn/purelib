module

import Purelib.Geometry.Triangles.BoxRefinement.FlipSideTransport
import Purelib.Tactic.QuotientFreeOmega

/-! Ordinary-import regression for target occurrence coverage on actual indexed flips. -/

namespace TestPurelib.Geometry.TriangleFlipSideCoverage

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

private def a : Canonical := ⟨0, 0⟩
private def b : Canonical := ⟨1, 0⟩
private def c : Canonical := ⟨0, 1⟩
private def d : Canonical := ⟨1, 1⟩
private def leftFace : CoordinateTriangle := ⟨b, a, c⟩
private def rightFace : CoordinateTriangle := ⟨a, b, d⟩
private def actualFaces : List CoordinateTriangle := [leftFace, rightFace]
private def actualPair : EdgePair a b actualFaces :=
  ⟨⟨[], leftFace, [rightFace], rfl, c, .inl rfl⟩,
    ⟨[], rightFace, [], rfl, d, .inl rfl⟩⟩

private def actualSeam : IndexedSeamPair actualFaces := by
  change IndexedSeamPair [leftFace, rightFace]
  refine ⟨⟨(⟨1, 0, 1⟩, ⟨0, 0, 1⟩), rfl, ?_⟩, a, b, actualPair, ?_, ?_, rfl, rfl, rfl⟩
  · intro same
    have bad : (1 : Fin 2) = 0 := congrArg (fun edge => edge.source) same
    exact (by decide +kernel : (1 : Fin 2) ≠ 0) bad
  · apply Fin.ext
    have order := actualPair.faceIndices_lt
    have bound := actualPair.rightFaceIndex.isLt
    change actualPair.rightFaceIndex.val < 2 at bound
    change actualPair.left.faceIndex.val = 0
    omega0
  · apply Fin.ext
    have order := actualPair.faceIndices_lt
    have bound := actualPair.rightFaceIndex.isLt
    change actualPair.rightFaceIndex.val < 2 at bound
    change actualPair.rightFaceIndex.val = 1
    omega0

/-- Every target position of the actual two-face flip has an original occurrence or inserted owner. -/
example (target : IndexedSide actualSeam.pair.flippedFaces) :
    (∃ side : IndexedSide actualFaces, ∃ survives : actualSeam.SideSurvives side,
      actualSeam.flipSide side survives = target) ∨
      target = actualSeam.insertedForward ∨ target = actualSeam.insertedReverse :=
  actualSeam.flipSide_covers target

/-- Repeated collapsed faces retain the same exhaustive occurrence classification. -/
example (target : IndexedSide seam.pair.flippedFaces) :
    (∃ side : IndexedSide faces, ∃ survives : seam.SideSurvives side,
      seam.flipSide side survives = target) ∨
      target = seam.insertedForward ∨ target = seam.insertedReverse := seam.flipSide_covers target

/-- The original position and directed coordinates are retained by every transported side. -/
example (side : IndexedSide faces) (survives : seam.SideSurvives side) :
    seam.flipPositions (.inl (side.val.source, side.val.first)) =
        .inl ((seam.flipSide side survives).val.source, (seam.flipSide side survives).val.first) ∧
      sourceCoordinates faces side.val =
        sourceCoordinates seam.pair.flippedFaces (seam.flipSide side survives).val :=
  ⟨seam.flipSide_position side survives, seam.flipSide_coordinates side survives⟩

/-- No surviving occurrence is identified with either inserted side, even on collapsed faces. -/
example (side : IndexedSide faces) (survives : seam.SideSurvives side) :
    seam.flipSide side survives ≠ seam.insertedForward ∧
      seam.flipSide side survives ≠ seam.insertedReverse := seam.flipSide_ne_inserted side survives

/-- The inserted occurrences themselves remain distinct despite coincident readings. -/
example : seam.insertedForward.val ≠ seam.insertedReverse.val := seam.inserted_opposite.2

end TestPurelib.Geometry.TriangleFlipSideCoverage
