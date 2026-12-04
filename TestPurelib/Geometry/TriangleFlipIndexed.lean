module

import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed
import Purelib.Tactic.QuotientFreeOmega

/-! Ordinary-import examples for a collapsed indexed seam's local flip slots. -/

namespace TestPurelib.Geometry.TriangleFlipIndexed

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

/-- Equal coordinates leave the two different removed original slots distinguishable. -/
example : seam.localFlipSlot (.inl (true, 2)) = .inr true ∧
    seam.localFlipSlot (.inl (false, 1)) = .inr false := ⟨rfl, rfl⟩

/-- Surviving local slots retain their exact positions despite collapsed coordinates. -/
example : seam.localFlipSlot (.inl (true, 0)) = .inl (true, 0) ∧
    seam.localFlipSlot (.inl (false, 2)) = .inl (false, 1) := ⟨rfl, rfl⟩

/-- The actual inserted diagonal slots are distinct occurrences. -/
example : seam.localFlipSlot (.inr true) = .inl (true, 1) ∧
    seam.localFlipSlot (.inr false) = .inl (false, 2) := ⟨rfl, rfl⟩

/-- The concrete collapsed pair supplies two distinct actual inserted indexed sides. -/
example : sourceCoordinates seam.pair.flippedFaces seam.insertedReverse.val =
        (sourceCoordinates seam.pair.flippedFaces seam.insertedForward.val).swap ∧
      seam.insertedForward.val ≠ seam.insertedReverse.val := seam.inserted_opposite

/-- The original inserted slots land at those same actual face-list positions. -/
example : seam.flipPositions (.inr true) =
      .inl (seam.insertedForward.val.source, seam.insertedForward.val.first) ∧
    seam.flipPositions (.inr false) =
      .inl (seam.insertedReverse.val.source, seam.insertedReverse.val.first) :=
  ⟨seam.flipPositions_insertedForward, seam.flipPositions_insertedReverse⟩

/-- All four actual survivor mappings and their coordinate readings work on collapsed faces. -/
example :
    seam.flipPositions (.inl (seam.leftNext.val.source, seam.leftNext.val.first)) =
        .inl (seam.flippedLeftIndex, 0) ∧
      seam.flipPositions (.inl (seam.leftPrevious.val.source, seam.leftPrevious.val.first)) =
        .inl (seam.flippedRightIndex, 0) ∧
      seam.flipPositions (.inl (seam.rightNext.val.source, seam.rightNext.val.first)) =
        .inl (seam.flippedRightIndex, 1) ∧
      seam.flipPositions (.inl (seam.rightPrevious.val.source, seam.rightPrevious.val.first)) =
        .inl (seam.flippedLeftIndex, 2) :=
  ⟨seam.flipPositions_leftNext, seam.flipPositions_leftPrevious,
    seam.flipPositions_rightNext, seam.flipPositions_rightPrevious⟩

/-- The survivor outputs read the same ordered coordinates as their original side occurrences. -/
example := seam.survivors_coordinates

/-- The actual two retained seam positions are the two removed occurrences. -/
example : seam.flipPositions (.inl (seam.reverseSide.val.source, seam.reverseSide.val.first)) = .inr true ∧
    seam.flipPositions (.inl (seam.forwardSide.val.source, seam.forwardSide.val.first)) = .inr false :=
  ⟨seam.flipPositions_removedReverse, seam.flipPositions_removedForward⟩

private def repeatedFaces : List CoordinateTriangle := [face, face, face, face, face]

private def repeatedPair : EdgePair zero zero repeatedFaces :=
  ⟨⟨[face], face, [face, face, face], rfl, zero, .inl rfl⟩,
    ⟨[face], face, [face], rfl, zero, .inl rfl⟩⟩

private theorem repeatedCoordinates (index : Fin 5) (side : Fin 3) :
    sourceCoordinates repeatedFaces (indexedSideAt (faces := repeatedFaces) index side).val = (zero, zero) := by
  revert side
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (fun empty => Fin.elim0 empty))))) index <;>
    intro side <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl

private def repeatedSeam : IndexedSeamPair repeatedFaces := by
  refine ⟨⟨(⟨repeatedPair.rightFaceIndex, 1, 2⟩, ⟨repeatedPair.left.faceIndex, 2, 0⟩), ?_, ?_⟩,
    zero, zero, repeatedPair, rfl, rfl, ?_, rfl, rfl⟩
  · exact (repeatedCoordinates repeatedPair.left.faceIndex 2).trans
      (congrArg Prod.swap (repeatedCoordinates repeatedPair.rightFaceIndex 1)).symm
  · intro same
    have indices := congrArg (fun edge => edge.source.val) same
    exact (Nat.ne_of_lt repeatedPair.faceIndices_lt) indices.symm
  · exact repeatedCoordinates repeatedPair.rightFaceIndex 1

private def untouched (index : Fin 5) : IndexedSide repeatedFaces := indexedSideAt (faces := repeatedFaces) index 1

private theorem untouched_left (index : Fin 5) (different : index.val ≠ 1) :
    (untouched index).val.source ≠ repeatedSeam.reverseSide.val.source := by
  intro same
  have positions := congrArg Fin.val same
  rw [repeatedSeam.reverseSide_source] at positions
  have selected := repeatedSeam.leftPosition_val
  change repeatedSeam.seam.val.2.source.val = 1 at selected
  exact different (positions.trans selected)

private theorem untouched_right (index : Fin 5) (different : index.val ≠ 3) :
    (untouched index).val.source ≠ repeatedSeam.forwardSide.val.source := by
  intro same
  have positions := congrArg Fin.val same
  rw [repeatedSeam.forwardSide_source] at positions
  have selected := repeatedSeam.rightPosition_val
  change repeatedSeam.seam.val.1.source.val = 3 at selected
  exact different (positions.trans selected)

/-- The three untouched repeated face positions all retain their original coordinates and indices. -/
private theorem untouchedCase (index : Fin 5) (notEarlier : index.val ≠ 1) (notLater : index.val ≠ 3) :
    repeatedSeam.flipPositions (.inl ((untouched index).val.source, (untouched index).val.first)) =
      .inl ((untouched index).val.source.cast repeatedSeam.pair.flippedFaces_length.symm,
        (untouched index).val.first) ∧
    sourceCoordinates repeatedFaces (untouched index).val = sourceCoordinates repeatedSeam.pair.flippedFaces
      (indexedSideAt ((untouched index).val.source.cast repeatedSeam.pair.flippedFaces_length.symm)
        (untouched index).val.first).val :=
  ⟨repeatedSeam.flipPositions_untouched (untouched index) (untouched_left index notEarlier)
      (untouched_right index notLater),
    repeatedSeam.untouched_coordinates (untouched index) (untouched_left index notEarlier)
      (untouched_right index notLater)⟩

/-- Positions before, between and after the selected repeated faces all satisfy the untouched condition. -/
example : (0 : Fin 5).val ≠ 1 ∧ (0 : Fin 5).val ≠ 3 ∧
    (2 : Fin 5).val ≠ 1 ∧ (2 : Fin 5).val ≠ 3 ∧
    (4 : Fin 5).val ≠ 1 ∧ (4 : Fin 5).val ≠ 3 := by decide +kernel

/-- The repeated face before the pair remains at its original index and coordinates. -/
example := untouchedCase 0 (by decide +kernel) (by decide +kernel)

/-- The repeated face between the pair remains at its original index and coordinates. -/
example := untouchedCase 2 (by decide +kernel) (by decide +kernel)

/-- The repeated face after the pair remains at its original index and coordinates. -/
example := untouchedCase 4 (by decide +kernel) (by decide +kernel)

/-- Every side of the repeated input has an explicit original-slot classification. -/
example (side : IndexedSide repeatedFaces) := repeatedSeam.originalSide_partition side

end TestPurelib.Geometry.TriangleFlipIndexed
