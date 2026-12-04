module

public import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed
import Purelib.Data.List.Prefix.Take
-- The face-index proof reduces the private body owned by BoxRefinement.

/-! # Occurrence transport through an indexed face flip -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An original side survives exactly when its position is not either removed slot. -/
@[expose] def IndexedSeamPair.SideSurvives {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces) : Prop :=
  seam.flipPositions (.inl (side.val.source, side.val.first)) ≠ .inr true ∧
    seam.flipPositions (.inl (side.val.source, side.val.first)) ≠ .inr false

/-- Recover the original indexed side at a surviving flip position. -/
@[expose] def sideAtPosition {faces : List CoordinateTriangle} (position : FlipPositions faces.length)
    (valid : position ≠ .inr true ∧ position ≠ .inr false) : IndexedSide faces :=
  match position with
  | .inl (face, slot) => indexedSideAt face slot
  | .inr true => False.elim (valid.1 rfl)
  | .inr false => False.elim (valid.2 rfl)

private theorem sideAtPosition_position {faces : List CoordinateTriangle} (position : FlipPositions faces.length)
    (valid : position ≠ .inr true ∧ position ≠ .inr false) :
    position = .inl ((sideAtPosition (faces := faces) position valid).val.source,
      (sideAtPosition (faces := faces) position valid).val.first) := by
  cases position with
  | inl side => cases side; rfl
  | inr direction => cases direction with
    | false => exact False.elim (valid.2 rfl)
    | true => exact False.elim (valid.1 rfl)

/-- Construct the actual flipped side at the image of a surviving original occurrence. -/
@[expose] def IndexedSeamPair.flipSide {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces) (survives : seam.SideSurvives side) :
    IndexedSide seam.pair.flippedFaces :=
  sideAtPosition (seam.flipPositions (.inl (side.val.source, side.val.first))) survives

/-- The constructed side has precisely the image position of its original occurrence. -/
theorem IndexedSeamPair.flipSide_position {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces) (survives : seam.SideSurvives side) :
    seam.flipPositions (.inl (side.val.source, side.val.first)) =
      .inl ((seam.flipSide side survives).val.source, (seam.flipSide side survives).val.first) :=
  sideAtPosition_position _ survives

/-- A removed output identifies the exact original face and side slots. -/
theorem IndexedSeamPair.removedSide_iff {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces) (direction : Bool) :
    seam.flipPositions (.inl (side.val.source, side.val.first)) = .inr direction ↔
      (side.val.source, side.val.first) =
        (if direction then (seam.reverseSide.val.source, seam.reverseSide.val.first)
         else (seam.forwardSide.val.source, seam.forwardSide.val.first)) := by
  cases direction with
  | false =>
    constructor
    · intro mapped
      exact Sum.inl.inj (seam.flipPositions_injective (mapped.trans seam.flipPositions_removedForward.symm))
    · intro same
      exact (congrArg seam.flipPositions (congrArg Sum.inl same)).trans seam.flipPositions_removedForward
  | true =>
    constructor
    · intro mapped
      exact Sum.inl.inj (seam.flipPositions_injective (mapped.trans seam.flipPositions_removedReverse.symm))
    · intro same
      exact (congrArg seam.flipPositions (congrArg Sum.inl same)).trans seam.flipPositions_removedReverse

private theorem side_coordinates_eq {faces : List CoordinateTriangle} (first second : IndexedSide faces)
    (position : (first.val.source, first.val.first) = (second.val.source, second.val.first)) :
    sourceCoordinates faces first.val = sourceCoordinates faces second.val := by
  have face := congrArg Prod.fst position
  have slot := congrArg Prod.snd position
  change first.val.source = second.val.source at face
  change first.val.first = second.val.first at slot
  rw [first.coordinates, second.coordinates, face, slot]

private theorem flipSide_route {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces)
    (side reference : IndexedSide faces) (survives : seam.SideSurvives side)
    (output : IndexedSide seam.pair.flippedFaces)
    (same : (side.val.source, side.val.first) = (reference.val.source, reference.val.first))
    (mapped : seam.flipPositions (.inl (reference.val.source, reference.val.first)) =
      .inl (output.val.source, output.val.first))
    (read : sourceCoordinates faces reference.val = sourceCoordinates seam.pair.flippedFaces output.val) :
    sourceCoordinates faces side.val = sourceCoordinates seam.pair.flippedFaces (seam.flipSide side survives).val := by
  have positions := (congrArg seam.flipPositions (congrArg Sum.inl same)).symm.trans
    (seam.flipSide_position side survives)
  have outputSame : (output.val.source, output.val.first) =
      ((seam.flipSide side survives).val.source, (seam.flipSide side survives).val.first) :=
    Sum.inl.inj (mapped.symm.trans positions)
  exact (side_coordinates_eq side reference same).trans (read.trans (side_coordinates_eq output _ outputSame))

/-- A surviving original side and its transported occurrence have identical directed coordinates. -/
theorem IndexedSeamPair.flipSide_coordinates {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces) (survives : seam.SideSurvives side) :
    sourceCoordinates faces side.val = sourceCoordinates seam.pair.flippedFaces (seam.flipSide side survives).val := by
  rcases seam.originalSide_partition side with removed | next | previous | removed | next | previous | untouched
  · exact False.elim (survives.1 ((congrArg seam.flipPositions
      (congrArg Sum.inl (Prod.ext removed.1 removed.2))).trans seam.flipPositions_removedReverse))
  · exact flipSide_route seam side seam.leftNext survives (indexedSideAt seam.flippedLeftIndex 0)
      (Prod.ext next.1 next.2) seam.flipPositions_leftNext seam.survivors_coordinates.1
  · exact flipSide_route seam side seam.leftPrevious survives (indexedSideAt seam.flippedRightIndex 0)
      (Prod.ext previous.1 previous.2) seam.flipPositions_leftPrevious seam.survivors_coordinates.2.1
  · exact False.elim (survives.2 ((congrArg seam.flipPositions
      (congrArg Sum.inl (Prod.ext removed.1 removed.2))).trans seam.flipPositions_removedForward))
  · exact flipSide_route seam side seam.rightNext survives (indexedSideAt seam.flippedRightIndex 1)
      (Prod.ext next.1 next.2) seam.flipPositions_rightNext seam.survivors_coordinates.2.2.1
  · exact flipSide_route seam side seam.rightPrevious survives (indexedSideAt seam.flippedLeftIndex 2)
      (Prod.ext previous.1 previous.2) seam.flipPositions_rightPrevious seam.survivors_coordinates.2.2.2
  · exact flipSide_route seam side side survives
      (indexedSideAt (side.val.source.cast seam.pair.flippedFaces_length.symm) side.val.first)
      rfl (seam.flipPositions_untouched side untouched.1 untouched.2)
      (seam.untouched_coordinates side untouched.1 untouched.2)

/-- Equal transported side positions have equal original occurrence positions. -/
theorem IndexedSeamPair.flipSide_position_injective {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (first second : IndexedSide faces)
    (firstSurvives : seam.SideSurvives first) (secondSurvives : seam.SideSurvives second)
    (same : seam.flipSide first firstSurvives = seam.flipSide second secondSurvives) :
    (first.val.source, first.val.first) = (second.val.source, second.val.first) := by
  apply Sum.inl.inj
  apply seam.flipPositions_injective
  rw [seam.flipSide_position first firstSurvives, seam.flipSide_position second secondSurvives, same]


/-- Transport is injective on the original indexed side occurrences. -/
theorem IndexedSeamPair.flipSide_injective {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (first second : IndexedSide faces)
    (firstSurvives : seam.SideSurvives first) (secondSurvives : seam.SideSurvives second)
    (same : seam.flipSide first firstSurvives = seam.flipSide second secondSurvives) : first = second := by
  have position := seam.flipSide_position_injective first second firstSurvives secondSurvives same
  have sameFace : first.val.source = second.val.source := congrArg Prod.fst position
  have sameFirst : first.val.first = second.val.first := congrArg Prod.snd position
  have sameLast : first.val.last = second.val.last := first.property.trans
    ((congrArg (fun slot => (crossingChildSource 0 slot).last) sameFirst).trans second.property.symm)
  apply Subtype.ext
  cases first with
  | mk first cyclicFirst =>
    cases second with
    | mk second cyclicSecond =>
      cases first with
      | mk firstFace firstSlot firstLast =>
        cases second with
        | mk secondFace secondSlot secondLast =>
          cases sameFace
          cases sameFirst
          cases sameLast
          rfl

private theorem side_eq_of_position {faces : List CoordinateTriangle} (first second : IndexedSide faces)
    (same : (first.val.source, first.val.first) = (second.val.source, second.val.first)) : first = second := by
  have sameFace : first.val.source = second.val.source := congrArg Prod.fst same
  have sameFirst : first.val.first = second.val.first := congrArg Prod.snd same
  have sameLast : first.val.last = second.val.last := first.property.trans
    ((congrArg (fun slot => (crossingChildSource 0 slot).last) sameFirst).trans second.property.symm)
  apply Subtype.ext
  cases first with
  | mk first _ =>
    cases second with
    | mk second _ =>
      cases first with
      | mk _ _ _ =>
        cases second with
        | mk _ _ _ =>
          cases sameFace
          cases sameFirst
          cases sameLast
          rfl

/-- Every flipped occurrence is a transported original side or one of the two inserted sides.

The inverse is taken on the actual face and cyclic-side position, so repeated
faces and coincident coordinates do not identify distinct occurrences.
-/
theorem IndexedSeamPair.flipSide_covers {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (target : IndexedSide seam.pair.flippedFaces) :
    (∃ side : IndexedSide faces, ∃ survives : seam.SideSurvives side,
      seam.flipSide side survives = target) ∨
      target = seam.insertedForward ∨ target = seam.insertedReverse := by
  have image := seam.flipPositions_unflipPositions (.inl (target.val.source, target.val.first))
  cases source : seam.unflipPositions (.inl (target.val.source, target.val.first)) with
  | inl position =>
    cases position with
    | mk face slot =>
      let side : IndexedSide faces := indexedSideAt face slot
      have mapped : seam.flipPositions (.inl (side.val.source, side.val.first)) =
          .inl (target.val.source, target.val.first) := by
        rw [source] at image
        exact image
      have survives : seam.SideSurvives side := by
        constructor <;> intro removed <;> rw [mapped] at removed <;> cases removed
      left
      refine ⟨side, survives, side_eq_of_position _ _ ?_⟩
      exact Sum.inl.inj ((seam.flipSide_position side survives).symm.trans mapped)
  | inr direction =>
    rw [source] at image
    cases direction with
    | false =>
      right; right
      exact side_eq_of_position _ _ (Sum.inl.inj (image.symm.trans seam.flipPositions_insertedReverse))
    | true =>
      right; left
      exact side_eq_of_position _ _ (Sum.inl.inj (image.symm.trans seam.flipPositions_insertedForward))

/-- A transported original occurrence cannot be either inserted diagonal occurrence. -/
theorem IndexedSeamPair.flipSide_ne_inserted {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces) (survives : seam.SideSurvives side) :
    seam.flipSide side survives ≠ seam.insertedForward ∧
      seam.flipSide side survives ≠ seam.insertedReverse := by
  constructor
  · intro same
    have image := seam.flipSide_position side survives
    rw [same] at image
    have impossible := seam.flipPositions_injective (image.trans seam.flipPositions_insertedForward.symm)
    cases impossible
  · intro same
    have image := seam.flipSide_position side survives
    rw [same] at image
    have impossible := seam.flipPositions_injective (image.trans seam.flipPositions_insertedReverse.symm)
    cases impossible

private def sideEdge {faces : List CoordinateTriangle} (side : IndexedSide faces) :
    EdgeLocation (sourceCoordinates faces side.val).1 (sourceCoordinates faces side.val).2 faces := by
  let index := side.val.source
  let face := faces[index.val]'index.isLt
  let ends := coordinateSide face side.val.first
  let edge : EdgeLocation ends.1 ends.2 faces :=
    ⟨faces.take index.val, face, faces.drop (index.val + 1),
      (Purelib.Data.List.Prefix.Take.take_getElem_drop faces index.val index.isLt).symm,
      coordinateOpposite face side.val.first, CyclicFace.coordinateSide face side.val.first⟩
  exact edge.reendpoint side.coordinates.symm

private theorem sideEdge_faceIndex {faces : List CoordinateTriangle} (side : IndexedSide faces) :
    (sideEdge side).faceIndex = side.val.source := by
  unfold sideEdge
  rw [EdgeLocation.reendpoint_faceIndex]
  apply Fin.ext
  exact Purelib.Data.List.Prefix.Take.length_take_of_le (Nat.le_of_lt side.val.source.isLt)

/-- Construct an indexed loop from an actual side whose two coordinate readings agree. -/
def IndexedSide.loop {faces : List CoordinateTriangle} (side : IndexedSide faces)
    (vertex : Purelib.Data.Gaussian.Basic.Canonical)
    (coordinates : sourceCoordinates faces side.val = (vertex, vertex)) : IndexedLoop faces :=
  ⟨side, vertex, (sideEdge side).reendpoint coordinates,
    (EdgeLocation.reendpoint_faceIndex coordinates _).trans (sideEdge_faceIndex side), coordinates⟩

/-- The indexed loop constructor retains the supplied side and vertex. -/
theorem IndexedSide.loop_readback {faces : List CoordinateTriangle} (side : IndexedSide faces)
    (vertex : Purelib.Data.Gaussian.Basic.Canonical)
    (coordinates : sourceCoordinates faces side.val = (vertex, vertex)) :
    (side.loop vertex coordinates).side = side ∧ (side.loop vertex coordinates).vertex = vertex := ⟨rfl, rfl⟩

/-- Transport a loop only through its own surviving side, retaining its original vertex. -/
def IndexedLoop.flip {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces)
    (loop : IndexedLoop faces) (survives : seam.SideSurvives loop.side) : IndexedLoop seam.pair.flippedFaces := by
  let side := seam.flipSide loop.side survives
  have coordinates : sourceCoordinates seam.pair.flippedFaces side.val = (loop.vertex, loop.vertex) :=
    (seam.flipSide_coordinates loop.side survives).symm.trans loop.coordinates
  let edge := (sideEdge side).reendpoint coordinates
  exact ⟨side, loop.vertex, edge, (EdgeLocation.reendpoint_faceIndex coordinates _).trans (sideEdge_faceIndex side),
    coordinates⟩

/-- Flipping a surviving loop retains its exact original vertex and transported side. -/
theorem IndexedLoop.flip_readback {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces)
    (loop : IndexedLoop faces) (survives : seam.SideSurvives loop.side) :
    (loop.flip seam survives).vertex = loop.vertex ∧
      (loop.flip seam survives).side = seam.flipSide loop.side survives := ⟨rfl, rfl⟩

end Purelib.Geometry.Triangles.BoxRefinement
