module

public import Purelib.Geometry.Triangles.BoxRefinement.FlipIncidence
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.List.Append
-- The position readbacks require the private bodies of `EdgeLocation.faceIndex` and
-- `EdgePair.rightFaceIndex` owned by `BoxRefinement`, to relate retained indices to its splits.

/-! # Indexed local slots of a face-pair flip -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The six side slots of an ordered face pair, together with two extra slots.

`true` denotes the earlier face and `false` the later face. The extra slots
represent the inserted diagonal on input and the removed diagonal on output.
-/
abbrev FlipSlots := Sum (Bool × Fin 3) Bool

/-- Send the original local slots and inserted diagonal to the flipped slots.

The two supplied indices are the actual removed side slots in the earlier and
later face. The cyclic rotation is performed on indices, independently of
whether any coordinates coincide.
-/
@[expose] def flipSlot (leftRemoved rightRemoved : Fin 3) : FlipSlots → FlipSlots
  | .inl (true, side) =>
    Fin.cases (.inr true) (Fin.cases (.inl (true, 0))
      (Fin.cases (.inl (false, 0)) Fin.elim0)) (rotatedSideIndex leftRemoved side)
  | .inl (false, side) =>
    Fin.cases (.inr false) (Fin.cases (.inl (false, 1))
      (Fin.cases (.inl (true, 2)) Fin.elim0)) (rotatedSideIndex rightRemoved side)
  | .inr true => .inl (true, 1)
  | .inr false => .inl (false, 2)

/-- Recover the original local slot or inserted diagonal from a flipped slot. -/
@[expose] def unflipSlot (leftRemoved rightRemoved : Fin 3) : FlipSlots → FlipSlots
  | .inl (true, side) =>
    Fin.cases (.inl (true, rotatedSideIndex leftRemoved (rotatedSideIndex leftRemoved 1)))
      (Fin.cases (.inr true)
        (Fin.cases (.inl (false, rotatedSideIndex rightRemoved (rotatedSideIndex rightRemoved 2))) Fin.elim0)) side
  | .inl (false, side) =>
    Fin.cases (.inl (true, rotatedSideIndex leftRemoved (rotatedSideIndex leftRemoved 2)))
      (Fin.cases (.inl (false, rotatedSideIndex rightRemoved (rotatedSideIndex rightRemoved 1)))
        (Fin.cases (.inr false) Fin.elim0)) side
  | .inr true => .inl (true, rotatedSideIndex leftRemoved (rotatedSideIndex leftRemoved 0))
  | .inr false => .inl (false, rotatedSideIndex rightRemoved (rotatedSideIndex rightRemoved 0))

/-- The local flip slot correspondence recovers every original slot. -/
theorem unflipSlot_flipSlot (leftRemoved rightRemoved : Fin 3) (slot : FlipSlots) :
    unflipSlot leftRemoved rightRemoved (flipSlot leftRemoved rightRemoved slot) = slot := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) leftRemoved <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) rightRemoved <;>
    cases slot with
    | inl side =>
      rcases side with ⟨face, side⟩
      cases face <;>
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl
    | inr diagonal => cases diagonal <;> rfl

/-- Every flipped local slot or removed diagonal has exactly one input slot. -/
theorem flipSlot_unflipSlot (leftRemoved rightRemoved : Fin 3) (slot : FlipSlots) :
    flipSlot leftRemoved rightRemoved (unflipSlot leftRemoved rightRemoved slot) = slot := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) leftRemoved <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) rightRemoved <;>
    cases slot with
    | inl side =>
      rcases side with ⟨face, side⟩
      cases face <;>
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl
    | inr diagonal => cases diagonal <;> rfl

/-- Apply the local flip correspondence using the seam's original indexed side slots.

The reverse side belongs to the earlier face, and the forward side belongs to
the later face. Both indices are read from the retained seam, not recovered
from its coordinate-only edge pair.
-/
@[expose] def IndexedSeamPair.localFlipSlot {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (slot : FlipSlots) : FlipSlots :=
  flipSlot seam.seam.val.2.first seam.seam.val.1.first slot

/-- The seam-indexed local correspondence is injective. -/
theorem IndexedSeamPair.localFlipSlot_injective {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) {first second : FlipSlots}
    (same : seam.localFlipSlot first = seam.localFlipSlot second) : first = second := by
  exact (unflipSlot_flipSlot _ _ first).symm.trans
    ((congrArg (unflipSlot seam.seam.val.2.first seam.seam.val.1.first) same).trans
      (unflipSlot_flipSlot _ _ second))

/-- Every local output slot is reached from an original slot or inserted diagonal. -/
theorem IndexedSeamPair.localFlipSlot_covers {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (slot : FlipSlots) :
    ∃ source, seam.localFlipSlot source = slot :=
  ⟨unflipSlot seam.seam.val.2.first seam.seam.val.1.first slot,
    flipSlot_unflipSlot _ _ slot⟩

/-- An indexed face side, augmented by two diagonal occurrences. -/
abbrev FlipPositions (count : Nat) := Sum (Fin count × Fin 3) Bool

/-- Embed a local pair slot at the given two face positions. -/
@[expose] def embedFlipSlot {count : Nat} (left right : Fin count) : FlipSlots → FlipPositions count
  | .inl (true, side) => .inl (left, side)
  | .inl (false, side) => .inl (right, side)
  | .inr diagonal => .inr diagonal

/-- Select a local slot only at either retained face position or an extra diagonal. -/
@[expose] def selectFlipSlot {count : Nat} (left right : Fin count) : FlipPositions count → Option FlipSlots
  | .inl (face, side) =>
    if face = left then some (.inl (true, side))
    else if face = right then some (.inl (false, side)) else none
  | .inr diagonal => some (.inr diagonal)

/-- Selecting an embedded local slot recovers it when the face positions differ. -/
theorem selectFlipSlot_embed {count : Nat} (left right : Fin count) (distinct : left ≠ right)
    (slot : FlipSlots) : selectFlipSlot left right (embedFlipSlot left right slot) = some slot := by
  cases slot with
  | inl side =>
    rcases side with ⟨face, side⟩
    cases face with
    | false =>
      simp only [embedFlipSlot, selectFlipSlot, ite_eq_right (Ne.symm distinct), -eq_self, -iff_self]
      exact ite_eq_left rfl
    | true =>
      simp only [embedFlipSlot, selectFlipSlot, -eq_self, -iff_self]
      exact ite_eq_left rfl
  | inr diagonal => rfl

/-- A selected slot embeds back to the same original position. -/
theorem embedFlipSlot_selected {count : Nat} (left right : Fin count)
    (position : FlipPositions count) (slot : FlipSlots)
    (selected : selectFlipSlot left right position = some slot) :
    embedFlipSlot left right slot = position := by
  cases position with
  | inr diagonal =>
    change some (.inr diagonal) = some slot at selected
    cases selected
    rfl
  | inl side =>
    rcases side with ⟨face, side⟩
    by_cases first : face = left
    · cases first
      simp only [selectFlipSlot, -eq_self, -iff_self] at selected
      rw [ite_eq_left (rfl : left = left)] at selected
      cases selected
      rfl
    · by_cases second : face = right
      · cases second
        simp only [selectFlipSlot, ite_eq_right first, -eq_self, -iff_self] at selected
        rw [ite_eq_left (rfl : right = right)] at selected
        cases selected
        rfl
      · simp only [selectFlipSlot, ite_eq_right first, ite_eq_right second, -eq_self, -iff_self] at selected
        cases selected

/-- Apply the local flip to the selected pair and leave all other face positions fixed. -/
@[expose] def flipPosition {count : Nat} (left right : Fin count)
    (leftRemoved rightRemoved : Fin 3) (position : FlipPositions count) : FlipPositions count :=
  match selectFlipSlot left right position with
  | none => position
  | some slot => embedFlipSlot left right (flipSlot leftRemoved rightRemoved slot)

/-- Reverse the indexed flip, leaving all untouched face positions fixed. -/
@[expose] def unflipPosition {count : Nat} (left right : Fin count)
    (leftRemoved rightRemoved : Fin 3) (position : FlipPositions count) : FlipPositions count :=
  match selectFlipSlot left right position with
  | none => position
  | some slot => embedFlipSlot left right (unflipSlot leftRemoved rightRemoved slot)

/-- Reversing the flip recovers each original face-side or inserted diagonal position. -/
theorem unflipPosition_flipPosition {count : Nat} (left right : Fin count) (distinct : left ≠ right)
    (leftRemoved rightRemoved : Fin 3) (position : FlipPositions count) :
    unflipPosition left right leftRemoved rightRemoved
      (flipPosition left right leftRemoved rightRemoved position) = position := by
  cases selected : selectFlipSlot left right position with
  | none =>
    simp only [flipPosition, selected, unflipPosition, -eq_self, -iff_self]
    rfl
  | some slot =>
    simp only [flipPosition, selected, unflipPosition, selectFlipSlot_embed left right distinct,
      unflipSlot_flipSlot, -eq_self, -iff_self]
    exact embedFlipSlot_selected left right position slot selected

/-- Every flipped face-side or removed diagonal position has a unique inverse position. -/
theorem flipPosition_unflipPosition {count : Nat} (left right : Fin count) (distinct : left ≠ right)
    (leftRemoved rightRemoved : Fin 3) (position : FlipPositions count) :
    flipPosition left right leftRemoved rightRemoved
      (unflipPosition left right leftRemoved rightRemoved position) = position := by
  cases selected : selectFlipSlot left right position with
  | none =>
    simp only [unflipPosition, selected, flipPosition, -eq_self, -iff_self]
    rfl
  | some slot =>
    simp only [unflipPosition, selected, flipPosition, selectFlipSlot_embed left right distinct,
      flipSlot_unflipSlot, -eq_self, -iff_self]
    exact embedFlipSlot_selected left right position slot selected

/-- Replacing the two selected faces preserves the length of the actual face list. -/
theorem EdgePair.flippedFaces_length {first last : Purelib.Data.Gaussian.Basic.Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair first last faces) :
    pair.flippedFaces.length = faces.length := by
  have left := congrArg List.length pair.left.split_eq
  have right := congrArg List.length pair.right.split_eq
  simp only [List.length_append, List.length_cons, -eq_self, -iff_self] at left right
  simp only [EdgePair.flippedFaces, List.length_append, List.length_cons, -eq_self, -iff_self]
  omega0

/-- Change only the bound of indexed flip positions along an equality of face counts. -/
@[expose] def castFlipPositions {old new : Nat} (same : old = new) : FlipPositions old → FlipPositions new
  | .inl (face, side) => .inl (face.cast same, side)
  | .inr diagonal => .inr diagonal

/-- Casting a position there and back retains its original face and side indices. -/
theorem castFlipPositions_inverse {old new : Nat} (same : old = new) (position : FlipPositions old) :
    castFlipPositions same.symm (castFlipPositions same position) = position := by
  cases same
  cases position with
  | inl pair => cases pair; rfl
  | inr diagonal => rfl

/-- Transport every indexed face-side position through the actual retained flip.

The input has the original face count and two inserted diagonal slots; the
output has the actual `flippedFaces` count and two removed diagonal slots.
The two selected face positions and their cyclic slots come from this seam.
-/
@[expose] def IndexedSeamPair.flipPositions {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces)
    (position : FlipPositions faces.length) : FlipPositions seam.pair.flippedFaces.length :=
  castFlipPositions seam.pair.flippedFaces_length.symm
    (flipPosition seam.seam.val.2.source seam.seam.val.1.source
      seam.seam.val.2.first seam.seam.val.1.first position)

/-- Reverse the position transport through the same retained seam and face pair. -/
@[expose] def IndexedSeamPair.unflipPositions {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces)
    (position : FlipPositions seam.pair.flippedFaces.length) : FlipPositions faces.length :=
  unflipPosition seam.seam.val.2.source seam.seam.val.1.source
    seam.seam.val.2.first seam.seam.val.1.first
    (castFlipPositions seam.pair.flippedFaces_length position)

private theorem IndexedSeamPair.facePositions_distinct {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) : seam.seam.val.2.source ≠ seam.seam.val.1.source := by
  rw [← seam.leftIndex, ← seam.rightIndex]
  exact fun same => (Nat.ne_of_lt seam.pair.faceIndices_lt) (congrArg Fin.val same)

/-- The actual face-list position transport has the displayed inverse. -/
theorem IndexedSeamPair.unflipPositions_flipPositions {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (position : FlipPositions faces.length) :
    seam.unflipPositions (seam.flipPositions position) = position := by
  unfold IndexedSeamPair.unflipPositions IndexedSeamPair.flipPositions
  rw [castFlipPositions_inverse]
  exact unflipPosition_flipPosition _ _ seam.facePositions_distinct _ _ position

/-- The inverse reaches every actual output or removed-diagonal position. -/
theorem IndexedSeamPair.flipPositions_unflipPositions {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (position : FlipPositions seam.pair.flippedFaces.length) :
    seam.flipPositions (seam.unflipPositions position) = position := by
  unfold IndexedSeamPair.unflipPositions IndexedSeamPair.flipPositions
  rw [flipPosition_unflipPosition _ _ seam.facePositions_distinct]
  exact castFlipPositions_inverse seam.pair.flippedFaces_length position

/-- The actual face-list transport is injective on original occurrence positions. -/
theorem IndexedSeamPair.flipPositions_injective {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) {first second : FlipPositions faces.length}
    (same : seam.flipPositions first = seam.flipPositions second) : first = second :=
  (seam.unflipPositions_flipPositions first).symm.trans
    ((congrArg seam.unflipPositions same).trans (seam.unflipPositions_flipPositions second))

/-- Every occurrence in the flipped list or removed diagonal has an original preimage. -/
theorem IndexedSeamPair.flipPositions_covers {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (position : FlipPositions seam.pair.flippedFaces.length) :
    ∃ source, seam.flipPositions source = position :=
  ⟨seam.unflipPositions position, seam.flipPositions_unflipPositions position⟩

/-- The earlier indexed seam position is the original prefix length of the retained pair. -/
theorem IndexedSeamPair.leftPosition_val {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    seam.seam.val.2.source.val = seam.pair.left.before.length :=
  (congrArg Fin.val seam.leftIndex).symm

/-- The later indexed seam position is its original prefix and intervening-face offset. -/
theorem IndexedSeamPair.rightPosition_val {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    seam.seam.val.1.source.val = seam.pair.left.before.length + (seam.pair.right.before.length + 1) :=
  (congrArg Fin.val seam.rightIndex).symm

/-- Construct the indexed oriented side at an actual face and cyclic side position. -/
@[expose] def indexedSideAt {faces : List CoordinateTriangle} (face : Fin faces.length) (side : Fin 3) :
    IndexedSide faces :=
  ⟨⟨face, side, (crossingChildSource 0 side).last⟩, rfl⟩

/-- The earlier face's position in the actual flipped face list. -/
@[expose] def IndexedSeamPair.flippedLeftIndex {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    Fin seam.pair.flippedFaces.length :=
  seam.seam.val.2.source.cast seam.pair.flippedFaces_length.symm

/-- The later face's position in the actual flipped face list. -/
@[expose] def IndexedSeamPair.flippedRightIndex {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    Fin seam.pair.flippedFaces.length :=
  seam.seam.val.1.source.cast seam.pair.flippedFaces_length.symm

/-- The inserted diagonal occurrence in the earlier flipped face. -/
@[expose] def IndexedSeamPair.insertedForward {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    IndexedSide seam.pair.flippedFaces := indexedSideAt seam.flippedLeftIndex 1

/-- The oppositely directed inserted occurrence in the later flipped face. -/
@[expose] def IndexedSeamPair.insertedReverse {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    IndexedSide seam.pair.flippedFaces := indexedSideAt seam.flippedRightIndex 2

/-- The earlier position of the flipped list contains the actual earlier replacement face. -/
theorem IndexedSeamPair.flippedLeft_face {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    seam.pair.flippedFaces[seam.flippedLeftIndex.val]'seam.flippedLeftIndex.isLt =
      ⟨seam.first, seam.pair.left.opposite, seam.pair.right.opposite⟩ := by
  have position : seam.flippedLeftIndex.val = seam.pair.left.before.length := seam.leftPosition_val
  have bound : seam.pair.left.before.length < seam.pair.flippedFaces.length := position ▸ seam.flippedLeftIndex.isLt
  have read := Purelib.Data.List.Append.getElem_append_right seam.pair.left.before
    (⟨seam.first, seam.pair.left.opposite, seam.pair.right.opposite⟩ ::
      (seam.pair.right.before ++ ⟨seam.pair.left.opposite, seam.last, seam.pair.right.opposite⟩ ::
        seam.pair.right.after)) 0 (Nat.zero_lt_succ _) (by simpa only [Nat.add_zero, EdgePair.flippedFaces] using bound)
  have same := getElem_congr (rfl : seam.pair.flippedFaces = seam.pair.flippedFaces) position seam.flippedLeftIndex.isLt
  exact same.trans (read.trans (by rfl))

/-- The inserted earlier side reads the two retained opposite coordinates in order. -/
theorem IndexedSeamPair.insertedForward_coordinates {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    sourceCoordinates seam.pair.flippedFaces seam.insertedForward.val =
      (seam.pair.left.opposite, seam.pair.right.opposite) := by
  have read := seam.insertedForward.coordinates
  change sourceCoordinates seam.pair.flippedFaces seam.insertedForward.val =
    coordinateSide (seam.pair.flippedFaces[seam.flippedLeftIndex.val]'seam.flippedLeftIndex.isLt) 1 at read
  exact read.trans (congrArg (fun face => coordinateSide face 1) seam.flippedLeft_face)

/-- The later position of the flipped list contains the actual later replacement face. -/
theorem IndexedSeamPair.flippedRight_face {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    seam.pair.flippedFaces[seam.flippedRightIndex.val]'seam.flippedRightIndex.isLt =
      ⟨seam.pair.left.opposite, seam.last, seam.pair.right.opposite⟩ := by
  let first : CoordinateTriangle := ⟨seam.first, seam.pair.left.opposite, seam.pair.right.opposite⟩
  let second : CoordinateTriangle := ⟨seam.pair.left.opposite, seam.last, seam.pair.right.opposite⟩
  let earlier := seam.pair.left.before ++ first :: seam.pair.right.before
  have listEq : seam.pair.flippedFaces = earlier ++ second :: seam.pair.right.after := by
    simp only [EdgePair.flippedFaces, earlier, first, second, List.append_assoc, List.cons_append, -eq_self, -iff_self]
    rfl
  have position : seam.flippedRightIndex.val = earlier.length := by
    change seam.seam.val.1.source.val = earlier.length
    rw [seam.rightPosition_val]
    simp only [earlier, List.length_append, List.length_cons, -eq_self, -iff_self]
    rfl
  have bound : earlier.length + 0 < (earlier ++ second :: seam.pair.right.after).length := by
    simp only [List.length_append, List.length_cons, Nat.add_zero, -eq_self, -iff_self]
    omega0
  have read := Purelib.Data.List.Append.getElem_append_right earlier (second :: seam.pair.right.after)
    0 (Nat.zero_lt_succ _) bound
  have same := getElem_congr listEq position seam.flippedRightIndex.isLt
  exact same.trans (read.trans (by rfl))

/-- The inserted later side reads the opposite coordinates in reverse order. -/
theorem IndexedSeamPair.insertedReverse_coordinates {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    sourceCoordinates seam.pair.flippedFaces seam.insertedReverse.val =
      (seam.pair.right.opposite, seam.pair.left.opposite) := by
  have read := seam.insertedReverse.coordinates
  change sourceCoordinates seam.pair.flippedFaces seam.insertedReverse.val =
    coordinateSide (seam.pair.flippedFaces[seam.flippedRightIndex.val]'seam.flippedRightIndex.isLt) 2 at read
  exact read.trans (congrArg (fun face => coordinateSide face 2) seam.flippedRight_face)

/-- Both inserted sides are actual distinct occurrences with opposite coordinate readings. -/
theorem IndexedSeamPair.inserted_opposite {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    sourceCoordinates seam.pair.flippedFaces seam.insertedReverse.val =
        (sourceCoordinates seam.pair.flippedFaces seam.insertedForward.val).swap ∧
      seam.insertedForward.val ≠ seam.insertedReverse.val := by
  constructor
  · exact seam.insertedReverse_coordinates.trans (congrArg Prod.swap seam.insertedForward_coordinates).symm
  · intro same
    have sides := congrArg (fun edge => edge.first) same
    change (1 : Fin 3) = 2 at sides
    exact (by decide +kernel : (1 : Fin 3) ≠ 2) sides

/-- The first inserted position maps to the constructed earlier indexed side. -/
theorem IndexedSeamPair.flipPositions_insertedForward {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    seam.flipPositions (.inr true) = .inl (seam.insertedForward.val.source, seam.insertedForward.val.first) :=
  (rfl)

/-- The second inserted position maps to the constructed later indexed side. -/
theorem IndexedSeamPair.flipPositions_insertedReverse {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    seam.flipPositions (.inr false) = .inl (seam.insertedReverse.val.source, seam.insertedReverse.val.first) :=
  (rfl)

/-- A cyclic presentation and an indexed side with the same endpoints have the same opposite coordinate.

The side index remains the one supplied by the caller. Repeated coordinates
are allowed; no uniqueness of a coordinate-selected side is used.
-/
theorem CyclicFace.indexed_opposite {face : CoordinateTriangle}
    {first last opposite : Purelib.Data.Gaussian.Basic.Canonical} (side : Fin 3)
    (cycle : CyclicFace face first last opposite) (ends : BoxRefinement.coordinateSide face side = (first, last)) :
    coordinateOpposite face side = opposite := by
  revert ends
  rcases cycle with same | same | same <;> cases same <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;>
    intro ends <;>
    have firstEq := congrArg Prod.fst ends <;>
    have lastEq := congrArg Prod.snd ends <;>
    simp only [BoxRefinement.coordinateSide, coordinateOpposite, Fin.cases_zero, Fin.cases_succ,
      -eq_self, -iff_self] at firstEq lastEq ⊢ <;>
    cases firstEq <;> cases lastEq <;> rfl

/-- A cyclic side is zero after rotating its own original slot to the front. -/
theorem rotatedSideIndex_self (side : Fin 3) : rotatedSideIndex side side = 0 := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl

/-- The earlier retained seam side is precisely the removed reverse occurrence. -/
theorem IndexedSeamPair.flipPositions_removedReverse {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    seam.flipPositions (.inl (seam.reverseSide.val.source, seam.reverseSide.val.first)) = .inr true := by
  have selected := selectFlipSlot_embed seam.seam.val.2.source seam.seam.val.1.source
    seam.facePositions_distinct (.inl (true, seam.seam.val.2.first))
  change selectFlipSlot seam.seam.val.2.source seam.seam.val.1.source
    (.inl (seam.seam.val.2.source, seam.seam.val.2.first)) = _ at selected
  simp only [IndexedSeamPair.flipPositions, IndexedSeamPair.reverseSide, flipPosition,
    selected, flipSlot, rotatedSideIndex_self, castFlipPositions, -eq_self, -iff_self]
  rfl

/-- The later retained seam side is precisely the removed forward occurrence. -/
theorem IndexedSeamPair.flipPositions_removedForward {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    seam.flipPositions (.inl (seam.forwardSide.val.source, seam.forwardSide.val.first)) = .inr false := by
  have selected := selectFlipSlot_embed seam.seam.val.2.source seam.seam.val.1.source
    seam.facePositions_distinct (.inl (false, seam.seam.val.1.first))
  change selectFlipSlot seam.seam.val.2.source seam.seam.val.1.source
    (.inl (seam.seam.val.1.source, seam.seam.val.1.first)) = _ at selected
  simp only [IndexedSeamPair.flipPositions, IndexedSeamPair.forwardSide, flipPosition,
    selected, flipSlot, rotatedSideIndex_self, castFlipPositions, -eq_self, -iff_self]
  rfl

/-- The earlier indexed seam position reads the pair's original earlier face. -/
theorem IndexedSeamPair.originalLeft_face {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    faces[seam.seam.val.2.source.val]'seam.seam.val.2.source.isLt = seam.pair.left.face := by
  have bound : seam.pair.left.before.length + 0 <
      (seam.pair.left.before ++ seam.pair.left.face :: seam.pair.left.after).length := by
    simp only [List.length_append, List.length_cons, Nat.add_zero, -eq_self, -iff_self]
    omega0
  have read := Purelib.Data.List.Append.getElem_append_right seam.pair.left.before
    (seam.pair.left.face :: seam.pair.left.after) 0 (Nat.zero_lt_succ _) bound
  exact (getElem_congr seam.pair.left.split_eq seam.leftPosition_val seam.seam.val.2.source.isLt).trans
    (read.trans (by rfl))

/-- The later indexed seam position reads the pair's original later face. -/
theorem IndexedSeamPair.originalRight_face {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    faces[seam.seam.val.1.source.val]'seam.seam.val.1.source.isLt = seam.pair.right.face := by
  let earlier := seam.pair.left.before ++ seam.pair.left.face :: seam.pair.right.before
  have listEq : faces = earlier ++ seam.pair.right.face :: seam.pair.right.after := by
    calc
      faces = seam.pair.left.before ++ seam.pair.left.face :: seam.pair.left.after := seam.pair.left.split_eq
      _ = seam.pair.left.before ++ seam.pair.left.face ::
          (seam.pair.right.before ++ seam.pair.right.face :: seam.pair.right.after) :=
        congrArg (fun tail => seam.pair.left.before ++ seam.pair.left.face :: tail) seam.pair.right.split_eq
      _ = earlier ++ seam.pair.right.face :: seam.pair.right.after := by
        simp only [earlier, List.append_assoc, List.cons_append, -eq_self, -iff_self]
        rfl
  have position : seam.seam.val.1.source.val = earlier.length := by
    rw [seam.rightPosition_val]
    simp only [earlier, List.length_append, List.length_cons, -eq_self, -iff_self]
    rfl
  have bound : earlier.length + 0 < (earlier ++ seam.pair.right.face :: seam.pair.right.after).length := by
    simp only [List.length_append, List.length_cons, Nat.add_zero, -eq_self, -iff_self]
    omega0
  have read := Purelib.Data.List.Append.getElem_append_right earlier
    (seam.pair.right.face :: seam.pair.right.after) 0 (Nat.zero_lt_succ _) bound
  exact (getElem_congr listEq position seam.seam.val.1.source.isLt).trans (read.trans (by rfl))

/-- The reverse seam slot has the endpoints of the actual earlier face presentation. -/
theorem IndexedSeamPair.reverseSide_faceCoordinates {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    coordinateSide seam.pair.left.face seam.reverseSide.val.first = (seam.last, seam.first) := by
  have read := seam.reverseSide.coordinates
  have face := congrArg (fun value => coordinateSide value seam.reverseSide.val.first) seam.originalLeft_face
  have ends : sourceCoordinates faces seam.reverseSide.val = (seam.last, seam.first) :=
    seam.seam.property.1.trans (congrArg Prod.swap seam.coordinates)
  exact face.symm.trans (read.symm.trans ends)

/-- The forward seam slot has the endpoints of the actual later face presentation. -/
theorem IndexedSeamPair.forwardSide_faceCoordinates {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    coordinateSide seam.pair.right.face seam.forwardSide.val.first = (seam.first, seam.last) := by
  have read := seam.forwardSide.coordinates
  have face := congrArg (fun value => coordinateSide value seam.forwardSide.val.first) seam.originalRight_face
  exact face.symm.trans (read.symm.trans seam.coordinates)

/-- The next cyclic side begins at the selected side's endpoint and ends at its opposite corner. -/
theorem coordinateSide_next (face : CoordinateTriangle) (side : Fin 3) :
    coordinateSide face (rotatedSideIndex side (rotatedSideIndex side 1)) =
      ((coordinateSide face side).2, coordinateOpposite face side) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl

/-- The previous cyclic side begins at the opposite corner and ends at the selected side's start. -/
theorem coordinateSide_previous (face : CoordinateTriangle) (side : Fin 3) :
    coordinateSide face (rotatedSideIndex side (rotatedSideIndex side 2)) =
      (coordinateOpposite face side, (coordinateSide face side).1) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl

/-- The original side after the removed reverse side in the earlier face. -/
@[expose] def IndexedSeamPair.leftNext {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    IndexedSide faces :=
  indexedSideAt seam.reverseSide.val.source
    (rotatedSideIndex seam.reverseSide.val.first (rotatedSideIndex seam.reverseSide.val.first 1))

/-- The original side before the removed reverse side in the earlier face. -/
@[expose] def IndexedSeamPair.leftPrevious {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    IndexedSide faces :=
  indexedSideAt seam.reverseSide.val.source
    (rotatedSideIndex seam.reverseSide.val.first (rotatedSideIndex seam.reverseSide.val.first 2))

/-- The original side after the removed forward side in the later face. -/
@[expose] def IndexedSeamPair.rightNext {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    IndexedSide faces :=
  indexedSideAt seam.forwardSide.val.source
    (rotatedSideIndex seam.forwardSide.val.first (rotatedSideIndex seam.forwardSide.val.first 1))

/-- The original side before the removed forward side in the later face. -/
@[expose] def IndexedSeamPair.rightPrevious {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    IndexedSide faces :=
  indexedSideAt seam.forwardSide.val.source
    (rotatedSideIndex seam.forwardSide.val.first (rotatedSideIndex seam.forwardSide.val.first 2))

/-- The two surviving earlier-face sides read the retained earlier opposite coordinate. -/
theorem IndexedSeamPair.leftSurvivors_coordinates {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    sourceCoordinates faces seam.leftNext.val = (seam.first, seam.pair.left.opposite) ∧
      sourceCoordinates faces seam.leftPrevious.val = (seam.pair.left.opposite, seam.last) := by
  have ends := seam.reverseSide_faceCoordinates
  have opposite := CyclicFace.indexed_opposite seam.reverseSide.val.first seam.pair.left.cycle ends
  have next := coordinateSide_next seam.pair.left.face seam.reverseSide.val.first
  have previous := coordinateSide_previous seam.pair.left.face seam.reverseSide.val.first
  rw [ends, opposite] at next previous
  constructor
  · have read := seam.leftNext.coordinates
    have face := congrArg (fun value => coordinateSide value seam.leftNext.val.first) seam.originalLeft_face
    exact read.trans (face.trans next)
  · have read := seam.leftPrevious.coordinates
    have face := congrArg (fun value => coordinateSide value seam.leftPrevious.val.first) seam.originalLeft_face
    exact read.trans (face.trans previous)

/-- The two surviving later-face sides read the retained later opposite coordinate. -/
theorem IndexedSeamPair.rightSurvivors_coordinates {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    sourceCoordinates faces seam.rightNext.val = (seam.last, seam.pair.right.opposite) ∧
      sourceCoordinates faces seam.rightPrevious.val = (seam.pair.right.opposite, seam.first) := by
  have ends := seam.forwardSide_faceCoordinates
  have opposite := CyclicFace.indexed_opposite seam.forwardSide.val.first seam.pair.right.cycle ends
  have next := coordinateSide_next seam.pair.right.face seam.forwardSide.val.first
  have previous := coordinateSide_previous seam.pair.right.face seam.forwardSide.val.first
  rw [ends, opposite] at next previous
  constructor
  · have read := seam.rightNext.coordinates
    have face := congrArg (fun value => coordinateSide value seam.rightNext.val.first) seam.originalRight_face
    exact read.trans (face.trans next)
  · have read := seam.rightPrevious.coordinates
    have face := congrArg (fun value => coordinateSide value seam.rightPrevious.val.first) seam.originalRight_face
    exact read.trans (face.trans previous)

/-- Applying the whole-position map to a selected face slot agrees with the local map. -/
theorem flipPosition_embed {count : Nat} (left right : Fin count) (distinct : left ≠ right)
    (leftRemoved rightRemoved : Fin 3) (slot : FlipSlots) :
    flipPosition left right leftRemoved rightRemoved (embedFlipSlot left right slot) =
      embedFlipSlot left right (flipSlot leftRemoved rightRemoved slot) := by
  unfold flipPosition
  rw [selectFlipSlot_embed left right distinct]

/-- Rotating a cyclic slot three times returns its original position. -/
theorem rotatedSideIndex_thrice (turn side : Fin 3) :
    rotatedSideIndex turn (rotatedSideIndex turn (rotatedSideIndex turn side)) = side := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) turn <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;> rfl

/-- The next original earlier-face side lands at the earlier flipped face's first side. -/
theorem IndexedSeamPair.flipPositions_leftNext {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    seam.flipPositions (.inl (seam.leftNext.val.source, seam.leftNext.val.first)) =
      .inl (seam.flippedLeftIndex, 0) := by
  unfold IndexedSeamPair.flipPositions
  change castFlipPositions _ (flipPosition _ _ _ _ (embedFlipSlot seam.seam.val.2.source
    seam.seam.val.1.source (.inl (true,
    rotatedSideIndex seam.seam.val.2.first (rotatedSideIndex seam.seam.val.2.first 1))))) = _
  rw [flipPosition_embed _ _ seam.facePositions_distinct]
  simp only [flipSlot, rotatedSideIndex_thrice, embedFlipSlot, castFlipPositions, -eq_self, -iff_self]
  rfl

/-- The previous original earlier-face side lands at the later flipped face's first side. -/
theorem IndexedSeamPair.flipPositions_leftPrevious {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    seam.flipPositions (.inl (seam.leftPrevious.val.source, seam.leftPrevious.val.first)) =
      .inl (seam.flippedRightIndex, 0) := by
  unfold IndexedSeamPair.flipPositions
  change castFlipPositions _ (flipPosition _ _ _ _ (embedFlipSlot seam.seam.val.2.source
    seam.seam.val.1.source (.inl (true,
    rotatedSideIndex seam.seam.val.2.first (rotatedSideIndex seam.seam.val.2.first 2))))) = _
  rw [flipPosition_embed _ _ seam.facePositions_distinct]
  simp only [flipSlot, rotatedSideIndex_thrice, embedFlipSlot, castFlipPositions, -eq_self, -iff_self]
  rfl

/-- The next original later-face side lands at the later flipped face's second side. -/
theorem IndexedSeamPair.flipPositions_rightNext {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    seam.flipPositions (.inl (seam.rightNext.val.source, seam.rightNext.val.first)) =
      .inl (seam.flippedRightIndex, 1) := by
  unfold IndexedSeamPair.flipPositions
  change castFlipPositions _ (flipPosition _ _ _ _ (embedFlipSlot seam.seam.val.2.source
    seam.seam.val.1.source (.inl (false,
    rotatedSideIndex seam.seam.val.1.first (rotatedSideIndex seam.seam.val.1.first 1))))) = _
  rw [flipPosition_embed _ _ seam.facePositions_distinct]
  simp only [flipSlot, rotatedSideIndex_thrice, embedFlipSlot, castFlipPositions, -eq_self, -iff_self]
  rfl

/-- The previous original later-face side lands at the earlier flipped face's third side. -/
theorem IndexedSeamPair.flipPositions_rightPrevious {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    seam.flipPositions (.inl (seam.rightPrevious.val.source, seam.rightPrevious.val.first)) =
      .inl (seam.flippedLeftIndex, 2) := by
  unfold IndexedSeamPair.flipPositions
  change castFlipPositions _ (flipPosition _ _ _ _ (embedFlipSlot seam.seam.val.2.source
    seam.seam.val.1.source (.inl (false,
    rotatedSideIndex seam.seam.val.1.first (rotatedSideIndex seam.seam.val.1.first 2))))) = _
  rw [flipPosition_embed _ _ seam.facePositions_distinct]
  simp only [flipSlot, rotatedSideIndex_thrice, embedFlipSlot, castFlipPositions, -eq_self, -iff_self]
  rfl

/-- All four surviving sides read the same coordinates at their actual flipped positions. -/
theorem IndexedSeamPair.survivors_coordinates {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) :
    sourceCoordinates faces seam.leftNext.val =
        sourceCoordinates seam.pair.flippedFaces (indexedSideAt seam.flippedLeftIndex 0).val ∧
      sourceCoordinates faces seam.leftPrevious.val =
        sourceCoordinates seam.pair.flippedFaces (indexedSideAt seam.flippedRightIndex 0).val ∧
      sourceCoordinates faces seam.rightNext.val =
        sourceCoordinates seam.pair.flippedFaces (indexedSideAt seam.flippedRightIndex 1).val ∧
      sourceCoordinates faces seam.rightPrevious.val =
        sourceCoordinates seam.pair.flippedFaces (indexedSideAt seam.flippedLeftIndex 2).val := by
  have leftZero := (indexedSideAt seam.flippedLeftIndex 0).coordinates
  have leftTwo := (indexedSideAt seam.flippedLeftIndex 2).coordinates
  have rightZero := (indexedSideAt seam.flippedRightIndex 0).coordinates
  have rightOne := (indexedSideAt seam.flippedRightIndex 1).coordinates
  change sourceCoordinates seam.pair.flippedFaces (indexedSideAt seam.flippedLeftIndex 0).val =
    coordinateSide (seam.pair.flippedFaces[seam.flippedLeftIndex.val]'seam.flippedLeftIndex.isLt) 0 at leftZero
  change sourceCoordinates seam.pair.flippedFaces (indexedSideAt seam.flippedLeftIndex 2).val =
    coordinateSide (seam.pair.flippedFaces[seam.flippedLeftIndex.val]'seam.flippedLeftIndex.isLt) 2 at leftTwo
  change sourceCoordinates seam.pair.flippedFaces (indexedSideAt seam.flippedRightIndex 0).val =
    coordinateSide (seam.pair.flippedFaces[seam.flippedRightIndex.val]'seam.flippedRightIndex.isLt) 0 at rightZero
  change sourceCoordinates seam.pair.flippedFaces (indexedSideAt seam.flippedRightIndex 1).val =
    coordinateSide (seam.pair.flippedFaces[seam.flippedRightIndex.val]'seam.flippedRightIndex.isLt) 1 at rightOne
  exact ⟨seam.leftSurvivors_coordinates.1.trans
      (leftZero.trans (congrArg (fun face => coordinateSide face 0) seam.flippedLeft_face)).symm,
    seam.leftSurvivors_coordinates.2.trans
      (rightZero.trans (congrArg (fun face => coordinateSide face 0) seam.flippedRight_face)).symm,
    seam.rightSurvivors_coordinates.1.trans
      (rightOne.trans (congrArg (fun face => coordinateSide face 1) seam.flippedRight_face)).symm,
    seam.rightSurvivors_coordinates.2.trans
      (leftTwo.trans (congrArg (fun face => coordinateSide face 2) seam.flippedLeft_face)).symm⟩

private theorem unchanged_read {α : Type} (before after : List α) (old new : α) (index : Nat)
    (oldBound : index < (before ++ old :: after).length)
    (newBound : index < (before ++ new :: after).length) (different : index ≠ before.length) :
    (before ++ old :: after)[index]'oldBound = (before ++ new :: after)[index]'newBound := by
  induction before generalizing index with
  | nil =>
    cases index with
    | zero => exact (different rfl).elim
    | succ index => rfl
  | cons head tail ih =>
    cases index with
    | zero => rfl
    | succ index =>
      exact ih index (Nat.lt_of_succ_lt_succ oldBound) (Nat.lt_of_succ_lt_succ newBound)
        (fun same => different (congrArg Nat.succ same))

private theorem unchanged_pair_read {α : Type} (before middle after : List α) (oldLeft oldRight newLeft newRight : α)
    (index : Nat) (oldBound : index < (before ++ oldLeft :: (middle ++ oldRight :: after)).length)
    (newBound : index < (before ++ newLeft :: (middle ++ newRight :: after)).length)
    (leftDifferent : index ≠ before.length) (rightDifferent : index ≠ before.length + (middle.length + 1)) :
    (before ++ oldLeft :: (middle ++ oldRight :: after))[index]'oldBound =
      (before ++ newLeft :: (middle ++ newRight :: after))[index]'newBound := by
  let interim := before ++ newLeft :: (middle ++ oldRight :: after)
  let earlier := before ++ newLeft :: middle
  have interimBound : index < interim.length := by
    simp only [interim, List.length_append, List.length_cons, -eq_self, -iff_self] at oldBound ⊢
    exact oldBound
  have oldEq : interim = earlier ++ oldRight :: after := by
    simp only [interim, earlier, List.append_assoc, List.cons_append, -eq_self, -iff_self]
    rfl
  have newEq : before ++ newLeft :: (middle ++ newRight :: after) = earlier ++ newRight :: after := by
    simp only [earlier, List.append_assoc, List.cons_append, -eq_self, -iff_self]
    rfl
  have laterDifferent : index ≠ earlier.length := by
    intro same
    apply rightDifferent
    simpa only [earlier, List.length_append, List.length_cons, -eq_self, -iff_self] using same
  have oldLimit : index < (earlier ++ oldRight :: after).length := (congrArg List.length oldEq) ▸ interimBound
  have newLimit : index < (earlier ++ newRight :: after).length := (congrArg List.length newEq) ▸ newBound
  have first := unchanged_read before (middle ++ oldRight :: after) oldLeft newLeft index
    oldBound interimBound leftDifferent
  have second := unchanged_read earlier after oldRight newRight index oldLimit newLimit laterDifferent
  exact first.trans ((getElem_congr oldEq rfl interimBound).trans
    (second.trans (getElem_congr newEq rfl newBound).symm))

/-- Any face occurrence away from the selected pair is unchanged by the actual flip. -/
theorem IndexedSeamPair.untouched_face {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces)
    (face : Fin faces.length) (notLeft : face ≠ seam.reverseSide.val.source)
    (notRight : face ≠ seam.forwardSide.val.source) :
    faces[face.val]'face.isLt =
      seam.pair.flippedFaces[(face.cast seam.pair.flippedFaces_length.symm).val]'
        (face.cast seam.pair.flippedFaces_length.symm).isLt := by
  have original : faces = seam.pair.left.before ++ seam.pair.left.face ::
      (seam.pair.right.before ++ seam.pair.right.face :: seam.pair.right.after) :=
    seam.pair.left.split_eq.trans (congrArg (fun tail => seam.pair.left.before ++ seam.pair.left.face :: tail)
      seam.pair.right.split_eq)
  have leftDifferent : face.val ≠ seam.pair.left.before.length := by
    intro same
    apply notLeft
    exact Fin.ext (same.trans seam.leftPosition_val.symm)
  have rightDifferent : face.val ≠ seam.pair.left.before.length + (seam.pair.right.before.length + 1) := by
    intro same
    apply notRight
    exact Fin.ext (same.trans seam.rightPosition_val.symm)
  have oldBound : face.val < (seam.pair.left.before ++ seam.pair.left.face ::
      (seam.pair.right.before ++ seam.pair.right.face :: seam.pair.right.after)).length :=
    (congrArg List.length original) ▸ face.isLt
  have newBound : face.val < (seam.pair.left.before ++
      (⟨seam.first, seam.pair.left.opposite, seam.pair.right.opposite⟩ : CoordinateTriangle) ::
      (seam.pair.right.before ++ ⟨seam.pair.left.opposite, seam.last, seam.pair.right.opposite⟩ ::
        seam.pair.right.after)).length := (face.cast seam.pair.flippedFaces_length.symm).isLt
  exact (getElem_congr original rfl face.isLt).trans
    (unchanged_pair_read seam.pair.left.before seam.pair.right.before seam.pair.right.after
      seam.pair.left.face seam.pair.right.face ⟨seam.first, seam.pair.left.opposite, seam.pair.right.opposite⟩
      ⟨seam.pair.left.opposite, seam.last, seam.pair.right.opposite⟩ face.val oldBound newBound
      leftDifferent rightDifferent)

/-- An untouched indexed side maps to the same face and side indices in the actual flipped list. -/
theorem IndexedSeamPair.flipPositions_untouched {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces)
    (notLeft : side.val.source ≠ seam.reverseSide.val.source)
    (notRight : side.val.source ≠ seam.forwardSide.val.source) :
    seam.flipPositions (.inl (side.val.source, side.val.first)) =
      .inl (side.val.source.cast seam.pair.flippedFaces_length.symm, side.val.first) := by
  have left : side.val.source ≠ seam.seam.val.2.source := notLeft
  have right : side.val.source ≠ seam.seam.val.1.source := notRight
  have selected : selectFlipSlot seam.seam.val.2.source seam.seam.val.1.source
      (.inl (side.val.source, side.val.first)) = none := by
    change (if side.val.source = seam.seam.val.2.source then _
      else if side.val.source = seam.seam.val.1.source then _ else _) = none
    rw [ite_eq_right left, ite_eq_right right]
  simp only [IndexedSeamPair.flipPositions, flipPosition, selected, castFlipPositions, -eq_self, -iff_self]
  rfl

/-- An untouched original indexed side reads the same coordinates at its actual output position. -/
theorem IndexedSeamPair.untouched_coordinates {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces)
    (notLeft : side.val.source ≠ seam.reverseSide.val.source)
    (notRight : side.val.source ≠ seam.forwardSide.val.source) :
    sourceCoordinates faces side.val = sourceCoordinates seam.pair.flippedFaces
      (indexedSideAt (side.val.source.cast seam.pair.flippedFaces_length.symm) side.val.first).val := by
  have sameFace := seam.untouched_face side.val.source notLeft notRight
  have oldRead := side.coordinates
  have newRead := (indexedSideAt (side.val.source.cast seam.pair.flippedFaces_length.symm) side.val.first).coordinates
  exact oldRead.trans ((congrArg (fun face => coordinateSide face side.val.first) sameFace).trans newRead.symm)

/-- The retained reverse side uses the seam's earlier source face index. -/
theorem IndexedSeamPair.reverseSide_source {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    seam.reverseSide.val.source = seam.seam.val.2.source := (rfl)

/-- The retained forward side uses the seam's later source face index. -/
theorem IndexedSeamPair.forwardSide_source {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    seam.forwardSide.val.source = seam.seam.val.1.source := (rfl)

/-- Every original cyclic side is the selected side, its next side, or its previous side. -/
theorem cyclicSide_partition (selected side : Fin 3) :
    side = selected ∨
      side = rotatedSideIndex selected (rotatedSideIndex selected 1) ∨
      side = rotatedSideIndex selected (rotatedSideIndex selected 2) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) selected <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

/-- Classify every original indexed side by its actual position in the retained face pair.

The selected face and side indices determine the two removed occurrences and
four surviving local occurrences. Every other face occurrence is untouched.
-/
theorem IndexedSeamPair.originalSide_partition {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces) :
    (side.val.source = seam.reverseSide.val.source ∧ side.val.first = seam.reverseSide.val.first) ∨
    (side.val.source = seam.leftNext.val.source ∧ side.val.first = seam.leftNext.val.first) ∨
    (side.val.source = seam.leftPrevious.val.source ∧ side.val.first = seam.leftPrevious.val.first) ∨
    (side.val.source = seam.forwardSide.val.source ∧ side.val.first = seam.forwardSide.val.first) ∨
    (side.val.source = seam.rightNext.val.source ∧ side.val.first = seam.rightNext.val.first) ∨
    (side.val.source = seam.rightPrevious.val.source ∧ side.val.first = seam.rightPrevious.val.first) ∨
    (side.val.source ≠ seam.reverseSide.val.source ∧ side.val.source ≠ seam.forwardSide.val.source) := by
  by_cases left : side.val.source = seam.reverseSide.val.source
  · rcases cyclicSide_partition seam.reverseSide.val.first side.val.first with removed | next | previous
    · exact .inl ⟨left, removed⟩
    · exact .inr (.inl ⟨left, next⟩)
    · exact .inr (.inr (.inl ⟨left, previous⟩))
  · by_cases right : side.val.source = seam.forwardSide.val.source
    · rcases cyclicSide_partition seam.forwardSide.val.first side.val.first with removed | next | previous
      · exact .inr (.inr (.inr (.inl ⟨right, removed⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨right, next⟩))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨right, previous⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨left, right⟩)))))

end Purelib.Geometry.Triangles.BoxRefinement
