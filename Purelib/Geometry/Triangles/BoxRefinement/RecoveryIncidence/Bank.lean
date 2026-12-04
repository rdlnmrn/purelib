module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence
public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Indexed occurrences surviving one original seam flip -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

private instance survivalDecision {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces)
    (side : IndexedSide faces) : Decidable (seam.SideSurvives side) := by
  unfold IndexedSeamPair.SideSurvives
  infer_instance

set_option genInjectivity false in
/-- A surviving occurrence keeps the exact original indexed side and its survival proof. -/
structure FlipOccurrence {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) where
  /-- The original face and cyclic side indices. -/
  original : IndexedSide faces
  /-- The selected flip does not remove this side. -/
  survives : seam.SideSurvives original

constructive_injectivity FlipOccurrence

/-- Read the occurrence at its actual position after the selected flip. -/
def FlipOccurrence.output {faces : List CoordinateTriangle} {seam : IndexedSeamPair faces}
    (entry : FlipOccurrence seam) : IndexedSide seam.pair.flippedFaces :=
  seam.flipSide entry.original entry.survives

/-- Enumerate the surviving entries of an original ordered indexed-side list. -/
def IndexedSeamPair.survivingOccurrences {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) : List (IndexedSide faces) → List (FlipOccurrence seam)
  | [] => []
  | side :: rest =>
    if survives : seam.SideSurvives side then
      ⟨side, survives⟩ :: seam.survivingOccurrences rest
    else seam.survivingOccurrences rest

/-- A surviving original list member occurs in the corresponding filtered list. -/
theorem IndexedSeamPair.mem_survivingOccurrences {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (sides : List (IndexedSide faces))
    (side : IndexedSide faces) (member : side ∈ sides) (survives : seam.SideSurvives side) :
    (⟨side, survives⟩ : FlipOccurrence seam) ∈ seam.survivingOccurrences sides := by
  induction sides with
  | nil => cases member
  | cons first rest ih =>
    cases member with
    | head =>
      change (⟨side, survives⟩ : FlipOccurrence seam) ∈
        (if h : seam.SideSurvives side then ⟨side, h⟩ :: seam.survivingOccurrences rest
          else seam.survivingOccurrences rest)
      rw [dite_eq_left survives]
      exact List.Mem.head _
    | tail _ member =>
      by_cases h : seam.SideSurvives first
      · change (⟨side, survives⟩ : FlipOccurrence seam) ∈
          (if h : seam.SideSurvives first then ⟨first, h⟩ :: seam.survivingOccurrences rest
            else seam.survivingOccurrences rest)
        rw [dite_eq_left h]
        exact List.Mem.tail _ (ih member)
      · change (⟨side, survives⟩ : FlipOccurrence seam) ∈
          (if h : seam.SideSurvives first then ⟨first, h⟩ :: seam.survivingOccurrences rest
            else seam.survivingOccurrences rest)
        rw [dite_eq_right h]
        exact ih member

/-- Every enumerated survivor reads back to an occurrence in the supplied original list. -/
theorem IndexedSeamPair.survivingOccurrences_original {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (sides : List (IndexedSide faces))
    (entry : FlipOccurrence seam) (member : entry ∈ seam.survivingOccurrences sides) :
    entry.original ∈ sides := by
  induction sides with
  | nil => cases member
  | cons first rest ih =>
    change entry ∈ (if h : seam.SideSurvives first then
      ⟨first, h⟩ :: seam.survivingOccurrences rest else seam.survivingOccurrences rest) at member
    by_cases survives : seam.SideSurvives first
    · rw [dite_eq_left survives] at member
      cases member with
      | head => exact List.Mem.head _
      | tail _ later => exact List.Mem.tail _ (ih later)
    · rw [dite_eq_right survives] at member
      exact List.Mem.tail _ (ih member)

/-- An original indexed side survives precisely when it is neither removed seam slot. -/
theorem IndexedSeamPair.sideSurvives_iff {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces) :
    seam.SideSurvives side ↔ side ≠ seam.reverseSide ∧ side ≠ seam.forwardSide := by
  constructor
  · intro survives
    constructor
    · intro same
      cases same
      exact survives.1 seam.flipPositions_removedReverse
    · intro same
      cases same
      exact survives.2 seam.flipPositions_removedForward
  · intro different
    constructor
    · intro removed
      have position := (seam.removedSide_iff side true).mp removed
      change (side.val.source, side.val.first) =
        (seam.reverseSide.val.source, seam.reverseSide.val.first) at position
      exact different.1 (Subtype.ext (indexedSide_eq_of_indices _ _
        (congrArg Prod.fst position) (congrArg Prod.snd position)))
    · intro removed
      have position := (seam.removedSide_iff side false).mp removed
      change (side.val.source, side.val.first) =
        (seam.forwardSide.val.source, seam.forwardSide.val.first) at position
      exact different.2 (Subtype.ext (indexedSide_eq_of_indices _ _
        (congrArg Prod.fst position) (congrArg Prod.snd position)))

/-- The surviving occurrences retain their directed source coordinates. -/
theorem FlipOccurrence.coordinates {faces : List CoordinateTriangle} {seam : IndexedSeamPair faces}
    (entry : FlipOccurrence seam) :
    sourceCoordinates faces entry.original.val = sourceCoordinates seam.pair.flippedFaces entry.output.val :=
  seam.flipSide_coordinates entry.original entry.survives

/-- The output face and side slots are the actual flip image of the original slots. -/
theorem FlipOccurrence.position {faces : List CoordinateTriangle} {seam : IndexedSeamPair faces}
    (entry : FlipOccurrence seam) :
    seam.flipPositions (.inl (entry.original.val.source, entry.original.val.first)) =
      .inl (entry.output.val.source, entry.output.val.first) :=
  seam.flipSide_position entry.original entry.survives

/-- The inserted diagonal is an indexed seam of the actual flipped faces. -/
def IndexedSeamPair.insertedIndexedSeam {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) : IndexedSeam seam.pair.flippedFaces :=
  ⟨(seam.insertedForward.val, seam.insertedReverse.val), seam.inserted_opposite⟩

/-- Transport both surviving sides of an original indexed seam as one indexed seam.

Both original survival proofs are required. The new seam keeps their actual
output slots and does not search for an opposite side by coordinates.
-/
def IndexedSeamPair.flipIndexedSeam {faces : List CoordinateTriangle}
    (seam pair : IndexedSeamPair faces) (forward : seam.SideSurvives pair.forwardSide)
    (reverse : seam.SideSurvives pair.reverseSide) : IndexedSeam seam.pair.flippedFaces := by
  let newForward := seam.flipSide pair.forwardSide forward
  let newReverse := seam.flipSide pair.reverseSide reverse
  have reverseFace : faces[pair.reverseSide.val.source.val]'pair.reverseSide.val.source.isLt = pair.pair.left.face := by
    rw [pair.reverseSide_source]
    exact pair.originalLeft_face
  have forwardFace :
      faces[pair.forwardSide.val.source.val]'pair.forwardSide.val.source.isLt = pair.pair.right.face := by
    rw [pair.forwardSide_source]
    exact pair.originalRight_face
  have reverseCoordinates : sourceCoordinates faces pair.reverseSide.val = (pair.last, pair.first) :=
    pair.reverseSide.coordinates.trans ((congrArg (fun face => coordinateSide face pair.reverseSide.val.first)
      reverseFace).trans pair.reverseSide_faceCoordinates)
  have forwardCoordinates : sourceCoordinates faces pair.forwardSide.val = (pair.first, pair.last) :=
    pair.forwardSide.coordinates.trans ((congrArg (fun face => coordinateSide face pair.forwardSide.val.first)
      forwardFace).trans pair.forwardSide_faceCoordinates)
  have opposite : sourceCoordinates seam.pair.flippedFaces newReverse.val =
      (sourceCoordinates seam.pair.flippedFaces newForward.val).swap :=
    (seam.flipSide_coordinates pair.reverseSide reverse).symm.trans
      (reverseCoordinates.trans ((congrArg Prod.swap forwardCoordinates).symm.trans
        (congrArg Prod.swap (seam.flipSide_coordinates pair.forwardSide forward))))
  have distinct : newForward.val ≠ newReverse.val := by
    intro same
    have original := seam.flipSide_injective pair.forwardSide pair.reverseSide forward reverse (Subtype.ext same)
    have source := congrArg (fun side : IndexedSide faces => side.val.source) original
    rw [pair.forwardSide_source, pair.reverseSide_source, ← pair.rightIndex, ← pair.leftIndex] at source
    exact (Nat.ne_of_lt pair.pair.faceIndices_lt) (congrArg Fin.val source.symm)
  exact ⟨(newForward.val, newReverse.val), opposite, distinct⟩

/-- Attempt to transport an original seam, retaining either the paired output or the missing side.

The obstruction identifies which original indexed occurrence the selected
flip removes. It does not infer a new partner from coincident coordinates.
-/
def IndexedSeamPair.flipIndexedSeamAttempt {faces : List CoordinateTriangle}
    (seam pair : IndexedSeamPair faces) :
    {result : IndexedSeam seam.pair.flippedFaces //
      ∃ forward : seam.SideSurvives pair.forwardSide, ∃ reverse : seam.SideSurvives pair.reverseSide,
        result = seam.flipIndexedSeam pair forward reverse} ⊕
    {_unit : Unit // ¬ seam.SideSurvives pair.forwardSide ∨ ¬ seam.SideSurvives pair.reverseSide} :=
  if forward : seam.SideSurvives pair.forwardSide then
    if reverse : seam.SideSurvives pair.reverseSide then
      .inl ⟨seam.flipIndexedSeam pair forward reverse, forward, reverse, rfl⟩
    else .inr ⟨(), Or.inr reverse⟩
  else .inr ⟨(), Or.inl forward⟩

/-- Transport an original loop, or retain proof that its indexed side was removed. -/
def IndexedSeamPair.flipLoopAttempt {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (loop : IndexedLoop faces) :
    {result : IndexedLoop seam.pair.flippedFaces //
      ∃ survives : seam.SideSurvives loop.side, result = loop.flip seam survives} ⊕
    {_unit : Unit // ¬ seam.SideSurvives loop.side} :=
  if survives : seam.SideSurvives loop.side then
    .inl ⟨loop.flip seam survives, survives, rfl⟩
  else .inr ⟨(), survives⟩

/-- The actual original boundary, pair-side and loop banks after one selected flip.

The original indices select the source lists. Each surviving entry retains its
original face and side, and the inserted pair is the actual pair from the flip.
-/
@[expose] def LineSequence.OriginalIncidenceWork.flipOccurrenceBank
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (selected : Fin retained.indexedSeams.1.length) :=
  let seam := retained.indexedSeams.1[selected.val]'selected.isLt
  (fun original : Fin 3 => seam.survivingOccurrences (retained.boundarySides original),
    fun index : Fin retained.indexedSeams.1.length =>
      let pair := retained.indexedSeams.1[index.val]'index.isLt
      seam.survivingOccurrences [pair.reverseSide, pair.forwardSide],
    fun index : Fin retained.indexedSeams.2.length =>
      let loop := retained.indexedSeams.2[index.val]'index.isLt
      seam.survivingOccurrences [loop.side],
    (seam.insertedForward, seam.insertedReverse),
    fun index : Fin retained.indexedSeams.1.length =>
      seam.flipIndexedSeamAttempt (retained.indexedSeams.1[index.val]'index.isLt),
    fun index : Fin retained.indexedSeams.2.length =>
      seam.flipLoopAttempt (retained.indexedSeams.2[index.val]'index.isLt))

/-- Every output side is represented by a surviving original bank entry or the inserted pair. -/
theorem LineSequence.OriginalIncidenceWork.flipOccurrenceBank_cover
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (selected : Fin retained.indexedSeams.1.length)
    (target : IndexedSide (retained.indexedSeams.1[selected.val]'selected.isLt).pair.flippedFaces) :
    let seam := retained.indexedSeams.1[selected.val]'selected.isLt
    (∃ original : Fin 3, ∃ entry ∈ seam.survivingOccurrences (retained.boundarySides original),
      entry.output = target) ∨
    (∃ index : Fin retained.indexedSeams.1.length,
      let pair := retained.indexedSeams.1[index.val]'index.isLt
      ∃ entry ∈ seam.survivingOccurrences [pair.reverseSide, pair.forwardSide], entry.output = target) ∨
    (∃ index : Fin retained.indexedSeams.2.length,
      let loop := retained.indexedSeams.2[index.val]'index.isLt
      ∃ entry ∈ seam.survivingOccurrences [loop.side], entry.output = target) ∨
    target = seam.insertedForward ∨ target = seam.insertedReverse := by
  let seam := retained.indexedSeams.1[selected.val]'selected.isLt
  rcases retained.flip_classify selected target with original | inserted | inserted
  · obtain ⟨side, survives, same, _, _, boundary | paired | looped⟩ := original
    · obtain ⟨parent, member⟩ := boundary
      exact Or.inl ⟨parent, ⟨side, survives⟩,
        seam.mem_survivingOccurrences _ side member survives, same⟩
    · obtain ⟨index, member⟩ := paired
      have inPair : side ∈ [(retained.indexedSeams.1[index.val]'index.isLt).reverseSide,
          (retained.indexedSeams.1[index.val]'index.isLt).forwardSide] := by
        cases member with
        | inl sameSide => cases sameSide; exact List.Mem.head _
        | inr sameSide => cases sameSide; exact List.Mem.tail _ (List.Mem.head _)
      exact Or.inr (Or.inl ⟨index, ⟨side, survives⟩,
        seam.mem_survivingOccurrences _ side inPair survives, same⟩)
    · obtain ⟨index, sameSide⟩ := looped
      have inLoop : side ∈ [(retained.indexedSeams.2[index.val]'index.isLt).side] := by
        cases sameSide
        exact List.Mem.head _
      exact Or.inr (Or.inr (Or.inl ⟨index, ⟨side, survives⟩,
        seam.mem_survivingOccurrences _ side inLoop survives, same⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl inserted)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr inserted)))

/-- The bank data attached to a tracked selection outcome.

A matched result retains the bank built from that exact selected seam index.
An unmatched or exhausted result retains the original status without claiming
that a bank could be constructed.
-/
@[expose] def RecoverySelectionResult.OccurrenceStatus.Bank
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) (result : RecoverySelectionResult (recoveryCandidates work.leaves first last))
    (status : result.OccurrenceStatus retained first last) : Type :=
  match result, status with
  | .found _, .inl matched =>
    {bank : type_of% (retained.flipOccurrenceBank matched.val) //
      bank = retained.flipOccurrenceBank matched.val}
  | .found _, .inr _ => Unit
  | .exhausted .., _ => Unit

/-- Run the original tracked selection once and retain its matched one-flip bank.

The result and its complete original occurrence status are retained unchanged;
only a matched found branch constructs the bank at its actual seam index.
-/
@[expose] def LineSequence.OriginalIncidenceWork.selectRecoveryBank
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) :
    Σ result : RecoverySelectionResult (recoveryCandidates work.leaves first last),
      Σ status : result.OccurrenceStatus retained first last, status.Bank retained first last result :=
  let tracked := retained.selectRecoveryTracked first last
  ⟨tracked.1, tracked.2, match tracked.1, tracked.2 with
    | .found _, .inl matched => ⟨retained.flipOccurrenceBank matched.val, rfl⟩
    | .found _, .inr _ => ()
    | .exhausted .., _ => ()⟩

/-- The bank operation retains the exact original selection result and occurrence status. -/
theorem LineSequence.OriginalIncidenceWork.selectRecoveryBank_tracked
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) :
    (retained.selectRecoveryBank first last).1 = (retained.selectRecoveryTracked first last).1 ∧
    (retained.selectRecoveryBank first last).2.1 = (retained.selectRecoveryTracked first last).2 :=
  ⟨rfl, rfl⟩

end Purelib.Geometry.Triangles.BoxRefinement
