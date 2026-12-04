module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
-- Reduce the original currentBank constructor to its actual indexed input lists.
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Map

/-! # Coverage of the initial incidence bank through a flip -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A transported seam's first slot is the flip image of its first input slot. -/
theorem CyclicIndexedSeam.flip_first {faces : List CoordinateTriangle}
    (seam : CyclicIndexedSeam faces) (pair : IndexedSeamPair faces)
    (first : pair.SideSurvives seam.first) (second : pair.SideSurvives seam.second) :
    (seam.flip pair first second).first = pair.flipSide seam.first first := (rfl)

/-- A transported seam's second slot is the flip image of its second input slot. -/
theorem CyclicIndexedSeam.flip_second {faces : List CoordinateTriangle}
    (seam : CyclicIndexedSeam faces) (pair : IndexedSeamPair faces)
    (first : pair.SideSurvives seam.first) (second : pair.SideSurvives seam.second) :
    (seam.flip pair first second).second = pair.flipSide seam.second second := (rfl)

/-- An unmatched selected side in a stored seam has a different opposite face.

The absence proof is the finite result of searching the supplied seam list. If
the named orientation contains the exact tracked side, its opposite occurrence
has the selected forward reading; failure to match therefore proves that its
face differs from the selected candidate's later face. -/
theorem RecoverySelection.noMatch_opposite_face {faces : List CoordinateTriangle}
    {first last : Canonical} (selection : RecoverySelection (recoveryCandidates faces first last))
    (seams : List (CyclicIndexedSeam faces))
    (absent : ∀ index : Fin seams.length, ∀ direction : Bool,
      ¬ selection.SeamMatch (seams[index.val]'index.isLt) direction)
    (index : Fin seams.length) (direction : Bool)
    (tracked : (if direction then (seams[index.val]'index.isLt).second
      else (seams[index.val]'index.isLt).first) = selection.trackedSide) :
    (if direction then (seams[index.val]'index.isLt).first
      else (seams[index.val]'index.isLt).second).val.source ≠
        selection.selected.candidate.pair.rightFaceIndex := by
  let seam := seams[index.val]'index.isLt
  cases direction with
  | false =>
    change seam.first = selection.trackedSide at tracked
    change seam.second.val.source ≠ selection.selected.candidate.pair.rightFaceIndex
    intro face
    apply absent index false
    change seam.first = selection.trackedSide ∧
      seam.second.val.source = selection.selected.candidate.pair.rightFaceIndex ∧
      sourceCoordinates faces seam.second.val =
        (selection.selected.candidate.first, selection.selected.candidate.last)
    refine ⟨tracked, face, ?_⟩
    have opposite := seam.val.property.1
    change sourceCoordinates faces seam.second.val =
      (sourceCoordinates faces seam.first.val).swap at opposite
    rw [tracked, selection.trackedSide_spec.2.2.1] at opposite
    exact opposite
  | true =>
    change seam.second = selection.trackedSide at tracked
    change seam.first.val.source ≠ selection.selected.candidate.pair.rightFaceIndex
    intro face
    apply absent index true
    change seam.second = selection.trackedSide ∧
      seam.first.val.source = selection.selected.candidate.pair.rightFaceIndex ∧
      sourceCoordinates faces seam.first.val =
        (selection.selected.candidate.first, selection.selected.candidate.last)
    refine ⟨tracked, face, ?_⟩
    have opposite := seam.val.property.1
    change sourceCoordinates faces seam.second.val =
      (sourceCoordinates faces seam.first.val).swap at opposite
    rw [tracked, selection.trackedSide_spec.2.2.1] at opposite
    have forward := congrArg Prod.swap opposite
    rw [Prod.swap_swap] at forward
    exact forward.symm

/-- A surviving original entry occurs in the actual filtered output bank.

The output keeps the entry's original occurrence and uses the flip's exact
transported face and cyclic slot. -/
theorem IndexedSeamPair.mem_survivingOriginalSides {original faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (sides : List (OriginalSide original faces))
    (side : OriginalSide original faces) (member : side ∈ sides)
    (survives : pair.SideSurvives side.val.2) :
    ∃ output ∈ pair.survivingOriginalSides (pair.flipOriginalSides sides),
      output.val.1 = side.val.1 ∧ output.val.2 = pair.flipSide side.val.2 survives := by
  let output : OriginalSide original pair.pair.flippedFaces :=
    ⟨(side.val.1, pair.flipSide side.val.2 survives),
      side.property.trans (pair.flipSide_coordinates side.val.2 survives)⟩
  have attempt : side.flipAttempt pair = .inl ⟨output, survives, rfl, rfl⟩ := by
    unfold OriginalSide.flipAttempt
    rw [dite_eq_left survives]
  refine ⟨output, ?_, rfl, rfl⟩
  change output ∈ (sides.map fun side => (⟨side, side.flipAttempt pair⟩ :
    OriginalSideFlip (original := original) pair)).filterMap (fun attempt =>
    match attempt.2 with | .inl result => some result.val | .inr _ => none)
  apply Purelib.Data.List.FilterMap.mem_filterMap.mpr
  refine ⟨⟨side, side.flipAttempt pair⟩, ?_, ?_⟩
  · exact Purelib.Data.List.Map.mem_map_of_mem member
  · rw [attempt]

/-- A seam with two surviving slots occurs in the actual filtered seam bank.

The stored output is the transport of both named slots of the supplied seam.
Neither occurrence is reconstructed from its coordinate reading. -/
theorem IndexedSeamPair.mem_survivingCyclicSeams {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (seams : List (CyclicIndexedSeam faces))
    (seam : CyclicIndexedSeam faces) (member : seam ∈ seams)
    (first : pair.SideSurvives seam.first) (second : pair.SideSurvives seam.second) :
    seam.flip pair first second ∈ pair.survivingCyclicSeams (pair.flipCyclicSeams seams) := by
  have attempt : seam.flipAttempt pair = .inl ⟨seam.flip pair first second, first, second, rfl⟩ := by
    unfold CyclicIndexedSeam.flipAttempt
    rw [dite_eq_left first, dite_eq_left second]
  change seam.flip pair first second ∈ (seams.map fun seam =>
    (⟨seam, seam.flipAttempt pair⟩ : CyclicSeamFlip pair)).filterMap (fun attempt =>
    match attempt.2 with | .inl result => some result.val | .inr _ => none)
  apply Purelib.Data.List.FilterMap.mem_filterMap.mpr
  refine ⟨⟨seam, seam.flipAttempt pair⟩, ?_, ?_⟩
  · exact Purelib.Data.List.Map.mem_map_of_mem member
  · rw [attempt]

/-- A surviving input seam belongs to the actual output bank of the flip.

Both slots are supplied with survival proofs. The appended inserted seam is a
separate entry and is not used to identify a transported occurrence. -/
theorem LineSequence.OriginalIncidenceWork.CurrentBank.flip_seam_mem
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces)
    (pair : IndexedSeamPair faces) (seam : CyclicIndexedSeam faces) (member : seam ∈ bank.seams)
    (first : pair.SideSurvives seam.first) (second : pair.SideSurvives seam.second) :
    seam.flip pair first second ∈ (bank.flip pair).bank.seams := by
  change seam.flip pair first second ∈
    pair.survivingCyclicSeams (pair.flipCyclicSeams bank.seams) ++ [pair.insertedCyclicSeam]
  exact List.mem_append_left _ (pair.mem_survivingCyclicSeams bank.seams seam member first second)

/-- The retained seam attempt either appears in the output bank or identifies a removed slot.

The successful branch keeps the exact two survival proofs and transported seam.
The other branch proves which input slot fails to survive, without asserting a
global recovery obstruction. -/
theorem LineSequence.OriginalIncidenceWork.CurrentBank.flip_seam_attempt
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces)
    (pair : IndexedSeamPair faces) (seam : CyclicIndexedSeam faces) (member : seam ∈ bank.seams) :
    match seam.flipAttempt pair with
    | .inl output => output.val ∈ (bank.flip pair).bank.seams ∧
        ∃ first : pair.SideSurvives seam.first, ∃ second : pair.SideSurvives seam.second,
          output.val = seam.flip pair first second
    | .inr _ => ¬ pair.SideSurvives seam.first ∨ ¬ pair.SideSurvives seam.second := by
  cases seam.flipAttempt pair with
  | inl output =>
    obtain ⟨first, second, same⟩ := output.property
    constructor
    · rw [same]
      exact bank.flip_seam_mem pair seam member first second
    · exact ⟨first, second, same⟩
  | inr absent => exact absent.property

/-- Each original indexed seam with two surviving slots remains in the first flipped bank.

The index refers to the original retained seam list, and the output is the
transport of that exact seam through the supplied flip. -/
theorem LineSequence.OriginalIncidenceWork.currentBank_flip_seam_mem
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (pair : IndexedSeamPair work.leaves) (index : Fin retained.indexedSeams.1.length)
    (first : pair.SideSurvives (retained.indexedSeams.1[index.val]'index.isLt).cyclicSeam.first)
    (second : pair.SideSurvives (retained.indexedSeams.1[index.val]'index.isLt).cyclicSeam.second) :
    (retained.indexedSeams.1[index.val]'index.isLt).cyclicSeam.flip pair first second ∈
      (retained.currentBank.flip pair).bank.seams := by
  apply retained.currentBank.flip_seam_mem pair _ _ first second
  exact Purelib.Data.List.Map.mem_map_of_mem (List.getElem_mem index.isLt)

/-- Every output side of a flip of the original bank has its original parent or is inserted.

The retained entry is in the actual output of `CurrentBank.flip`, and its
original and current indexed occurrences are both named. The inserted cases
are the two slots of the new diagonal. -/
theorem LineSequence.OriginalIncidenceWork.currentBank_flip_side_cover
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (pair : IndexedSeamPair work.leaves) (target : IndexedSide pair.pair.flippedFaces) :
    let bank := (retained.currentBank.flip pair).bank
    (∃ parent : Fin 3, ∃ side : IndexedSide work.leaves, ∃ survives : pair.SideSurvives side,
      ∃ entry ∈ bank.boundary parent, entry.val.1 = side ∧ entry.val.2 = target ∧
        pair.flipSide side survives = target) ∨
    (∃ parent : Fin retained.indexedSeams.1.length,
      ∃ side : IndexedSide work.leaves, ∃ survives : pair.SideSurvives side,
      ∃ entry ∈ bank.pairSides parent, entry.val.1 = side ∧ entry.val.2 = target ∧
        pair.flipSide side survives = target) ∨
    (∃ parent : Fin retained.indexedSeams.2.length,
      ∃ side : IndexedSide work.leaves, ∃ survives : pair.SideSurvives side,
      ∃ entry ∈ bank.loopSides parent, entry.val.1 = side ∧ entry.val.2 = target ∧
        pair.flipSide side survives = target) ∨
    target = pair.insertedForward ∨ target = pair.insertedReverse := by
  cases pair.flipSide_covers target with
  | inr inserted => exact Or.inr (Or.inr (Or.inr inserted))
  | inl transported =>
    obtain ⟨side, survives, targetEq⟩ := transported
    cases retained.cover_indexed side with
    | inl boundary =>
      obtain ⟨parent, member⟩ := boundary
      have initial : side.originalSide ∈ retained.currentBank.boundary parent :=
        Purelib.Data.List.Map.mem_map_of_mem member
      obtain ⟨entry, entryMem, original, current⟩ := pair.mem_survivingOriginalSides
        (retained.currentBank.boundary parent) side.originalSide initial survives
      exact Or.inl ⟨parent, side, survives, entry, entryMem, original, current.trans targetEq, targetEq⟩
    | inr internal =>
      cases internal with
      | inl paired =>
        obtain ⟨parent, same | same⟩ := paired
        · have initial : side.originalSide ∈ retained.currentBank.pairSides parent := by
            rw [same]
            exact List.Mem.head _
          obtain ⟨entry, entryMem, original, current⟩ := pair.mem_survivingOriginalSides
            (retained.currentBank.pairSides parent) side.originalSide initial survives
          exact Or.inr (Or.inl ⟨parent, side, survives, entry, entryMem, original, current.trans targetEq, targetEq⟩)
        · have initial : side.originalSide ∈ retained.currentBank.pairSides parent := by
            rw [same]
            exact List.Mem.tail _ (List.Mem.head _)
          obtain ⟨entry, entryMem, original, current⟩ := pair.mem_survivingOriginalSides
            (retained.currentBank.pairSides parent) side.originalSide initial survives
          exact Or.inr (Or.inl ⟨parent, side, survives, entry, entryMem, original, current.trans targetEq, targetEq⟩)
      | inr looped =>
        obtain ⟨parent, same⟩ := looped
        have initial : side.originalSide ∈ retained.currentBank.loopSides parent := by
          rw [same]
          exact List.Mem.head _
        obtain ⟨entry, entryMem, original, current⟩ := pair.mem_survivingOriginalSides
          (retained.currentBank.loopSides parent) side.originalSide initial survives
        exact Or.inr (Or.inr (Or.inl
          ⟨parent, side, survives, entry, entryMem, original, current.trans targetEq, targetEq⟩))

/-- The actual output seam bank contains the two newly inserted diagonal slots.

The seam is appended after the retained surviving seam attempts. -/
theorem LineSequence.OriginalIncidenceWork.CurrentBank.flip_inserted_mem
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces)
    (pair : IndexedSeamPair faces) : pair.insertedCyclicSeam ∈ (bank.flip pair).bank.seams := by
  change pair.insertedCyclicSeam ∈
    pair.survivingCyclicSeams (pair.flipCyclicSeams bank.seams) ++ [pair.insertedCyclicSeam]
  exact List.mem_append_right _ (List.Mem.head _)

end Purelib.Geometry.Triangles.BoxRefinement
