module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected
-- Reduce the protected bank equality transport when identifying the selected slot.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.ProtectedSeam
-- Extract the original ready check from the retained complete decision.
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Face areas at a bounded recovery flip

A bounded diagonal intersection may occur at an endpoint. The exact area
condition below retains that intersection parameter and the signed total of the
original ordered face pair.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- Both replacement faces have nonzero signed area exactly when their factors do.

The two factors are the retained intersection parameter on the original
first-to-third diagonal and its complement; the common factor is the sum of
the original ordered faces' signed areas. This also covers endpoint ties and
cancellation of the old signed areas.
-/
theorem DiagonalCrossing.new_areas_nonzero_iff {a b c d : Canonical}
    (crossing : DiagonalCrossing a b c d) :
    (coordinateTriangleArea a b d ≠ 0 ∧ coordinateTriangleArea b c d ≠ 0) ↔
      (crossing.firstTime ≠ 0 ∧ 1 - crossing.firstTime ≠ 0 ∧
        coordinateTriangleArea a b c + coordinateTriangleArea a c d ≠ 0) := by
  have factors := crossing.new_factors
  constructor
  · intro nonzero
    refine ⟨?_, ?_, ?_⟩
    · intro zero
      apply nonzero.1
      rw [factors.1, zero]
      exact Field.zero_mul_direct _
    · intro zero
      apply nonzero.2
      rw [factors.2, zero]
      exact Field.zero_mul_direct _
    · intro zero
      apply nonzero.1
      rw [factors.1, zero]
      exact Field.mul_zero_direct _
  · intro factorsNonzero
    constructor
    · rw [factors.1]
      exact Field.mul_ne_zero_direct factorsNonzero.1 factorsNonzero.2.2
    · rw [factors.2]
      exact Field.mul_ne_zero_direct factorsNonzero.2.1 factorsNonzero.2.2

/-- A nonzero face prevents cancellation with any other face of its refinement.

Both faces retain their nonnegative orientation factors relative to the same
original triangle. The first factor and original area are nonzero because the
first face is nonzero; the second factor may be zero.
-/
theorem Refinement.face_areas_add_ne_zero {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (refinement : Refinement original faces)
    (first second : CoordinateTriangle) (firstMem : first ∈ faces) (secondMem : second ∈ faces)
    (firstNonzero : coordinateTriangleArea first.first first.second first.third ≠ 0) :
    coordinateTriangleArea first.first first.second first.third +
      coordinateTriangleArea second.first second.second second.third ≠ 0 := by
  obtain ⟨f, fNonnegative, fArea⟩ := refinement.factor first firstMem
  obtain ⟨g, gNonnegative, gArea⟩ := refinement.factor second secondMem
  have fNonzero : f ≠ 0 := by
    intro zero
    apply firstNonzero
    rw [fArea, zero]
    exact Field.zero_mul_direct _
  have parentNonzero : coordinateTriangleArea original.first original.second original.third ≠ 0 := by
    intro zero
    apply firstNonzero
    rw [fArea, zero]
    exact Field.mul_zero_direct _
  have fPositive : 0 < f := lt_of_le_of_ne fNonnegative (Ne.symm fNonzero)
  have sumNonzero : f + g ≠ 0 :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct fPositive gNonnegative).ne'
  have sumArea : coordinateTriangleArea first.first first.second first.third +
      coordinateTriangleArea second.first second.second second.third =
      (f + g) * coordinateTriangleArea original.first original.second original.third := by
    rw [fArea, gArea]
    ring1
  rw [sumArea]
  exact Field.mul_ne_zero_direct sumNonzero parentNonzero

/-- The ordered old faces of a refinement pair have a nonzero signed total.

The first selected face is nonzero and both faces retain the orientation of
the same original refinement.
-/
theorem EdgePair.old_areas_add_ne_zero {first last : Canonical}
    {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (previous : Refinement original faces)
    (oldNonzero : coordinateTriangleArea pair.left.face.first pair.left.face.second
      pair.left.face.third ≠ 0) :
    coordinateTriangleArea first pair.left.opposite last +
      coordinateTriangleArea first last pair.right.opposite ≠ 0 := by
  have leftMem : pair.left.face ∈ faces := by
    apply (congrArg (fun entries => pair.left.face ∈ entries) pair.left.split_eq).mpr
    exact Membership.mem_append.mpr (.inr (.head _))
  have rightAfter : pair.right.face ∈ pair.left.after := by
    apply (congrArg (fun entries => pair.right.face ∈ entries) pair.right.split_eq).mpr
    exact Membership.mem_append.mpr (.inr (.head _))
  have rightMem : pair.right.face ∈ faces := by
    apply (congrArg (fun entries => pair.right.face ∈ entries) pair.left.split_eq).mpr
    exact Membership.mem_append.mpr (.inr (.tail _ rightAfter))
  have total := previous.face_areas_add_ne_zero pair.left.face pair.right.face leftMem rightMem oldNonzero
  rw [pair.left.cycle.rotate.area, pair.right.cycle.area] at total
  exact total

/-- Either nonzero old face prevents signed-area cancellation in an ordered refinement pair. -/
theorem EdgePair.old_areas_add_ne_zero_of_either {first last : Canonical}
    {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (previous : Refinement original faces)
    (oldNonzero : coordinateTriangleArea pair.left.face.first pair.left.face.second pair.left.face.third ≠ 0 ∨
      coordinateTriangleArea pair.right.face.first pair.right.face.second pair.right.face.third ≠ 0) :
    coordinateTriangleArea first pair.left.opposite last +
      coordinateTriangleArea first last pair.right.opposite ≠ 0 := by
  cases oldNonzero with
  | inl left => exact pair.old_areas_add_ne_zero previous left
  | inr right =>
    have leftMem : pair.left.face ∈ faces := by
      apply (congrArg (fun entries => pair.left.face ∈ entries) pair.left.split_eq).mpr
      exact Membership.mem_append.mpr (.inr (.head _))
    have rightAfter : pair.right.face ∈ pair.left.after := by
      apply (congrArg (fun entries => pair.right.face ∈ entries) pair.right.split_eq).mpr
      exact Membership.mem_append.mpr (.inr (.head _))
    have rightMem : pair.right.face ∈ faces := by
      apply (congrArg (fun entries => pair.right.face ∈ entries) pair.left.split_eq).mpr
      exact Membership.mem_append.mpr (.inr (.tail _ rightAfter))
    have total := previous.face_areas_add_ne_zero pair.right.face pair.left.face rightMem leftMem right
    rw [pair.right.cycle.area, pair.left.cycle.rotate.area, Field.add_comm] at total
    exact total

/-- The exact nondegeneracy condition for the two faces of a refinement flip.

The selected pair retains its two original ordered occurrences. Nonzero area
of the first old face rules out cancellation by the refinement's shared
orientation; the two new faces are nonzero precisely when the bounded
intersection lies away from both endpoints of the old diagonal.
-/
theorem EdgePair.new_areas_nonzero_iff {first last : Canonical}
    {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (previous : Refinement original faces)
    (oldNonzero : coordinateTriangleArea pair.left.face.first pair.left.face.second
      pair.left.face.third ≠ 0)
    (crossing : DiagonalCrossing first pair.left.opposite last pair.right.opposite) :
    (coordinateTriangleArea first pair.left.opposite pair.right.opposite ≠ 0 ∧
      coordinateTriangleArea pair.left.opposite last pair.right.opposite ≠ 0) ↔
      (crossing.firstTime ≠ 0 ∧ 1 - crossing.firstTime ≠ 0) := by
  have total := pair.old_areas_add_ne_zero previous oldNonzero
  constructor
  · intro areas
    have condition := crossing.new_areas_nonzero_iff.mp areas
    exact ⟨condition.1, condition.2.1⟩
  · intro condition
    exact crossing.new_areas_nonzero_iff.mpr ⟨condition.1, condition.2, total⟩

/-- The earlier replacement face is nonzero exactly when the old parameter is nonzero. -/
theorem EdgePair.new_left_area_nonzero_iff {first last : Canonical}
    {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (previous : Refinement original faces)
    (oldNonzero : coordinateTriangleArea pair.left.face.first pair.left.face.second
        pair.left.face.third ≠ 0 ∨ coordinateTriangleArea pair.right.face.first
        pair.right.face.second pair.right.face.third ≠ 0)
    (crossing : DiagonalCrossing first pair.left.opposite last pair.right.opposite) :
    coordinateTriangleArea first pair.left.opposite pair.right.opposite ≠ 0 ↔ crossing.firstTime ≠ 0 := by
  have factor := crossing.new_factors.1
  have total := pair.old_areas_add_ne_zero_of_either previous oldNonzero
  constructor
  · intro area zero
    apply area
    rw [factor, zero]
    exact Field.zero_mul_direct _
  · intro parameter
    rw [factor]
    exact Field.mul_ne_zero_direct parameter total

/-- The later replacement face is nonzero exactly when the complementary parameter is nonzero. -/
theorem EdgePair.new_right_area_nonzero_iff {first last : Canonical}
    {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (previous : Refinement original faces)
    (oldNonzero : coordinateTriangleArea pair.left.face.first pair.left.face.second
        pair.left.face.third ≠ 0 ∨ coordinateTriangleArea pair.right.face.first
        pair.right.face.second pair.right.face.third ≠ 0)
    (crossing : DiagonalCrossing first pair.left.opposite last pair.right.opposite) :
    coordinateTriangleArea pair.left.opposite last pair.right.opposite ≠ 0 ↔
      1 - crossing.firstTime ≠ 0 := by
  have factor := crossing.new_factors.2
  have total := pair.old_areas_add_ne_zero_of_either previous oldNonzero
  constructor
  · intro area zero
    apply area
    rw [factor, zero]
    exact Field.zero_mul_direct _
  · intro parameter
    rw [factor]
    exact Field.mul_ne_zero_direct parameter total

/-- The face at the original occurrence of an indexed cyclic side. -/
abbrev IndexedSide.face {faces : List CoordinateTriangle} (side : IndexedSide faces) : CoordinateTriangle :=
  faces[side.val.source.val]'side.val.source.isLt

/-- The exact earlier output slot carries precisely the earlier replacement face. -/
theorem IndexedSeamPair.flipSide_face_left {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (side : IndexedSide faces) (survives : pair.SideSurvives side)
    (location : (pair.flipSide side survives).val.source = pair.flippedLeftIndex) :
    (pair.flipSide side survives).face = ⟨pair.first, pair.pair.left.opposite, pair.pair.right.opposite⟩ := by
  have same := congrArg (fun i : Fin pair.pair.flippedFaces.length =>
    pair.pair.flippedFaces[i.val]'i.isLt) location
  exact same.trans pair.flippedLeft_face

/-- The exact later output slot carries precisely the later replacement face. -/
theorem IndexedSeamPair.flipSide_face_right {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (side : IndexedSide faces) (survives : pair.SideSurvives side)
    (location : (pair.flipSide side survives).val.source = pair.flippedRightIndex) :
    (pair.flipSide side survives).face = ⟨pair.pair.left.opposite, pair.last, pair.pair.right.opposite⟩ := by
  have same := congrArg (fun i : Fin pair.pair.flippedFaces.length =>
    pair.pair.flippedFaces[i.val]'i.isLt) location
  exact same.trans pair.flippedRight_face

/-- An original side outside the two selected face occurrences retains its exact face. -/
theorem IndexedSeamPair.flipSide_face_untouched {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (side : IndexedSide faces) (survives : pair.SideSurvives side)
    (notLeft : side.val.source ≠ pair.reverseSide.val.source)
    (notRight : side.val.source ≠ pair.forwardSide.val.source) :
    side.face = (pair.flipSide side survives).face := by
  have mapped := (pair.flipSide_position side survives).symm.trans
    (pair.flipPositions_untouched side notLeft notRight)
  have sameIndex := congrArg Prod.fst (Sum.inl.inj mapped)
  have sameFace := congrArg (fun i : Fin pair.pair.flippedFaces.length =>
    pair.pair.flippedFaces[i.val]'i.isLt) sameIndex
  exact (pair.untouched_face side.val.source notLeft notRight).trans sameFace.symm

/-- A surviving side in the earlier replacement face has its exact one-sided area condition.

The original side and its survival proof select the actual output slot. No
condition on the other replacement face is required.
-/
theorem IndexedSeamPair.flipSide_left_nonzero_iff {faces : List CoordinateTriangle}
    {original : CoordinateTriangle} (pair : IndexedSeamPair faces)
    (previous : Refinement original faces)
    (oldNonzero : coordinateTriangleArea pair.pair.left.face.first pair.pair.left.face.second
        pair.pair.left.face.third ≠ 0 ∨ coordinateTriangleArea pair.pair.right.face.first
        pair.pair.right.face.second pair.pair.right.face.third ≠ 0)
    (crossing : DiagonalCrossing pair.first pair.pair.left.opposite pair.last pair.pair.right.opposite)
    (side : IndexedSide faces) (survives : pair.SideSurvives side)
    (location : (pair.flipSide side survives).val.source = pair.flippedLeftIndex) :
    (let face := (pair.flipSide side survives).face
     coordinateTriangleArea face.first face.second face.third ≠ 0) ↔ crossing.firstTime ≠ 0 := by
  rw [pair.flipSide_face_left side survives location]
  exact pair.pair.new_left_area_nonzero_iff previous oldNonzero crossing

/-- A surviving side in the later replacement face has its exact one-sided area condition.

The original side and its survival proof select the actual output slot. No
condition on the other replacement face is required.
-/
theorem IndexedSeamPair.flipSide_right_nonzero_iff {faces : List CoordinateTriangle}
    {original : CoordinateTriangle} (pair : IndexedSeamPair faces)
    (previous : Refinement original faces)
    (oldNonzero : coordinateTriangleArea pair.pair.left.face.first pair.pair.left.face.second
        pair.pair.left.face.third ≠ 0 ∨ coordinateTriangleArea pair.pair.right.face.first
        pair.pair.right.face.second pair.pair.right.face.third ≠ 0)
    (crossing : DiagonalCrossing pair.first pair.pair.left.opposite pair.last pair.pair.right.opposite)
    (side : IndexedSide faces) (survives : pair.SideSurvives side)
    (location : (pair.flipSide side survives).val.source = pair.flippedRightIndex) :
    (let face := (pair.flipSide side survives).face
     coordinateTriangleArea face.first face.second face.third ≠ 0) ↔ 1 - crossing.firstTime ≠ 0 := by
  rw [pair.flipSide_face_right side survives location]
  exact pair.pair.new_right_area_nonzero_iff previous oldNonzero crossing

/-- Select either of a seam's original ordered side occurrences. -/
abbrev CyclicIndexedSeam.slot {faces : List CoordinateTriangle}
    (seam : CyclicIndexedSeam faces) (second : Bool) : IndexedSide faces :=
  if second then seam.second else seam.first

/-- A protected flip retains the selected original slot as its exact flip image. -/
theorem RecoveryBankScan.Selection.protectFlip_slot
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last a b : Canonical}
    {bank : retained.CurrentBank faces}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan bank.seams indices} (selection : scan.Selection)
    (flipped : bank.FlipData selection.pair) (flipEq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (second : Bool) :
    ∃ survives : selection.pair.SideSurvives (seed.val.slot second),
      (selection.protectFlip flipped flipEq seed clear).val.slot second =
        selection.pair.flipSide (seed.val.slot second) survives := by
  cases flipEq
  obtain ⟨firstSurvives, secondSurvives, firstSlot, secondSlot⟩ :=
    selection.protectFlip_slots (bank.flip selection.pair) rfl seed clear
  cases second with
  | false => exact ⟨firstSurvives, firstSlot⟩
  | true => exact ⟨secondSurvives, secondSlot⟩

/-- A protected slot on the earlier replacement has its exact nonzero-area condition.

The supplied location is the actual output index, and the original selected
pair and previous refinement are retained. The other protected slot and the
other replacement face need no area hypothesis.
-/
theorem RecoveryBankScan.Selection.protectFlip_slot_left_nonzero_iff
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last a b : Canonical}
    {bank : retained.CurrentBank faces}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan bank.seams indices} (selection : scan.Selection)
    (previous : Refinement triangle faces)
    (oldNonzero : coordinateTriangleArea selection.pair.pair.left.face.first
        selection.pair.pair.left.face.second selection.pair.pair.left.face.third ≠ 0 ∨
      coordinateTriangleArea selection.pair.pair.right.face.first selection.pair.pair.right.face.second
        selection.pair.pair.right.face.third ≠ 0)
    (crossing : DiagonalCrossing selection.pair.first selection.pair.pair.left.opposite
      selection.pair.last selection.pair.pair.right.opposite)
    (flipped : bank.FlipData selection.pair) (flipEq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (second : Bool)
    (location : ((selection.protectFlip flipped flipEq seed clear).val.slot second).val.source =
      selection.pair.flippedLeftIndex) :
    (let face := ((selection.protectFlip flipped flipEq seed clear).val.slot second).face
     coordinateTriangleArea face.first face.second face.third ≠ 0) ↔ crossing.firstTime ≠ 0 := by
  obtain ⟨survives, image⟩ := selection.protectFlip_slot flipped flipEq seed clear second
  rw [image] at location ⊢
  exact selection.pair.flipSide_left_nonzero_iff previous oldNonzero crossing _ survives location

/-- A protected slot on the later replacement has its exact nonzero-area condition.

The supplied location is the actual output index, and the original selected
pair and previous refinement are retained. The earlier replacement face need
not be nonzero.
-/
theorem RecoveryBankScan.Selection.protectFlip_slot_right_nonzero_iff
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last a b : Canonical}
    {bank : retained.CurrentBank faces}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan bank.seams indices} (selection : scan.Selection)
    (previous : Refinement triangle faces)
    (oldNonzero : coordinateTriangleArea selection.pair.pair.left.face.first
        selection.pair.pair.left.face.second selection.pair.pair.left.face.third ≠ 0 ∨
      coordinateTriangleArea selection.pair.pair.right.face.first selection.pair.pair.right.face.second
        selection.pair.pair.right.face.third ≠ 0)
    (crossing : DiagonalCrossing selection.pair.first selection.pair.pair.left.opposite
      selection.pair.last selection.pair.pair.right.opposite)
    (flipped : bank.FlipData selection.pair) (flipEq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (second : Bool)
    (location : ((selection.protectFlip flipped flipEq seed clear).val.slot second).val.source =
      selection.pair.flippedRightIndex) :
    (let face := ((selection.protectFlip flipped flipEq seed clear).val.slot second).face
     coordinateTriangleArea face.first face.second face.third ≠ 0) ↔ 1 - crossing.firstTime ≠ 0 := by
  obtain ⟨survives, image⟩ := selection.protectFlip_slot flipped flipEq seed clear second
  rw [image] at location ⊢
  exact selection.pair.flipSide_right_nonzero_iff previous oldNonzero crossing _ survives location

/-- A protected slot outside the selected pair retains its original face exactly. -/
theorem RecoveryBankScan.Selection.protectFlip_slot_face_untouched
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last a b : Canonical}
    {bank : retained.CurrentBank faces}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan bank.seams indices} (selection : scan.Selection)
    (flipped : bank.FlipData selection.pair) (flipEq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (second : Bool)
    (notLeft : (seed.val.slot second).val.source ≠ selection.pair.reverseSide.val.source)
    (notRight : (seed.val.slot second).val.source ≠ selection.pair.forwardSide.val.source) :
    (seed.val.slot second).face = ((selection.protectFlip flipped flipEq seed clear).val.slot second).face := by
  obtain ⟨survives, image⟩ := selection.protectFlip_slot flipped flipEq seed clear second
  rw [image]
  exact selection.pair.flipSide_face_untouched _ survives notLeft notRight

/-- Read the bounded crossing retained by a ready original flip check.

This uses the accepted value from the check's cached flip preparation. It
never reruns the intersection search or upgrades an inconclusive decision.
-/
@[expose] def EdgePair.RecoveryCheck.flipCrossing {first last targetFirst targetLast : Canonical}
    {faces : List CoordinateTriangle} {pair : EdgePair first last faces}
    {prepared : pair.RecoveryPreparation targetFirst targetLast}
    (checked : pair.RecoveryCheck prepared) (ready : checked.Ready) :
    DiagonalCrossing first pair.left.opposite last pair.right.opposite :=
  match checked with
  | .ready _ _ accepted => prepared.flip.result.value accepted
  | .targetIncomplete _ => ready.elim
  | .targetBoundary _ _ => ready.elim
  | .flipIncomplete _ _ _ => ready.elim

/-- A ready complete decision retains readiness of its original flip check. -/
theorem RecoveryCandidate.ProgressCheck.Complete.originalReady
    {faces : List CoordinateTriangle} {first last : Canonical}
    {candidate : RecoveryCandidate faces first last} {prepared : candidate.ProgressPreparation}
    {checked : candidate.ProgressCheck prepared} (complete : checked.Complete)
    (ready : complete.Ready) : candidate.checked.Ready := by
  cases complete with
  | initialIncomplete _ => exact ready.elim
  | recovered original _ => exact original
  | crossed _ _ _ => exact ready.elim
  | clear original _ => exact original

/-- The selected indexed pair's actual cached bounded flip crossing.

The ready evidence belongs to the original candidate in the retained scan;
matching only transports its crossing to the same ordered pair's coordinates.
-/
@[expose] def RecoveryBankScan.Selection.flipCrossing
    {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan seams indices} (selection : scan.Selection) :
    DiagonalCrossing selection.pair.first selection.pair.pair.left.opposite
      selection.pair.last selection.pair.pair.right.opposite := by
  have ready := selection.visit.attempt.complete.originalReady selection.ready
  have crossing := selection.visit.attempt.candidate.checked.flipCrossing ready
  rw [selection.visit.candidate_eq] at crossing
  cases selection with
  | mk index visit accepted hit matched selected =>
    cases hit with
    | mk position direction =>
      cases direction <;> exact crossing

end Purelib.Geometry.Triangles.BoxRefinement
