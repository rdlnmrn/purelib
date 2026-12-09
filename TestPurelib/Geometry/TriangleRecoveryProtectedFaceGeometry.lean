module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected.FaceGeometry
-- Reduce the fixed finite recovery and indexed flip computations.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.ProtectedSeam
import Purelib.Geometry.Triangles.BoxRefinement.FlipSideTransport
import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSelection
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankIteration
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Indexed
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryMeasure
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing.Reversal
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Triangles.Containment.Decision
meta import Purelib.Data.Gaussian.Basic
meta import Purelib.Geometry.Triangles.BoxRefinement
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Bank
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSelection
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankIteration
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Triangles.SignedArea

/-! A fixed local configuration for a protected face under a recovery flip.

The first bank is a valid `CurrentBank`, but is not claimed reachable from its
original incidence work. The later two-scan example starts from an actual
cut bank; it does not yet construct a protected iteration through both scans.
-/

namespace TestPurelib.Geometry.TriangleRecoveryProtectedFaceGeometry

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An ordinary import exposes the exact bounded-flip area condition. -/
example {a b c d : Canonical} (crossing : DiagonalCrossing a b c d) :
    (coordinateTriangleArea a b d ≠ 0 ∧
      coordinateTriangleArea b c d ≠ 0) ↔
      (crossing.firstTime ≠ 0 ∧ 1 - crossing.firstTime ≠ 0 ∧
        coordinateTriangleArea a b c +
          coordinateTriangleArea a c d ≠ 0) :=
  crossing.new_areas_nonzero_iff

/-- A real refinement reduces the condition to the old diagonal parameter. -/
example {first last : Canonical} {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (previous : Refinement original faces)
    (oldNonzero : coordinateTriangleArea
      pair.left.face.first pair.left.face.second pair.left.face.third ≠ 0)
    (crossing : DiagonalCrossing first pair.left.opposite last pair.right.opposite) :
    (coordinateTriangleArea
        first pair.left.opposite pair.right.opposite ≠ 0 ∧
      coordinateTriangleArea
        pair.left.opposite last pair.right.opposite ≠ 0) ↔
      (crossing.firstTime ≠ 0 ∧ 1 - crossing.firstTime ≠ 0) :=
  pair.new_areas_nonzero_iff previous oldNonzero crossing

/-- A production client reads the earlier replacement's one-sided condition at either retained slot. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last a b : Canonical} {bank : retained.CurrentBank faces}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan bank.seams indices} (selection : scan.Selection)
    (previous : Refinement triangle faces)
    (oldNonzero : coordinateTriangleArea selection.pair.pair.left.face.first
      selection.pair.pair.left.face.second selection.pair.pair.left.face.third ≠ 0)
    (flipped : bank.FlipData selection.pair) (flipEq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (second : Bool)
    (location : ((selection.protectFlip flipped flipEq seed clear).val.slot second).val.source =
      selection.pair.flippedLeftIndex) :
    (let face := ((selection.protectFlip flipped flipEq seed clear).val.slot second).face
     coordinateTriangleArea face.first face.second face.third ≠ 0) ↔ selection.flipCrossing.firstTime ≠ 0 :=
  selection.protectFlip_slot_left_nonzero_iff previous (.inl oldNonzero) selection.flipCrossing flipped flipEq
    seed clear second location

/-- An untouched protected slot keeps its actual face under the selected bank flip. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last a b : Canonical} {bank : retained.CurrentBank faces}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan bank.seams indices} (selection : scan.Selection)
    (flipped : bank.FlipData selection.pair) (flipEq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (second : Bool)
    (notLeft : (seed.val.slot second).val.source ≠ selection.pair.reverseSide.val.source)
    (notRight : (seed.val.slot second).val.source ≠ selection.pair.forwardSide.val.source) :
    (seed.val.slot second).face = ((selection.protectFlip flipped flipEq seed clear).val.slot second).face :=
  selection.protectFlip_slot_face_untouched flipped flipEq seed clear second notLeft notRight

/-- The retained ready selection supplies its own bounded flip crossing. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan seams indices} (selection : scan.Selection) :
    DiagonalCrossing selection.pair.first selection.pair.pair.left.opposite
      selection.pair.last selection.pair.pair.right.opposite :=
  selection.flipCrossing

/-- Vertex A. -/
private def a : Canonical := ⟨0, 0⟩
/-- Vertex B. -/
private def b : Canonical := ⟨1, 1⟩
/-- Vertex C. -/
private def c : Canonical := ⟨2, 0⟩
/-- Vertex D. -/
private def d : Canonical := ⟨-1, -1⟩
/-- Vertex E. -/
private def e : Canonical := ⟨0, 2⟩
/-- The start of the later recovery target. -/
private def targetFirst : Canonical := ⟨1, -1⟩
/-- The end of the later recovery target. -/
private def targetLast : Canonical := ⟨1, 1 / 2⟩
/-- The three indexed face occurrences. -/
private abbrev faces : List CoordinateTriangle := [⟨a, b, c⟩, ⟨a, c, d⟩, ⟨b, a, e⟩]

/-- The diagonal uses the reverse side of face zero and forward side of face one. -/
private def diagonal : CyclicIndexedSeam faces :=
  ⟨⟨(⟨1, 0, 1⟩, ⟨0, 2, 0⟩), rfl, by
    intro h
    have h' := congrArg (fun s => s.source.val) h
    cases h'⟩, rfl, rfl⟩

/-- The protected side uses face zero and the oppositely oriented face two. -/
private def protectedSeam : CyclicIndexedSeam faces :=
  ⟨⟨(⟨0, 0, 1⟩, ⟨2, 0, 1⟩), rfl, by
    intro h
    have h' := congrArg (fun s => s.source.val) h
    cases h'⟩, rfl, rfl⟩

/-- An empty original cut sequence for the general bank example. -/
private def work := LineSequence.build [] [⟨a, b, c⟩]
/-- The retained incidence owner for the general bank example. -/
private def retained := work.originalIncidenceWork

/-- A well-typed bank with explicit seams; reachability from the initial bank is separate. -/
private def bank : retained.CurrentBank faces :=
  ⟨fun _ => [], fun _ => [], fun _ => [], [diagonal, protectedSeam],
    by intros; contradiction, by intros; contradiction, by intros; contradiction⟩

/-- The side AB does not strictly cross the target. -/
private theorem sideClear : ¬ StrictEdgeCrossing targetFirst targetLast a b := by
  intro ⟨value, strict⟩
  apply DiagonalCrossing.noStrict_of_x_separated ?_ value strict
  exact Or.inr (Or.inr (Or.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩))

/-- The exact ordered AB slots are present in the displayed bank. -/
private def seed : CyclicIndexedSeam.Protected bank a b :=
  ⟨protectedSeam, by
    constructor
    · change protectedSeam ∈ [diagonal, protectedSeam]
      exact .tail _ (.head _)
    · rfl⟩

/-- The ordered recovery scan on the displayed bank. -/
private def scan := selectRecoveryBank targetFirst targetLast bank.seams

/-- The selected occurrence and face-index readback. -/
private def reading : Option (Nat × Nat × Nat × Nat × Nat) :=
  match scan.outcome with
  | .inl selected => some (selected.index.val, selected.hit.1.val,
      selected.pair.pair.left.faceIndex.val, selected.pair.pair.rightFaceIndex.val,
      selected.pair.pair.flippedFaces.length)
  | .inr _ => none

/-- The scan retains the original diagonal occurrence and ordered face indices. -/
example : reading = some (1, 0, 0, 1, 3) := by
  decide +kernel

/-- Follow the protected slots through the actual selected bank flip. -/
private def protectedReading : Option (Nat × Nat × Bool) :=
  match scan.outcome with
  | .inr _ => none
  | .inl selected =>
    let carried := selected.protectFlip (bank.flip selected.pair) rfl seed sideClear
    let side := carried.val.first.val
    let face := selected.pair.pair.flippedFaces[side.source.val]'side.source.isLt
    some (side.source.val, carried.val.second.val.source.val,
      decide (coordinateTriangleArea
        face.first face.second face.third = 0))

/-- The carried first slot belongs to a collapsed output face. -/
example : protectedReading = some (0, 2, true) := by
  decide +kernel

/-- The old first face is nonzero while the anticipated output face collapses. -/
example : coordinateTriangleArea a b c ≠ 0 ∧
    coordinateTriangleArea b a e ≠ 0 ∧
    coordinateTriangleArea a b d = 0 := by
  constructor
  · decide +kernel
  · constructor <;> decide +kernel

/-- A candidate origin: two actual line cuts of triangle ECD. -/
private def cutWork : LineSequence [(d, b), (a, c)] [⟨e, c, d⟩] :=
  LineSequence.build [(d, b), (a, c)] [⟨e, c, d⟩]

/-- Read the second selected occurrence from two successive actual bank scans. -/
private def twoScanReading : Option (Nat × Nat × Nat × Nat) :=
  match (selectRecoveryBank targetFirst targetLast cutWork.originalIncidenceWork.currentBank.seams).outcome with
  | .inr _ => none
  | .inl s =>
    let next := (cutWork.originalIncidenceWork.currentBank.flip s.pair).bank
    match (selectRecoveryBank targetFirst targetLast next.seams).outcome with
    | .inr _ => none
    | .inl t => some (t.index.val, t.hit.1.val, t.pair.pair.left.faceIndex.val,
        t.pair.pair.rightFaceIndex.val)

/-- The second scan selects the faces on either side of AC. -/
example : twoScanReading = some (8, 6, 4, 5) := by
  decide +kernel

/-- The retained incidence owner of the actual two-cut work. -/
private def cutRetained : cutWork.OriginalIncidenceWork := cutWork.originalIncidenceWork

/-- The initial incidence bank of the actual two-cut work. -/
private def cutBank : cutRetained.CurrentBank cutWork.leaves := cutRetained.currentBank

/-- The actual original bank has a first seam occurrence. -/
private theorem cutBank_hasFirst : 0 < cutBank.seams.length := by
  decide +kernel

/-- The first seam is selected from the actual original bank. -/
private def cutFirstSeam : CyclicIndexedSeam cutWork.leaves :=
  @List.get (CyclicIndexedSeam cutWork.leaves) cutBank.seams ⟨0, cutBank_hasFirst⟩

/-- Its first original side has the ordered coordinates AB. -/
private theorem cutFirstSeam_coordinates : sourceCoordinates cutWork.leaves cutFirstSeam.first.val = (a, b) := by
  decide +kernel

/-- The actual first bank seam is a protected AB seed. -/
private def cutSeed : CyclicIndexedSeam.Protected cutBank a b :=
  ⟨cutFirstSeam, List.getElem_mem cutBank_hasFirst, cutFirstSeam_coordinates⟩

/-- Read the exact selected index and clear flag in the original scan order. -/
private def scanReadback {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)} :
    {indices : List (Fin (recoveryCandidates faces first last).length)} →
      RecoveryBankScan seams indices → Option (Nat × Bool)
  | _, .exhausted => none
  | _, .rejected _ _ tail => scanReadback tail
  | _, .found (index := index) visit _ _ _ =>
    some (index.val, match visit.attempt.complete with
      | .clear .. => true
      | _ => false)

/-- A scan's flag records whether an original occurrence is selected. -/
private abbrev scanFound {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    (scan : RecoveryBankScan seams indices) : Bool :=
  (scanReadback scan).isSome

/-- Recover the selected occurrence while preserving the original rejection prefix. -/
private def scanSelected {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)} :
    {indices : List (Fin (recoveryCandidates faces first last).length)} →
      (scan : RecoveryBankScan seams indices) → scanFound scan = true → scan.Selection
  | _, .exhausted, found => Bool.noConfusion found
  | _, .found (index := index) visit ready hit matched, _ =>
    ⟨index, visit, ready, hit, matched, .here⟩
  | _, .rejected _ _ tail, found =>
    let selected := scanSelected tail found
    ⟨selected.index, selected.visit, selected.ready, selected.hit, selected.matched,
      .rejected selected.selected⟩

/-- Read the selected original occurrence index without discarding rejection order. -/
private abbrev scanIndex {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    (scan : RecoveryBankScan seams indices) : Option Nat :=
  (scanReadback scan).map Prod.fst

/-- A direct scan-index reading determines the selected index. -/
private theorem scanSelected_index {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    (scan : RecoveryBankScan seams indices) (found : scanFound scan = true) (value : Nat)
    (reading : scanIndex scan = some value) : (scanSelected scan found).index.val = value := by
  induction scan with
  | exhausted => cases found
  | found visit ready hit matched =>
    exact Option.some.inj reading
  | rejected visit reason tail ih =>
    exact ih found reading

/-- Read whether an ordered scan's selected attempt is a clear step. -/
private abbrev scanClear {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    (scan : RecoveryBankScan seams indices) : Bool :=
  ((scanReadback scan).map Prod.snd).getD false

/-- The first actual ordered scan on the original cut bank. -/
private def cutScan := selectRecoveryBank targetFirst targetLast cutBank.seams

/-- The original first scan selects position seven as a clear step. -/
private theorem cutScan_readback : scanReadback cutScan = some (7, true) := by
  decide +kernel

/-- The first actual bank scan selects an occurrence. -/
private theorem cutScan_found : scanFound cutScan = true :=
  congrArg Option.isSome cutScan_readback

/-- The original ordered bank scan's selection is a clear step. -/
private theorem cutScan_clear : scanClear cutScan = true :=
  congrArg (fun value => (value.map Prod.snd).getD false) cutScan_readback

/-- The selection retained by the original scan. -/
private def cutSelection : cutScan.Selection := scanSelected cutScan cutScan_found

/-- The first selected scan has original traversal position seven. -/
private theorem cutSelection_index : cutSelection.index.val = 7 := by
  have reading : scanIndex cutScan = some 7 :=
    congrArg (fun value => value.map Prod.fst) cutScan_readback
  exact scanSelected_index cutScan cutScan_found 7 reading

/-- The original bank's actual selected flip. -/
private def cutFlipped : cutBank.FlipData cutSelection.pair := cutBank.flip cutSelection.pair

/-- The protected original AB entry carried through that exact first flip. -/
private def cutSeedAfter : CyclicIndexedSeam.Protected cutFlipped.bank a b :=
  cutSelection.protectFlip cutFlipped rfl cutSeed sideClear

/-- The second actual ordered scan on the first flipped bank. -/
private def nextCutScan := selectRecoveryBank targetFirst targetLast cutFlipped.bank.seams

/-- The original second scan selects position eight as a clear step. -/
private theorem nextCutScan_readback : scanReadback nextCutScan = some (8, true) := by
  decide +kernel

/-- The second actual bank scan selects an occurrence. -/
private theorem nextCutScan_found : scanFound nextCutScan = true :=
  congrArg Option.isSome nextCutScan_readback

/-- The second ordered bank scan's selection is also a clear step. -/
private theorem nextCutScan_clear : scanClear nextCutScan = true :=
  congrArg (fun value => (value.map Prod.snd).getD false) nextCutScan_readback

/-- The selection retained by the second actual scan. -/
private def nextCutSelection : nextCutScan.Selection := scanSelected nextCutScan nextCutScan_found

/-- The second exact bank flip. -/
private def nextCutFlipped : cutFlipped.bank.FlipData nextCutSelection.pair :=
  cutFlipped.bank.flip nextCutSelection.pair

/-- The same original protected entry after both actual selected bank flips. -/
private def cutSeedAfterNext : CyclicIndexedSeam.Protected nextCutFlipped.bank a b :=
  nextCutSelection.protectFlip nextCutFlipped rfl cutSeedAfter sideClear

/-- The original cuts retain a refinement of the same starting triangle. -/
private def cutPrevious : Refinement ⟨e, c, d⟩ cutWork.leaves := by
  simpa only [List.nil_append, List.append_nil] using cutWork.refine [] [] .original

/-- The first actual selected flip refines the original triangle. -/
private def cutPreviousAfter : Refinement ⟨e, c, d⟩ cutSelection.pair.pair.flippedFaces :=
  cutSelection.refine cutPrevious

/-- The second actual selected flip refines the same original triangle. -/
private def cutPreviousAfterNext : Refinement ⟨e, c, d⟩ nextCutSelection.pair.pair.flippedFaces :=
  nextCutSelection.refine cutPreviousAfter

/-- Equal triples of slot readbacks retain their individual scalar readings. -/
private theorem slotReads_equal {first slot other nextFirst nextSlot nextOther : Nat}
    (same : ((first, slot), other) = ((nextFirst, nextSlot), nextOther)) :
    first = nextFirst ∧ slot = nextSlot ∧ other = nextOther :=
  ⟨congrArg (fun saved => saved.1.1) same,
    congrArg (fun saved => saved.1.2) same, congrArg Prod.snd same⟩

/-- The first transported seam retains all displayed slot readbacks. -/
private theorem cutSeedAfter_slots :
    cutSeedAfter.val.first.val.source.val = 5 ∧
      cutSeedAfter.val.first.val.first.val = 1 ∧
      cutSeedAfter.val.second.val.source.val = 0 :=
  @slotReads_equal cutSeedAfter.val.first.val.source.val cutSeedAfter.val.first.val.first.val
    cutSeedAfter.val.second.val.source.val 5 1 0 (by decide +kernel)

/-- The first transported side retains its actual original-bank face position. -/
private theorem cutSeedAfter_first_index : cutSeedAfter.val.first.val.source.val = 5 := cutSeedAfter_slots.1

/-- The first transported side retains its actual original-bank cyclic slot. -/
private theorem cutSeedAfter_first_slot : cutSeedAfter.val.first.val.first.val = 1 := cutSeedAfter_slots.2.1

/-- Equal pairs retain both scalar slot readbacks. -/
private theorem slotPair_equal {first slot nextFirst nextSlot : Nat}
    (same : (first, slot) = (nextFirst, nextSlot)) : first = nextFirst ∧ slot = nextSlot :=
  ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- The second transported seam retains the first original position and slot. -/
private theorem cutSeedAfterNext_slots :
    cutSeedAfterNext.val.first.val.source.val = 5 ∧ cutSeedAfterNext.val.first.val.first.val = 1 :=
  @slotPair_equal cutSeedAfterNext.val.first.val.source.val cutSeedAfterNext.val.first.val.first.val 5 1
    (by decide +kernel)

/-- The second transported side retains its actual original-bank face position. -/
private theorem cutSeedAfterNext_first_index : cutSeedAfterNext.val.first.val.source.val = 5 :=
  cutSeedAfterNext_slots.1

/-- The second transported side retains its actual original-bank cyclic slot. -/
private theorem cutSeedAfterNext_first_slot : cutSeedAfterNext.val.first.val.first.val = 1 :=
  cutSeedAfterNext_slots.2

/-- The actual face adjacent to the first transported side. -/
private def cutOldFace : CoordinateTriangle := cutSeedAfter.val.first.face

/-- The actual face adjacent to the twice transported side. -/
private def cutNewFace : CoordinateTriangle := cutSeedAfterNext.val.first.face

/-- Position five in the first flipped list is the actual nonzero protected face. -/
private theorem cutFirstFace_nonzero :
    coordinateTriangleArea cutOldFace.first cutOldFace.second cutOldFace.third ≠ 0 := by
  decide +kernel

/-- The opposite protected slot retains its distinct original-bank face position. -/
private theorem cutSeedAfter_second_index : cutSeedAfter.val.second.val.source.val = 0 := cutSeedAfter_slots.2.2

/-- The other actual face adjacent to the first transported seam. -/
private def cutOtherOldFace : CoordinateTriangle := cutSeedAfter.val.second.face

/-- The other face of the protected seam is also nonzero before the second flip. -/
private theorem cutOtherFirstFace_nonzero :
    coordinateTriangleArea cutOtherOldFace.first cutOtherOldFace.second cutOtherOldFace.third ≠ 0 := by
  decide +kernel

/-- Position five in the second flipped list is the actual collapsed protected face. -/
private theorem cutNextFace_zero :
    coordinateTriangleArea cutNewFace.first cutNewFace.second cutNewFace.third = 0 := by
  decide +kernel

/-- The actual two-cut bank carries a nonzero adjacent face to zero.

Both original slots have distinct face indices and nonzero signed areas. The
same protected entry is carried through two retained ready, clear selections;
the first slot's second output face has zero signed area.
-/
example :
    coordinateTriangleArea cutOldFace.first cutOldFace.second cutOldFace.third ≠ 0 ∧
    coordinateTriangleArea cutOtherOldFace.first cutOtherOldFace.second cutOtherOldFace.third ≠ 0 ∧
    coordinateTriangleArea cutNewFace.first cutNewFace.second cutNewFace.third = 0 ∧
    cutSeedAfter.val.first.val.source ≠ cutSeedAfter.val.second.val.source ∧
    scanClear cutScan = true ∧ scanClear nextCutScan = true := by
  refine ⟨cutFirstFace_nonzero, cutOtherFirstFace_nonzero, cutNextFace_zero, ?_,
    cutScan_clear, nextCutScan_clear⟩
  intro same
  have positions := congrArg Fin.val same
  have impossible : 5 = 0 := cutSeedAfter_first_index.symm.trans
    (positions.trans cutSeedAfter_second_index)
  cases impossible

end TestPurelib.Geometry.TriangleRecoveryProtectedFaceGeometry
