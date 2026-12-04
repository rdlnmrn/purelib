module

import Purelib.Geometry.Triangles.BoxRefinement.LoopSupport
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected.Recovered
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected.Terminal
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSeedArea
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSelection
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence.Invariants
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.ProtectedSeam
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Indexed
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.RetainedArea
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Indexed

/-!
# Triangle-recovery ordinary-import client regressions

Consolidated ordinary-import client regressions for triangle recovery banks,
protected seams, retained areas, and loop support.
-/

namespace TestPurelib.Geometry.TriangleRecovery.Clients

namespace TriangleRecoveryBankClient

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An original matched occurrence supplies its bank flip and refinement. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces)
    {first last : Canonical} {index : Fin (recoveryCandidates faces first last).length}
    (visit : RecoveryBankAttempt index) (ready : visit.attempt.complete.Ready)
    (hit : Fin bank.seams.length × Bool)
    (matched : RecoveryBankMatch index (bank.seams[hit.1.val]'hit.1.isLt) hit.2)
    (previous : Refinement triangle faces) :
    let pair := RecoveryBankMatch.pair index (bank.seams[hit.1.val]'hit.1.isLt) hit.2 matched
    bank.FlipData pair × Refinement triangle pair.pair.flippedFaces :=
  ⟨bank.flip _, (RecoveryBankMatch.pair_flippedFaces index _ hit.2 matched).symm ▸
    visit.refine ready previous⟩

end TriangleRecoveryBankClient

namespace TriangleRecoveryBankProtected

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A client follows the actual run with its original noncrossing seam. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b) :
    run.Protected clear seed := run.protect clear seed

/-- The selected transport preserves both ordered indexed slots. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last a b : Canonical}
    {bank : retained.CurrentBank faces}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan bank.seams indices} (selection : scan.Selection)
    (flipped : bank.FlipData selection.pair) (flip_eq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b) :
    ∃ firstSide : selection.pair.SideSurvives seed.val.first,
      ∃ secondSide : selection.pair.SideSurvives seed.val.second,
        ((selection.protectFlip flipped flip_eq seed clear).castBank
          (congrArg (fun data => data.bank) flip_eq)).val.first =
          selection.pair.flipSide seed.val.first firstSide ∧
        ((selection.protectFlip flipped flip_eq seed clear).castBank
          (congrArg (fun data => data.bank) flip_eq)).val.second =
          selection.pair.flipSide seed.val.second secondSide :=
  selection.protectFlip_slots flipped flip_eq seed clear

end TriangleRecoveryBankProtected

namespace TriangleRecoveryBankProtectedRecovered

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A recovered run provides its inserted seam in its actual orientation. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (success : run.IsRecovered) :
    CyclicIndexedSeam.Protected run.terminal.bank first last ⊕
      CyclicIndexedSeam.Protected run.terminal.bank last first :=
  (run.recoveredSeed success).protected run

/-- A zero stop is inconclusive and cannot supply a recovered witness. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (count : strictCrossingCount first last faces = 0) :
    ¬ (RecoveryBankIteration.zero (fuel := fuel) (previous := previous) (bank := bank) count).IsRecovered :=
  fun impossible => impossible

end TriangleRecoveryBankProtectedRecovered

namespace TriangleRecoveryBankProtectedTerminal

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original seed is carried by the actual run to its terminal bank. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b) :
    CyclicIndexedSeam.Protected run.terminal.bank a b :=
  (run.protectedTerminal seed clear).2.val

/-- The client can connect the returned entry to its retained path. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b) :
    (run.protectedTerminal seed clear).2.val =
      (run.protectedTerminal seed clear).1.terminal clear run seed :=
  run.protectedTerminal_eq seed clear

/-- A zero stop returns the original entry, without claiming recovery. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (count : strictCrossingCount first last faces = 0)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (path : (RecoveryBankIteration.zero (fuel := fuel) (previous := previous) count).Protected clear seed) :
    path.terminal clear (.zero count) seed = seed := path.property

end TriangleRecoveryBankProtectedTerminal

namespace TriangleRecoveryBankSeedArea

open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

example {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces) :
    pair.insertedCyclicSeam.first.val.source ≠ pair.insertedCyclicSeam.second.val.source :=
  pair.insertedCyclicSeam_faces_distinct

/-- An ordinary client obtains geometry for the exact seed of its recovered run. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (success : run.IsRecovered) : (run.recoveredSeed success).FaceGeometry run :=
  (run.recoveredSeed success).faceGeometry run

/-- The selected recovered flip's exact inserted seam has both areas and indices. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan seams indices} (selection : scan.Selection)
    (oldReady : selection.visit.attempt.candidate.checked.Ready)
    (same : (selection.visit.attempt.candidate.pair.left.opposite = first ∧
        selection.visit.attempt.candidate.pair.right.opposite = last) ∨
      (selection.visit.attempt.candidate.pair.left.opposite = last ∧
        selection.visit.attempt.candidate.pair.right.opposite = first)) :
    selection.pair.insertedCyclicSeam.FaceGeometry :=
  selection.recovered_inserted_geometry oldReady same

end TriangleRecoveryBankSeedArea

namespace TriangleRecoveryBankSequenceInvariants

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
  {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
  {faces : List CoordinateTriangle} {previous : Refinement triangle faces}
  {bank : retained.CurrentBank faces} {first last : Canonical} {fuel : Nat}
  {requests : List RecoveryBankRequest}

/-- An arbitrary sequence traces final vertices to its original input faces. -/
example (sequence : RecoveryBankSequence retained requests faces previous bank)
    (vertex : Canonical) (present : HasVertex sequence.faces vertex) : HasVertex faces vertex :=
  sequence.vertex_origin vertex present

/-- An arbitrary stopped run retains uniqueness at its actual terminal refinement. -/
example (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (inconclusive : ¬ run.IsRecovered) (unique : previous.StrictInteriorUnique) :
    (RecoveryBankSequence.stopped (requests := requests) run inconclusive).refinement.StrictInteriorUnique :=
  (RecoveryBankSequence.stopped run inconclusive).strictInteriorUnique unique

/-- A stopped run traces its actual terminal vertices to its original input. -/
example (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (inconclusive : ¬ run.IsRecovered) (vertex : Canonical)
    (present : HasVertex run.terminal.faces vertex) : HasVertex faces vertex :=
  (RecoveryBankSequence.stopped (requests := requests) run inconclusive).vertex_origin vertex present

/-- A recovered head and its arbitrary retained suffix preserve initial uniqueness. -/
example (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained requests run.terminal.faces run.terminal.refinement run.terminal.bank)
    (unique : previous.StrictInteriorUnique) : tail.refinement.StrictInteriorUnique :=
  (RecoveryBankSequence.cons run recovered tail).strictInteriorUnique unique

/-- A recovered head and its retained suffix trace final vertices to the original faces. -/
example (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained requests run.terminal.faces run.terminal.refinement run.terminal.bank)
    (vertex : Canonical) (present : HasVertex tail.faces vertex) : HasVertex faces vertex :=
  (RecoveryBankSequence.cons run recovered tail).vertex_origin vertex present

end TriangleRecoveryBankSequenceInvariants

namespace TriangleRecoveryIncidence

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A side of the actual retained flip has an original classification or an inserted slot. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (selected : Fin retained.indexedSeams.1.length)
    (target : IndexedSide (retained.indexedSeams.1[selected.val]'selected.isLt).pair.flippedFaces) :
    let seam := retained.indexedSeams.1[selected.val]'selected.isLt
    (∃ side : IndexedSide work.leaves, ∃ survives : seam.SideSurvives side,
      seam.flipSide side survives = target ∧
      seam.flipPositions (.inl (side.val.source, side.val.first)) =
        .inl (target.val.source, target.val.first) ∧
      sourceCoordinates work.leaves side.val = sourceCoordinates seam.pair.flippedFaces target.val ∧
      ((∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
        (∃ index : Fin retained.indexedSeams.1.length,
          let pair := retained.indexedSeams.1[index.val]'index.isLt
          side = pair.reverseSide ∨ side = pair.forwardSide) ∨
        ∃ index : Fin retained.indexedSeams.2.length,
          side = (retained.indexedSeams.2[index.val]'index.isLt).side)) ∨
      target = seam.insertedForward ∨ target = seam.insertedReverse :=
  retained.flip_classify selected target

end TriangleRecoveryIncidence

namespace TriangleRecoveryIndexedCandidate

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The annotated index is the same original position. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) :
    (recoveryCandidateSideIndex index).val = index.val := recoveryCandidateSideIndex_val index

/-- Any bounded position retains its exact original pair and side. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) :
    let candidate := (recoveryCandidates faces first last)[index.val]'index.isLt
    let tracked := recoveryCandidateSideIndex index
    let item := (edgeCandidatesWithSide faces)[tracked.val]'tracked.isLt
    item.2 = (⟨candidate.first, candidate.last, candidate.pair⟩ : EdgeCandidate faces) ∧
    (recoveryCandidateSide index).val.source = candidate.pair.left.faceIndex ∧
    (recoveryCandidateSide index).val.first = item.1 ∧
    sourceCoordinates faces (recoveryCandidateSide index).val = (candidate.last, candidate.first) :=
  ⟨recoveryCandidateSideIndex_candidate index, recoveryCandidateSide_spec index⟩

/-- An individual ready candidate supplies the crossing, without a selection. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length)
    (ready : ((recoveryCandidates faces first last)[index.val]'index.isLt).attempt.complete.Ready) :
    StrictEdgeCrossing first last (sourceCoordinates faces (recoveryCandidateSide index).val).1
      (sourceCoordinates faces (recoveryCandidateSide index).val).2 :=
  recoveryCandidateSide_strictCrossing index ready

/-- A cut of a collapsed face gives repeated earlier face occurrences with different slots. -/
private def collapsedWork :=
  LineSequence.build [(⟨1, -1⟩, ⟨1, 1⟩)] [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩]

/-- Read the index, retained cyclic slot, and original face positions. -/
private def readings : List (Nat × Nat × Nat × Nat) :=
  let candidates := recoveryCandidates collapsedWork.leaves ⟨0, -1⟩ ⟨0, 1⟩
  List.ofFn fun index : Fin candidates.length =>
    let candidate := candidates[index.val]'index.isLt
    let side := recoveryCandidateSide index
    (index.val, side.val.first.val, side.val.source.val, candidate.pair.rightFaceIndex.val)

/-- info: [(0, 0, 0, 2), (1, 1, 0, 2), (2, 2, 0, 1)] -/
#guard_msgs in
#eval readings

end TriangleRecoveryIndexedCandidate

namespace TriangleRecoveryLoopSupport

open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original triangle of the endpoint-cut example. -/
private def triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- With no cut, the actual retained loop bank is empty. -/
example (loop : IndexedLoop (LineSequence.build [] [triangle]).leaves)
    (member : loop ∈ (LineSequence.build [] [triangle]).originalIncidenceWork.indexedSeams.2) : False := by
  obtain ⟨line, member, _⟩ :=
    (LineSequence.build [] [triangle]).originalIncidenceWork.loop_on_original_line loop member
  cases member

/-- The existing endpoint example really has a retained indexed loop and its line support. -/
example :
    let lines := [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    let work := LineSequence.build lines [triangle]
    ∃ index : Fin work.originalIncidenceWork.indexedSeams.2.length,
      let loop := work.originalIncidenceWork.indexedSeams.2[index.val]'index.isLt
      ∃ line ∈ lines, AffineCut.level line.1 line.2 loop.vertex = 0 := by
  obtain ⟨index, _⟩ := LineSequence.endpointCut_indexedLoopObstruction
  exact ⟨index, (LineSequence.build _ [triangle]).originalIncidenceWork.loop_on_original_line _
    (List.getElem_mem index.isLt)⟩

/-- Repeated cuts and a degenerate line still use the original line list. -/
example :
    let lines := [(⟨1, -1⟩, ⟨1, 3⟩), (⟨1, -1⟩, ⟨1, 3⟩), (⟨0, 0⟩, ⟨0, 0⟩)]
    let work := LineSequence.build lines [triangle]
    ∀ loop ∈ work.originalIncidenceWork.indexedSeams.2,
      ∃ line ∈ lines, AffineCut.level line.1 line.2 loop.vertex = 0 := by
  dsimp only
  intro loop member
  exact (LineSequence.build _ [triangle]).originalIncidenceWork.loop_on_original_line loop member

/-- Collapsed original faces retain the same unconditional support guarantee. -/
example :
    let lines := [(⟨0, 0⟩, ⟨0, 0⟩), (⟨0, -1⟩, ⟨0, 1⟩)]
    let work := LineSequence.build lines [⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩]
    ∀ loop ∈ work.originalIncidenceWork.indexedSeams.2,
      ∃ line ∈ lines, AffineCut.level line.1 line.2 loop.vertex = 0 := by
  dsimp only
  intro loop member
  exact (LineSequence.build _ [_]).originalIncidenceWork.loop_on_original_line loop member

end TriangleRecoveryLoopSupport

namespace TriangleRecoveryProtectedSeam

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original coordinate triangle. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- The actual four line cuts of the original unit box. -/
private def cuts := boxLineSequence Box.unit original

/-- The original refinement through those retained cuts. -/
private def previous : Refinement original cuts.leaves := by
  simpa only [List.nil_append, List.append_nil] using cuts.refine [] [] .original

/-- Two ordered diagonal recovery requests. -/
private def targets : List (Canonical × Canonical) :=
  [(⟨0, 0⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩)]

/-- The actual recovery sequence on the retained box-cut leaves. -/
private def sequence := RecoverySequence.build original targets cuts.leaves previous

/-- The incidence work retained by the original box cuts. -/
private def retained := cuts.originalIncidenceWork

/-- The initial bank owned by that same incidence work. -/
private def bank := retained.currentBank

/-- The bank trace follows the actual ordered recovery sequence. -/
private def trace := sequence.bankTrace retained bank

/-- A supplied seed survives to a supplied complete final bank.

The hypotheses provide an actual initial indexed seam, noncrossing for each
requested target, and a complete matching trace. No recovery result is assumed.
-/
private def finalEntry (a b : Canonical)
    (seed : CyclicIndexedSeam.Protected bank a b)
    (clear : ∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 a b)
    (output : retained.CurrentBank sequence.faces)
    (complete : RecoverySequence.BankTrace.finalBank retained sequence bank trace = some output) :
    CyclicIndexedSeam.Protected output a b :=
  let path := RecoverySequence.BankTrace.protect retained sequence clear bank trace seed
  path.final retained sequence clear bank trace seed output complete

end TriangleRecoveryProtectedSeam

namespace TriangleRecoveryRetainedArea

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- The unit box uses its actual four-line cuts on the supplied original triangle. -/
example (original : CoordinateTriangle) :
    cellArea Box.unit original = CoordinateFan.areaSum (retainedFaces Box.unit original) :=
  cellArea_eq_retainedFaces Box.unit ⟨by decide, by decide⟩ original

/-- The indices are assigned before filtering the actual cut leaves. -/
example (original : CoordinateTriangle) :
    retainedOccurrences Box.unit original =
      ((boxLineSequence Box.unit original).leaves.zipIdx).filter
        (fun entry => decide (VertexwiseContained Box.unit entry.1)) := rfl

/-- Selected faces are read back in indexed occurrence order. -/
example (original : CoordinateTriangle) :
    retainedFaces Box.unit original = (retainedOccurrences Box.unit original).map Prod.fst := rfl

end TriangleRecoveryRetainedArea

namespace TriangleRecoveryTrackedClient

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The tracked search retains the original ordered recovery result. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) :
    (retained.selectRecoveryTracked first last).1 =
      selectRecovery (recoveryCandidates work.leaves first last) :=
  retained.selectRecoveryTracked_result first last

/-- The retained cyclic side belongs to the selected original face. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) :
    selection.trackedSide.val.source = selection.selected.candidate.pair.left.faceIndex :=
  selection.trackedSide_spec.1

end TriangleRecoveryTrackedClient

end TestPurelib.Geometry.TriangleRecovery.Clients
