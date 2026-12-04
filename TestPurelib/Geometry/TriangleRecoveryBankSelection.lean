module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSelection
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxSeamMatch
-- Reduce the actual cuts and retained readiness decisions for the fixed trace.
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Indexed
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Triangles.Containment.Decision
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSelection
meta import Purelib.Geometry.Triangles.BoxRefinement
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! The original recovery traversal can skip a ready, unmatched occurrence. -/

namespace TestPurelib.Geometry.TriangleRecoveryBankSelection

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An ordinary client uses the matched seam pair and retained readiness together. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    {index : Fin (recoveryCandidates faces first last).length}
    (visit : RecoveryBankAttempt index) (ready : visit.attempt.complete.Ready)
    (seam : CyclicIndexedSeam faces) (direction : Bool)
    (matched : RecoveryBankMatch index seam direction)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original (RecoveryBankMatch.pair index seam direction matched).pair.flippedFaces :=
  (RecoveryBankMatch.pair_flippedFaces index seam direction matched).symm ▸ visit.refine ready previous

/-- A found bank occurrence feeds both the retained refinement and the current bank flip. -/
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

/-- Consume the found occurrence after its rejected prefix with the existing bank flip. -/
private def flipSelected {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces)
    {first last : Canonical} (previous : Refinement triangle faces) :
    {indices : List (Fin (recoveryCandidates faces first last).length)} →
      RecoveryBankScan bank.seams indices →
        Option (Σ pair : IndexedSeamPair faces, bank.FlipData pair × Refinement triangle pair.pair.flippedFaces)
  | _, .exhausted => none
  | _, .found (index := index) visit ready hit matched =>
    let pair := RecoveryBankMatch.pair index (bank.seams[hit.1.val]'hit.1.isLt) hit.2 matched
    some ⟨pair, bank.flip pair,
      (RecoveryBankMatch.pair_flippedFaces index _ hit.2 matched).symm ▸ visit.refine ready previous⟩
  | _, .rejected _ _ tail => flipSelected bank previous tail

/-- The positive-area original parent used by the four-cut recovery trace. -/
private def triangle : CoordinateTriangle := ⟨⟨-1, -1⟩, ⟨1, 0⟩, ⟨-1, 1 / 2⟩⟩

/-- The actual unit-box side-line cuts and current incidence bank. -/
private def work := boxLineSequence Box.unit triangle

/-- The original cuts give the refinement consumed by the selected flip. -/
private def previous : Refinement triangle work.leaves := by
  simpa only [List.nil_append, List.append_nil] using work.refine [] [] .original

/-- Read only the visited positions and the selected current seam index. -/
private def readings {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)} :
    {indices : List (Fin (recoveryCandidates faces first last).length)} →
      RecoveryBankScan seams indices → List (Nat × Bool × Option (Nat × Bool))
  | _, .exhausted => []
  | _, .found (index := index) _ _ hit _ => [(index.val, true, some (hit.1.val, hit.2))]
  | _, .rejected (index := index) _ reason tail =>
    let ready := match reason with
      | .unready _ => false
      | .unmatched _ _ => true
    (index.val, ready, none) :: readings tail

/-- The parent's positive orientation is exact. -/
example : 0 < Purelib.Geometry.Triangles.AffineCut.level triangle.first triangle.second triangle.third := by
  decide +kernel

/- The fourth occurrence is ready but unmatched; the fifth matches seam two. -/
/-- info: [(0, false, none), (1, false, none), (2, false, none), (3, true, none), (4, true, some (2, true))] -/
#guard_msgs in
#eval readings (selectRecoveryBank (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit)
  work.originalIncidenceWork.currentBank.seams)

/-- The fixed traversal really reaches the later matched occurrence. -/
example : readings (selectRecoveryBank (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit)
    work.originalIncidenceWork.currentBank.seams) =
    [(0, false, none), (1, false, none), (2, false, none), (3, true, none), (4, true, some (2, true))] := by
  decide +kernel

/-- The same actual scan supplies a bank flip and refinement without another attempt. -/
example : (flipSelected work.originalIncidenceWork.currentBank previous
    (selectRecoveryBank (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit)
      work.originalIncidenceWork.currentBank.seams)).isSome = true := by
  decide +kernel

end TestPurelib.Geometry.TriangleRecoveryBankSelection
