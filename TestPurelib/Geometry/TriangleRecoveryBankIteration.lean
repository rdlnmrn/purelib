module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankIteration
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxSeamMatch
-- Reduce the actual cuts and retained readiness decisions for the fixed trace.
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Indexed
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
-- Reduce the original crossing count for this fixed trace.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryMeasure
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Triangles.Containment.Decision
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankIteration
meta import Purelib.Geometry.Triangles.BoxRefinement
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! The original recovery traversal can skip a ready, unmatched occurrence. -/

namespace TestPurelib.Geometry.TriangleRecoveryBankIteration

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An ordinary importer can run recovery on the retained current bank. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {faces : List CoordinateTriangle} (previous : Refinement triangle faces)
    (bank : retained.CurrentBank faces) (first last : Canonical) (fuel : Nat) :
    RecoveryBankIteration retained first last fuel faces previous bank :=
  iterateRecoveryBank retained first last fuel faces previous bank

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

/-- The fixed traversal retains each rejected occurrence before its first matching seam. -/
private theorem scan_readback : readings (selectRecoveryBank (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit)
    work.originalIncidenceWork.currentBank.seams) =
    [(0, false, none), (1, false, none), (2, false, none), (3, true, none), (4, true, some (2, true))] := by
  decide +kernel

/-- Read the scans actually retained by the bounded iteration and its stop. -/
private def trace {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    RecoveryBankIteration retained first last fuel faces previous bank →
      List (List (Nat × Bool × Option (Nat × Bool))) × Nat
  | _, _, _, _, .zero _ => ([], 0)
  | _, _, _, _, .limit _ => ([], 1)
  | _, _, _, _, .exhausted scan _ _ => ([readings scan], 2)
  | _, _, _, _, .recovered scan _ _ _ _ _ _ _ => ([readings scan], 3)
  | _, _, _, _, .clear scan _ _ _ _ _ _ _ _ next =>
      let tail := trace next
      (readings scan :: tail.1, tail.2)

/-- The actual positive-area construction reaches the later matched flip and its fuel stop. -/
example : (trace (iterateRecoveryBank work.originalIncidenceWork
    (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit) 1 _ previous
    work.originalIncidenceWork.currentBank)).1 =
    [[(0, false, none), (1, false, none), (2, false, none),
        (3, true, none), (4, true, some (2, true))]] := by
  decide +kernel

/-- The retained continuation reaches its finite fuel stop. -/
example : (trace (iterateRecoveryBank work.originalIncidenceWork
    (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit) 1 _ previous
    work.originalIncidenceWork.currentBank)).2 = 1 := by
  decide +kernel

/-- The same actual one-flip run, retained for terminal readback. -/
private def oneFlip := iterateRecoveryBank work.originalIncidenceWork
  (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit) 1 _ previous
  work.originalIncidenceWork.currentBank

/-- Read the indexed sides of each actual terminal seam in bank order. -/
private def terminalSeams := oneFlip.terminal.bank.seams.map fun seam =>
  (seam.first.val.source.val, seam.first.val.first.val,
    seam.second.val.source.val, seam.second.val.first.val)

/-- Read the finite stopping reason without turning inconclusivity into recovery. -/
private def terminalStop : Nat := match oneFlip.terminal.stop with
  | .zero _ => 0
  | .limit _ => 1
  | .exhausted _ _ _ => 2
  | .recovered _ _ => 3

/-- The retained fuel stop is the terminal reason. -/
example : terminalStop = 1 := by
  decide +kernel

/- The surviving seams and inserted diagonal remain in their actual bank order. -/
/--
info: [(5, 0, 0, 1), (4, 0, 8, 0), (7, 0, 2, 0), (1, 0, 0, 2), (2, 2, 0, 0), (4, 1, 3, 2), (5, 2, 3, 0), (7, 1, 6, 2),
  (1, 2, 6, 0), (1, 1, 8, 2)]
-/
#guard_msgs in
#eval terminalSeams

/-- The same initial uniqueness is transported to the actual terminal refinement. -/
example (unique : previous.StrictInteriorUnique) : oneFlip.terminal.refinement.StrictInteriorUnique :=
  oneFlip.terminal_strictInteriorUnique unique

/-- Every vertex after the actual one-flip run was already in the original cut leaves. -/
example (vertex : Canonical) (present : HasVertex oneFlip.terminal.faces vertex) :
    HasVertex work.leaves vertex := oneFlip.terminal_vertex_origin vertex present

end TestPurelib.Geometry.TriangleRecoveryBankIteration
