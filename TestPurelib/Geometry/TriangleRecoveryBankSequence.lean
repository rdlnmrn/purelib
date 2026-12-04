module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence

/-! Ordinary-import readbacks of bounded ordered bank recovery. -/

namespace TestPurelib.Geometry.TriangleRecoveryBankSequence

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
  {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
  {faces : List CoordinateTriangle} {previous : Refinement triangle faces}
  {bank : retained.CurrentBank faces} {first last : Canonical} {fuel : Nat}
  {requests : List RecoveryBankRequest}

/-- An ordinary import reads the final empty stage of the original builder. -/
example (originalFaces : List CoordinateTriangle) :
    LineSequence.build [] originalFaces = .nil := LineSequence.build_nil originalFaces

/-- The first original line stage is available through an ordinary import. -/
example (start finish : Canonical) (tail : List (Canonical × Canonical))
    (originalFaces : List CoordinateTriangle) :
    LineSequence.build ((start, finish) :: tail) originalFaces =
      .cons (LineCuts.build start finish originalFaces)
        (LineSequence.build tail (LineCuts.build start finish originalFaces).leaves) :=
  LineSequence.build_cons start finish tail originalFaces

/-- An ordinary import reads the original ordered box lines. -/
example (box : Box) :
    boxLines box =
      [(Corners.sideStart box 0, Corners.sideFinish box 0),
       (Corners.sideStart box 1, Corners.sideFinish box 1),
       (Corners.sideStart box 2, Corners.sideFinish box 2),
       (Corners.sideStart box 3, Corners.sideFinish box 3)] := boxLines_eq box

/-- The original box sequence retains the box and triangle as its builder inputs. -/
example (box : Box) (face : CoordinateTriangle) :
    boxLineSequence box face = LineSequence.build (boxLines box) [face] :=
  boxLineSequence_eq box face

/-- An ordinary import reads both constructors of the original per-face cut builder. -/
example (start finish : Canonical) (face : CoordinateTriangle) (rest : List CoordinateTriangle) :
    LineCuts.build start finish [] = .nil ∧
      LineCuts.build start finish (face :: rest) =
        .cons (AffineCut.build start finish face) ⟨cutFace (AffineCut.build start finish face), rfl⟩
          (LineCuts.build start finish rest) :=
  ⟨LineCuts.build_nil start finish, LineCuts.build_cons start finish face rest⟩

/-- Ordinary imports read the cached leaves of each actual cut-bank constructor. -/
example {start finish : Canonical} {face : CoordinateTriangle} {rest : List CoordinateTriangle}
    (cut : AffineCut.Cut start finish face)
    (localWork : {value : Σ leaves, Refinement face leaves // value = cutFace cut})
    (tail : LineCuts start finish rest) :
    (LineCuts.nil : LineCuts start finish []).leaves = [] ∧
      (LineCuts.cons cut localWork tail).leaves = localWork.val.1 ++ tail.leaves :=
  ⟨LineCuts.leaves_nil start finish, LineCuts.leaves_cons cut localWork tail⟩

/-- The final leaves of a multi-stage sequence come from its original tail. -/
example {start finish : Canonical} {stages : List (Canonical × Canonical)}
    {originalFaces : List CoordinateTriangle} (work : LineCuts start finish originalFaces)
    (tail : LineSequence stages work.leaves) :
    (LineSequence.cons work tail).leaves = tail.leaves := LineSequence.leaves_cons work tail

/-- Building no requests retains the initial faces, refinement, and bank. -/
example :
    let sequence := RecoveryBankSequence.build retained [] faces previous bank
    sequence.faces = faces ∧ sequence.remaining = [] ∧ sequence.stops = [] ∧
      sequence.refinement = previous ∧ sequence.bank = bank :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An actual zero stop retains its own request and the unvisited suffix. -/
example (count : strictCrossingCount first last faces = 0) :
    let run := RecoveryBankIteration.zero (fuel := fuel) (previous := previous) (bank := bank) count
    let sequence : RecoveryBankSequence retained (((first, last), fuel) :: requests) faces previous bank :=
      .stopped run (fun h => h)
    sequence.remaining = (((first, last), fuel) :: requests) ∧ sequence.faces = faces ∧
      sequence.bank = bank ∧ sequence.stops = [(((first, last), fuel), .zero)] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An actual finite fuel stop retains its zero budget and unvisited suffix. -/
example (nonzero : strictCrossingCount first last faces ≠ 0) :
    let run := RecoveryBankIteration.limit (previous := previous) (bank := bank) nonzero
    let sequence : RecoveryBankSequence retained (((first, last), 0) :: requests) faces previous bank :=
      .stopped run (fun h => h)
    sequence.remaining = (((first, last), 0) :: requests) ∧ sequence.faces = faces ∧
      sequence.bank = bank ∧ sequence.stops = [(((first, last), 0), .limit)] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- An exhausted actual scan retains its request and unvisited suffix. -/
example (scan : RecoveryBankScan bank.seams
    (List.ofFn fun i : Fin (recoveryCandidates faces first last).length => i))
    (actual : scan = selectRecoveryBank first last bank.seams) (done : scan.Exhausted) :
    let run := RecoveryBankIteration.exhausted (fuel := fuel) (previous := previous) scan actual done
    let sequence : RecoveryBankSequence retained (((first, last), fuel + 1) :: requests) faces previous bank :=
      .stopped run (fun h => h)
    sequence.remaining = (((first, last), fuel + 1) :: requests) ∧ sequence.faces = faces ∧
      sequence.bank = bank ∧ sequence.stops = [(((first, last), fuel + 1), .exhausted)] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A genuinely recovered head reads back before its actual retained suffix. -/
example (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained requests run.terminal.faces run.terminal.refinement run.terminal.bank) :
    (RecoveryBankSequence.cons run recovered tail).stops =
      (((first, last), fuel), .recovered) :: tail.stops := by
  change (((first, last), fuel), run.stopKind) :: tail.stops = _
  rw [run.stopKind_of_recovered recovered]

/-- A recovered head supplies its actual indexed seam through the retained suffix. -/
example (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained requests run.terminal.faces run.terminal.refinement run.terminal.bank)
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 first last) :
    CyclicIndexedSeam.Protected tail.bank first last ⊕ CyclicIndexedSeam.Protected tail.bank last first :=
  RecoveryBankSequence.recoveredHeadProtected run recovered tail clear

/-- A singleton triangle and its uncut retained incidence work. -/
private def sampleTriangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- The actual empty line sequence for the singleton. -/
private def sampleWork : LineSequence [] [sampleTriangle] := .nil

/-- The exact refinement at the retained leaves. -/
private def samplePrevious : Refinement sampleTriangle sampleWork.leaves := by
  simpa only [List.nil_append, List.append_nil] using sampleWork.refine [] [] .original

/- The actual builder stops at the zero-crossing first request, retaining its suffix. -/
/-- info: ([Purelib.Geometry.Triangles.BoxRefinement.RecoveryBankStopKind.zero], 2) -/
#guard_msgs in
#eval
  let sequence := RecoveryBankSequence.build sampleWork.originalIncidenceWork
    [((⟨0, 0⟩, ⟨0, 0⟩), 0), ((⟨0, 0⟩, ⟨1, 0⟩), 1)]
    sampleWork.leaves samplePrevious sampleWork.originalIncidenceWork.currentBank
  (sequence.stops.map Prod.snd, sequence.remaining.length)

end TestPurelib.Geometry.TriangleRecoveryBankSequence
