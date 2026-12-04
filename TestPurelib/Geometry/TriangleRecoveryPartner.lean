module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Partner
-- Kernel-reduce the original cuts, retained bank, selected occurrence and readiness decisions.
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Triangles.Containment.Decision
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Partner
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import client of the selected original seam partner check. -/

namespace TestPurelib.Geometry.TriangleRecoveryPartner

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A failed original-bank search retains absence and the local geometric obstruction. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last))
    (index : Fin retained.currentBank.seams.length) (direction : Bool)
    (tracked : (if direction then (retained.currentBank.seams[index.val]'index.isLt).second
      else (retained.currentBank.seams[index.val]'index.isLt).first) = selection.trackedSide) :
    {found : Fin retained.currentBank.seams.length × Bool //
      selection.SeamMatch (retained.currentBank.seams[found.1.val]'found.1.isLt) found.2} ⊕
    {_unit : Unit // (∀ index : Fin retained.currentBank.seams.length, ∀ direction : Bool,
      ¬ selection.SeamMatch (retained.currentBank.seams[index.val]'index.isLt) direction) ∧
      ¬ selection.ForwardFaceUnique} :=
  retained.checkSelectedPartner selection index direction tracked

/-- The original seam's forward tracked side has a strictly earlier opposite face. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last))
    (index : Fin retained.indexedSeams.1.length)
    (tracked : (retained.indexedSeams.1[index.val]'index.isLt).forwardSide = selection.trackedSide) :
    (retained.indexedSeams.1[index.val]'index.isLt).reverseSide.val.source.val <
      selection.selected.candidate.pair.rightFaceIndex.val :=
  retained.selected_forward_partner_lt selection index tracked

/-- A reverse tracked original seam uses its own later face under the local uniqueness premise. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last))
    (index : Fin retained.indexedSeams.1.length)
    (tracked : (retained.indexedSeams.1[index.val]'index.isLt).reverseSide = selection.trackedSide)
    (unique : (retained.indexedSeams.1[index.val]'index.isLt).LaterFaceUnique) :
    (retained.indexedSeams.1[index.val]'index.isLt).forwardSide.val.source =
      selection.selected.candidate.pair.rightFaceIndex :=
  retained.selected_reverse_partner_of_laterFaceUnique selection index tracked unique

/-- The original triangle and its two ordered cuts. -/
private def work :=
  LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]

/-- Run the real selection and check a seam that its original bank search found. -/
private def actualView : Option (Nat × Bool) :=
  let retained := work.originalIncidenceWork
  match selectRecovery (recoveryCandidates work.leaves ⟨0, 1⟩ ⟨1, 0⟩) with
  | .exhausted .. => none
  | .found selection =>
    match selection.findCurrentSeam retained.currentBank.seams with
    | .inr _ => none
    | .inl found =>
      match retained.checkSelectedPartner selection found.val.1 found.val.2 found.property.1 with
      | .inl result => some (result.val.1.val, result.val.2)
      | .inr _ => none

/-- info: some (1, true) -/
#guard_msgs in
#eval actualView

/-- A positively oriented original triangle. -/
private def triangle : CoordinateTriangle := ⟨⟨0,0⟩, ⟨2,0⟩, ⟨0,2⟩⟩
/-- Its actual horizontal and diagonal line cuts. -/
private def cuts := LineSequence.build [(⟨-1,1⟩,⟨3,1⟩), (⟨-1,-1⟩,⟨3,3⟩)] [triangle]
/-- The first target endpoint. -/
private def first : Canonical := ⟨-1,1⟩
/-- The second target endpoint. -/
private def last : Canonical := ⟨3/2,-1⟩

/-- Exact selected-search and original seam evidence, including indexed face mismatch. -/
private abbrev Witness {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) (first last : Canonical) (direction : Bool)
    (position skipped trackedFace oppositeFace selectedFace : Nat) :=
  Σ selection : RecoverySelection (recoveryCandidates work.leaves first last),
    {index : Fin work.originalIncidenceWork.currentBank.seams.length //
      let bank := work.originalIncidenceWork.currentBank
      selectRecovery (recoveryCandidates work.leaves first last) = .found selection ∧
      index.val = position ∧ selection.before.length = skipped ∧
      selection.trackedSide.val.source.val = trackedFace ∧
      (if direction then (bank.seams[index.val]'index.isLt).first
        else (bank.seams[index.val]'index.isLt).second).val.source.val = oppositeFace ∧
      selection.selected.candidate.pair.rightFaceIndex.val = selectedFace ∧
      (if direction then (bank.seams[index.val]'index.isLt).second
        else (bank.seams[index.val]'index.isLt).first) = selection.trackedSide ∧
      (if direction then (bank.seams[index.val]'index.isLt).first
        else (bank.seams[index.val]'index.isLt).second).val.source ≠
          selection.selected.candidate.pair.rightFaceIndex ∧
      (∀ i : Fin bank.seams.length, ∀ direction : Bool,
        ¬ selection.SeamMatch (bank.seams[i.val]'i.isLt) direction)}

/-- Search for the exact indexed mismatch while retaining the original no-match proof. -/
private def witnessAttempt {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) (first last : Canonical) (direction : Bool)
    (position skipped trackedFace oppositeFace selectedFace : Nat) :
    Option (Witness work first last direction position skipped trackedFace oppositeFace selectedFace) :=
  let retained := work.originalIncidenceWork
  match h : selectRecovery (recoveryCandidates work.leaves first last) with
  | .exhausted .. => none
  | .found selection =>
    match selection.findCurrentSeam retained.currentBank.seams with
    | .inl _ => none
    | .inr absent =>
      if bound : position < retained.currentBank.seams.length then
        let index : Fin retained.currentBank.seams.length := ⟨position, bound⟩
        let seam := retained.currentBank.seams[index.val]'index.isLt
        let chosen := if direction then seam.second else seam.first
        let opposite := if direction then seam.first else seam.second
        letI := IndexedSide.eqDecision chosen selection.trackedSide
        if tracked : chosen = selection.trackedSide then
          if different : opposite.val.source ≠ selection.selected.candidate.pair.rightFaceIndex then
            if beforeEq : selection.before.length = skipped then
              if trackedEq : selection.trackedSide.val.source.val = trackedFace then
                if oppositeEq : opposite.val.source.val = oppositeFace then
                  if selectedEq : selection.selected.candidate.pair.rightFaceIndex.val = selectedFace then
                    some ⟨selection, ⟨index, h, rfl, beforeEq, trackedEq, oppositeEq, selectedEq,
                      tracked, different, absent.property⟩⟩
                  else none
                else none
              else none
            else none
          else none
        else none
      else none

/-- The positive-parent example uses the actual eighth-skipped selection. -/
private def sample := witnessAttempt cuts first last false 5 8 5 4 6


/-- The positive parent and all original selected-occurrence data are kernel checked. -/
private theorem witnessFound : sample.isSome = true := by decide +kernel

/-- The two cuts use a positively oriented, nondegenerate original triangle. -/
example : 0 < Purelib.Geometry.Triangles.AffineCut.level triangle.first triangle.second triangle.third := by
  decide +kernel

/-- The original search selected a ready candidate with a different retained seam partner face. -/
example : Nonempty (Witness cuts first last false 5 8 5 4 6) :=
  ⟨sample.get witnessFound⟩

/-- A distinct collinear original triangle in the broader line-sequence input domain. -/
private def collapsedTriangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩

/-- The two original vertical cuts of that collapsed triangle. -/
private def collapsedCuts := LineSequence.build [(⟨1, -1⟩, ⟨1, 1⟩), (⟨1 / 2, -1⟩, ⟨1 / 2, 1⟩)]
  [collapsedTriangle]

/-- The collapsed example's first target endpoint. -/
private def collapsedFirst : Canonical := ⟨0, -1⟩

/-- The collapsed example's second target endpoint. -/
private def collapsedLast : Canonical := ⟨3 / 2, 1⟩

/-- The collapsed example's actual finite search and indexed partner comparison. -/
private def collapsedSample := witnessAttempt collapsedCuts collapsedFirst collapsedLast true 4 1 0 2 4

/-- The collapsed original has zero oriented area. -/
example : Purelib.Geometry.Triangles.AffineCut.level
    collapsedTriangle.first collapsedTriangle.second collapsedTriangle.third = 0 := by
  decide +kernel

/-- The collapsed example also retains the actual no-match and unequal partner faces. -/
private theorem collapsedWitnessFound : collapsedSample.isSome = true := by decide +kernel

/-- The complete retained witness is available without reconstructing its selected record. -/
example : Nonempty (Witness collapsedCuts collapsedFirst collapsedLast true 4 1 0 2 4) :=
  ⟨collapsedSample.get collapsedWitnessFound⟩

end TestPurelib.Geometry.TriangleRecoveryPartner
