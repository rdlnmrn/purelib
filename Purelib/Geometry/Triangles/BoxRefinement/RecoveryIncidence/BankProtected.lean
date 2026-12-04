module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankIteration
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.ProtectedSeam
-- Reduce the protected bank equality transport to identify its original slots.

/-! # Protected seams through bank-aware recovery

The path follows the retained scan and each actual cached bank flip. Its seed is
an indexed seam with a genuine noncrossing certificate for the requested line.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The pair selected by the retained scan crosses the requested segment strictly. -/
theorem RecoveryBankScan.Selection.pair_strictCrossing
    {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan seams indices} (selection : scan.Selection) :
    StrictEdgeCrossing first last selection.pair.first selection.pair.last := by
  have ready : (recoveryCandidateAt selection.index).attempt.complete.Ready := by
    rw [← selection.visit.original]
    exact selection.ready
  have crossing := recoveryCandidateSide_strictCrossing selection.index ready
  have coordinates := (recoveryCandidateSide_spec selection.index).2.2
  rw [coordinates] at crossing
  obtain ⟨value, strict⟩ := crossing
  cases selection with
  | mk index visit ready hit matched selected =>
    cases hit with
    | mk position direction =>
      cases direction <;> exact ⟨value.reverseSecond, value.reverseSecond_strict strict⟩

/-- Carry a seed through the exact retained bank flip of a selected occurrence. -/
@[expose] def RecoveryBankScan.Selection.protectFlip
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last a b : Canonical}
    {bank : retained.CurrentBank faces}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan bank.seams indices} (selection : scan.Selection)
    (flipped : bank.FlipData selection.pair) (flip_eq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b) :
    CyclicIndexedSeam.Protected flipped.bank a b :=
  (seed.flip selection.pair clear selection.pair_strictCrossing).castBank
    (congrArg (fun data => data.bank) flip_eq).symm

/-- The carried entry is the original protected flip, including both ordered slots. -/
theorem RecoveryBankScan.Selection.protectFlip_slots
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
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
          selection.pair.flipSide seed.val.second secondSide := by
  cases flip_eq
  exact seed.flip_slots selection.pair clear selection.pair_strictCrossing

/-- Protected entries following the original bounded bank iteration.

Stops retain the current seed. Each flip retains its exact transported entry;
the clear branch continues from that entry in the original continuation.
-/
@[expose] def RecoveryBankIteration.Protected
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) :
    {fuel : Nat} → {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    CyclicIndexedSeam.Protected bank a b → Type
  | _, _, _, _, .zero _, seed | _, _, _, _, .limit _, seed |
    _, _, _, _, .exhausted .., seed => {result // result = seed}
  | _, _, _, _, .recovered _ _ selection _ _ _ flipped flip_eq, seed =>
    {result // result = selection.protectFlip flipped flip_eq seed clear}
  | _, _, _, _, .clear _ _ selection _ _ _ _ flipped flip_eq next, seed =>
    Σ result : {result // result = selection.protectFlip flipped flip_eq seed clear},
      Protected clear next result.val

/-- Construct the protected path without rerunning the scan or rebuilding a bank. -/
@[expose] def RecoveryBankIteration.protect
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) :
    {fuel : Nat} → {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) → run.Protected clear seed
  | _, _, _, _, .zero _, seed | _, _, _, _, .limit _, seed |
    _, _, _, _, .exhausted .., seed => ⟨seed, rfl⟩
  | _, _, _, _, .recovered _ _ selection _ _ _ flipped flip_eq, seed =>
    ⟨selection.protectFlip flipped flip_eq seed clear, rfl⟩
  | _, _, _, _, .clear _ _ selection _ _ _ _ flipped flip_eq next, seed =>
    let result := selection.protectFlip flipped flip_eq seed clear
    ⟨⟨result, rfl⟩, protect clear next result⟩

end Purelib.Geometry.Triangles.BoxRefinement
