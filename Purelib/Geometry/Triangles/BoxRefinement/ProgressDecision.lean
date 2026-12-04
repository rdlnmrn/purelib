module

public import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
public import Purelib.Geometry.Triangles.BoxRefinement.FlipIncidence
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Complete replacement-diagonal decision

The original progress check and its preparation remain indices of the complete
check. Parallel cases are resolved on the preparation's retained intersection;
the original check itself is not changed or declared ready.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

set_option genInjectivity false in
/-- A complete replacement decision retaining the original progress check.

An incomplete initial flip remains incomplete. Otherwise the replacement is
either the target, strictly crossing, or proved to have no strict crossing.
The ready evidence belongs to the original candidate's flip check.
-/
inductive RecoveryCandidate.ProgressCheck.Complete
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    (checked : candidate.ProgressCheck prepared) where
  /-- The original candidate's flip check was not ready. -/
  | initialIncomplete (reject : ¬ candidate.checked.Ready)
  /-- The replacement equals the target in one of its orientations. -/
  | recovered (ready : candidate.checked.Ready)
      (same : (candidate.pair.left.opposite = targetFirst ∧ candidate.pair.right.opposite = targetLast) ∨
        (candidate.pair.left.opposite = targetLast ∧ candidate.pair.right.opposite = targetFirst))
  /-- The original replacement has a strict crossing with the target. -/
  | crossed (ready : candidate.checked.Ready)
      (crossing : DiagonalCrossing targetFirst candidate.pair.left.opposite targetLast candidate.pair.right.opposite)
      (strict : crossing.Strict)
  /-- The original replacement has no strict crossing with the target. -/
  | clear (ready : candidate.checked.Ready)
      (reject : ∀ crossing : DiagonalCrossing targetFirst candidate.pair.left.opposite
        targetLast candidate.pair.right.opposite, ¬ crossing.Strict)

constructive_injectivity RecoveryCandidate.ProgressCheck.Complete

/-- Complete a retained progress check using its original preparation and intersection.

Only an unresolved old check invokes the complete strict classifier. Its result
is a new decision; no equality with the original strict decision is asserted.
-/
@[expose] def RecoveryCandidate.ProgressCheck.complete
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    (checked : candidate.ProgressCheck prepared) : checked.Complete := by
  cases checked with
  | initialIncomplete reject => exact .initialIncomplete reject
  | recovered ready same => exact .recovered ready same
  | crossed ready crossing strict => exact .crossed ready crossing strict
  | clear ready reject => exact .clear ready reject
  | unresolved ready _ =>
    match prepared.attempt.strictComplete prepared.result with
    | ⟨.crossing crossing strict, _⟩ => exact .crossed ready crossing strict
    | ⟨.excluded reject, _⟩ => exact .clear ready reject
    | ⟨.unresolved _, impossible⟩ => exact impossible.elim

/-- Complete the original computed progress check on this very preparation. -/
@[expose] def RecoveryCandidate.ProgressPreparation.complete
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} (prepared : candidate.ProgressPreparation) :
    prepared.check.Complete :=
  prepared.check.complete

/-- A complete decision permits the retained flip after recovery or exclusion. -/
@[expose] def RecoveryCandidate.ProgressCheck.Complete.Ready
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    {checked : candidate.ProgressCheck prepared} : checked.Complete → Prop
  | .recovered _ _ => True
  | .clear _ _ => True
  | _ => False

/-- Decide whether a complete check permits its retained local flip. -/
@[expose] def RecoveryCandidate.ProgressCheck.Complete.readyDecision
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    {checked : candidate.ProgressCheck prepared} (complete : checked.Complete) : Decidable complete.Ready := by
  cases complete <;> dsimp only [Ready] <;> infer_instance

/-- Replay the original candidate's ready flip on the literal flipped faces.

The previous refinement and original flip check are consumed directly; a new
exclusion does not imply that the old progress check was ready.
-/
def RecoveryCandidate.ProgressCheck.Complete.refine
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    {checked : candidate.ProgressCheck prepared} (complete : checked.Complete) (ready : complete.Ready)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original candidate.pair.flippedFaces :=
  match complete with
  | .recovered oldReady _ => candidate.checked.refine oldReady previous
  | .clear oldReady _ => candidate.checked.refine oldReady previous
  | .initialIncomplete _ => ready.elim
  | .crossed _ _ _ => ready.elim

end Purelib.Geometry.Triangles.BoxRefinement
