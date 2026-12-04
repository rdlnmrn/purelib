module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected.Terminal
-- Reduce the inserted seam to its original two indexed sides.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration

/-! # Protected seam produced by a recovered bank run

The seed is the inserted seam of the actual recovered flip. Its first slot
may have either orientation of the requested target.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The matched pair retains the original candidate's ordered opposite vertices. -/
theorem RecoveryBankMatch.pair_opposites {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length)
    (seam : CyclicIndexedSeam faces) (direction : Bool) (matched : RecoveryBankMatch index seam direction) :
    (RecoveryBankMatch.pair index seam direction matched).pair.left.opposite =
        (recoveryCandidateAt index).pair.left.opposite ∧
      (RecoveryBankMatch.pair index seam direction matched).pair.right.opposite =
        (recoveryCandidateAt index).pair.right.opposite := by
  cases direction <;> exact ⟨rfl, rfl⟩

/-- The run reaches its recovered constructor after its retained clear steps. -/
@[expose] def RecoveryBankIteration.IsRecovered
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    RecoveryBankIteration retained first last fuel faces previous bank → Prop
  | _, _, _, _, .zero _ => False
  | _, _, _, _, .limit _ => False
  | _, _, _, _, .exhausted .. => False
  | _, _, _, _, .recovered .. => True
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next => next.IsRecovered

/-- The inserted seam at the recovered flip, with its actual orientation and bank. -/
@[expose] def RecoveryBankIteration.RecoveredSeed
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) → Type
  | _, _, _, _, .zero _ => Empty
  | _, _, _, _, .limit _ => Empty
  | _, _, _, _, .exhausted .. => Empty
  | _, _, _, _, .recovered _ _ selection _ _ _ flipped _ =>
    {seed : CyclicIndexedSeam.Protected flipped.bank first last //
      seed.val = selection.pair.insertedCyclicSeam ∧
      sourceCoordinates _ seed.val.second.val = (last, first)} ⊕
    {seed : CyclicIndexedSeam.Protected flipped.bank last first //
      seed.val = selection.pair.insertedCyclicSeam ∧
      sourceCoordinates _ seed.val.second.val = (first, last)}
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next => next.RecoveredSeed

/-- Construct the original inserted seam when the retained run actually recovers.

The two cases retain the seam's first slot in its actual orientation; the
other inserted slot is the opposite directed occurrence. Clear steps follow
their retained continuation, while all inconclusive stops are excluded.
-/
@[expose] def RecoveryBankIteration.recoveredSeed
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    run.IsRecovered → run.RecoveredSeed
  | _, _, _, _, .zero _, impossible => False.elim impossible
  | _, _, _, _, .limit _, impossible => False.elim impossible
  | _, _, _, _, .exhausted .., impossible => False.elim impossible
  | _, _, _, bank, .recovered _ _ selection _ same _ flipped flip_eq, _ => by
    have endpoints : (selection.pair.pair.left.opposite = first ∧
        selection.pair.pair.right.opposite = last) ∨
        (selection.pair.pair.left.opposite = last ∧
        selection.pair.pair.right.opposite = first) := by
      have pair := RecoveryBankMatch.pair_opposites selection.index _ selection.hit.2 selection.matched
      change selection.pair.pair.left.opposite = _ ∧ selection.pair.pair.right.opposite = _ at pair
      rw [pair.1, pair.2, ← selection.visit.candidate_eq]
      exact same
    have member : selection.pair.insertedCyclicSeam ∈ flipped.bank.seams := by
      rw [flip_eq]
      exact bank.flip_inserted_mem selection.pair
    have forward := selection.pair.insertedForward_coordinates
    have backward := selection.pair.insertedReverse_coordinates
    if oriented : selection.pair.pair.left.opposite = first ∧
        selection.pair.pair.right.opposite = last then
      apply Sum.inl
      refine ⟨⟨selection.pair.insertedCyclicSeam, member, ?_⟩, rfl, ?_⟩
      · change sourceCoordinates _ selection.pair.insertedForward.val = (first, last)
        rw [oriented.1, oriented.2] at forward
        exact forward
      · change sourceCoordinates _ selection.pair.insertedReverse.val = (last, first)
        rw [oriented.1, oriented.2] at backward
        exact backward
    else
      have reverse := endpoints.resolve_left oriented
      apply Sum.inr
      refine ⟨⟨selection.pair.insertedCyclicSeam, member, ?_⟩, rfl, ?_⟩
      · change sourceCoordinates _ selection.pair.insertedForward.val = (last, first)
        rw [reverse.1, reverse.2] at forward
        exact forward
      · change sourceCoordinates _ selection.pair.insertedReverse.val = (first, last)
        rw [reverse.1, reverse.2] at backward
        exact backward
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next, success =>
    next.recoveredSeed success

/-- Read the protected entry at the exact terminal bank of its recovered run.

The enclosing `RecoveredSeed` retains the selected inserted seam identity and
both ordered slot readings; this projection supplies the seed for a later run.
-/
@[expose] def RecoveryBankIteration.RecoveredSeed.protected
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    run.RecoveredSeed → CyclicIndexedSeam.Protected run.terminal.bank first last ⊕
      CyclicIndexedSeam.Protected run.terminal.bank last first
  | _, _, _, _, .zero _, seed => nomatch seed
  | _, _, _, _, .limit _, seed => nomatch seed
  | _, _, _, _, .exhausted .., seed => nomatch seed
  | _, _, _, _, .recovered .., seed => seed.map Subtype.val Subtype.val
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next, seed => seed.protected next

end Purelib.Geometry.Triangles.BoxRefinement
