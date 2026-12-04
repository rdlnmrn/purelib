module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryDecrease
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryReadback
-- Reduce the complete decision readiness predicate in its impossible branches.
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Iterated original-coordinate recovery attempts

A clear selected flip decreases the original directed crossing count. A zero
count and an exhausted finite candidate search are distinct outcomes and do
not assert that the target is an edge of the refinement.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

set_option genInjectivity false in
/-- The retained steps and terminal outcome of an ordered recovery search.

Each step retains the selection, including its attempted prefix and unvisited
suffix, and the exact refinement passed to the next step. Recovery records the
actual target occurrences; the other terminal cases assert no recovery.
-/
inductive RecoveryIteration (original : CoordinateTriangle) (first last : Canonical) :
    (faces : List CoordinateTriangle) → Refinement original faces → Type where
  /-- The current original directed crossing count is zero. -/
  | zero {faces} (previous : Refinement original faces)
      (count : strictCrossingCount first last faces = 0) :
      RecoveryIteration original first last faces previous
  /-- Every candidate occurrence was attempted without a ready decision. -/
  | exhausted {faces} (previous : Refinement original faces)
      (attempts : List (RecoveryAttempt (faces := faces) (first := first) (last := last)))
      (originals : attempts.map RecoveryAttempt.candidate = recoveryCandidates faces first last)
      (unready : ∀ attempt ∈ attempts, ¬ attempt.complete.Ready) :
      RecoveryIteration original first last faces previous
  /-- A selected replacement is the target in both directed orientations. -/
  | recovered {faces} (previous : Refinement original faces)
      (selection : RecoverySelection (recoveryCandidates faces first last))
      (oldReady : selection.selected.candidate.checked.Ready)
      (same : (selection.selected.candidate.pair.left.opposite = first ∧
          selection.selected.candidate.pair.right.opposite = last) ∨
        (selection.selected.candidate.pair.left.opposite = last ∧
          selection.selected.candidate.pair.right.opposite = first))
      (decision : selection.selected.complete = .recovered oldReady same) :
      RecoveryIteration original first last faces previous
  /-- Continue with the exact refinement produced by the selected clear decision. -/
  | clear {faces} (previous : Refinement original faces)
      (selection : RecoverySelection (recoveryCandidates faces first last))
      (oldReady : selection.selected.candidate.checked.Ready)
      (reject : ∀ crossing : DiagonalCrossing first selection.selected.candidate.pair.left.opposite
        last selection.selected.candidate.pair.right.opposite, ¬ crossing.Strict)
      (decision : selection.selected.complete = .clear oldReady reject)
      (next : RecoveryIteration original first last selection.selected.candidate.pair.flippedFaces
        (selection.selected.complete.refine selection.ready previous)) :
      RecoveryIteration original first last faces previous

constructive_injectivity RecoveryIteration

set_option genInjectivity false in
/-- The terminal refinement and evidence produced by a recovery iteration.

Zero and exhausted searches retain their original evidence without asserting
recovery. A recovered result retains the flipped faces and refinement together
with both directed occurrences of the requested edge.
-/
inductive RecoveryIteration.Terminal (original : CoordinateTriangle) (first last : Canonical) where
  /-- The terminal crossing count is zero. -/
  | zero (faces : List CoordinateTriangle) (previous : Refinement original faces)
      (count : strictCrossingCount first last faces = 0)
  /-- The terminal candidate bank was exhausted. -/
  | exhausted (faces : List CoordinateTriangle) (previous : Refinement original faces)
      (attempts : List (RecoveryAttempt (faces := faces) (first := first) (last := last)))
      (originals : attempts.map RecoveryAttempt.candidate = recoveryCandidates faces first last)
      (unready : ∀ attempt ∈ attempts, ¬ attempt.complete.Ready)
  /-- Both orientations occur in the terminal flipped faces. -/
  | recovered (faces : List CoordinateTriangle) (refinement : Refinement original faces)
      (forward : (first, last) ∈ faceEdges faces) (reverse : (last, first) ∈ faceEdges faces)

constructive_injectivity RecoveryIteration.Terminal

/-- Read the terminal result from the retained iteration without selecting again.

Clear steps follow their retained continuation. Recovery uses that step's own
selected flip and refinement, while inconclusive terminals preserve their data.
-/
@[expose] def RecoveryIteration.terminal {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) : Terminal original first last :=
  match run with
  | .zero previous count => .zero _ previous count
  | .exhausted previous attempts originals unready =>
    .exhausted _ previous attempts originals unready
  | .recovered previous selection oldReady same _ =>
    let both := RecoveryCandidate.ProgressCheck.recovered_mem oldReady same
    .recovered _ (selection.selected.complete.refine selection.ready previous) both.1 both.2
  | .clear _ _ _ _ _ next => next.terminal

/-- Iterate selected clear flips, terminating on the original directed crossing count.

Each candidate bank and selection is computed once per face list. No existence
of a ready candidate or a recovered edge is assumed, including for endpoints or
collapsed segments.
-/
def iterateRecovery (original : CoordinateTriangle) (first last : Canonical)
    (faces : List CoordinateTriangle) (previous : Refinement original faces) :
    RecoveryIteration original first last faces previous := by
  if count : strictCrossingCount first last faces = 0 then
    exact .zero previous count
  else
    match selectRecovery (recoveryCandidates faces first last) with
    | .exhausted attempts originals unready => exact .exhausted previous attempts originals unready
    | .found selection =>
      match decision : selection.selected.complete with
      | .initialIncomplete _ =>
        have impossible := selection.ready
        rw [decision] at impossible
        change False at impossible
        exact impossible.elim
      | .crossed _ _ _ =>
        have impossible := selection.ready
        rw [decision] at impossible
        change False at impossible
        exact impossible.elim
      | .recovered oldReady same => exact .recovered previous selection oldReady same decision
      | .clear oldReady reject =>
        exact .clear previous selection oldReady reject decision
          (iterateRecovery original first last selection.selected.candidate.pair.flippedFaces
            (selection.selected.complete.refine selection.ready previous))
termination_by strictCrossingCount first last faces
decreasing_by
  exact selection.selected.complete.clear_strictCrossingCount_decreases oldReady reject decision

end Purelib.Geometry.Triangles.BoxRefinement
