module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySequence
public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Flip
-- Reduce the original readiness predicate to extract the retained flip crossing.
-- Follow the terminal and final refinement of the actual retained runs.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration

/-! # Strict interior uniqueness through recovery

The selected pair retains its ordered original occurrences and bounded flip
crossing. Uniqueness follows those actual flips through every retained run,
including inconclusive terminal outcomes.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A bounded flip preserves uniqueness on the selected ordered pair. -/
private theorem EdgePair.flipped_strictInteriorUnique {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} {first last : Canonical} (pair : EdgePair first last faces)
    (crossing : DiagonalCrossing first pair.left.opposite last pair.right.opposite)
    (previous : Refinement original faces) (unique : previous.StrictInteriorUnique)
    (next : Refinement original pair.flippedFaces) : next.StrictInteriorUnique := by
  have split : faces = pair.left.before ++ pair.left.face ::
      (pair.right.before ++ pair.right.face :: pair.right.after) :=
    pair.left.split_eq.trans (congrArg (fun tail => pair.left.before ++ pair.left.face :: tail)
      pair.right.split_eq)
  have prior : Refinement original (pair.left.before ++ pair.left.face ::
      (pair.right.before ++ pair.right.face :: pair.right.after)) := split ▸ previous
  have priorUnique : prior.StrictInteriorUnique := by
    dsimp only [Refinement.StrictInteriorUnique] at unique ⊢
    rw [← split]
    exact unique
  exact Refinement.flip_strictInteriorUnique pair.left.before pair.right.before pair.right.after
    first pair.left.opposite last pair.right.opposite pair.left.face pair.right.face
    ⟨first, pair.left.opposite, pair.right.opposite⟩ ⟨pair.left.opposite, last, pair.right.opposite⟩
    pair.left.cycle.rotate pair.right.cycle (.inl rfl) (.inl rfl) crossing prior priorUnique

/-- A ready check supplies the actual bounded crossing for its pair. -/
theorem EdgePair.RecoveryCheck.flipped_strictInteriorUnique {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} {first last targetFirst targetLast : Canonical}
    {pair : EdgePair first last faces} {prepared : pair.RecoveryPreparation targetFirst targetLast}
    (checked : pair.RecoveryCheck prepared) (ready : checked.Ready)
    (previous : Refinement original faces) (unique : previous.StrictInteriorUnique)
    (next : Refinement original pair.flippedFaces) : next.StrictInteriorUnique := by
  cases checked with
  | ready _ _ accepted =>
    exact pair.flipped_strictInteriorUnique (prepared.flip.result.value accepted) previous unique next
  | targetIncomplete _ => exact False.elim ready
  | targetBoundary _ _ => exact False.elim ready
  | flipIncomplete _ _ _ => exact False.elim ready

/-- The exact terminal refinement of a retained iteration preserves strict interior uniqueness.

Each selected clear or recovered decision uses its original pair and cached
bounded crossing. Zero and exhausted outcomes retain their starting refinement.
-/
theorem RecoveryIteration.terminal_strictInteriorUnique {original : CoordinateTriangle}
    {first last : Canonical} {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (unique : previous.StrictInteriorUnique) :
    run.terminal.refinement.StrictInteriorUnique := by
  induction run with
  | zero previous count => exact unique
  | exhausted previous attempts originals unready => exact unique
  | recovered previous selection oldReady same decision =>
    exact selection.selected.candidate.checked.flipped_strictInteriorUnique oldReady previous unique _
  | clear previous selection oldReady reject decision next ih =>
    exact ih (selection.selected.candidate.checked.flipped_strictInteriorUnique oldReady previous unique _)

/-- The exact final refinement of an ordered recovery sequence preserves uniqueness.

The proof follows the retained terminal equality at each stage, including the
first inconclusive run, and passes its original ordered faces to the tail.
-/
theorem RecoverySequence.refinement_strictInteriorUnique {original : CoordinateTriangle}
    {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} (work : RecoverySequence original targets faces previous)
    (unique : previous.StrictInteriorUnique) : work.refinement.StrictInteriorUnique := by
  induction work with
  | nil previous => exact unique
  | stopped run terminal same inconclusive =>
    cases same
    exact run.terminal_strictInteriorUnique unique
  | cons run terminal same recovered tail ih =>
    apply ih
    cases same
    exact run.terminal_strictInteriorUnique unique

end Purelib.Geometry.Triangles.BoxRefinement
