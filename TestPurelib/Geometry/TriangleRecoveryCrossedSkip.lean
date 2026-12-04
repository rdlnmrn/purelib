module

import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordered recovery decisions on original rational triangle occurrences. -/

namespace TestPurelib.Geometry.TriangleRecoveryCrossedSkip

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Two pairs of triangles with different replacement diagonals. -/
private def faces : List CoordinateTriangle :=
  [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩,
   ⟨⟨0, 4 / 5⟩, ⟨0, 0⟩, ⟨4 / 5, 0⟩⟩, ⟨⟨0, 4 / 5⟩, ⟨4 / 5, 0⟩, ⟨4 / 5, 8 / 5⟩⟩]

/-- Tag a retained complete decision. -/
private def tag {faces : List CoordinateTriangle} {first last : Canonical}
    (attempt : RecoveryAttempt (faces := faces) (first := first) (last := last)) : Nat :=
  match attempt.complete with
  | .initialIncomplete _ => 0
  | .recovered _ _ => 1
  | .crossed _ _ _ => 2
  | .clear _ _ => 3

/-- Read original face positions from an occurrence pair. -/
private def positions {faces : List CoordinateTriangle} {first last : Canonical}
    (candidate : RecoveryCandidate faces first last) : Nat × Nat :=
  (candidate.pair.left.before.length, candidate.pair.rightFaceIndex.val)

/-- Read the attempted bank, selected decision and unvisited original suffix. -/
private def read (faces : List CoordinateTriangle) :
    List (Nat × (Nat × Nat)) × Option (Nat × (Nat × Nat)) × List (Nat × Nat) :=
  match selectRecovery (recoveryCandidates faces ⟨1 / 4, 1 / 4⟩ ⟨3 / 4, 3 / 4⟩) with
  | .found selection =>
    (selection.before.map (fun attempt => (tag attempt, positions attempt.candidate)),
      some (tag selection.selected, positions selection.selected.candidate), selection.after.map positions)
  | .exhausted attempts _ _ =>
    (attempts.map (fun attempt => (tag attempt, positions attempt.candidate)), none, [])

/-- The stored computations remain tied to the same candidate and retained results. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (attempt : RecoveryAttempt (faces := faces) (first := first) (last := last)) :
    attempt.candidate.prepared = attempt.candidate.pair.prepareRecovery first last ∧
      attempt.prepared = attempt.candidate.prepareProgress ∧
      attempt.prepared.result = attempt.prepared.attempt.intersection ∧
      attempt.prepared.decision = attempt.prepared.attempt.strictDecision attempt.prepared.result ∧
      attempt.checked = attempt.prepared.check ∧ attempt.complete = attempt.checked.complete :=
  ⟨attempt.candidate.prepared_eq, attempt.prepared_eq, attempt.prepared.result_eq,
    attempt.prepared.decision_eq, attempt.checked_eq, attempt.complete_eq⟩

/-- Classify a retained bounded-intersection result. -/
private def intersectionTag {a b c d : Canonical} {attempt : DiagonalCrossing.Attempt a b c d}
    (result : DiagonalCrossing.Intersection attempt) : Nat :=
  match result with
  | .computed _ => 0
  | .disjoint _ => 1
  | .endpoint _ _ _ _ => 2
  | .unresolved _ _ _ _ _ _ _ => 3

/-- Read the original target, local-flip and replacement results from the retained caches. -/
private def cacheTags {faces : List CoordinateTriangle} {first last : Canonical}
    (attempt : RecoveryAttempt (faces := faces) (first := first) (last := last)) : Nat × Nat × Nat :=
  (intersectionTag attempt.candidate.prepared.targetResult,
    intersectionTag attempt.candidate.prepared.flip.result, intersectionTag attempt.prepared.result)

/-- Read the caches of the attempted prefix and selected candidate. -/
private def caches (faces : List CoordinateTriangle) : List (Nat × Nat × Nat) × Option (Nat × Nat × Nat) :=
  match selectRecovery (recoveryCandidates faces ⟨1 / 4, 1 / 4⟩ ⟨3 / 4, 3 / 4⟩) with
  | .found selection => (selection.before.map cacheTags, some (cacheTags selection.selected))
  | .exhausted attempts _ _ => (attempts.map cacheTags, none)

/- The repeated face occurrences create distinct crossed attempts and an unvisited suffix. -/
/-- info: ([(2, 0, 1), (2, 0, 5), (2, 1, 4)], some (3, 2, 3), [(2, 7), (3, 6), (4, 5), (6, 7)]) -/
#guard_msgs in
#eval read (faces ++ faces)

/- The old-edge and flip caches are computed crossings; the crossed replacement
results retain endpoint cases, while the selected replacement is disjoint. -/
/-- info: ([(0, 0, 2), (0, 0, 2), (0, 0, 2)], some (0, 0, 1)) -/
#guard_msgs in
#eval caches (faces ++ faces)

end TestPurelib.Geometry.TriangleRecoveryCrossedSkip
