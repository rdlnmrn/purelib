module

import Purelib.Geometry.Triangles.BoxRefinement.FlipIncidence

/-! Ordinary-import clients of the retained directed flip occurrences. -/

namespace TestPurelib.Geometry.TriangleFlipIncidence

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A located pair's actual flip and its occurrence certificate share the output list. -/
example {faces : List CoordinateTriangle} {first last : Canonical} (pair : EdgePair first last faces)
    {original : CoordinateTriangle} (previous : Refinement original faces)
    (crossing : DiagonalCrossing first pair.left.opposite last pair.right.opposite) :
    Refinement original pair.flippedFaces ×
      PLift (List.Perm (faceEdges faces ++ [(pair.left.opposite, pair.right.opposite),
        (pair.right.opposite, pair.left.opposite)])
        (faceEdges pair.flippedFaces ++ [(last, first), (first, last)])) :=
  ⟨pair.flip previous crossing, ⟨pair.flip_edges⟩⟩

/-- A search result replays that very located pair and preserves its directed occurrences. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    match locateEdgePair first last faces with
    | .absent _ => True
    | .found pair => ∀ crossing : DiagonalCrossing first pair.left.opposite last pair.right.opposite,
        ∃ result : Refinement original pair.flippedFaces, result = pair.flip previous crossing ∧
          List.Perm (faceEdges faces ++ [(pair.left.opposite, pair.right.opposite),
              (pair.right.opposite, pair.left.opposite)])
            (faceEdges pair.flippedFaces ++ [(last, first), (first, last)]) := by
  cases locateEdgePair first last faces with
  | absent _ => exact True.intro
  | found pair =>
    intro crossing
    exact ⟨pair.flip previous crossing, rfl, pair.flip_edges⟩

/-- A symmetric supplied classifier has the exact finite diagonal balance. -/
example {faces : List CoordinateTriangle} {first last : Canonical} (pair : EdgePair first last faces)
    (weight : Canonical → Canonical → Nat) (symmetric : ∀ a b, weight a b = weight b a) :
    edgeWeight weight (faceEdges faces) +
        (weight pair.left.opposite pair.right.opposite + weight pair.left.opposite pair.right.opposite) =
      edgeWeight weight (faceEdges pair.flippedFaces) + (weight first last + weight first last) :=
  pair.flip_edgeWeight weight symmetric

/-- A ready progress check carries the same occurrence balance through its actual refinement. -/
example {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    (checked : candidate.ProgressCheck prepared) (ready : checked.Ready)
    {original : CoordinateTriangle} (previous : Refinement original faces) :=
  checked.refineWithEdges ready previous

private def zero : Canonical := ⟨0, 0⟩
private def repeated : CoordinateTriangle := ⟨zero, zero, zero⟩
private def occurrences : List CoordinateTriangle := [repeated, repeated, repeated, repeated, repeated]

private def repeatedPair : EdgePair zero zero occurrences :=
  ⟨⟨[repeated], repeated, [repeated, repeated, repeated], rfl, zero, .inl rfl⟩,
    ⟨[repeated], repeated, [repeated], rfl, zero, .inl rfl⟩⟩

/-- Searching repeated degenerate faces still returns a pair with the complete occurrence permutation. -/
example : match locateEdgePair zero zero occurrences with
  | .absent _ => False
  | .found pair => List.Perm (faceEdges occurrences ++
      [(pair.left.opposite, pair.right.opposite), (pair.right.opposite, pair.left.opposite)])
      (faceEdges pair.flippedFaces ++ [(zero, zero), (zero, zero)]) := by
  cases locateEdgePair zero zero occurrences with
  | absent reject => exact (reject repeatedPair.ordered).elim
  | found pair => exact pair.flip_edges

end TestPurelib.Geometry.TriangleFlipIncidence
