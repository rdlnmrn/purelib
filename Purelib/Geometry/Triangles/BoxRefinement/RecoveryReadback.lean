module

public import Purelib.Geometry.Triangles.BoxRefinement.FlipIncidence

/-! # Recovered diagonal occurrences -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

private theorem faceEdges_append (left right : List CoordinateTriangle) :
    faceEdges (left ++ right) = faceEdges left ++ faceEdges right := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
    change directedEdges head ++ faceEdges (tail ++ right) =
      (directedEdges head ++ faceEdges tail) ++ faceEdges right
    rw [ih, List.append_assoc]

/-- Read the directed edges in the actual output of a retained occurrence pair.

The prefixes and suffix are the original pair's lists, so the positions of both
new faces remain distinguishable even when coordinates or faces coincide.
-/
theorem EdgePair.flippedFaceEdges {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) :
    faceEdges pair.flippedFaces =
      faceEdges pair.left.before ++
        [(first, pair.left.opposite), (pair.left.opposite, pair.right.opposite),
          (pair.right.opposite, first)] ++ faceEdges pair.right.before ++
        [(pair.left.opposite, last), (last, pair.right.opposite),
          (pair.right.opposite, pair.left.opposite)] ++ faceEdges pair.right.after := by
  simp only [EdgePair.flippedFaces, faceEdges_append, faceEdges, directedEdges, List.append_assoc, -eq_self, -iff_self]
  rfl

/-- Each orientation of the replacement diagonal occurs in the actual flipped faces. -/
theorem EdgePair.replacement_mem {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) :
    (pair.left.opposite, pair.right.opposite) ∈ faceEdges pair.flippedFaces ∧
      (pair.right.opposite, pair.left.opposite) ∈ faceEdges pair.flippedFaces := by
  rw [pair.flippedFaceEdges]
  constructor
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- A recovered progress branch places both directed target occurrences in its flipped faces.

The branch's own endpoint identification supplies the equality, while the
pair retains the original occurrence positions and cached checks. The same
face list indexes `refineWithEdges` for every prior refinement.
-/
theorem RecoveryCandidate.ProgressCheck.recovered_mem
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast}
    (_ready : candidate.checked.Ready)
    (same : (candidate.pair.left.opposite = targetFirst ∧ candidate.pair.right.opposite = targetLast) ∨
      (candidate.pair.left.opposite = targetLast ∧ candidate.pair.right.opposite = targetFirst)) :
    (targetFirst, targetLast) ∈ faceEdges candidate.pair.flippedFaces ∧
      (targetLast, targetFirst) ∈ faceEdges candidate.pair.flippedFaces := by
  have both := candidate.pair.replacement_mem
  rcases same with ⟨left, right⟩ | ⟨left, right⟩
  · rw [left, right] at both
    exact both
  · rw [left, right] at both
    exact ⟨both.2, both.1⟩

/-- Read recovery from an actual progress check without assuming it succeeded. -/
theorem RecoveryCandidate.ProgressCheck.recovered_readback
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    (checked : candidate.ProgressCheck prepared) :
    match checked with
    | .recovered _ _ => (targetFirst, targetLast) ∈ faceEdges candidate.pair.flippedFaces ∧
        (targetLast, targetFirst) ∈ faceEdges candidate.pair.flippedFaces
    | _ => True := by
  cases checked with
  | recovered ready same => exact recovered_mem ready same
  | initialIncomplete _ | crossed _ _ _ | unresolved _ _ | clear _ _ => exact True.intro

end Purelib.Geometry.Triangles.BoxRefinement
