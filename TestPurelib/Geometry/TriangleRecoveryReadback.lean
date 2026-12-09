module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryReadback
meta import Purelib.Geometry.Triangles.BoxRefinement
meta import Purelib.Geometry.Triangles.BoxRefinement.FlipIncidence
meta import Purelib.Data.Rat.Fraction.Arithmetic

/-! Ordinary-import clients of recovered directed edge occurrences. -/

namespace TestPurelib.Geometry.TriangleRecoveryReadback

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A progress check's recovered occurrences and its replay share the same retained candidate. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    {candidate : RecoveryCandidate faces first last} {prepared : candidate.ProgressPreparation}
    (checked : candidate.ProgressCheck prepared) (ready : checked.Ready)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    ((fun check : candidate.ProgressCheck prepared =>
      match check with
      | .recovered _ _ => (first, last) ∈ faceEdges candidate.pair.flippedFaces ∧
          (last, first) ∈ faceEdges candidate.pair.flippedFaces
      | _ => True) checked) ∧
      (checked.refineWithEdges ready previous).1 = checked.refine ready previous :=
  ⟨checked.recovered_readback, checked.refineWithEdges_refinement ready previous⟩

/-- Lower-left box corner. -/
private def v0 : Canonical := ⟨0, 0⟩
/-- Lower-right box corner. -/
private def v1 : Canonical := ⟨1, 0⟩
/-- Upper-right box corner. -/
private def v2 : Canonical := ⟨1, 1⟩
/-- Upper-left box corner. -/
private def v3 : Canonical := ⟨0, 1⟩
/-- Second vertex of the original triangle. -/
private def v4 : Canonical := ⟨2, 0⟩
/-- Third vertex of the original triangle. -/
private def v5 : Canonical := ⟨0, 2⟩
/-- The oriented triangle with these coordinates. -/
private def face (a b c : Canonical) : CoordinateTriangle := ⟨a, b, c⟩

/-- Insert the original corner on its closing side. -/
private def step0 : Refinement (face v0 v4 v5) [face v5 v0 v4, face v0 v0 v4] :=
  .insert [] [] (face v0 v4 v5) v0 (.thirdFirst 1 (by decide) (by decide) (by decide)) .original
/-- Insert the lower-right box corner. -/
private def step1 : Refinement (face v0 v4 v5)
    [face v0 v1 v5, face v1 v4 v5, face v0 v0 v4] :=
  .insert [] [face v0 v0 v4] (face v5 v0 v4) v1
    (.secondThird (1 / 2) (by decide) (by decide) (by decide)) step0
/-- Insert the upper-right box corner. -/
private def step2 : Refinement (face v0 v4 v5)
    [face v0 v1 v5, face v4 v2 v1, face v2 v5 v1, face v0 v0 v4] :=
  .insert [face v0 v1 v5] [face v0 v0 v4] (face v1 v4 v5) v2
    (.secondThird (1 / 2) (by decide) (by decide) (by decide)) step1
/-- Insert the upper-left box corner. -/
private def step3 : Refinement (face v0 v4 v5)
    [face v5 v3 v1, face v3 v0 v1, face v4 v2 v1, face v2 v5 v1, face v0 v0 v4] :=
  .insert [] [face v4 v2 v1, face v2 v5 v1, face v0 v0 v4] (face v0 v1 v5) v3
    (.thirdFirst (1 / 2) (by decide) (by decide) (by decide)) step2
/-- The first pair of diagonals crosses at the box top midpoint. -/
private def crossing : DiagonalCrossing v5 v3 v1 v2 :=
  ⟨⟨1 / 2, 1⟩, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩
/-- Flip the first diagonal while retaining intervening faces. -/
private def step4 : Refinement (face v0 v4 v5)
    [face v3 v2 v5, face v3 v0 v1, face v4 v2 v1, face v3 v1 v2, face v0 v0 v4] :=
  .flip [] [face v3 v0 v1, face v4 v2 v1] [face v0 v0 v4]
    (face v5 v3 v1) (face v2 v5 v1) (face v3 v2 v5) (face v3 v1 v2)
    ⟨v5, v3, v1, v2, .inl rfl, .inr (.inr rfl), .inr (.inl rfl), .inl rfl, crossing⟩ step3

/-- Search the actual face list and replay the recovered branch with both directed occurrences. -/
private def recoveredBox : Bool :=
  let faces := [face v3 v2 v5, face v3 v0 v1, face v4 v2 v1, face v3 v1 v2, face v0 v0 v4]
  match locateRecovery (recoveryCandidates faces v0 v2) with
  | .exhausted _ => false
  | .found location =>
    let progress := location.selected.prepareProgress
    let checked := progress.check
    match checked with
    | .recovered ready same =>
      let recovered : location.selected.ProgressCheck progress := .recovered ready same
      letI := recovered.readyDecision
      if valid : recovered.Ready then
        let replay := recovered.refineWithEdges valid step4
        have _both := RecoveryCandidate.ProgressCheck.recovered_mem ready same
        replay.1 |> fun _ =>
          (faceEdges location.selected.pair.flippedFaces).any (fun e => e == (v0, v2)) &&
          (faceEdges location.selected.pair.flippedFaces).any (fun e => e == (v2, v0))
      else false
    | _ => false

/-- info: true -/
#guard_msgs in
#eval recoveredBox

end TestPurelib.Geometry.TriangleRecoveryReadback
