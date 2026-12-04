module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySequence
import Purelib.Data.List.Membership
-- Follow the terminal readback of the retained iteration.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration

/-! # Literal vertices of recovery runs

A selected flip uses only coordinates of its two original cyclic faces. Following
those flips through the retained run locates every terminal vertex in its input.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Every vertex of the actual flipped faces occurs in the original ordered faces.

The selected faces are located by their retained splits; their cyclic witnesses
supply the four coordinates of the replacement faces, including coincident ones.
-/
theorem EdgePair.flipped_vertex_origin {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (vertex : Canonical)
    (output : HasVertex pair.flippedFaces vertex) : HasVertex faces vertex := by
  have split : faces = pair.left.before ++ pair.left.face ::
      (pair.right.before ++ pair.right.face :: pair.right.after) :=
    pair.left.split_eq.trans (congrArg (fun tail => pair.left.before ++ pair.left.face :: tail)
      pair.right.split_eq)
  have leftMember : pair.left.face ∈ faces :=
    Eq.mpr (congrArg (fun xs => pair.left.face ∈ xs) split)
      (Membership.mem_append.mpr (.inr (List.Mem.head _)))
  have rightMember : pair.right.face ∈ faces :=
    Eq.mpr (congrArg (fun xs => pair.right.face ∈ xs) split)
      (Membership.mem_append.mpr (.inr (List.Mem.tail _
        (Membership.mem_append.mpr (.inr (List.Mem.head _))))))
  have atFirst : HasVertex faces first :=
    ⟨pair.left.face, leftMember, pair.left.cycle.vertex.mpr (.inr (.inl rfl))⟩
  have atLast : HasVertex faces last :=
    ⟨pair.left.face, leftMember, pair.left.cycle.vertex.mpr (.inl rfl)⟩
  have atLeft : HasVertex faces pair.left.opposite :=
    ⟨pair.left.face, leftMember, pair.left.cycle.vertex.mpr (.inr (.inr rfl))⟩
  have atRight : HasVertex faces pair.right.opposite :=
    ⟨pair.right.face, rightMember, pair.right.cycle.vertex.mpr (.inr (.inr rfl))⟩
  obtain ⟨face, member, atFace⟩ := output
  change face ∈ pair.left.before ++ ⟨first, pair.left.opposite, pair.right.opposite⟩ ::
    (pair.right.before ++ ⟨pair.left.opposite, last, pair.right.opposite⟩ :: pair.right.after) at member
  rcases Membership.mem_append.mp member with before | rest
  · exact ⟨face, split.symm ▸ Membership.mem_append.mpr (.inl before), atFace⟩
  · rcases Membership.mem_cons.mp rest with same | rest
    · subst face
      rcases atFace with firstEq | leftEq | rightEq
      · exact firstEq ▸ atFirst
      · exact leftEq ▸ atLeft
      · exact rightEq ▸ atRight
    · rcases Membership.mem_append.mp rest with between | rest
      · exact ⟨face, split.symm ▸ Membership.mem_append.mpr (.inr (List.Mem.tail _
          (Membership.mem_append.mpr (.inl between)))), atFace⟩
      · rcases Membership.mem_cons.mp rest with same | after
        · subst face
          rcases atFace with leftEq | lastEq | rightEq
          · exact leftEq ▸ atLeft
          · exact lastEq ▸ atLast
          · exact rightEq ▸ atRight
        · exact ⟨face, split.symm ▸ Membership.mem_append.mpr (.inr (List.Mem.tail _
            (Membership.mem_append.mpr (.inr (List.Mem.tail _ after))))), atFace⟩

/-- Every literal terminal vertex of a retained recovery run occurs in its input.

The result follows each actual selected flip and also covers zero and exhausted
terminals, without assuming that recovery succeeds.
-/
theorem RecoveryIteration.terminal_vertex_origin {original : CoordinateTriangle}
    {first last : Canonical} {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (vertex : Canonical)
    (output : HasVertex run.terminal.faces vertex) : HasVertex faces vertex := by
  induction run with
  | zero previous count => exact output
  | exhausted previous attempts originals unready => exact output
  | recovered previous selection oldReady same decision =>
    exact selection.selected.candidate.pair.flipped_vertex_origin vertex output
  | clear previous selection oldReady reject decision next ih =>
    exact selection.selected.candidate.pair.flipped_vertex_origin vertex (ih output)

/-- Every literal final vertex of an ordered recovery sequence occurs in its input.

Each successful stage passes its exact retained terminal faces to the tail; a
stopped stage uses the same law for its inconclusive terminal.
-/
theorem RecoverySequence.vertex_origin {original : CoordinateTriangle}
    {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} (work : RecoverySequence original targets faces previous)
    (vertex : Canonical) (output : HasVertex work.faces vertex) : HasVertex faces vertex := by
  induction work with
  | nil previous => exact output
  | stopped run terminal same inconclusive =>
    cases same
    exact run.terminal_vertex_origin vertex output
  | cons run terminal same recovered tail ih =>
    apply run.terminal_vertex_origin vertex
    cases same
    exact ih output

end Purelib.Geometry.Triangles.BoxRefinement
