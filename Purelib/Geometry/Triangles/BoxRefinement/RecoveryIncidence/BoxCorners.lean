module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence
import Purelib.Geometry.Triangles.BoxRefinement.OriginalBoxCorners
import Purelib.Data.List.Membership

/-! # Vertices through bank recovery

Actual selected flips preserve literal vertices, including at inconclusive stops.
The original box-line cut corners therefore survive the same bank's recovery.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Every input vertex survives the actual ordered flip of an edge pair.

The two selected faces are replaced in place, while the original prefix,
intervening faces and suffix retain their order. Coincident vertices are allowed.
-/
theorem EdgePair.flipped_vertex_preserved {first last : Canonical} {faces : List CoordinateTriangle}
    (pair : EdgePair first last faces) (vertex : Canonical)
    (input : HasVertex faces vertex) : HasVertex pair.flippedFaces vertex := by
  have split : faces = pair.left.before ++ pair.left.face ::
      (pair.right.before ++ pair.right.face :: pair.right.after) :=
    pair.left.split_eq.trans (congrArg (fun tail => pair.left.before ++ pair.left.face :: tail)
      pair.right.split_eq)
  have atFirst : HasVertex pair.flippedFaces first :=
    ⟨_, Membership.mem_append.mpr (.inr (List.Mem.head _)), .inl rfl⟩
  have atLast : HasVertex pair.flippedFaces last :=
    ⟨_, Membership.mem_append.mpr (.inr (List.Mem.tail _
      (Membership.mem_append.mpr (.inr (List.Mem.head _))))), .inr (.inl rfl)⟩
  have atLeft : HasVertex pair.flippedFaces pair.left.opposite :=
    ⟨_, Membership.mem_append.mpr (.inr (List.Mem.head _)), .inr (.inl rfl)⟩
  have atRight : HasVertex pair.flippedFaces pair.right.opposite :=
    ⟨_, Membership.mem_append.mpr (.inr (List.Mem.head _)), .inr (.inr rfl)⟩
  obtain ⟨face, member, atFace⟩ := input
  rw [split] at member
  rcases Membership.mem_append.mp member with before | rest
  · exact ⟨face, Membership.mem_append.mpr (.inl before), atFace⟩
  · rcases Membership.mem_cons.mp rest with same | rest
    · subst face
      rcases pair.left.cycle.vertex.mp atFace with lastEq | firstEq | leftEq
      · exact lastEq ▸ atLast
      · exact firstEq ▸ atFirst
      · exact leftEq ▸ atLeft
    · rcases Membership.mem_append.mp rest with between | rest
      · exact ⟨face, Membership.mem_append.mpr (.inr (List.Mem.tail _
          (Membership.mem_append.mpr (.inl between)))), atFace⟩
      · rcases Membership.mem_cons.mp rest with same | after
        · subst face
          rcases pair.right.cycle.vertex.mp atFace with firstEq | lastEq | rightEq
          · exact firstEq ▸ atFirst
          · exact lastEq ▸ atLast
          · exact rightEq ▸ atRight
        · exact ⟨face, Membership.mem_append.mpr (.inr (List.Mem.tail _
            (Membership.mem_append.mpr (.inr (List.Mem.tail _ after))))), atFace⟩

/-- Every input vertex survives a bounded bank-aware recovery attempt.

The selected pair supplies each flip; zero, fuel and exhausted stops retain the
current faces. No success assumption is required.
-/
theorem RecoveryBankIteration.terminal_vertex_preserved
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (vertex : Canonical) (input : HasVertex faces vertex) : HasVertex run.terminal.faces vertex := by
  induction run with
  | zero count => exact input
  | limit nonzero => exact input
  | exhausted scan actual done => exact input
  | @recovered fuel faces previous bank scan actual selection oldReady same decision flipped flip_eq =>
    exact selection.pair.pair.flipped_vertex_preserved vertex input
  | @clear fuel faces previous bank scan actual selection oldReady reject decision decrease flipped flip_eq next ih =>
    exact ih (selection.pair.pair.flipped_vertex_preserved vertex input)

/-- Every input vertex survives the actual attempted prefix of bank recovery.

The result concerns the faces indexing `sequence.bank`; stopped and recovered
requests follow their actual terminal banks and retain original coordinates.
-/
theorem RecoveryBankSequence.vertex_preserved
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {requests : List RecoveryBankRequest} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (vertex : Canonical) (input : HasVertex faces vertex) : HasVertex sequence.faces vertex := by
  induction sequence with
  | nil => exact input
  | stopped run _ => exact run.terminal_vertex_preserved vertex input
  | cons run _ tail ih => exact ih (run.terminal_vertex_preserved vertex input)

/-- The original box corners occur in the actual terminal faces of bank recovery.

The proper box is enclosed by the original triangle. The sequence starts with
the original box-line cuts and their own incidence bank; the claim also holds
when the sequence stops inconclusively.
-/
theorem RecoveryBankSequence.box_corners (box : Box) (proper : box.Proper)
    (triangle : CoordinateTriangle)
    (enclosed : ∀ i : Fin 4, FaceContains triangle (point (Corners.sideStart box i)))
    (previous : Refinement triangle (boxLineSequence box triangle).leaves)
    {requests : List RecoveryBankRequest}
    (sequence : RecoveryBankSequence (boxLineSequence box triangle).originalIncidenceWork requests
      (boxLineSequence box triangle).leaves previous
      (boxLineSequence box triangle).originalIncidenceWork.currentBank) :
    ∀ i : Fin 4, HasVertex sequence.faces (Corners.sideStart box i) :=
  fun i => sequence.vertex_preserved _ (boxLineSequence_corners box proper triangle enclosed i)

end Purelib.Geometry.Triangles.BoxRefinement
