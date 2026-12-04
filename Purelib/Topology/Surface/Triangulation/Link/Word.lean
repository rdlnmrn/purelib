module

public import Purelib.Topology.Surface.Triangulation.Link.Path
public import Purelib.Topology.Surface.Word.Reversal
import Purelib.Data.List.Map
import Purelib.Data.List.Membership

/-!
# Original internal-cell words along corner paths

The original signed-generator path owner reads each internal cell's two
cached opposite face occurrences. No endpoint coincidence identifies cells.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Incidence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.SignedWord (SignedGenerator)
open Purelib.Topology.Surface.Word.Vertices
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- Read the actual original source vertex from the same bounded cell and retained slot orientation. -/
@[expose] def cellVertex (checked : Incidence gluing) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    Fin vertexCount := (checked.corner (.interior cell reversed)).vertex

/-- The two original source vertices of an internal cell are distinct endpoints of its same non-loop edge. -/
theorem cellVertex_ne (checked : Incidence gluing) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    checked.cellVertex cell reversed ≠ checked.cellVertex cell (!reversed) := by
  intro same
  have endpoints := congrArg Stokes.OrientedEdge.start
    (checked.mate_edge _ _ (checked.mate_internal_corner cell reversed))
  exact Corner.edge_nonloop checked.distinctFaces _ (same.trans endpoints)

/-- Equal original endpoint vertices of the same bounded internal cell identify its retained slot orientation. -/
theorem cellVertex_orientation (checked : Incidence gluing) (cell : Fin owner.internalEdges.length)
    {first last : Bool} (same : checked.cellVertex cell first = checked.cellVertex cell last) : first = last := by
  cases first <;> cases last
  · rfl
  · exact False.elim (checked.cellVertex_ne cell false same)
  · exact False.elim (checked.cellVertex_ne cell true same)
  · rfl

/-- Read each original bounded internal cell's two cached opposite face occurrences as its dual edge. -/
@[expose] def dualEdge (checked : Incidence gluing) (cell : Fin owner.internalEdges.length) :
    Stokes.OrientedEdge faceCount :=
  ⟨(checked.corner (.interior cell false)).face, (checked.corner (.interior cell true)).face⟩

/-- Each oriented original dual cell starts in its same cached source face occurrence. -/
theorem dualEdge_start (checked : Incidence gluing) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    (Vertices.SignedGenerator.vertexEdge checked.dualEdge ⟨cell, reversed⟩).start =
      (checked.corner (.interior cell reversed)).face := by
  cases reversed <;> rfl

/-- Each oriented original dual cell ends in its same cached opposite face occurrence. -/
theorem dualEdge_finish (checked : Incidence gluing) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    (Vertices.SignedGenerator.vertexEdge checked.dualEdge ⟨cell, reversed⟩).finish =
      (checked.corner (.interior cell (!reversed))).face := by
  cases reversed <;> rfl

/-- Each original internal dual cell joins distinct cached original face parents. -/
theorem dualEdge_nonloop (checked : Incidence gluing) (cell : Fin owner.internalEdges.length) (reversed : Bool) :
    (Vertices.SignedGenerator.vertexEdge checked.dualEdge ⟨cell, reversed⟩).finish ≠
      (Vertices.SignedGenerator.vertexEdge checked.dualEdge ⟨cell, reversed⟩).start := by
  rewrite [checked.dualEdge_finish, checked.dualEdge_start]
  exact Corner.edge_reverse_face_ne checked.distinctFaces _ _
    (checked.mate_edge _ _ (checked.mate_internal_corner cell reversed))

namespace Path

/-- Read the exact original retained crossing sequence as the existing bounded signed-generator word. -/
@[expose] def word {checked : Incidence gluing} {first last : Corner owner} (path : Path checked first last) :
    List (SignedGenerator owner.internalEdges.length) :=
  path.crossings.map (fun occurrence => ⟨occurrence.1, occurrence.2⟩)

/-- An original path head retains its same original bounded cell and orientation before the unchanged tail word. -/
theorem word_cons {checked : Incidence gluing} {first next last : Corner owner}
    (crossing : Crossing checked first next) (tail : Path checked next last) :
    (Path.cons crossing tail).word = ⟨crossing.cell, crossing.reversed⟩ :: tail.word := rfl

/-- An original signed path letter occurs exactly at its same cached original source-corner occurrence. -/
theorem word_mem_iff {checked : Incidence gluing} {first last : Corner owner}
    (path : Path checked first last) (letter : SignedGenerator owner.internalEdges.length) :
    letter ∈ path.word ↔ checked.corner (.interior letter.index letter.reversed) ∈ path.sources := by
  induction path with
  | nil corner =>
      constructor
      · intro impossible; nomatch impossible
      · intro impossible; nomatch impossible
  | @cons first next last crossing tail retained =>
      constructor
      · intro member
        rcases Membership.mem_cons.mp member with same | member
        · have aligned := (congrArg (fun entry : SignedGenerator owner.internalEdges.length =>
            checked.corner (.interior entry.index entry.reversed)) same).trans crossing.source_eq
          exact Membership.mem_cons.mpr (.inl aligned)
        · exact List.Mem.tail first (retained.mp member)
      · intro member
        rcases Membership.mem_cons.mp member with same | member
        · have slots := (checked.slot_corner (.interior letter.index letter.reversed)).symm.trans
            ((congrArg checked.slot same).trans crossing.slot_eq)
          have entries := Slot.interior.inj slots
          have aligned : letter = ⟨crossing.cell, crossing.reversed⟩ := by
            cases letter with
            | mk index reversed => exact congrArg₂ SignedGenerator.mk entries.1 entries.2
          exact Membership.mem_cons.mpr (.inl aligned)
        · exact List.Mem.tail _ (retained.mpr member)

/-- Distinct original source corners give a duplicate-free word of the same original bounded cell occurrences. -/
theorem word_nodup {checked : Incidence gluing} {first last : Corner owner}
    (path : Path checked first last) (unique : path.sources.Nodup) : path.word.Nodup := by
  induction path with
  | nil corner => exact .nil
  | @cons first next last crossing tail retained =>
      have parts := List.pairwise_cons.mp unique
      apply List.pairwise_cons.mpr
      refine ⟨?_, retained parts.2⟩
      intro letter member same
      have sourceMember := (tail.word_mem_iff letter).mp member
      have aligned := crossing.source_eq.symm.trans (congrArg
        (fun entry : SignedGenerator owner.internalEdges.length =>
          checked.corner (.interior entry.index entry.reversed))
          same)
      exact parts.1 _ sourceMember aligned

/-- The original retained signed word follows its same cached face endpoints in the original endpoint-path owner. -/
theorem word_path {checked : Incidence gluing} {first last : Corner owner} (path : Path checked first last) :
    WordVertexPath.Path checked.dualEdge path.word first.face last.face := by
  induction path with
  | nil corner => exact .nil _
  | @cons first next last crossing tail retained =>
      have first_eq := (checked.dualEdge_start crossing.cell crossing.reversed).trans
        (congrArg Corner.face crossing.source_eq)
      have target_face := congrArg (fun corner : Corner owner => corner.face) crossing.target_eq
      change (checked.corner (.interior crossing.cell (!crossing.reversed))).face = next.face at target_face
      have last_eq := (checked.dualEdge_finish crossing.cell crossing.reversed).trans target_face
      exact PathEndpoints.castStart first_eq (.cons (PathEndpoints.castStart last_eq.symm retained))

/-- Concatenating original corner paths concatenates their same retained signed-generator occurrence words. -/
theorem word_append {checked : Incidence gluing} {first middle last : Corner owner}
    (before : Path checked first middle) (after : Path checked middle last) :
    (before.append after).word = before.word ++ after.word :=
  (congrArg (List.map (fun occurrence : Fin owner.internalEdges.length × Bool => (⟨occurrence.1, occurrence.2⟩ :
    SignedGenerator owner.internalEdges.length))) (before.crossings_append after)).trans
      (Map.map_append _ before.crossings after.crossings)

end Path

end Purelib.Topology.Surface.Triangulation.Incidence
