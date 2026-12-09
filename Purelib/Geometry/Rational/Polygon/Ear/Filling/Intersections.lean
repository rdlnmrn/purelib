module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling.Geometry
public import Purelib.Geometry.Rational.Triangulation.Boundary
import Purelib.Geometry.Rational.Polygon.Ear.Winding.Exterior
import Purelib.Geometry.Rational.Polygon.Ear.Winding.Orientation
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Topology.Polygon.Stokes.VertexWord.Cyclic
import Purelib.Topology.Surface.Sewing.PolygonSewing
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact indexed contacts in original positive filling traces

Reinsertion keeps every original child face. Its new ear can meet them only
on the retained closing chord. The child's own indexed contacts and exact
incidence identify that meeting as a shared original corner or opposite edge.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Trace

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear

variable {vertexCount : Nat}

/-- Exact geometric hypotheses for the indexed contacts of one retained successful mesh.

The original embedded word and its off-boundary winding-four reference
remain hypotheses on the same successful mesh. Naming their complete
telescope avoids repeated expansion during structural trace elaboration.
-/
private def FaceGeometry {budget : Nat} (coordinates : Fin vertexCount → Canonical)
    (vertices : Vec (Fin vertexCount) (budget + 3)) (filled : Certificate coordinates vertices) : Prop :=
  Boundary.Embedded (Nat.zero_lt_succ (budget + 2)) (fun index => coordinates (vertices index)) →
  (reference : Canonical) →
  (∀ (edge : Fin (budget + 3)) (time : Fraction.Rational),
    (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (budget + 2))
      (fun index => coordinates (vertices index)) edge time ≠ reference) →
  (((VertexWord.boundary vertices).map fun edge =>
    (Path.Segment.segment (Translated.translatedCoordinate reference)
      (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) →
  Triangulation.FaceIntersections coordinates filled.val

/-- The inserted ear meets each retained child face through the original indexed closing chord.

The child's exact contacts identify a supporting face on that chord.
Original incidence and absence of reversed boundary pairs recover the
exposed orientation, while the same face readbacks retain every index.
-/
private theorem reinserted_contact {coordinates : Fin vertexCount → Canonical} {budget : Nat}
    (step : Clip coordinates budget) {child : Certificate coordinates step.reduced}
    {filled : Certificate coordinates step.vertices} (readback : Reinserted step child filled)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (budget + 3))
      (fun index => coordinates (step.vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (budget + 4)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (budget + 3))
        (fun index => coordinates (step.vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary step.vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4)
    (childContacts : Triangulation.FaceIntersections coordinates child.val)
    (face : Fin (budget + 1)) (query : Canonical)
    (newMember : Triangulation.FaceContains coordinates filled.val 0 query)
    (oldMember : Triangulation.FaceContains coordinates child.val face query) :
    Triangulation.FaceContact coordinates filled.val 0 face.succ query := by
  let triangle := step.selected.2.val.corner.triangle
  let chord := (VertexWord.eraseSplit step.vertices step.selected.1).edge
  let positive := Nat.zero_lt_succ (budget + 3)
  have chordRead := VertexWord.eraseSplit_edge step.vertices step.selected.1 positive
  have newRead := readback.1.trans (congrArg
    (fun edge : OrientedEdge vertexCount =>
      (⟨edge.finish, edge.start, step.vertices step.selected.1⟩ : OrientedTriangle vertexCount)) chordRead)
  have orientation : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
    step.selected.2.val.positive.trans_eq step.selected.2.val.corner.area_eq
  have rotated : Triangle.Contains triangle.third triangle.first triangle.second query := by
    change Triangle.Contains _ _ _ _ at newMember
    rewrite [newRead] at newMember
    change Triangle.Contains
      (coordinates (step.vertices (Successor.cyclicSuccessor positive step.selected.1)))
      (coordinates (step.vertices (Predecessor.cyclicPredecessor positive step.selected.1)))
      (coordinates (step.vertices step.selected.1)) query at newMember
    rewrite [←step.selected.2.val.corner.third_eq, ←step.selected.2.val.corner.first_eq,
      ←step.selected.2.val.corner.second_eq] at newMember
    exact newMember
  have rotatedPositive := orientation.trans_eq (Triangle.determinant_rotate _ _ _).symm
  have readings := Triangle.determinants_nonnegative triangle.third triangle.first triangle.second
    query rotatedPositive.1 rotated
  have earMember := Triangle.contains_of_determinants_nonnegative triangle.first triangle.second
    triangle.third query orientation readings.2.1 readings.2.2 readings.1
  obtain ⟨time, unit, meeting⟩ :=
    step.reduced_face_ear_meeting embedded reference referenceOff known child face query earMember oldMember
  have firstRead : coordinates chord.start = triangle.first := by
    dsimp only [chord]
    rewrite [chordRead]
    exact step.selected.2.val.corner.first_eq.symm
  have lastRead : coordinates chord.finish = triangle.third := by
    dsimp only [chord]
    rewrite [chordRead]
    exact step.selected.2.val.corner.third_eq.symm
  have chordPoint : line (coordinates chord.start) (coordinates chord.finish - coordinates chord.start) time =
      query :=
    (congrArg₂ (fun first last : Canonical => line first (last - first) time) firstRead lastRead).trans meeting
  have boundary : chord ∈ child.val.boundary := by
    apply Eq.mpr (congrArg (fun edges => chord ∈ edges) child.property.1)
    apply Eq.mpr (congrArg (fun word => chord ∈ VertexWord.boundary word) step.reduced_eq)
    exact (VertexWord.eraseSplit step.vertices step.selected.1).edge_mem
  have wordInjective : Function.Injective (fun index => step.reduced index) := by
    intro first last same
    exact (step.reduced_embedded embedded).vertex_injective (congrArg coordinates same)
  have atLeastThree : 3 ≤ budget + 3 := by omega0
  have reduced : child.val.boundary.Pairwise (fun first last => first ≠ last.reverse) :=
    Eq.mpr (congrArg (fun edges : List (OrientedEdge vertexCount) =>
      edges.Pairwise (fun first last => first ≠ last.reverse)) child.property.1)
      (VertexWord.boundary_reduced step.reduced atLeastThree wordInjective)
  have nonloop (edge : OrientedEdge vertexCount) (member : edge ∈ triangleEdgeOccurrences child.val.faces) :
      edge.start ≠ edge.finish := by
    obtain ⟨index, side, same⟩ := (triangleEdgeOccurrences_mem_iff _ _).mp member
    have edgeMember := (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, same⟩
    exact fun equal => Triangulation.boundary_edge_coordinates_ne coordinates (child.val.faces index)
      (child.property.2 index) edge edgeMember (congrArg coordinates equal)
  have reverseAbsent := ((child.val.boundary_mem_iff
    (Triangulation.edgeOccurrences_nodup coordinates child.val child.property.2 childContacts)
    nonloop reduced chord).mp boundary).2
  rcases childContacts.boundary_contact coordinates child.val child.property.2 chord boundary reverseAbsent
      face query time unit chordPoint oldMember with
    ⟨vertex, endpoint, oldCorner, same⟩ | oldEdge
  · have newCorner : CornerWalks.OrientedTriangle.ContainsVertex (filled.val.faces 0) vertex := by
      rewrite [readback.1]
      exact endpoint.elim (fun equal => Or.inr (Or.inl equal)) Or.inl
    have retainedCorner : CornerWalks.OrientedTriangle.ContainsVertex (filled.val.faces face.succ) vertex := by
      rewrite [readback.2.1]
      exact oldCorner
    exact Or.inr (Or.inl ⟨vertex, newCorner, retainedCorner, same⟩)
  · refine Or.inr (Or.inr ⟨chord.reverse, ?_, ?_, 1 - time, ?_, ?_⟩)
    · rewrite [readback.1]
      exact List.mem_cons_self
    · rewrite [OrientedEdge.reverse_reverse, readback.2.1]
      exact oldEdge
    · exact ⟨Arithmetic.sub_nonneg_direct unit.2,
        (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
    · exact (Segment.line_reverse (coordinates chord.start) (coordinates chord.finish) time).trans chordPoint

/-- Structural face-contact induction follows the original successful deletion history.

The terminal mesh has one face. Reinsertion compares its new ear with
each retained child face along the original chord, and carries all child
face pairs through their exact original successor readbacks.
-/
private theorem face_geometry {coordinates : Fin vertexCount → Canonical} :
    {budget : Nat} → {vertices : Vec (Fin vertexCount) (budget + 3)} →
    {filled : Certificate coordinates vertices} →
    (trace : Trace coordinates vertices (some filled)) → FaceGeometry coordinates vertices filled
  | _, _, _, .terminal _ _ _ _ _ _ => by
      intro _embedded _reference _referenceOff _known first last point
      constructor
      · intro members
        have singleton : ∀ index : Fin 1, index = 0 := by decide
        exact Or.inl ⟨(singleton first).trans (singleton last).symm, members.1⟩
      · exact Triangulation.FaceContact.members
  | budget + 1, _, _, .reinsert _ step childFilled child _ readback => by
      intro embedded reference referenceOff known first last point
      obtain ⟨childReference, childOff, childKnown⟩ :=
        step.reduced_positive embedded reference referenceOff known
      have childContacts := face_geometry child (step.reduced_embedded embedded) childReference childOff childKnown
      constructor
      · intro members
        revert members
        refine Fin.cases ?_ (fun first => ?_) first
        · refine Fin.cases ?_ (fun last => ?_) last
          · intro members
            exact Or.inl ⟨rfl, members.1⟩
          · intro members
            have oldMember : Triangulation.FaceContains coordinates childFilled.val last point := by
              change Triangle.Contains _ _ _ _
              rewrite [←readback.2.1]
              exact members.2
            exact reinserted_contact step readback embedded reference referenceOff known childContacts
              last point members.1 oldMember
        · refine Fin.cases ?_ (fun last => ?_) last
          · intro members
            have oldMember : Triangulation.FaceContains coordinates childFilled.val first point := by
              change Triangle.Contains _ _ _ _
              rewrite [←readback.2.1]
              exact members.1
            exact (reinserted_contact step readback embedded reference referenceOff known childContacts
              first point members.2 oldMember).symm
          · intro members
            have oldFirst : Triangulation.FaceContains coordinates childFilled.val first point := by
              change Triangle.Contains _ _ _ _
              rewrite [←readback.2.1]
              exact members.1
            have oldLast : Triangulation.FaceContains coordinates childFilled.val last point := by
              change Triangle.Contains _ _ _ _
              rewrite [←readback.2.1]
              exact members.2
            exact ((childContacts first last point).mp ⟨oldFirst, oldLast⟩).map_faces
              Fin.succ readback.2.1
      · exact Triangulation.FaceContact.members
termination_by structural budget _ _ _ => budget

/-- Every pair of retained filled faces meets exactly through its original indexed face, corner or opposite edge.

The original embedding and positive winding reference propagate through
the actual successful trace. Each inserted ear meets its child only along
the retained closing chord. Child contact and incidence laws recover the
same indexed simplex, including its original edge orientation and parameter.
-/
theorem face_intersections {coordinates : Fin vertexCount → Canonical} {budget : Nat}
    {vertices : Vec (Fin vertexCount) (budget + 3)} {filled : Certificate coordinates vertices}
    (trace : Trace coordinates vertices (some filled))
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (budget + 2))
      (fun index => coordinates (vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (budget + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (budget + 2))
        (fun index => coordinates (vertices index)) edge time ≠ reference)
    (known : ((VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) :
    Triangulation.FaceIntersections coordinates filled.val :=
  face_geometry trace embedded reference referenceOff known

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Trace
