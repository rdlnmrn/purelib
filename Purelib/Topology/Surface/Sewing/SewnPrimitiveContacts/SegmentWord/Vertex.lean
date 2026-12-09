module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SegmentWord
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.VertexWalk
import Purelib.Data.List.Membership
import Purelib.Data.List.Search

/-! # Recover vertex-only junctions of a retained ordinary segment word -/

namespace Purelib.Geometry.Rational.Triangulation.SegmentWord

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

variable {vertexCount faceCount : Nat} {coordinates : Fin vertexCount → Canonical}
  {mesh : Triangulation vertexCount faceCount} {start : Canonical}

/-- One exact common labelled vertex of the two supplied original faces at the supplied point. -/
public abbrev SharedVertex (coordinates : Fin vertexCount → Canonical)
    (mesh : Triangulation vertexCount faceCount) (first last : Fin faceCount) (point : Canonical) :=
  {vertex : Fin vertexCount //
    CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces first) vertex ∧
      CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces last) vertex ∧ coordinates vertex = point}

/-- Find an original common labelled corner by examining only the departing face's three vertices.

Equal coordinates alone cannot match different sheets. A candidate
must have the same original vertex label on both retained faces.
-/
public def locateSharedVertex (coordinates : Fin vertexCount → Canonical)
    (mesh : Triangulation vertexCount faceCount) (first last : Fin faceCount) (point : Canonical) :
    PSum (SharedVertex coordinates mesh first last point)
      (∀ _ : SharedVertex coordinates mesh first last point, False) := by
  let leaving := mesh.faces first
  let entering := mesh.faces last
  let corners := [leaving.first, leaving.second, leaving.third]
  let accepts (vertex : Fin vertexCount) :=
    decide ((vertex = entering.first ∨ vertex = entering.second ∨ vertex = entering.third) ∧
      coordinates vertex = point)
  have listed (vertex : Fin vertexCount) :
      vertex ∈ corners ↔ CornerWalks.OrientedTriangle.ContainsVertex leaving vertex := by
    change vertex ∈ [leaving.first, leaving.second, leaving.third] ↔
      (vertex = leaving.first ∨ vertex = leaving.second ∨ vertex = leaving.third)
    exact ⟨fun present => (Membership.mem_cons.mp present).elim Or.inl (fun rest =>
      Or.inr ((Membership.mem_cons.mp rest).elim Or.inl (fun endMember =>
        Or.inr (Membership.mem_singleton.mp endMember)))),
      fun contained => Membership.mem_cons.mpr (contained.elim Or.inl (fun rest =>
        Or.inr (Membership.mem_cons.mpr (rest.elim Or.inl (fun same =>
          Or.inr (Membership.mem_singleton.mpr same))))))⟩
  cases found : corners.find? accepts with
  | some vertex =>
      have present := Search.find?_eq_some_mem_certificate found
      have test : accepts vertex = true := Search.find?_eq_some_accepts_certificate found
      have pass : (vertex = entering.first ∨ vertex = entering.second ∨ vertex = entering.third) ∧
          coordinates vertex = point := of_decide_eq_true test
      exact .inl ⟨vertex, (listed vertex).mp present, pass⟩
  | none =>
      have rejected := Search.find?_eq_none.mp found
      refine .inr (fun vertex => ?_)
      have pass : (vertex.val = entering.first ∨ vertex.val = entering.second ∨ vertex.val = entering.third) ∧
          coordinates vertex.val = point := vertex.property.2
      have accepted : accepts vertex.val = true := decide_eq_true pass
      exact Bool.noConfusion (accepted.symm.trans
        (rejected vertex.val ((listed vertex.val).mpr vertex.property.1)))

variable {Entry : Type} (sourceOf : Entry → SourceContact mesh.faces)
  (word : SegmentWord coordinates mesh start start) (entries : List Entry)

/-- The actual common corner selected for the two original pieces at this cyclic junction. -/
public abbrev JunctionVertex (index : Fin word.val.length) :=
  let before := word.val.get index
  let after := word.val.get (word.next index)
  SharedVertex coordinates mesh before.1 after.1 before.2.2

/-- A vertex join retains the same labelled corner and the ordered original contacts crossed there. -/
public abbrev VertexJoin (index : Fin word.val.length) :=
  (vertex : JunctionVertex word index) ×
    VertexWalk sourceOf entries vertex.val (word.val.get index).1 (word.val.get (word.next index)).1

/-- The whole retained signed walk stays at the exact endpoints of the two original pieces. -/
public theorem VertexJoin.point_eq {index : Fin word.val.length}
    (join : VertexJoin sourceOf word entries index) :
    coordinates join.1.val = (word.val.get index).2.2 ∧
      coordinates join.1.val = (word.val.get (word.next index)).2.1 :=
  ⟨join.1.property.2.2, join.1.property.2.2.trans (word.join_eq index)⟩

/-- An unchanged direct join or a recovered walk through one exact labelled vertex. -/
public abbrev CompletedJoin (index : Fin word.val.length) :=
  PSum (Join sourceOf word entries index) (VertexJoin sourceOf word entries index)

/-- An unresolved cyclic join retains its exact stopping evidence.

Either the two faces have no common labelled vertex at this point,
or the bounded traversal did not reach the target in the retained
catalogue. The latter carries its tested visits and any pending queue.
-/
public abbrev JoinObstruction (index : Fin word.val.length) (allowance : Nat) :=
  PSum (∀ _ : JunctionVertex word index, False)
    ((vertex : JunctionVertex word index) ×
      {survey : VertexSurvey sourceOf entries vertex.val (word.val.get index).1 allowance //
        (∀ visit ∈ survey.1, visit.1 ≠ (word.val.get (word.next index)).1) ∧
          ∀ visit ∈ survey.2.1, visit.1 ≠ (word.val.get (word.next index)).1})

/-- Extend one checked join, reusing successes and inspecting the graph only at an unresolved shared corner. -/
public def completeJoin (index : Fin word.val.length) (attempt : JoinAttempt sourceOf word entries index)
    (allowance : Nat) : PSum (CompletedJoin sourceOf word entries index) (JoinObstruction sourceOf word entries
      index allowance) := by
  cases attempt with
  | inl direct => exact .inl (.inl direct)
  | inr _ =>
      let before := word.val.get index
      let after := word.val.get (word.next index)
      cases locateSharedVertex coordinates mesh before.1 after.1 before.2.2 with
      | inr absent => exact .inr (.inl absent)
      | inl vertex =>
          let survey := surveyVertex sourceOf entries vertex.val before.1 allowance
          cases VertexSurvey.read after.1 survey.1 with
          | inl route => exact .inl (.inr ⟨vertex, route⟩)
          | inr absent =>
              cases VertexSurvey.read after.1 survey.2.1 with
              | inl route => exact .inl (.inr ⟨vertex, route⟩)
              | inr pendingAbsent => exact .inr (.inr ⟨vertex, survey, absent, pendingAbsent⟩)

/-- Extend all joins in their original cyclic order without replaying the checked direct joins. -/
public def completeJoins (attempts : DependentVector (JoinAttempt sourceOf word entries)) (allowance : Nat) :
    DependentVector (fun index => PSum (CompletedJoin sourceOf word entries index)
      (JoinObstruction sourceOf word entries index allowance)) :=
  DependentVector.ofFn (fun index => completeJoin sourceOf word entries index (attempts.get index) allowance)

end Purelib.Geometry.Rational.Triangulation.SegmentWord
