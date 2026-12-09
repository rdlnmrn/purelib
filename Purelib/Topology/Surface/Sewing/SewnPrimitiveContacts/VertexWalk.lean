module

public import Purelib.Topology.Mesh.CornerWalks
public import Purelib.Topology.Mesh.DualWalks
public import Purelib.Topology.Mesh.TriangleSourceUniqueness
public import Purelib.Data.List.Search.Indexed
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.ContactLookup
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides.Swap

/-! # Bounded walks through the original contacts incident to one retained vertex -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Mesh.DualWalks (DualWalk)
open Purelib.Topology.Mesh.CornerWalks.DualWalk (AtVertex)
open Purelib.Topology.Mesh.TriangleSourceUniqueness
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {Entry : Type} (sourceOf : Entry → SourceContact faces) (entries : List Entry) (vertex : Fin vertexCount)

/-- Read a retained contact in its original or opposite traversal order. -/
@[expose] public def SourceContact.directed (source : SourceContact faces) (reversed : Bool) : SourceContact faces :=
  if reversed then source.swap else source

/-- An original catalogue occurrence with its traversed sign and its shared retained vertex.

The position and its cached value preserve even repeated contact entries.
Both original source sides are positive; the same vertex ends the
crossed side on one of its two original ends.
-/
public abbrev VertexStep :=
  (position : Fin entries.length) × (entry : Search.At entries position) ×
    {reversed : Bool //
      let contact := (sourceOf entry.val).directed reversed
      SourceEdge.Positive contact.left faces ∧ SourceEdge.Positive contact.right faces ∧
        (vertex = (contact.left.project faces).start ∨ vertex = (contact.left.project faces).finish)}

variable {sourceOf entries vertex}

/-- Read the two original face occurrences in the selected crossing direction. -/
@[expose] public def VertexStep.contact (step : VertexStep sourceOf entries vertex) : SourceContact faces :=
  (sourceOf step.2.1.val).directed step.2.2.val

/-- Read the exact vertex clock on the original stored contact, including reversed traversals.

The clock stays on the stored first source, while the direction flag
gives the actual order in which the path crosses that contact.
-/
public def VertexStep.atPoint (step : VertexStep sourceOf entries vertex)
    (coordinates : Fin vertexCount → Canonical) :
    (sourceOf step.2.1.val).AtPoint coordinates step.contact.left.source
      step.contact.right.source (coordinates vertex) := by
  let original := sourceOf step.2.1.val
  let side := original.left.project faces
  have actual : original.Ordered step.contact.left.source step.contact.right.source step.2.2.val ∧
      (vertex = side.start ∨ vertex = side.finish) := by
    have atSide : vertex = (step.contact.left.project faces).start ∨
        vertex = (step.contact.left.project faces).finish := step.2.2.property.2.2
    cases sign : step.2.2.val with
    | false =>
        have contact : step.contact = original := by rw [VertexStep.contact, SourceContact.directed, sign]; rfl
        rw [contact] at atSide ⊢
        exact ⟨⟨rfl, rfl⟩, atSide⟩
    | true =>
        have contact : step.contact = original.swap := by rw [VertexStep.contact, SourceContact.directed, sign]; rfl
        rw [contact] at atSide ⊢
        change vertex = (original.right.project faces).start ∨
          vertex = (original.right.project faces).finish at atSide
        rw [original.opposite] at atSide
        exact ⟨⟨rfl, rfl⟩, atSide.symm⟩
  if initial : vertex = side.start then
    have unit : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1 := ⟨by decide, by decide⟩
    exact ⟨(step.2.2.val, 0), actual.1, unit,
      (Affine.line_zero (coordinates side.start) (coordinates side.finish - coordinates side.start)).trans
        (congrArg coordinates initial).symm⟩
  else
    have final := actual.2.resolve_left initial
    have unit : (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1 := ⟨by decide, by decide⟩
    exact ⟨(step.2.2.val, 1), actual.1, unit,
      (Affine.line_one (coordinates side.start) (coordinates side.finish)).trans (congrArg coordinates final).symm⟩

/-- An ordered list of original signed vertex crossings with an exact face path. -/
public abbrev VertexWalk (sourceOf : Entry → SourceContact faces) (entries : List Entry) (vertex : Fin vertexCount)
    (first last : Fin faceCount) :=
  {steps : List (VertexStep sourceOf entries vertex) //
    PathEndpoints (fun step => step.contact.left.source) (fun step => step.contact.right.source) steps first last}

/-- Prepend the same stored signed contact to its exact dual tail and preserve the vertex. -/
private def VertexStep.prepend (step : VertexStep sourceOf entries vertex) {last : Fin faceCount}
    (tail : {walk : DualWalk faces step.contact.right.source last // AtVertex vertex walk}) :
    {walk : DualWalk faces step.contact.left.source last // AtVertex vertex walk} :=
  let contact := step.contact
  let crossed := contact.left.project faces
  let member (edge : OrientedEdge vertexCount) := edge ∈ (faces contact.right.source).boundary
  ⟨.cons crossed step.2.2.property.1
      (Eq.mp (congrArg member contact.opposite) step.2.2.property.2.1) tail.val,
    step.2.2.property.2.2, tail.property⟩

/-- Cross the original signed steps in sequence, retaining the same vertex at every seam. -/
private def vertexDual : (steps : List (VertexStep sourceOf entries vertex)) → {first last : Fin faceCount} →
    PathEndpoints (fun step => step.contact.left.source) (fun step => step.contact.right.source) steps first last →
    {walk : DualWalk faces first last // AtVertex vertex walk}
  | [], first, _, joined => joined.nil_eq ▸ ⟨.nil first, trivial⟩
  | step :: tail, _, _, joined =>
      joined.cons_start.symm ▸ step.prepend (vertexDual tail joined.cons_tail)

/-- Recover the existing dual walk from the same original ordered contacts at the retained vertex. -/
public def VertexWalk.dual {first last : Fin faceCount}
    (path : VertexWalk sourceOf entries vertex first last) :
    {walk : DualWalk faces first last // AtVertex vertex walk} :=
  vertexDual path.val path.property

/-- The original face reached by its certified signed route from the fixed root. -/
public abbrev VertexVisit (sourceOf : Entry → SourceContact faces) (entries : List Entry)
    (vertex : Fin vertexCount) (root : Fin faceCount) :=
  (face : Fin faceCount) × VertexWalk sourceOf entries vertex root face

/-- Retain all discovered routes and the exact worklist on bounded termination.

If work is still queued the allowance was spent. An empty queue only
exhausts this catalogue of prepared original occurrences.
-/
public abbrev VertexSurvey (sourceOf : Entry → SourceContact faces) (entries : List Entry)
    (vertex : Fin vertexCount) (root : Fin faceCount) (allowance : Nat) :=
  List (VertexVisit sourceOf entries vertex root) ×
    (pending : List (VertexVisit sourceOf entries vertex root)) ×
      {remaining : Nat // remaining ≤ allowance ∧ (pending ≠ [] → remaining = 0)}

/-- Read a reached face's stored route, or certify that it is absent from the tested visits. -/
public def VertexSurvey.read {root : Fin faceCount} (target : Fin faceCount) :
    (visits : List (VertexVisit sourceOf entries vertex root)) →
      PSum (VertexWalk sourceOf entries vertex root target)
        (∀ visit ∈ visits, visit.1 ≠ target)
  | [] => .inr (fun _ member => (List.not_mem_nil member).elim)
  | head :: tail =>
      if selected : head.1 = target then .inl (selected ▸ head.2)
      else
        match read target tail with
        | .inl route => .inl route
        | .inr absent => .inr (by
            intro visit member
            cases member with
            | head => exact selected
            | tail _ member => exact absent visit member)

/-- Check a signed catalogue occurrence for membership of the same retained vertex. -/
private def checkVertexStep (sourceOf : Entry → SourceContact faces) (entries : List Entry)
    (vertex : Fin vertexCount) (position : Fin entries.length) (entry : Search.At entries position)
    (reversed : Bool) : Option (VertexStep sourceOf entries vertex) :=
  let contact := (sourceOf entry.val).directed reversed
  let side := contact.left.project faces
  if valid : SourceEdge.Positive contact.left faces ∧ SourceEdge.Positive contact.right faces ∧
      (vertex = side.start ∨ vertex = side.finish) then
    some ⟨position, entry, reversed, valid⟩
  else none

/-- Extend only at this same face, keeping the actual original occurrence at the end of the route. -/
private def advance {root : Fin faceCount} (visit : VertexVisit sourceOf entries vertex root)
    (step : VertexStep sourceOf entries vertex) : Option (VertexVisit sourceOf entries vertex root) :=
  if joins : step.contact.left.source = visit.1 then
    let single := (PathEndpoints.cons (edge := step) (PathEndpoints.nil step.contact.right.source)).castStart joins
    some ⟨step.contact.right.source, visit.2.val ++ [step], visit.2.property.append single⟩
  else none

/-- Spend one unit per queued visit, following only the prechecked signed edges at this vertex. -/
private def searchVertex {root : Fin faceCount} (steps : List (VertexStep sourceOf entries vertex)) :
    (allowance : Nat) → List (VertexVisit sourceOf entries vertex root) →
      List (VertexVisit sourceOf entries vertex root) → VertexSurvey sourceOf entries vertex root allowance
  | 0, pending, visits => ⟨visits, pending, 0, Nat.le_refl _, fun _ => rfl⟩
  | fuel + 1, [], visits => ⟨visits, [], fuel + 1, Nat.le_refl _, fun nonempty => (nonempty rfl).elim⟩
  | fuel + 1, current :: pending, visits =>
      let search := match VertexSurvey.read current.1 visits with
        | .inl _ => searchVertex steps fuel pending visits
        | .inr _ => searchVertex steps fuel (steps.filterMap (advance current) ++ pending) (current :: visits)
      ⟨search.1, search.2.1, search.2.2.val,
        Nat.le_trans search.2.2.property.1 (Nat.le_succ fuel), search.2.2.property.2⟩

/-- Traverse the actual retained contact graph at one labelled vertex for a finite allowance.

Every original catalogue occurrence is tested once in each direction
to prepare the incident edges. Reachability only follows those saved
occurrences, and each queued visit consumes one unit of the allowance.
-/
public def surveyVertex (sourceOf : Entry → SourceContact faces) (entries : List Entry)
    (vertex : Fin vertexCount) (root : Fin faceCount) (allowance : Nat) :
    VertexSurvey sourceOf entries vertex root allowance :=
  let signed := (List.ofFn (fun position : Fin entries.length => position)).flatMap (fun position =>
    let entry := Search.select entries position
    ([false, true].filterMap (checkVertexStep sourceOf entries vertex position entry)))
  searchVertex signed allowance [⟨root, [], .nil root⟩] []

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
