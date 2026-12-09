module

public import Purelib.Geometry.Space.Polytope.Triangulation
import Purelib.Data.Fin.Check

/-! # Certified spatial realizations of closed rational polytope boundaries -/

namespace Purelib.Geometry.Space.Polytope

open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount facetCount : Nat}

set_option genInjectivity false in
/-- Facet validity, separation, coverage, closure and spatial realization laws for a prepared polytope boundary. -/
public structure PreparedLaws (body : Description vertexCount facetCount)
    {gluing : Gluing body.triangulation} {orders : VectorData (LinkOrder body.triangulation) vertexCount}
    (surface : Manifold gluing orders) (charts : Spatial.Charts body.triangulation body.positions)
    (realization : Realization surface (Spatial.inputs charts)) : Prop where
  /-- Each original outward polygon satisfies the supporting and orientation conditions. -/
  valid : ∀ facet, (body.facets facet).Valid body.positions body.interior
  /-- Distinct original labels have distinct original rational spatial positions. -/
  positionsSeparate : ∀ first second, body.SeparatesPositions first second
  /-- Distinct facet polygons occupy distinct original supporting planes. -/
  planesSeparate : ∀ first second, body.SeparatesPlanes first second
  /-- The original supporting boundary is covered by its actual fan triangles. -/
  coverage : body.Coverage
  /-- There is at least one generated triangle. -/
  nonempty : 0 < body.entries.length
  /-- Cancellation leaves no unpaired boundary edge. -/
  closed : body.triangulation.boundary.length = 0
  /-- The original endpoint quadrances determine the stored edge metric matches. -/
  realization_eq : realization = Realization.ofSpatial surface body.positions charts

set_option genInjectivity false in
/-- A checked polytope boundary with its actual triangle incidence and spatial Gram charts.

The retained realization uses the original facet fan, global rational
positions and derived vertex successors. Its triangle coverage refers to
the half-space boundary of the original input.
-/
public structure Prepared (body : Description vertexCount facetCount) where
  /-- The actual gluing of the original triangle occurrences. -/
  gluing : Gluing body.triangulation
  /-- The original global vertex successor orders. -/
  orders : VectorData (LinkOrder body.triangulation) vertexCount
  /-- The incidence and vertex link conditions for the same original triangle bank. -/
  surface : Manifold gluing orders
  /-- The retained spatial chart of every original triangle. -/
  charts : Spatial.Charts body.triangulation body.positions
  /-- The intrinsic metric realization assembled from the original spatial charts. -/
  realization : Realization surface (Spatial.inputs charts)
  /-- Facet validity, separation, coverage, closure and spatial realization laws. -/
  laws : PreparedLaws body surface charts realization

namespace Prepared

variable {body : Description vertexCount facetCount}

/-- Each original outward polygon satisfies the supporting and orientation conditions. -/
public theorem valid (saved : Prepared body) :
    ∀ facet, (body.facets facet).Valid body.positions body.interior :=
  saved.laws.valid

/-- Distinct original labels have distinct original rational spatial positions. -/
public theorem positionsSeparate (saved : Prepared body) :
    ∀ first second, body.SeparatesPositions first second :=
  saved.laws.positionsSeparate

/-- Distinct facet polygons occupy distinct original supporting planes. -/
public theorem planesSeparate (saved : Prepared body) :
    ∀ first second, body.SeparatesPlanes first second :=
  saved.laws.planesSeparate

/-- The original supporting boundary is covered by its actual fan triangles. -/
public theorem coverage (saved : Prepared body) : body.Coverage :=
  saved.laws.coverage

/-- There is at least one generated triangle. -/
public theorem nonempty (saved : Prepared body) : 0 < body.entries.length :=
  saved.laws.nonempty

/-- Cancellation leaves no unpaired boundary edge. -/
public theorem closed (saved : Prepared body) : body.triangulation.boundary.length = 0 :=
  saved.laws.closed

/-- The original endpoint quadrances determine the stored edge metric matches. -/
public theorem realization_eq (saved : Prepared body) :
    saved.realization = Realization.ofSpatial saved.surface body.positions saved.charts :=
  saved.laws.realization_eq

end Prepared

set_option genInjectivity false in
/-- The exact outcome of checking the original facet geometry and generated closed triangle bank. -/
public inductive Preparation (body : Description vertexCount facetCount) where
  /-- The original input produces no facet triangles. -/
  | empty (violation : body.entries.length = 0)
  /-- The indexed original polygon fails at least one of the stated finite facet conditions. -/
  | invalidFacet (facet : Fin facetCount) (violation : ¬ (body.facets facet).Valid body.positions body.interior)
  /-- The two indexed original labels have coincident rational positions. -/
  | coincidentVertices (first second : Fin vertexCount) (violation : ¬ body.SeparatesPositions first second)
  /-- The first original facet's defining triangle lies on the other indexed supporting plane. -/
  | coincidentFacets (first second : Fin facetCount) (violation : ¬ body.SeparatesPlanes first second)
  /-- The generated directed edge cancellations leave actual unmatched boundary edges. -/
  | openEdges (violation : 0 < body.triangulation.boundary.length)
  /-- An original fan triangle repeats one of its original vertex labels. -/
  | repeatedFace (face : Fin body.entries.length) (violation : ¬ Gluing.DistinctFace body.triangulation face)
  /-- The original incidence or successor links fail their retained surface check. -/
  | invalidTopology (gluing : Gluing body.triangulation)
      (orders : VectorData (LinkOrder body.triangulation) vertexCount)
      (result : Manifold.Preparation gluing orders) (violation : ¬ result.Accepted)
  /-- The actual spatial edges of an indexed fan triangle are collinear. -/
  | degenerateFace (face : Fin body.entries.length)
      (violation : Vector3.cross (Spatial.firstEdge body.triangulation body.positions face)
        (Spatial.secondEdge body.triangulation body.positions face) = ⟨0, 0, 0⟩)
  /-- All checks succeed and retain the exact original closed spatial metric realization. -/
  | ready (value : Prepared body)

namespace Preparation

variable {body : Description vertexCount facetCount}

/-- The original preparation returned a checked closed spatial boundary. -/
@[expose] public def Accepted : Preparation body → Prop
  | .ready _ => True
  | _ => False

/-- Decide whether this exact original preparation returned a checked boundary. -/
public instance (result : Preparation body) : Decidable result.Accepted := by
  cases result <;> first | exact .isTrue True.intro | exact .isFalse (fun rejected => rejected)

/-- Read the original checked boundary directly from its successful preparation. -/
@[expose] public def value (result : Preparation body) (accepted : result.Accepted) : Prepared body := by
  cases result with
  | ready saved => exact saved
  | _ => exact False.elim accepted

/-- Extraction retains the exact original successful result and its preparation caches. -/
public theorem value_eq (result : Preparation body) (accepted : result.Accepted) :
    result = .ready (result.value accepted) := by
  cases result <;> first | rfl | exact False.elim accepted

end Preparation

/-- Feed the checked original positions or the first pair of coincident labels to the supplied preparation. -/
@[expose] public def Description.checkPositions {Result : Type*} (body : Description vertexCount facetCount)
    (accepted : (∀ first second, body.SeparatesPositions first second) → Result)
    (rejected : ∀ first second, ¬ body.SeparatesPositions first second → Result) : Result :=
  match Purelib.Data.Fin.Check.check (fun first => ∀ second, body.SeparatesPositions first second) with
  | .valid separated => accepted separated
  | .invalid first violation =>
    match Purelib.Data.Fin.Check.check (body.SeparatesPositions first) with
    | .invalid second failure => rejected first second failure
    | .valid all => False.elim (violation all)

/-- Check the original polygon facets and prepare their actual closed spatial metric boundary.

Every successor and spatial chart comes from the generated triangles and
the original vertex coordinates. The checks reject coincident spatial
vertices and repeated supporting planes. The coverage identifies every active
supporting facet with its own actual fan triangle images.
-/
@[expose] public def Description.prepare (body : Description vertexCount facetCount)
    (coverage : body.Coverage) : Preparation body :=
  match Purelib.Data.Fin.Check.check (fun facet => (body.facets facet).Valid body.positions body.interior) with
  | .invalid facet violation => .invalidFacet facet violation
  | .valid valid =>
    body.checkPositions (fun positionsSeparate =>
      match Purelib.Data.Fin.Check.check (fun first => ∀ second, body.SeparatesPlanes first second) with
      | .invalid first violation =>
        match Purelib.Data.Fin.Check.check (body.SeparatesPlanes first) with
        | .invalid second rejected => .coincidentFacets first second rejected
        | .valid all => False.elim (violation all)
      | .valid planesSeparate =>
        match TriangulatedBoundary.prepare body with
        | .empty violation => .empty violation
        | .openEdges violation => .openEdges violation
        | .repeatedFace face violation => .repeatedFace face violation
        | .invalidTopology gluing orders result violation => .invalidTopology gluing orders result violation
        | .degenerateFace face violation => .degenerateFace face violation
        | .ready saved =>
          .ready ⟨saved.gluing, saved.orders, saved.surface, saved.charts, saved.realization,
            ⟨valid, positionsSeparate, planesSeparate, coverage, saved.nonempty, saved.closed,
              saved.realization_eq⟩⟩)
      (fun first second violation => .coincidentVertices first second violation)

/-- Each independently specified physical facet is exactly covered by its original generated fan. -/
public abbrev Description.FacetCoverage (body : Description vertexCount facetCount)
    (regions : Fin facetCount → Vector3 Rational → Prop) : Prop :=
  ∀ facet point, regions facet point ↔ ∃ face : Fin body.entries.length,
    (body.entries[face.val]'face.isLt).1 = facet ∧
      TriangleContains body.positions (body.triangulation.faces face) point

/-- Adopt exact physical coverage by original facet triangles into their indexed fan occurrences. -/
public theorem Description.FacetCoverage.ofTriangles (body : Description vertexCount facetCount)
    (regions : Fin facetCount → Vector3 Rational → Prop)
    (covered : ∀ facet point, regions facet point ↔
      ∃ triangle ∈ (body.facets facet).triangles, TriangleContains body.positions triangle point) :
    body.FacetCoverage regions := by
  intro facet point
  constructor
  · intro member
    obtain ⟨triangle, present, image⟩ := (covered facet point).mp member
    obtain ⟨face, retainsFacet, retainsTriangle⟩ := body.face_of_mem facet triangle present
    exact ⟨face, retainsFacet, retainsTriangle.symm ▸ image⟩
  · rintro ⟨face, retainsFacet, image⟩
    apply (covered facet point).mpr
    exact ⟨body.triangulation.faces face, retainsFacet ▸ body.entry_mem face, image⟩

/-- The union of the independent physical facets equals the union of the same actual original triangles. -/
public theorem Description.FacetCoverage.union_iff_triangle {body : Description vertexCount facetCount}
    {regions : Fin facetCount → Vector3 Rational → Prop} (coverage : body.FacetCoverage regions)
    (point : Vector3 Rational) :
    (∃ facet, regions facet point) ↔
      ∃ face, TriangleContains body.positions (body.triangulation.faces face) point := by
  constructor
  · rintro ⟨facet, member⟩
    obtain ⟨face, _, image⟩ := (coverage facet point).mp member
    exact ⟨face, image⟩
  · rintro ⟨face, image⟩
    let facet := (body.entries[face.val]'face.isLt).1
    exact ⟨facet, (coverage facet point).mpr ⟨face, rfl, image⟩⟩

set_option genInjectivity false in
/-- A closed oriented polyhedral surface with independently specified exact physical facets.

The certificate uses the original oriented facet fans, global positions
and closed triangle incidence. Its metric is intrinsic and induced by
the original spatial edges. The physical facet regions are independent
of any common supporting half-space construction.
-/
public structure PreparedFacets (body : Description vertexCount facetCount)
    (regions : Fin facetCount → Vector3 Rational → Prop) where
  /-- The original facet cycles and oriented fan triangles satisfy their local plane conditions. -/
  oriented : ∀ facet, (body.facets facet).Oriented body.positions
  /-- The different original vertex labels have different original spatial positions. -/
  positionsSeparate : ∀ first second, body.SeparatesPositions first second
  /-- Each physical facet is exactly covered by its corresponding original triangle occurrences. -/
  coverage : body.FacetCoverage regions
  /-- The actual closed intrinsic manifold and metric assembled from those same original triangles. -/
  mesh : TriangulatedBoundary body

set_option genInjectivity false in
/-- The bounded inspection of original planar facets and their closed metric triangulation. -/
public inductive FacetPreparation (body : Description vertexCount facetCount)
    (regions : Fin facetCount → Vector3 Rational → Prop) where
  /-- An original indexed polygon fails its own local orientation conditions. -/
  | invalidFacet (facet : Fin facetCount) (violation : ¬ (body.facets facet).Oriented body.positions)
  /-- The two indexed original labels share a spatial position. -/
  | coincidentVertices (first second : Fin vertexCount) (violation : ¬ body.SeparatesPositions first second)
  /-- The retained original fan, incidence or metric inspection failed with its typed reason. -/
  | invalidMesh (actual : TriangulatedBoundary.Preparation body) (violation : ¬ actual.Accepted)
  /-- The actual original facet surface is ready for intrinsic observations. -/
  | ready (saved : PreparedFacets body regions)

/-- Prepare the original rational polyhedral facets from their independently certified physical coverage.

Each facet's orientation and the original vertex separation are checked.
The same intrinsic triangulation checker used for supporting facets
builds the closed manifold and metric from the original spatial edges.
-/
@[expose] public def Description.prepareFacets (body : Description vertexCount facetCount)
    {regions : Fin facetCount → Vector3 Rational → Prop} (coverage : body.FacetCoverage regions) :
    FacetPreparation body regions :=
  match Purelib.Data.Fin.Check.check (fun facet => (body.facets facet).Oriented body.positions) with
  | .invalid facet violation => .invalidFacet facet violation
  | .valid oriented =>
    body.checkPositions (fun positionsSeparate => by
      cases TriangulatedBoundary.prepare body with
      | ready mesh => exact .ready ⟨oriented, positionsSeparate, coverage, mesh⟩
      | empty violation => exact .invalidMesh (.empty violation) id
      | openEdges violation => exact .invalidMesh (.openEdges violation) id
      | repeatedFace face violation => exact .invalidMesh (.repeatedFace face violation) id
      | invalidTopology gluing orders result violation =>
        exact .invalidMesh (.invalidTopology gluing orders result violation) id
      | degenerateFace face violation => exact .invalidMesh (.degenerateFace face violation) id)
      (fun first second violation => .coincidentVertices first second violation)

namespace Prepared

variable {body : Description vertexCount facetCount}

/-- Read the same prepared intrinsic triangulation under its original facet fan owner. -/
@[expose] public def triangulated (saved : Prepared body) : TriangulatedBoundary body :=
  ⟨saved.nonempty, saved.closed, saved.gluing, saved.orders, saved.surface, saved.charts,
    saved.realization, saved.realization_eq⟩

/-- The original rational half-space boundary equals the union of the same retained original fan triangles. -/
public theorem boundary_iff_triangle (saved : Prepared body) (point : Vector3 Rational) :
    body.Boundary point ↔
      ∃ face, TriangleContains body.positions (body.triangulation.faces face) point :=
  body.boundary_iff_triangle saved.valid saved.coverage point

/-- Each original vertex successor link is a cycle in the checked closed boundary. -/
public theorem link_closed (saved : Prepared body) (vertex : Fin vertexCount) :
    (saved.orders vertex).closed = true :=
  saved.triangulated.link_closed vertex

end Prepared

end Purelib.Geometry.Space.Polytope
