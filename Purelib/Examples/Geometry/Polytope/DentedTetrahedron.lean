module

public import Purelib.Geometry.Space.Polytope.Turning
import Purelib.Data.Vector.Basic

/-! # The six physical facets of a rational tetrahedron with an inward dent -/

namespace Purelib.Examples.Geometry.Polytope.DentedTetrahedron

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Space.Polytope
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon

/-- The four ordinary tetrahedron vertices and the inward point `(1/4,1/4,1/4)`. -/
public def positions : VectorData (Vector3 Rational) 5 :=
  .cons ⟨0, 0, 0⟩ (.cons ⟨1, 0, 0⟩ (.cons ⟨0, 1, 0⟩ (.cons ⟨0, 0, 1⟩
    (.cons ⟨1 / 4, 1 / 4, 1 / 4⟩ .nil))))

/-- Three inward faces replace the bottom triangle, and the three outer side faces keep their orientation. -/
private def triangle (face : Fin 6) : Stokes.OrientedTriangle 5 :=
  match face.val with
  | 0 => ⟨0, 2, 4⟩
  | 1 => ⟨2, 1, 4⟩
  | 2 => ⟨1, 0, 4⟩
  | 3 => ⟨0, 1, 3⟩
  | 4 => ⟨0, 3, 2⟩
  | _ => ⟨1, 2, 3⟩

/-- One original triangular facet with the spatial normal of its oriented vertices. -/
private def facet (face : Fin 6) : Facet 5 :=
  let row := triangle face
  ⟨row.first, row.second, row.third, [], Facet.triangleNormal positions row⟩

/-- The original dented body uses the six displayed facets and the same global spatial vertex labels. -/
public def body : Description 5 6 :=
  ⟨positions, vectorOfFn facet, ⟨1 / 8, 1 / 8, 1 / 2⟩⟩

/-- The independent physical regions of the six original triangles. -/
public def regions (face : Fin 6) (point : Vector3 Rational) : Prop :=
  TriangleContains positions (triangle face) point

/-- Each original physical region matches its actual generated fan occurrence. -/
public theorem coverage : body.FacetCoverage regions := by
  apply Description.FacetCoverage.ofTriangles
  intro face point
  have sameFacet : body.facets face = facet face := vectorOfFn_apply _ _
  have fan : (body.facets face).triangles = [triangle face] := by
    rw [sameFacet, Facet.triangles_noTail _ rfl]
    rfl
  rw [fan]
  constructor
  · intro member
    exact ⟨triangle face, List.Mem.head _, member⟩
  · rintro ⟨candidate, present, member⟩
    cases present with
    | head => exact member
    | tail _ impossible => nomatch impossible

/-- The vertex on an untouched original side lies strictly beyond the first dent facet's oriented plane. -/
public theorem positive_dent_plane :
    0 < (body.facets 0).planeValue body.positions (positions 1) := by
  change 0 < (facet 0).planeValue positions (positions 1)
  decide +kernel

/-- The displayed original vertex lies in the physical region of the untouched first outer facet. -/
public theorem original_outer_vertex : regions 3 (positions 1) := by
  refine ⟨1, 0, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

/-- The original facet union has a point outside the convex supporting-half-space description. -/
public theorem outside_supporting_intersection : (∃ face, regions face (positions 1)) ∧
    ¬ body.Contains (positions 1) :=
  ⟨⟨3, original_outer_vertex⟩, fun inside => lt_irrefl _ (positive_dent_plane.trans_le (inside 0))⟩

/-- Prepare the six oriented physical facets with their original closed incidence and induced metric. -/
public def preparation : FacetPreparation body regions := body.prepareFacets coverage

end Purelib.Examples.Geometry.Polytope.DentedTetrahedron
