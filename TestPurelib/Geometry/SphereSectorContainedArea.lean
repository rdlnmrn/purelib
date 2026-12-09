module

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedArea
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import checks for the original boundary and exposed area folds. -/

namespace TestPurelib.Geometry.SphereSectorContainedArea

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- A positive triangle whose boundary contains two sides of the unit box. -/
private abbrev triangle : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- The same triangle with reversed orientation and its own original indices. -/
private abbrev reversed : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩⟩

private theorem corners : ∀ i : Fin 4, FaceContains triangle (Chain.point (Corners.sideStart Box.unit i)) := by
  intro i
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => Fin.cases ?_
    (fun c => Fin.cases ?_ (fun empty => Fin.elim0 empty) c) b) a) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 1 / 2, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1 / 2, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 0, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩

private theorem reversedCorners : ∀ i : Fin 4, FaceContains reversed (Chain.point (Corners.sideStart Box.unit i)) := by
  intro i
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => Fin.cases ?_
    (fun c => Fin.cases ?_ (fun empty => Fin.elim0 empty) c) b) a) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 0, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1 / 2, 1 / 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 2, 1 / 2, 0, by decide, by decide, by decide, by decide, by decide⟩

/-- The original signed areas have opposite strict signs. -/
example : 0 < coordinateTriangleArea triangle.first triangle.second triangle.third ∧
    coordinateTriangleArea reversed.first reversed.second reversed.third < 0 := ⟨by decide, by decide⟩

/-- The top right box corner lies on the original triangle's diagonal. -/
example : (Corners.sideStart Box.unit 2).re + (Corners.sideStart Box.unit 2).im = 2 ∧
    triangle.second.re + triangle.second.im = 2 ∧ triangle.third.re + triangle.third.im = 2 :=
  ⟨by decide, by decide, by decide⟩

/-- The positive tie case has the signed bottom cut of the combined original banks. -/
example :
    let work := filteredIncidence Box.unit triangle
    supportedScalarCutSum Box.unit 0
      (sideScalar 0 (cornerSidePoint Box.unit 0 (boxLineSequence Box.unit triangle).leaves))
      (work.boundarySides ++ work.exposedSides) = 1 :=
  ((filteredIncidence Box.unit triangle).contained_original_signed_cut
    ⟨by decide, by decide⟩ corners 0 1 (by decide)).1 (by decide)

/-- The reverse tie case has the opposite signed bottom cut on its own banks. -/
example :
    let work := filteredIncidence Box.unit reversed
    supportedScalarCutSum Box.unit 0
      (sideScalar 0 (cornerSidePoint Box.unit 0 (boxLineSequence Box.unit reversed).leaves))
      (work.boundarySides ++ work.exposedSides) = -1 :=
  ((filteredIncidence Box.unit reversed).contained_original_signed_cut
    ⟨by decide, by decide⟩ reversedCorners 0 1 (by decide)).2 (by decide)

/-- The positive tie case keeps its original boundary contribution. -/
example :
    cellArea Box.unit triangle =
      CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices (boxLineSequence Box.unit triangle).leaves))
        ((filteredIncidence Box.unit triangle).boundarySides.map (edge cornerIndex)) +
      (filteredIncidence Box.unit triangle).sideArea :=
  (filteredIncidence Box.unit triangle).cellArea_eq_boundary_add_sideArea ⟨by decide, by decide⟩

/-- The reversed tie case uses the reversed triangle's retained occurrences. -/
example :
    cellArea Box.unit reversed =
      CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt
        (CoordinateTriangulation.triangleVertices (boxLineSequence Box.unit reversed).leaves))
        ((filteredIncidence Box.unit reversed).boundarySides.map (edge cornerIndex)) +
      (filteredIncidence Box.unit reversed).sideArea :=
  (filteredIncidence Box.unit reversed).cellArea_eq_boundary_add_sideArea ⟨by decide, by decide⟩

end TestPurelib.Geometry.SphereSectorContainedArea
