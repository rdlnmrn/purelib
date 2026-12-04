module

public import Purelib.Examples.Geometry.Polytope.Cube
-- Read the original exact cube fan and reuse its original supporting-plane proofs.
-- Read the original finite fan for the alternative boundary and intrinsic preparation.
import Purelib.Geometry.Space.Polytope.Boundary
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The other diagonal on the original cube's lower square -/

namespace Purelib.Examples.Geometry.Polytope.Cube.Diagonal

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space.Polytope
open Purelib.Geometry.Space
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon

/-- Start the original outward lower-square cycle at its next vertex. -/
@[expose] public def bottom : Facet 8 := ⟨2, 3, 1, [0], (Cube.facet 0).normal⟩

/-- The original cube with the other diagonal in its first square facet. -/
@[expose] public def body : Description 8 6 :=
  ⟨Cube.body.positions, vectorOfFn fun face => if face = 0 then bottom else Cube.body.facets face,
    Cube.body.interior⟩

/-- Only the selected square changes its fan anchor. -/
private theorem other_facet (face : Fin 6) (different : face ≠ 0) :
    body.facets face = Cube.body.facets face :=
  (vectorOfFn_apply (fun index => if index = 0 then bottom else Cube.body.facets index) face).trans
    (ite_eq_right different)

/-- The first square has the two actual triangles formed by the other diagonal. -/
public theorem bottom_faces :
    (body.facets 0).triangles = ([⟨2, 3, 1⟩, ⟨2, 1, 0⟩] : List (Stokes.OrientedTriangle 8)) := (rfl)

/-- Each original supporting half-space is unchanged by the new fan anchor. -/
private theorem planeValue_eq (face : Fin 6) (point : Vector3 Rational) :
    (body.facets face).planeValue body.positions point =
      (Cube.body.facets face).planeValue Cube.body.positions point := by
  by_cases selected : face = 0
  · subst face
    change 0 * (point.t - 0) + 0 * (point.r - 1) + (-1) * (point.s - 0) =
      0 * (point.t - 0) + 0 * (point.r - 0) + (-1) * (point.s - 0)
    ring0
  · exact congrArg (fun facet : Facet 8 => facet.planeValue Cube.body.positions point)
      (other_facet face selected)

/-- The supported spatial region and its boundary are the original cube. -/
public theorem boundary_iff (point : Vector3 Rational) : body.Boundary point ↔ Cube.body.Boundary point := by
  constructor
  · rintro ⟨inside, face, active⟩
    exact ⟨fun index => (planeValue_eq index point) ▸ inside index, face,
      (planeValue_eq face point).symm.trans active⟩
  · rintro ⟨inside, face, active⟩
    exact ⟨fun index => (planeValue_eq index point).symm ▸ inside index, face,
      (planeValue_eq face point).trans active⟩

/-- The actual triangle on the high side of the new diagonal reads its original spatial point. -/
private theorem first_read (x y : Rational) :
    trianglePoint body.positions ⟨2, 3, 1⟩ (x + y - 1) (1 - y) = ⟨x, y, 0⟩ := by
  apply Vector3.ext
  · change 0 + ((x + y - 1) * (1 - 0) + (1 - y) * (1 - 0)) = x
    ring0
  · change 1 + ((x + y - 1) * (1 - 1) + (1 - y) * (0 - 1)) = y
    ring0
  · change 0 + ((x + y - 1) * (0 - 0) + (1 - y) * (0 - 0)) = (0 : Rational)
    ring0

/-- The actual triangle on the low side of the new diagonal reads its original spatial point. -/
private theorem second_read (x y : Rational) :
    trianglePoint body.positions ⟨2, 1, 0⟩ x (1 - (x + y)) = ⟨x, y, 0⟩ := by
  apply Vector3.ext
  · change 0 + (x * (1 - 0) + (1 - (x + y)) * (0 - 0)) = x
    ring0
  · change 1 + (x * (0 - 1) + (1 - (x + y)) * (0 - 1)) = y
    ring0
  · change 0 + (x * (0 - 0) + (1 - (x + y)) * (0 - 0)) = (0 : Rational)
    ring0

/-- Both new triangles cover their original supporting square, including their shared diagonal. -/
private theorem bottom_coverage (point : Vector3 Rational) (inside : Cube.body.Contains point)
    (active : (Cube.body.facets 0).planeValue Cube.body.positions point = 0) :
    ∃ face ∈ (body.facets 0).triangles, TriangleContains body.positions face point := by
  obtain ⟨px, py, _⟩ := Cube.inside_coordinates point inside
  have original : (⟨point.t, point.r, 0⟩ : Vector3 Rational) = point := Cube.onPlane_eq 0 point active
  by_cases high : 1 ≤ point.t + point.r
  · refine ⟨⟨2, 3, 1⟩, by rw [bottom_faces]; exact List.Mem.head _, point.t + point.r - 1,
      1 - point.r, Arithmetic.sub_nonneg_direct high, Arithmetic.sub_nonneg_direct py.2, ?_,
      original.symm.trans (first_read point.t point.r).symm⟩
    rw [show point.t + point.r - 1 + (1 - point.r) = point.t by ring0]
    exact px.2
  · refine ⟨⟨2, 1, 0⟩, by rw [bottom_faces]; exact List.Mem.tail _ (List.Mem.head _), point.t,
      1 - (point.t + point.r), px.1, Arithmetic.sub_nonneg_direct (Arithmetic.lt_of_not_ge_direct high).le, ?_,
      original.symm.trans (second_read point.t point.r).symm⟩
    have same : point.t + (1 - (point.t + point.r)) = 1 - point.r := by ring0
    rw [same]
    exact (Arithmetic.sub_le_sub_left_direct py.1 1).trans_eq (by ring0)

/-- The new fan keeps complete exact coverage of the original six supporting squares. -/
public theorem coverage : body.Coverage := by
  apply Description.Coverage.ofFacets
  intro point inside face active
  have originalActive := (planeValue_eq face point).symm.trans active
  have original : Cube.body.Contains point := fun index => (planeValue_eq index point) ▸ inside index
  by_cases selected : face = 0
  · subst face
    exact bottom_coverage point original originalActive
  · obtain ⟨index, sameFacet, image⟩ := Cube.coverage point original face originalActive
    have inherited : Cube.body.triangulation.faces index ∈ (Cube.body.facets face).triangles :=
      sameFacet ▸ Cube.body.entry_mem index
    exact ⟨Cube.body.triangulation.faces index, (other_facet face selected).symm ▸ inherited, image⟩

/-- The same convex and manifold checker accepts the alternative fan. -/
public theorem accepted : (body.prepare coverage).Accepted := by decide +kernel

/-- The checked spatial cube obtained from the alternate original diagonal. -/
@[expose] public def prepared : Prepared body := (body.prepare coverage).value accepted

/-- The original spatial edge Gram determinants stay one after the flip. -/
private theorem parameters : ∀ face, (Spatial.inputs prepared.charts face).form.determinant = 1 := by decide +kernel

/-- The alternate actual corner bank uses the same determinant-one parameter. -/
public def common : CommonParameter prepared.realization.bank 1 := CommonParameter.ofConstant (by decide) parameters

/-- The indexed original diagonal joins original vertices three and zero. -/
@[expose] public def sourceDiagonal : Fin Cube.body.triangulation.internalEdges.length := ⟨2, by decide +kernel⟩

/-- The indexed alternate diagonal joins original vertices one and two. -/
@[expose] public def targetDiagonal : Fin body.triangulation.internalEdges.length := ⟨2, by decide +kernel⟩

/-- The two fans contain their actual distinct original diagonal cells. -/
public theorem diagonals :
    (⟨3, 0⟩ : Stokes.OrientedEdge 8) ∈ Cube.body.triangulation.internalEdges ∧
      (⟨1, 2⟩ : Stokes.OrientedEdge 8) ∈ body.triangulation.internalEdges :=
  ⟨List.getElem_mem sourceDiagonal.isLt, List.getElem_mem targetDiagonal.isLt⟩

end Purelib.Examples.Geometry.Polytope.Cube.Diagonal
