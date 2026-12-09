module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Topology.Mesh.EdgeCancellation
open _root_.Purelib.Topology.Mesh renaming EdgeCancellation -> EdgeCancellation
open Purelib.Topology.Polygon
open Purelib.Topology.Polygon.Stokes

/-!
# Indexed quadrilaterals and their diagonal cancellation

Four ordered bounded vertices retain their two original oriented triangles,
shared diagonal and cyclic exterior boundary. The diagonal occurrences
cancel without any geometric embedding or choice of primitive values.
-/

public section

namespace Purelib.Topology.Mesh.IndexedQuadrilaterals

open Purelib.Topology.Polygon.Stokes (EdgeReordering OrientedEdge OrientedTriangle PrimitivePoint edgeArea_reverse
  edgeListArea pairedEdgeOccurrences triangleBoundaryArea triangleBoundaryArea_eq_wedgeArea triangleWedgeArea)

set_option genInjectivity false in
/-- Four ordered bounded vertices defining a quadrilateral subdivision.

The two triangles share the diagonal from the first vertex to the third; distinctness of the vertices is not required.
-/
structure IndexedQuadrilateral (count : Nat) where
  /-- The first bounded vertex in the boundary order. -/ first : Fin count
  /-- The second bounded vertex in the boundary order. -/ second : Fin count
  /-- The third bounded vertex in the boundary order. -/ third : Fin count
  /-- The fourth bounded vertex in the boundary order. -/ fourth : Fin count

constructive_injectivity IndexedQuadrilateral

namespace IndexedQuadrilateral

open Purelib.Data.List
open Purelib.Topology.Mesh
variable {count : Nat}

section
open Purelib.Topology.Mesh
/-- The oriented triangle on the first, second and third vertices. -/
@[expose] def firstTriangle (quad : IndexedQuadrilateral count) : Stokes.OrientedTriangle count :=
  ⟨quad.first, quad.second, quad.third⟩
/-- The oriented triangle on the first, third and fourth vertices. -/
@[expose] def secondTriangle (quad : IndexedQuadrilateral count) : Stokes.OrientedTriangle count
  := ⟨quad.first, quad.third, quad.fourth⟩

/-- Select one of the two original oriented triangles by its bounded face index. -/
@[expose] def face (quad : IndexedQuadrilateral count) (index : Fin 2) : Stokes.OrientedTriangle count :=
  if index.val = 0 then quad.firstTriangle else quad.secondTriangle

/-- The first bounded face index selects the original lower triangle. -/
theorem face_zero (quad : IndexedQuadrilateral count) : quad.face 0 = quad.firstTriangle := rfl

/-- The second bounded face index selects the original upper triangle. -/
theorem face_one (quad : IndexedQuadrilateral count) : quad.face 1 = quad.secondTriangle := rfl

/-- The four original oriented faces of two ordered quadrilaterals in one bounded face bank.

The first two indices retain the first quadrilateral's face order. The
last two retain the second's, without changing either original vertex bank.
-/
@[expose] def pairedFaces (first second : IndexedQuadrilateral count) (index : Fin 4) :
    Stokes.OrientedTriangle count :=
  if lower : index.val < 2 then first.face ⟨index.val, lower⟩
  else second.face ⟨index.val - 2, by have bounded := index.isLt; omega0⟩

/-- The ordered pair of triangles in the quadrilateral subdivision. -/
@[expose] def triangles (quad : IndexedQuadrilateral count) : List (Stokes.OrientedTriangle count)
  := [quad.firstTriangle, quad.secondTriangle]

/-- The four oriented exterior sides in their cyclic order. -/
@[expose] def boundary (quad : IndexedQuadrilateral count) : List (Stokes.OrientedEdge count) :=
  [⟨quad.first, quad.second⟩, ⟨quad.second, quad.third⟩, ⟨quad.third, quad.fourth⟩, ⟨quad.fourth, quad.first⟩]

/-- The original cyclic boundary retains exactly its four ordered side occurrences. -/
theorem boundary_length (quad : IndexedQuadrilateral count) : quad.boundary.length = 4 := rfl

/-- Read one bounded side from the same original cyclic boundary list.

The original quadrilateral stays an input, and the bounded position reads
its actual side occurrence rather than a separately reconstructed edge.
-/
@[expose] def boundaryEdge (quad : IndexedQuadrilateral count) (side : Fin 4) : Stokes.OrientedEdge count :=
  quad.boundary[side.val]'(by rewrite [quad.boundary_length]; exact side.isLt)

/-- The shared diagonal oriented from the third vertex to the first. -/
@[expose] def diagonal (quad : IndexedQuadrilateral count) : Stokes.OrientedEdge count :=
  ⟨quad.third, quad.first⟩

/-- Move the two diagonal occurrences past the last two exterior sides. -/
theorem incidence (quad : IndexedQuadrilateral count) :
    Stokes.EdgeReordering (quad.triangles.flatMap OrientedTriangle.boundary)
      (quad.boundary ++ Stokes.pairedEdgeOccurrences [quad.diagonal]) := by
  refine .cons ⟨quad.first, quad.second⟩ (.cons ⟨quad.second, quad.third⟩ ?_)
  exact EdgeReordering.append_swap [quad.diagonal, quad.diagonal.reverse]
    [⟨quad.third, quad.fourth⟩, ⟨quad.fourth, quad.first⟩] []

end

open Purelib.Topology.Mesh in
open Purelib.Topology.Mesh.IndexedQuadrilaterals in
/-- The two triangle wedge areas sum to the quadrilateral boundary area.

The equality holds for arbitrary primitive values at the indexed vertices; the two diagonal contributions cancel with
opposite orientations. -/
theorem wedge_eq_boundary (quad : IndexedQuadrilateral count) (primitive : Fin count →
  Stokes.PrimitivePoint) :
    Stokes.triangleWedgeArea (primitive quad.first) (primitive quad.second) (primitive quad.third) +
      Stokes.triangleWedgeArea (primitive quad.first) (primitive quad.third) (primitive quad.fourth) =
      Stokes.edgeListArea primitive quad.boundary := by
  rw [← Stokes.triangleBoundaryArea_eq_wedgeArea, ← Stokes.triangleBoundaryArea_eq_wedgeArea]
  simp only [Stokes.triangleBoundaryArea, boundary, Stokes.edgeListArea]
  rw [Stokes.edgeArea_reverse (primitive quad.third) (primitive quad.first)]
  ring1

/-- Retain a triangle as four cyclic sides with its original first vertex repeated at the collapsed side. -/
@[expose] def ofTriangle {count : Nat} (triangle : Stokes.OrientedTriangle count) :
    IndexedQuadrilateral count :=
  ⟨triangle.first, triangle.second, triangle.third, triangle.first⟩

/-- The first three original sides are the triangle boundary and the last side is its separately retained zero edge. -/
theorem ofTriangle_boundary {count : Nat} (triangle : Stokes.OrientedTriangle count) :
    (ofTriangle triangle).boundary = triangle.boundary ++ [⟨triangle.first, triangle.first⟩] := rfl

/-- The fourth original occurrence has the repeated first vertex as both oriented endpoints. -/
theorem ofTriangle_collapsed {count : Nat} (triangle : Stokes.OrientedTriangle count) :
    (ofTriangle triangle).boundaryEdge 3 = ⟨triangle.first, triangle.first⟩ := rfl

end IndexedQuadrilateral

end Purelib.Topology.Mesh.IndexedQuadrilaterals
