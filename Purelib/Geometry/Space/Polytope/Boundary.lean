module

public import Purelib.Geometry.Space.Face.Chart
public import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement
public import Purelib.Topology.Mesh.EdgeCancellation
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Data.Vector.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Rational supporting facets and their original boundary fans -/

namespace Purelib.Geometry.Space.Polytope

open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List

variable {vertexCount facetCount : Nat}

/-- The three-dimensional point with the original triangle's two affine coordinates.

The first spatial vertex and both displacements come from the same global
vertex bank. This is the unit triangle chart used by the intrinsic Gram metric.
-/
@[expose] public def trianglePoint (positions : VectorData (Vector3 Rational) vertexCount)
    (triangle : Stokes.OrientedTriangle vertexCount) (first second : Rational) : Vector3 Rational :=
  let origin := positions triangle.first
  Vector3.add origin (Face.Chart.coordinates
    (Vector3.displacement origin (positions triangle.second))
    (Vector3.displacement origin (positions triangle.third)) ⟨first, second⟩)

/-- A point in the actual spatial triangle carries its original rational barycentric coordinates. -/
@[expose] public def TriangleContains (positions : VectorData (Vector3 Rational) vertexCount)
    (triangle : Stokes.OrientedTriangle vertexCount) (point : Vector3 Rational) : Prop :=
  ∃ first second : Rational, 0 ≤ first ∧ 0 ≤ second ∧ first + second ≤ 1 ∧
    point = trianglePoint positions triangle first second

set_option genInjectivity false in
/-- An original facet polygon with its outward normal and its cyclic vertex order.

The first three listed vertices ensure that the input has at least one fan
triangle. The orientation and supporting conditions are checked separately.
-/
public structure Facet (vertexCount : Nat) where
  /-- The original first polygon vertex, also used as the fan anchor. -/
  anchor : Fin vertexCount
  /-- The original vertex after the anchor. -/
  next : Fin vertexCount
  /-- The original third polygon vertex. -/
  third : Fin vertexCount
  /-- The remaining original vertices in their cyclic order. -/
  tail : List (Fin vertexCount)
  /-- The proposed outward normal of the original supporting plane. -/
  normal : Vector3 Rational

namespace Facet

/-- The complete original polygon vertex cycle, starting at its fan anchor. -/
@[expose] public def vertices (facet : Facet vertexCount) : List (Fin vertexCount) :=
  facet.anchor :: facet.next :: facet.third :: facet.tail

/-- Traverse the remaining consecutive original polygon edges, then close at its original anchor. -/
@[expose] public def cycleEdges (anchor previous : Fin vertexCount) : List (Fin vertexCount) →
    List (Stokes.OrientedEdge vertexCount)
  | [] => [⟨previous, anchor⟩]
  | next :: tail => ⟨previous, next⟩ :: cycleEdges anchor next tail

/-- The ordered original polygon edges, including the original closing edge. -/
@[expose] public def edges (facet : Facet vertexCount) : List (Stokes.OrientedEdge vertexCount) :=
  cycleEdges facet.anchor facet.anchor (facet.next :: facet.third :: facet.tail)

/-- Advance the original anchored fan once through every consecutive non-anchor vertex pair. -/
@[expose] public def fanFrom (anchor previous : Fin vertexCount) : List (Fin vertexCount) →
    List (Stokes.OrientedTriangle vertexCount)
  | [] => []
  | next :: tail => ⟨anchor, previous, next⟩ :: fanFrom anchor next tail

/-- The actual anchored triangulation of one original polygon facet. -/
@[expose] public def triangles (facet : Facet vertexCount) : List (Stokes.OrientedTriangle vertexCount) :=
  fanFrom facet.anchor facet.next (facet.third :: facet.tail)

/-- A triangular original facet produces its single displayed oriented triangle. -/
public theorem triangles_noTail (facet : Facet vertexCount) (noTail : facet.tail = []) :
    facet.triangles = [⟨facet.anchor, facet.next, facet.third⟩] := by
  unfold triangles
  rw [noTail]
  rfl

/-- The signed supporting-plane value in the original coordinates. -/
@[expose] public def planeValue (positions : VectorData (Vector3 Rational) vertexCount)
    (facet : Facet vertexCount) (point : Vector3 Rational) : Rational :=
  Vector3.dot facet.normal (Vector3.displacement (positions facet.anchor) point)

/-- The signed cross product of the two directions from the same original triangle vertex. -/
@[expose] public def triangleNormal (positions : VectorData (Vector3 Rational) vertexCount)
    (triangle : Stokes.OrientedTriangle vertexCount) : Vector3 Rational :=
  Vector3.cross (Vector3.displacement (positions triangle.first) (positions triangle.second))
    (Vector3.displacement (positions triangle.first) (positions triangle.third))

/-- The signed in-plane test of the original vertex against one directed polygon edge. -/
@[expose] public def edgeValue (positions : VectorData (Vector3 Rational) vertexCount)
    (facet : Facet vertexCount) (edge : Stokes.OrientedEdge vertexCount) (vertex : Fin vertexCount) : Rational :=
  Vector3.dot facet.normal (Vector3.cross
    (Vector3.displacement (positions edge.start) (positions edge.finish))
    (Vector3.displacement (positions edge.start) (positions vertex)))

/-- The finite conditions for one original outward, strictly convex supporting facet.

The original boundary vertices are coplanar, all displayed global vertices
are in the supporting half-space, and the original interior point is
strictly inside it. Each original edge supports all other facet vertices
on its left and every produced triangle has the outward orientation.
-/
@[expose] public def Valid (positions : VectorData (Vector3 Rational) vertexCount)
    (interior : Vector3 Rational) (facet : Facet vertexCount) : Prop :=
  (∀ vertex ∈ facet.vertices, facet.planeValue positions (positions vertex) = 0) ∧
  (∀ vertex, facet.planeValue positions (positions vertex) ≤ 0) ∧
  facet.planeValue positions interior < 0 ∧
  facet.vertices.Nodup ∧
  (∀ edge ∈ facet.edges, ∀ vertex ∈ facet.vertices,
    vertex ≠ edge.start → vertex ≠ edge.finish → 0 < facet.edgeValue positions edge vertex) ∧
  (∀ triangle ∈ facet.triangles, 0 < Vector3.dot facet.normal (triangleNormal positions triangle))

/-- Exact finite decision of the displayed plane, supporting, interior and orientation conditions. -/
public instance (positions : VectorData (Vector3 Rational) vertexCount) (interior : Vector3 Rational)
    (facet : Facet vertexCount) : Decidable (facet.Valid positions interior) := by
  let : DecidableEq (Fin vertexCount) := instDecidableEqFin vertexCount
  let : BEq (Fin vertexCount) := instBEqOfDecidableEq
  let : LawfulBEq (Fin vertexCount) :=
    { eq_of_beq := of_decide_eq_true, rfl := of_decide_eq_self_eq_true _ }
  unfold Valid
  infer_instance

/-- The original facet cycle and its oriented fan are planar with nondegenerate triangles.

Every displayed vertex is in the facet plane. Its vertex cycle has no
repetitions, and each original fan triangle has positive orientation
relative to that facet's displayed normal.
-/
@[expose] public def Oriented (positions : VectorData (Vector3 Rational) vertexCount)
    (facet : Facet vertexCount) : Prop :=
  (∀ vertex ∈ facet.vertices, facet.planeValue positions (positions vertex) = 0) ∧
    facet.vertices.Nodup ∧
    (∀ triangle ∈ facet.triangles, 0 < Vector3.dot facet.normal (triangleNormal positions triangle))

/-- Decide the local plane, cycle and oriented fan conditions on the same original facet. -/
public instance (positions : VectorData (Vector3 Rational) vertexCount) (facet : Facet vertexCount) :
    Decidable (facet.Oriented positions) := by
  let : DecidableEq (Fin vertexCount) := instDecidableEqFin vertexCount
  let : BEq (Fin vertexCount) := instBEqOfDecidableEq
  let : LawfulBEq (Fin vertexCount) :=
    { eq_of_beq := of_decide_eq_true, rfl := of_decide_eq_self_eq_true _ }
  unfold Oriented
  infer_instance

/-- The original supporting facet certificate supplies the local orientation conditions. -/
public theorem Valid.oriented {facet : Facet vertexCount}
    {positions : VectorData (Vector3 Rational) vertexCount} {interior : Vector3 Rational}
    (valid : facet.Valid positions interior) : facet.Oriented positions :=
  ⟨valid.1, valid.2.2.2.1, valid.2.2.2.2.2⟩

/-- Every actual anchored triangle reads its vertices from the same original list. -/
private theorem fan_vertices (anchor previous : Fin vertexCount) :
    ∀ (tail : List (Fin vertexCount)) (triangle : Stokes.OrientedTriangle vertexCount),
      triangle ∈ fanFrom anchor previous tail →
      triangle.first ∈ anchor :: previous :: tail ∧ triangle.second ∈ anchor :: previous :: tail ∧
        triangle.third ∈ anchor :: previous :: tail
  | [], _, member => nomatch member
  | next :: tail, triangle, member => by
      rcases Membership.mem_cons.mp member with same | later
      · cases same
        exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _),
          List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
      · have actual := fan_vertices anchor next tail triangle later
        have includeVertex (vertex : Fin vertexCount) (member : vertex ∈ anchor :: next :: tail) :
            vertex ∈ anchor :: previous :: next :: tail := by
          rcases Membership.mem_cons.mp member with same | member
          · exact Membership.mem_cons.mpr (.inl same)
          · exact List.Mem.tail _ (List.Mem.tail _ member)
        exact ⟨includeVertex _ actual.1, includeVertex _ actual.2.1, includeVertex _ actual.2.2⟩

/-- Every retained fan corner points to the same original facet vertex cycle. -/
public theorem triangles_vertices (facet : Facet vertexCount) {triangle : Stokes.OrientedTriangle vertexCount}
    (member : triangle ∈ facet.triangles) :
    triangle.first ∈ facet.vertices ∧ triangle.second ∈ facet.vertices ∧ triangle.third ∈ facet.vertices :=
  fan_vertices facet.anchor facet.next (facet.third :: facet.tail) triangle member

/-- The positive fan-orientation condition proves that its original two spatial edges are noncollinear. -/
public theorem Oriented.noncollinear {facet : Facet vertexCount}
    {positions : VectorData (Vector3 Rational) vertexCount}
    (oriented : facet.Oriented positions) {triangle : Stokes.OrientedTriangle vertexCount}
    (member : triangle ∈ facet.triangles) : triangleNormal positions triangle ≠ ⟨0, 0, 0⟩ := by
  intro zero
  have positive := oriented.2.2 triangle member
  rw [zero] at positive
  unfold Vector3.dot at positive
  have read : facet.normal.t * 0 + facet.normal.r * 0 + facet.normal.s * 0 = 0 := by ring1
  rw [read] at positive
  exact lt_irrefl _ positive

/-- The positive fan orientation in a supporting facet excludes collinear spatial edges. -/
public theorem triangle_noncollinear (facet : Facet vertexCount)
    {positions : VectorData (Vector3 Rational) vertexCount} {interior : Vector3 Rational}
    (valid : facet.Valid positions interior) {triangle : Stokes.OrientedTriangle vertexCount}
    (member : triangle ∈ facet.triangles) : triangleNormal positions triangle ≠ ⟨0, 0, 0⟩ :=
  valid.oriented.noncollinear member

/-- The supporting-plane value has the actual affine barycentric readback on the original triangle. -/
private theorem triangle_planeValue (facet : Facet vertexCount)
    (positions : VectorData (Vector3 Rational) vertexCount) (triangle : Stokes.OrientedTriangle vertexCount)
    (first second : Rational) :
    facet.planeValue positions (trianglePoint positions triangle first second) =
      (1 - first - second) * facet.planeValue positions (positions triangle.first) +
        first * facet.planeValue positions (positions triangle.second) +
        second * facet.planeValue positions (positions triangle.third) := by
  dsimp only [planeValue, trianglePoint, Face.Chart.coordinates, Vector3.dot, Vector3.displacement,
    Vector3.add, Vector3.scale]
  ring1

end Facet

set_option genInjectivity false in
/-- A rational polyhedral description by its original global vertices and oriented polygon facets.

The interior candidate is used to test the additional supporting
half-space conditions for the convex preparation.
-/
public structure Description (vertexCount facetCount : Nat) where
  /-- The original shared rational vertex labels. -/
  positions : VectorData (Vector3 Rational) vertexCount
  /-- The original oriented facet descriptions in their supplied order. -/
  facets : VectorData (Facet vertexCount) facetCount
  /-- A candidate strictly interior point of the represented half-space intersection. -/
  interior : Vector3 Rational

namespace Description

/-- Membership in all original closed supporting half-spaces. -/
@[expose] public def Contains (body : Description vertexCount facetCount) (point : Vector3 Rational) : Prop :=
  ∀ facet : Fin facetCount, (body.facets facet).planeValue body.positions point ≤ 0

/-- The represented boundary consists of inside points on an original supporting plane. -/
@[expose] public def Boundary (body : Description vertexCount facetCount) (point : Vector3 Rational) : Prop :=
  body.Contains point ∧ ∃ facet : Fin facetCount, (body.facets facet).planeValue body.positions point = 0

/-- Distinct original vertex labels describe distinct original rational spatial positions. -/
@[expose] public def SeparatesPositions (body : Description vertexCount facetCount) (first second : Fin vertexCount) :
    Prop :=
  first = second ∨ body.positions first ≠ body.positions second

/-- Decide whether the two original labels identify distinct positions. -/
public instance (body : Description vertexCount facetCount) (first second : Fin vertexCount) :
    Decidable (body.SeparatesPositions first second) := by
  unfold SeparatesPositions
  infer_instance

/-- Distinct facets use distinct supporting planes.

The first fan triangle of a valid facet has noncollinear vertices. At
least one of those three original vertices lies off the other plane.
-/
@[expose] public def SeparatesPlanes (body : Description vertexCount facetCount) (first second : Fin facetCount) :
    Prop :=
  let triangle := body.facets first
  let plane := body.facets second
  first = second ∨
    plane.planeValue body.positions (body.positions triangle.anchor) ≠ 0 ∨
    plane.planeValue body.positions (body.positions triangle.next) ≠ 0 ∨
    plane.planeValue body.positions (body.positions triangle.third) ≠ 0

/-- Decide separation of the original supporting planes at their actual facet vertices. -/
public instance (body : Description vertexCount facetCount) (first second : Fin facetCount) :
    Decidable (body.SeparatesPlanes first second) := by
  unfold SeparatesPlanes
  infer_instance

/-- The actual generated triangle occurrences with their original facet labels. -/
@[expose] public def entries (body : Description vertexCount facetCount) :
    List (Fin facetCount × Stokes.OrientedTriangle vertexCount) :=
  (List.ofFn (fun facet : Fin facetCount => facet)).flatMap fun facet =>
    (body.facets facet).triangles.map fun triangle => (facet, triangle)

/-- The generated triangle bank cancels the original directed edge occurrences. -/
@[expose] public def triangulation (body : Description vertexCount facetCount) :
    Stokes.Triangulation vertexCount body.entries.length :=
  let entries := body.entries
  EdgeCancellation.triangulateFaces fun index : Fin entries.length => entries[index.val]'index.isLt |>.2

/-- Read the original generated face directly from its retained facet and triangle occurrence. -/
public theorem triangulation_face (body : Description vertexCount facetCount) (index : Fin body.entries.length) :
    body.triangulation.faces index = (body.entries[index.val]'index.isLt).2 := by
  unfold triangulation
  exact EdgeCancellation.triangulateFaces_faces _ index

/-- Every generated triangle occurrence retains the same original facet and polygon fan. -/
public theorem entry_mem (body : Description vertexCount facetCount) (index : Fin body.entries.length) :
    (body.triangulation.faces index) ∈
      (body.facets (body.entries[index.val]'index.isLt).1).triangles := by
  have present : body.entries[index.val]'index.isLt ∈ body.entries := List.getElem_mem index.isLt
  rcases Flatten.mem_flatMap.mp present with ⟨facet, _, member⟩
  rcases Map.mem_map.mp member with ⟨triangle, fan, same⟩
  change (body.entries[index.val]'index.isLt).2 ∈ (body.facets (body.entries[index.val]'index.isLt).1).triangles
  rw [← same]
  exact fan

/-- An original facet fan triangle occurs with its same facet label in the generated face table. -/
public theorem face_of_mem (body : Description vertexCount facetCount)
    (facet : Fin facetCount) (triangle : Stokes.OrientedTriangle vertexCount)
    (member : triangle ∈ (body.facets facet).triangles) :
    ∃ index : Fin body.entries.length,
      (body.entries[index.val]'index.isLt).1 = facet ∧ body.triangulation.faces index = triangle := by
  have inEntries : (facet, triangle) ∈ body.entries :=
    Flatten.mem_flatMap.mpr ⟨facet, OfFn.Basic.mem_ofFn.mpr ⟨facet, rfl⟩,
      Map.mem_map.mpr ⟨triangle, member, rfl⟩⟩
  obtain ⟨ordinal, bound, same⟩ := Membership.getElem_of_mem inEntries
  let index : Fin body.entries.length := ⟨ordinal, bound⟩
  exact ⟨index, congrArg Prod.fst same,
    (body.triangulation_face index).trans (congrArg Prod.snd same)⟩

/-- Each original active supporting facet covers the corresponding part of the half-space boundary.

For every inside rational point on that supporting plane, an actual
generated triangle of the same original facet carries its barycentric
coordinates. The claim applies to every active facet at a shared point.
-/
@[expose] public def Coverage (body : Description vertexCount facetCount) : Prop :=
  ∀ point, body.Contains point → ∀ facet : Fin facetCount,
    (body.facets facet).planeValue body.positions point = 0 → ∃ index : Fin body.entries.length,
      (body.entries[index.val]'index.isLt).1 = facet ∧
        TriangleContains body.positions (body.triangulation.faces index) point

/-- Cover each active plane using its actual fan in the original facet positions.

The construction turns the supplied geometric triangle into its actual
bounded occurrence in the generated global bank. The original facet label
and the same rational barycentric witness are retained.
-/
public theorem Coverage.ofFacets (body : Description vertexCount facetCount)
    (covered : ∀ point, body.Contains point → ∀ facet : Fin facetCount,
      (body.facets facet).planeValue body.positions point = 0 →
      ∃ triangle ∈ (body.facets facet).triangles, TriangleContains body.positions triangle point) : body.Coverage := by
  intro point inside facet active
  obtain ⟨triangle, member, contained⟩ := covered point inside facet active
  obtain ⟨index, sameFacet, sameTriangle⟩ := body.face_of_mem facet triangle member
  exact ⟨index, sameFacet, sameTriangle.symm ▸ contained⟩

/-- The same triangle images cover exactly the represented half-space boundary. -/
public theorem boundary_iff_triangle (body : Description vertexCount facetCount)
    (valid : ∀ facet, (body.facets facet).Valid body.positions body.interior) (coverage : body.Coverage)
    (point : Vector3 Rational) :
    body.Boundary point ↔ ∃ index : Fin body.entries.length,
      TriangleContains body.positions (body.triangulation.faces index) point := by
  constructor
  · rintro ⟨inside, facet, active⟩
    obtain ⟨index, _, covered⟩ := coverage point inside facet active
    exact ⟨index, covered⟩
  · rintro ⟨index, first, second, firstNonneg, secondNonneg, weights, original⟩
    let facet := (body.entries[index.val]'index.isLt).1
    let triangle := body.triangulation.faces index
    have vertices := (body.facets facet).triangles_vertices (body.entry_mem index)
    constructor
    · intro support
      let plane := body.facets support
      rw [original, Facet.triangle_planeValue]
      have left : 0 ≤ 1 - first - second := by
        have rest := Arithmetic.sub_nonneg_direct weights
        exact rest.trans_eq (by ring1)
      have zero := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct ((valid support).2.1 triangle.first) left)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct ((valid support).2.1 triangle.second) firstNonneg))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct ((valid support).2.1 triangle.third) secondNonneg)
      exact zero.trans_eq (by ring1)
    · refine ⟨facet, ?_⟩
      rw [original, Facet.triangle_planeValue, (valid facet).1 triangle.first vertices.1,
        (valid facet).1 triangle.second vertices.2.1, (valid facet).1 triangle.third vertices.2.2]
      ring1

end Description

end Purelib.Geometry.Space.Polytope
