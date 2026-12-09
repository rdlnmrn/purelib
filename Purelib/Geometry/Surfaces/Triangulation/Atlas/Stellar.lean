module

public import Purelib.Geometry.Surfaces.Atlas
public import Purelib.Geometry.Triangles.InteriorPoint
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Topology.Surface.Triangulation.Insertion.Link
public import Purelib.Topology.Surface.Triangulation.Subdivision
public import Purelib.Data.Vector.Basic
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order.Arithmetic
-- Read the equal-weight fields of the retained original centroid.
import Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap
import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Tactic.Ring

/-!
# Stellar meshes of rational parameter triangles

Each insertion preserves all existing edge traces and subdivides one
parameter triangle into three positively oriented closed triangles. The
vertices are in the original chart coordinates of each cell.
-/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData

set_option genInjectivity false in
/-- The ordered vertices of a positively oriented rational parameter triangle. -/
public structure Triangle where
  /-- The first original parameter vertex. -/
  first : Point Rational
  /-- The second original parameter vertex. -/
  second : Point Rational
  /-- The third original parameter vertex. -/
  third : Point Rational
  /-- The signed area factor, in the specified vertex order, is positive. -/
  positive : 0 < Determinant.positionDeterminant (Vector.displacement first second)
    (Vector.displacement first third)

namespace Triangle

/-- Read the parameter vertex at its oriented cyclic position. -/
@[expose] public def vertex (triangle : Triangle) (position : Fin 3) : Point Rational :=
  if position.val = 0 then triangle.first else if position.val = 1 then triangle.second else triangle.third

/-- The original triangle's closed barycentric domain. -/
public abbrev Contains (triangle : Triangle) (point : Point Rational) : Prop :=
  LiesOnTriangle point triangle.first triangle.second triangle.third

/-- The strictly positive barycentric interior of the original triangle. -/
public abbrev StrictContains (triangle : Triangle) (point : Point Rational) : Prop :=
  ∃ interior : InteriorPoint triangle.first triangle.second triangle.third, interior.point = point

/-- The point on the actual oriented edge at the specified rational time. -/
@[expose] public def edge (triangle : Triangle) (position : Fin 3) (time : Rational) : Point Rational :=
  Affine.affineCombination (1 - time) (triangle.vertex position) time
    (triangle.vertex (Corner.nextPosition position))

/-- Every ordered vertex belongs to the closed parameter triangle. -/
public theorem vertex_contains (triangle : Triangle) (position : Fin 3) :
    triangle.Contains (triangle.vertex position) := by
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl
  · exact LiesOnTriangle.ofWeights _ _ _ _ 1 0 0 (by decide) (by decide) (by decide)
      (by decide) (by
        change Affine.affineCombinationThree 1 triangle.first 0 triangle.second 0 triangle.third = triangle.first
        apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1)
  · exact LiesOnTriangle.ofWeights _ _ _ _ 0 1 0 (by decide) (by decide) (by decide)
      (by decide) (by
        change Affine.affineCombinationThree 0 triangle.first 1 triangle.second 0 triangle.third = triangle.second
        apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1)
  · exact LiesOnTriangle.ofWeights _ _ _ _ 0 0 1 (by decide) (by decide) (by decide)
      (by decide) (by
        change Affine.affineCombinationThree 0 triangle.first 0 triangle.second 1 triangle.third = triangle.third
        apply Point.ext <;> dsimp only [Affine.affineCombinationThree] <;> ring1)

/-- The entire unit-time oriented edge belongs to the closed parameter triangle. -/
public theorem edge_contains (triangle : Triangle) (position : Fin 3) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : triangle.Contains (triangle.edge position time) :=
  LiesOnTriangle.segment time lower upper (triangle.vertex_contains position)
    (triangle.vertex_contains (Corner.nextPosition position))

/-- Read the positively oriented child on the selected original edge and retained interior point. -/
@[expose] public def child (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third) (index : Fin 3) : Triangle where
  first := triangle.vertex index
  second := triangle.vertex (Corner.nextPosition index)
  third := center.point
  positive := by
    have positive := center.oriented triangle.positive
    rcases Purelib.Data.Fin.Cases.three index with rfl | rfl | rfl
    · exact positive.1
    · exact positive.2.1
    · exact positive.2.2

/-- The actual child uses the same old edge with the same unit-time parameter. -/
public theorem child_edge (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third) (index : Fin 3) (time : Rational) :
    (triangle.child center index).edge 0 time = triangle.edge index time := rfl

/-- Original triangle containment holds on every closed child. -/
public theorem child_contains (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third)
    (index : Fin 3) (point : Point Rational) (inside : (triangle.child center index).Contains point) :
    triangle.Contains point :=
  inside.trans (triangle.vertex_contains index) (triangle.vertex_contains (Corner.nextPosition index))
    center.contains

/-- Adopt the child interior in the original interior point's numbering. -/
private theorem asChildInterior (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third) (index : Fin 3)
    (interior : InteriorPoint (triangle.child center index).first (triangle.child center index).second
      (triangle.child center index).third) : ∃ child : center.ChildInterior index, child.point = interior.point := by
  rcases Purelib.Data.Fin.Cases.three index with rfl | rfl | rfl <;> exact ⟨interior, rfl⟩

/-- Transport strict containment from any child to its positively oriented original triangle. -/
public theorem child_strict (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third) (index : Fin 3)
    (point : Point Rational) (inside : (triangle.child center index).StrictContains point) :
    triangle.StrictContains point := by
  obtain ⟨interior, image⟩ := inside
  obtain ⟨child, same⟩ := asChildInterior triangle center index interior
  obtain ⟨original, reading⟩ := center.strict_child_contains index child
  exact ⟨original, reading.trans (same.trans image)⟩

/-- Distinct exact children of a positive triangle have disjoint strict interiors. -/
public theorem child_strict_unique (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third) (first last : Fin 3)
    (point : Point Rational) (insideFirst : (triangle.child center first).StrictContains point)
    (insideLast : (triangle.child center last).StrictContains point) : first = last := by
  obtain ⟨firstInterior, firstImage⟩ := insideFirst
  obtain ⟨lastInterior, lastImage⟩ := insideLast
  obtain ⟨firstChild, firstSame⟩ := asChildInterior triangle center first firstInterior
  obtain ⟨lastChild, lastSame⟩ := asChildInterior triangle center last lastInterior
  exact center.strict_children_unique first last firstChild lastChild triangle.positive.ne'
    ((firstSame.trans firstImage).trans (lastSame.trans lastImage).symm)

/-- Adjacent children use opposite clocks on the actually shared new radial edge. -/
public theorem child_radial (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third) (index : Fin 3) (time : Rational) :
    (triangle.child center index).edge 1 time =
      (triangle.child center (Corner.nextPosition index)).edge 2 (1 - time) := by
  change Affine.affineCombination (1 - time) (triangle.vertex (Corner.nextPosition index)) time center.point =
    Affine.affineCombination (1 - (1 - time)) center.point (1 - time) (triangle.vertex (Corner.nextPosition index))
  apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- The selected child index is computed from the original point's rational barycentric coordinates.

The input is a closed member of the given triangle. The signed-area quotients
are read from its original vertices. On shared edges the existing ratio
selector gives the same deterministic tie rule as interior-point insertion.
-/
public def locateChild (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third)
    (point : Point Rational) (inside : triangle.Contains point) :
    { index : Fin 3 // (triangle.child center index).Contains point } := by
  have nonzero : side triangle.third triangle.first triangle.second ≠ 0 := triangle.positive.ne'
  have valid := LiesOnTriangle.candidate_valid point triangle.first triangle.second triangle.third nonzero inside
  dsimp only at valid
  let located := center.locate point
    (side point triangle.second triangle.third / side triangle.third triangle.first triangle.second)
    (side point triangle.third triangle.first / side triangle.third triangle.first triangle.second)
    (side point triangle.first triangle.second / side triangle.third triangle.first triangle.second)
    valid.1 valid.2.1 valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2
  refine ⟨located.val, ?_⟩
  have childInside := located.property
  generalize located.val = index at childInside ⊢
  rcases Purelib.Data.Fin.Cases.three index with rfl | rfl | rfl <;> exact childInside

/-- The original equal-weight rational interior point of this parameter triangle. -/
public def centroid (triangle : Triangle) : InteriorPoint triangle.first triangle.second triangle.third :=
  BoxRefinement.StrictOverlap.centroid triangle.first triangle.second triangle.third

/-- The retained original centroid has equal barycentric weights. -/
public theorem centroid_weights (triangle : Triangle) :
    triangle.centroid.firstWeight = 1 / 3 ∧ triangle.centroid.secondWeight = 1 / 3 ∧
      triangle.centroid.thirdWeight = 1 / 3 := ⟨rfl, rfl, rfl⟩

end Triangle

universe u v

set_option genInjectivity false in
/-- The original checked charts, with their exact observation values.

The observations may have a different dependent type on each original face.
A restriction only changes which parameter points are admitted. It continues
to use the original forward map, inverse and observation value.
-/
public structure Charts (faces : Nat) (Ambient : Type u) (Observation : Fin faces → Type v) where
  /-- The ordered original parameter triangle of every face. -/
  triangles : Fin faces → Triangle
  /-- The original physical position map of each face. -/
  position : Fin faces → Point Rational → Ambient
  /-- The original physical inverse of each face. -/
  coordinates : Fin faces → Ambient → Point Rational
  /-- Each original chart's specified physical region. -/
  regions : Fin faces → Ambient → Prop
  /-- The supplied chart laws on the complete original triangles. -/
  chart : ∀ face, Chart (position face) (coordinates face) (triangles face).Contains (regions face)
  /-- The retained original observations, such as a metric field and its evaluation caches. -/
  observed : ∀ face, Observation face

namespace Mesh

set_option genInjectivity false in
/-- Retained paired outgoing-edge clock and its unit-interval, endpoint and physical-agreement laws. -/
public structure SeamClock {rootFaces vertices faces : Nat} {Ambient : Type u}
    {Observation : Fin rootFaces → Type v} (charts : Charts rootFaces Ambient Observation)
    {owner : Stokes.Triangulation vertices faces} {gluing : Gluing owner}
    {orders : VectorData (LinkOrder owner) vertices} (surface : Manifold gluing orders)
    (source : Fin faces → Fin rootFaces) (triangles : Fin faces → Triangle) where
  /-- The exact outgoing-edge clock to its mate, where there is a mate. -/
  clock : Corner owner → Rational → Rational
  /-- A unit-time paired edge stays at unit time in the opposite occurrence. -/
  bounds : ∀ first last, surface.incidence.mate first = some last →
    ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ clock first time ∧ clock first time ≤ 1
  /-- The start and end of the outgoing edge meet the opposed endpoint of its mate. -/
  endpoints : ∀ first last, surface.incidence.mate first = some last →
    clock first 0 = 1 ∧ clock first 1 = 0
  /-- The two occurrences meet at exactly the same original physical image. -/
  agrees : ∀ first last, surface.incidence.mate first = some last →
    ∀ time, 0 ≤ time → time ≤ 1 →
      charts.position (source first.face) ((triangles first.face).edge first.position time) =
        charts.position (source last.face) ((triangles last.face).edge last.position (clock first time))

set_option genInjectivity false in
/-- Retained cell containment, strict interior disjointness and executable chart locator. -/
public structure Coverage {rootFaces faces : Nat} {Ambient : Type u}
    {Observation : Fin rootFaces → Type v} (charts : Charts rootFaces Ambient Observation)
    (source : Fin faces → Fin rootFaces) (triangles : Fin faces → Triangle) where
  /-- Each cell is contained in its original uninterrupted chart domain. -/
  contained : ∀ face point, (triangles face).Contains point → (charts.triangles (source face)).Contains point
  /-- A point in the strict interiors of two cells of one original chart identifies the same cell. -/
  strict_unique : ∀ first last point, source first = source last →
    (triangles first).StrictContains point → (triangles last).StrictContains point → first = last
  /-- The executable locator retains the original chart and its input coordinate. -/
  locate : ∀ face point, (charts.triangles face).Contains point →
    { cell : Fin faces // source cell = face ∧ (triangles cell).Contains point }

end Mesh

set_option genInjectivity false in
/-- A checked finite mesh restricted from one family of original charts.

The current triangulation and incidence are produced by subdivisions of the
original owner. The chart indices, rational triangles and edge clocks are
executable. Each child covers a subset of its original chart and the locator
covers the complete original chart. A paired edge clock takes a parameter from
one occurrence to the parameter of the same physical point in its mate.
-/
public structure Mesh {rootVertices rootFaces : Nat} {Ambient : Type u}
    {Observation : Fin rootFaces → Type v} (original : Stokes.Triangulation rootVertices rootFaces)
    (charts : Charts rootFaces Ambient Observation) (vertices faces : Nat) where
  /-- The actual current surface triangulation. -/
  owner : Stokes.Triangulation vertices faces
  /-- The current oriented edge pairings and attachments. -/
  gluing : Gluing owner
  /-- The actual current vertex-link order caches. -/
  orders : VectorData (LinkOrder owner) vertices
  /-- The checked current incidence, links and manifold laws. -/
  surface : Manifold gluing orders
  /-- The actual sequence of original triangulation subdivisions reaching the current owner. -/
  subdivision : Subdivision original owner
  /-- The original chart that owns each current cell. -/
  source : Fin faces → Fin rootFaces
  /-- The current cell's triangle expressed in its original chart coordinates. -/
  triangles : Fin faces → Triangle
  /-- Paired outgoing-edge clock and its bounds, endpoint and physical-agreement laws. -/
  seamClock : Mesh.SeamClock charts surface source triangles
  /-- Cell containment, strict interior disjointness and executable chart locator. -/
  coverage : Mesh.Coverage charts source triangles

namespace Mesh

variable {rootVertices rootFaces : Nat} {Ambient : Type u} {Observation : Fin rootFaces → Type v}
  {original : Stokes.Triangulation rootVertices rootFaces} {charts : Charts rootFaces Ambient Observation}
  {vertices faces : Nat}

/-- The exact outgoing-edge clock to its mate, where there is a mate. -/
public abbrev clock (mesh : Mesh original charts vertices faces) : Corner mesh.owner → Rational → Rational :=
  mesh.seamClock.clock

/-- A unit-time paired edge stays at unit time in the opposite occurrence. -/
public theorem clock_bounds (mesh : Mesh original charts vertices faces)
    (first last : Corner mesh.owner) (paired : mesh.surface.incidence.mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ mesh.clock first time ∧ mesh.clock first time ≤ 1 :=
  mesh.seamClock.bounds first last paired time lower upper

/-- The start and end of the outgoing edge meet the opposed endpoint of its mate. -/
public theorem clock_endpoints (mesh : Mesh original charts vertices faces)
    (first last : Corner mesh.owner) (paired : mesh.surface.incidence.mate first = some last) :
    mesh.clock first 0 = 1 ∧ mesh.clock first 1 = 0 :=
  mesh.seamClock.endpoints first last paired

/-- The two occurrences meet at exactly the same original physical image. -/
public theorem clock_agrees (mesh : Mesh original charts vertices faces)
    (first last : Corner mesh.owner) (paired : mesh.surface.incidence.mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    charts.position (mesh.source first.face) ((mesh.triangles first.face).edge first.position time) =
      charts.position (mesh.source last.face) ((mesh.triangles last.face).edge last.position (mesh.clock first time)) :=
  mesh.seamClock.agrees first last paired time lower upper

/-- Each cell is contained in its original uninterrupted chart domain. -/
public theorem contained (mesh : Mesh original charts vertices faces) (face : Fin faces) (point : Point Rational)
    (inside : (mesh.triangles face).Contains point) : (charts.triangles (mesh.source face)).Contains point :=
  mesh.coverage.contained face point inside

/-- A point in the strict interiors of two cells of one original chart identifies the same cell. -/
public theorem strict_unique (mesh : Mesh original charts vertices faces) (first last : Fin faces)
    (point : Point Rational) (same : mesh.source first = mesh.source last)
    (insideFirst : (mesh.triangles first).StrictContains point)
    (insideLast : (mesh.triangles last).StrictContains point) : first = last :=
  mesh.coverage.strict_unique first last point same insideFirst insideLast

/-- The executable locator retains the original chart and its input coordinate. -/
public abbrev locate (mesh : Mesh original charts vertices faces) (face : Fin rootFaces) (point : Point Rational)
    (inside : (charts.triangles face).Contains point) :
    { cell : Fin faces // mesh.source cell = face ∧ (mesh.triangles cell).Contains point } :=
  mesh.coverage.locate face point inside

/-- Start with the original checked surface and its actual paired coordinate clocks. -/
@[expose] public def initial {gluing : Gluing original} {orders : VectorData (LinkOrder original) rootVertices}
    (surface : Manifold gluing orders) (clock : Corner original → Rational → Rational)
    (bounds : ∀ first last, surface.incidence.mate first = some last →
      ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ clock first time ∧ clock first time ≤ 1)
    (endpoints : ∀ first last, surface.incidence.mate first = some last →
      clock first 0 = 1 ∧ clock first 1 = 0)
    (agree : ∀ first last, surface.incidence.mate first = some last →
      ∀ time, 0 ≤ time → time ≤ 1 →
        charts.position first.face ((charts.triangles first.face).edge first.position time) =
          charts.position last.face ((charts.triangles last.face).edge last.position (clock first time))) :
    Mesh original charts rootVertices rootFaces where
  owner := original
  gluing := gluing
  orders := orders
  surface := surface
  subdivision := .retain
  source := id
  triangles := charts.triangles
  seamClock := ⟨clock, bounds, endpoints, agree⟩
  coverage := ⟨fun _ _ inside => inside, fun _ _ _ same _ _ => same, fun face _ inside => ⟨face, rfl, inside⟩⟩

/-- The original forward and inverse chart maps on the restricted cell region.

The region retains both the original physical condition and the exact
subtriangle condition on the original inverse coordinate.
-/
public theorem chart (mesh : Mesh original charts vertices faces) (cell : Fin faces) :
    Chart (charts.position (mesh.source cell)) (charts.coordinates (mesh.source cell))
      (mesh.triangles cell).Contains
      (fun point => charts.regions (mesh.source cell) point ∧
        (mesh.triangles cell).Contains (charts.coordinates (mesh.source cell) point)) := by
  let supplied := charts.chart (mesh.source cell)
  refine ⟨?_, fun _ inside => inside.2, ?_, fun point inside => supplied.position_coordinates point inside.1⟩
  · intro point inside
    have parent := mesh.contained cell point inside
    exact ⟨supplied.image_mem point parent,
      (supplied.coordinates_position point parent).symm ▸ inside⟩
  · intro point inside
    exact supplied.coordinates_position point (mesh.contained cell point inside)

/-- Return the same original face's observation with its original dependent type. -/
@[expose] public def observe (mesh : Mesh original charts vertices faces) (cell : Fin faces) :
    Observation (mesh.source cell) :=
  charts.observed (mesh.source cell)

/-- Locate a saved rational preimage in the current mesh while retaining its exact physical image. -/
public def locateImage (mesh : Mesh original charts vertices faces) (face : Fin rootFaces)
    (parameter : Point Rational) (inside : (charts.triangles face).Contains parameter)
    (point : Ambient) (image : charts.position face parameter = point) :
    (cell : Fin faces) × { coordinate : Point Rational // mesh.source cell = face ∧
      (mesh.triangles cell).Contains coordinate ∧ charts.position (mesh.source cell) coordinate = point } :=
  let cell := mesh.locate face parameter inside
  ⟨cell.val, parameter, cell.property.1, cell.property.2,
    (congrArg (fun source => charts.position source parameter) cell.property.1).trans image⟩

/-- The exact originally selected parameter is retained in the physical location. -/
public theorem locateImage_parameter (mesh : Mesh original charts vertices faces) (face : Fin rootFaces)
    (parameter : Point Rational) (inside : (charts.triangles face).Contains parameter)
    (point : Ambient) (image : charts.position face parameter = point) :
    (mesh.locateImage face parameter inside point image).2.val = parameter := (rfl)

/-- Locate any original physical chart member using its unchanged inverse once.

The selected cell is certified against the original face and physical point.
The returned parameter is the original chart coordinate used in the search.
-/
public def locatePhysical (mesh : Mesh original charts vertices faces)
    (face : Fin rootFaces) (point : Ambient) (inside : charts.regions face point) :
    (cell : Fin faces) × { parameter : Point Rational // mesh.source cell = face ∧
      (mesh.triangles cell).Contains parameter ∧ charts.position (mesh.source cell) parameter = point } :=
  let supplied := charts.chart face
  let parameter := charts.coordinates face point
  mesh.locateImage face parameter (supplied.coordinates_mem point inside) point
    (supplied.position_coordinates point inside)

section Insertion

variable {oldFaces : Nat} (mesh : Mesh original charts vertices (oldFaces + 1))
  (selected : Fin (oldFaces + 1))
  (center : InteriorPoint (mesh.triangles selected).first (mesh.triangles selected).second
    (mesh.triangles selected).third)

/-- Read each new parameter triangle or the exact retained old triangle. -/
private def insertedTriangle (face : Fin (oldFaces + 3)) : Triangle :=
  if child : face.val < 3 then (mesh.triangles selected).child center ⟨face.val, child⟩
  else mesh.triangles (Insertion.originalFace selected face)

/-- Read the actual selected child triangle. -/
private theorem insertedTriangle_child (position : Fin 3) :
    insertedTriangle mesh selected center (Insertion.childFace position) =
      (mesh.triangles selected).child center position := by
  unfold insertedTriangle
  rw [dite_eq_left (show (Insertion.childFace position : Fin (oldFaces + 3)).val < 3 from position.isLt)]
  rfl

/-- Read the unchanged original triangle at its exact retained index. -/
private theorem insertedTriangle_old (face : Fin (oldFaces + 1)) (different : face ≠ selected) :
    insertedTriangle mesh selected center (Insertion.oldFace selected face) = mesh.triangles face := by
  unfold insertedTriangle
  rw [dite_eq_right (Insertion.oldFace_not_child selected face different), Insertion.originalFace_oldFace]

/-- An inserted parameter triangle lies in its own immediate predecessor triangle. -/
private theorem insertedTriangle_contains (face : Fin (oldFaces + 3)) (point : Point Rational)
    (inside : (insertedTriangle mesh selected center face).Contains point) :
    (mesh.triangles (Insertion.originalFace selected face)).Contains point := by
  by_cases child : face.val < 3
  · let position : Fin 3 := ⟨face.val, child⟩
    have read : Insertion.childFace position = face := Fin.ext rfl
    rw [← read, Insertion.originalFace_childFace]
    rw [← read, insertedTriangle_child] at inside
    exact (mesh.triangles selected).child_contains center position point inside
  · unfold insertedTriangle at inside
    rw [dite_eq_right child] at inside
    exact inside

/-- The strict interior of an inserted parameter triangle lies in its own predecessor's strict interior. -/
private theorem insertedTriangle_strict (face : Fin (oldFaces + 3)) (point : Point Rational)
    (inside : (insertedTriangle mesh selected center face).StrictContains point) :
    (mesh.triangles (Insertion.originalFace selected face)).StrictContains point := by
  by_cases child : face.val < 3
  · let position : Fin 3 := ⟨face.val, child⟩
    have read : Insertion.childFace position = face := Fin.ext rfl
    rw [← read, Insertion.originalFace_childFace]
    rw [← read, insertedTriangle_child] at inside
    exact (mesh.triangles selected).child_strict center position point inside
  · unfold insertedTriangle at inside
    rw [dite_eq_right child] at inside
    exact inside

/-- Cells with one predecessor are either unchanged or distinct children with disjoint strict interiors. -/
private theorem insertedTriangle_unique (first last : Fin (oldFaces + 3)) (point : Point Rational)
    (sameRoot : mesh.source (Insertion.originalFace selected first) =
      mesh.source (Insertion.originalFace selected last))
    (insideFirst : (insertedTriangle mesh selected center first).StrictContains point)
    (insideLast : (insertedTriangle mesh selected center last).StrictContains point) : first = last := by
  have same := mesh.strict_unique (Insertion.originalFace selected first) (Insertion.originalFace selected last)
    point sameRoot (insertedTriangle_strict mesh selected center first point insideFirst)
      (insertedTriangle_strict mesh selected center last point insideLast)
  by_cases firstChild : first.val < 3
  · let firstIndex : Fin 3 := ⟨first.val, firstChild⟩
    have firstRead : Insertion.childFace firstIndex = first := Fin.ext rfl
    by_cases lastChild : last.val < 3
    · let lastIndex : Fin 3 := ⟨last.val, lastChild⟩
      have lastRead : Insertion.childFace lastIndex = last := Fin.ext rfl
      rw [← firstRead, insertedTriangle_child] at insideFirst
      rw [← lastRead, insertedTriangle_child] at insideLast
      exact firstRead.symm.trans ((congrArg Insertion.childFace
        ((mesh.triangles selected).child_strict_unique center firstIndex lastIndex point insideFirst insideLast)).trans
          lastRead)
    · rw [← firstRead, Insertion.originalFace_childFace] at same
      exact False.elim (Insertion.originalFace_ne_selected selected last lastChild same.symm)
  · by_cases lastChild : last.val < 3
    · let lastIndex : Fin 3 := ⟨last.val, lastChild⟩
      have lastRead : Insertion.childFace lastIndex = last := Fin.ext rfl
      rw [← lastRead, Insertion.originalFace_childFace] at same
      exact False.elim (Insertion.originalFace_ne_selected selected first firstChild same)
    · exact (Insertion.oldFace_originalFace selected first firstChild).symm.trans
        ((congrArg (Insertion.oldFace selected) same).trans (Insertion.oldFace_originalFace selected last lastChild))

/-- Read the original predecessor face of an old outgoing occurrence. -/
private theorem insertedEdge_source (corner : Corner mesh.owner) :
    Insertion.originalFace selected (Insertion.edgeCorner selected corner).face = corner.face := by
  unfold Insertion.edgeCorner
  split
  · rename_i replaced
    exact (Insertion.originalFace_childFace selected corner.position).trans replaced.symm
  · exact Insertion.originalFace_oldFace selected corner.face

/-- Every old occurrence keeps exactly the same directed edge parameters. -/
private theorem insertedEdge_point (corner : Corner mesh.owner) (time : Rational) :
    (insertedTriangle mesh selected center (Insertion.edgeCorner selected corner).face).edge
      (Insertion.edgeCorner selected corner).position time =
        (mesh.triangles corner.face).edge corner.position time := by
  unfold Insertion.edgeCorner
  split
  · rename_i replaced
    change (insertedTriangle mesh selected center (Insertion.childFace corner.position)).edge 0 time = _
    rw [insertedTriangle_child, Triangle.child_edge, replaced]
  · rename_i unchanged
    change (insertedTriangle mesh selected center (Insertion.oldFace selected corner.face)).edge
      corner.position time = _
    rw [insertedTriangle_old mesh selected center corner.face unchanged]

/-- Choose the exact old clock or the reversal clock of an appended radial occurrence. -/
private def insertedClock (corner : Corner (Insertion.ofFace mesh.owner selected)) (time : Rational) : Rational :=
  if child : corner.face.val < 3 then
    if corner.position.val = 0 then mesh.clock ⟨selected, ⟨corner.face.val, child⟩⟩ time else 1 - time
  else mesh.clock ⟨Insertion.originalFace selected corner.face, corner.position⟩ time

/-- Each old clock is the original executable operation on the same old occurrence. -/
private theorem insertedClock_old (corner : Corner mesh.owner) (time : Rational) :
    insertedClock mesh selected (Insertion.edgeCorner selected corner) time = mesh.clock corner time := by
  unfold Insertion.edgeCorner
  split
  · rename_i replaced
    dsimp only [insertedClock, Insertion.childFace]
    rw [dite_eq_left corner.position.isLt, ite_eq_left (show (0 : Fin 3).val = 0 from rfl)]
    apply congrArg (fun c : Corner mesh.owner => mesh.clock c time)
    exact Corner.ext replaced.symm rfl
  · rename_i unchanged
    dsimp only [insertedClock, Insertion.oldCorner]
    rw [dite_eq_right (Insertion.oldFace_not_child selected corner.face unchanged), Insertion.originalFace_oldFace]

/-- Each radial occurrence uses the reversal clock. -/
private theorem insertedClock_radial (position : Fin 3) (reverse : Bool) (time : Rational) :
    insertedClock mesh selected (Insertion.radialCorner mesh.owner selected position reverse) time = 1 - time := by
  cases reverse
  · change insertedClock mesh selected ⟨Insertion.childFace position, 1⟩ time = 1 - time
    dsimp only [insertedClock, Insertion.childFace]
    rw [dite_eq_left position.isLt, ite_eq_right (by decide : ¬ (1 : Fin 3).val = 0)]
  · change insertedClock mesh selected ⟨Insertion.childFace (Corner.nextPosition position), 2⟩ time = 1 - time
    dsimp only [insertedClock, Insertion.childFace]
    rw [dite_eq_left (Corner.nextPosition position).isLt, ite_eq_right (by decide : ¬ (2 : Fin 3).val = 0)]

/-- A radial occurrence comes from the same selected predecessor chart on either side. -/
private theorem radial_source (position : Fin 3) (reverse : Bool) :
    Insertion.originalFace selected (Insertion.radialCorner mesh.owner selected position reverse).face = selected := by
  cases reverse
  · exact Insertion.originalFace_childFace selected position
  · exact Insertion.originalFace_childFace selected (Corner.nextPosition position)

/-- Both orientations of a new radial edge have the same original chart coordinate at opposite times. -/
private theorem radial_point (position : Fin 3) (reverse : Bool) (time : Rational) :
    (insertedTriangle mesh selected center (Insertion.radialCorner mesh.owner selected position reverse).face).edge
        (Insertion.radialCorner mesh.owner selected position reverse).position time =
    (insertedTriangle mesh selected center (Insertion.radialCorner mesh.owner selected position (!reverse)).face).edge
        (Insertion.radialCorner mesh.owner selected position (!reverse)).position (1 - time) := by
  cases reverse
  · change (insertedTriangle mesh selected center (Insertion.childFace position)).edge 1 time =
      (insertedTriangle mesh selected center (Insertion.childFace (Corner.nextPosition position))).edge 2 (1 - time)
    rw [insertedTriangle_child, insertedTriangle_child]
    exact (mesh.triangles selected).child_radial center position time
  · change (insertedTriangle mesh selected center (Insertion.childFace (Corner.nextPosition position))).edge 2 time =
      (insertedTriangle mesh selected center (Insertion.childFace position)).edge 1 (1 - time)
    rw [insertedTriangle_child, insertedTriangle_child]
    have original := ((mesh.triangles selected).child_radial center position (1 - time)).symm
    rw [show (1 : Rational) - (1 - time) = time by ring1] at original
    exact original

/-- The unit-time bounds are preserved for both the inherited and new radial clocks. -/
private theorem insertedClock_bounds (first last : Corner (Insertion.ofFace mesh.owner selected))
    (paired : (Insertion.incidence mesh.surface.incidence selected).mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ insertedClock mesh selected first time ∧ insertedClock mesh selected first time ≤ 1 := by
  rcases Insertion.corner_cases selected first with ⟨source, rfl⟩ | ⟨position, reverse, rfl⟩
  · rw [insertedClock_old]
    rw [Insertion.mate_edgeCorner] at paired
    cases mate : mesh.surface.incidence.mate source with
    | none => rw [mate] at paired; nomatch paired
    | some other => exact mesh.clock_bounds source other mate time lower upper
  · rw [insertedClock_radial]
    exact ⟨Arithmetic.sub_nonneg_direct upper, Arithmetic.le_of_sub_nonneg_direct
      ((show (1 : Rational) - (1 - time) = time by ring1).symm ▸ lower)⟩

/-- Original or radial mate clocks exchange the actual oriented endpoints. -/
private theorem insertedClock_endpoints (first last : Corner (Insertion.ofFace mesh.owner selected))
    (paired : (Insertion.incidence mesh.surface.incidence selected).mate first = some last) :
    insertedClock mesh selected first 0 = 1 ∧ insertedClock mesh selected first 1 = 0 := by
  rcases Insertion.corner_cases selected first with ⟨source, rfl⟩ | ⟨position, reverse, rfl⟩
  · rw [insertedClock_old, insertedClock_old]
    rw [Insertion.mate_edgeCorner] at paired
    cases mate : mesh.surface.incidence.mate source with
    | none => rw [mate] at paired; nomatch paired
    | some other => exact mesh.clock_endpoints source other mate
  · rw [insertedClock_radial, insertedClock_radial]
    decide

/-- The paired physical images agree using the exact inherited or new radial clocks. -/
private theorem insertedClock_agrees (first last : Corner (Insertion.ofFace mesh.owner selected))
    (paired : (Insertion.incidence mesh.surface.incidence selected).mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    charts.position (mesh.source (Insertion.originalFace selected first.face))
      ((insertedTriangle mesh selected center first.face).edge first.position time) =
    charts.position (mesh.source (Insertion.originalFace selected last.face))
      ((insertedTriangle mesh selected center last.face).edge last.position
        (insertedClock mesh selected first time)) := by
  rcases Insertion.corner_cases selected first with ⟨source, rfl⟩ | ⟨position, reverse, rfl⟩
  · rw [Insertion.mate_edgeCorner] at paired
    cases mate : mesh.surface.incidence.mate source with
    | none => rw [mate] at paired; nomatch paired
    | some other =>
      rw [mate] at paired
      have destination : Insertion.edgeCorner selected other = last := Option.some.inj paired
      subst last
      rw [insertedClock_old, insertedEdge_source, insertedEdge_source, insertedEdge_point, insertedEdge_point]
      exact mesh.clock_agrees source other mate time lower upper
  · rw [Insertion.mate_radialCorner] at paired
    have destination : Insertion.radialCorner mesh.owner selected position (!reverse) = last := Option.some.inj paired
    subst last
    rw [insertedClock_radial, radial_source, radial_source, radial_point]

/-- Locate an old rational member in the selected child or its one exact untouched face. -/
private def insertedLocate (face : Fin rootFaces) (point : Point Rational)
    (inside : (charts.triangles face).Contains point) :
    { cell : Fin (oldFaces + 3) // mesh.source (Insertion.originalFace selected cell) = face ∧
      (insertedTriangle mesh selected center cell).Contains point } := by
  let saved := mesh.locate face point inside
  if chosen : saved.val = selected then
    let child := (mesh.triangles selected).locateChild center point (chosen ▸ saved.property.2)
    refine ⟨Insertion.childFace child.val, ?_, ?_⟩
    · rw [Insertion.originalFace_childFace, ← chosen]
      exact saved.property.1
    · rw [insertedTriangle_child]
      exact child.property
  else
    refine ⟨Insertion.oldFace selected saved.val, ?_, ?_⟩
    · rw [Insertion.originalFace_oldFace]
      exact saved.property.1
    · rw [insertedTriangle_old mesh selected center saved.val chosen]
      exact saved.property.2

/-- Insert a supplied interior point in one actual cell of a checked chart mesh.

All old occurrences carry their original edge clock and map. Each appended
radial pair uses opposite clocks in its common original chart. The target
manifold, subdivision path and executable physical chart coverage are
constructed from the existing retentions.
-/
public def insert : Mesh original charts (vertices + 1) (oldFaces + 3) where
  owner := Insertion.ofFace mesh.owner selected
  gluing := Insertion.gluing mesh.surface.incidence selected
  orders := Insertion.orders mesh.orders selected
  surface := Insertion.manifold mesh.surface selected
  subdivision := .insertFace mesh.subdivision selected
  source := fun cell => mesh.source (Insertion.originalFace selected cell)
  triangles := insertedTriangle mesh selected center
  seamClock := ⟨insertedClock mesh selected, insertedClock_bounds mesh selected,
    insertedClock_endpoints mesh selected, insertedClock_agrees mesh selected center⟩
  coverage := ⟨fun cell point inside => mesh.contained (Insertion.originalFace selected cell) point
    (insertedTriangle_contains mesh selected center cell point inside),
    insertedTriangle_unique mesh selected center, insertedLocate mesh selected center⟩

/-- Each child retains exactly the selected original chart and the actual new triangle. -/
public theorem insert_child (position : Fin 3) :
    (mesh.insert selected center).source (Insertion.childFace position) = mesh.source selected ∧
      (mesh.insert selected center).triangles (Insertion.childFace position) =
        (mesh.triangles selected).child center position := by
  exact ⟨congrArg mesh.source (Insertion.originalFace_childFace selected position),
    insertedTriangle_child mesh selected center position⟩

/-- An untouched face keeps its exact original chart and parameter triangle. -/
public theorem insert_oldFace (face : Fin (oldFaces + 1)) (different : face ≠ selected) :
    (mesh.insert selected center).source (Insertion.oldFace selected face) = mesh.source face ∧
      (mesh.insert selected center).triangles (Insertion.oldFace selected face) = mesh.triangles face :=
  ⟨congrArg mesh.source (Insertion.originalFace_oldFace selected face),
    insertedTriangle_old mesh selected center face different⟩

/-- Read the topology of the chart insertion as the exact corresponding original-face subdivision. -/
public theorem insert_owner :
    (mesh.insert selected center).owner = Insertion.ofFace mesh.owner selected := (rfl)

/-- Transport an original outgoing occurrence into the exact refined chart mesh. -/
public def insertEdge (corner : Corner mesh.owner) : Corner (mesh.insert selected center).owner :=
  (mesh.insert_owner selected center).symm ▸ Insertion.edgeCorner selected corner

/-- Every original outgoing occurrence keeps its same parameter clock after insertion. -/
public theorem insert_clock (corner : Corner mesh.owner) (time : Rational) :
    (mesh.insert selected center).clock (mesh.insertEdge selected center corner) time = mesh.clock corner time :=
  insertedClock_old mesh selected corner time

/-- The checked mate of an old outgoing edge is the transported original mate. -/
public theorem insert_mate (corner : Corner mesh.owner) :
    (mesh.insert selected center).surface.incidence.mate (mesh.insertEdge selected center corner) =
      (mesh.surface.incidence.mate corner).map (mesh.insertEdge selected center) :=
  Insertion.mate_edgeCorner mesh.surface.incidence selected corner

end Insertion

/-- Compute the selected finite depth of rational centroid insertions.

Each step inserts a centroid into the first current triangle. This creates
a compatible nested family with exactly two additional faces per step.
Every earlier seam remains whole, and the original chart maps and both
the geometric coverage and topological subdivision witnesses are retained.
-/
public def atDepth {oldFaces : Nat} (mesh : Mesh original charts vertices (oldFaces + 1)) :
    (depth : Nat) → Mesh original charts (vertices + depth) (oldFaces + 2 * depth + 1)
  | 0 => mesh
  | depth + 1 =>
    let before := mesh.atDepth depth
    before.insert 0 (before.triangles 0).centroid

/-- The zero-depth mesh is the exact original supplied mesh. -/
public theorem atDepth_zero {oldFaces : Nat} (mesh : Mesh original charts vertices (oldFaces + 1)) :
    mesh.atDepth 0 = mesh := (rfl)

/-- The next generated mesh is an actual insertion into the preceding compatible mesh. -/
public theorem atDepth_succ {oldFaces : Nat} (mesh : Mesh original charts vertices (oldFaces + 1)) (depth : Nat) :
    mesh.atDepth (depth + 1) =
      let previous := mesh.atDepth depth
      previous.insert 0 (previous.triangles 0).centroid := (rfl)

/-- Every generated depth preserves the complete original boundary count. -/
public theorem atDepth_boundary_count {oldFaces : Nat} (mesh : Mesh original charts vertices (oldFaces + 1))
    (depth : Nat) : (mesh.atDepth depth).owner.boundary.length = mesh.owner.boundary.length := by
  induction depth with
  | zero => rfl
  | succ depth prior =>
    exact (Insertion.boundary_count (mesh.atDepth depth).owner 0).trans prior

/-- A finite mesh has the Euler count of its original checked triangulation. -/
public theorem euler_eq (mesh : Mesh original charts vertices faces) :
    mesh.owner.eulerCharacteristic = original.eulerCharacteristic :=
  mesh.subdivision.euler_eq

end Mesh

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
