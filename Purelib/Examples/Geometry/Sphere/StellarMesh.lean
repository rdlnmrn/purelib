module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells
public import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Stellar refinements of the original eight curved sphere faces -/

namespace Purelib.Examples.Geometry.Sphere.StellarMesh

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

/-- The four compact native stereographic metrics retained for the original quadrant rows. -/
private def compactMetrics : VectorData Field 4 := vectorOfFn Sector.Triangle.compactMetric

/-- Each retained compact metric reads its original quadrant construction. -/
private theorem compactMetrics_get (quarter : Quadrant) :
    compactMetrics.get quarter = Sector.Triangle.compactMetric quarter :=
  vectorOfFn_apply _ quarter

/-- The original rational parameter triangle underlying a stereographic quadrant. -/
private def triangle (quarter : Quadrant) : Stellar.Triangle where
  first := ⟨0, 0⟩
  second := Quadrant.axis quarter
  third := Quadrant.axis (Quadrant.next quarter)
  positive := by revert quarter; decide +kernel

/-- The two region descriptions are the same closed affine parameter triangle. -/
private theorem triangle_domain (quarter : Quadrant) (point : Point Rational) :
    (triangle quarter).Contains point ↔ Sector.Triangle.Contains quarter point := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, sum, reading⟩
    have first : a = 1 - b - c := by
      calc
        a = (a + b + c) - b - c := by ring1
        _ = _ := by rw [sum]
    have total : b + c ≤ 1 := by
      have ordered := Arithmetic.add_le_add_right_direct ha (b + c)
      rw [Fraction.Field.zero_add] at ordered
      calc
        b + c ≤ a + (b + c) := ordered
        _ = 1 := (show a + (b + c) = a + b + c by ring1).trans sum
    have parameter := Sector.Triangle.parameterize_contains quarter b c hb hc total
    rw [Sector.Triangle.parameterize, ← first] at parameter
    exact reading ▸ parameter
  · intro inside
    have covered := Sector.Triangle.covers quarter point inside
    let localPoint := Quadrant.unrotate quarter point
    have first : 0 ≤ 1 - localPoint.x - localPoint.y := by
      rw [show (1 : Rational) - localPoint.x - localPoint.y = 1 - (localPoint.x + localPoint.y) by ring1]
      exact Arithmetic.sub_nonneg_direct covered.2.2.1
    exact LiesOnTriangle.ofWeights point _ _ _ (1 - localPoint.x - localPoint.y) localPoint.x localPoint.y
      first covered.1 covered.2.1 (by ring1) covered.2.2.2

/-- The original eight sphere charts retain their actual maps, inverse maps and compact metrics. -/
public def charts : Stellar.Charts 8 (Vector3 Rational) (fun _ => Field) where
  triangles := fun face => triangle (Cells.quadrant face)
  position := fun face point => Cells.position face ((Sector.Triangle.toSector (Cells.quadrant face)).eval point)
  coordinates := fun face point =>
    (Sector.Triangle.fromSector (Cells.quadrant face)).eval (Cells.coordinates face point)
  regions := Cells.Region
  chart := fun face =>
    let original := Cells.reference_chart face
    ⟨fun point inside => original.image_mem point ((triangle_domain _ _).mp inside),
      fun point inside => (triangle_domain _ _).mpr (original.coordinates_mem point inside),
      fun point inside => original.coordinates_position point ((triangle_domain _ _).mp inside),
      original.position_coordinates⟩
  observed := fun face => compactMetrics.get (Cells.quadrant face)

/-- The supplied chart reads the original curved sphere position through its sector coordinates. -/
public theorem position_readback (face : Fin 8) (point : Point Rational) :
    charts.position face point = Cells.position face ((Sector.Triangle.toSector (Cells.quadrant face)).eval point) :=
  (rfl)

/-- The original chart coordinates retain the actual inverse stereographic and sector maps. -/
public theorem coordinates_readback (face : Fin 8) (point : Vector3 Rational) :
    charts.coordinates face point =
      (Sector.Triangle.fromSector (Cells.quadrant face)).eval (Cells.coordinates face point) := by
  unfold charts
  rfl

/-- The original chart region is the same checked curved sphere cell. -/
public theorem region_readback (face : Fin 8) (point : Vector3 Rational) :
    charts.regions face point = Cells.Region face point := by
  unfold charts
  rfl

/-- Each original sphere chart retains the same compact stereographic metric. -/
public theorem metric_readback (face : Fin 8) :
    charts.observed face = Sector.Triangle.compactMetric (Cells.quadrant face) := by
  unfold charts
  exact compactMetrics_get _

/-- A point of the original chart triangle belongs to its exact native reference domain. -/
public theorem parameter_mem (face : Fin 8) (point : Point Rational)
    (inside : (charts.triangles face).Contains point) : Sector.Triangle.Contains (Cells.quadrant face) point :=
  (triangle_domain _ _).mp inside

/-- Each original straight parameter side maps to the same actual old curved boundary occurrence. -/
private theorem edge_image (corner : Corner Octahedron.owner) (time : Rational) :
    charts.position corner.face ((charts.triangles corner.face).edge corner.position time) =
      Cells.boundaryPosition Sector.Boundaries.ofQuadrants corner time := by
  let quarter := Cells.quadrant corner.face
  apply congrArg (Cells.position corner.face)
  change (Sector.Triangle.toSector quarter).eval ((triangle quarter).edge corner.position time) =
    Sector.Boundaries.ofQuadrants.point quarter corner.position time
  generalize corner.position = position
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl
  · have coordinates : (triangle quarter).edge 0 time = Sector.Triangle.parameterize quarter time 0 := by
      change Affine.affineCombination (1 - time) (⟨0, 0⟩ : Point Rational) time (Quadrant.axis quarter) =
        Affine.affineCombinationThree (1 - time - 0) (⟨0, 0⟩ : Point Rational) time (Quadrant.axis quarter)
          0 (Quadrant.axis (Quadrant.next quarter))
      apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1
    rw [coordinates]
    exact Sector.Triangle.toSector_radial_out _ _ _
  · have coordinates : (triangle quarter).edge 1 time = Sector.Triangle.parameterize quarter (1 - time) time := by
      change Affine.affineCombination (1 - time) (Quadrant.axis quarter) time (Quadrant.axis (Quadrant.next quarter)) =
        Affine.affineCombinationThree (1 - (1 - time) - time) (⟨0, 0⟩ : Point Rational)
          (1 - time) (Quadrant.axis quarter) time (Quadrant.axis (Quadrant.next quarter))
      apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1
    rw [coordinates]
    exact Sector.Triangle.toSector_arc _ _ _
  · have coordinates : (triangle quarter).edge 2 time = Sector.Triangle.parameterize quarter 0 (1 - time) := by
      change Affine.affineCombination (1 - time) (Quadrant.axis (Quadrant.next quarter)) time
          (⟨0, 0⟩ : Point Rational) =
        Affine.affineCombinationThree (1 - 0 - (1 - time)) (⟨0, 0⟩ : Point Rational)
          0 (Quadrant.axis quarter) (1 - time) (Quadrant.axis (Quadrant.next quarter))
      apply Point.ext <;> dsimp only [Affine.affineCombination, Affine.affineCombinationThree] <;> ring1
    rw [coordinates]
    exact Sector.Triangle.toSector_radial_in _ _ _

/-- The original internal edge selects its actual radial or nonlinear equatorial clock. -/
private def clock (corner : Corner Octahedron.owner) (time : Rational) : Rational :=
  match Octahedron.surface.incidence.slot corner with
  | .boundary _ => time
  | .interior cell _ => Cells.seamParameter cell time

/-- Every original sphere clock carries its own unit-time interval into itself. -/
private theorem clock_bounds (first last : Corner Octahedron.owner)
    (_paired : Octahedron.surface.incidence.mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ clock first time ∧ clock first time ≤ 1 := by
  unfold clock
  cases Octahedron.surface.incidence.slot first with
  | boundary => exact ⟨lower, upper⟩
  | interior cell _ => exact Cells.seamParameter_bounds cell time lower upper

/-- Each original paired edge clock reverses the oriented endpoints. -/
private theorem clock_endpoints (first last : Corner Octahedron.owner)
    (paired : Octahedron.surface.incidence.mate first = some last) :
    clock first 0 = 1 ∧ clock first 1 = 0 := by
  unfold clock
  unfold Incidence.mate OccurrenceIncidence.mate at paired
  dsimp only [Incidence.slot] at *
  cases slot : Octahedron.surface.incidence.toOccurrenceIncidence.slot first with
  | boundary => rw [slot] at paired; nomatch paired
  | interior cell _ => exact Cells.seamParameter_endpoints cell

/-- The original clocks certify matching physical images across every sphere seam. -/
private theorem clock_agrees (first last : Corner Octahedron.owner)
    (paired : Octahedron.surface.incidence.mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    charts.position first.face ((charts.triangles first.face).edge first.position time) =
      charts.position last.face ((charts.triangles last.face).edge last.position (clock first time)) := by
  rw [edge_image, edge_image]
  have firstRead := Octahedron.surface.incidence.corner_slot first
  unfold Incidence.mate OccurrenceIncidence.mate at paired
  unfold clock
  dsimp only [Incidence.slot] at *
  cases slot : Octahedron.surface.incidence.toOccurrenceIncidence.slot first with
  | boundary index => rw [slot] at paired; nomatch paired
  | interior cell reversed =>
    rw [slot] at paired firstRead
    have lastRead : Cells.seamCorner cell (!reversed) = last := Option.some.inj paired
    change Cells.seamCorner cell reversed = first at firstRead
    rw [← firstRead, ← lastRead]
    cases reversed
    · exact Cells.seam _ cell time lower upper
    · exact (Cells.seam_reversed _ cell time lower upper).symm

/-- The zero-step mesh adopts the actual original closed sphere incidence and its chart data. -/
public def original : Stellar.Mesh Octahedron.owner charts 6 8 :=
  Stellar.Mesh.initial Octahedron.surface clock clock_bounds clock_endpoints clock_agrees

/-- The initial chart mesh has the original octahedral triangulation. -/
public theorem original_owner : original.owner = Octahedron.owner := by rfl

/-- Read the same original internal edge as an index of the initial chart mesh. -/
public def originalSeam (cell : Fin Octahedron.owner.internalEdges.length) :
    Fin original.owner.internalEdges.length :=
  ⟨cell.val, by rw [original_owner]; exact cell.isLt⟩

/-- Each retained initial mesh seam occurrence is the corresponding original sphere corner. -/
public theorem originalSeam_corner (cell : Fin Octahedron.owner.internalEdges.length) (reversed : Bool) :
    let actual := original.surface.incidence.corner (.interior (originalSeam cell) reversed)
    actual.face = (Cells.seamCorner cell reversed).face ∧
      actual.position = (Cells.seamCorner cell reversed).position := by
  let actual := Octahedron.surface.incidence.corner (.interior (originalSeam cell) reversed)
  change actual.face = _ ∧ actual.position = _
  have same : (originalSeam cell : Fin Octahedron.owner.internalEdges.length) = cell := Fin.ext rfl
  unfold actual
  rw [same]
  exact ⟨rfl, rfl⟩

/-- The paired occurrences of an original radial seam exchange their unit clocks. -/
public theorem radialClock (cell : Fin Octahedron.owner.internalEdges.length)
    (radial : (Cells.seamCorner cell false).position.val ≠ 1) (reversed : Bool) (time : Rational) :
    original.clock (original.surface.incidence.corner (.interior (originalSeam cell) reversed)) time = 1 - time := by
  change clock (Octahedron.surface.incidence.corner (.interior (originalSeam cell) reversed)) time = _
  have same : (originalSeam cell : Fin Octahedron.owner.internalEdges.length) = cell := Fin.ext rfl
  rw [same]
  unfold clock
  rw [Octahedron.surface.incidence.slot_corner]
  exact ite_eq_right radial

/-- At depth zero, every original face retains its original chart and parameter triangle. -/
public theorem original_chart (face : Fin 8) :
    original.source face = face ∧ original.triangles face = charts.triangles face := by
  unfold original
  exact ⟨rfl, rfl⟩

/-- Read the three ordered vertices of an original spherical parameter triangle. -/
public theorem chart_vertices (face : Fin 8) :
    (charts.triangles face).first = ⟨0, 0⟩ ∧
    (charts.triangles face).second = Quadrant.axis (Cells.quadrant face) ∧
    (charts.triangles face).third = Quadrant.axis (Quadrant.next (Cells.quadrant face)) := by
  unfold charts triangle
  exact ⟨rfl, rfl, rfl⟩

/-- Generate a compatible sphere mesh at an arbitrary finite subdivision depth. -/
public def mesh (depth : Nat) : Stellar.Mesh Octahedron.owner charts (6 + depth) (7 + 2 * depth + 1) :=
  original.atDepth depth

/-- Locate a rational unit point in the generated mesh by the original sphere selector.

The original hemisphere and quadrant selector runs once. The reference
inverse reads the saved native coordinates, and the mesh locator keeps
the resulting parameter, its original chart and its physical image.
-/
public def locate {vertices faces : Nat} (supplied : Stellar.Mesh Octahedron.owner charts vertices faces)
    (ambient : Vector3 Rational) (unit : ambient.quadrance = 1) :
    (cell : Fin faces) × { point : Point Rational //
      (supplied.triangles cell).Contains point ∧ charts.position (supplied.source cell) point = ambient } :=
  let covered := Cells.cover ambient unit
  let quarter := Cells.quadrant covered.val
  let forward := Sector.Triangle.toSector quarter
  let inverse := Sector.Triangle.fromSector quarter
  let saved := Cells.ReferenceCoordinate.ofInverse covered forward inverse rfl rfl
  let found := supplied.locateImage covered.val saved.val
    ((triangle_domain quarter saved.val).mpr saved.property.1) ambient saved.position
  ⟨found.1, found.2.val, found.2.property.2⟩

/-- Each mesh cell's retained original compact metric is defined across its full closed domain. -/
public theorem metric_defined {vertices faces : Nat} (supplied : Stellar.Mesh Octahedron.owner charts vertices faces)
    (cell : Fin faces) (point : Point Rational) (inside : (supplied.triangles cell).Contains point) :
    (supplied.observe cell).Defined point := by
  let quarter := Cells.quadrant (supplied.source cell)
  change (compactMetrics.get quarter).Defined point
  rw [compactMetrics_get]
  exact Sector.Triangle.compactMetric_defined quarter point
    ((triangle_domain quarter point).mp (supplied.contained cell point inside))

/-- The sphere mesh is the actual generic stellar subdivision of its supplied original mesh. -/
public theorem mesh_atDepth (depth : Nat) : mesh depth = original.atDepth depth := (rfl)

/-- Every generated mesh remains closed with no boundary edges. -/
public theorem noBoundary (depth : Nat) : (mesh depth).owner.boundary.length = 0 :=
  (original.atDepth_boundary_count depth).trans Octahedron.cell_counts.1

/-- Every generated mesh has the independently counted Euler characteristic of the sphere. -/
public theorem euler (depth : Nat) : (mesh depth).owner.eulerCharacteristic = (2 : Int) :=
  (mesh depth).euler_eq.trans Octahedron.euler

end Purelib.Examples.Geometry.Sphere.StellarMesh
