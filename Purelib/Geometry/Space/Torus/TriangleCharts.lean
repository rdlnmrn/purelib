module

public import Purelib.Geometry.Space.Torus.Grid
public import Purelib.Geometry.Space.Torus.QuarterCharts
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.UnitSquare

/-! # The indexed original curved triangle charts of the ring torus -/

namespace Purelib.Geometry.Space.Torus.TriangleCharts

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Geometry.Gaussian.UnitCircle.Polygon (quarterPoint)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open QuarterCharts (PointOnLevel)

/-- Read the circle quarter of the original periodic grid coordinate. -/
@[expose] public def quarterAt (index : Fin 4) : UnitCircuitQuarter :=
  if index.val = 0 then .first else if index.val = 1 then .second
  else if index.val = 2 then .third else .fourth

/-- Read the periodic grid coordinate of the original circle quarter. -/
public def quarterIndex : UnitCircuitQuarter → Fin 4
  | .first => 0
  | .second => 1
  | .third => 2
  | .fourth => 3

/-- Reading the original grid index selects the same circle quarter. -/
public theorem quarterAt_index (quarter : UnitCircuitQuarter) :
    quarterAt (quarterIndex quarter) = quarter := by
  cases quarter <;> rfl

/-- The two quarter coordinates of the actual original indexed face. -/
public def quarters (face : Fin 32) : UnitCircuitQuarter × UnitCircuitQuarter :=
  ⟨quarterAt (Grid.longitude face), quarterAt (Grid.profile face)⟩

/-- Each indexed original face uses its original oriented diagonal triangle. -/
public def triangle (face : Fin 32) : Stellar.Triangle :=
  Stellar.Triangle.UnitSquare.triangle (Grid.upperTriangle face)

/-- Parameterize the original curved face using its unchanged original square chart. -/
public def position (radii : Radii) (face : Fin 32) : Point Rational → PointOnLevel radii :=
  QuarterCharts.position radii (quarters face)

/-- The retained parameter domain uses its original diagonal choice. -/
public theorem triangle_readback (face : Fin 32) :
    triangle face = Stellar.Triangle.UnitSquare.triangle (Grid.upperTriangle face) := (rfl)

/-- Read the unchanged original circle coordinates of the embedded triangle point. -/
public theorem position_value (radii : Radii) (face : Fin 32) (time : Point Rational) :
    (position radii face time).val = Torus.position radii
      (quarterPoint (quarterAt (Grid.longitude face)) time.x)
      (quarterPoint (quarterAt (Grid.profile face)) time.y) :=
  QuarterCharts.position_value radii (quarters face) time

/-- Read the unchanged inverse coordinates of the actual original curved face. -/
public def coordinates (radii : Radii) (face : Fin 32) : PointOnLevel radii → Point Rational :=
  QuarterCharts.coordinates radii (quarters face)

/-- The actual curved face is the restriction of its original quarter square to the selected triangle. -/
public def Region (radii : Radii) (face : Fin 32) (point : PointOnLevel radii) : Prop :=
  QuarterCharts.Region radii (quarters face) point ∧ (triangle face).Contains (coordinates radii face point)

/-- The restricted chart keeps both original coordinate functions and the selected triangle domain. -/
public theorem chart (radii : Radii) (face : Fin 32) :
    Chart (position radii face) (coordinates radii face) (triangle face).Contains (Region radii face) := by
  let square := QuarterCharts.chart radii (quarters face)
  have insideSquare (time : Point Rational) (inside : (triangle face).Contains time) :
      QuarterCharts.Domain time :=
    Stellar.Triangle.UnitSquare.inside (Grid.upperTriangle face) time inside
  refine ⟨?_, fun _ inside => inside.2, ?_, fun point inside => square.position_coordinates point inside.1⟩
  · intro time inside
    have original := insideSquare time inside
    refine ⟨square.image_mem time original, ?_⟩
    change (triangle face).Contains
      (QuarterCharts.coordinates radii (quarters face) (QuarterCharts.position radii (quarters face) time))
    rw [square.coordinates_position time original]
    exact inside
  · intro time inside
    exact square.coordinates_position time (insideSquare time inside)

/-- Assemble the exact original face charts over their indexed geometry and supplied observations. -/
public def charts (radii : Radii) {Observation : Fin 32 → Type*} (observed : ∀ face, Observation face) :
    Stellar.Charts 32 (PointOnLevel radii) Observation :=
  ⟨triangle, position radii, coordinates radii, Region radii, chart radii, observed⟩

/-- The assembled chart bank retains the same original parameter triangle. -/
public theorem charts_triangle (radii : Radii) {Observation : Fin 32 → Type*}
    (observed : ∀ face, Observation face) (face : Fin 32) :
    (charts radii observed).triangles face = triangle face := (rfl)

/-- The assembled chart bank retains the same original position map. -/
public theorem charts_position (radii : Radii) {Observation : Fin 32 → Type*}
    (observed : ∀ face, Observation face) (face : Fin 32) (time : Point Rational) :
    (charts radii observed).position face time = position radii face time := (rfl)

/-- Locate each original quartic point in one of the exact original curved triangles. -/
public def locate (radii : Radii) (point : PointOnLevel radii) :
    (face : Fin 32) × {time : Point Rational // (triangle face).Contains time ∧ position radii face time = point} :=
  let square := QuarterCharts.locate radii point
  let selected := Stellar.Triangle.UnitSquare.locate square.2.val square.2.property.1
  let face := Grid.ofCell (quarterIndex square.1.1) (quarterIndex square.1.2) selected.val
  have original := Grid.ofCell_readback (quarterIndex square.1.1) (quarterIndex square.1.2) selected.val
  ⟨face, square.2.val, by
    unfold triangle
    rw [show Grid.upperTriangle face = selected.val from original.2.2]
    exact selected.property, by
    unfold position quarters
    rw [show Grid.longitude face = quarterIndex square.1.1 from original.1,
      show Grid.profile face = quarterIndex square.1.2 from original.2.1,
      quarterAt_index, quarterAt_index]
    exact square.2.property.2⟩

end Purelib.Geometry.Space.Torus.TriangleCharts
