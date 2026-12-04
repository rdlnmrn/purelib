module

public import Purelib.Geometry.Space.Torus.Parametrization
public import Purelib.Geometry.Gaussian.UnitCircle.Quarter.Chart
public import Purelib.Geometry.Surfaces.Atlas
public import Purelib.Geometry.Rational.Box.Basic

/-! # Original rational quarter-square charts of the ring torus

Each chart is the product of one longitude quarter and one profile
quarter, embedded into the original polynomial zero level. The checked
inverse uses the same original recovered circles and each quarter's
rational inverse. Their finite product covers every rational point of the
level.
-/

namespace Purelib.Geometry.Space.Torus.QuarterCharts

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Geometry.Gaussian.UnitCircle
open Quarter (UnitCircuitQuarter)
open Polygon (quarterPoint)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- An ambient rational point of the original ring torus quartic. -/
public abbrev PointOnLevel (radii : Radii) := {point : Vector3 Rational // quartic radii point = 0}

/-- Parameter membership in the original closed rational unit square. -/
@[expose] public def Domain (time : Point Rational) : Prop := Box.unit.Contains ⟨time.x, time.y⟩

/-- A quartic point belongs to the corresponding two original circle quarters. -/
public def Region (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (point : PointOnLevel radii) : Prop :=
  let original := Torus.parameters radii point.val point.property
  Quarter.Contains quarters.1 original.1.value ∧ Quarter.Contains quarters.2 original.2.value

/-- Embed the actual two quarter parameters into the original quartic. -/
public def position (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) : PointOnLevel radii :=
  let longitude := quarterPoint quarters.1 time.x
  let profile := quarterPoint quarters.2 time.y
  ⟨Torus.position radii longitude profile, Torus.position_quartic radii longitude profile⟩

/-- Read the actual two original parametrized circles in the displayed level point. -/
public theorem position_value (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) :
    (position radii quarters time).val =
      Torus.position radii (quarterPoint quarters.1 time.x) (quarterPoint quarters.2 time.y) := (rfl)

/-- Recover the original quarter parameters using the same two circles of the given level point. -/
public def coordinates (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (point : PointOnLevel radii) : Point Rational :=
  let original := Torus.parameters radii point.val point.property
  ⟨Quarter.parameter quarters.1 original.1.value, Quarter.parameter quarters.2 original.2.value⟩

/-- The two actual quarter maps and their inverses identify the stated square and original level region. -/
public theorem chart (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter) :
    Chart (position radii quarters) (coordinates radii quarters) Domain (Region radii quarters) where
  image_mem := fun time inside => by
    unfold Region
    dsimp only [position]
    rw [Torus.parameters_position]
    exact ⟨Quarter.point_inside quarters.1 time.x inside.1 inside.2.1,
      Quarter.point_inside quarters.2 time.y inside.2.2.1 inside.2.2.2⟩
  coordinates_mem := fun point inside => by
    let original := Torus.parameters radii point.val point.property
    have longitude := Quarter.point_parameter quarters.1 original.1 inside.1
    have profile := Quarter.point_parameter quarters.2 original.2 inside.2
    exact ⟨longitude.1, longitude.2.1, profile.1, profile.2.1⟩
  coordinates_position := fun time _ => by
    dsimp only [coordinates, position]
    rw [Torus.parameters_position]
    exact Point.ext (Quarter.parameter_point quarters.1 time.x) (Quarter.parameter_point quarters.2 time.y)
  position_coordinates := fun point inside => by
    let original := Torus.parameters radii point.val point.property
    have longitude := Quarter.point_parameter quarters.1 original.1 inside.1
    have profile := Quarter.point_parameter quarters.2 original.2 inside.2
    apply Subtype.ext
    change Torus.position radii (quarterPoint quarters.1 (Quarter.parameter quarters.1 original.1.value))
      (quarterPoint quarters.2 (Quarter.parameter quarters.2 original.2.value)) = point.val
    rw [longitude.2.2, profile.2.2]
    exact Torus.position_parameters radii point.val point.property

/-- Locate every original quartic point in one checked rational quarter square.

The two selected quarters come from the actual original recovered circle
coordinates. Cardinal endpoints use the deterministic quarter selections.
Both checked original time values and the exact reconstructed point are
retained.
-/
public def locate (radii : Radii) (point : PointOnLevel radii) :
    (quarters : UnitCircuitQuarter × UnitCircuitQuarter) ×
      {time : Point Rational // Domain time ∧ position radii quarters time = point} :=
  let original := Torus.parameters radii point.val point.property
  let longitude := Quarter.select original.1.value
  let profile := Quarter.select original.2.value
  let quarters := (longitude.val, profile.val)
  let time : Point Rational := ⟨Quarter.parameter quarters.1 original.1.value,
    Quarter.parameter quarters.2 original.2.value⟩
  have first := Quarter.point_parameter longitude.val original.1 longitude.property
  have second := Quarter.point_parameter profile.val original.2 profile.property
  ⟨quarters, time, ⟨first.1, first.2.1, second.1, second.2.1⟩, by
    apply Subtype.ext
    change Torus.position radii (quarterPoint longitude.val (Quarter.parameter longitude.val original.1.value))
      (quarterPoint profile.val (Quarter.parameter profile.val original.2.value)) = point.val
    rw [first.2.2, second.2.2]
    exact Torus.position_parameters radii point.val point.property⟩

end Purelib.Geometry.Space.Torus.QuarterCharts
