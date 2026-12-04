module

public import Purelib.Examples.Geometry.Sphere.StellarMesh
public import Purelib.Geometry.Plane.Metric.Curvature.Expressions
public import Purelib.Geometry.Space.Sphere.Implicit.Curvature
public import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric.Curvature

/-! # The original curved mesh realizes the sparse unit-sphere level -/

namespace Purelib.Examples.Geometry.Sphere.StellarMesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Connection Curvature)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation

variable {vertices faces : Nat}

/-- Every original mesh chart position zeros the original sparse sphere equation. -/
public theorem position_equation (supplied : Stellar.Mesh Octahedron.owner charts vertices faces)
    (cell : Fin faces) (point : Point Rational) :
    Sphere.equation.eval (Sphere.environment (charts.position (supplied.source cell) point)) = 0 := by
  apply (Sphere.equation_zero_iff_unit _).mpr
  rw [position_readback]
  exact Cells.position_unit _ _

/-- Locate a zero of the original equation in the supplied curved sphere mesh.

The same hemisphere and sector inverses select the original chart. The
result retains the exact original ambient coordinates, the current mesh
triangle containing the parameter, and the original chart inverse.
-/
public def locateEquation (supplied : Stellar.Mesh Octahedron.owner charts vertices faces)
    (point : Fin 3 → Rational) (zero : Sphere.equation.eval point = 0) :
    let ambient : Vector3 Rational := ⟨point 0, point 1, point 2⟩
    (cell : Fin faces) × { parameter : Point Rational //
      (supplied.triangles cell).Contains parameter ∧
      charts.position (supplied.source cell) parameter = ambient ∧
      charts.coordinates (supplied.source cell) ambient = parameter } := by
  let ambient : Vector3 Rational := ⟨point 0, point 1, point 2⟩
  let saved := locate supplied ambient ((Sphere.equation_zero_iff point).mp zero)
  let cell := saved.1
  let parameter := saved.2.val
  have image := saved.2.property.2
  have parent := supplied.contained cell parameter saved.2.property.1
  have inverse := (charts.chart (supplied.source cell)).coordinates_position parameter parent
  rw [image] at inverse
  exact ⟨cell, parameter, saved.2.property.1, image, inverse⟩

/-- The original sampled Gaussian scalar equals the equation's curvature at the same physical point.

The original metric and its retained connection and curvature expressions
belong to the actual mesh chart. The equation evaluates its own ambient
derivatives at the exact position of that chart parameter.
-/
public theorem chart_gaussian_eq_equation (supplied : Stellar.Mesh Octahedron.owner charts vertices faces)
    (cell : Fin faces) (point : Point Rational) :
    ∀ {partials : Field.Expressions (charts.observed (supplied.source cell))}
      {connection : Connection.Expressions (charts.observed (supplied.source cell)) partials}
      (curvature : Curvature.Expressions connection),
      (charts.observed (supplied.source cell)).Admitted point →
      curvature.gaussian.eval (Point.environment point) =
        Sphere.gaussian (Sphere.environment (charts.position (supplied.source cell) point)) := by
  have equationOne := Sphere.gaussian_one _ (position_equation supplied cell point)
  rw [equationOne, metric_readback]
  intro _ _ curvature admitted
  exact Sector.Triangle.compactMetric_gaussian_one_of_admitted (Cells.quadrant (supplied.source cell))
    curvature point admitted

end Purelib.Examples.Geometry.Sphere.StellarMesh
