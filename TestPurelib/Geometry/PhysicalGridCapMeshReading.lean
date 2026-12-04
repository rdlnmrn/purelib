module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.TaggedMeshReading

/-! # Original independent cap mesh and retained physical-grid tags -/

namespace TestPurelib.Geometry.PhysicalGridCapMeshReading

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)

/-- Any target value regroups over the original observation's overlap occurrences. -/
example {n : Nat} (grid : Grid.BoundaryGrid n) {mesh : Mesh Box.unit}
    {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (value : Grid.Index n → Rational) :
    ((indices observation grid.productPartition).map (fun index =>
      value (meshGridCoordinate grid index.2.1, meshGridCoordinate grid index.2.2) * content index)).sum =
      coordinateSum ((Grid.squares n).map value) * Grid.area n :=
  meshGridTarget_sum grid observation value

/-- Any original cap observation recovers the supplied reading's own cap-tag total. -/
example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter)) :
    ((indices observation reading.grid.productPartition).map (meshGridCapWeighted reading observation)).sum =
      reading.capTagTotal :=
  meshGridCapWeighted_sum reading observation

/-- The target fold does not identify or reconstruct the independent source bank. -/
example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source) :
    ((indices observation reading.grid.productPartition).map (meshGridCapWeighted reading observation)).sum =
      reading.capTagTotal :=
  meshGridCapWeighted_sum reading observation

end TestPurelib.Geometry.PhysicalGridCapMeshReading
