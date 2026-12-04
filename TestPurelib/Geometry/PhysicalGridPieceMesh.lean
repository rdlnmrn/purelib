module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceMesh

/-! Arbitrary original mesh and grid owners retain the closed overlap classification. -/

namespace TestPurelib.Geometry.PhysicalGridPieceMesh

open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap

example {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (index : Index observation tagged.reading.grid.productPartition)
    (overlap : ¬ (GridOverlap.sample index).box.Separated (targetBox index)) :
    let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
    let cell := Cell.build quarter (meshGridIndex tagged observation index)
    (tagged.reading.capCell cell).lower ≤ capReading quarter point ∧
      capReading quarter point ≤ (tagged.reading.capCell cell).upper := by
  have result := mesh_overlap_cap_classification tagged observation index overlap
  exact ⟨result.2.2.1, result.2.2.2.1⟩

example {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (capReading quarter))
    (index : Index observation tagged.reading.grid.productPartition)
    (overlap : ¬ (GridOverlap.sample index).box.Separated (targetBox index))
    (notChord : ¬ BoxChordCrossing (GridOverlap.sample index).box) :
    let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
    (capReading quarter (GridOverlap.sample index).tag.point = 0 ∧ capReading quarter point = 0) ∨
      (capReading quarter (GridOverlap.sample index).tag.point =
          signedReading quarter (GridOverlap.sample index).tag.point ∧
        capReading quarter point = signedReading quarter point) := by
  exact (mesh_overlap_cap_classification tagged observation index overlap).1.resolve_left notChord

end TestPurelib.Geometry.PhysicalGridPieceMesh
