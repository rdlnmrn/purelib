module

import Purelib.Examples.Geometry.Sphere.CubeRadial
meta import Purelib.Examples.Geometry.Sphere.CubeRadial

/-! # The original sphere equation on coned cube tetrahedra -/

namespace TestPurelib.Geometry.SphereImplicitCube

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Examples.Geometry.Polytope
open Purelib.Examples.Geometry.Sphere
open Purelib.Geometry.Space
open Purelib.Geometry.Triangles
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The first original outward triangle in the checked cube's actual fan. -/
private def firstFace : CubeRadial.Face := ⟨0, by rw [Cube.triangle_count]; decide⟩

/-- Check the linear zero and one actual curved refinement along a nonsquare corner direction. -/
private def cornerChecks : Bool :=
  let a : (0 : Rational) ≤ 0 := by decide
  let total : (0 : Rational) + 0 ≤ 1 := by decide
  let ray := CubeRadial.ray 0 0 a a total
  let direction := CubeRadial.endpoint firstFace 0 0 a a total
  let bracket := CubeRadial.bracket firstFace 0 0 a a total
  let refined := Bracket.latest (bracket.refine 1)
  direction.quadrance == 12 && ray.affineZero (CubeRadial.values firstFace) == 1 / 12 &&
    refined.interval.lower == 1 / 8 && refined.interval.upper == 9 / 16

#guard cornerChecks

/-- A nonaxis rational point of the original polynomial sphere. -/
private def point : Vector3 Rational := ⟨3 / 5, 4 / 5, 0⟩

/-- Check the original sparse polynomial at the chosen point via its ambient quadrance. -/
private theorem point_zero : Sphere.equation.eval (Sphere.environment point) = 0 := by
  apply (Sphere.equation_zero_iff_unit point).mpr
  unfold point
  decide +kernel

/-- Check that the actual executable cube fan search recovers the same chosen sphere point. -/
private def locateChecks : Bool :=
  let found := CubeRadial.locate point point_zero
  let direction := CubeRadial.expand (Cube.body.facePosition found.1 (Radial.map.eval found.2.2.val))
  let time := CubeRadial.zeroTime point
  let recovered := Vector3.scale time direction
  time == 2 / 5 && recovered.t == point.t && recovered.r == point.r && recovered.s == point.s

#guard locateChecks

/-- The independently checked retained cube section has Euler count two. -/
example : Cube.body.triangulation.eulerCharacteristic = 2 := CubeRadial.euler

end TestPurelib.Geometry.SphereImplicitCube
