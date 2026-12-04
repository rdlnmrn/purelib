module

import Purelib.Examples.Geometry.Polytope.Cube
import Purelib.Examples.Geometry.Polytope.Cube.Diagonal.Subdivision
import Purelib.Examples.Geometry.Polytope.DentedTetrahedron
import Purelib.Examples.Geometry.Polytope.Pentagon
import Purelib.Examples.Geometry.Polytope.Tetrahedron
import Purelib.Geometry.Space.Polytope.Turning
import Purelib.Geometry.Space.Polytope.Flat
import Purelib.Geometry.Triangles.InteriorPoint
import Purelib.Data.Vector.Basic
meta import Purelib.Examples.Geometry.Polytope.Cube
meta import Purelib.Examples.Geometry.Polytope.DentedTetrahedron
meta import Purelib.Geometry.Space.Polytope.Flat
meta import Purelib.Geometry.Space.Polytope.Turning
meta import Purelib.Data.Rat.Fraction
-- Reduce the fixture's exact original facet fan length to the insertion shape of eleven plus one.
import Purelib.Geometry.Space.Polytope.Boundary

/-! # Certified observations and a planar facet subdivision of the original rational polytopes -/

namespace TestPurelib.Geometry.RationalPolytope

open Purelib.Examples.Geometry.Polytope
open Purelib.Geometry.Space.Polytope (Description PreparedFacets)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (Expression)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration

/-- A coarse starting request for the original face-local period preparations. -/
private def initial : CertifiedProgram.Request := ⟨0, 1, by decide +kernel⟩

/-- The total of the actual twelve-face cube defect sources compares to two revolutions. -/
example : NamedEquivalent (Cube.prepared.readings initial).total.name (CoherentNamed.Coherence.exact 2).name := by
  have paid := (Cube.prepared.readings initial).euler
  rw [Cube.euler] at paid
  exact paid

/-- Evaluate the actual normalized twelve-face cube reader at squared tolerance one sixteenth. -/
private def cubeObservationInRange : Bool :=
  let initial : CertifiedProgram.Request := ⟨0, 4, by decide +kernel⟩
  let request := Observation.Request.ofPositive (1 / 16) (by decide +kernel)
  let result := (Cube.prepared.readings initial).observeTotal request
  decide (7 / 4 < result.val.re ∧ result.val.re < 9 / 4)

/-- info: true -/
#guard_msgs in
#eval cubeObservationInRange

/-- An arbitrary positive rational request pays the actual mixed-metric tetrahedron's aggregate. -/
example (request : Observation.Request) :
    let actual := (Tetrahedron.prepared.readings initial).observeTotal request
    Purelib.Data.Gaussian.Norm.Basic.normSq
      (actual.val - (Tetrahedron.description.triangulation.eulerCharacteristic : Canonical)) < request.targetSq :=
  ((Tetrahedron.prepared.readings initial).observeTotal request).property

/-- The first original triangle exists in the checked nonempty fixture. -/
private def tetraFace : Fin Tetrahedron.description.entries.length := ⟨0, Tetrahedron.prepared.nonempty⟩

/-- The actual nonsquare face's Gaussian curvature vanishes at every rational chart point. -/
example (point : Point Rational) : (Tetrahedron.prepared.faceValues tetraFace point).curvature.gaussian = 0 :=
  Tetrahedron.prepared.faceValues_gaussian tetraFace point


end TestPurelib.Geometry.RationalPolytope
