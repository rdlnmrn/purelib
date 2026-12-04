module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygon
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation

/-! Ordinary clients retain the prepared map and the original chord endpoints. -/

namespace TestPurelib.Geometry.SphereCapRadialPolygon

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Cap.Map.RadialPolygon

private def boundaries : Boundaries := Boundaries.ofQuadrants
private def differentials := Boundaries.Differentials.ofCurves boundaries
private def preparations := Boundaries.Preparations.ofDifferentials differentials

/-- The two original edges contain the same-ray intersections in every quadrant. -/
example (index : Quadrant) :
    Contains (preparations.get index) (1 / 4) (3 / 4) (1 / 3) 1
      ((Cap.Map.ofPrepared (preparations.get index)).eval
        ⟨(1 / 4) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1, 1 / 2⟩) ∧
    Contains (preparations.get index) (1 / 4) (3 / 4) (1 / 3) 1
      ((Cap.Map.ofPrepared (preparations.get index)).eval
        ⟨(3 / 4) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1, 1 / 2⟩) :=
  radial_boundary _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- A genuinely interior scale uses the same original rectangle and quadrant. -/
example (index : Quadrant) :
    Contains (preparations.get index) (1 / 4) (3 / 4) (1 / 3) 1
      ((Cap.Map.ofPrepared (preparations.get index)).eval
        ⟨(1 / 2) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1, 1 / 2⟩) :=
  interior_example (preparations.get index)

/-- Every scale in an original cone rectangle is covered by its actual triangle. -/
example (index : Quadrant) (s : Purelib.Data.Rat.Fraction.Rational)
    (lower : 0 ≤ s) (upper : s ≤ 3 / 4) :
    Contains (preparations.get index) 0 (3 / 4) (1 / 3) 1
      ((Cap.Map.ofPrepared (preparations.get index)).eval
        ⟨s * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1, 1 / 2⟩) :=
  radial_zero_inner _ _ _ _ _ _ (by decide) lower upper
    (by decide) (by decide) (by decide) (by decide)

/-- A physical radius is accepted directly, with no supplied inverse witness. -/
example (index : Quadrant) :
    Contains (preparations.get index) 0 (3 / 4) (1 / 3) 1
      ((Cap.Map.ofPrepared (preparations.get index)).eval ⟨5 / 12, 1 / 2⟩) :=
  physical_radial_zero_inner _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Two interior radii on opposite sides of the original diagonal are covered. -/
example (index : Quadrant) :
    Contains (preparations.get index) (1 / 4) (3 / 4) (1 / 3) 1
      ((Cap.Map.ofPrepared (preparations.get index)).eval ⟨5 / 12, 1 / 2⟩) ∧
    Contains (preparations.get index) (1 / 4) (3 / 4) (1 / 3) 1
      ((Cap.Map.ofPrepared (preparations.get index)).eval ⟨7 / 30, 1 / 2⟩) :=
  ⟨physical_radial _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    physical_radial _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)⟩

/-- An ordinary client supplies a physical radius anywhere between both original chords. -/
example (index : Quadrant) (radius : Purelib.Data.Rat.Fraction.Rational)
    (lower : (1 / 4) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1 ≤ radius)
    (upper : radius ≤ (3 / 4) * Cap.Map.RayChord.factor (1 / 3) (1 / 2) 1) :
    Contains (preparations.get index) (1 / 4) (3 / 4) (1 / 3) 1
      ((Cap.Map.ofPrepared (preparations.get index)).eval ⟨radius, 1 / 2⟩) :=
  physical_radial _ _ _ _ _ _ _ (by decide) (by decide) lower upper
    (by decide) (by decide) (by decide) (by decide)

/-- A collapsed scale interval retains both original corner occurrences. -/
example (index : Quadrant) :
    Contains (preparations.get index) (1 / 2) (1 / 2) (1 / 3) 1
      ((Cap.Map.ofPrepared (preparations.get index)).eval ⟨5 / 12, 1 / 2⟩) :=
  physical_radial _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Coincident positive time endpoints have their own original collapsed chord. -/
example (index : Quadrant) :
    Contains (preparations.get index) (1 / 4) (3 / 4) (1 / 2) (1 / 2)
      ((Cap.Map.ofPrepared (preparations.get index)).eval ⟨1 / 2, 1 / 2⟩) :=
  physical_radial_coincident _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

end TestPurelib.Geometry.SphereCapRadialPolygon
