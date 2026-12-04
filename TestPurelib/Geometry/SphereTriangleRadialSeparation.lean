module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Separation

/-! # Separation of original triangle contraction images -/

namespace TestPurelib.Geometry.SphereTriangleRadialSeparation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial

/-- The first original parameter box. -/
private def first : Box := ⟨0, 1 / 2, 0, 1, by decide, by decide⟩

/-- The second box shares the first box's scale boundary. -/
private def last : Box := ⟨1 / 2, 1, 0, 1, by decide, by decide⟩

/-- The original boxes have disjoint strict interiors, despite their shared edge. -/
private theorem separated : first.InteriorSeparated last := Or.inl (by decide)

/-- Actual strict parameter points in those boxes have different mapped images in every quadrant. -/
example (index : Quadrant) :
    parameterize index (1 / 4) (1 / 2) ≠ parameterize index (3 / 4) (1 / 2) := by
  have firstInside : first.StrictContains (⟨1 / 4, 1 / 2⟩ : Canonical) := by
    change (0 : Rational) < 1 / 4 ∧ 1 / 4 < 1 / 2 ∧ 0 < 1 / 2 ∧ 1 / 2 < 1
    decide
  have lastInside : last.StrictContains (⟨3 / 4, 1 / 2⟩ : Canonical) := by
    change (1 / 2 : Rational) < 3 / 4 ∧ 3 / 4 < 1 ∧ 0 < 1 / 2 ∧ 1 / 2 < 1
    decide
  exact strict_images_ne index first last separated ⟨1 / 4, 1 / 2⟩ ⟨3 / 4, 1 / 2⟩
    firstInside lastInside (by decide) (by decide)

/-- At the collapsed center, distinct times can have the same original image. -/
example (index : Quadrant) : parameterize index 0 0 = parameterize index 0 1 := by
  rw [parameterize_zero, parameterize_zero]

end TestPurelib.Geometry.SphereTriangleRadialSeparation
