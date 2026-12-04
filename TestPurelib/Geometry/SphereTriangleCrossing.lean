module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Crossing

/-! # Original axis-triangle crossing clients -/

namespace TestPurelib.Geometry.SphereTriangleCrossing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

/-- The ordinary-import API classifies every open-quadrant point off its original chord. -/
example (quarter : Quadrant) (point : Point Rational)
    (xPositive : 0 < (Quadrant.unrotate quarter point).x)
    (yPositive : 0 < (Quadrant.unrotate quarter point).y)
    (offChord : (Quadrant.unrotate quarter point).x + (Quadrant.unrotate quarter point).y ≠ 1) :
    Crossing.triangle point ⟨0, 0⟩ (Quadrant.axis quarter) (Quadrant.axis (Quadrant.next quarter)) =
      if (Quadrant.unrotate quarter point).x + (Quadrant.unrotate quarter point).y < 1 then 1 else 0 :=
  axis_triangle_crossing quarter point xPositive yPositive offChord

/-- The original crossing is positive for a point strictly inside each rotated triangle. -/
example (quarter : Quadrant) :
    Crossing.triangle (Quadrant.rotate quarter ⟨1 / 4, 1 / 4⟩) ⟨0, 0⟩
      (Quadrant.axis quarter) (Quadrant.axis (Quadrant.next quarter)) = 1 := by
  have result := axis_triangle_crossing quarter (Quadrant.rotate quarter ⟨1 / 4, 1 / 4⟩)
  rw [Quadrant.unrotate_rotate] at result
  exact result (by decide) (by decide) (by decide)

/-- The original crossing vanishes outside each rotated triangle away from its chord. -/
example (quarter : Quadrant) :
    Crossing.triangle (Quadrant.rotate quarter ⟨1, 1⟩) ⟨0, 0⟩
      (Quadrant.axis quarter) (Quadrant.axis (Quadrant.next quarter)) = 0 := by
  have result := axis_triangle_crossing quarter (Quadrant.rotate quarter ⟨1, 1⟩)
  rw [Quadrant.unrotate_rotate] at result
  exact result (by decide) (by decide) (by decide)

/-- The strict ray excludes the positive-facing chord in the first quadrant. -/
example : Crossing.triangle ⟨1 / 2, 1 / 2⟩ ⟨0, 0⟩ (Quadrant.axis 0)
    (Quadrant.axis (Quadrant.next 0)) = 0 := by decide

/-- The opposite axis is included by the original half-open crossing rule. -/
example : Crossing.triangle ⟨0, 1 / 2⟩ ⟨0, 0⟩ (Quadrant.axis 0)
    (Quadrant.axis (Quadrant.next 0)) = 1 := by decide

/-- A vertex-height tie on the other axis retains the lower-endpoint rule. -/
example : Crossing.triangle ⟨1 / 2, 0⟩ ⟨0, 0⟩ (Quadrant.axis 0)
    (Quadrant.axis (Quadrant.next 0)) = 1 := by decide

end TestPurelib.Geometry.SphereTriangleCrossing
