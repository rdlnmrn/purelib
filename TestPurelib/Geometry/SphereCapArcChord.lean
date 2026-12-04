module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.ArcChord
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Area
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.Tactic.Ring

/-! Ordinary clients read the same prepared circle and cap at actual parameters. -/

namespace TestPurelib.Geometry.SphereCapArcChord

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.RationalFunctions.Curve.RationalCurve
open Cap.Map.ArcChord

private def boundaries : Boundaries := Boundaries.ofQuadrants
private def differentials := Boundaries.Differentials.ofCurves boundaries
private def preparations := Boundaries.Preparations.ofDifferentials differentials

/-- The exact endpoint distance is available to ordinary clients with arbitrary prepared input. -/
example {source : Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (source.curve index 1) 0 1) (c d : Rational) :
    ((arc prepared c).x - (arc prepared d).x) ^ 2 +
      ((arc prepared c).y - (arc prepared d).y) ^ 2 =
      4 * (d - c) ^ 2 / ((c ^ 2 + 1) * (d ^ 2 + 1)) :=
  arc_distance_squared prepared c d

/-- Arbitrary convex chord readings retain the squared-width radial floor in every quadrant. -/
example (index : Quadrant) (c d weight : Rational) (lower : 0 ≤ weight) (upper : weight ≤ 1) :
    1 - (d - c) ^ 2 ≤ (chord (preparations.get index) c d weight).x ^ 2 +
        (chord (preparations.get index) c d weight).y ^ 2 ∧
      (chord (preparations.get index) c d weight).x ^ 2 +
        (chord (preparations.get index) c d weight).y ^ 2 ≤ 1 :=
  chord_radius_bounds (preparations.get index) c d weight lower upper

/-- Coincident endpoints and zero weight satisfy the radial bounds. -/
example (index : Quadrant) (c : Rational) :
    1 - (c - c) ^ 2 ≤ (chord (preparations.get index) c c 0).x ^ 2 +
        (chord (preparations.get index) c c 0).y ^ 2 ∧
      (chord (preparations.get index) c c 0).x ^ 2 +
        (chord (preparations.get index) c c 0).y ^ 2 ≤ 1 :=
  chord_radius_bounds (preparations.get index) c c 0 (by decide) (by decide)

/-- The other endpoint weight satisfies the same bound without an ordering of endpoints. -/
example (index : Quadrant) (c d : Rational) :
    1 - (d - c) ^ 2 ≤ (chord (preparations.get index) c d 1).x ^ 2 +
        (chord (preparations.get index) c d 1).y ^ 2 ∧
      (chord (preparations.get index) c d 1).x ^ 2 +
        (chord (preparations.get index) c d 1).y ^ 2 ≤ 1 :=
  chord_radius_bounds (preparations.get index) c d 1 (by decide) (by decide)

/-- A genuine prepared quarter-circle midpoint reads the exact rational coordinates. -/
example : arc (preparations.get 0) (1 / 2) = (⟨3 / 5, 4 / 5⟩ : Point Rational) := by
  rewrite [arc_readback]
  decide

/-- The original cap at zero scale collapses at its original axis in every quadrant. -/
example (index : Quadrant) (time : Rational) : cap (preparations.get index) 0 time = ⟨1, 0⟩ := by
  rewrite [cap_readback]
  apply Point.ext <;> ring1

/-- The first residual identity remains available at coincident endpoints. -/
example (index : Quadrant) (time : Rational) :
    ((time - time) * (arc (preparations.get index) time).x -
      (time - time) * (arc (preparations.get index) time).x -
      (time - time) * (arc (preparations.get index) time).x) *
      ((time ^ 2 + 1) * (time ^ 2 + 1) * (time ^ 2 + 1)) =
      2 * (time - time) * (time - time) * (time - time) *
        (1 - time * time - time * (time + time)) :=
  arc_x_deviation (preparations.get index) time time time

/-- The fixed-scale second residual uses the same preparation in every rotated quadrant. -/
example (index : Quadrant) (scale c t d : Rational) :
    ((d - c) * (cap (preparations.get index) scale t).y -
      (d - t) * (cap (preparations.get index) scale c).y -
      (t - c) * (cap (preparations.get index) scale d).y) *
      ((t ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) =
      scale * (2 * (t - c) * (d - c) * (d - t) * (c + d + t - c * d * t)) :=
  cap_y_deviation (preparations.get index) scale c t d

/-- The executable endpoint weight is one half at the actual rational midpoint. -/
example : weight 0 (1 / 4) (1 / 2) = (1 / 2 : Rational) := by decide

/-- A zero-width interval selects zero weight without division by its width. -/
example : weight (1 / 2) (1 / 2) (1 / 2) = (0 : Rational) := by decide

/-- The interpolation corners retain the rectangle's original four occurrences. -/
example (index : Quadrant) (a b c d : Rational) :
    Cap.Map.rectangleVertices (preparations.get index) a b c d =
      [(Cap.Map.ofPrepared (preparations.get index)).eval ⟨a, c⟩,
       (Cap.Map.ofPrepared (preparations.get index)).eval ⟨b, c⟩,
       (Cap.Map.ofPrepared (preparations.get index)).eval ⟨b, d⟩,
       (Cap.Map.ofPrepared (preparations.get index)).eval ⟨a, d⟩] := rfl

/-- Both zero-width intervals retain the exact same prepared-map interpolation and bound. -/
example (index : Quadrant) :
    originalCapChord (preparations.get index) (1 / 2) (1 / 4) (1 / 4)
        (weight (1 / 4) (1 / 4) (1 / 4)) =
      rectangleChord (preparations.get index) (1 / 2) (1 / 2) (1 / 4) (1 / 4)
        (weight (1 / 2) (1 / 2) (1 / 2)) (weight (1 / 4) (1 / 4) (1 / 4)) ∧
    (((Cap.Map.ofPrepared (preparations.get index)).eval ⟨1 / 2, 1 / 4⟩).x -
      (rectangleChord (preparations.get index) (1 / 2) (1 / 2) (1 / 4) (1 / 4)
        (weight (1 / 2) (1 / 2) (1 / 2)) (weight (1 / 4) (1 / 4) (1 / 4))).x) ^ 2 +
    (((Cap.Map.ofPrepared (preparations.get index)).eval ⟨1 / 2, 1 / 4⟩).y -
      (rectangleChord (preparations.get index) (1 / 2) (1 / 2) (1 / 4) (1 / 4)
        (weight (1 / 2) (1 / 2) (1 / 2)) (weight (1 / 4) (1 / 4) (1 / 4))).y) ^ 2 ≤
      72 * ((1 / 4 : Rational) - 1 / 4) ^ 4 := by
  exact (rectangle_chord_interpolation (preparations.get index) (1 / 2) (1 / 2) (1 / 2)
    (1 / 4) (1 / 4) (1 / 4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).2.2.2.2

/-- A noncollapsed rectangle computes both midpoint weights in every quadrant. -/
example (index : Quadrant) :
    originalCapChord (preparations.get index) (1 / 2) 0 (1 / 2) (weight 0 (1 / 4) (1 / 2)) =
      rectangleChord (preparations.get index) 0 1 0 (1 / 2)
        (weight 0 (1 / 2) 1) (weight 0 (1 / 4) (1 / 2)) :=
  (rectangle_chord_interpolation (preparations.get index) 0 (1 / 2) 1 0 (1 / 4) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).2.2.2.2.1

/-- The actual third-quadrant cap map and its actual endpoint chord satisfy the squared gap. -/
example :
    (((Cap.Map.ofPrepared (preparations.get 3)).eval ⟨1 / 2, 1 / 4⟩).x -
        (originalCapChord (preparations.get 3) (1 / 2) 0 (1 / 2) (weight 0 (1 / 4) (1 / 2))).x) ^ 2 +
      (((Cap.Map.ofPrepared (preparations.get 3)).eval ⟨1 / 2, 1 / 4⟩).y -
        (originalCapChord (preparations.get 3) (1 / 2) 0 (1 / 2) (weight 0 (1 / 4) (1 / 2))).y) ^ 2 ≤
      (72 : Rational) * ((1 / 2) - 0) ^ 4 := by
  have bound := original_cap_chord_squared_bound (preparations.get 3) (1 / 2) 0 (1 / 4) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact bound

/-- The actual coincident endpoint arc chord has zero squared deviation in every quadrant. -/
example (index : Quadrant) :
    ((((preparations.get index).rationalMap 1).eval ⟨0, 1 / 2⟩).x -
        (originalChord (preparations.get index) (1 / 2) (1 / 2)
          (weight (1 / 2) (1 / 2) (1 / 2))).x) ^ 2 +
      ((((preparations.get index).rationalMap 1).eval ⟨0, 1 / 2⟩).y -
        (originalChord (preparations.get index) (1 / 2) (1 / 2)
          (weight (1 / 2) (1 / 2) (1 / 2))).y) ^ 2 ≤ (0 : Rational) := by
  have bound := original_chord_squared_bound (preparations.get index) (1 / 2) (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide)
  have scalar : (72 : Rational) * ((1 / 2) - (1 / 2)) ^ 4 = 0 := by ring1
  rewrite [scalar] at bound
  exact bound

end TestPurelib.Geometry.SphereCapArcChord
