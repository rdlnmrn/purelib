module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Point.Vector

/-!
# Actual closed chart-disk sectors and original scalar homotopy

The original four coordinate regions cover the same stereographic disk,
include their shared axes and center, and retain their actual contraction
law. The original coordinate point and disk witness remain unchanged inputs.
-/

namespace TestPurelib.Geometry.SphereSector

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic

/-- The original off-axis interior chart point lies in the first closed disk sector. -/
private def point : Point Rational := ⟨1 / 2, 1 / 2⟩

/-- The original disk and coordinate comparisons are checked independently at that actual point. -/
private theorem contains : Sector.Contains 0 point := by decide

/-- Every original chart-disk point retains a selected actual closed sector certificate. -/
example (original : Point Rational) (disk : InDisk original) :
    Sector.Contains (Sector.select original disk).val original := (Sector.select original disk).property

/-- All four original coordinate regions include their same actual chart center. -/
example (index : Quadrant) : Sector.Contains index (⟨0, 0⟩ : Point Rational) := Sector.contains_origin index

/-- The same actual original sector contains every retained scalar contraction on its closed unit interval. -/
example (index : Quadrant) (original : Point Rational) (contains : Sector.Contains index original)
    (factor : Rational) (lower : 0 ≤ factor) (upper : factor ≤ 1) :
    Sector.Contains index (Point.Vector.scale factor original) :=
  Sector.contains_scale index original contains factor lower upper

/-- The actual off-axis half contraction remains in its same original sector. -/
example : Sector.Contains 0 (Point.Vector.scale (1 / 2) point) :=
  Sector.contains_scale 0 point contains (1 / 2) (by decide) (by decide)

/-- The same original homotopy has its actual center and original-point endpoints. -/
example (original : Point Rational) :
    Point.Vector.scale 0 original = ⟨0, 0⟩ ∧ Point.Vector.scale 1 original = original := Sector.scale_endpoints original

/-- Different original closed regions retain their exact shared coordinate-axis intersection condition. -/
example (first second : Quadrant) (original : Point Rational) (different : first ≠ second)
    (firstContains : Sector.Contains first original) (secondContains : Sector.Contains second original) :
    original.x = 0 ∨ original.y = 0 :=
  Sector.intersection_axes first second original different firstContains secondContains

/-- Those same original intersections keep both actual radial boundary memberships. -/
example (first second : Quadrant) (original : Point Rational) (different : first ≠ second)
    (firstContains : Sector.Contains first original) (secondContains : Sector.Contains second original) :
    Sector.OnBoundary first original ∧ Sector.OnBoundary second original :=
  Sector.intersection_boundary first second original different firstContains secondContains

/-- An original positive coordinate pair selects the first actual quadrant. -/
example : (Quadrant.select (⟨1, 1⟩ : Point Rational)).val = 0 := by decide

/-- An original negative first coordinate and positive second coordinate select the next quadrant. -/
example : (Quadrant.select (⟨-1, 1⟩ : Point Rational)).val = 1 := by decide

/-- An original negative coordinate pair selects the half-turned quadrant. -/
example : (Quadrant.select (⟨-1, -1⟩ : Point Rational)).val = 2 := by decide

/-- The remaining original sign pair selects the terminal quarter. -/
example : (Quadrant.select (⟨1, -1⟩ : Point Rational)).val = 3 := by decide

/-- Original shared-axis points belong to both adjacent closed quadrants. -/
example : Quadrant.Contains 0 (⟨1, 0⟩ : Point Rational) ∧ Quadrant.Contains 3 (⟨1, 0⟩ : Point Rational) := by decide

/-- Every original initial unit axis belongs to its same actual closed quadrant. -/
example (index : Quadrant) : Quadrant.Contains index (Quadrant.axis index) := Quadrant.contains_axis index

/-- Every original terminal axis belongs to that same actual closed quadrant. -/
example (index : Quadrant) : Quadrant.Contains index (Quadrant.axis (Quadrant.next index)) :=
  Quadrant.contains_next_axis index

/-- The actual lower-chart image has the sign derived from its same original sector disk witness. -/
example (index : Quadrant) (original : Point Rational) (contains : Sector.Contains index original) :
    (Stereographic.position original).s ≤ 0 := Sector.lower_position index original contains

/-- The actual opposite-chart image has its corresponding original upper-hemisphere sign. -/
example (index : Quadrant) (original : Point Rational) (contains : Sector.Contains index original) :
    0 ≤ (Opposite.position original).s := Sector.upper_position index original contains

end TestPurelib.Geometry.SphereSector
