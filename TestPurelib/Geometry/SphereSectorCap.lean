module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Data.Rat.Fraction.Cast

/-!
# Actual rational coverage of the original triangle and chord cap

The point (one half, one half) is covered exactly by the original chord map,
although the center-radial unit-circle map cannot cover it rationally. The
same original sector and boundary bank remain the indices throughout.
-/

namespace TestPurelib.Geometry.SphereSectorCap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The same original twelve-entry boundary coefficient bank is supplied to every cap map. -/
private def boundaries : Boundaries := Boundaries.ofQuadrants

/-- Each original curved face is covered by its actual triangle and curved cap, using the same original coordinate. -/
example (face : Fin 8) (point : Point Rational) (inside : Cells.Contains face point) :
    Triangle.Contains (Cells.quadrant face) point ∨ Cap.Contains (Cells.quadrant face) point :=
  Cap.sector_cover _ point inside

/-- An original triangle point has explicit rational barycentric coordinates and exact affine recovery. -/
example (index : Quadrant) (point : Point Rational) (inside : Triangle.Contains index point) :
    0 ≤ (Quadrant.unrotate index point).x ∧ 0 ≤ (Quadrant.unrotate index point).y ∧
      (Quadrant.unrotate index point).x + (Quadrant.unrotate index point).y ≤ 1 ∧
      Triangle.parameterize index (Quadrant.unrotate index point).x (Quadrant.unrotate index point).y = point :=
  Triangle.covers index point inside

/-- The retained cap inverse has its same original rational coordinates and original bank/point indices. -/
example (index : Quadrant) (point : Point Rational) (inside : Cap.Contains index point) :
    (Cap.Parameters.ofPoint boundaries index point inside).val = Cap.coordinates index point :=
  Cap.Parameters.ofPoint_coordinates boundaries index point inside

/-- Every actual cap point has an exact bounded rational preimage in the same original stored chord map. -/
example (index : Quadrant) (point : Point Rational) (inside : Cap.Contains index point) :
    0 ≤ (Cap.coordinates index point).x ∧ (Cap.coordinates index point).x ≤ 1 ∧
      0 ≤ (Cap.coordinates index point).y ∧ (Cap.coordinates index point).y ≤ 1 ∧
      Cap.parameterize boundaries index (Cap.coordinates index point).x (Cap.coordinates index point).y = point :=
  Cap.covers boundaries index point inside

/-- The whole original parameter square maps into the actual cap with its retained original disk/quadrant domain. -/
example (index : Quadrant) (scale time : Rational) (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1)
    (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) : Cap.Contains index (Cap.parameterize boundaries index scale time) :=
  Cap.parameterize_contains boundaries index scale time scaleLower scaleUpper timeLower timeUpper

/-- The original half-axis chord point is actual original rational data. -/
private def midpoint : Point Rational := ⟨1 / 2, 1 / 2⟩

/-- That exact original point belongs to the original curved cap. -/
private theorem midpoint_cap : Cap.Contains 0 midpoint := by
  constructor
  · constructor
    · change radiusSquared.eval (Point.environment midpoint) ≤ 1
      rewrite [radiusSquared_eval]
      decide
    · constructor <;> decide
  · decide

/-- It also belongs to the original center-and-axes triangle. -/
example : Triangle.Contains 0 midpoint := ⟨midpoint_cap.1, by decide⟩

/-- Its exact chord coordinates are one half and one, with no radial square root. -/
example : Cap.coordinates 0 midpoint = (⟨1 / 2, 1⟩ : Point Rational) := by decide

/-- Its actual same stored chord map recovers both original coordinates. -/
example : Cap.parameterize boundaries 0 (Cap.coordinates 0 midpoint).x (Cap.coordinates 0 midpoint).y = midpoint :=
  (Cap.covers boundaries 0 midpoint midpoint_cap).2.2.2.2

/-- A rational point in the curved cap's interior retains its actual coordinates. -/
private def interior : Point Rational := ⟨3 / 5, 3 / 5⟩

/-- Its actual original disk and chord comparisons certify cap membership. -/
private theorem interior_cap : Cap.Contains 0 interior := by
  constructor
  · constructor
    · change radiusSquared.eval (Point.environment interior) ≤ 1
      rewrite [radiusSquared_eval]
      decide
    · constructor <;> decide
  · decide

/-- The actual rational inverse reads thirteen twentieths and two thirds. -/
example : Cap.coordinates 0 interior = (⟨Cast.fromInt 13 / Cast.fromInt 20, 2 / 3⟩ : Point Rational) := by decide

/-- The same original supplied coefficient bank recovers that exact original interior point. -/
example : Cap.parameterize boundaries 0 (Cap.coordinates 0 interior).x (Cap.coordinates 0 interior).y = interior :=
  (Cap.covers boundaries 0 interior interior_cap).2.2.2.2

/-- The actual cap and triangle meet only on their original unit-axis chord. -/
example (index : Quadrant) (point : Point Rational)
    (triangle : Triangle.Contains index point) (cap : Cap.Contains index point) :
    (Quadrant.unrotate index point).x + (Quadrant.unrotate index point).y = 1 :=
  Cap.intersection index point triangle cap

/-- The original circle is the cap's actual outer boundary at the same retained original parameter. -/
example (index : Quadrant) (time : Rational) :
    Cap.parameterize boundaries index 1 time = boundaries.point index 1 time :=
  Cap.parameterize_one boundaries index time

/-- The original triangle chord is exactly the cap's actual terminal boundary at the same rational scale. -/
example (index : Quadrant) (scale : Rational) :
    Cap.parameterize boundaries index scale 1 = Triangle.parameterize index (1 - scale) scale :=
  Cap.parameterize_terminal boundaries index scale

/-- The fixed original unit endpoint is handled by the actual inverse's constructive axis branch. -/
example : Cap.coordinates 0 (⟨1, 0⟩ : Point Rational) = (⟨0, 0⟩ : Point Rational) := by decide

/-- The supplied original positive chord and arc parameters are recovered by the same original actual inverse. -/
example (index : Quadrant) (scale time : Rational)
    (scalePositive : 0 < scale) (scaleUpper : scale ≤ 1) (timePositive : 0 < time) (timeUpper : time ≤ 1) :
    Cap.coordinates index (Cap.parameterize boundaries index scale time) = (⟨scale, time⟩ : Point Rational) :=
  Cap.coordinates_parameterize boundaries index scale time scalePositive scaleUpper timePositive timeUpper

/-- Equal original noncollapsed chord images retain both actual supplied parameter values. -/
example (index : Quadrant) (scale time otherScale otherTime : Rational)
    (scaleNonzero : scale ≠ 0) (timeNonzero : time ≠ 0)
    (same : Cap.parameterize boundaries index scale time = Cap.parameterize boundaries index otherScale otherTime) :
    scale = otherScale ∧ time = otherTime :=
  Cap.parameterize_injective boundaries index scale time otherScale otherTime scaleNonzero
    (Cap.parameterize_gap_ne_zero boundaries index scale time scaleNonzero timeNonzero) same

/-- The actual two collapsed parameter sides, and only those sides, represent the same fixed original axis. -/
example (index : Quadrant) (scale time : Rational) :
    Cap.parameterize boundaries index scale time = Quadrant.axis index ↔ scale = 0 ∨ time = 0 :=
  Cap.parameterize_axis boundaries index scale time

end TestPurelib.Geometry.SphereSectorCap
