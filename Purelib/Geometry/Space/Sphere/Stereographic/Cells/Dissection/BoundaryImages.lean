module

public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Partition
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection
import Purelib.Tactic.Ring

/-!
# Original sphere cell boundary images

Each statement uses the original bounded square parameter and its original
face. The four side implications remain simultaneous, including at corners.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector (Boundaries)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
open Purelib.Geometry.Surfaces.Atlas (CellPreimage)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- A closed unit-square point outside its open square belongs to an original side. -/
theorem unit_boundary_sides (point : Point Rational)
    (inside : Box.unit.Contains ⟨point.x, point.y⟩)
    (boundary : ¬ Box.unit.StrictContains ⟨point.x, point.y⟩) :
    point.x = 0 ∨ point.x = 1 ∨ point.y = 0 ∨ point.y = 1 := by
  by_cases x0 : point.x = 0
  · exact Or.inl x0
  by_cases x1 : point.x = 1
  · exact Or.inr (Or.inl x1)
  by_cases y0 : point.y = 0
  · exact Or.inr (Or.inr (Or.inl y0))
  by_cases y1 : point.y = 1
  · exact Or.inr (Or.inr (Or.inr y1))
  · exact False.elim (boundary ⟨lt_of_le_of_ne inside.1 (Ne.symm x0),
      lt_of_le_of_ne inside.2.1 x1, lt_of_le_of_ne inside.2.2.1 (Ne.symm y0),
      lt_of_le_of_ne inside.2.2.2 y1⟩)

/-- The original triangle's four side readings retain their actual square coordinates.

The first side is the center, the second the shared chord, and the last two
are the two radial spokes. Each implication is available independently.
-/
theorem triangle_boundary_images (face : Fin 8) (map : RationalMap)
    (original : map = Radial.Map.ofQuadrant (quadrant face)) (point : Point Rational) :
    (point.x = 0 → position face (map.eval point) = position face ⟨0, 0⟩) ∧
    (point.x = 1 → position face (map.eval point) =
      position face (Radial.chord (quadrant face) point.y)) ∧
    (point.y = 0 → position face (map.eval point) =
      position face (Sector.Triangle.parameterize (quadrant face) point.x 0)) ∧
    (point.y = 1 → position face (map.eval point) =
      position face (Sector.Triangle.parameterize (quadrant face) 0 point.x)) := by
  rewrite [original, Radial.Map.eval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro side
    rewrite [side, Radial.parameterize_zero]
    rfl
  · intro side
    rewrite [side, Radial.parameterize_one]
    rfl
  · intro side
    rewrite [side, Radial.parameterize_readback]
    congr 2 <;> ring1
  · intro side
    rewrite [side, Radial.parameterize_readback]
    congr 2 <;> ring1

/-- The original cap's four side readings retain its actual prepared arc.

Zero scale and initial time both collapse to the same axis; unit scale is the
outer arc and terminal time is the chord at the original scale parameter.
-/
theorem cap_boundary_images {boundaries : Boundaries} (face : Fin 8)
    (prepared : Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
    (map : RationalMap) (original : map = Sector.Cap.Map.ofPrepared prepared) (point : Point Rational) :
    (point.x = 0 → position face (map.eval point) = position face (Plane.Quadrant.axis (quadrant face))) ∧
    (point.x = 1 → position face (map.eval point) =
      position face (boundaries.point (quadrant face) 1 point.y)) ∧
    (point.y = 0 → position face (map.eval point) = position face (Plane.Quadrant.axis (quadrant face))) ∧
    (point.y = 1 → position face (map.eval point) =
      position face (Sector.Triangle.parameterize (quadrant face) (1 - point.x) point.x)) := by
  rewrite [original, Sector.Cap.Map.eval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro side
    rewrite [side, Sector.Cap.parameterize_zero]
    rfl
  · intro side
    rewrite [side, Sector.Cap.parameterize_one]
    rfl
  · intro side
    rewrite [side, Sector.Cap.parameterize_initial]
    rfl
  · intro side
    rewrite [side, Sector.Cap.parameterize_terminal]
    rfl

/-- The two original physical chord images use the exchanged square coordinates. -/
theorem chord_images {boundaries : Boundaries} (face : Fin 8)
    (prepared : Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
    (triangle cap : RationalMap) (triangleOriginal : triangle = Radial.Map.ofQuadrant (quadrant face))
    (capOriginal : cap = Sector.Cap.Map.ofPrepared prepared) (time : Rational) :
    position face (triangle.eval ⟨1, time⟩) = position face (cap.eval ⟨time, 1⟩) :=
  congrArg (position face) (Sector.Dissection.chord_points prepared triangleOriginal capOriginal time)

/-- A retained original boundary preimage keeps its bounded parameter and at least one actual side. -/
theorem preimage_boundary_sides {Cell : Type} {cellFace : Cell → Fin 8}
    {boxes : Cell → Box} {maps : Cell → RationalMap} {word : List Cell}
    {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage position cellFace boxes maps word face ambient)
    (box : boxes saved.1 = Box.unit)
    (boundary : ¬ (boxes saved.1).StrictContains ⟨saved.2.val.x, saved.2.val.y⟩) :
    (0 ≤ saved.2.val.x ∧ saved.2.val.x ≤ 1 ∧ 0 ≤ saved.2.val.y ∧ saved.2.val.y ≤ 1) ∧
    (saved.2.val.x = 0 ∨ saved.2.val.x = 1 ∨ saved.2.val.y = 0 ∨ saved.2.val.y = 1) ∧
    position face ((maps saved.1).eval saved.2.val) = ambient := by
  have inside : Box.unit.Contains ⟨saved.2.val.x, saved.2.val.y⟩ :=
    (congrArg (fun b : Box => b.Contains ⟨saved.2.val.x, saved.2.val.y⟩) box).mp
      saved.2.property.2.2.1
  have onBoundary : ¬ Box.unit.StrictContains ⟨saved.2.val.x, saved.2.val.y⟩ :=
    fun strict => boundary ((congrArg (fun b : Box =>
      b.StrictContains ⟨saved.2.val.x, saved.2.val.y⟩) box).mpr strict)
  exact ⟨inside, unit_boundary_sides saved.2.val inside onBoundary, saved.2.property.2.2.2.2⟩

/-- A saved triangle boundary preimage retains its bounds, side memberships and physical readings.

Each side implication concerns the same stored cell and parameter; simultaneous
memberships remain available at corners and at the collapsed center.
-/
theorem preimage_triangle_boundary {Cell : Type} {cellFace : Cell → Fin 8}
    {boxes : Cell → Box} {maps : Cell → RationalMap} {word : List Cell}
    {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage position cellFace boxes maps word face ambient)
    (box : boxes saved.1 = Box.unit)
    (original : maps saved.1 = Radial.Map.ofQuadrant (quadrant face))
    (boundary : ¬ (boxes saved.1).StrictContains ⟨saved.2.val.x, saved.2.val.y⟩) :
    (0 ≤ saved.2.val.x ∧ saved.2.val.x ≤ 1 ∧ 0 ≤ saved.2.val.y ∧ saved.2.val.y ≤ 1) ∧
    (saved.2.val.x = 0 ∨ saved.2.val.x = 1 ∨ saved.2.val.y = 0 ∨ saved.2.val.y = 1) ∧
    (saved.2.val.x = 0 → ambient = position face ⟨0, 0⟩) ∧
    (saved.2.val.x = 1 → ambient = position face (Radial.chord (quadrant face) saved.2.val.y)) ∧
    (saved.2.val.y = 0 → ambient = position face
      (Sector.Triangle.parameterize (quadrant face) saved.2.val.x 0)) ∧
    (saved.2.val.y = 1 → ambient = position face
      (Sector.Triangle.parameterize (quadrant face) 0 saved.2.val.x)) := by
  have sides := preimage_boundary_sides saved box boundary
  have readings := triangle_boundary_images face _ original saved.2.val
  have image := saved.2.property.2.2.2.2
  exact ⟨sides.1, sides.2.1, fun h => image.symm.trans (readings.1 h),
    fun h => image.symm.trans (readings.2.1 h),
    fun h => image.symm.trans (readings.2.2.1 h),
    fun h => image.symm.trans (readings.2.2.2 h)⟩

/-- A saved cap boundary preimage retains its bounds, side memberships and physical readings.

The same original prepared arc determines the outer side, while both collapsed
sides and the terminal chord retain the original parameter and physical face.
-/
theorem preimage_cap_boundary {Cell : Type} {cellFace : Cell → Fin 8}
    {boxes : Cell → Box} {maps : Cell → RationalMap} {word : List Cell}
    {face : Fin 8} {ambient : Vector3 Rational} {boundaries : Boundaries}
    (prepared : Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
    (saved : CellPreimage position cellFace boxes maps word face ambient)
    (box : boxes saved.1 = Box.unit)
    (original : maps saved.1 = Sector.Cap.Map.ofPrepared prepared)
    (boundary : ¬ (boxes saved.1).StrictContains ⟨saved.2.val.x, saved.2.val.y⟩) :
    (0 ≤ saved.2.val.x ∧ saved.2.val.x ≤ 1 ∧ 0 ≤ saved.2.val.y ∧ saved.2.val.y ≤ 1) ∧
    (saved.2.val.x = 0 ∨ saved.2.val.x = 1 ∨ saved.2.val.y = 0 ∨ saved.2.val.y = 1) ∧
    (saved.2.val.x = 0 → ambient = position face (Plane.Quadrant.axis (quadrant face))) ∧
    (saved.2.val.x = 1 → ambient = position face (boundaries.point (quadrant face) 1 saved.2.val.y)) ∧
    (saved.2.val.y = 0 → ambient = position face (Plane.Quadrant.axis (quadrant face))) ∧
    (saved.2.val.y = 1 → ambient = position face
      (Sector.Triangle.parameterize (quadrant face) (1 - saved.2.val.x) saved.2.val.x)) := by
  have sides := preimage_boundary_sides saved box boundary
  have readings := cap_boundary_images face prepared _ original saved.2.val
  have image := saved.2.property.2.2.2.2
  exact ⟨sides.1, sides.2.1, fun h => image.symm.trans (readings.1 h),
    fun h => image.symm.trans (readings.2.1 h),
    fun h => image.symm.trans (readings.2.2.1 h),
    fun h => image.symm.trans (readings.2.2.2 h)⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

end
