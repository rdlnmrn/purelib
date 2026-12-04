module

public import Purelib.Geometry.Space.Sphere.Stereographic.Cells
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
public import Purelib.Geometry.Surfaces.Atlas.Partition

/-! # Strict cross-face separation of the original dissection maps -/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector (Boundaries)
open Purelib.Geometry.Surfaces.Atlas (CellFacesDisjoint)
open Purelib.RationalFunctions.Curve.RationalCurve

universe v

variable {Cell : Type v} (boundaries : Boundaries)
  (triangleCell capCell : Fin 8 → Cell) (cellFace : Cell → Fin 8)
  (boxes : Cell → Box) (maps : Cell → RationalMap) (word : List Cell)
  (triangleBox : ∀ face, boxes (triangleCell face) = Box.unit)
  (capBox : ∀ face, boxes (capCell face) = Box.unit)
  (prepared : ∀ face, Turning.Prepared (boundaries.curve (quadrant face) 1) 0 1)
  (triangleOriginal : ∀ face, maps (triangleCell face) = Sector.Triangle.Radial.Map.ofQuadrant (quadrant face))
  (capOriginal : ∀ face, maps (capCell face) = Sector.Cap.Map.ofPrepared (prepared face))
  (classified : ∀ cell, cell ∈ word → cell = triangleCell (cellFace cell) ∨ cell = capCell (cellFace cell))

include triangleBox capBox prepared triangleOriginal capOriginal classified

/-- A strict parameter of an active original dissection cell lies in its assigned physical face interior.

The classification selects the retained original triangle or cap and its
same preparation and parameter. Collapsed and boundary parameters are not
included in this strict statement.
-/
theorem cell_physical_interior (cell : Cell) (member : cell ∈ word) (point : Point Rational)
    (inside : (boxes cell).StrictContains ⟨point.x, point.y⟩) :
    Interior (cellFace cell) (position (cellFace cell) ((maps cell).eval point)) := by
  apply (position_interior_iff (cellFace cell) _).mpr
  rcases classified cell member with triangle | cap
  · have box := triangleBox (cellFace cell)
    have original := triangleOriginal (cellFace cell)
    rewrite [← triangle] at box original
    rewrite [box] at inside
    rewrite [original]
    exact Sector.Triangle.Radial.Map.strict_contains (quadrant (cellFace cell)) point
      inside.1 inside.2.1 inside.2.2.1 inside.2.2.2
  · have box := capBox (cellFace cell)
    have original := capOriginal (cellFace cell)
    rewrite [← cap] at box original
    rewrite [box] at inside
    rewrite [original]
    exact Sector.Cap.Map.strict_contains (prepared (cellFace cell)) point
      inside.1 inside.2.1 inside.2.2.1 inside.2.2.2.le

/-- Active original dissection cells on distinct faces have disjoint strict physical images.

The supplied word, face labels, map occurrences and preparations are retained.
This does not assert separation of boundary or collapsed parameter images.
-/
theorem cellFacesDisjoint : CellFacesDisjoint position cellFace boxes maps word := by
  intro first firstMember last lastMember different firstPoint firstInside _ lastPoint lastInside _ same
  have before := cell_physical_interior boundaries triangleCell capCell cellFace boxes maps word
    triangleBox capBox prepared triangleOriginal capOriginal classified first firstMember firstPoint firstInside
  have after := cell_physical_interior boundaries triangleCell capCell cellFace boxes maps word
    triangleBox capBox prepared triangleOriginal capOriginal classified last lastMember lastPoint lastInside
  exact (interior_disjoint (cellFace first) (cellFace last) different _)
    ⟨before, Eq.mpr (congrArg (Interior (cellFace last)) same) after⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

end
