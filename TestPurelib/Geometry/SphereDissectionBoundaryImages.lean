module

import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.BoundaryImages
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral

/-! # Original sphere integral bank boundary readings -/

namespace TestPurelib.Geometry.SphereDissectionBoundaryImages

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (CellPreimage)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral

/-- The original triangle bank reads the center for every collapsed time. -/
example (face : Fin 8) (time : Rational) :
    Cells.position face ((triangleMaps.get (Cells.quadrant face)).eval ⟨0, time⟩) =
      Cells.position face ⟨0, 0⟩ :=
  (Cells.Dissection.triangle_boundary_images face _ (triangleMaps_get _) ⟨0, time⟩).1 rfl

/-- The original cap bank collapses both zero-scale and initial-time sides to the same axis. -/
example (face : Fin 8) (scale time : Rational) :
    Cells.position face ((capMaps.get (Cells.quadrant face)).eval ⟨0, time⟩) =
      Cells.position face ((capMaps.get (Cells.quadrant face)).eval ⟨scale, 0⟩) := by
  have zero := (Cells.Dissection.cap_boundary_images face (preparations.get (Cells.quadrant face))
    _ (capMaps_get _) ⟨0, time⟩).1 rfl
  have initial := (Cells.Dissection.cap_boundary_images face (preparations.get (Cells.quadrant face))
    _ (capMaps_get _) ⟨scale, 0⟩).2.2.1 rfl
  exact zero.trans initial.symm

/-- Both original map banks read the shared physical chord at exchanged coordinates. -/
example (face : Fin 8) (time : Rational) :
    Cells.position face ((triangleMaps.get (Cells.quadrant face)).eval ⟨1, time⟩) =
      Cells.position face ((capMaps.get (Cells.quadrant face)).eval ⟨time, 1⟩) :=
  Cells.Dissection.chord_images face (preparations.get (Cells.quadrant face)) _ _
    (triangleMaps_get _) (capMaps_get _) time

/-- A corner simultaneously belongs to two original square sides. -/
example : (⟨0, 0⟩ : Point Rational).x = 0 ∧ (⟨0, 0⟩ : Point Rational).y = 0 := ⟨rfl, rfl⟩

/-- A retained triangle preimage reads its own center when its stored scale vanishes. -/
example {Cell : Type} {cellFace : Cell → Fin 8} {boxes : Cell → Box}
    {maps : Cell → RationalMap} {word : List Cell} {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage Cells.position cellFace boxes maps word face ambient)
    (box : boxes saved.1 = Box.unit)
    (original : maps saved.1 = triangleMaps.get (Cells.quadrant face))
    (boundary : ¬ (boxes saved.1).StrictContains ⟨saved.2.val.x, saved.2.val.y⟩)
    (zero : saved.2.val.x = 0) : ambient = Cells.position face ⟨0, 0⟩ :=
  (Cells.Dissection.preimage_triangle_boundary saved box
    (original.trans (triangleMaps_get _)) boundary).2.2.1 zero

/-- A retained cap preimage reads the actual outer arc at its original stored time. -/
example {Cell : Type} {cellFace : Cell → Fin 8} {boxes : Cell → Box}
    {maps : Cell → RationalMap} {word : List Cell} {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage Cells.position cellFace boxes maps word face ambient)
    (box : boxes saved.1 = Box.unit)
    (original : maps saved.1 = capMaps.get (Cells.quadrant face))
    (boundary : ¬ (boxes saved.1).StrictContains ⟨saved.2.val.x, saved.2.val.y⟩)
    (outer : saved.2.val.x = 1) :
    ambient = Cells.position face (boundaries.point (Cells.quadrant face) 1 saved.2.val.y) :=
  (Cells.Dissection.preimage_cap_boundary (preparations.get (Cells.quadrant face)) saved box
    (original.trans (capMaps_get _)) boundary).2.2.2.1 outer

end TestPurelib.Geometry.SphereDissectionBoundaryImages
