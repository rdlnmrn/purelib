module

import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Multiplicity
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral

/-! # The retained sphere bank's global strict fiber -/

namespace TestPurelib.Geometry.SphereDissectionMultiplicity

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Surfaces.Atlas (CellBoundary CellPreimage)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The ordered word keeps both original cells on every original face. -/
private def word : List (Fin 8 × Fin 2) :=
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1),
   (4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1), (7, 0), (7, 1)]

/-- The original triangle map bank is indexed by the same face quadrant. -/
private def triangles (face : Fin 8) := Cells.Integral.triangleMaps.get (Cells.quadrant face)

/-- The original cap map bank is indexed by the same face quadrant. -/
private def caps (face : Fin 8) := Cells.Integral.capMaps.get (Cells.quadrant face)

/-- The original prepared cap curve is retained at the same quadrant. -/
private def prepared (face : Fin 8) := Cells.Integral.preparations.get (Cells.quadrant face)

/-- Each cell retains its original stored derivative-expression bank. -/
private def expressions (cell : Fin 8 × Fin 2) : RationalMap.Expressions (cellMaps triangles caps cell) := by
  rcases cell with ⟨face, index⟩
  by_cases h : index = 0
  · cases h
    exact Cells.Integral.triangleExpressions.get (Cells.quadrant face)
  · have h1 : index = 1 := ((by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) index).resolve_left h
    cases h1
    exact Cells.Integral.capExpressions.get (Cells.quadrant face)

/-- Both original cell occurrences are present in the ordered word on every face. -/
private theorem active (face : Fin 8) : (face, 0) ∈ word ∧ (face, 1) ∈ word := by
  rcases (by decide : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
    i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) face with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨List.Mem.head _,
      List.Mem.tail _ (List.Mem.head _)⟩
  · exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩
  · exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.head _)))),
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
  · exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))),
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.head _)))))))⟩
  · exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))),
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))⟩
  · exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.head _)))))))))),
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))⟩
  · exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))),
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.head _)))))))))))))⟩
  · exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))),
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))⟩

/-- The ordered word contains no repeated original cell occurrence. -/
private theorem unique : word.Nodup := by decide

/-- The triangle occurrence uses the original face index. -/
private def triangleCell (face : Fin 8) : Fin 8 × Fin 2 := (face, 0)

/-- The cap occurrence uses the original face index. -/
private def capCell (face : Fin 8) : Fin 8 × Fin 2 := (face, 1)

/-- The original face of an occurrence is its first coordinate. -/
private def faceOf (cell : Fin 8 × Fin 2) : Fin 8 := cell.1

/-- Each original occurrence retains its unit-square parameter box. -/
private def boxes (_cell : Fin 8 × Fin 2) : Box := Box.unit

/-- Both original cell constructors keep their face index. -/
private theorem cellFace (face : Fin 8) : (face, (0 : Fin 2)).1 = face := rfl

/-- Both original cell constructors use the same square. -/
private theorem cellBox (face : Fin 8) : (fun _ : Fin 8 × Fin 2 => Box.unit) (face, 0) = Box.unit := rfl

/-- The retained first cell is active. -/
private theorem triangleActive (face : Fin 8) : (face, 0) ∈ word := (active face).1

/-- The retained second cell is active. -/
private theorem capActive (face : Fin 8) : (face, 1) ∈ word := (active face).2

/-- The original triangle occurrence has its original map. -/
private theorem triangleOriginal (face : Fin 8) :
    cellMaps triangles caps (face, 0) = Triangle.Radial.Map.ofQuadrant (Cells.quadrant face) :=
  Cells.Integral.triangleMaps_get (Cells.quadrant face)

/-- The original cap occurrence has its original map and preparation. -/
private theorem capOriginal (face : Fin 8) :
    cellMaps triangles caps (face, 1) = Cap.Map.ofPrepared (prepared face) :=
  Cells.Integral.capMaps_get (Cells.quadrant face)

/-- Adopt the supplied original inverse without changing its face, cell branch or parameter. -/
private def selected (face : Fin 8) (ambient : Vector3 Rational) (inside : Cells.Region face ambient)
    (saved : Dissection.Parameters Cells.Integral.boundaries (Cells.quadrant face) (Cells.coordinates face ambient)) :
    CellPreimage Cells.position (fun cell : Fin 8 × Fin 2 => cell.1) (fun _ => Box.unit)
      (cellMaps triangles caps) word face ambient :=
  cellPreimage Cells.Integral.boundaries triangleCell capCell
    faceOf boxes (cellMaps triangles caps) word
    cellFace cellFace triangleActive capActive cellBox cellBox prepared triangleOriginal capOriginal
    face ambient inside saved

/-- The selected preimage preserves the complete supplied branch and square parameter. -/
example (face : Fin 8) (ambient : Vector3 Rational) (inside : Cells.Region face ambient)
    (saved : Dissection.Parameters Cells.Integral.boundaries (Cells.quadrant face) (Cells.coordinates face ambient)) :
    (selected face ambient inside saved).1 = (match saved with
      | .inl _ => triangleCell face
      | .inr _ => capCell face) ∧ (selected face ambient inside saved).2.val = saved.point := by
  unfold selected
  cases saved <;> exact cellPreimage_original Cells.Integral.boundaries triangleCell capCell
    faceOf boxes (cellMaps triangles caps) word
    cellFace cellFace triangleActive capActive cellBox cellBox prepared triangleOriginal capOriginal
    face ambient inside _

/-- On the actual original maps, a globally boundary-free selected fiber has signed multiplicity one. -/
example (face : Fin 8) (ambient : Vector3 Rational) (inside : Cells.Region face ambient)
    (saved : Dissection.Parameters Cells.Integral.boundaries (Cells.quadrant face) (Cells.coordinates face ambient))
    (regular : ∀ index, ¬ CellBoundary Cells.position (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) (cellMaps triangles caps) word index ambient) :
    (∀ otherFace (other : CellPreimage Cells.position (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) (cellMaps triangles caps) word otherFace ambient),
      other.1 = (selected face ambient inside saved).1 ∧ other.2.val = (selected face ambient inside saved).2.val) ∧
    (∀ cell, cell ∈ word → ((∃ point : Point Rational,
      Box.unit.StrictContains ⟨point.x, point.y⟩ ∧ (cellMaps triangles caps cell).Defined point ∧
        Cells.position cell.1 ((cellMaps triangles caps cell).eval point) = ambient) ↔
          cell = (selected face ambient inside saved).1)) ∧
    (selected face ambient inside saved).signedOccurrenceCount expressions = 1 :=
  global_multiplicity_one prepared triangles caps
    (fun face => Cells.Integral.triangleMaps_get (Cells.quadrant face))
    (fun face => Cells.Integral.capMaps_get (Cells.quadrant face)) word expressions
    (selected face ambient inside saved) regular unique

end TestPurelib.Geometry.SphereDissectionMultiplicity
