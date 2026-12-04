module

public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Multiplicity
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.BoundaryImages
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral

/-! # Original integral-bank sphere cells

The original map, preparation, expression and programme banks are read at
the same face and branch as the retained bounded preimage. -/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Integral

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
@[expose] def word : List (Fin 8 × Fin 2) :=
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1),
   (4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1), (7, 0), (7, 1)]

/-- The original triangle map bank is indexed by the same face quadrant. -/
@[expose] def triangles (face : Fin 8) := Cells.Integral.triangleMaps.get (Cells.quadrant face)

/-- The original cap map bank is indexed by the same face quadrant. -/
@[expose] def caps (face : Fin 8) := Cells.Integral.capMaps.get (Cells.quadrant face)

/-- The original prepared cap curve is retained at the same quadrant. -/
@[expose] def prepared (face : Fin 8) := Cells.Integral.preparations.get (Cells.quadrant face)

/-- Each cell retains its original stored derivative-expression bank. -/
@[expose] def expressions (cell : Fin 8 × Fin 2) : RationalMap.Expressions (cellMaps triangles caps cell) := by
  rcases cell with ⟨face, index⟩
  by_cases h : index = 0
  · cases h
    exact Cells.Integral.triangleExpressions.get (Cells.quadrant face)
  · have h1 : index = 1 := ((by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) index).resolve_left h
    cases h1
    exact Cells.Integral.capExpressions.get (Cells.quadrant face)

/-- Both original cell occurrences are present in the ordered word on every face. -/
theorem active (face : Fin 8) : (face, 0) ∈ word ∧ (face, 1) ∈ word := by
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
theorem unique : word.Nodup := by decide

/-- The triangle occurrence uses the original face index. -/
@[expose] def triangleCell (face : Fin 8) : Fin 8 × Fin 2 := (face, 0)

/-- The cap occurrence uses the original face index. -/
@[expose] def capCell (face : Fin 8) : Fin 8 × Fin 2 := (face, 1)

/-- The original face of an occurrence is its first coordinate. -/
@[expose] def faceOf (cell : Fin 8 × Fin 2) : Fin 8 := cell.1

/-- Each original occurrence retains its unit-square parameter box. -/
@[expose] def boxes (_cell : Fin 8 × Fin 2) : Box := Box.unit

/-- Both original cell constructors keep their face index. -/
theorem cellFace (face : Fin 8) : (face, (0 : Fin 2)).1 = face := rfl

/-- Both original cell constructors use the same square. -/
theorem cellBox (face : Fin 8) : (fun _ : Fin 8 × Fin 2 => Box.unit) (face, 0) = Box.unit := rfl

/-- The retained first cell is active. -/
theorem triangleActive (face : Fin 8) : (face, 0) ∈ word := (active face).1

/-- The retained second cell is active. -/
theorem capActive (face : Fin 8) : (face, 1) ∈ word := (active face).2

/-- The original triangle occurrence has its original map. -/
theorem triangleOriginal (face : Fin 8) :
    cellMaps triangles caps (face, 0) = Triangle.Radial.Map.ofQuadrant (Cells.quadrant face) :=
  Cells.Integral.triangleMaps_get (Cells.quadrant face)

/-- The original cap occurrence has its original map and preparation. -/
theorem capOriginal (face : Fin 8) :
    cellMaps triangles caps (face, 1) = Cap.Map.ofPrepared (prepared face) :=
  Cells.Integral.capMaps_get (Cells.quadrant face)

/-- Adopt the supplied original inverse without changing its face, cell branch or parameter. -/
@[expose] def selected (face : Fin 8) (ambient : Vector3 Rational) (inside : Cells.Region face ambient)
    (saved : Sector.Dissection.Parameters Cells.Integral.boundaries (Cells.quadrant face)
      (Cells.coordinates face ambient)) :
    CellPreimage Cells.position (fun cell : Fin 8 × Fin 2 => cell.1) (fun _ => Box.unit)
      (cellMaps triangles caps) word face ambient :=
  cellPreimage Cells.Integral.boundaries triangleCell capCell
    faceOf boxes (cellMaps triangles caps) word
    cellFace cellFace triangleActive capActive cellBox cellBox prepared triangleOriginal capOriginal
    face ambient inside saved

/-- The selected preimage preserves the complete supplied branch and square parameter. -/
theorem selected_original (face : Fin 8) (ambient : Vector3 Rational) (inside : Cells.Region face ambient)
    (saved : Sector.Dissection.Parameters Cells.Integral.boundaries (Cells.quadrant face)
      (Cells.coordinates face ambient)) :
    (selected face ambient inside saved).1 = (match saved with
      | .inl _ => triangleCell face
      | .inr _ => capCell face) ∧ (selected face ambient inside saved).2.val = saved.point := by
  unfold selected
  cases saved <;> exact cellPreimage_original Cells.Integral.boundaries triangleCell capCell
    faceOf boxes (cellMaps triangles caps) word
    cellFace cellFace triangleActive capActive cellBox cellBox prepared triangleOriginal capOriginal
    face ambient inside _

/-- On the actual original maps, a globally boundary-free selected fiber has signed multiplicity one. -/
theorem selected_multiplicity_one (face : Fin 8) (ambient : Vector3 Rational) (inside : Cells.Region face ambient)
    (saved : Sector.Dissection.Parameters Cells.Integral.boundaries (Cells.quadrant face)
      (Cells.coordinates face ambient))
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

/-- The stored triangle programme of an occurrence uses its original face quadrant. -/
@[expose] def triangleProgram (face : Fin 8) :=
  Cells.Integral.trianglePrograms.get (Cells.quadrant face)

/-- The stored cap programme of an occurrence uses its original face quadrant. -/
@[expose] def capProgram (face : Fin 8) :=
  Cells.Integral.capPrograms.get (Cells.quadrant face)

/-- The face and branch of any retained preimage are its actual original occurrence. -/
theorem preimage_branch {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage Cells.position faceOf boxes (cellMaps triangles caps) word face ambient) :
    saved.1 = (face, 0) ∨ saved.1 = (face, 1) := by
  have owner : saved.1.1 = face := saved.2.property.2.1
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) saved.1.2 with triangle | cap
  · exact Or.inl (Prod.ext owner triangle)
  · exact Or.inr (Prod.ext owner cap)

/-- A witnessed boundary on the triangle occurrence reads its original physical sides. -/
theorem triangle_boundary {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage Cells.position faceOf boxes (cellMaps triangles caps) word face ambient)
    (branch : saved.1 = (face, 0))
    (boundary : ¬ Box.unit.StrictContains ⟨saved.2.val.x, saved.2.val.y⟩) :
    (saved.2.val.x = 0 ∨ saved.2.val.x = 1 ∨ saved.2.val.y = 0 ∨ saved.2.val.y = 1) ∧
    (saved.2.val.x = 0 → ambient = Cells.position face ⟨0, 0⟩) ∧
    (saved.2.val.x = 1 → ambient = Cells.position face
      (Triangle.Radial.chord (Cells.quadrant face) saved.2.val.y)) ∧
    (saved.2.val.y = 0 → ambient = Cells.position face
      (Triangle.parameterize (Cells.quadrant face) saved.2.val.x 0)) ∧
    (saved.2.val.y = 1 → ambient = Cells.position face
      (Triangle.parameterize (Cells.quadrant face) 0 saved.2.val.x)) := by
  have original : cellMaps triangles caps saved.1 = Triangle.Radial.Map.ofQuadrant (Cells.quadrant face) := by
    rewrite [branch]
    exact triangleOriginal face
  exact (preimage_triangle_boundary saved rfl original boundary).2

/-- A witnessed cap boundary retains the actual prepared arc and physical face. -/
theorem cap_boundary {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage Cells.position faceOf boxes (cellMaps triangles caps) word face ambient)
    (branch : saved.1 = (face, 1))
    (boundary : ¬ Box.unit.StrictContains ⟨saved.2.val.x, saved.2.val.y⟩) :
    (saved.2.val.x = 0 ∨ saved.2.val.x = 1 ∨ saved.2.val.y = 0 ∨ saved.2.val.y = 1) ∧
    (saved.2.val.x = 0 → ambient = Cells.position face (Purelib.Geometry.Plane.Quadrant.axis (Cells.quadrant face))) ∧
    (saved.2.val.x = 1 → ambient = Cells.position face
      (Cells.Integral.boundaries.point (Cells.quadrant face) 1 saved.2.val.y)) ∧
    (saved.2.val.y = 0 → ambient = Cells.position face (Purelib.Geometry.Plane.Quadrant.axis (Cells.quadrant face))) ∧
    (saved.2.val.y = 1 → ambient = Cells.position face
      (Triangle.parameterize (Cells.quadrant face) (1 - saved.2.val.x) saved.2.val.x)) := by
  have original : cellMaps triangles caps saved.1 = Cap.Map.ofPrepared (prepared face) := by
    rewrite [branch]
    exact capOriginal face
  exact (preimage_cap_boundary (prepared face) saved rfl original boundary).2

/-- Read the retained programme at an original face and triangle-or-cap branch. -/
@[expose] def program (cell : Fin 8 × Fin 2) :=
  if cell.2 = 0 then triangleProgram cell.1 else capProgram cell.1

/-- The actual original programme pair is read in triangle-then-cap order on each face. -/
theorem program_pair (face : Fin 8) :
    [program (face, 0), program (face, 1)] = [triangleProgram face, capProgram face] := by
  rfl

/-- The sixteen original geometric occurrences read the retained programme bank in face order. -/
theorem program_word : word.map program =
    [triangleProgram 0, capProgram 0, triangleProgram 1, capProgram 1,
     triangleProgram 2, capProgram 2, triangleProgram 3, capProgram 3,
     triangleProgram 4, capProgram 4, triangleProgram 5, capProgram 5,
     triangleProgram 6, capProgram 6, triangleProgram 7, capProgram 7] := by
  rfl

/-- A retained original preimage has signed multiplicity one away from all original boundary images. -/
theorem multiplicity_one {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage Cells.position faceOf boxes (cellMaps triangles caps) word face ambient)
    (regular : ∀ index, ¬ CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word index ambient) :
    saved.signedOccurrenceCount expressions = 1 :=
  (global_multiplicity_one prepared triangles caps
    (fun face => Cells.Integral.triangleMaps_get (Cells.quadrant face))
    (fun face => Cells.Integral.capMaps_get (Cells.quadrant face)) word expressions
    saved regular unique).2.2

/-- Decide the eight actual boundary-image propositions using the supplied decisions.

A boundary result contains an actual original cell preimage; the caller must
supply decisions for these propositions, since rational preimages are not
assumed to exist at arbitrary physical crossings.
-/
theorem regular_or_boundary {ambient : Vector3 Rational}
    (decisions : ∀ face, Decidable
      (CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word face ambient)) :
    (∀ face, ¬ CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word face ambient) ∨
      ∃ face, CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word face ambient := by
  let _ := decisions
  by_cases h0 : CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word 0 ambient
  · exact Or.inr ⟨0, h0⟩
  by_cases h1 : CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word 1 ambient
  · exact Or.inr ⟨1, h1⟩
  by_cases h2 : CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word 2 ambient
  · exact Or.inr ⟨2, h2⟩
  by_cases h3 : CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word 3 ambient
  · exact Or.inr ⟨3, h3⟩
  by_cases h4 : CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word 4 ambient
  · exact Or.inr ⟨4, h4⟩
  by_cases h5 : CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word 5 ambient
  · exact Or.inr ⟨5, h5⟩
  by_cases h6 : CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word 6 ambient
  · exact Or.inr ⟨6, h6⟩
  by_cases h7 : CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word 7 ambient
  · exact Or.inr ⟨7, h7⟩
  left
  intro face
  rcases (by decide : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
    i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) face with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

/-- Classify an original preimage using supplied boundary decisions.

The first branch proves its signed multiplicity is one. The second retains an
actual boundary occurrence with its original face, cell and rational parameter.
-/
theorem classify {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage Cells.position faceOf boxes (cellMaps triangles caps) word face ambient)
    (decisions : ∀ index, Decidable
      (CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word index ambient)) :
    saved.signedOccurrenceCount expressions = 1 ∨
      ∃ index, CellBoundary Cells.position faceOf boxes (cellMaps triangles caps) word index ambient := by
  rcases regular_or_boundary decisions with regular | boundary
  · exact Or.inl (multiplicity_one saved regular)
  · exact Or.inr boundary

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Integral

end
