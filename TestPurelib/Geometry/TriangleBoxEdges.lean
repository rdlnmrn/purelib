module

import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.BoxEdges
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Edge
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import regression for shared strict corner rays. -/

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- The common corner. -/
private def origin : Point Rational := ⟨0, 0⟩
/-- The first ray of the inner cone. -/
private def east : Point Rational := ⟨1, 0⟩
/-- The second ray of the inner cone. -/
private def north : Point Rational := ⟨0, 1⟩
/-- The first ray of the outer cone. -/
private def farEast : Point Rational := ⟨2, -1⟩
/-- The second ray of the outer cone. -/
private def farNorth : Point Rational := ⟨-1, 2⟩
/-- A ray strictly inside both cones. -/
private def diagonal : Point Rational := ⟨1, 1⟩
/-- A corner outside the unit box to the left. -/
private def outside : Point Rational := ⟨-1, 0⟩
/-- An interior point on the upper part of the common final ray. -/
private def halfNorth : Point Rational := ⟨0, 1 / 2⟩
/-- An interior point on the common initial ray. -/
private def halfEast : Point Rational := ⟨1 / 2, 0⟩
/-- An initial ray steeply inclined toward the common ray. -/
private def steep : Point Rational := ⟨1, 4⟩
/-- The upper half of the unit box in its positive cyclic order. -/
private def upperFace : CoordinateTriangle :=
  ⟨Corners.lowerLeft Box.unit, Corners.upperRight Box.unit, Corners.upperLeft Box.unit⟩
/-- Its actual original refinement has one occurrence. -/
private def upperWork : Refinement upperFace [upperFace] := .original
/-- The lower half of the unit box, starting at the upper-right corner. -/
private def lowerFace : CoordinateTriangle :=
  ⟨Corners.upperRight Box.unit, Corners.lowerLeft Box.unit, Corners.lowerRight Box.unit⟩
/-- Its actual original refinement has one occurrence. -/
private def lowerWork : Refinement lowerFace [lowerFace] := .original
/-- The upper half with its original orientation reversed. -/
private def negativeUpperFace : CoordinateTriangle :=
  ⟨Corners.lowerLeft Box.unit, Corners.upperLeft Box.unit, Corners.upperRight Box.unit⟩
/-- The reversed upper face remains the single original occurrence. -/
private def negativeUpperWork : Refinement negativeUpperFace [negativeUpperFace] := .original

/-- None of the actual upper-face vertices is strictly inside the unit box. -/
private theorem upperNoInterior : ∀ (index : Fin [upperFace].length) (vertex : Canonical),
    VertexAt ([upperFace].get index) vertex → ¬ Box.unit.StrictContains vertex := by
  intro index
  refine Fin.cases ?_ (fun empty => Fin.elim0 empty) index
  intro vertex present
  change upperFace.first = vertex ∨ upperFace.second = vertex ∨ upperFace.third = vertex at present
  rcases present with first | second | third
  · cases first
    intro inside
    exact (by decide : ¬ (0 : Rational) < 0) inside.1
  · cases second
    intro inside
    exact (by decide : ¬ (1 : Rational) < 1) inside.2.1
  · cases third
    intro inside
    exact (by decide : ¬ (0 : Rational) < 0) inside.1

/-- None of the actual lower-face vertices is strictly inside the unit box. -/
private theorem lowerNoInterior : ∀ (index : Fin [lowerFace].length) (vertex : Canonical),
    VertexAt ([lowerFace].get index) vertex → ¬ Box.unit.StrictContains vertex := by
  intro index
  refine Fin.cases ?_ (fun empty => Fin.elim0 empty) index
  intro vertex present
  change lowerFace.first = vertex ∨ lowerFace.second = vertex ∨ lowerFace.third = vertex at present
  rcases present with first | second | third
  · cases first
    intro inside
    exact (by decide : ¬ (1 : Rational) < 1) inside.2.1
  · cases second
    intro inside
    exact (by decide : ¬ (0 : Rational) < 0) inside.1
  · cases third
    intro inside
    exact (by decide : ¬ (1 : Rational) < 1) inside.2.1

/-- The lower-left corner of the unit box. -/
private def a : Canonical := Corners.lowerLeft Box.unit
/-- The lower-right corner of the unit box. -/
private def b : Canonical := Corners.lowerRight Box.unit
/-- The upper-right corner of the unit box. -/
private def c : Canonical := Corners.upperRight Box.unit
/-- The upper-left corner of the unit box. -/
private def d : Canonical := Corners.upperLeft Box.unit
/-- The outer point on the extended bottom side. -/
private def x : Canonical := ⟨2, 0⟩
/-- The outer point on the extended left side. -/
private def y : Canonical := ⟨0, 2⟩
/-- One original triangle contains both box halves. -/
private def original : CoordinateTriangle := ⟨a, x, y⟩

/-- Insert the upper-right corner on the original outer edge. -/
private def splitC : Refinement original [⟨x, c, a⟩, ⟨c, y, a⟩] :=
  .insert [] [] original c (.secondThird (1 / 2) (by decide) (by decide) (by decide)) .original

/-- The first actual edge insertion preserves strict-interior uniqueness. -/
private theorem splitCUnique : splitC.StrictInteriorUnique :=
  Refinement.insert_secondThird_strictInteriorUnique [] [] original c (1 / 2)
    (by decide) (by decide) (by decide) .original (Refinement.original_strictInteriorUnique original)

/-- Insert the lower-right corner on the retained extended bottom edge. -/
private def splitB : Refinement original [⟨a, b, c⟩, ⟨b, x, c⟩, ⟨c, y, a⟩] :=
  .insert [] [⟨c, y, a⟩] ⟨x, c, a⟩ b (.thirdFirst (1 / 2) (by decide) (by decide) (by decide)) splitC

/-- The second actual edge insertion preserves strict-interior uniqueness. -/
private theorem splitBUnique : splitB.StrictInteriorUnique :=
  Refinement.insert_thirdFirst_strictInteriorUnique [] [⟨c, y, a⟩] ⟨x, c, a⟩ b (1 / 2)
    (by decide) (by decide) (by decide) splitC splitCUnique

/-- Insert the upper-left corner on the retained extended left edge. -/
private def splitD : Refinement original [⟨a, b, c⟩, ⟨b, x, c⟩, ⟨y, d, c⟩, ⟨d, a, c⟩] :=
  .insert [⟨a, b, c⟩, ⟨b, x, c⟩] [] ⟨c, y, a⟩ d
    (.secondThird (1 / 2) (by decide) (by decide) (by decide)) splitB

/-- The final actual refinement keeps both half faces at distinct original indices. -/
private theorem splitDUnique : splitD.StrictInteriorUnique :=
  Refinement.insert_secondThird_strictInteriorUnique [⟨a, b, c⟩, ⟨b, x, c⟩] [] ⟨c, y, a⟩ d (1 / 2)
    (by decide) (by decide) (by decide) splitB splitBUnique

/-- A face whose three vertices avoid the strict box interior has no interior vertex. -/
private theorem faceNoInterior (face : CoordinateTriangle)
    (first : ¬ Box.unit.StrictContains face.first) (second : ¬ Box.unit.StrictContains face.second)
    (third : ¬ Box.unit.StrictContains face.third) :
    ∀ vertex, VertexAt face vertex → ¬ Box.unit.StrictContains vertex := by
  intro vertex present
  rcases present with same | same | same
  · cases same; exact first
  · cases same; exact second
  · cases same; exact third

/-- None of the vertices in the actual four-occurrence refinement is strictly inside the box. -/
private theorem splitDNoInterior : ∀ (index : Fin (([⟨a, b, c⟩, ⟨b, x, c⟩, ⟨y, d, c⟩, ⟨d, a, c⟩] :
      List CoordinateTriangle).length))
    (vertex : Canonical), VertexAt (([⟨a, b, c⟩, ⟨b, x, c⟩, ⟨y, d, c⟩, ⟨d, a, c⟩] :
      List CoordinateTriangle).get index) vertex → ¬ Box.unit.StrictContains vertex := by
  have na : ¬ Box.unit.StrictContains a := by
    intro inside
    exact (by decide : ¬ (0 : Rational) < 0) inside.1
  have nb : ¬ Box.unit.StrictContains b := by
    intro inside
    exact (by decide : ¬ (1 : Rational) < 1) inside.2.1
  have nc : ¬ Box.unit.StrictContains c := by
    intro inside
    exact (by decide : ¬ (1 : Rational) < 1) inside.2.1
  have nd : ¬ Box.unit.StrictContains d := by
    intro inside
    exact (by decide : ¬ (0 : Rational) < 0) inside.1
  have nx : ¬ Box.unit.StrictContains x := by
    intro inside
    exact (by decide : ¬ (2 : Rational) < 1) inside.2.1
  have ny : ¬ Box.unit.StrictContains y := by
    intro inside
    exact (by decide : ¬ (2 : Rational) < 1) inside.2.2.2
  intro index
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_
    (fun k => Fin.cases ?_ (fun empty => Fin.elim0 empty) k) j) i) index
  · exact faceNoInterior ⟨a, b, c⟩ na nb nc
  · exact faceNoInterior ⟨b, x, c⟩ nb nx nc
  · exact faceNoInterior ⟨y, d, c⟩ ny nd nc
  · exact faceNoInterior ⟨d, a, c⟩ nd na nc

/-- The same enclosing triangle with the opposite original orientation. -/
private def reversedOriginal : CoordinateTriangle := ⟨a, y, x⟩

/-- Insert the upper-right corner on its original outer edge. -/
private def reversedSplitC : Refinement reversedOriginal [⟨y, c, a⟩, ⟨c, x, a⟩] :=
  .insert [] [] reversedOriginal c (.secondThird (1 / 2) (by decide) (by decide) (by decide)) .original

/-- The first reversed insertion preserves strict-interior uniqueness. -/
private theorem reversedSplitCUnique : reversedSplitC.StrictInteriorUnique :=
  Refinement.insert_secondThird_strictInteriorUnique [] [] reversedOriginal c (1 / 2)
    (by decide) (by decide) (by decide) .original (Refinement.original_strictInteriorUnique reversedOriginal)

/-- Insert the lower-right corner on the reversed extended bottom edge. -/
private def reversedSplitB : Refinement reversedOriginal [⟨y, c, a⟩, ⟨x, b, c⟩, ⟨b, a, c⟩] :=
  .insert [⟨y, c, a⟩] [] ⟨c, x, a⟩ b (.secondThird (1 / 2) (by decide) (by decide) (by decide))
    reversedSplitC

/-- The second reversed insertion preserves strict-interior uniqueness. -/
private theorem reversedSplitBUnique : reversedSplitB.StrictInteriorUnique :=
  Refinement.insert_secondThird_strictInteriorUnique [⟨y, c, a⟩] [] ⟨c, x, a⟩ b (1 / 2)
    (by decide) (by decide) (by decide) reversedSplitC reversedSplitCUnique

/-- Insert the upper-left corner on the reversed extended left edge. -/
private def reversedSplitD : Refinement reversedOriginal [⟨a, d, c⟩, ⟨d, y, c⟩, ⟨x, b, c⟩, ⟨b, a, c⟩] :=
  .insert [] [⟨x, b, c⟩, ⟨b, a, c⟩] ⟨y, c, a⟩ d
    (.thirdFirst (1 / 2) (by decide) (by decide) (by decide)) reversedSplitB

/-- The final reversed refinement keeps its original occurrence indices unique. -/
private theorem reversedSplitDUnique : reversedSplitD.StrictInteriorUnique :=
  Refinement.insert_thirdFirst_strictInteriorUnique [] [⟨x, b, c⟩, ⟨b, a, c⟩] ⟨y, c, a⟩ d (1 / 2)
    (by decide) (by decide) (by decide) reversedSplitB reversedSplitBUnique

/-- The reversed refinement has no vertex strictly inside the unit box. -/
private theorem reversedSplitDNoInterior : ∀ (index : Fin (([⟨a, d, c⟩, ⟨d, y, c⟩, ⟨x, b, c⟩, ⟨b, a, c⟩] :
      List CoordinateTriangle).length))
    (vertex : Canonical), VertexAt (([⟨a, d, c⟩, ⟨d, y, c⟩, ⟨x, b, c⟩, ⟨b, a, c⟩] :
      List CoordinateTriangle).get index) vertex → ¬ Box.unit.StrictContains vertex := by
  have na : ¬ Box.unit.StrictContains a := by
    intro inside
    exact (by decide : ¬ (0 : Rational) < 0) inside.1
  have nb : ¬ Box.unit.StrictContains b := by
    intro inside
    exact (by decide : ¬ (1 : Rational) < 1) inside.2.1
  have nc : ¬ Box.unit.StrictContains c := by
    intro inside
    exact (by decide : ¬ (1 : Rational) < 1) inside.2.1
  have nd : ¬ Box.unit.StrictContains d := by
    intro inside
    exact (by decide : ¬ (0 : Rational) < 0) inside.1
  have nx : ¬ Box.unit.StrictContains x := by
    intro inside
    exact (by decide : ¬ (2 : Rational) < 1) inside.2.1
  have ny : ¬ Box.unit.StrictContains y := by
    intro inside
    exact (by decide : ¬ (2 : Rational) < 1) inside.2.2.2
  intro index
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_
    (fun k => Fin.cases ?_ (fun empty => Fin.elim0 empty) k) j) i) index
  · exact faceNoInterior ⟨a, d, c⟩ na nd nc
  · exact faceNoInterior ⟨d, y, c⟩ nd ny nc
  · exact faceNoInterior ⟨x, b, c⟩ nx nb nc
  · exact faceNoInterior ⟨b, a, c⟩ nb na nc

example : ∃ time : Rational, ∃ inside : InteriorPoint diagonal outside origin,
    0 < time ∧ time ≤ 1 ∧ inside.point = Affine.affineCombination (1 - time) origin time north :=
  corner_ray_segment origin diagonal outside north (by decide) ⟨by decide, by decide⟩

example : ∃ time : Rational, ∃ inside : InteriorPoint (point (Corners.upperRight Box.unit))
    outside (point (Corners.lowerLeft Box.unit)), 0 < time ∧ time ≤ 1 ∧
      inside.point = Affine.affineCombination (1 - time) (point (Corners.lowerLeft Box.unit))
        time (point (Corners.upperLeft Box.unit)) :=
  upper_left_outside_ray Box.unit ⟨by decide, by decide⟩ outside (by decide) (by decide)

example : ∃ first : InteriorPoint east north origin,
    ∃ second : InteriorPoint farEast farNorth origin, first.point = second.point :=
  common_corner_ray origin east north farEast farNorth diagonal
    (by decide) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

example : ∃ first : InteriorPoint diagonal halfNorth origin,
    ∃ second : InteriorPoint steep north origin, first.point = second.point :=
  common_last_corner_ray origin diagonal halfNorth steep north
    (by decide) (by decide) (by decide) (by decide)

example : ∃ first : InteriorPoint halfEast north origin,
    ∃ second : InteriorPoint east steep origin, first.point = second.point :=
  common_first_corner_ray origin halfEast north east steep
    (by decide) (by decide) (by decide) (by decide)

/-- The computed upper half supplies all three actual cyclic occurrences. -/
example : Corners.upperLeft Box.unit = Corners.upperLeft Box.unit :=
  upperWork.upper_diagonal_apex (Refinement.original_strictInteriorUnique upperFace)
    Box.unit ⟨by decide, by decide⟩ upperNoInterior 0 0 0
    (Corners.upperLeft Box.unit) (Corners.upperRight Box.unit) (Corners.lowerLeft Box.unit)
    (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The actual full top side determines the orientation of its diagonal occurrence. -/
example : 0 < positionDeterminant
    (displacement (point (Corners.lowerLeft Box.unit)) (point (Corners.upperRight Box.unit)))
    (displacement (point (Corners.lowerLeft Box.unit)) (point (Corners.upperLeft Box.unit))) :=
  upperWork.cyclic_positive_of_positive 0 0
    (a := Corners.upperRight Box.unit) (b := Corners.upperLeft Box.unit) (c := Corners.lowerLeft Box.unit)
    (.inr (.inr rfl)) (.inl rfl) (by decide) (by decide)

/-- A negative top-side occurrence determines the diagonal occurrence's negative orientation. -/
example : positionDeterminant
    (displacement (point (Corners.lowerLeft Box.unit)) (point (Corners.upperLeft Box.unit)))
    (displacement (point (Corners.lowerLeft Box.unit)) (point (Corners.upperRight Box.unit))) < 0 :=
  negativeUpperWork.cyclic_negative_of_negative 0 0
    (a := Corners.upperLeft Box.unit) (b := Corners.upperRight Box.unit) (c := Corners.lowerLeft Box.unit)
    (.inr (.inr rfl)) (.inl rfl) (by decide) (by decide)

/-- The original upper occurrence is identified using side signs and its retained refinement factor. -/
example : CyclicFace ([upperFace].get 0) (Corners.lowerLeft Box.unit)
    (Corners.upperRight Box.unit) (Corners.upperLeft Box.unit) :=
  (upperWork.upper_half_of_incidences (Refinement.original_strictInteriorUnique upperFace)
    Box.unit ⟨by decide, by decide⟩ upperNoInterior 0 0 0
    (Corners.upperLeft Box.unit) (Corners.upperRight Box.unit) (Corners.lowerLeft Box.unit)
    (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
    (by decide) (by decide) (by decide) (by decide) (by decide)).2

/-- The original lower occurrence is identified from its actual bottom and right side incidences. -/
example : CyclicFace ([lowerFace].get 0) (Corners.upperRight Box.unit)
    (Corners.lowerLeft Box.unit) (Corners.lowerRight Box.unit) :=
  (lowerWork.lower_half_of_incidences (Refinement.original_strictInteriorUnique lowerFace)
    Box.unit ⟨by decide, by decide⟩ lowerNoInterior 0 0 0
    (Corners.lowerRight Box.unit) (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit)
    (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
    (by decide) (by decide) (by decide) (by decide) (by decide)).2

/-- One actual three-insertion refinement retains both positive halves at distinct indices. -/
example : d = Corners.upperLeft Box.unit ∧ b = Corners.lowerRight Box.unit ∧
    CyclicFace (([⟨a, b, c⟩, ⟨b, x, c⟩, ⟨y, d, c⟩, ⟨d, a, c⟩] :
      List CoordinateTriangle).get 3) a c d ∧
    CyclicFace (([⟨a, b, c⟩, ⟨b, x, c⟩, ⟨y, d, c⟩, ⟨d, a, c⟩] :
      List CoordinateTriangle).get 0) a b c ∧ (3 : Fin 4) ≠ 0 :=
  splitD.positive_halves_of_incidences splitDUnique Box.unit ⟨by decide, by decide⟩
    splitDNoInterior 3 0 3 3 0 0 (by decide) d b c a a c
    (.inr (.inr rfl)) (.inr (.inl rfl)) (.inl rfl) (.inr (.inl rfl))
    (.inr (.inr rfl)) (.inl rfl)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The reversed three-insertion refinement retains both original indexed halves. -/
example : d = Corners.upperLeft Box.unit ∧ b = Corners.lowerRight Box.unit ∧
    CyclicFace (([⟨a, d, c⟩, ⟨d, y, c⟩, ⟨x, b, c⟩, ⟨b, a, c⟩] :
      List CoordinateTriangle).get 0) a d c ∧
    CyclicFace (([⟨a, d, c⟩, ⟨d, y, c⟩, ⟨x, b, c⟩, ⟨b, a, c⟩] :
      List CoordinateTriangle).get 3) a c b ∧ (0 : Fin 4) ≠ 3 :=
  reversedSplitD.negative_halves_of_incidences reversedSplitDUnique Box.unit ⟨by decide, by decide⟩
    reversedSplitDNoInterior 0 3 0 0 3 3 (by decide) d b c a a c
    (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) (.inr (.inl rfl))
    (.inl rfl) (.inr (.inr rfl))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The actual indexed top-side occurrence excludes an apex above the unit box. -/
example {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (work : Refinement original faces) (unique : work.StrictInteriorUnique)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperRight Box.unit) (Corners.upperLeft Box.unit) other)
    (outside : Box.unit.yUpper < (point apex).y)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft Box.unit)) (point (Corners.upperRight Box.unit)))
      (displacement (point (Corners.lowerLeft Box.unit)) (point apex)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) : False :=
  work.upper_top_outside_impossible unique Box.unit ⟨by decide, by decide⟩
    diagonalIndex sideIndex apex other diagonalCycle sideCycle outside positive diagonalNonzero sideNonzero

/-- The original left-side occurrence forces a left-line diagonal apex to the original corner. -/
example {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (work : Refinement original faces) (unique : work.StrictInteriorUnique)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperLeft Box.unit) (Corners.lowerLeft Box.unit) other)
    (boundary : (point apex).x = Box.unit.xLower)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft Box.unit)) (point (Corners.upperRight Box.unit)))
      (displacement (point (Corners.lowerLeft Box.unit)) (point apex)))
    (sidePositive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft Box.unit)) (point other))
      (displacement (point (Corners.lowerLeft Box.unit)) (point (Corners.upperLeft Box.unit))))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    apex = Corners.upperLeft Box.unit :=
  work.upper_left_boundary_apex unique Box.unit ⟨by decide, by decide⟩
    diagonalIndex sideIndex apex other diagonalCycle sideCycle boundary positive sidePositive
    diagonalNonzero sideNonzero

/-- The original top-side occurrence forces a top-line diagonal apex to the original corner. -/
example {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (work : Refinement original faces) (unique : work.StrictInteriorUnique)
    (diagonalIndex sideIndex : Fin faces.length) (apex other : Canonical)
    (diagonalCycle : CyclicFace (faces.get diagonalIndex)
      (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit) apex)
    (sideCycle : CyclicFace (faces.get sideIndex)
      (Corners.upperRight Box.unit) (Corners.upperLeft Box.unit) other)
    (boundary : (point apex).y = Box.unit.yUpper)
    (positive : 0 < positionDeterminant
      (displacement (point (Corners.lowerLeft Box.unit)) (point (Corners.upperRight Box.unit)))
      (displacement (point (Corners.lowerLeft Box.unit)) (point apex)))
    (sidePositive : 0 < positionDeterminant
      (displacement (point (Corners.upperRight Box.unit)) (point (Corners.upperLeft Box.unit)))
      (displacement (point (Corners.upperRight Box.unit)) (point other)))
    (diagonalNonzero : coordinateTriangleArea (faces.get diagonalIndex).first
      (faces.get diagonalIndex).second (faces.get diagonalIndex).third ≠ 0)
    (sideNonzero : coordinateTriangleArea (faces.get sideIndex).first
      (faces.get sideIndex).second (faces.get sideIndex).third ≠ 0) :
    apex = Corners.upperLeft Box.unit :=
  work.upper_top_boundary_apex unique Box.unit ⟨by decide, by decide⟩
    diagonalIndex sideIndex apex other diagonalCycle sideCycle boundary positive sidePositive
    diagonalNonzero sideNonzero
