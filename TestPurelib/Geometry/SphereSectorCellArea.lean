module

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.CellArea
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import clients of the retained triangle and rectangle cuts. -/

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Triangles.ClippedTriangle.Planar
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Geometric disjointness alone gives zero area for the original four cuts. -/
example (box : Box) (triangle : CoordinateTriangle)
    (disjoint : ∀ point : Canonical, box.StrictContains point →
      ¬ LiesOnTriangle (ClippedTriangle.toPoint point) (ClippedTriangle.toPoint triangle.first)
        (ClippedTriangle.toPoint triangle.second) (ClippedTriangle.toPoint triangle.third)) :
    cellArea box triangle = 0 :=
  cellArea_zero_of_disjoint box triangle disjoint

/-- An original outside query and the three original bounded edges determine zero area. -/
example (box : Box) (triangle : CoordinateTriangle) (query : Canonical)
    (inside : box.StrictContains query)
    (outside : ¬ LiesOnTriangle (ClippedTriangle.toPoint query) (ClippedTriangle.toPoint triangle.first)
      (ClippedTriangle.toPoint triangle.second) (ClippedTriangle.toPoint triangle.third))
    (ab : ∀ t : Rational, 0 ≤ t → t ≤ 1 → ¬ box.StrictContains
      (ClippedTriangle.toCanonical (Affine.affineCombination (1 - t) (ClippedTriangle.toPoint triangle.first)
        t (ClippedTriangle.toPoint triangle.second))))
    (bc : ∀ t : Rational, 0 ≤ t → t ≤ 1 → ¬ box.StrictContains
      (ClippedTriangle.toCanonical (Affine.affineCombination (1 - t) (ClippedTriangle.toPoint triangle.second)
        t (ClippedTriangle.toPoint triangle.third))))
    (ca : ∀ t : Rational, 0 ≤ t → t ≤ 1 → ¬ box.StrictContains
      (ClippedTriangle.toCanonical (Affine.affineCombination (1 - t) (ClippedTriangle.toPoint triangle.third)
        t (ClippedTriangle.toPoint triangle.first)))) : cellArea box triangle = 0 :=
  cellArea_zero_of_outside_query box triangle query inside outside ab bc ca

/-- A degenerate original triangle contributes no cut area. -/
example (box : Box) (triangle : CoordinateTriangle)
    (zero : coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    cellArea box triangle = 0 :=
  cellArea_zero_triangle box triangle zero

/-- Either original collapsed box interval gives zero cut area. -/
example (box : Box) (triangle : CoordinateTriangle)
    (collapsed : box.xLower = box.xUpper ∨ box.yLower = box.yUpper) :
    cellArea box triangle = 0 := by
  cases collapsed with
  | inl x => exact cellArea_x_collapsed box triangle x
  | inr y => exact cellArea_y_collapsed box triangle y

/-- A nondegenerate triangle tangent to the unit box at its left side contributes zero. -/
example : cellArea Box.unit ⟨⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩⟩ = 0 := by
  apply cellArea_zero_of_separated Box.unit _ .x Box.unit.xLower false
  · exact List.Mem.head _
  · refine ⟨?_, ?_, ?_⟩
    all_goals
      change 0 ≤ AffineCut.reading true (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) _
      rw [ClippedTriangle.reading_axis]
      decide +kernel

/-- The containing tangent triangle cuts to the unit square in both orientations. -/
example :
    cellArea Box.unit ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩ = 1 ∧
      cellArea Box.unit ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩⟩ = -1 := by
  constructor
  · exact (cellArea_doubled_corner Box.unit).trans (by decide +kernel)
  · exact (cellArea_doubled_corner_reverse Box.unit).trans (by decide +kernel)

/-- An interior midpoint splits the actual four-cut reading into three children. -/
example :
    cellArea Box.unit ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩ =
      cellArea Box.unit ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1 / 2, 1 / 2⟩⟩ +
      cellArea Box.unit ⟨⟨2, 0⟩, ⟨0, 2⟩, ⟨1 / 2, 1 / 2⟩⟩ +
      cellArea Box.unit ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨1 / 2, 1 / 2⟩⟩ := by
  apply cellArea_star Box.unit _ _ _ ⟨1, 1⟩ _ (1 / 2) (1 / 2) <;> decide +kernel

/-- A retained barycentric member directly supplies the three actual cut fans. -/
example (box : Box) (a b c point : Canonical)
    (member : LiesOnTriangle (ClippedTriangle.toPoint point) (ClippedTriangle.toPoint a)
      (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c)) :
    cellArea box ⟨a, b, c⟩ = cellArea box ⟨a, b, point⟩ +
      cellArea box ⟨b, c, point⟩ + cellArea box ⟨c, a, point⟩ :=
  cellArea_star_of_member box a b c point member

/-- A retained bounded crossing flips the actual four-cut face readings. -/
example (box : Box) (a b c d : Canonical)
    (crossing : BoxRefinement.DiagonalCrossing a b c d) :
    cellArea box ⟨a, b, c⟩ + cellArea box ⟨a, c, d⟩ =
      cellArea box ⟨a, b, d⟩ + cellArea box ⟨b, c, d⟩ :=
  cellArea_diagonal_flip box crossing

/-- The original four cuts preserve an actual ordered insertion, cyclic presentation and flip sequence. -/
example (box : Box) (original : CoordinateTriangle) (faces : List CoordinateTriangle)
    (refinement : BoxRefinement.Refinement original faces) :
    Purelib.Geometry.Polygons.SignedArea.CoordinateFan.areaSum (continueCuts (boxCuts box) faces) =
      cellArea box original :=
  cellArea_refinement box refinement

/-- A retained cyclic replacement preserves the original four-cut reading. -/
example (box : Box) (a b c : Canonical) :
    Purelib.Geometry.Polygons.SignedArea.CoordinateFan.areaSum
      (continueCuts (boxCuts box) [⟨b, c, a⟩]) = cellArea box ⟨a, b, c⟩ := by
  apply cellArea_refinement box
  exact BoxRefinement.Refinement.cyclic [] [] a b c ⟨a, b, c⟩ ⟨b, c, a⟩
    (Or.inl rfl) (Or.inr (Or.inl rfl)) .original
