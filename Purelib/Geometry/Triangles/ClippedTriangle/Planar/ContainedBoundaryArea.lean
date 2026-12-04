module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedArea
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.List.Permutation
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Conditional assembly of the retained boundary area

The four banks partition the original surviving indexed occurrences. Their
same-side geometry and displacements are inputs, not consequences of containment.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Polygon

/-- The retained original vertices used to read indexed side endpoints. -/
abbrev boundaryCoordinates (box : Box) (face : CoordinateTriangle) :=
  CoordinateTriangulation.vertexAt
    (CoordinateTriangulation.triangleVertices (boxLineSequence box face).leaves)

/-- Read the signed horizontal displacement of original indexed side occurrences. -/
@[expose] def boundaryHorizontal (box : Box) (face : CoordinateTriangle)
    (sides : List (IndexedSide (boxLineSequence box face).leaves)) : Rational :=
  IntervalFlux.displacement ((sides.map (edge cornerIndex)).map (fun e =>
    ((boundaryCoordinates box face e.start).re, (boundaryCoordinates box face e.finish).re)))

/-- Read the signed vertical displacement of original indexed side occurrences. -/
@[expose] def boundaryVertical (box : Box) (face : CoordinateTriangle)
    (sides : List (IndexedSide (boxLineSequence box face).leaves)) : Rational :=
  IntervalFlux.displacement ((sides.map (edge cornerIndex)).map (fun e =>
    ((boundaryCoordinates box face e.start).im, (boundaryCoordinates box face e.finish).im)))

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
set_option genInjectivity false in
/-- Four side banks of the actual surviving original occurrences.

The permutation is on original face-side indices before coordinate readback.
Each endpoint of each bank lies on its named side; no chain, distinctness,
coverage, or orientation is inferred from these conditions.
-/
structure BoundaryBanks {box : Box} {face : CoordinateTriangle} (work : FilteredIncidence box face) where
  /-- Bottom-side original occurrences. -/
  bottom : List (IndexedSide (boxLineSequence box face).leaves)
  /-- Right-side original occurrences. -/
  right : List (IndexedSide (boxLineSequence box face).leaves)
  /-- Top-side original occurrences. -/
  top : List (IndexedSide (boxLineSequence box face).leaves)
  /-- Left-side original occurrences. -/
  left : List (IndexedSide (boxLineSequence box face).leaves)
  /-- The banks preserve every original surviving occurrence and its multiplicity. -/
  partition : List.Perm (work.boundarySides ++ work.exposedSides) (bottom ++ right ++ top ++ left)
  /-- Both endpoints of every bottom occurrence have the lower imaginary coordinate. -/
  bottom_on : ∀ e ∈ bottom.map (edge cornerIndex),
    (boundaryCoordinates box face e.start).im = box.yLower ∧
    (boundaryCoordinates box face e.finish).im = box.yLower
  /-- Both endpoints of every right occurrence have the upper real coordinate. -/
  right_on : ∀ e ∈ right.map (edge cornerIndex),
    (boundaryCoordinates box face e.start).re = box.xUpper ∧
    (boundaryCoordinates box face e.finish).re = box.xUpper
  /-- Both endpoints of every top occurrence have the upper imaginary coordinate. -/
  top_on : ∀ e ∈ top.map (edge cornerIndex),
    (boundaryCoordinates box face e.start).im = box.yUpper ∧
    (boundaryCoordinates box face e.finish).im = box.yUpper
  /-- Both endpoints of every left occurrence have the lower real coordinate. -/
  left_on : ∀ e ∈ left.map (edge cornerIndex),
    (boundaryCoordinates box face e.start).re = box.xLower ∧
    (boundaryCoordinates box face e.finish).re = box.xLower

/-- The actual clipped cell area is the four weighted signed displacements.

The supplied banks partition the combined original boundary and exposed sides;
the geometry hypothesis applies to both actual endpoints of every occurrence.
-/
theorem BoundaryBanks.weighted_area {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper) :
    cellArea box face =
      -box.yLower * boundaryHorizontal box face banks.bottom / 2 +
      (box.xUpper * boundaryVertical box face banks.right / 2 +
      (-box.yUpper * boundaryHorizontal box face banks.top / 2 +
        box.xLower * boundaryVertical box face banks.left / 2)) := by
  have original := work.cellArea_eq_boundary_add_sideArea proper
  rw [← work.exposed_eq_sideArea proper, ← CoordinateBoundary.edgeSum_append,
    ← Map.map_append] at original
  have reorder := Stokes.EdgeReordering.ofPermutation (Permutation.map (edge cornerIndex) banks.partition)
  rw [CoordinateBoundary.edgeSum_reordering _ reorder, Map.map_append, Map.map_append,
    Map.map_append, CoordinateBoundary.edgeSum_append, CoordinateBoundary.edgeSum_append,
    CoordinateBoundary.edgeSum_append,
    BoxChains.horizontal_displacement _ _ _ banks.bottom_on,
    BoxChains.vertical_displacement _ _ _ banks.right_on,
    BoxChains.horizontal_displacement _ _ _ banks.top_on,
    BoxChains.vertical_displacement _ _ _ banks.left_on] at original
  rw [original]
  dsimp only [boundaryHorizontal, boundaryVertical]
  ring1

/-- Positive signed side displacements give the positive signed box area.

The equations concern the same supplied original occurrence banks as the area
assembly; they do not assert that such coverage holds for a contained triangle.
-/
theorem BoundaryBanks.cellArea_positive {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (bottom : boundaryHorizontal box face banks.bottom = box.xUpper - box.xLower)
    (right : boundaryVertical box face banks.right = box.yUpper - box.yLower)
    (top : boundaryHorizontal box face banks.top = -(box.xUpper - box.xLower))
    (left : boundaryVertical box face banks.left = -(box.yUpper - box.yLower)) :
    cellArea box face = (box.xUpper - box.xLower) * (box.yUpper - box.yLower) := by
  rw [banks.weighted_area proper, bottom, right, top, left]
  calc
    _ = ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) / 2 +
        ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) / 2 := by
      simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := Purelib.Data.Rat.Fraction.Field.two_halves _

/-- Reversed signed side displacements give the negative signed box area.

The four displacement equations refer to the same original occurrence banks
and do not themselves establish geometric coverage.
-/
theorem BoundaryBanks.cellArea_reversed {box : Box} {face : CoordinateTriangle}
    {work : FilteredIncidence box face} (banks : BoundaryBanks work) (proper : box.Proper)
    (bottom : boundaryHorizontal box face banks.bottom = -(box.xUpper - box.xLower))
    (right : boundaryVertical box face banks.right = -(box.yUpper - box.yLower))
    (top : boundaryHorizontal box face banks.top = box.xUpper - box.xLower)
    (left : boundaryVertical box face banks.left = box.yUpper - box.yLower) :
    cellArea box face = -((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) := by
  rw [banks.weighted_area proper, bottom, right, top, left]
  calc
    _ = (-((box.xUpper - box.xLower) * (box.yUpper - box.yLower))) / 2 +
        (-((box.xUpper - box.xLower) * (box.yUpper - box.yLower))) / 2 := by
      simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = _ := Purelib.Data.Rat.Fraction.Field.two_halves _

end Purelib.Geometry.Triangles.ClippedTriangle.Planar

end
