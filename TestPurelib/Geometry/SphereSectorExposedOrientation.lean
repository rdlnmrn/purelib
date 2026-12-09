module

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ExposedOrientation
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import checks for the original refinement's strict orientation transfer. -/

namespace TestPurelib.Geometry.SphereSectorExposedOrientation

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- Both signs transfer to an actual nonzero original leaf occurrence. -/
example (box : Box) (original : CoordinateTriangle)
    (side : IndexedSide (boxLineSequence box original).leaves)
    (nonzero : coordinateTriangleArea
      ((boxLineSequence box original).leaves.get side.val.source).first
      ((boxLineSequence box original).leaves.get side.val.source).second
      ((boxLineSequence box original).leaves.get side.val.source).third ≠ 0) :
    (0 < coordinateTriangleArea original.first original.second original.third →
      0 < coordinateTriangleArea
        ((boxLineSequence box original).leaves.get side.val.source).first
        ((boxLineSequence box original).leaves.get side.val.source).second
        ((boxLineSequence box original).leaves.get side.val.source).third) ∧
    (coordinateTriangleArea original.first original.second original.third < 0 →
      coordinateTriangleArea
        ((boxLineSequence box original).leaves.get side.val.source).first
        ((boxLineSequence box original).leaves.get side.val.source).second
        ((boxLineSequence box original).leaves.get side.val.source).third < 0) :=
  exposedSide_area_sign side nonzero

/-- An ordinary-import client can use both strict directions on each original box side. -/
example (box : Box) (original : CoordinateTriangle) (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves) (member : side ∈ work.exposedSides)
    (nonzero : coordinateTriangleArea
      ((boxLineSequence box original).leaves.get side.val.source).first
      ((boxLineSequence box original).leaves.get side.val.source).second
      ((boxLineSequence box original).leaves.get side.val.source).third ≠ 0) :
    ∀ boundary : Fin 4,
      (sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
       sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0) →
      (0 < coordinateTriangleArea original.first original.second original.third →
       0 < sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
         (sourceCoordinates (boxLineSequence box original).leaves side.val).2) ∧
      (coordinateTriangleArea original.first original.second original.third < 0 →
       sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
         (sourceCoordinates (boxLineSequence box original).leaves side.val).2 < 0) := by
  intro boundary
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · exact fun support => work.exposedSide_direction side member 0 support nonzero
  · exact fun support => work.exposedSide_direction side member 1 support nonzero
  · exact fun support => work.exposedSide_direction side member 2 support nonzero
  · exact fun support => work.exposedSide_direction side member 3 support nonzero

/-- Arbitrary selected original occurrences support both parent signs on every box side. -/
example (box : Box) (original : CoordinateTriangle) (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves)
    (selected : selectedSide work.selected.val side = true)
    (nonzero : coordinateTriangleArea
      ((boxLineSequence box original).leaves.get side.val.source).first
      ((boxLineSequence box original).leaves.get side.val.source).second
      ((boxLineSequence box original).leaves.get side.val.source).third ≠ 0) :
    ∀ boundary : Fin 4,
      (sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
       sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0) →
      (0 < coordinateTriangleArea original.first original.second original.third →
       0 < sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
         (sourceCoordinates (boxLineSequence box original).leaves side.val).2) ∧
      (coordinateTriangleArea original.first original.second original.third < 0 →
       sideAdvance boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1
         (sourceCoordinates (boxLineSequence box original).leaves side.val).2 < 0) := by
  intro boundary support
  exact work.selectedSide_direction side selected boundary support nonzero

/-- Positive original orientation makes a selected bottom occurrence advance to the right. -/
example (box : Box) (original : CoordinateTriangle) (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves)
    (selected : selectedSide work.selected.val side = true)
    (support : sideDistance box 0 (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
      sideDistance box 0 (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0)
    (nonzero : coordinateTriangleArea
      ((boxLineSequence box original).leaves.get side.val.source).first
      ((boxLineSequence box original).leaves.get side.val.source).second
      ((boxLineSequence box original).leaves.get side.val.source).third ≠ 0)
    (positive : 0 < coordinateTriangleArea original.first original.second original.third) :
    0 < (sourceCoordinates (boxLineSequence box original).leaves side.val).2.re -
      (sourceCoordinates (boxLineSequence box original).leaves side.val).1.re :=
  (work.selectedSide_direction side selected 0 support nonzero).1 positive

/-- Negative original orientation makes a selected top occurrence advance to the right. -/
example (box : Box) (original : CoordinateTriangle) (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves)
    (selected : selectedSide work.selected.val side = true)
    (support : sideDistance box 2 (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
      sideDistance box 2 (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0)
    (nonzero : coordinateTriangleArea
      ((boxLineSequence box original).leaves.get side.val.source).first
      ((boxLineSequence box original).leaves.get side.val.source).second
      ((boxLineSequence box original).leaves.get side.val.source).third ≠ 0)
    (negative : coordinateTriangleArea original.first original.second original.third < 0) :
    (sourceCoordinates (boxLineSequence box original).leaves side.val).1.re -
      (sourceCoordinates (boxLineSequence box original).leaves side.val).2.re < 0 :=
  (work.selectedSide_direction side selected 2 support nonzero).2 negative

end TestPurelib.Geometry.SphereSectorExposedOrientation
