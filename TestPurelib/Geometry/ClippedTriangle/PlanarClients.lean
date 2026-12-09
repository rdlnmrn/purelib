module

import Purelib.Data.Rat.Fraction.Cast
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Grid
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Area
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.AreaBounds
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RadialPolygonZeroTime
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.RayChord
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.AxisLeaf
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Neighborhood
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Payment
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.RadialNeighborhood
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Refinement
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.GridCommon
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.Coherence
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceComparison
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceSum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceWidth
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.Tagged
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.TaggedMeshReading
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.AbsoluteArea
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedBoundaryArea
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedBoxArea
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedSideBounds
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedSideCrossing
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedSideDisplacement
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedSideDivergence
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ExposedSupport
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.LocatedSide
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SidePartition
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.Coherence
meta import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceWidth
meta import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.Tagged
import Purelib.Geometry.Triangles.SignedArea

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Planar clipped-triangle and sector client regressions

Consolidated ordinary-import client regressions for planar clipped triangles,
contained-box area, grid neighborhoods, and spherical cap/sector pieces.
-/

namespace TestPurelib.Geometry.ClippedTriangle.PlanarClients

open Purelib.Data.Rat

namespace SphereCapMappedArea

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The original quadrant boundary bank. -/
private def boundaries : Boundaries := Boundaries.ofQuadrants
/-- Its stored differential bank. -/
private def differentials := Boundaries.Differentials.ofCurves boundaries
/-- Its preparations retain that differential bank. -/
private def preparations := Boundaries.Preparations.ofDifferentials differentials
/-- The first actual prepared quarter arc. -/
private def prepared := preparations.get 0
/-- The actual converted cap map and its expression bank. -/
private def expressions := RationalMap.Expressions.ofMap (Cap.Map.ofPrepared prepared)

/-- A nondegenerate actual chord polygon has the computed signed area. -/
example : Basic.polygonSignedArea (Cap.Map.rectangleVertices prepared (1 / 2) 1 (1 / 2) 1) =
    (3 / 20 : Rational) := by
  rewrite [Cap.Map.rectangle_area_kernel]
  decide

/-- The same actual polygon differs from its original lower-left Jacobian weight by a nonzero amount. -/
example : Basic.polygonSignedArea (Cap.Map.rectangleVertices prepared (1 / 2) 1 (1 / 2) 1) -
    expressions.determinant.eval (Point.environment ⟨1 / 2, 1 / 2⟩) * ((1 - 1 / 2) * (1 - 1 / 2)) =
      (7 / 100 : Rational) := by
  rewrite [Cap.Map.rectangle_area_discrepancy]
  change ((1 - 1 / 2 : Rational) * (1 - 1 / 2)) *
    ((2 * (1 / 2 + 1) * (1 / 2) * 1) / (((1 / 2) ^ 2 + 1) * (1 ^ 2 + 1)) -
      ((1 / 2) * (4 * (1 / 2) ^ 2)) / (((1 / 2) ^ 2 + 1) * ((1 / 2) ^ 2 + 1))) = 7 / 100
  have numerator : (7 : Rational) = Fraction.Cast.fromInt 7 :=
    Fraction.Cast.natCast_eq_fromInt 7
  have denominator : (100 : Rational) = Fraction.Cast.fromInt 100 :=
    Fraction.Cast.natCast_eq_fromInt 100
  rewrite [numerator, denominator]
  decide

/-- A zero-width original scale interval has zero chord area. -/
example : Basic.polygonSignedArea (Cap.Map.rectangleVertices prepared (1 / 2) (1 / 2) (1 / 2) 1) = 0 := by
  rewrite [Cap.Map.rectangle_area_kernel]
  decide

/-- The collapsed initial-time edge produces zero polygon area. -/
example : Basic.polygonSignedArea (Cap.Map.rectangleVertices prepared 0 1 0 1) = 0 := by
  rewrite [Cap.Map.rectangle_area_kernel]
  decide

/-- A zero-width original time interval has zero chord area. -/
example : Basic.polygonSignedArea (Cap.Map.rectangleVertices prepared 0 1 (1 / 2) (1 / 2)) = 0 := by
  rewrite [Cap.Map.rectangle_area_kernel]
  decide

/-- Reversing the original scale interval reverses the chord polygon's signed area. -/
example : Basic.polygonSignedArea (Cap.Map.rectangleVertices prepared 1 (1 / 2) (1 / 2) 1) =
    (-3 / 20 : Rational) := by
  rewrite [Cap.Map.rectangle_area_kernel]
  decide

end SphereCapMappedArea

namespace SphereCapMappedAreaBounds

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The original quadrant boundary bank. -/
private def boundaries : Boundaries := Boundaries.ofQuadrants
/-- The corresponding differential bank. -/
private def differentials := Boundaries.Differentials.ofCurves boundaries
/-- Preparations retaining that bank. -/
private def preparations := Boundaries.Preparations.ofDifferentials differentials
/-- The first original prepared quarter arc. -/
private def prepared := preparations.get 0
/-- The original prepared map expression bank. -/
private def expressions := RationalMap.Expressions.ofMap (Cap.Map.ofPrepared prepared)

/-- A nondegenerate rectangle pays its actual chord/Jacobian discrepancy. -/
example : Fraction.abs
    (Basic.polygonSignedArea (Cap.Map.rectangleVertices prepared (1 / 2) 1 (1 / 2) 1) -
      expressions.determinant.eval (Point.environment ⟨1 / 2, 1 / 2⟩) *
        ((1 - 1 / 2) * (1 - 1 / 2))) ≤
    ((1 - 1 / 2 : Rational) * (1 - 1 / 2)) *
      (4 * ((1 - 1 / 2) + (1 - 1 / 2))) := by
  apply Cap.Map.rectangle_area_discrepancy_width_bound prepared expressions <;> decide

/-- A collapsed scale side is covered by the same original-map payment. -/
example : Fraction.abs
    (Basic.polygonSignedArea (Cap.Map.rectangleVertices prepared (1 / 2) (1 / 2) 0 1) -
      expressions.determinant.eval (Point.environment ⟨1 / 2, 0⟩) *
        (((1 / 2) - (1 / 2)) * (1 - 0))) ≤
    (((1 / 2 : Rational) - (1 / 2)) * (1 - 0)) *
      (4 * (((1 / 2) - (1 / 2)) + (1 - 0))) := by
  apply Cap.Map.rectangle_area_discrepancy_width_bound prepared expressions <;> decide

/-- A collapsed time side is also covered by the same payment. -/
example : Fraction.abs
    (Basic.polygonSignedArea (Cap.Map.rectangleVertices prepared 0 1 (1 / 2) (1 / 2)) -
      expressions.determinant.eval (Point.environment ⟨0, 1 / 2⟩) *
        ((1 - 0) * ((1 / 2) - (1 / 2)))) ≤
    ((1 - 0 : Rational) * ((1 / 2) - (1 / 2))) *
      (4 * ((1 - 0) + ((1 / 2) - (1 / 2)))) := by
  apply Cap.Map.rectangle_area_discrepancy_width_bound prepared expressions <;> decide

end SphereCapMappedAreaBounds

namespace SphereCapPolygonZeroTime

open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Cap.Map.RadialPolygon

private def boundaries : Boundaries := Boundaries.ofQuadrants
private def differentials := Boundaries.Differentials.ofCurves boundaries
private def preparations := Boundaries.Preparations.ofDifferentials differentials

/-- A radius below the inner scale is still in the collapsed original polygon. -/
example (index : Quadrant) : Contains (preparations.get index) (1 / 2) (3 / 4) 0 1
    ((Cap.Map.ofPrepared (preparations.get index)).eval ⟨1 / 4, 1⟩) :=
  zero_time_radial _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- The axis belongs even for equal positive scales. -/
example (index : Quadrant) : Contains (preparations.get index) (1 / 2) (1 / 2) 0 1
    (Quadrant.axis index) := by
  have member := zero_time_radial (preparations.get index) (1 / 2) (1 / 2) 1 0
    (by decide) (by decide) (by decide) (by decide)
  rewrite [Cap.Map.eval, Cap.parameterize_zero] at member
  exact member

/-- The zero-scale polygon consists precisely of the original axis point. -/
example (index : Quadrant) (point : Point Rational) :
    Contains (preparations.get index) 0 0 0 1 point ↔ point = Quadrant.axis index := by
  constructor
  · exact zero_scales_axis _ _ _
  · intro same
    rewrite [same]
    have member := zero_time_radial (preparations.get index) 0 0 1 0
      (by decide) (by decide) (by decide) (by decide)
    rewrite [Cap.Map.eval, Cap.parameterize_zero] at member
    exact member

/-- Positive non-axis members recover the original endpoint time and bounded scale. -/
example (index : Quadrant) {point : Point Rational}
    (member : Contains (preparations.get index) 0 (3 / 4) 0 1 point)
    (nonaxis : point ≠ Quadrant.axis index) :
    (Cap.coordinates index point).y = 1 ∧ 0 < (Cap.coordinates index point).x ∧
    (Cap.coordinates index point).x ≤ 3 / 4 ∧
    (Cap.Map.ofPrepared (preparations.get index)).eval (Cap.coordinates index point) = point :=
  zero_time_coordinates _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) member nonaxis

end SphereCapPolygonZeroTime

namespace SphereCapRayChord

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Cap.Map.RayChord

private def boundaries : Boundaries := Boundaries.ofQuadrants
private def differentials := Boundaries.Differentials.ofCurves boundaries
private def preparations := Boundaries.Preparations.ofDifferentials differentials

/-- This interior ray has exact nontrivial radial and chord weights. -/
example : factor (1 / 3) (1 / 2) 1 = (5 / 6 : Rational) := by decide

/-- The corresponding chord weight selects the same original endpoints. -/
example : chordWeight (1 / 3) (1 / 2) 1 = (1 / 6 : Rational) := by decide

/-- Every original quadrant uses its actual preparation and fixed-scale endpoints. -/
example (index : Quadrant) (scale : Rational) :
    (Cap.Map.ofPrepared (preparations.get index)).eval
        ⟨scale * factor (1 / 4) (1 / 2) (3 / 4), 1 / 2⟩ =
      Cap.Map.ArcChord.originalCapChord (preparations.get index) scale (1 / 4) (3 / 4)
        (chordWeight (1 / 4) (1 / 2) (3 / 4)) :=
  (original_cap_chord (preparations.get index) scale (1 / 4) (1 / 2) (3 / 4)
    (by decide) (by decide) (by decide) (by decide)).1

/-- Both original endpoints have unit radial factor. -/
example : factor (1 / 4) (1 / 4) (3 / 4) = (1 : Rational) ∧
    factor (1 / 4) (3 / 4) (3 / 4) = (1 : Rational) :=
  ⟨factor_first _ _ (by decide) (by decide), factor_last _ _ (by decide) (by decide)⟩

/-- The zero axis and a positive coincident interval are retained explicitly. -/
example (index : Quadrant) (scale : Rational) :
    Cap.Map.ArcChord.cap (preparations.get index) (scale * factor 0 0 (1 / 2)) 0 =
      Cap.Map.ArcChord.capChord (preparations.get index) scale 0 (1 / 2) 0 ∧
    Cap.Map.ArcChord.cap (preparations.get index) (scale * factor (1 / 2) (1 / 2) (1 / 2)) (1 / 2) =
      Cap.Map.ArcChord.capChord (preparations.get index) scale (1 / 2) (1 / 2) (1 / 3) :=
  ⟨cap_chord_axis _ _ _, cap_chord_coincident _ _ _ _ (by decide)⟩

end SphereCapRayChord

namespace SpherePhysicalPieceComparison

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

example {quarter : Quadrant} {leftDepth rightDepth : Nat}
    (left : Reading quarter leftDepth) (right : Reading quarter rightDepth) :
    left.capBound.lower ≤ right.capBound.upper ∧ right.capBound.lower ≤ left.capBound.upper :=
  left.capBounds_overlap right

example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.capBound.Contains reading.capTagTotal :=
  reading.capTagTotal_mem_capBound

end SpherePhysicalPieceComparison

namespace SpherePhysicalPieceSum

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.triangleTagTotal + reading.capTagTotal = reading.value + reading.chordTagTotal :=
  reading.pieceTagTotal_sum

example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    -((12 : Rational) / ((2 ^ depth : Nat) : Rational)) ≤
        reading.triangleTagTotal + reading.capTagTotal - reading.value ∧
      reading.triangleTagTotal + reading.capTagTotal - reading.value ≤ 0 :=
  reading.pieceTagTotal_range

example (quarter : Quadrant) (reading : Reading quarter 0) :
    reading.triangleTagTotal + reading.capTagTotal = reading.value + reading.chordTagTotal :=
  reading.pieceTagTotal_sum

example (quarter : Quadrant) (reading : Reading quarter 1) :
    let cell := Cell.build quarter ((1, 1) : Grid.Index 2)
    (reading.pieceTag cell).re + (reading.pieceTag cell).im = 1 := by
  dsimp only
  rw [reading.pieceTag_eq]
  change Grid.lower (1 : Fin 2) + Grid.lower (1 : Fin 2) = 1
  decide

example (quarter : Quadrant) (reading : Reading quarter 1) :
    let cell := Cell.build quarter ((1, 1) : Grid.Index 2)
    triangleReading quarter (reading.pieceTag cell) + capReading quarter (reading.pieceTag cell) =
      signedReading quarter (reading.pieceTag cell) + signedReading quarter (reading.pieceTag cell) := by
  dsimp only
  have chord : (reading.pieceTag (Cell.build quarter ((1, 1) : Grid.Index 2))).re +
      (reading.pieceTag (Cell.build quarter ((1, 1) : Grid.Index 2))).im = 1 := by
    rw [reading.pieceTag_eq]
    change Grid.lower (1 : Fin 2) + Grid.lower (1 : Fin 2) = 1
    decide
  rw [triangleReading_of_side quarter _ (le_of_eq chord), capReading_of_side quarter _ (le_of_eq chord.symm)]

end SpherePhysicalPieceSum

namespace SpherePhysicalPieceWidth

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- Each original reading retains both the exact chord payment and the decreasing bound. -/
example {quarter : Quadrant} {depth : Nat} (reading : PhysicalGrid.Reading quarter depth) :
    reading.triangleBound.width ≤ reading.boxBound.width + 4 * Grid.chordArea (2 ^ depth) ∧
    reading.capBound.width ≤ reading.boxBound.width + 4 * Grid.chordArea (2 ^ depth) ∧
    reading.triangleBound.width ≤ 4028 / ((2 ^ depth : Nat) : Rational) ∧
    reading.capBound.width ≤ 4028 / ((2 ^ depth : Nat) : Rational) :=
  ⟨reading.pieceBounds_width_area_le.1, reading.pieceBounds_width_area_le.2,
    reading.pieceBounds_width_le.1, reading.pieceBounds_width_le.2⟩

/-- Closed chord points select the crossing payment and belong to both original masks. -/
example {quarter : Quadrant} {depth : Nat} (reading : PhysicalGrid.Reading quarter depth)
    (cell : PhysicalGrid.Cell quarter (2 ^ depth)) (point : Canonical)
    (inside : (reading.squareBox cell.index).Contains point) (chord : point.re + point.im = 1) :
    Grid.ChordCrossing cell.index ∧
    PhysicalGrid.triangleReading quarter point = PhysicalGrid.signedReading quarter point ∧
    PhysicalGrid.capReading quarter point = PhysicalGrid.signedReading quarter point :=
  ⟨(PhysicalGrid.chordCrossing_iff_grid reading.grid.positive cell.index).mp
      (reading.chordCrossing_of_point cell point inside chord),
    PhysicalGrid.triangleReading_of_side quarter point chord.le,
    PhysicalGrid.capReading_of_side quarter point chord.symm.le⟩

/-- A positive request yields both payments on one original reading above the supplied floor. -/
example (quarter : Quadrant) (request : Rational) (positive : 0 < request) (floor : Nat)
    (supplied : Option ((depth : Nat) × PhysicalGrid.Reading quarter depth)) :
    let selected := PhysicalGrid.requestedPieces quarter request positive floor supplied
    floor ≤ selected.depth ∧ selected.reading.triangleBound.width < request ∧
      selected.reading.capBound.width < request ∧ selected.supplied = supplied :=
  ⟨(PhysicalGrid.requestedPieces quarter request positive floor supplied).floor_le,
    (PhysicalGrid.requestedPieces quarter request positive floor supplied).triangle_paid,
    (PhysicalGrid.requestedPieces quarter request positive floor supplied).cap_paid,
    PhysicalGrid.requestedPieces_supplied quarter request positive floor supplied⟩

/-- Already-paid supplied readings are retained exactly at any depth and quadrant. -/
example {quarter : Quadrant} {depth floor : Nat} {request : Rational} (positive : 0 < request)
    (reading : PhysicalGrid.Reading quarter depth) (floorLe : floor ≤ depth)
    (triangle : reading.triangleBound.width < request) (cap : reading.capBound.width < request) :
    (PhysicalGrid.requestedPieces quarter request positive floor (some ⟨depth, reading⟩)).saved =
      ⟨depth, reading⟩ :=
  PhysicalGrid.requestedPieces_saved positive reading floorLe triangle cap

/-- Inclusive chord candidates include both endpoint-touching squares at depth two. -/
example : PhysicalGrid.ChordCrossing ((0, 3) : Grid.Index 4) ∧
    PhysicalGrid.ChordCrossing ((3, 0) : Grid.Index 4) := by decide

end SpherePhysicalPieceWidth

namespace SphereSectorContainedBoundaryArea

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- An arbitrary supplied original occurrence partition has the stated area fold. -/
example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper) :
    cellArea box face =
      -box.yLower * boundaryHorizontal box face banks.bottom / 2 +
      (box.xUpper * boundaryVertical box face banks.right / 2 +
      (-box.yUpper * boundaryHorizontal box face banks.top / 2 +
        box.xLower * boundaryVertical box face banks.left / 2)) :=
  banks.weighted_area proper

/-- The positive displacement conditions give a positive box area. -/
example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper)
    (bottom : boundaryHorizontal box face banks.bottom = box.xUpper - box.xLower)
    (right : boundaryVertical box face banks.right = box.yUpper - box.yLower)
    (top : boundaryHorizontal box face banks.top = -(box.xUpper - box.xLower))
    (left : boundaryVertical box face banks.left = -(box.yUpper - box.yLower)) :
    cellArea box face = (box.xUpper - box.xLower) * (box.yUpper - box.yLower) :=
  banks.cellArea_positive proper bottom right top left

/-- The reverse displacement conditions give the negative box area. -/
example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper)
    (bottom : boundaryHorizontal box face banks.bottom = -(box.xUpper - box.xLower))
    (right : boundaryVertical box face banks.right = -(box.yUpper - box.yLower))
    (top : boundaryHorizontal box face banks.top = box.xUpper - box.xLower)
    (left : boundaryVertical box face banks.left = box.yUpper - box.yLower) :
    cellArea box face = -((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) :=
  banks.cellArea_reversed proper bottom right top left

end SphereSectorContainedBoundaryArea

namespace SphereSectorContainedBoxArea

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

example {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (accuracy : Rational) (accuracyPositive : 0 < accuracy)
    (orientation : 0 < coordinateTriangleArea face.first face.second face.third) :
    cellArea box face = (box.xUpper - box.xLower) * (box.yUpper - box.yLower) :=
  work.contained_cellArea_positive proper corners nonzero accuracy accuracyPositive orientation

example {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (accuracy : Rational) (accuracyPositive : 0 < accuracy)
    (orientation : coordinateTriangleArea face.first face.second face.third < 0) :
    cellArea box face = -((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) :=
  work.contained_cellArea_reversed proper corners nonzero accuracy accuracyPositive orientation

end SphereSectorContainedBoxArea

namespace SphereSectorContainedSideBounds

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- Every side of any original selected incidence has bounded scalar endpoints. -/
example {box : Box} {face : CoordinateTriangle} (work : FilteredIncidence box face)
    (side : Fin 4) :
    ∀ e ∈ occurrenceScalarBank side (work.combinedBank side),
      sideLower box side ≤ e.1 ∧ e.1 ≤ sideUpper box side ∧
      sideLower box side ≤ e.2 ∧ e.2 ≤ sideUpper box side :=
  work.combinedBank_scalar_bounds side

/-- The same law applies to the selected leaves of a concrete reversed face. -/
example (side : Fin 4) :
    ∀ e ∈ occurrenceScalarBank side
      ((filteredIncidence Box.unit ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩⟩).combinedBank side),
      sideLower Box.unit side ≤ e.1 ∧ e.1 ≤ sideUpper Box.unit side ∧
      sideLower Box.unit side ≤ e.2 ∧ e.2 ≤ sideUpper Box.unit side :=
  (filteredIncidence Box.unit ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩⟩).combinedBank_scalar_bounds side

end SphereSectorContainedSideBounds

namespace SphereSectorContainedSideCrossing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

example {box : Box} {face : CoordinateTriangle} (boundary : Fin 4) (cut : Rational)
    (sides : List (IndexedSide (boxLineSequence box face).leaves))
    (supported : ∀ side ∈ sides, sideSupport side boundary) :
    supportedScalarCutSum box boundary cut sides =
      IntervalFlux.crossings (occurrenceScalarBank boundary sides) cut :=
  occurrence_supportedCut_crossings boundary cut sides supported

example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (accuracy : Rational) (positive : 0 < accuracy) :
    let cut := sideScalar 0 (cornerSidePoint box 0 (boxLineSequence box face).leaves)
    (sideLower box 0 < cut ∧ cut < sideUpper box 0) ∧
    (0 < coordinateTriangleArea face.first face.second face.third →
      IntervalFlux.crossings (occurrenceScalarBank 0 banks.bottom) cut = 1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      IntervalFlux.crossings (occurrenceScalarBank 0 banks.bottom) cut = -1) :=
  banks.bottom_signed_crossing proper corners accuracy positive

example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (accuracy : Rational) (positive : 0 < accuracy) :
    let cut := sideScalar 1 (cornerSidePoint box 1 (boxLineSequence box face).leaves)
    (sideLower box 1 < cut ∧ cut < sideUpper box 1) ∧
    (0 < coordinateTriangleArea face.first face.second face.third →
      IntervalFlux.crossings (occurrenceScalarBank 1 banks.right) cut = 1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      IntervalFlux.crossings (occurrenceScalarBank 1 banks.right) cut = -1) :=
  banks.right_signed_crossing proper corners accuracy positive

example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (accuracy : Rational) (positive : 0 < accuracy) :
    let cut := sideScalar 2 (cornerSidePoint box 2 (boxLineSequence box face).leaves)
    (sideLower box 2 < cut ∧ cut < sideUpper box 2) ∧
    (0 < coordinateTriangleArea face.first face.second face.third →
      IntervalFlux.crossings (occurrenceScalarBank 2 banks.top) cut = -1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      IntervalFlux.crossings (occurrenceScalarBank 2 banks.top) cut = 1) :=
  banks.top_signed_crossing proper corners accuracy positive

example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (accuracy : Rational) (positive : 0 < accuracy) :
    let cut := sideScalar 3 (cornerSidePoint box 3 (boxLineSequence box face).leaves)
    (sideLower box 3 < cut ∧ cut < sideUpper box 3) ∧
    (0 < coordinateTriangleArea face.first face.second face.third →
      IntervalFlux.crossings (occurrenceScalarBank 3 banks.left) cut = -1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      IntervalFlux.crossings (occurrenceScalarBank 3 banks.left) cut = 1) :=
  banks.left_signed_crossing proper corners accuracy positive

end SphereSectorContainedSideCrossing

namespace SphereSectorContainedSideDisplacement

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

example {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (accuracy : Rational) (accuracyPositive : 0 < accuracy)
    (orientation : 0 < coordinateTriangleArea face.first face.second face.third) :
    IntervalFlux.displacement (occurrenceScalarBank 0 (work.containedBoundaryBanks proper corners nonzero).bottom) =
      sideUpper box 0 - sideLower box 0 ∧
    IntervalFlux.displacement (occurrenceScalarBank 1 (work.containedBoundaryBanks proper corners nonzero).right) =
      sideUpper box 1 - sideLower box 1 ∧
    IntervalFlux.displacement (occurrenceScalarBank 2 (work.containedBoundaryBanks proper corners nonzero).top) =
      sideLower box 2 - sideUpper box 2 ∧
    IntervalFlux.displacement (occurrenceScalarBank 3 (work.containedBoundaryBanks proper corners nonzero).left) =
      sideLower box 3 - sideUpper box 3 :=
  work.contained_positive_side_displacements proper corners nonzero accuracy accuracyPositive orientation

example {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (accuracy : Rational) (accuracyPositive : 0 < accuracy)
    (orientation : coordinateTriangleArea face.first face.second face.third < 0) :
    IntervalFlux.displacement (occurrenceScalarBank 0 (work.containedBoundaryBanks proper corners nonzero).bottom) =
      sideLower box 0 - sideUpper box 0 ∧
    IntervalFlux.displacement (occurrenceScalarBank 1 (work.containedBoundaryBanks proper corners nonzero).right) =
      sideLower box 1 - sideUpper box 1 ∧
    IntervalFlux.displacement (occurrenceScalarBank 2 (work.containedBoundaryBanks proper corners nonzero).top) =
      sideUpper box 2 - sideLower box 2 ∧
    IntervalFlux.displacement (occurrenceScalarBank 3 (work.containedBoundaryBanks proper corners nonzero).left) =
      sideUpper box 3 - sideLower box 3 :=
  work.contained_negative_side_displacements proper corners nonzero accuracy accuracyPositive orientation

end SphereSectorContainedSideDisplacement

namespace SphereSectorContainedSideDivergence

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- The actual bottom bank is balanced at each strict interior point. -/
example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper) (point : Canonical)
    (inside : SideInterior box 0 point) :
    IntervalFlux.divergence (occurrenceScalarBank 0 banks.bottom) (sideScalar 0 point) = 0 :=
  banks.bottom_scalar_divergence_zero proper point inside

/-- The actual right bank is balanced at each strict interior point. -/
example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper) (point : Canonical)
    (inside : SideInterior box 1 point) :
    IntervalFlux.divergence (occurrenceScalarBank 1 banks.right) (sideScalar 1 point) = 0 :=
  banks.right_scalar_divergence_zero proper point inside

/-- The actual top bank is balanced at each strict interior point. -/
example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper) (point : Canonical)
    (inside : SideInterior box 2 point) :
    IntervalFlux.divergence (occurrenceScalarBank 2 banks.top) (sideScalar 2 point) = 0 :=
  banks.top_scalar_divergence_zero proper point inside

/-- The actual left bank is balanced at each strict interior point. -/
example {box : Box} {face : CoordinateTriangle} {work : FilteredIncidence box face}
    (banks : BoundaryBanks work) (proper : box.Proper) (point : Canonical)
    (inside : SideInterior box 3 point) :
    IntervalFlux.divergence (occurrenceScalarBank 3 banks.left) (sideScalar 3 point) = 0 :=
  banks.left_scalar_divergence_zero proper point inside

end SphereSectorContainedSideDivergence

namespace SphereSectorCutVariation

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Geometry.Triangles
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- Either chosen side of an independently built cut retains the original absolute fan area. -/
private theorem original_cut (axis : ClippedTriangle.Axis) (cut : Rational)
    (a b c : Point Rational) (side : Bool) :
    let cache := ClippedTriangle.build axis cut a b c
    fanAbsoluteArea (selected side (ClippedTriangle.polygons cache)) +
      fanAbsoluteArea (discarded side (ClippedTriangle.polygons cache)) =
        Fraction.abs (coordinateTriangleArea
          (ClippedTriangle.toCanonical a) (ClippedTriangle.toCanonical b) (ClippedTriangle.toCanonical c)) :=
  selected_discarded_fan_absolute axis cut (ClippedTriangle.triangle a b c)
    (ClippedTriangle.build axis cut a b c) side

/-- A crossing ending on the line obeys the result for both possible side selections. -/
example (side : Bool) :
    let cache := ClippedTriangle.build .x 0 ⟨1, 0⟩ ⟨-1, 2⟩ ⟨0, 0⟩
    fanAbsoluteArea (selected side (ClippedTriangle.polygons cache)) +
      fanAbsoluteArea (discarded side (ClippedTriangle.polygons cache)) =
        Fraction.abs (coordinateTriangleArea ⟨1, 0⟩ ⟨-1, 2⟩ ⟨0, 0⟩) :=
  original_cut .x 0 ⟨1, 0⟩ ⟨-1, 2⟩ ⟨0, 0⟩ side

/-- The reversed orientation has the same absolute-area guarantee. -/
example (side : Bool) :
    let cache := ClippedTriangle.build .x 0 ⟨1, 0⟩ ⟨0, 0⟩ ⟨-1, 2⟩
    fanAbsoluteArea (selected side (ClippedTriangle.polygons cache)) +
      fanAbsoluteArea (discarded side (ClippedTriangle.polygons cache)) =
        Fraction.abs (coordinateTriangleArea ⟨1, 0⟩ ⟨0, 0⟩ ⟨-1, 2⟩) :=
  original_cut .x 0 ⟨1, 0⟩ ⟨0, 0⟩ ⟨-1, 2⟩ side

/-- Repeated on-line occurrences remain valid input to the same original-cut theorem. -/
example (side : Bool) :
    let cache := ClippedTriangle.build .y 0 ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩
    fanAbsoluteArea (selected side (ClippedTriangle.polygons cache)) +
      fanAbsoluteArea (discarded side (ClippedTriangle.polygons cache)) =
        Fraction.abs (coordinateTriangleArea ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩) :=
  original_cut .y 0 ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ side

end SphereSectorCutVariation

namespace SphereSectorExposedSupport

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

private abbrev triangle : CoordinateTriangle := ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩

/-- Each original box-side distance has its actual coordinate reading. -/
example (box : Box) (point : Canonical) :
    sideDistance box 0 point = point.im - box.yLower ∧
    sideDistance box 1 point = box.xUpper - point.re ∧
    sideDistance box 2 point = box.yUpper - point.im ∧
    sideDistance box 3 point = point.re - box.xLower :=
  ⟨sideDistance_bottom box point, sideDistance_right box point,
    sideDistance_top box point, sideDistance_left box point⟩

/-- The original unselected occurrence has one common outward side. -/
example (side : IndexedSide (boxLineSequence Box.unit triangle).leaves)
    (unselected : selectedSide (filteredIncidence Box.unit triangle).selected.val side = false) :
    ∃ boundary : Fin 4,
      sideDistance Box.unit boundary (sourceCoordinates (boxLineSequence Box.unit triangle).leaves side.val).1 ≤ 0 ∧
      sideDistance Box.unit boundary (sourceCoordinates (boxLineSequence Box.unit triangle).leaves side.val).2 ≤ 0 :=
  (filteredIncidence Box.unit triangle).unselectedSide_outward ⟨by decide, by decide⟩ side unselected

/-- The actual exposed occurrence has both original endpoints on one box side. -/
example (side : IndexedSide (boxLineSequence Box.unit triangle).leaves)
    (member : side ∈ (filteredIncidence Box.unit triangle).exposedSides) :
    ∃ boundary : Fin 4,
      sideDistance Box.unit boundary (sourceCoordinates (boxLineSequence Box.unit triangle).leaves side.val).1 = 0 ∧
      sideDistance Box.unit boundary (sourceCoordinates (boxLineSequence Box.unit triangle).leaves side.val).2 = 0 :=
  (filteredIncidence Box.unit triangle).exposedSide_same_support
    ⟨by decide, by decide⟩ side member

end SphereSectorExposedSupport

namespace SphereSectorGridAxisLeaf

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
open Purelib.Data.Rat.Fraction (Rational)

private def grid : BoundaryGrid 2 := BoundaryGrid.build 2 (by decide)

private def crossingBox : Box := ⟨-1, 1, 0, 1, by decide, by decide⟩

private def crossing : AxisLeaf crossingBox 0 grid :=
  AxisLeaf.ofMixed crossingBox 0 grid ⟨1, 1⟩ ⟨-1, 1⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A horizontal crossing clips the original first coordinate. -/
example : crossing.point = (⟨0, 1⟩ : Point Rational) := by
  rw [crossing, AxisLeaf.ofMixed_point]
  decide

/-- The selected index is the actual top cell in the original first axis strip. -/
example : quadrantSquareContaining grid.positive 0 crossing.point = ((0, 1) : Index 2) := by
  rw [show crossing.point = (⟨0, 1⟩ : Point Rational) by
    rw [crossing, AxisLeaf.ofMixed_point]
    decide]
  decide

/-- The selected original cached cell contains the crossing point. -/
example : quadrantSquareContaining grid.positive 0 crossing.point ∈ grid.axisCells ∧
    QuadrantContains 0 (quadrantSquareContaining grid.positive 0 crossing.point) crossing.point :=
  ⟨crossing.cell_mem, crossing.cell_contains⟩

private def touching : AxisLeaf crossingBox 0 grid :=
  AxisLeaf.ofMixed crossingBox 0 grid ⟨0, 1⟩ ⟨-1, 1⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- An inside point already on the axis remains that same point. -/
example : touching.point = (⟨0, 1⟩ : Point Rational) := by
  rw [touching, AxisLeaf.ofMixed_point]
  decide

private def lineBox : Box := ⟨-1, -1, -1, 1, by decide, by decide⟩

private def lineCrossing : AxisLeaf lineBox 1 grid :=
  AxisLeaf.ofMixed lineBox 1 grid ⟨-1, 1⟩ ⟨-1, -1⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A zero-width box in a rotated quadrant still retains the axis intersection. -/
example : lineCrossing.point = (⟨-1, 0⟩ : Point Rational) := by
  rw [lineCrossing, AxisLeaf.ofMixed_point]
  decide

/-- The actual rotated zero-width leaf and its original axis table share the witness. -/
example : lineBox.Contains ⟨lineCrossing.point.x, lineCrossing.point.y⟩ ∧
    quadrantSquareContaining grid.positive 1 lineCrossing.point ∈ grid.axisCells :=
  ⟨lineCrossing.inside, lineCrossing.cell_mem⟩

private def cornerBox : Box := ⟨0, 1, 0, 1, by decide, by decide⟩

private def corner : AxisLeaf cornerBox 2 grid :=
  AxisLeaf.ofMixed cornerBox 2 grid ⟨0, 0⟩ ⟨1, 1⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Both outside coordinates cross at once and the shared corner is retained. -/
example : corner.point = (⟨0, 0⟩ : Point Rational) := by
  rw [corner, AxisLeaf.ofMixed_point]
  decide

end SphereSectorGridAxisLeaf

namespace SphereSectorGridCommon

open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Integration.Box.Common

/-- The original depth-zero physical reading. -/
private def coarse := PhysicalGrid.Reading.build 0 0

/-- The original depth-one physical reading. -/
private def fine := PhysicalGrid.Reading.build 0 1

/-- The original depth-two physical reading. -/
private def finer := PhysicalGrid.Reading.build 0 2

/-- The first two original grids have four actual common child occurrences. -/
example : (coarse.grid.common fine.grid).length = 4 := by decide +kernel

/-- Child owners retain the physical horizontal and vertical original indices. -/
example : (coarse.grid.common fine.grid).map (fun entry =>
    ((Grid.leftIndex coarse.grid.positive entry).1.val,
      (Grid.leftIndex coarse.grid.positive entry).2.val,
      (Grid.rightIndex fine.grid.positive entry).1.val,
      (Grid.rightIndex fine.grid.positive entry).2.val)) =
    [(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1)] := by decide +kernel

/-- A second depth pair keeps sixteen actual children. -/
example : (fine.grid.common finer.grid).length = 16 := by decide +kernel

/-- The selected right parent reads its own original circle cache. -/
example (entry : Entry fine.grid.productPartition finer.grid.productPartition) :
    Grid.rightIndex finer.grid.positive entry ∈ finer.grid.circleCells ↔
      Grid.Crossing (Grid.rightIndex finer.grid.positive entry) :=
  finer.grid.mem_circleCells _

/-- The ordered square-to-product identity applies at an independently built reading. -/
example : (fine.grid.cells.map (fun index =>
    (Grid.coordinateInterval index.1, Grid.coordinateInterval index.2))) =
      fine.grid.productPartition.horizontal.intervals.flatMap (fun first =>
        fine.grid.productPartition.vertical.intervals.map (fun second => (first, second))) := by
  rw [fine.grid.cells_eq]
  exact Grid.squares_intervals fine.grid.positive

end SphereSectorGridCommon

namespace SphereSectorGridNeighborhood

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic

/-- A circle point in any closed rotated square selects that actual square. -/
example {n : Nat} (positive : 0 < n) (quarter : Quadrant) (index : Sector.Grid.Index n)
    (point : Point Rational) (inside : Sector.Grid.QuadrantContains quarter index point)
    (circle : point.x * point.x + point.y * point.y = 1) :
    index ∈ Sector.Grid.crossings n :=
  (Sector.Grid.mem_crossings index).mpr
    (Sector.Grid.quadrant_crossing_of_circle positive quarter index point inside circle)

/-- A retained crossing covers every original index at coordinate distance at most three. -/
example {n : Nat} (positive : 0 < n) (center target : Sector.Grid.Index n)
    (crossing : center ∈ Sector.Grid.crossings n) (near : Sector.Grid.Near center target) :
    target ∈ Sector.Grid.neighborhood positive :=
  Sector.Grid.mem_neighborhood positive center target crossing near

/-- The area payment includes repeated occurrences and edge clamping. -/
example {n : Nat} (positive : 0 < n) :
    Sector.Grid.neighborhoodArea positive ≤ (196 : Rational) / (n : Rational) :=
  Sector.Grid.neighborhoodArea_le positive

/-- The single square occurs in all 49 clamped positions. -/
example : (Sector.Grid.neighborhood (n := 1) (by decide)).length = 49 := by decide

/-- A rational circle point on two grid lines is contained in all four adjacent squares. -/
example :
    Sector.Grid.Contains ((2, 3) : Sector.Grid.Index 5) (⟨3 / 5, 4 / 5⟩ : Point Rational) ∧
    Sector.Grid.Contains ((2, 4) : Sector.Grid.Index 5) (⟨3 / 5, 4 / 5⟩ : Point Rational) ∧
    Sector.Grid.Contains ((3, 3) : Sector.Grid.Index 5) (⟨3 / 5, 4 / 5⟩ : Point Rational) ∧
    Sector.Grid.Contains ((3, 4) : Sector.Grid.Index 5) (⟨3 / 5, 4 / 5⟩ : Point Rational) := by decide

end SphereSectorGridNeighborhood

namespace SphereSectorGridPayment

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)

/-- Two different offsets clamp to the same original unit-grid index. -/
def occurrences : List (Grid.Index 1) :=
  [ (Grid.shifted (by decide) 0 0, Grid.shifted (by decide) 0 0),
    (Grid.shifted (by decide) 0 6, Grid.shifted (by decide) 0 6) ]

/-- The clamped entries are duplicates of the original square index. -/
example : occurrences = [((0, 0) : Grid.Index 1), (0, 0)] := by decide

/-- The original selected grid contains one entry despite the two occurrences. -/
example : ((Grid.squares 1).filter (fun _ => true)).length = 1 ∧ occurrences.length = 2 := by decide

/-- Both duplicate occurrences pay for the selected original nonnegative value. -/
example : 0 ≤ coordinateSum (((Grid.squares 1).filter (fun _ => true)).map (fun _ => (3 : Rational))) * Grid.area 1 ∧
    coordinateSum (((Grid.squares 1).filter (fun _ => true)).map (fun _ => (3 : Rational))) * Grid.area 1 ≤
      (occurrences.length : Rational) * 3 * Grid.area 1 := by
  apply Grid.filtered_sum_payment (by decide) (fun _ => true) occurrences (fun _ => 3) 3 (by decide)
  · intro index _
    have eq : index = ((0, 0) : Grid.Index 1) := by
      cases index with
      | mk i j =>
          apply Prod.ext <;> apply Fin.ext <;> exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact Fin.isLt _))
    rw [eq]
    decide
  · intro _ _
    exact ⟨by decide, le_rfl⟩

end SphereSectorGridPayment

namespace SphereSectorGridRadialNeighborhood

open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

/-- Any retained crossing supplies its same-row neighbors. -/
example {n : Nat} (grid : BoundaryGrid n) (radius : Nat) (center target : Index n)
    (crossing : center ∈ grid.circleCells) (row : target.2 = center.2)
    (low : target.1.val ≤ center.1.val + radius) (high : center.1.val ≤ target.1.val + radius) :
    target ∈ radialNeighborhood grid radius :=
  mem_radialNeighborhood_horizontal grid radius center target crossing row low high

/-- Any retained crossing supplies its same-column neighbors. -/
example {n : Nat} (grid : BoundaryGrid n) (radius : Nat) (center target : Index n)
    (crossing : center ∈ grid.circleCells) (column : target.1 = center.1)
    (low : target.2.val ≤ center.2.val + radius) (high : center.2.val ≤ target.2.val + radius) :
    target ∈ radialNeighborhood grid radius :=
  mem_radialNeighborhood_vertical grid radius center target crossing column low high

/-- An arbitrary positive grid and radius satisfy the occurrence bound. -/
example {n : Nat} (grid : BoundaryGrid n) (radius : Nat) :
    (radialNeighborhood grid radius).length ≤ 8 * n * (2 * radius + 1) :=
  radialNeighborhood_length_le grid radius

/-- The unit grid retains both axis occurrences even at radius zero. -/
example : radialNeighborhood (BoundaryGrid.build 1 (by decide)) 0 =
    [((0, 0) : Index 1), (0, 0)] := by decide

/-- Clamping at the only grid cell keeps all duplicate offsets. -/
example : (radialNeighborhood (BoundaryGrid.build 1 (by decide)) 2).length = 10 := by decide

/-- At either edge, an offset outside the grid clamps to the boundary. -/
example : radialShift (n := 3) (by decide) 2 0 0 = 0 ∧
    radialShift (n := 3) (by decide) 2 2 4 = 2 := by decide

/-- Both ends of a row occur when a crossing lies within their radius. -/
example : ((0, 1) : Index 3) ∈ radialNeighborhood (BoundaryGrid.build 3 (by decide)) 2 ∧
    ((2, 1) : Index 3) ∈ radialNeighborhood (BoundaryGrid.build 3 (by decide)) 2 := by decide

end SphereSectorGridRadialNeighborhood

namespace SphereSectorGridRefinement

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid

/-- All four binary positions select the actual four children of the unit square. -/
example : child ((0, 0) : Index 1) 0 0 = ((0, 0) : Index 2) ∧
    child ((0, 0) : Index 1) 0 1 = ((0, 1) : Index 2) ∧
    child ((0, 0) : Index 1) 1 0 = ((1, 0) : Index 2) ∧
    child ((0, 0) : Index 1) 1 1 = ((1, 1) : Index 2) := by decide

/-- The central boundary point belongs to all four actual closed child squares. -/
example : Contains (child ((0, 0) : Index 1) 0 0) (⟨1 / 2, 1 / 2⟩ : Point Rational) ∧
    Contains (child ((0, 0) : Index 1) 0 1) (⟨1 / 2, 1 / 2⟩ : Point Rational) ∧
    Contains (child ((0, 0) : Index 1) 1 0) (⟨1 / 2, 1 / 2⟩ : Point Rational) ∧
    Contains (child ((0, 0) : Index 1) 1 1) (⟨1 / 2, 1 / 2⟩ : Point Rational) := by decide

/-- Every actual child square recovers the original parent and positions. -/
example (index : Index 4) :
    child (parent (n := 2) index) (positions (n := 2) index).1 (positions (n := 2) index).2 = index :=
  child_parent (n := 2) index

/-- Closed-child membership transports to the same original parent. -/
example {n : Nat} (index : Index n) (horizontal vertical : Fin 2) (point : Point Rational)
    (inside : Contains (child index horizontal vertical) point) : Contains index point :=
  child_contains index horizontal vertical point inside

/-- The actual two-by-two sum groups under the original unit-square enumeration. -/
example (read : Index 2 → Rational) :
    coordinateSum ((squares 2).map read) =
      coordinateSum ((squares 1).map (fun index =>
        sumFin (fun horizontal : Fin 2 =>
          sumFin (fun vertical : Fin 2 =>
            read (child index horizontal vertical))))) :=
  squares_sum_grouped (n := 1) read

/-- Empty original grids satisfy the same regrouping without a positive-size assumption. -/
example (read : Index 0 → Rational) :
    coordinateSum ((squares 0).map read) =
      coordinateSum ((squares 0).map (fun index =>
        sumFin (fun horizontal : Fin 2 =>
          sumFin (fun vertical : Fin 2 =>
            read (child index horizontal vertical))))) :=
  squares_sum_grouped (n := 0) read

end SphereSectorGridRefinement

namespace SphereSectorLocatedSide

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- An original triangle containing the whole unit box. -/
private def enclosing : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩⟩

/-- Each original box corner has explicit weights in the triangle. -/
private theorem enclosingCorners : ∀ i : Fin 4, FaceContains enclosing (point (Corners.sideStart Box.unit i)) := by
  intro i
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2 / 3, 1 / 3, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 3, 1 / 3, 1 / 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2 / 3, 0, 1 / 3, by decide, by decide, by decide, by decide, by decide⟩

/-- Each actual box side locates a selected original side of a nonzero leaf. -/
example (boundary : Fin 4) :
    let sequence := boxLineSequence Box.unit enclosing
    let result := sequence.locate_cornerSide Box.unit ⟨by decide, by decide⟩
      .original enclosingCorners boundary (1 / 10) (by decide)
    let location := result.2.val
    coordinateTriangleArea location.parent.first location.parent.second location.parent.third ≠ 0 ∧
    ∃ slot : Fin 3,
      let selected := indexedSideAt location.faceIndex slot
      selectedSide (filteredIncidence Box.unit enclosing).selected.val selected = true ∧
      LiesOnTriangle.StrictSide (point (cornerSidePoint Box.unit boundary sequence.leaves))
        (point (coordinateSide location.parent slot).1) (point (coordinateSide location.parent slot).2)
        (point (Corners.sideStart Box.unit boundary)) (point (Corners.sideFinish Box.unit boundary)) :=
  (filteredIncidence Box.unit enclosing).locatedSide ⟨by decide, by decide⟩
    enclosingCorners boundary (1 / 10) (by decide)

/-- The actual located leaf retains an executable supported slot and strict scalar cut. -/
example (boundary : Fin 4) :
    let sequence := boxLineSequence Box.unit enclosing
    let result := sequence.locate_cornerSide Box.unit ⟨by decide, by decide⟩
      .original enclosingCorners boundary (1 / 10) (by decide)
    let location := result.2.val
    let q := cornerSidePoint Box.unit boundary sequence.leaves
    let slot := scalarSideSlot Box.unit boundary q location.parent
    coordinateTriangleArea location.parent.first location.parent.second location.parent.third ≠ 0 ∧
      selectedSide (filteredIncidence Box.unit enclosing).selected.val
        (indexedSideAt location.faceIndex slot) = true ∧
      ScalarSide Box.unit boundary q location.parent slot :=
  (filteredIncidence Box.unit enclosing).locatedScalarSide ⟨by decide, by decide⟩
    enclosingCorners boundary (1 / 10) (by decide)

end SphereSectorLocatedSide

namespace SphereSectorPhysicalGridCoherence

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Approximation.Rational.Geometric

/-- Any original reading retains the uniform signed density bound. -/
example {quarter depth} (reading : PhysicalGrid.Reading quarter depth) :
    -4 ≤ reading.value ∧ reading.value ≤ 0 := reading.value_range

/-- Original samples in each quadrant use the same original depth and signed value. -/
example (quarter : Quadrant) (depth : Nat) :
    (PhysicalGrid.approximation quarter).sample depth =
      ⟨(PhysicalGrid.Reading.build quarter depth).value, 0⟩ :=
  PhysicalGrid.approximation_sample quarter depth

/-- A fourth-quadrant original sample has the all-later squared allowance. -/
example {earlier later : Nat} (ordered : earlier ≤ later) :
    Norm.Basic.normSq (PhysicalGrid.gaussianSample 3 later - PhysicalGrid.gaussianSample 3 earlier) ≤
      quarterRadius (4 * PhysicalGrid.adjacentScale) earlier := PhysicalGrid.approximation_later 3 ordered

/-- An actual positive request retains a second-quadrant reading and pays every later sample. -/
example (request : Rational) (positive : 0 < request) (later : Nat)
    (ordered : (PhysicalGrid.CoherentObservation.build 1 request positive).selection.stage ≤ later) :
    Norm.Basic.normSq (PhysicalGrid.gaussianSample 1 later -
      ⟨(PhysicalGrid.CoherentObservation.build 1 request positive).reading.value, 0⟩) < request :=
  (PhysicalGrid.CoherentObservation.build 1 request positive).later_within_request ordered

/-- Both original boundary caches remain available on the same requested reading. -/
example (request : Rational) (positive : 0 < request) :
    let observation := PhysicalGrid.CoherentObservation.build 2 request positive
    observation.reading.grid.circleArea ≤ (4 : Rational) / ((2 ^ observation.selection.stage : Nat) : Rational) ∧
      observation.reading.grid.axisArea ≤ (2 : Rational) / ((2 ^ observation.selection.stage : Nat) : Rational) :=
  (PhysicalGrid.CoherentObservation.build 2 request positive).reading.boundary_payments

/-- A coarse positive squared-error request that selects the first original grid. -/
private def coarseRequest : Rational := Fraction.Cast.fromInt 20000000

/-- The coarse request is positive. -/
private theorem coarseRequest_positive : 0 < coarseRequest := by
  decide

/-- A requested observation using the third original quadrant. -/
private def coarseObservation : PhysicalGrid.CoherentObservation 2 coarseRequest :=
  PhysicalGrid.CoherentObservation.build 2 coarseRequest coarseRequest_positive

/-- info: (0, 1, 1, 1) -/
#guard_msgs in
#eval (coarseObservation.selection.stage, coarseObservation.reading.cells.length,
  coarseObservation.reading.grid.circleCells.length, coarseObservation.reading.grid.axisCells.length)

/-- info: (true, true, true, true) -/
#guard_msgs in
#eval ((PhysicalGrid.gaussianSample 0 1).re == (-613 / 225 : Rational),
  (PhysicalGrid.gaussianSample 1 1).re == (-613 / 225 : Rational),
  (PhysicalGrid.gaussianSample 2 1).re == (-613 / 225 : Rational),
  (PhysicalGrid.gaussianSample 3 1).re == (-613 / 225 : Rational))

/-- info: (true, true) -/
#guard_msgs in
#eval (coarseObservation.reading.value == (-4 : Rational),
  (PhysicalGrid.gaussianSample 2 coarseObservation.selection.stage).re == coarseObservation.reading.value)

end SphereSectorPhysicalGridCoherence

namespace SphereSectorPhysicalGridTagged

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- Original corners give one admissible tag choice at every depth. -/
private def corners (quarter : Quadrant) (depth : Nat) : PhysicalGrid.Tagged quarter depth :=
  ⟨PhysicalGrid.Reading.build quarter depth, PhysicalGrid.corner,
    PhysicalGrid.corner_contains (Nat.pow_pos (by decide))⟩

/-- Upper horizontal and lower vertical endpoints are another closed-square tag choice. -/
private def edgeTags (quarter : Quadrant) (depth : Nat) : PhysicalGrid.Tagged quarter depth :=
  ⟨PhysicalGrid.Reading.build quarter depth,
    fun index => ⟨Grid.upper index.1, Grid.lower index.2⟩,
    fun index => ⟨(PhysicalGrid.corner_contains (Nat.pow_pos (by decide)) index).2.1, le_rfl,
      le_rfl, (PhysicalGrid.corner_contains (Nat.pow_pos (by decide)) index).2.2.2⟩⟩

/-- Upper endpoints in both directions give a third independent tag choice. -/
private def upperTags (quarter : Quadrant) (depth : Nat) : PhysicalGrid.Tagged quarter depth :=
  ⟨PhysicalGrid.Reading.build quarter depth,
    fun index => ⟨Grid.upper index.1, Grid.upper index.2⟩,
    fun index => ⟨(PhysicalGrid.corner_contains (Nat.pow_pos (by decide)) index).2.1, le_rfl,
      (PhysicalGrid.corner_contains (Nat.pow_pos (by decide)) index).2.2.2, le_rfl⟩⟩

/-- Actual circle and axis boundary tags remain included in the rotated sector. -/
example : Contains 0 ((edgeTags 0 0).point (0, 0)) ∧
    Contains 2 ((edgeTags 2 0).point (0, 0)) := by decide

/-- The upper corner is actually outside the disk in a different quadrant. -/
example : ¬ Contains 3 ((upperTags 3 0).point (0, 0)) := by decide

/-- Independently chosen tags use the same original reading and its circle payment. -/
example {quarter depth} (tagged : PhysicalGrid.Tagged quarter depth) :
    -(2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea) ≤
        tagged.reading.value - tagged.value ∧
      tagged.reading.value - tagged.value ≤
        2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea :=
  tagged.value_area_bound

/-- Every later tag choice is compared to the original earlier reading. -/
example {depth later} (reading : PhysicalGrid.Reading 1 depth) (tagged : PhysicalGrid.Tagged 1 later)
    (ordered : depth ≤ later) :
    -(2016 / ((2 ^ later : Nat) : Rational) + 4032 / ((2 ^ depth : Nat) : Rational)) ≤
        reading.value - tagged.value ∧
      reading.value - tagged.value ≤
        2016 / ((2 ^ later : Nat) : Rational) + 4032 / ((2 ^ depth : Nat) : Rational) :=
  PhysicalGrid.Tagged.later_bound reading tagged ordered

/-- The positive-request construction pays arbitrary independently chosen later tags. -/
example (request : Rational) (positive : 0 < request) {later : Nat}
    (tagged : PhysicalGrid.Tagged 3 later)
    (ordered : (PhysicalGrid.taggedObservation 3 request positive).depth ≤ later) :
    -request ≤ (PhysicalGrid.taggedObservation 3 request positive).first.value - tagged.value ∧
      (PhysicalGrid.taggedObservation 3 request positive).first.value - tagged.value ≤ request :=
  PhysicalGrid.taggedObservation_later positive tagged ordered

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval ((corners 0 0).value == (-4 : Rational), (edgeTags 0 0).value == (-1 : Rational),
  (upperTags 0 0).value == (0 : Rational), (corners 2 0).value == (-4 : Rational),
  (edgeTags 2 0).value == (-1 : Rational), (upperTags 3 0).value == (0 : Rational))

end SphereSectorPhysicalGridTagged

namespace SphereSectorSidePartition

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

private abbrev triangle : CoordinateTriangle := ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩

/-- Every original position has a unique side bank. -/
example (index : Fin (filteredIncidence Box.unit triangle).exposedSides.length) :
    ∃ boundary : Fin 4, index ∈ (filteredIncidence Box.unit triangle).sidePositions boundary ∧
      ∀ other : Fin 4, index ∈ (filteredIncidence Box.unit triangle).sidePositions other → other = boundary :=
  (filteredIncidence Box.unit triangle).sidePositions_unique index

/-- Every retained position has both original endpoints on its bank's side. -/
example (boundary : Fin 4) (index : Fin (filteredIncidence Box.unit triangle).exposedSides.length)
    (member : index ∈ (filteredIncidence Box.unit triangle).sidePositions boundary) :
    sideDistance Box.unit boundary
      (sourceCoordinates (boxLineSequence Box.unit triangle).leaves
        ((filteredIncidence Box.unit triangle).exposedAt index).val).1 = 0 ∧
    sideDistance Box.unit boundary
      (sourceCoordinates (boxLineSequence Box.unit triangle).leaves
        ((filteredIncidence Box.unit triangle).exposedAt index).val).2 = 0 :=
  (filteredIncidence Box.unit triangle).sidePositions_support ⟨by decide, by decide⟩ boundary index member

/-- The support predicate accepts the actual endpoint equalities in an ordinary import. -/
example (side : IndexedSide (boxLineSequence Box.unit triangle).leaves) (boundary : Fin 4)
    (first : sideDistance Box.unit boundary
      (sourceCoordinates (boxLineSequence Box.unit triangle).leaves side.val).1 = 0)
    (second : sideDistance Box.unit boundary
      (sourceCoordinates (boxLineSequence Box.unit triangle).leaves side.val).2 = 0) :
    sideSupport side boundary := ⟨first, second⟩

/-- A corner tie selects side zero even if another side also supports the occurrence. -/
example (side : IndexedSide (boxLineSequence Box.unit triangle).leaves)
    (bottom : sideSupport side 0) (_right : sideSupport side 1) : supportingSide side = 0 := by
  apply supportingSide_first side 0 bottom
  intro candidate earlier
  exact (Nat.not_lt_zero candidate.val earlier).elim

/-- The original bank is exactly the ordered readback of all its positions. -/
example :
    (List.ofFn fun index : Fin (filteredIncidence Box.unit triangle).exposedSides.length =>
      (filteredIncidence Box.unit triangle).exposedAt index) =
        (filteredIncidence Box.unit triangle).exposedSides :=
  (filteredIncidence Box.unit triangle).exposedAt_readback

end SphereSectorSidePartition

namespace SphereSectorTaggedMeshReading

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Each leaf retains its own original box and anchor. -/
def leaf (box : Box) : Mesh box := .leaf ⟨box.anchor, box.contains_anchor⟩

/-- Two different horizontal cuts follow a non-dyadic vertical cut. -/
def nested : Mesh Box.unit :=
  .vertical (1 / 3) (by constructor <;> decide)
    (.horizontal (2 / 5) (by constructor <;> decide) (leaf _) (leaf _))
    (.horizontal (2 / 3) (by constructor <;> decide) (leaf _) (leaf _))

/-- The actual sixteen original overlap occurrences recover every tagged grid value. -/
example (quarter : Quadrant) (tagged : Tagged quarter 1) :
    ((indices (nested.observe (signedReading quarter)) tagged.reading.grid.productPartition).map
      (meshGridWeighted tagged (nested.observe (signedReading quarter)))).sum = tagged.value :=
  meshGridWeighted_sum tagged _

/-- A concrete source makes the indexed overlap computations directly executable. -/
def source (point : Canonical) : Rational := point.re + point.im

/-- Four leaves and four original target squares remain in occurrence order. -/
example : (indices (nested.observe source) (Grid.productPartition 2)).length = 16 := by decide

/-- The first non-grid overlap keeps its two original target coordinates. -/
def firstIndex : Index (nested.observe source) (Grid.productPartition 2) :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)

example : content firstIndex = 2 / 15 := by decide

/-- An endpoint cut keeps its collapsed original leaf. -/
def collapsed : Mesh Box.unit :=
  .vertical 0 (by constructor <;> decide) (leaf _) (leaf _)

/-- The collapsed leaf retains its first target occurrence. -/
def collapsedIndex : Index (collapsed.observe source) (Grid.productPartition 2) :=
  (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)

example : content collapsedIndex = 0 := by decide

/-- A cut on a grid edge retains both neighboring occurrence boxes. -/
def edgeMesh : Mesh Box.unit :=
  .vertical (1 / 2) (by constructor <;> decide) (leaf _) (leaf _)

/-- The first leaf and second target column meet at their common edge. -/
def edgeIndex : Index (edgeMesh.observe source) (Grid.productPartition 2) :=
  (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)

example : content edgeIndex = 0 := by decide

/-- Two original closed boxes that meet only at an edge have zero content. -/
example {mesh : Mesh Box.unit} {quarter : Quadrant} (observation : mesh.Observation (signedReading quarter))
    {depth : Nat} (tagged : Tagged quarter depth)
    (index : Index observation tagged.reading.grid.productPartition)
    (separated : (targetBox index).InteriorSeparated (sample index).box) : content index = 0 :=
  content_zero_of_separated index separated

end SphereSectorTaggedMeshReading

namespace SphereSectorUniformSampleIndex

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational

/-- A nonconstant source distinguishes samples at different grid anchors. -/
def source (point : Canonical) : Rational := point.re + 2 * point.im

/-- The depth-zero indexed selector is the original single observed sample. -/
example : Mesh.gridSample Box.unit 0 ⟨0, by decide⟩ ⟨0, by decide⟩ source ∈
    ((Mesh.uniform Box.unit 0).observe source).samples :=
  Mesh.gridSample_mem Box.unit 0 _ _ source

/-- The lower and upper boundary cells retain their supplied depth-two endpoints. -/
example :
    let first := Mesh.gridSample Box.unit 2 ⟨0, by decide⟩ ⟨0, by decide⟩ source
    let last := Mesh.gridSample Box.unit 2 ⟨3, by decide⟩ ⟨3, by decide⟩ source
    first.box.xLower = Grid.Unit.node 4 ⟨0, by decide⟩ ∧
      last.box.xUpper = Grid.Unit.node 4 ⟨4, by decide⟩ ∧
      first.box.yLower = Grid.Unit.node 4 ⟨0, by decide⟩ ∧
      last.box.yUpper = Grid.Unit.node 4 ⟨4, by decide⟩ := by
  have first := Mesh.gridSample_unit_grid 2 ⟨0, by decide⟩ ⟨0, by decide⟩ source
  have last := Mesh.gridSample_unit_grid 2 ⟨3, by decide⟩ ⟨3, by decide⟩ source
  exact ⟨first.1, last.2.1, first.2.2.1, last.2.2.2⟩

/-- Different original anchors yield unequal cached source readings. -/
example : (Mesh.gridSample Box.unit 1 ⟨0, by decide⟩ ⟨0, by decide⟩ source).value ≠
    (Mesh.gridSample Box.unit 1 ⟨1, by decide⟩ ⟨1, by decide⟩ source).value := by
  decide +kernel

/-- Each original depth-two occurrence has one pair selecting that exact sample. -/
example (sample : Mesh.Sample source)
    (member : sample ∈ ((Mesh.uniform Box.unit 2).observe source).samples) :
    ∃ i j : Fin 4, Mesh.gridSample Box.unit 2 i j source = sample ∧
      ∀ k l : Fin 4, Mesh.gridSample Box.unit 2 k l source = sample → k = i ∧ l = j :=
  Mesh.samples_unit_indices 2 source sample member

/-- The nontrivial row-major table preserves all original occurrences. -/
example : List.Perm (Mesh.gridSamples 2 source) ((Mesh.uniform Box.unit 2).observe source).samples :=
  Mesh.gridSamples_perm 2 source

/-- The reordered cached contributions recover the actual original observation total. -/
example : ((Mesh.gridSamples 2 source).map Mesh.Sample.weighted).sum =
    ((Mesh.uniform Box.unit 2).observe source).total := by
  exact (Mesh.gridSamples_weighted_sum 2 source).trans
    ((Mesh.Observation.total_reading ((Mesh.uniform Box.unit 2).observe source)).symm)

end SphereSectorUniformSampleIndex

namespace SphereSectorUnitBounds

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic

/-- Arbitrary original sector evidence gives bounds on both original inverse-rotated coordinates. -/
example (index : Quadrant) (point : Point Rational) (inside : Sector.Contains index point) :
    0 ≤ (Quadrant.unrotate index point).x ∧ (Quadrant.unrotate index point).x ≤ 1 ∧
      0 ≤ (Quadrant.unrotate index point).y ∧ (Quadrant.unrotate index point).y ≤ 1 :=
  Sector.unrotate_unit_bounds index point inside

/-- The common origin is included for an arbitrary original quadrant. -/
example (index : Quadrant) :
    0 ≤ (Quadrant.unrotate index (⟨0, 0⟩ : Point Rational)).x ∧
      (Quadrant.unrotate index (⟨0, 0⟩ : Point Rational)).x ≤ 1 ∧
      0 ≤ (Quadrant.unrotate index (⟨0, 0⟩ : Point Rational)).y ∧
      (Quadrant.unrotate index (⟨0, 0⟩ : Point Rational)).y ≤ 1 :=
  Sector.unrotate_unit_bounds index _ (Sector.contains_origin index)

/-- Each original unit axis is covered in both adjacent closed quadrants. -/
example : Sector.Contains 0 (⟨1, 0⟩ : Point Rational) ∧ Sector.Contains 3 ⟨1, 0⟩ ∧
    Sector.Contains 0 ⟨0, 1⟩ ∧ Sector.Contains 1 ⟨0, 1⟩ ∧
    Sector.Contains 1 ⟨-1, 0⟩ ∧ Sector.Contains 2 ⟨-1, 0⟩ ∧
    Sector.Contains 2 ⟨0, -1⟩ ∧ Sector.Contains 3 ⟨0, -1⟩ := by decide

/-- Both adjacent sectors give the bound for the same original nonzero axis point. -/
example : (Quadrant.unrotate 0 (⟨1, 0⟩ : Point Rational)).x ≤ 1 ∧
    (Quadrant.unrotate 3 (⟨1, 0⟩ : Point Rational)).y ≤ 1 := by
  exact ⟨(Sector.unrotate_unit_bounds 0 _ (by decide)).2.1,
    (Sector.unrotate_unit_bounds 3 _ (by decide)).2.2.2⟩

end SphereSectorUnitBounds

end TestPurelib.Geometry.ClippedTriangle.PlanarClients
