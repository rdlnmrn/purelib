module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Clipped
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts.RectangleCover
public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.SeparatingEdges
public import Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary.OuterClearance
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Geometry.Triangles.SignedArea

/-! # Normalize the original clipped reading using checked projected atom geometry -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (cellArea)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Check the actual signed rational area of each original oriented projected face. -/
public def checkFanOrientation {faceCount : Nat} (faces : Fin faceCount → CoordinateTriangle) :
    FiniteCheck (fun face => 0 < coordinateTriangleArea (faces face).first (faces face).second (faces face).third) :=
  FiniteCheck.check _

/-- Finite cover, separation and outer-edge checks pay the actual clipped quarter on a target atom.

The supplied original seam occurrence bank is kept in the incidence
hypotheses. Coverage and separation use the actual checked rectangle cuts
and original ordered pairs. Only nonzero clipped weights need tags in
the common enclosing rectangle.
-/
public theorem abs_clippedQuarter_sub_verifiedBox_le {faceCount : Nat} (box tagEnclosure : Box) (proper : box.Proper)
    (faces : Fin faceCount → CoordinateTriangle) (tags : Fin faceCount → Point Rational)
    (anchor : Point Rational) (period : QuarterPeriod.Quadrature) (inside : tagEnclosure.Contains ⟨anchor.x, anchor.y⟩)
    (allInside : ∀ face, cellArea box (faces face) ≠ 0 → tagEnclosure.Contains ⟨(tags face).x, (tags face).y⟩)
    (bounded : ∀ p : Point Rational, tagEnclosure.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1)
    (coverage : RectangleCover.Scans faces box)
    (covered : ∀ half child, ((coverage half).placements.get child).Complete)
    (separation : SeparationScan faces)
    (separated : ∀ i j, ((separation.get i).get j).Complete)
    (positive : ∀ face : Fin faceCount, 0 < coordinateTriangleArea (faces face).first (faces face).second
      (faces face).third)
    (outer : List (IndexedSide (List.ofFn faces)))
    (seams : List (IndexedSeamPair (List.ofFn faces))) (loops : List (IndexedLoop (List.ofFn faces)))
    (outerDistinct : outer.Nodup) (pairedDistinct : (IndexedSeamPair.sideBank seams loops).Nodup)
    (seamSeparated : ∀ side ∈ outer, side ∉ IndexedSeamPair.sideBank seams loops)
    (exhaustive : ∀ side : IndexedSide (List.ofFn faces), side.CoveredBy outer seams loops)
    (outerClear : ∀ index : Fin outer.length, (outer.get index).endpointHull.Separated box) :
    Fraction.abs (clippedQuarter box faces tags period - boxContent box * projectiveQuarterArea period anchor) ≤
      clippedMass box faces * (56 * (tagEnclosure.widthX + tagEnclosure.widthY)) :=
  abs_clippedQuarter_sub_box_le_on box tagEnclosure proper faces tags anchor period inside allInside bounded
    (fun query strict => RectangleCover.locate coverage proper covered query strict.contains)
    positive (separation.separated separated) outer seams loops outerDistinct pairedDistinct seamSeparated exhaustive
    (OuterClearance.all_exclude outerClear)

end Purelib.Geometry.Surfaces.Implicit.GaussMap
