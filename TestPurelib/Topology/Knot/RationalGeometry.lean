module

import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Spatial.BraidClosure
import Purelib.Topology.Knot.Spatial.Polygon
import Purelib.Topology.Knot.Spatial.RationalGeometry

/-!
# Regressions for rational 3D geometry, `SO(3, ℚ)` Cayley rotations, and segment–triangle tests

Exercises Wildberger's rational 3D primitives (quadrance, Lagrange identity, 3D spread,
`orient3`), Cayley `SO(3, ℚ)` rotation invariance of spatial link embeddedness and spreads
on the spatial trefoil and Hopf link closures, and exact `orient3`-based segment–triangle
piercing and disjointness certificates.
-/

namespace TestPurelib.Topology.Knot.RationalGeometry

open Purelib.Data.Rat.Fraction
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Spatial.BraidClosure
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Spatial.RationalGeometry

private def trefoilClosure : Closure :=
  ⟨2, [⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩]⟩

private def hopfClosure : Closure :=
  ⟨2, [⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩]⟩

/-! ## Rational quadrance, cross product, Lagrange identity, and 3D spread -/

private theorem rational_primitives_checks :
    let u := Point3.ofInt 1 2 3
    let v := Point3.ofInt 4 (-1) 2
    quadrance u = (14 : Rational) ∧
    quadrance v = (21 : Rational) ∧
    Point3.dot u v = (8 : Rational) ∧
    quadrance (cross u v) = (230 : Rational) ∧
    quadrance u * quadrance v = Point3.dot u v * Point3.dot u v + quadrance (cross u v) ∧
    spread3 u v = (115 : Rational) / (147 : Rational) := by
  decide +kernel

/-! ## Cayley `SO(3, ℚ)` rotation invariance -/

private def sampleRot : Purelib.Geometry.Rotations.Basic.Rotation Rational :=
  cayleyRotation (Point3.ofInt 1 2 (-1))

private theorem cayley_rotation_invariants :
    let a := Point3.ofInt 1 0 2
    let b := Point3.ofInt (-1) 3 1
    let c := Point3.ofInt 2 1 (-2)
    let d := Point3.ofInt 0 (-2) 4
    pointQuadrance (applyRotation sampleRot a) (applyRotation sampleRot b) = pointQuadrance a b ∧
    orient3 (applyRotation sampleRot a) (applyRotation sampleRot b)
      (applyRotation sampleRot c) (applyRotation sampleRot d) = orient3 a b c d ∧
    spread3 (applyRotation sampleRot (Point3.sub b a)) (applyRotation sampleRot (Point3.sub c a)) =
      spread3 (Point3.sub b a) (Point3.sub c a) :=
  ⟨applyRotation_pointQuadrance sampleRot _ _,
   applyRotation_orient3 sampleRot _ _ _ _,
   applyRotation_spread3 sampleRot _ _⟩

private theorem rotated_spatial_trefoil_embedded :
    SpatialLink.Embedded (applyRotationLink sampleRot (spatialClosure trefoilClosure)) :=
  ⟨applyRotation_embedded sampleRot (spatialClosureCertificate trefoilClosure)⟩

private theorem rotated_spatial_hopf_embedded :
    SpatialLink.Embedded (applyRotationLink sampleRot (spatialClosure hopfClosure)) :=
  ⟨applyRotation_embedded sampleRot (spatialClosureCertificate hopfClosure)⟩

/-! ## Exact segment–triangle piercing and disjointness certificates -/

private def unitTri : Triangle3 :=
  ⟨Point3.ofInt 0 0 0, Point3.ofInt 3 0 0, Point3.ofInt 0 3 0⟩

private def piercingSegPos : Segment3 :=
  ⟨Point3.ofInt 1 1 (-2), Point3.ofInt 1 1 2⟩

private def piercingSegNeg : Segment3 :=
  ⟨Point3.ofInt 1 1 2, Point3.ofInt 1 1 (-2)⟩

private def sameSideSeg : Segment3 :=
  ⟨Point3.ofInt 1 1 1, Point3.ofInt 2 2 3⟩

private def exteriorCrossingSeg : Segment3 :=
  ⟨Point3.ofInt 2 2 (-1), Point3.ofInt 2 2 1⟩

private theorem segment_triangle_pierce_checks :
    segmentTrianglePierceSign piercingSegPos unitTri = 1 ∧
    segmentTrianglePierceSign piercingSegNeg unitTri = -1 ∧
    segmentTrianglePierceSign sameSideSeg unitTri = 0 ∧
    segmentTrianglePierceSign exteriorCrossingSeg unitTri = 0 ∧
    segmentTrianglePierceSign (applyRotationSegment sampleRot piercingSegPos)
      (unitTri.applyRotation sampleRot) = 1 := by
  decide +kernel

private theorem segment_triangle_pierce_witness :
    ∃ t : Rational, 0 < t ∧ t < 1 ∧ unitTri.ContainsPoint (piercingSegPos.atParam t) :=
  segmentTrianglePierceSign_sound (by decide)

private theorem segment_triangle_disjoint_checks :
    segmentTriangleDisjointByOrient sameSideSeg unitTri = true ∧
    segmentTriangleDisjointByOrient exteriorCrossingSeg unitTri = true ∧
    segmentTriangleDisjointByOrient (applyRotationSegment sampleRot exteriorCrossingSeg)
      (unitTri.applyRotation sampleRot) = true := by
  decide +kernel

private theorem exterior_seg_disjoint_from_tri {t : Rational} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ¬ unitTri.ContainsPoint (exteriorCrossingSeg.atParam t) :=
  (SegmentTriangleDisjoint.byOrient (by decide)).disjoint ht0 ht1

end TestPurelib.Topology.Knot.RationalGeometry
