module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Quarter
public import Purelib.Topology.Mesh.CoordinateTriangulation
public import Purelib.Geometry.Triangles.BoxRefinement.Incidence
public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryBoundaryExclusion
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.PlanarTarget
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Rational.Box.Dimensions
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Rational quarter readings of actual clipped projective fans -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (cellArea)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original clipped signed area weighted by each source face's actual projective quarter reading. -/
@[expose] public def clippedQuarter {faceCount : Nat} (box : Box) (faces : Fin faceCount → CoordinateTriangle)
    (tags : Fin faceCount → Point Rational) (period : QuarterPeriod.Quadrature) : Rational :=
  sumFin (fun face => cellArea box (faces face) * projectiveQuarterArea period (tags face))

/-- The original signed clipped weights determine the magnitude used by a change of tag. -/
@[expose] public def clippedMass {faceCount : Nat} (box : Box)
    (faces : Fin faceCount → CoordinateTriangle) : Rational :=
  sumFin (fun face => Fraction.abs (cellArea box (faces face)))

/-- Compare the original clipped reading with the same signed weights at one common point in a tag enclosure.

The estimate uses the exact clipped signed weight at every original
occurrence and applies for arbitrary orientation. The same quarter grid is
used at the supplied source and reference tags. The independently enclosed
source tags may lie outside the clipping rectangle, and only nonzero clipped
weights require tag membership.
-/
public theorem abs_clippedQuarter_sub_retagged_le_on {faceCount : Nat} (box tagEnclosure : Box)
    (faces : Fin faceCount → CoordinateTriangle) (tags : Fin faceCount → Point Rational)
    (anchor : Point Rational) (period : QuarterPeriod.Quadrature)
    (inside : tagEnclosure.Contains ⟨anchor.x, anchor.y⟩)
    (allInside : ∀ face, cellArea box (faces face) ≠ 0 → tagEnclosure.Contains ⟨(tags face).x, (tags face).y⟩)
    (bounded : ∀ p : Point Rational, tagEnclosure.Contains ⟨p.x, p.y⟩ →
      Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1) :
    Fraction.abs (clippedQuarter box faces tags period -
      (sumFin fun face => cellArea box (faces face)) * projectiveQuarterArea period anchor) ≤
      clippedMass box faces * (56 * (tagEnclosure.widthX + tagEnclosure.widthY)) := by
  let weight (face : Fin faceCount) := cellArea box (faces face)
  let anchorValue := projectiveQuarterArea period anchor
  let variation := 56 * (tagEnclosure.widthX + tagEnclosure.widthY)
  let values (face : Fin faceCount) := projectiveQuarterArea period (tags face)
  have perFace (face : Fin faceCount) : Fraction.abs (weight face * values face - weight face * anchorValue) ≤
      Fraction.abs (weight face) * variation := by
    rw [show weight face * values face - weight face * anchorValue =
      weight face * (values face - anchorValue) by ring1, Bounds.Abs.abs_mul_direct]
    by_cases zero : weight face = 0
    · have absZero : Fraction.abs 0 = 0 := Bounds.Abs.abs_of_nonnegative (le_refl 0)
      rw [zero, absZero, Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct]
    · have source := allInside face zero
      have atSource := bounded (tags face) source
      have atAnchor := bounded anchor inside
      have paid := abs_projectiveQuarterArea_retag_le period tagEnclosure source inside
        atSource.1 atSource.2 atAnchor.1 atAnchor.2
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct paid (Arithmetic.abs_nonneg_direct _)
  change Fraction.abs (sumFin (fun face => weight face * values face) - sumFin weight * anchorValue) ≤
    sumFin (fun face => Fraction.abs (weight face)) * variation
  let actual (face : Fin faceCount) := weight face * values face
  let common (face : Fin faceCount) := weight face * anchorValue
  let allowance (face : Fin faceCount) := Fraction.abs (weight face) * variation
  have difference : sumFin actual - sumFin weight * anchorValue =
      sumFin (fun face => actual face - common face) :=
    (congrArg (fun value => sumFin actual - value) (sumFin_mul_right weight anchorValue).symm).trans
      (sumFin_sub actual common).symm
  exact (congrArg Fraction.abs difference).trans_le
    (((abs_sumFin_le _).trans (sumFin_le perFace)).trans_eq
      (show sumFin allowance = _ from sumFin_mul_right (fun face => Fraction.abs (weight face)) variation))

/-- Compare the original clipped reading with the same signed weights at one common point of the rectangle.

The estimate uses the exact clipped signed weight at every original
occurrence and applies for arbitrary orientation. The same quarter grid is
used at the supplied source and reference tags.
-/
public theorem abs_clippedQuarter_sub_retagged_le {faceCount : Nat} (box : Box)
    (faces : Fin faceCount → CoordinateTriangle) (tags : Fin faceCount → Point Rational)
    (anchor : Point Rational) (period : QuarterPeriod.Quadrature)
    (inside : box.Contains ⟨anchor.x, anchor.y⟩)
    (allInside : ∀ face, box.Contains ⟨(tags face).x, (tags face).y⟩)
    (bounded : ∀ p : Point Rational, box.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1) :
    Fraction.abs (clippedQuarter box faces tags period -
      (sumFin fun face => cellArea box (faces face)) * projectiveQuarterArea period anchor) ≤
      clippedMass box faces * (56 * (box.widthX + box.widthY)) :=
  abs_clippedQuarter_sub_retagged_le_on box box faces tags anchor period inside (fun face _ => allInside face) bounded

/-- Approximate the full rectangle weight of a positively oriented checked cover using an independent tag enclosure.

The unweighted mass of the rectangle follows from actual source incidence
and coverage. The quantitative error retains each clipped weight and the
variation of the same projective quarter over the common enclosure of its
reference tag and its nonzero source tags.
-/
public theorem abs_clippedQuarter_sub_box_le_on {faceCount : Nat} (box tagEnclosure : Box) (proper : box.Proper)
    (faces : Fin faceCount → CoordinateTriangle) (tags : Fin faceCount → Point Rational)
    (anchor : Point Rational) (period : QuarterPeriod.Quadrature)
    (inside : tagEnclosure.Contains ⟨anchor.x, anchor.y⟩)
    (allInside : ∀ face, cellArea box (faces face) ≠ 0 → tagEnclosure.Contains ⟨(tags face).x, (tags face).y⟩)
    (bounded : ∀ p : Point Rational, tagEnclosure.Contains ⟨p.x, p.y⟩ →
      Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1)
    (cover : ∀ p : Canonical, box.StrictContains p → {index : Fin faceCount // FaceContains (faces index) (point p)})
    (positive : ∀ face : Fin faceCount, 0 < coordinateTriangleArea (faces face).first (faces face).second
      (faces face).third)
    (separated : ∀ i j : Fin faceCount, ∀ inner : FaceInterior (faces i), FaceContains (faces j) inner.point → i = j)
    (outer : List (IndexedSide (List.ofFn faces)))
    (seams : List (IndexedSeamPair (List.ofFn faces))) (loops : List (IndexedLoop (List.ofFn faces)))
    (outerDistinct : outer.Nodup) (pairedDistinct : (IndexedSeamPair.sideBank seams loops).Nodup)
    (seamSeparated : ∀ side ∈ outer, side ∉ IndexedSeamPair.sideBank seams loops)
    (exhaustive : ∀ side : IndexedSide (List.ofFn faces), side.CoveredBy outer seams loops)
    (distant : ∀ edge ∈ outer, ∀ p : Canonical,
      DiagonalCrossing.SegmentPosition p (sourceCoordinates (List.ofFn faces) edge.val).1
        (sourceCoordinates (List.ofFn faces) edge.val).2 → ¬ box.Contains p) :
    Fraction.abs (clippedQuarter box faces tags period - boxContent box * projectiveQuarterArea period anchor) ≤
      clippedMass box faces * (56 * (tagEnclosure.widthX + tagEnclosure.widthY)) := by
  have equality := Triangles.ClippedTriangle.Fan.PlanarTarget.cellArea_sum box proper faces cover positive separated
    outer seams loops outerDistinct pairedDistinct seamSeparated exhaustive distant
  have paid := abs_clippedQuarter_sub_retagged_le_on box tagEnclosure faces tags anchor period inside allInside bounded
  rw [equality] at paid
  exact paid

/-- The same clipped signed reading on a positively oriented checked cover approximates its full rectangle weight.

The unweighted mass of the rectangle follows from actual source incidence
and coverage. The quantitative error retains each clipped weight and the
variation of the same projective quarter inside the original box.
-/
public theorem abs_clippedQuarter_sub_box_le {faceCount : Nat} (box : Box) (proper : box.Proper)
    (faces : Fin faceCount → CoordinateTriangle) (tags : Fin faceCount → Point Rational)
    (anchor : Point Rational) (period : QuarterPeriod.Quadrature)
    (inside : box.Contains ⟨anchor.x, anchor.y⟩)
    (allInside : ∀ face, box.Contains ⟨(tags face).x, (tags face).y⟩)
    (bounded : ∀ p : Point Rational, box.Contains ⟨p.x, p.y⟩ → Fraction.abs p.x ≤ 1 ∧ Fraction.abs p.y ≤ 1)
    (cover : ∀ p : Canonical, box.StrictContains p → {index : Fin faceCount // FaceContains (faces index) (point p)})
    (positive : ∀ face : Fin faceCount, 0 < coordinateTriangleArea (faces face).first (faces face).second
      (faces face).third)
    (separated : ∀ i j : Fin faceCount, ∀ inner : FaceInterior (faces i), FaceContains (faces j) inner.point → i = j)
    (outer : List (IndexedSide (List.ofFn faces)))
    (seams : List (IndexedSeamPair (List.ofFn faces))) (loops : List (IndexedLoop (List.ofFn faces)))
    (outerDistinct : outer.Nodup) (pairedDistinct : (IndexedSeamPair.sideBank seams loops).Nodup)
    (seamSeparated : ∀ side ∈ outer, side ∉ IndexedSeamPair.sideBank seams loops)
    (exhaustive : ∀ side : IndexedSide (List.ofFn faces), side.CoveredBy outer seams loops)
    (distant : ∀ edge ∈ outer, ∀ p : Canonical,
      DiagonalCrossing.SegmentPosition p (sourceCoordinates (List.ofFn faces) edge.val).1
        (sourceCoordinates (List.ofFn faces) edge.val).2 → ¬ box.Contains p) :
    Fraction.abs (clippedQuarter box faces tags period - boxContent box * projectiveQuarterArea period anchor) ≤
      clippedMass box faces * (56 * (box.widthX + box.widthY)) :=
  abs_clippedQuarter_sub_box_le_on box box proper faces tags anchor period inside (fun face _ => allInside face) bounded
    cover positive separated outer seams loops outerDistinct pairedDistinct seamSeparated exhaustive distant

end Purelib.Geometry.Surfaces.Implicit.GaussMap
