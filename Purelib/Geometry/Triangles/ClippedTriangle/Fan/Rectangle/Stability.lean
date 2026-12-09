module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle.Bounds
public import Purelib.Geometry.Triangles.Crossing.Chain
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged
import Purelib.Geometry.Triangles.BoxSeparation.ClosedStability
import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ContainedBoxArea
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.FaceCut
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! Exact signed clip weights on closed tagged boxes avoiding the three original edges. -/

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing.Chain (point reading)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

/-- A closed physical box avoids every original bounded side of a directed triangle.

At each point in the box the three exclusions retain the original cyclic
endpoint orders and include the closed unit interval on each edge.
-/
public abbrev EdgeClear (box : Box) (face : CoordinateTriangle) : Prop :=
  ∀ q : Canonical, box.Contains q →
    (¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      Affine.affineCombination (1 - t) (point face.first) t (point face.second) = point q) ∧
    (¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      Affine.affineCombination (1 - t) (point face.second) t (point face.third) = point q) ∧
    (¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      Affine.affineCombination (1 - t) (point face.third) t (point face.first) = point q)

/-- Membership in the original triangle is constant from the retained box tag.

The exact segment exit for different membership stays in the original closed
box and would give a point on one of the three original directed edges.
-/
public theorem tagged_membership_iff_of_edgeClear {box : Box} (tag : Tagged box) (face : CoordinateTriangle)
    (clear : EdgeClear box face) (q : Canonical) (inside : box.Contains q) :
    LiesOnTriangle (point q) (point face.first) (point face.second) (point face.third) ↔
      LiesOnTriangle (point tag.point) (point face.first) (point face.second) (point face.third) := by
  let a := point face.first
  let b := point face.second
  let c := point face.third
  have roundTrip (p : Point Rational) : point (BoxSeparation.boxPoint p) = p := by cases p; rfl
  have exteriorAB (t : Rational) (lower : 0 ≤ t) (upper : t ≤ 1) :
      ¬ box.Contains (BoxSeparation.boxPoint (Affine.affineCombination (1 - t) a t b)) := by
    intro present
    exact (clear _ present).1 ⟨t, lower, upper, (roundTrip _).symm⟩
  have exteriorBC (t : Rational) (lower : 0 ≤ t) (upper : t ≤ 1) :
      ¬ box.Contains (BoxSeparation.boxPoint (Affine.affineCombination (1 - t) b t c)) := by
    intro present
    exact (clear _ present).2.1 ⟨t, lower, upper, (roundTrip _).symm⟩
  have exteriorCA (t : Rational) (lower : 0 ≤ t) (upper : t ≤ 1) :
      ¬ box.Contains (BoxSeparation.boxPoint (Affine.affineCombination (1 - t) c t a)) := by
    intro present
    exact (clear _ present).2.2 ⟨t, lower, upper, (roundTrip _).symm⟩
  exact BoxSeparation.membership_iff box (point q) (point tag.point) a b c
    inside tag.inside exteriorAB exteriorBC exteriorCA

/-- An edge-clear proper box clips to its actual retained tag crossing times its content.

A tag inside the original triangle gives whole-box containment and the
original triangle orientation fixes the signed content. A tag outside gives
closed disjointness and the actual clipping weight is zero.
-/
public theorem cellArea_eq_tagCrossing_of_edgeClear {box : Box} (proper : box.Proper) (tag : Tagged box)
    (face : CoordinateTriangle) (clear : EdgeClear box face) :
    cellArea box face = (reading (point tag.point) face : Rational) * boxContent box := by
  let query := point tag.point
  let a := point face.first
  let b := point face.second
  let c := point face.third
  cases LiesOnTriangle.decideMembership query a b c with
  | outside excluded =>
      have noRead (nonzero : reading query face ≠ 0) : False :=
        excluded (Crossing.contains_of_crossing query a b c nonzero)
      have readZero : reading query face = 0 := by
        by_cases zero : reading query face = 0
        · exact zero
        · exact (noRead zero).elim
      have clipZero := cellArea_zero_of_disjoint_closed box face (fun q inside member =>
        excluded ((tagged_membership_iff_of_edgeClear tag face clear q inside).mp member))
      rw [clipZero, readZero]
      change (0 : Rational) = 0 * boxContent box
      ring1
  | inside member =>
      let selected := filteredIncidence box face
      let area := coordinateTriangleArea face.first face.second face.third
      have corners (i : Fin 4) : BoxRefinement.FaceContains face (point (Corners.sideStart box i)) :=
        (tagged_membership_iff_of_edgeClear tag face clear _ (Corners.sideStart_inside box i)).mpr member.contains
      have avoid := clear tag.point tag.inside
      have double : Crossing.side c a b = area * 2 := face_side_eq_twice_area face
      have zero : (0 : Rational) * 2 = 0 := by ring1
      rcases Crossing.strict_sides_of_member_avoiding_edges query a b c member.contains
        avoid.1 avoid.2.1 avoid.2.2 with forward | reverse
      · have positive : 0 < area := Arithmetic.lt_of_mul_lt_mul_right_direct
          (zero.trans_lt (forward.1.trans_eq double)) (by decide)
        have orientation : reading query face = 1 :=
          Crossing.triangle_of_positive_sides query a b c forward.2.1 forward.2.2.1 forward.2.2.2
        have clipped : cellArea box face = boxContent box :=
          selected.contained_cellArea_positive proper corners positive.ne' 1 (by decide) positive
        rw [clipped, orientation]
        change boxContent box = 1 * boxContent box
        ring1
      · have negative : area < 0 := Arithmetic.lt_of_mul_lt_mul_right_direct
          (double.symm.trans_lt (reverse.1.trans_eq zero.symm)) (by decide)
        have orientation : reading query face = -1 :=
          Crossing.triangle_of_negative_sides query a b c reverse.2.1 reverse.2.2.1 reverse.2.2.2
        have clipped : cellArea box face = -boxContent box :=
          selected.contained_cellArea_reversed proper corners negative.ne 1 (by decide) negative
        rw [clipped, orientation]
        change -boxContent box = -1 * boxContent box
        ring1

end Purelib.Geometry.Triangles.ClippedTriangle.Fan
