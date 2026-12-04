module

import Purelib.Geometry.Triangles.Crossing
import Purelib.Tactic.Ring

/-! # Exact horizontal-ray crossing regressions -/

namespace TestPurelib.Geometry.TriangleCrossing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing

/-- Original right-triangle vertices used in the crossing examples. -/
private def a : Point Rational := ⟨0, 0⟩
private def b : Point Rational := ⟨4, 0⟩
private def c : Point Rational := ⟨0, 4⟩

/-- The interior ray crosses the original hypotenuse once. -/
example : triangle ⟨1, 1⟩ a b c = 1 := by decide

/-- Strict original side signs imply the positive crossing through the public API. -/
example : triangle ⟨1, 1⟩ a b c = 1 :=
  triangle_of_positive_sides _ _ _ _ (by decide) (by decide) (by decide)

/-- Reversed strict original sides imply the negative crossing through the public API. -/
example : triangle ⟨1, 1⟩ a c b = -1 :=
  triangle_of_negative_sides _ _ _ _ (by decide) (by decide) (by decide)

/-- The converse reads the original positive side signs from an actual crossing. -/
example : (0 < side ⟨1, 1⟩ a b ∧ 0 < side ⟨1, 1⟩ b c ∧ 0 < side ⟨1, 1⟩ c a) ∨
    (side ⟨1, 1⟩ a b < 0 ∧ side ⟨1, 1⟩ b c < 0 ∧ side ⟨1, 1⟩ c a < 0) :=
  strict_sides_of_crossing _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- The same converse applies to the actual reversed cyclic edges. -/
example : (0 < side ⟨1, 1⟩ a c ∧ 0 < side ⟨1, 1⟩ c b ∧ 0 < side ⟨1, 1⟩ b a) ∨
    (side ⟨1, 1⟩ a c < 0 ∧ side ⟨1, 1⟩ c b < 0 ∧ side ⟨1, 1⟩ b a < 0) :=
  strict_sides_of_crossing _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- A vertex at query height is included in the converse's half-open cases. -/
example : (0 < side ⟨1, 1⟩ a ⟨4, 1⟩ ∧ 0 < side ⟨1, 1⟩ ⟨4, 1⟩ c ∧
      0 < side ⟨1, 1⟩ c a) ∨
    (side ⟨1, 1⟩ a ⟨4, 1⟩ < 0 ∧ side ⟨1, 1⟩ ⟨4, 1⟩ c < 0 ∧
      side ⟨1, 1⟩ c a < 0) :=
  strict_sides_of_crossing _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- A point on an edge's line extension also has zero determinant. -/
example : side ⟨5, 0⟩ a b = 0 ∧ b.x < (5 : Rational) ∧ triangle ⟨5, 0⟩ a b c = 0 := by decide

/-- Strict interior crossing remains positive when a vertex has the query height. -/
example : triangle ⟨1, 1⟩ a ⟨4, 1⟩ c = 1 :=
  triangle_of_positive_sides _ _ _ _ (by decide) (by decide) (by decide)

/-- The opposite orientation preserves the query-height vertex tie. -/
example : triangle ⟨1, 1⟩ a c ⟨4, 1⟩ = -1 :=
  triangle_of_negative_sides _ _ _ _ (by decide) (by decide) (by decide)

/-- A zero side can coexist with a positive crossing, so strict interior has no boundary converse. -/
example : side ⟨0, 1⟩ c a = 0 ∧ triangle ⟨0, 1⟩ a b c = 1 := by decide

/-- A different point on an actual edge has zero crossing under the strict ray rule. -/
example : side ⟨3, 1⟩ b c = 0 ∧ triangle ⟨3, 1⟩ a b c = 0 := by decide

/-- A repeated original edge is excluded from crossing. -/
example : edge ⟨1, 1⟩ b b = 0 := edge_of_horizontal _ _ _ rfl

/-- The unrestricted crossing theorem constructs the original interior witness. -/
example : LiesOnTriangle ⟨1, 1⟩ a b c := contains_of_crossing _ _ _ _ (by decide)

/-- A ray strictly outside the original triangle has zero signed count. -/
example : triangle ⟨5, 1⟩ a b c = 0 := by decide

/-- A point on the positive-facing edge is excluded by the strict ray test. -/
example : triangle ⟨3, 1⟩ a b c = 0 := by decide

/-- A point on the opposite edge still has one positive-ray crossing. -/
example : triangle ⟨0, 1⟩ a b c = 1 := by decide

/-- The unrestricted theorem includes an edge point with a nonzero crossing. -/
example : LiesOnTriangle ⟨0, 1⟩ a b c := contains_of_crossing _ _ _ _ (by decide)

/-- An included lower endpoint gives the original vertex as a barycentric witness. -/
example : LiesOnTriangle a a b c := contains_of_crossing _ _ _ _ (by decide)

/-- Actual positive side determinants construct weights for an interior point. -/
example : LiesOnTriangle ⟨1, 1⟩ a b c :=
  contains_of_positive_sides _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- A zero side determinant retains the original boundary point in the same triangle. -/
example : LiesOnTriangle ⟨0, 1⟩ a b c :=
  contains_of_positive_sides _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- Reversing the original vertices reverses the interior crossing. -/
example : triangle ⟨1, 1⟩ a c b = -1 := by decide

/-- The unrestricted theorem includes the reversed original orientation. -/
example : LiesOnTriangle ⟨1, 1⟩ a c b := contains_of_crossing _ _ _ _ (by decide)

/-- Negative original orientation also reconstructs the same interior point. -/
example : LiesOnTriangle ⟨1, 1⟩ a c b :=
  contains_of_negative_sides _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- A nonzero actual crossing constructs original weights in a one-lower-vertex case. -/
example : LiesOnTriangle ⟨1, 2⟩ a ⟨4, 4⟩ c :=
  contains_of_crossing_one_lower _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- Reversing that triangle also constructs the same original point from its crossing. -/
example : LiesOnTriangle ⟨1, 2⟩ a c ⟨4, 4⟩ :=
  contains_of_crossing_one_lower _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- A horizontal edge at the ray height retains its original boundary point. -/
example : LiesOnTriangle ⟨1, 0⟩ c a b :=
  contains_of_crossing_one_upper _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- The opposite orientation handles the same half-open endpoint ties. -/
example : LiesOnTriangle ⟨1, 0⟩ c b a :=
  contains_of_crossing_one_upper _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- The repeated-vertex triangle has zero signed crossing. -/
example : triangle ⟨1, 1⟩ a b b = 0 := by decide

/-- Collinear vertices cancel their directed crossings off their common line. -/
example : triangle ⟨0, 1⟩ a ⟨2, 2⟩ ⟨4, 4⟩ = 0 := by decide

/-- Three repeated vertices have zero crossing, including at the common point. -/
example : triangle a a a a = 0 := by decide

/-- Collinear vertices have zero crossing at a point of their supporting segment. -/
example : triangle ⟨1, 1⟩ a ⟨2, 2⟩ ⟨4, 4⟩ = 0 := by decide

/-- A nonzero crossing locates an on-edge query on the original finite edge. -/
example : ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
    Affine.affineCombination (1 - time) c time a = (⟨0, 1⟩ : Point Rational) :=
  segment_of_crossing_side_zero ⟨0, 1⟩ c a b (by decide) (by decide)

/-- The same finite-edge bridge retains the included lower endpoint. -/
example : ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
    Affine.affineCombination (1 - time) a time b = a :=
  segment_of_crossing_side_zero a a b c (by decide) (by decide)

/-- Reversed orientation retains the same actual boundary query and edge. -/
example : ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
    Affine.affineCombination (1 - time) a time c = (⟨0, 1⟩ : Point Rational) :=
  segment_of_crossing_side_zero ⟨0, 1⟩ a c b (by decide) (by decide)

/-- A nonzero original side excludes its own finite affine edge. -/
private theorem avoids_of_side_ne (point first last : Point Rational)
    (nonzero : side point first last ≠ 0) :
    ¬ ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
      Affine.affineCombination (1 - time) first time last = point := by
  intro ⟨time, _, _, reading⟩
  apply nonzero
  rw [← reading]
  dsimp only [side, Determinant.positionDeterminant, Vector.displacement, Affine.affineCombination]
  ring1

/-- The finite-edge avoidance law reads strict signs on the original interior input. -/
example : (0 < side ⟨1, 1⟩ a b ∧ 0 < side ⟨1, 1⟩ b c ∧ 0 < side ⟨1, 1⟩ c a) ∨
    (side ⟨1, 1⟩ a b < 0 ∧ side ⟨1, 1⟩ b c < 0 ∧ side ⟨1, 1⟩ c a < 0) :=
  strict_sides_of_crossing_avoiding_edges ⟨1, 1⟩ a b c (by decide)
    (avoids_of_side_ne _ _ _ (by decide)) (avoids_of_side_ne _ _ _ (by decide))
    (avoids_of_side_ne _ _ _ (by decide))

/-- Arbitrary original inputs expose the area and side bridge through an ordinary import. -/
example (point first second third : Point Rational)
    (member : LiesOnTriangle point first second third)
    (firstAvoid : ¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      Affine.affineCombination (1 - t) first t second = point)
    (secondAvoid : ¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      Affine.affineCombination (1 - t) second t third = point)
    (thirdAvoid : ¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      Affine.affineCombination (1 - t) third t first = point) :
    side third first second ≠ 0 ∧
    ((0 < side third first second ∧ 0 < side point first second ∧
      0 < side point second third ∧ 0 < side point third first) ∨
     (side third first second < 0 ∧ side point first second < 0 ∧
      side point second third < 0 ∧ side point third first < 0)) :=
  ⟨area_ne_zero_of_member_avoiding_edges point first second third member
      firstAvoid secondAvoid thirdAvoid,
   strict_sides_of_member_avoiding_edges point first second third member
      firstAvoid secondAvoid thirdAvoid⟩

/-- The original interior member has strict positive sides and signed area. -/
example : 0 < side c a b ∧ 0 < side ⟨1, 1⟩ a b ∧
    0 < side ⟨1, 1⟩ b c ∧ 0 < side ⟨1, 1⟩ c a := by
  rcases strict_sides_of_member_avoiding_edges ⟨1, 1⟩ a b c
      (contains_of_crossing _ _ _ _ (by decide))
      (avoids_of_side_ne _ _ _ (by decide)) (avoids_of_side_ne _ _ _ (by decide))
      (avoids_of_side_ne _ _ _ (by decide)) with positive | negative
  · exact positive
  · exact False.elim ((by decide : ¬ side c a b < 0) negative.1)

/-- Reversing the same original triangle yields strict negative sides and signed area. -/
example : side b a c < 0 ∧ side ⟨1, 1⟩ a c < 0 ∧
    side ⟨1, 1⟩ c b < 0 ∧ side ⟨1, 1⟩ b a < 0 := by
  rcases strict_sides_of_member_avoiding_edges ⟨1, 1⟩ a c b
      (contains_of_crossing _ _ _ _ (by decide))
      (avoids_of_side_ne _ _ _ (by decide)) (avoids_of_side_ne _ _ _ (by decide))
      (avoids_of_side_ne _ _ _ (by decide)) with positive | negative
  · exact False.elim ((by decide : ¬ 0 < side b a c) positive.1)
  · exact negative

/-- A boundary vertex cannot satisfy avoidance of its original bounded edge. -/
example : ¬ (∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
    Affine.affineCombination (1 - t) a t b = a) → False := by
  intro avoid
  exact avoid ⟨0, by decide, by decide, by decide⟩

/-- A degenerate original triangle member cannot avoid all three bounded edges. -/
example (firstAvoid : ¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      Affine.affineCombination (1 - t) a t a = a)
    (secondAvoid : ¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      Affine.affineCombination (1 - t) a t a = a)
    (thirdAvoid : ¬ ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧
      Affine.affineCombination (1 - t) a t a = a) : False := by
  have member : LiesOnTriangle a a a a :=
    LiesOnTriangle.ofWeights _ _ _ _ 1 0 0 (by decide) (by decide) (by decide)
      (by decide) (by decide)
  exact area_ne_zero_of_member_avoiding_edges a a a a member firstAvoid secondAvoid thirdAvoid
    (by decide)

/-- Arbitrary data retains the triangle residual of one edge subdivision. -/
example (q x y z : Point Rational) :
    edge q x y + edge q y z = edge q x z + triangle q x y z :=
  edge_subdivision q x y z

/-- Every affine subdivision retains the original crossing for arbitrary inputs. -/
example (q x z : Point Rational) (t : Rational) :
    triangle q x (Affine.affineCombination (1 - t) x t z) z = 0 ∧
    edge q x (Affine.affineCombination (1 - t) x t z) +
      edge q (Affine.affineCombination (1 - t) x t z) z = edge q x z :=
  ⟨triangle_affine q x z t, edge_subdivision_affine q x z t⟩

/-- A query at the affine middle point retains the strict-ray and height ties. -/
example (x z : Point Rational) (t : Rational) :
    triangle (Affine.affineCombination (1 - t) x t z)
      x (Affine.affineCombination (1 - t) x t z) z = 0 :=
  triangle_affine _ x z t

/-- Zero and one parameters retain the ordered endpoint ties. -/
example (q x z : Point Rational) :
    triangle q x (Affine.affineCombination (1 - (0 : Rational)) x 0 z) z = 0 ∧
    triangle q x (Affine.affineCombination (1 - (1 : Rational)) x 1 z) z = 0 :=
  ⟨triangle_affine q x z 0, triangle_affine q x z 1⟩

/-- A collapsed chord retains the same result for every query and parameter. -/
example (q x : Point Rational) (t : Rational) :
    edge q x (Affine.affineCombination (1 - t) x t x) +
      edge q (Affine.affineCombination (1 - t) x t x) x = edge q x x :=
  edge_subdivision_affine q x x t

/-- Arbitrary ordered intermediate occurrences retain their residual list. -/
example (q x z : Point Rational) (middle : List (Point Rational)) :
    (chainEdges q x middle z).sum = edge q x z + (chainResiduals q x middle z).sum :=
  chainEdges_sum q x middle z

/-- A genuine bent chain can have a nonzero residual. -/
example : triangle ⟨1, 1⟩ a b c = 1 ∧
    (chainEdges ⟨1, 1⟩ a [b] c).sum = edge ⟨1, 1⟩ a c + 1 := by decide

/-- Repeated endpoints and collapsed edges remain present in the ordered readback. -/
example (q x z : Point Rational) :
    chainEdges q x [x, z] z = [edge q x x, edge q x z, edge q z z] ∧
    chainResiduals q x [x, z] z = [triangle q x x z, triangle q x z z] := ⟨rfl, rfl⟩

/-- Reversing a subdivision reverses its original triangle residual. -/
example (q x y z : Point Rational) : triangle q z y x = -triangle q z x y :=
  triangle_reverse q z x y

/-- A query-height endpoint tie is retained by the subdivision equation. -/
example : edge ⟨1, 1⟩ a ⟨4, 1⟩ + edge ⟨1, 1⟩ ⟨4, 1⟩ c =
    edge ⟨1, 1⟩ a c + triangle ⟨1, 1⟩ a ⟨4, 1⟩ c :=
  edge_subdivision _ _ _ _

/-- The reversed bent triangle has the opposite nonzero residual. -/
example : triangle ⟨1, 1⟩ a c b = -1 := by decide

/-- Coincident endpoints retain their cancelling directed edges and residual. -/
example (q x y : Point Rational) :
    edge q x y + edge q y x = edge q x x + triangle q x y x :=
  edge_subdivision q x y x

/-- Appending and reversing retain the original directed occurrences. -/
example (q x join z : Point Rational) (before after : List (Point Rational)) :
    chainEdges q x (before ++ join :: after) z =
      chainEdges q x before join ++ chainEdges q join after z :=
  chainEdges_append q x before join after z

/-- Reversal retains and negates every edge reading in reverse occurrence order. -/
example (q x z : Point Rational) (middle : List (Point Rational)) :
    chainEdges q z middle.reverse x =
      ((chainEdges q x middle z).reverse.map fun value => -value) :=
  chainEdges_reverse q x middle z

end TestPurelib.Geometry.TriangleCrossing
