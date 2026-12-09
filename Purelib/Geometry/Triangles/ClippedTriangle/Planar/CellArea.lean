module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Geometry.Triangles.Containment
public import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Plane.Medians
import Purelib.Geometry.Triangles.BoxRefinement.FourPoint
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.EdgeSubdivision
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Orientation
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Provenance
import Purelib.Geometry.Triangles.BoxSeparation
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Actual rectangle cuts of a triangle

The four cuts use the original box endpoints and retain the selected fan
occurrences produced by each preceding cut.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An original half-plane bound survives all earlier actual cuts. -/
private theorem continuation_zero_of_opposite_cut
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangles : List CoordinateTriangle) (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool)
    (member : (axis, cut, side) ∈ steps)
    (inside : ∀ triangle ∈ triangles, AffineCut.InHalf (!side)
      (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle) :
    CoordinateFan.areaSum (continueCuts steps triangles) = 0 := by
  induction steps generalizing triangles with
  | nil => nomatch member
  | cons step rest ih =>
      cases member with
      | head => exact continueCuts_opposite_zero rest axis cut side triangles inside
      | tail _ member =>
          rcases step with ⟨earlierAxis, earlierCut, earlierSide⟩
          change CoordinateFan.areaSum (continueCuts rest
            (selectedTriangles earlierSide (cutAll earlierAxis earlierCut triangles))) = 0
          apply ih _ member
          exact selectedTriangles_preserve_half earlierSide (cutAll earlierAxis earlierCut triangles)
            (!side) (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) inside

/-- The original centroid read in the coordinate carrier used by the actual cuts. -/
private def triangleMean (triangle : CoordinateTriangle) : Canonical :=
  ClippedTriangle.toCanonical (Purelib.Geometry.centroidPoint (ClippedTriangle.toPoint triangle.first)
    (ClippedTriangle.toPoint triangle.second) (ClippedTriangle.toPoint triangle.third))

/-- A nonconstant triple above a common lower bound has a strictly larger mean. -/
private theorem lower_lt_mean (bound a b c : Rational)
    (ha : bound ≤ a) (hb : bound ≤ b) (hc : bound ≤ c)
    (different : ¬ (a = bound ∧ b = bound ∧ c = bound)) : bound < (a + b + c) / 3 := by
  have an := Arithmetic.sub_nonneg_direct ha
  have bn := Arithmetic.sub_nonneg_direct hb
  have cn := Arithmetic.sub_nonneg_direct hc
  have positive : 0 < (a - bound) + (b - bound) + (c - bound) := by
    by_cases h : bound < a
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.sub_pos_direct h) bn) cn
    · by_cases h' : bound < b
      · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
          (Arithmetic.add_pos_of_nonneg_of_pos_direct an (Arithmetic.sub_pos_direct h')) cn
      · by_cases h'' : bound < c
        · exact Arithmetic.add_pos_of_nonneg_of_pos_direct
            (Arithmetic.add_le_add_direct an bn) (Arithmetic.sub_pos_direct h'')
        · have ae : a = bound := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct h) ha
          have be : b = bound := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct h') hb
          have ce : c = bound := Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct h'') hc
          exact (different ⟨ae, be, ce⟩).elim
  apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := (3 : Rational)) _ (by decide)
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]
  apply Arithmetic.lt_of_sub_pos_direct
  have identity : (a + b + c) - bound * 3 = (a - bound) + (b - bound) + (c - bound) := by ring1
  rw [identity]
  exact positive

/-- A nonconstant triple below a common upper bound has a strictly smaller mean. -/
private theorem mean_lt_upper (bound a b c : Rational)
    (ha : a ≤ bound) (hb : b ≤ bound) (hc : c ≤ bound)
    (different : ¬ (a = bound ∧ b = bound ∧ c = bound)) : (a + b + c) / 3 < bound := by
  have unequal : ¬ (-a = -bound ∧ -b = -bound ∧ -c = -bound) := by
    intro equal
    apply different
    constructor
    · have h := congrArg Neg.neg equal.1
      have aa : -(-a) = a := by ring1
      have bb : -(-bound) = bound := by ring1
      rw [aa, bb] at h
      exact h
    constructor
    · have h := congrArg Neg.neg equal.2.1
      have aa : -(-b) = b := by ring1
      have bb : -(-bound) = bound := by ring1
      rw [aa, bb] at h
      exact h
    · have h := congrArg Neg.neg equal.2.2
      have aa : -(-c) = c := by ring1
      have bb : -(-bound) = bound := by ring1
      rw [aa, bb] at h
      exact h
  have strict := lower_lt_mean (-bound) (-a) (-b) (-c)
    (Arithmetic.neg_le_neg_direct ha) (Arithmetic.neg_le_neg_direct hb) (Arithmetic.neg_le_neg_direct hc) unequal
  have reverse := Arithmetic.neg_lt_neg_direct strict
  have average : -((-a + -b + -c) / 3) = (a + b + c) / 3 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have double : -(-bound) = bound := by ring1
  rw [average, double] at reverse
  exact reverse

/-- A nonzero triangle cannot have all three first coordinates equal to one bound. -/
private theorem first_coordinates_different (triangle : CoordinateTriangle) (bound : Rational)
    (nonzero : coordinateTriangleArea triangle.first triangle.second triangle.third ≠ 0) :
    ¬ (triangle.first.re = bound ∧ triangle.second.re = bound ∧ triangle.third.re = bound) := by
  intro equal
  apply nonzero
  dsimp only [coordinateTriangleArea]
  rw [equal.1, equal.2.1, equal.2.2]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- A nonzero triangle cannot have all three second coordinates equal to one bound. -/
private theorem second_coordinates_different (triangle : CoordinateTriangle) (bound : Rational)
    (nonzero : coordinateTriangleArea triangle.first triangle.second triangle.third ≠ 0) :
    ¬ (triangle.first.im = bound ∧ triangle.second.im = bound ∧ triangle.third.im = bound) := by
  intro equal
  apply nonzero
  dsimp only [coordinateTriangleArea]
  rw [equal.1, equal.2.1, equal.2.2]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The mean of a nonzero triangle in a box is strictly inside that same box.

The three original vertex occurrences may lie on the box boundary; nonzero
signed area excludes their common confinement to any one coordinate line.
-/
private theorem triangleMean_strictContains (box : Box) (triangle : CoordinateTriangle)
    (first : box.Contains triangle.first) (second : box.Contains triangle.second)
    (third : box.Contains triangle.third)
    (nonzero : coordinateTriangleArea triangle.first triangle.second triangle.third ≠ 0) :
    box.StrictContains (triangleMean triangle) := by
  exact ⟨lower_lt_mean _ _ _ _ first.1 second.1 third.1 (first_coordinates_different triangle _ nonzero),
    mean_lt_upper _ _ _ _ first.2.1 second.2.1 third.2.1 (first_coordinates_different triangle _ nonzero),
    lower_lt_mean _ _ _ _ first.2.2.1 second.2.2.1 third.2.2.1
      (second_coordinates_different triangle _ nonzero),
    mean_lt_upper _ _ _ _ first.2.2.2 second.2.2.2 third.2.2.2
      (second_coordinates_different triangle _ nonzero)⟩

/-- The equal-weight mean lies on the same original closed triangle.

The three nonnegative barycentric weights are displayed explicitly; no
nondegeneracy or choice of a point is required.
-/
private theorem triangleMean_on_triangle (triangle : CoordinateTriangle) :
    LiesOnTriangle (ClippedTriangle.toPoint (triangleMean triangle)) (ClippedTriangle.toPoint triangle.first)
      (ClippedTriangle.toPoint triangle.second) (ClippedTriangle.toPoint triangle.third) := by
  refine LiesOnTriangle.ofWeights _ _ _ _ (1 / 3) (1 / 3) (1 / 3) (by decide) (by decide) (by decide)
    (by decide) ?_
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree, ClippedTriangle.toPoint, ClippedTriangle.toCanonical,
    triangleMean, Purelib.Geometry.centroidPoint] <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- A nonzero actual output fan has an explicit strict box-interior point on that fan.

The witness is the equal-weight mean of that very output occurrence. Its
box bounds follow from the four retained original cuts.
-/
theorem boxCuts_nonzero_interior (box : Box) (original triangle : CoordinateTriangle)
    (member : triangle ∈ continueCuts (boxCuts box) [original])
    (nonzero : coordinateTriangleArea triangle.first triangle.second triangle.third ≠ 0) :
    ∃ point : Canonical, box.StrictContains point ∧
      LiesOnTriangle (ClippedTriangle.toPoint point) (ClippedTriangle.toPoint triangle.first)
        (ClippedTriangle.toPoint triangle.second) (ClippedTriangle.toPoint triangle.third) := by
  have bounds := boxCuts_vertices_contained box original triangle member
  exact ⟨triangleMean triangle, triangleMean_strictContains box triangle bounds.1 bounds.2.1 bounds.2.2 nonzero,
    triangleMean_on_triangle triangle⟩

/-- A triangle disjoint from the strict box interior has zero actual cut area.

Every point in each actual final fan occurrence belongs to the same original
triangle. Together with geometric disjointness, the centroid of any nonzero
fan would be impossible.
-/
theorem cellArea_zero_of_disjoint (box : Box) (original : CoordinateTriangle)
    (disjoint : ∀ point : Canonical, box.StrictContains point →
      ¬ LiesOnTriangle (ClippedTriangle.toPoint point) (ClippedTriangle.toPoint original.first)
        (ClippedTriangle.toPoint original.second) (ClippedTriangle.toPoint original.third)) :
    cellArea box original = 0 := by
  change CoordinateFan.areaSum (continueCuts [] (continueCuts (boxCuts box) [original])) = 0
  apply continueCuts_zero_area
  intro triangle member
  by_cases zero : coordinateTriangleArea triangle.first triangle.second triangle.third = 0
  · exact zero
  · obtain ⟨point, strict, contained⟩ := boxCuts_nonzero_interior box original triangle member zero
    have corners := continueCuts_original_corners (boxCuts box) original triangle member
    exact (disjoint point strict (contained.trans corners.1 corners.2.1 corners.2.2)).elim

/-- An outside query and avoidance by the original edges give zero cut area.

The query lies strictly inside the original box and outside the original closed
triangle. Each of its three closed bounded edges avoids that same strict box;
touching the box boundary is allowed. Degenerate triangles need no exit
argument and are included, as are both original orientations.
-/
theorem cellArea_zero_of_outside_query (box : Box) (original : CoordinateTriangle) (query : Canonical)
    (queryInside : box.StrictContains query)
    (queryOutside : ¬ LiesOnTriangle (ClippedTriangle.toPoint query)
      (ClippedTriangle.toPoint original.first) (ClippedTriangle.toPoint original.second)
      (ClippedTriangle.toPoint original.third))
    (avoidFirst : ∀ t : Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (ClippedTriangle.toCanonical (Affine.affineCombination (1 - t)
        (ClippedTriangle.toPoint original.first) t (ClippedTriangle.toPoint original.second))))
    (avoidSecond : ∀ t : Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (ClippedTriangle.toCanonical (Affine.affineCombination (1 - t)
        (ClippedTriangle.toPoint original.second) t (ClippedTriangle.toPoint original.third))))
    (avoidThird : ∀ t : Rational, 0 ≤ t → t ≤ 1 →
      ¬ box.StrictContains (ClippedTriangle.toCanonical (Affine.affineCombination (1 - t)
        (ClippedTriangle.toPoint original.third) t (ClippedTriangle.toPoint original.first)))) :
    cellArea box original = 0 := by
  by_cases zero : coordinateTriangleArea original.first original.second original.third = 0
  · exact cellArea_zero_triangle box original zero
  · apply cellArea_zero_of_disjoint
    intro point pointInside
    apply BoxSeparation.outside_of_nonzero_area box (ClippedTriangle.toPoint point)
      (ClippedTriangle.toPoint query) (ClippedTriangle.toPoint original.first)
      (ClippedTriangle.toPoint original.second) (ClippedTriangle.toPoint original.third)
    · intro detZero
      apply zero
      have identity : coordinateTriangleArea original.first original.second original.third =
          Purelib.Geometry.Plane.Point.Determinant.positionDeterminant
            (Purelib.Geometry.Plane.Point.Vector.displacement (ClippedTriangle.toPoint original.third)
              (ClippedTriangle.toPoint original.first))
            (Purelib.Geometry.Plane.Point.Vector.displacement (ClippedTriangle.toPoint original.third)
              (ClippedTriangle.toPoint original.second)) / 2 := by
        dsimp only [coordinateTriangleArea, Purelib.Geometry.Plane.Point.Determinant.positionDeterminant,
          Purelib.Geometry.Plane.Point.Vector.displacement, ClippedTriangle.toPoint]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [identity, detZero]
      decide +kernel
    · exact pointInside
    · exact queryInside
    · exact queryOutside
    · exact avoidFirst
    · exact avoidSecond
    · exact avoidThird

/-- A point in the original box satisfies each one of its four selected cuts. -/
private theorem box_contains_selected_reading (box : Box) (point : Canonical)
    (inside : box.Contains point) (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool)
    (member : (axis, cut, side) ∈ boxCuts box) :
    0 ≤ AffineCut.reading side (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) point := by
  have xl : 0 ≤ AffineCut.reading false (ClippedTriangle.lineStart .x box.xLower)
      (ClippedTriangle.lineEnd .x box.xLower) point := by
    have reversed := AffineCut.reading_opposite true (ClippedTriangle.lineStart .x box.xLower)
      (ClippedTriangle.lineEnd .x box.xLower) point
    change AffineCut.reading false _ _ _ = -AffineCut.reading true _ _ _ at reversed
    rw [reversed, ClippedTriangle.reading_axis]
    have eq : -(box.xLower - point.re) = point.re - box.xLower := by ring1
    rw [eq]
    exact Arithmetic.sub_nonneg_direct inside.1
  have xu : 0 ≤ AffineCut.reading true (ClippedTriangle.lineStart .x box.xUpper)
      (ClippedTriangle.lineEnd .x box.xUpper) point := by
    rw [ClippedTriangle.reading_axis]
    exact Arithmetic.sub_nonneg_direct inside.2.1
  have yl : 0 ≤ AffineCut.reading false (ClippedTriangle.lineStart .y box.yLower)
      (ClippedTriangle.lineEnd .y box.yLower) point := by
    have reversed := AffineCut.reading_opposite true (ClippedTriangle.lineStart .y box.yLower)
      (ClippedTriangle.lineEnd .y box.yLower) point
    change AffineCut.reading false _ _ _ = -AffineCut.reading true _ _ _ at reversed
    rw [reversed, ClippedTriangle.reading_axis]
    have eq : -(box.yLower - point.im) = point.im - box.yLower := by ring1
    rw [eq]
    exact Arithmetic.sub_nonneg_direct inside.2.2.1
  have yu : 0 ≤ AffineCut.reading true (ClippedTriangle.lineStart .y box.yUpper)
      (ClippedTriangle.lineEnd .y box.yUpper) point := by
    rw [ClippedTriangle.reading_axis]
    exact Arithmetic.sub_nonneg_direct inside.2.2.2
  change (axis, cut, side) ∈ [(.x, box.xLower, false), (.x, box.xUpper, true),
    (.y, box.yLower, false), (.y, box.yUpper, true)] at member
  cases member with
  | head => exact xl
  | tail _ member =>
      cases member with
      | head => exact xu
      | tail _ member =>
          cases member with
          | head => exact yl
          | tail _ member =>
              cases member with
              | head => exact yu
              | tail _ impossible => nomatch impossible

/-- An original triangle contained in the box keeps its original signed area.

Each original vertex satisfies every selected half-plane. The actual four
cuts retain that whole reading, including repeated boundary occurrences.
-/
theorem cellArea_of_triangle_contained (box : Box) (triangle : CoordinateTriangle)
    (first : box.Contains triangle.first) (second : box.Contains triangle.second)
    (third : box.Contains triangle.third) :
    cellArea box triangle = coordinateTriangleArea triangle.first triangle.second triangle.third := by
  have contained : ∀ step ∈ boxCuts box, AffineCut.InHalf step.2.2
      (ClippedTriangle.lineStart step.1 step.2.1)
      (ClippedTriangle.lineEnd step.1 step.2.1) triangle := by
    intro step member
    rcases step with ⟨axis, cut, side⟩
    exact ⟨box_contains_selected_reading box triangle.first first axis cut side member,
      box_contains_selected_reading box triangle.second second axis cut side member,
      box_contains_selected_reading box triangle.third third axis cut side member⟩
  have kept := continuationReading_contained (boxCuts box) triangle contained
  change cellArea box triangle = coordinateTriangleArea triangle.first triangle.second triangle.third + 0 at kept
  rw [kept]
  ring1

/-- An actual triangle cut reading splits at a point reached through an original edge.

The edge point and the inserted point are supplied affine combinations with
parameters in the closed unit interval. Each of the three children executes
the same four original box cuts, including boundary and degenerate cases.
-/
theorem cellArea_star (box : Box) (a b c edge point : Canonical) (u t : Rational)
    (uLower : 0 ≤ u) (uUpper : u ≤ 1) (tLower : 0 ≤ t) (tUpper : t ≤ 1)
    (edgeEq : Affine.line b (c - b) u = edge)
    (pointEq : Affine.line a (edge - a) t = point) :
    cellArea box ⟨a, b, c⟩ = cellArea box ⟨a, b, point⟩ +
      cellArea box ⟨b, c, point⟩ + cellArea box ⟨c, a, point⟩ := by
  have reverseLower : 0 ≤ 1 - t := Arithmetic.sub_nonneg_direct tUpper
  have reverseUpper : 1 - t ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct tLower 1).trans_eq (by ring1)
  have reverseEq : Affine.line edge (a - edge) (1 - t) = point := by
    have reverse := Affine.line_reverse a edge (1 - t)
    have involution : 1 - (1 - t) = t := by ring1
    rw [involution, pointEq] at reverse
    exact reverse
  have whole := continuationReading_subdivide (boxCuts box) b c a u uLower uUpper
  have first := continuationReading_subdivide (boxCuts box) edge a b (1 - t) reverseLower reverseUpper
  have second := continuationReading_subdivide (boxCuts box) a edge c t tLower tUpper
  have last := continuationReading_subdivide (boxCuts box) b c point u uLower uUpper
  rw [edgeEq] at whole last
  rw [reverseEq] at first
  rw [pointEq] at second
  change cellArea box ⟨b, c, a⟩ = cellArea box ⟨b, edge, a⟩ +
    cellArea box ⟨edge, c, a⟩ at whole
  change cellArea box ⟨edge, a, b⟩ = cellArea box ⟨edge, point, b⟩ +
    cellArea box ⟨point, a, b⟩ at first
  change cellArea box ⟨a, edge, c⟩ = cellArea box ⟨a, point, c⟩ +
    cellArea box ⟨point, edge, c⟩ at second
  change cellArea box ⟨b, c, point⟩ = cellArea box ⟨b, edge, point⟩ +
    cellArea box ⟨edge, c, point⟩ at last
  have turn (x y z : Canonical) : cellArea box ⟨y, z, x⟩ = cellArea box ⟨x, y, z⟩ :=
    continuationReading_rotate_one (boxCuts box) ⟨x, y, z⟩
  calc
    cellArea box ⟨a, b, c⟩ = cellArea box ⟨b, c, a⟩ := (turn a b c).symm
    _ = cellArea box ⟨b, edge, a⟩ + cellArea box ⟨edge, c, a⟩ := whole
    _ = cellArea box ⟨edge, a, b⟩ + cellArea box ⟨a, edge, c⟩ := by
      rw [turn a b edge, turn edge a b, turn a edge c]
    _ = (cellArea box ⟨edge, point, b⟩ + cellArea box ⟨point, a, b⟩) +
        (cellArea box ⟨a, point, c⟩ + cellArea box ⟨point, edge, c⟩) := by rw [first, second]
    _ = cellArea box ⟨a, b, point⟩ + cellArea box ⟨b, c, point⟩ +
        cellArea box ⟨c, a, point⟩ := by
      rw [turn b edge point, ← turn point a b, turn c a point, ← turn point edge c, last]
      ring1

/-- An original triangle member splits its actual cut reading into three fans.

The displayed barycentric witness determines the two bounded edge parameters.
The zero sum of the last two weights is handled at the original first vertex;
repeated vertices and degenerate original triangles are admitted.
-/
theorem cellArea_star_of_member (box : Box) (a b c point : Canonical)
    (member : LiesOnTriangle (ClippedTriangle.toPoint point) (ClippedTriangle.toPoint a)
      (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c)) :
    cellArea box ⟨a, b, c⟩ = cellArea box ⟨a, b, point⟩ +
      cellArea box ⟨b, c, point⟩ + cellArea box ⟨c, a, point⟩ := by
  obtain ⟨x, y, z, hx, hy, hz, sum, reading⟩ := member
  have totalNonnegative : 0 ≤ y + z := Arithmetic.add_le_add_direct hy hz
  have totalUpper : y + z ≤ 1 := by
    have bound := Arithmetic.add_le_add_right_direct hx (y + z)
    calc
      y + z = 0 + (y + z) := by ring1
      _ ≤ x + (y + z) := bound
      _ = 1 := by rw [← sum]; ring1
  by_cases totalZero : y + z = 0
  · have yZero : y = 0 := by
      apply Basic.le_antisymm _ _ _ hy
      have bound := Arithmetic.add_le_add_right_direct hz y
      have yLe : y ≤ y + z :=
        (show y = 0 + y by ring1).trans_le (bound.trans_eq (by ring1))
      exact yLe.trans_eq totalZero
    have zZero : z = 0 := by
      apply Basic.le_antisymm _ _ _ hz
      have bound := Arithmetic.add_le_add_right_direct hy z
      have zLe : z ≤ y + z := (show z = 0 + z by ring1).trans_le bound
      exact zLe.trans_eq totalZero
    have xOne : x = 1 := by
      rw [yZero, zZero] at sum
      exact (show x = x + 0 + 0 by ring1).trans sum
    have pointEq : a = point := by
      apply Gaussian.Basic.ext
      · have r := congrArg Point.x reading
        dsimp only [Affine.affineCombinationThree, ClippedTriangle.toPoint] at r
        rw [xOne, yZero, zZero] at r
        exact (show a.re = 1 * a.re + 0 * b.re + 0 * c.re by ring1).trans r
      · have r := congrArg Point.y reading
        dsimp only [Affine.affineCombinationThree, ClippedTriangle.toPoint] at r
        rw [xOne, yZero, zZero] at r
        exact (show a.im = 1 * a.im + 0 * b.im + 0 * c.im by ring1).trans r
    apply cellArea_star box a b c b point 0 0 (by decide) (by decide) (by decide) (by decide)
    · apply Gaussian.Basic.ext <;>
        simp only [Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
          Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
          Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
    · apply Eq.trans _ pointEq
      apply Gaussian.Basic.ext <;>
        simp only [Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
          Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
          Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  · have positive : 0 < y + z := ⟨totalNonnegative, fun h =>
      totalZero (Basic.le_antisymm _ _ totalNonnegative h).symm⟩
    let u := z / (y + z)
    let edge := Affine.line b (c - b) u
    have uLower : 0 ≤ u := Field.div_nonneg_direct hz positive.le
    have uUpper : u ≤ 1 := by
      apply (Field.div_le_iff_pos positive).mpr
      have bound := Arithmetic.add_le_add_right_direct hy z
      exact (show z = 0 + z by ring1).trans_le (bound.trans_eq (by ring1))
    have cancel : u * (y + z) = z := Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
    have xEq : x = 1 - (y + z) := by
      calc
        x = (x + y + z) - (y + z) := by ring1
        _ = _ := by rw [sum]
    apply cellArea_star box a b c edge point u (y + z) uLower uUpper totalNonnegative totalUpper rfl
    apply Gaussian.Basic.ext
    · have r := congrArg Point.x reading
      dsimp only [Affine.affineCombinationThree, ClippedTriangle.toPoint] at r
      rw [xEq] at r
      apply Eq.trans _ r
      dsimp only [edge]
      simp only [Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
      calc
        _ = (1 - (y + z)) * a.re + (y + z) * b.re + (u * (y + z)) * (c.re - b.re) := by ring1
        _ = _ := by rw [cancel]; ring1
    · have r := congrArg Point.y reading
      dsimp only [Affine.affineCombinationThree, ClippedTriangle.toPoint] at r
      rw [xEq] at r
      apply Eq.trans _ r
      dsimp only [edge]
      simp only [Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
      calc
        _ = (1 - (y + z)) * a.im + (y + z) * b.im + (u * (y + z)) * (c.im - b.im) := by ring1
        _ = _ := by rw [cancel]; ring1

/-- An anchor inside an original triangle gives its actual clipped fan reading.

The membership witness applies to the original closed triangle. Each term uses
its own ordered box-cut continuation, including degenerate configurations.
-/
theorem cellArea_reanchor_of_member (box : Box) (o a b c : Canonical)
    (member : LiesOnTriangle (ClippedTriangle.toPoint o) (ClippedTriangle.toPoint a)
      (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c)) :
    cellArea box ⟨o, a, b⟩ + cellArea box ⟨o, b, c⟩ + cellArea box ⟨o, c, a⟩ =
      cellArea box ⟨a, b, c⟩ := by
  have star := cellArea_star_of_member box a b c o member
  have turn (x y z : Canonical) : cellArea box ⟨y, z, x⟩ = cellArea box ⟨x, y, z⟩ :=
    continuationReading_rotate_one (boxCuts box) ⟨x, y, z⟩
  rw [turn o a b, turn o b c, turn o c a] at star
  exact star.symm

/-- Three actual midpoint subdivisions produce four oriented child readings. -/
private theorem cellArea_midpoint_decomposition (box : Box) (a b c d e f : Canonical)
    (diagonal : Affine.line e (f - e) (1 / 2) = c)
    (bottom : Affine.line a (e - a) (1 / 2) = b)
    (left : Affine.line f (a - f) (1 / 2) = d) :
    cellArea box ⟨a, e, f⟩ =
      cellArea box ⟨a, b, c⟩ + cellArea box ⟨a, c, d⟩ +
        cellArea box ⟨b, e, c⟩ + cellArea box ⟨f, d, c⟩ := by
  have h0 := continuationReading_subdivide (boxCuts box) e f a (1 / 2) (by decide) (by decide)
  have h1 := continuationReading_subdivide (boxCuts box) a e c (1 / 2) (by decide) (by decide)
  have h2 := continuationReading_subdivide (boxCuts box) f a c (1 / 2) (by decide) (by decide)
  rw [diagonal] at h0
  rw [bottom] at h1
  rw [left] at h2
  change cellArea box ⟨e, f, a⟩ = cellArea box ⟨e, c, a⟩ + cellArea box ⟨c, f, a⟩ at h0
  change cellArea box ⟨a, e, c⟩ = cellArea box ⟨a, b, c⟩ + cellArea box ⟨b, e, c⟩ at h1
  change cellArea box ⟨f, a, c⟩ = cellArea box ⟨f, d, c⟩ + cellArea box ⟨d, a, c⟩ at h2
  have r0 := continuationReading_rotate_one (boxCuts box) ⟨a, e, f⟩
  have r1 := continuationReading_rotate_one (boxCuts box) ⟨a, e, c⟩
  have r2a := continuationReading_rotate_one (boxCuts box) ⟨a, c, f⟩
  have r2b := continuationReading_rotate_one (boxCuts box) ⟨f, a, c⟩
  have r3 := continuationReading_rotate_one (boxCuts box) ⟨d, a, c⟩
  change cellArea box ⟨e, f, a⟩ = cellArea box ⟨a, e, f⟩ at r0
  change cellArea box ⟨e, c, a⟩ = cellArea box ⟨a, e, c⟩ at r1
  change cellArea box ⟨c, f, a⟩ = cellArea box ⟨a, c, f⟩ at r2a
  change cellArea box ⟨a, c, f⟩ = cellArea box ⟨f, a, c⟩ at r2b
  change cellArea box ⟨a, c, d⟩ = cellArea box ⟨d, a, c⟩ at r3
  calc
    _ = cellArea box ⟨e, f, a⟩ := r0.symm
    _ = cellArea box ⟨e, c, a⟩ + cellArea box ⟨c, f, a⟩ := h0
    _ = cellArea box ⟨a, e, c⟩ + cellArea box ⟨f, a, c⟩ := by rw [r1, r2a, r2b]
    _ = (cellArea box ⟨a, b, c⟩ + cellArea box ⟨b, e, c⟩) +
        (cellArea box ⟨f, d, c⟩ + cellArea box ⟨d, a, c⟩) := by rw [h1, h2]
    _ = _ := by rw [← r3]; ring1

/-- A box boundary separating the original triangle from its interior gives zero cut area.

The named cut is one of the original box cuts, and all three original vertices
lie in the opposite closed half-plane. Earlier cuts preserve this bound on their
actual fans; the named cut then retains only occurrences on its boundary.
-/
theorem cellArea_zero_of_separated (box : Box) (triangle : CoordinateTriangle)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool)
    (member : (axis, cut, side) ∈ boxCuts box)
    (inside : AffineCut.InHalf (!side) (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) triangle) : cellArea box triangle = 0 := by
  apply continuation_zero_of_opposite_cut (boxCuts box) [triangle] axis cut side member
  intro item occurrence
  cases occurrence with
  | head => exact inside
  | tail _ impossible => nomatch impossible

/-- The doubled-corner triangle and its reversal read opposite box areas. -/
private theorem cellArea_doubled_corner_both (box : Box) :
    cellArea box ⟨⟨box.xLower, box.yLower⟩, ⟨2 * box.xUpper - box.xLower, box.yLower⟩,
      ⟨box.xLower, 2 * box.yUpper - box.yLower⟩⟩ =
      (box.xUpper - box.xLower) * (box.yUpper - box.yLower) ∧
    cellArea box ⟨⟨box.xLower, box.yLower⟩, ⟨box.xLower, 2 * box.yUpper - box.yLower⟩,
      ⟨2 * box.xUpper - box.xLower, box.yLower⟩⟩ =
      -((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) := by
  let a : Canonical := ⟨box.xLower, box.yLower⟩
  let b : Canonical := ⟨box.xUpper, box.yLower⟩
  let c : Canonical := ⟨box.xUpper, box.yUpper⟩
  let d : Canonical := ⟨box.xLower, box.yUpper⟩
  let e : Canonical := ⟨2 * box.xUpper - box.xLower, box.yLower⟩
  let f : Canonical := ⟨box.xLower, 2 * box.yUpper - box.yLower⟩
  have half : (1 / 2 : Rational) * 2 = 1 := by decide
  have forward (x y : Rational) : x + (1 / 2) * (2 * y - x - x) = y := by
    calc
      _ = x + ((1 / 2 : Rational) * 2) * (y - x) := by ring1
      _ = y := by rw [half]; ring1
  have backward (x y : Rational) : (2 * y - x) + (1 / 2) * (x - (2 * y - x)) = y := by
    calc
      _ = (2 * y - x) - ((1 / 2 : Rational) * 2) * (y - x) := by ring1
      _ = y := by rw [half]; ring1
  have diagonal : Affine.line e (f - e) (1 / 2) = c := by
    apply Gaussian.Basic.ext <;>
      simp only [Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;>
      dsimp only [a, b, c, d, e, f]
    · calc
        _ = (2 * box.xUpper - box.xLower) + (1 / 2) *
            (box.xLower - (2 * box.xUpper - box.xLower)) := by ring1
        _ = _ := backward _ _
    · calc
        _ = box.yLower + (1 / 2) * (2 * box.yUpper - box.yLower - box.yLower) := by ring1
        _ = _ := forward _ _
  have bottom : Affine.line a (e - a) (1 / 2) = b := by
    apply Gaussian.Basic.ext <;>
      simp only [Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;>
      dsimp only [a, b, c, d, e, f]
    · calc
        _ = box.xLower + (1 / 2) * (2 * box.xUpper - box.xLower - box.xLower) := by ring1
        _ = _ := forward _ _
    · ring1
  have left : Affine.line f (a - f) (1 / 2) = d := by
    apply Gaussian.Basic.ext <;>
      simp only [Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;>
      dsimp only [a, b, c, d, e, f]
    · ring1
    · calc
        _ = (2 * box.yUpper - box.yLower) + (1 / 2) *
            (box.yLower - (2 * box.yUpper - box.yLower)) := by ring1
        _ = _ := backward _ _
  have ain : box.Contains a := ⟨Basic.le_refl _, box.x_valid, Basic.le_refl _, box.y_valid⟩
  have bin : box.Contains b := ⟨box.x_valid, Basic.le_refl _, Basic.le_refl _, box.y_valid⟩
  have cin : box.Contains c := ⟨box.x_valid, Basic.le_refl _, box.y_valid, Basic.le_refl _⟩
  have din : box.Contains d := ⟨Basic.le_refl _, box.x_valid, box.y_valid, Basic.le_refl _⟩
  have beyondX : box.xUpper ≤ e.re := by
    have h := Arithmetic.add_le_add_direct (Basic.le_refl box.xUpper)
      (Arithmetic.sub_nonneg_direct box.x_valid)
    change box.xUpper + 0 ≤ box.xUpper + (box.xUpper - box.xLower) at h
    calc
      _ = box.xUpper + 0 := by ring1
      _ ≤ box.xUpper + (box.xUpper - box.xLower) := h
      _ = e.re := by change _ = 2 * box.xUpper - box.xLower; ring1
  have beyondY : box.yUpper ≤ f.im := by
    have h := Arithmetic.add_le_add_direct (Basic.le_refl box.yUpper)
      (Arithmetic.sub_nonneg_direct box.y_valid)
    change box.yUpper + 0 ≤ box.yUpper + (box.yUpper - box.yLower) at h
    calc
      _ = box.yUpper + 0 := by ring1
      _ ≤ box.yUpper + (box.yUpper - box.yLower) := h
      _ = f.im := by change _ = 2 * box.yUpper - box.yLower; ring1
  have xoutside (point : Canonical) (bound : box.xUpper ≤ point.re) :
      0 ≤ AffineCut.reading false (ClippedTriangle.lineStart .x box.xUpper)
        (ClippedTriangle.lineEnd .x box.xUpper) point := by
    have reversed := AffineCut.reading_opposite true (ClippedTriangle.lineStart .x box.xUpper)
      (ClippedTriangle.lineEnd .x box.xUpper) point
    change AffineCut.reading false _ _ _ = -AffineCut.reading true _ _ _ at reversed
    rw [reversed, ClippedTriangle.reading_axis]
    have eq : -(box.xUpper - point.re) = point.re - box.xUpper := by ring1
    rw [eq]
    exact Arithmetic.sub_nonneg_direct bound
  have youtside (point : Canonical) (bound : box.yUpper ≤ point.im) :
      0 ≤ AffineCut.reading false (ClippedTriangle.lineStart .y box.yUpper)
        (ClippedTriangle.lineEnd .y box.yUpper) point := by
    have reversed := AffineCut.reading_opposite true (ClippedTriangle.lineStart .y box.yUpper)
      (ClippedTriangle.lineEnd .y box.yUpper) point
    change AffineCut.reading false _ _ _ = -AffineCut.reading true _ _ _ at reversed
    rw [reversed, ClippedTriangle.reading_axis]
    have eq : -(box.yUpper - point.im) = point.im - box.yUpper := by ring1
    rw [eq]
    exact Arithmetic.sub_nonneg_direct bound
  have exteriorX : cellArea box ⟨b, e, c⟩ = 0 := by
    apply cellArea_zero_of_separated box _ .x box.xUpper true (List.Mem.tail _ (List.Mem.head _))
    exact ⟨xoutside b (Basic.le_refl _), xoutside e beyondX, xoutside c (Basic.le_refl _)⟩
  have exteriorY : cellArea box ⟨f, d, c⟩ = 0 := by
    apply cellArea_zero_of_separated box _ .y box.yUpper true
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    exact ⟨youtside f beyondY, youtside d (Basic.le_refl _), youtside c (Basic.le_refl _)⟩
  have decomposition := cellArea_midpoint_decomposition box a b c d e f diagonal bottom left
  rw [cellArea_of_triangle_contained box ⟨a, b, c⟩ ain bin cin,
    cellArea_of_triangle_contained box ⟨a, c, d⟩ ain cin din, exteriorX, exteriorY] at decomposition
  have halfInv : (2 : Rational)⁻¹ * 2 = 1 := by decide
  have reverse_mid (p q r : Canonical) (mid : Affine.line p (q - p) (1 / 2) = r) :
      Affine.line q (p - q) (1 / 2) = r := by
    rw [Affine.line_reverse]
    have complement : 1 - (1 / 2 : Rational) = 1 / 2 := by decide
    rw [complement]
    exact mid
  have reverseX : cellArea box ⟨e, b, c⟩ = 0 := by
    apply cellArea_zero_of_separated box _ .x box.xUpper true (List.Mem.tail _ (List.Mem.head _))
    exact ⟨xoutside e beyondX, xoutside b (Basic.le_refl _), xoutside c (Basic.le_refl _)⟩
  have reverseY : cellArea box ⟨d, f, c⟩ = 0 := by
    apply cellArea_zero_of_separated box _ .y box.yUpper true
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    exact ⟨youtside d (Basic.le_refl _), youtside f beyondY, youtside c (Basic.le_refl _)⟩
  have reversed := cellArea_midpoint_decomposition box a d c b f e
    (reverse_mid e f c diagonal) (reverse_mid f a d left) (reverse_mid a e b bottom)
  rw [cellArea_of_triangle_contained box ⟨a, d, c⟩ ain din cin,
    cellArea_of_triangle_contained box ⟨a, c, b⟩ ain cin bin, reverseY, reverseX] at reversed
  constructor
  · change cellArea box ⟨a, e, f⟩ = _
    rw [decomposition]
    dsimp only [coordinateTriangleArea, a, b, c, d]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = ((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) * ((2 : Rational)⁻¹ * 2) := by ring1
      _ = _ := by rw [halfInv]; ring1
  · change cellArea box ⟨a, f, e⟩ = _
    rw [reversed]
    dsimp only [coordinateTriangleArea, a, b, c, d]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    calc
      _ = -(((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) * ((2 : Rational)⁻¹ * 2)) := by ring1
      _ = _ := by rw [halfInv]; ring1

/-- A containing axis triangle cuts to the original rectangle's exact signed area.

Its right-angle vertex is the lower-left box corner and its two other vertices
lie at twice the box width and height. Its hypotenuse touches the upper-right
corner. All original cuts and their independently retained fans are used;
collapsed boxes and coincident vertices are admitted.
-/
theorem cellArea_doubled_corner (box : Box) :
    cellArea box ⟨⟨box.xLower, box.yLower⟩, ⟨2 * box.xUpper - box.xLower, box.yLower⟩,
      ⟨box.xLower, 2 * box.yUpper - box.yLower⟩⟩ =
      (box.xUpper - box.xLower) * (box.yUpper - box.yLower) :=
  (cellArea_doubled_corner_both box).1

/-- Reversing the same doubled-corner triangle negates the exact box area. -/
theorem cellArea_doubled_corner_reverse (box : Box) :
    cellArea box ⟨⟨box.xLower, box.yLower⟩, ⟨box.xLower, 2 * box.yUpper - box.yLower⟩,
      ⟨2 * box.xUpper - box.xLower, box.yLower⟩⟩ =
      -((box.xUpper - box.xLower) * (box.yUpper - box.yLower)) :=
  (cellArea_doubled_corner_both box).2

/-- The actual cut reading is unchanged by cyclic presentation of a face. -/
private theorem cellArea_cycle (box : Box) {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : BoxRefinement.CyclicFace face a b c) : cellArea box face = cellArea box ⟨a, b, c⟩ := by
  rcases cycle with same | same | same
  · cases same; rfl
  · cases same
    exact continuationReading_rotate_one (boxCuts box) ⟨a, b, c⟩
  · cases same
    exact (continuationReading_rotate_one (boxCuts box) ⟨b, c, a⟩).trans
      (continuationReading_rotate_one (boxCuts box) ⟨a, b, c⟩)

/-- Convert a retained bounded affine point to the coordinate line used by the cuts. -/
private theorem line_of_point (a b middle : Canonical) (time : Rational)
    (reading : Affine.affineCombination (1 - time) (ClippedTriangle.toPoint a) time
      (ClippedTriangle.toPoint b) = ClippedTriangle.toPoint middle) :
    Affine.line a (b - a) time = middle := by
  apply Gaussian.Basic.ext
  · have x := congrArg Point.x reading
    dsimp only [Affine.affineCombination, ClippedTriangle.toPoint] at x
    simp only [Affine.line, Gaussian.Basic.add_re, Gaussian.Basic.sub_re,
      Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Cast.ofCoordinate_re,
      Gaussian.Cast.ofCoordinate_im]
    calc
      _ = (1 - time) * a.re + time * b.re := by ring1
      _ = _ := x
  · have y := congrArg Point.y reading
    dsimp only [Affine.affineCombination, ClippedTriangle.toPoint] at y
    simp only [Affine.line, Gaussian.Basic.add_im, Gaussian.Basic.sub_re,
      Gaussian.Basic.sub_im, Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re,
      Gaussian.Cast.ofCoordinate_im]
    calc
      _ = (1 - time) * a.im + time * b.im := by ring1
      _ = _ := y

/-- The retained crossing preserves the two actual four-cut face readings. -/
theorem cellArea_diagonal_flip (box : Box) {a b c d : Canonical}
    (crossing : BoxRefinement.DiagonalCrossing a b c d) :
    cellArea box ⟨a, b, c⟩ + cellArea box ⟨a, c, d⟩ =
      cellArea box ⟨a, b, d⟩ + cellArea box ⟨b, c, d⟩ := by
  have first := line_of_point a c crossing.crossing crossing.firstTime crossing.first_eq.symm
  have second := line_of_point b d crossing.crossing crossing.secondTime crossing.second_eq.symm
  exact continuationReading_diagonal_flip_of_subdivision (boxCuts box)
    (continuationReading_subdivide (boxCuts box)) a b c d crossing.firstTime crossing.secondTime
    crossing.firstLower crossing.firstUpper crossing.secondLower crossing.secondUpper (first.trans second.symm)

/-- A four-point geometric alternative gives the actual clipped fan identity.

The alternatives retain either closed-triangle membership for one original
point or a bounded crossing of one of the three original pairings. No
orientation, strictness or distinctness is assumed.
-/
theorem cellArea_reanchor_of_four_point_alternative (box : Box) (o a b c : Canonical)
    (alternative :
      LiesOnTriangle (ClippedTriangle.toPoint o) (ClippedTriangle.toPoint a)
          (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c) ∨
      LiesOnTriangle (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint o)
          (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c) ∨
      LiesOnTriangle (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint o)
          (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c) ∨
      LiesOnTriangle (ClippedTriangle.toPoint c) (ClippedTriangle.toPoint o)
          (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b) ∨
      Nonempty (BoxRefinement.DiagonalCrossing o a b c) ∨
      Nonempty (BoxRefinement.DiagonalCrossing o a c b) ∨
      Nonempty (BoxRefinement.DiagonalCrossing o b a c)) :
    cellArea box ⟨o, a, b⟩ + cellArea box ⟨o, b, c⟩ + cellArea box ⟨o, c, a⟩ =
      cellArea box ⟨a, b, c⟩ := by
  let defect (p q r s : Canonical) : Rational :=
    cellArea box ⟨p, q, r⟩ + cellArea box ⟨p, r, s⟩ +
      cellArea box ⟨p, s, q⟩ - cellArea box ⟨q, r, s⟩
  have turn (p q r : Canonical) : cellArea box ⟨q, r, p⟩ = cellArea box ⟨p, q, r⟩ :=
    continuationReading_rotate_one (boxCuts box) ⟨p, q, r⟩
  have swapFirst (p q r : Canonical) : cellArea box ⟨q, p, r⟩ = -cellArea box ⟨p, q, r⟩ :=
    (turn q p r).symm.trans (cellArea_reverse box p q r)
  have swap01 (p q r s : Canonical) : defect q p r s = -defect p q r s := by
    dsimp only [defect]
    rw [swapFirst p q r, turn p q s, cellArea_reverse box p q s]
    ring1
  have swap12 (p q r s : Canonical) : defect p r q s = -defect p q r s := by
    dsimp only [defect]
    rw [cellArea_reverse box p q r, cellArea_reverse box p r s, swapFirst q r s,
      cellArea_reverse box p q s]
    ring1
  have swap23 (p q r s : Canonical) : defect p q s r = -defect p q r s := by
    dsimp only [defect]
    rw [cellArea_reverse box p r s, cellArea_reverse box p q r, cellArea_reverse box q r s,
      cellArea_reverse box p q s]
    ring1
  have cycle (p q r s : Canonical) : defect p s q r = defect p q r s := by
    dsimp only [defect]
    rw [turn s q r]
    ring1
  have zeroOfMember (p q r s : Canonical)
      (inside : LiesOnTriangle (ClippedTriangle.toPoint p) (ClippedTriangle.toPoint q)
        (ClippedTriangle.toPoint r) (ClippedTriangle.toPoint s)) : defect p q r s = 0 := by
    have result := cellArea_reanchor_of_member box p q r s inside
    dsimp only [defect]
    rw [result]
    ring1
  have zeroOfCrossing (p q r s : Canonical) (crossing : BoxRefinement.DiagonalCrossing p q r s) :
      defect p q r s = 0 := by
    have flip := cellArea_diagonal_flip box crossing
    dsimp only [defect]
    rw [cellArea_reverse box p q s]
    calc
      _ = (cellArea box ⟨p, q, r⟩ + cellArea box ⟨p, r, s⟩) -
          (cellArea box ⟨p, q, s⟩ + cellArea box ⟨q, r, s⟩) := by ring1
      _ = 0 := by rw [flip]; ring1
  have negZero (value : Rational) (zero : -value = 0) : value = 0 := by
    calc
      value = -(-value) := by ring1
      _ = 0 := by rw [zero]; ring1
  have zero : defect o a b c = 0 := by
    rcases alternative with h | h | h | h | h | h | h
    · exact zeroOfMember o a b c h
    · have result := zeroOfMember a o b c h
      rw [swap01 o a b c] at result
      exact negZero _ result
    · have result := zeroOfMember b o a c h
      rw [swap01 o b a c, swap12 o a b c] at result
      exact negZero _ (negZero _ result)
    · have result := zeroOfMember c o a b h
      rw [swap01 o c a b, cycle o a b c] at result
      exact negZero _ result
    · obtain ⟨crossing⟩ := h
      exact zeroOfCrossing o a b c crossing
    · obtain ⟨crossing⟩ := h
      have result := zeroOfCrossing o a c b crossing
      rw [swap23 o a b c] at result
      exact negZero _ result
    · obtain ⟨crossing⟩ := h
      have result := zeroOfCrossing o b a c crossing
      rw [swap12 o a b c] at result
      exact negZero _ result
  change cellArea box ⟨o, a, b⟩ + cellArea box ⟨o, b, c⟩ + cellArea box ⟨o, c, a⟩ -
    cellArea box ⟨a, b, c⟩ = 0 at zero
  calc
    _ = (cellArea box ⟨o, a, b⟩ + cellArea box ⟨o, b, c⟩ + cellArea box ⟨o, c, a⟩ -
      cellArea box ⟨a, b, c⟩) + cellArea box ⟨a, b, c⟩ := by ring1
    _ = _ := by rw [zero]; ring1

/-- Reorder the four-point classification to the fan's original occurrences. -/
private theorem four_point_alternative (o a b c : Canonical) :
    LiesOnTriangle (ClippedTriangle.toPoint o) (ClippedTriangle.toPoint a)
        (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c) ∨
    LiesOnTriangle (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint o)
        (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c) ∨
    LiesOnTriangle (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint o)
        (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c) ∨
    LiesOnTriangle (ClippedTriangle.toPoint c) (ClippedTriangle.toPoint o)
        (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b) ∨
    Nonempty (BoxRefinement.DiagonalCrossing o a b c) ∨
    Nonempty (BoxRefinement.DiagonalCrossing o a c b) ∨
    Nonempty (BoxRefinement.DiagonalCrossing o b a c) := by
  rcases BoxRefinement.fourPoint o a b c with h | h | h | h | h | h | h
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inl h.rotate
  · exact .inr (.inl h.rotate)
  · exact .inr (.inr (.inl h.rotate))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))

/-- Reanchoring any four original coordinates preserves the actual clipped reading.

The identity holds for every box and all rational coordinates, including reversed,
collinear and coincident configurations. Each occurrence uses the original cuts.
-/
theorem cellArea_reanchor (box : Box) (o a b c : Canonical) :
    cellArea box ⟨o, a, b⟩ + cellArea box ⟨o, b, c⟩ + cellArea box ⟨o, c, a⟩ =
      cellArea box ⟨a, b, c⟩ :=
  cellArea_reanchor_of_four_point_alternative box o a b c (four_point_alternative o a b c)

/-- The two ordered children of an actual bounded edge insertion retain the cut reading. -/
private theorem cellArea_edge (box : Box) (a b c middle : Canonical) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1)
    (reading : Affine.affineCombination (1 - time) (ClippedTriangle.toPoint a) time
      (ClippedTriangle.toPoint b) = ClippedTriangle.toPoint middle) :
    cellArea box ⟨a, b, c⟩ = cellArea box ⟨a, middle, c⟩ + cellArea box ⟨middle, b, c⟩ := by
  have split := continuationReading_subdivide (boxCuts box) a b c time lower upper
  rw [line_of_point a b middle time reading] at split
  exact split

attribute [local irreducible] continueCuts boxCuts CoordinateFan.areaSum in
/-- Each retained insertion preserves the actual cut reading of its parent occurrence.

Edge positions retain their bounded parameters and interior positions use their
original positive barycentric witness. The ordered children include endpoint ties.
-/
theorem cellArea_children (box : Box) (parent : CoordinateTriangle) (inserted : Canonical)
    (position : BoxRefinement.Insertion (ClippedTriangle.toPoint inserted)
      (ClippedTriangle.toPoint parent.first) (ClippedTriangle.toPoint parent.second)
      (ClippedTriangle.toPoint parent.third)) :
    cellArea box parent = CoordinateFan.areaSum
      (continueCuts (boxCuts box) (BoxRefinement.children parent inserted position)) := by
  have turn (a b c : Canonical) : cellArea box ⟨b, c, a⟩ = cellArea box ⟨a, b, c⟩ :=
    continuationReading_rotate_one (boxCuts box) ⟨a, b, c⟩
  cases position with
  | secondThird time lower upper reading =>
      have edge := cellArea_edge box parent.second parent.third parent.first inserted time lower upper reading
      rw [turn] at edge
      change cellArea box parent = CoordinateFan.areaSum (continueCuts (boxCuts box)
        ([⟨parent.second, inserted, parent.first⟩] ++ [⟨inserted, parent.third, parent.first⟩]))
      rw [continueCuts_area_append]
      exact edge
  | thirdFirst time lower upper reading =>
      have edge := cellArea_edge box parent.third parent.first parent.second inserted time lower upper reading
      have rotate := (turn parent.second parent.third parent.first).trans
        (turn parent.first parent.second parent.third)
      rw [rotate] at edge
      change cellArea box parent = CoordinateFan.areaSum (continueCuts (boxCuts box)
        ([⟨parent.third, inserted, parent.second⟩] ++ [⟨inserted, parent.first, parent.second⟩]))
      rw [continueCuts_area_append]
      exact edge
  | firstSecond time lower upper reading =>
      change cellArea box parent = CoordinateFan.areaSum (continueCuts (boxCuts box)
        ([⟨parent.first, inserted, parent.third⟩] ++ [⟨inserted, parent.second, parent.third⟩]))
      rw [continueCuts_area_append]
      exact cellArea_edge box parent.first parent.second parent.third inserted time lower upper reading
  | interior value reading =>
      have member := value.contains
      rw [reading] at member
      have star := cellArea_star_of_member box parent.first parent.second parent.third inserted member
      change cellArea box parent = CoordinateFan.areaSum (continueCuts (boxCuts box)
        ([⟨parent.first, parent.second, inserted⟩] ++
          ([⟨parent.second, parent.third, inserted⟩] ++ [⟨parent.third, parent.first, inserted⟩])))
      rw [continueCuts_area_append, continueCuts_area_append]
      change cellArea box parent = cellArea box ⟨parent.first, parent.second, inserted⟩ +
        (cellArea box ⟨parent.second, parent.third, inserted⟩ +
          cellArea box ⟨parent.third, parent.first, inserted⟩)
      exact star.trans (by ring1)

/-- A single retained occurrence contributes its own continued reading. -/
private theorem cellArea_cons (box : Box) (face : CoordinateTriangle) (rest : List CoordinateTriangle) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) (face :: rest)) =
      cellArea box face + CoordinateFan.areaSum (continueCuts (boxCuts box) rest) :=
  continueCuts_area_append (boxCuts box) [face] rest

/-- The four original fan occurrences have the two original diagonal readings.

The supplied geometric alternative applies to arbitrary four coordinates and
retains closed-triangle membership or a bounded crossing of original pairs.
The fan and both comparison triangles run the same actual box cuts separately.
-/
theorem cellArea_four_vertex_fan_of_alternative (box : Box) (o a b c d : Point Rational)
    (alternative : ∀ p q r s : Canonical,
      LiesOnTriangle (ClippedTriangle.toPoint p) (ClippedTriangle.toPoint q)
          (ClippedTriangle.toPoint r) (ClippedTriangle.toPoint s) ∨
      LiesOnTriangle (ClippedTriangle.toPoint q) (ClippedTriangle.toPoint p)
          (ClippedTriangle.toPoint r) (ClippedTriangle.toPoint s) ∨
      LiesOnTriangle (ClippedTriangle.toPoint r) (ClippedTriangle.toPoint p)
          (ClippedTriangle.toPoint q) (ClippedTriangle.toPoint s) ∨
      LiesOnTriangle (ClippedTriangle.toPoint s) (ClippedTriangle.toPoint p)
          (ClippedTriangle.toPoint q) (ClippedTriangle.toPoint r) ∨
      Nonempty (BoxRefinement.DiagonalCrossing p q r s) ∨
      Nonempty (BoxRefinement.DiagonalCrossing p q s r) ∨
      Nonempty (BoxRefinement.DiagonalCrossing p r q s)) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) (CoordinateFan.triangles o [a, b, c, d])) =
      cellArea box (CoordinateFan.triangle a b c) + cellArea box (CoordinateFan.triangle a c d) := by
  let p := CoordinateFan.coordinate o
  let q := CoordinateFan.coordinate a
  let r := CoordinateFan.coordinate b
  let s := CoordinateFan.coordinate c
  let t := CoordinateFan.coordinate d
  have first := cellArea_reanchor_of_four_point_alternative box p q r s (alternative p q r s)
  have second := cellArea_reanchor_of_four_point_alternative box p q s t (alternative p q s t)
  have reverse := cellArea_reverse box p q s
  change CoordinateFan.areaSum (continueCuts (boxCuts box)
    [⟨p, q, r⟩, ⟨p, r, s⟩, ⟨p, s, t⟩, ⟨p, t, q⟩]) =
      cellArea box ⟨q, r, s⟩ + cellArea box ⟨q, s, t⟩
  rw [cellArea_cons, cellArea_cons, cellArea_cons, cellArea_cons, continueCuts_nil]
  change cellArea box ⟨p, q, r⟩ + (cellArea box ⟨p, r, s⟩ +
    (cellArea box ⟨p, s, t⟩ + (cellArea box ⟨p, t, q⟩ + 0))) = _
  calc
    _ = (cellArea box ⟨p, q, r⟩ + cellArea box ⟨p, r, s⟩ + cellArea box ⟨p, s, q⟩) +
        (cellArea box ⟨p, q, s⟩ + cellArea box ⟨p, s, t⟩ + cellArea box ⟨p, t, q⟩) := by
      rw [reverse]
      ring1
    _ = _ := by rw [first, second]

/-- The four original fan occurrences retain the two original diagonal readings.

The ordered vertices and each separately clipped occurrence are retained, without
any crossing, orientation or nondegeneracy hypothesis.
-/
theorem cellArea_four_vertex_fan (box : Box) (o a b c d : Point Rational) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) (CoordinateFan.triangles o [a, b, c, d])) =
      cellArea box (CoordinateFan.triangle a b c) + cellArea box (CoordinateFan.triangle a c d) :=
  cellArea_four_vertex_fan_of_alternative box o a b c d four_point_alternative

/-- Replace one ordered occurrence by children with the same actual cut reading. -/
private theorem cellArea_replace (box : Box) (before after children : List CoordinateTriangle)
    (parent : CoordinateTriangle)
    (same : cellArea box parent = CoordinateFan.areaSum (continueCuts (boxCuts box) children)) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) (before ++ parent :: after)) =
      CoordinateFan.areaSum (continueCuts (boxCuts box) (before ++ (children ++ after))) := by
  rw [continueCuts_area_append (boxCuts box) before (parent :: after),
    continueCuts_area_append (boxCuts box) before (children ++ after),
    continueCuts_area_append (boxCuts box) children after, cellArea_cons, same]

/-- Replace two ordered occurrences with an equal-reading diagonal pair. -/
private theorem cellArea_replace_pair (box : Box) (before between after : List CoordinateTriangle)
    (left right newLeft newRight : CoordinateTriangle)
    (same : cellArea box left + cellArea box right = cellArea box newLeft + cellArea box newRight) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) (before ++ (left :: (between ++ right :: after)))) =
      CoordinateFan.areaSum (continueCuts (boxCuts box) (before ++ (newLeft :: (between ++ newRight :: after)))) := by
  rw [continueCuts_area_append (boxCuts box) before (left :: (between ++ right :: after)),
    continueCuts_area_append (boxCuts box) before (newLeft :: (between ++ newRight :: after)),
    cellArea_cons box left, cellArea_cons box newLeft,
    continueCuts_area_append (boxCuts box) between (right :: after),
    continueCuts_area_append (boxCuts box) between (newRight :: after),
    cellArea_cons box right, cellArea_cons box newRight]
  calc
    _ = (cellArea box left + cellArea box right) +
      (CoordinateFan.areaSum (continueCuts (boxCuts box) before) +
        CoordinateFan.areaSum (continueCuts (boxCuts box) between) +
        CoordinateFan.areaSum (continueCuts (boxCuts box) after)) := by ring1
    _ = (cellArea box newLeft + cellArea box newRight) +
      (CoordinateFan.areaSum (continueCuts (boxCuts box) before) +
        CoordinateFan.areaSum (continueCuts (boxCuts box) between) +
        CoordinateFan.areaSum (continueCuts (boxCuts box) after)) := by rw [same]
    _ = _ := by ring1

/-- Ordered insertion, cyclic presentation and flip steps preserve the original actual four-cut reading.

Each step consumes its retained insertion or common diagonal crossing, and
cuts every resulting occurrence with the same original box. The proof makes no
claim that the refinement is conforming or recovers the box edges.
-/
theorem cellArea_refinement (box : Box) {original : CoordinateTriangle} {faces : List CoordinateTriangle}
    (refinement : BoxRefinement.Refinement original faces) :
    CoordinateFan.areaSum (continueCuts (boxCuts box) faces) = cellArea box original := by
  induction refinement with
  | original => rfl
  | insert before after parent inserted position previous ih =>
      exact (cellArea_replace box before after _ parent (cellArea_children box parent inserted position)).symm.trans ih
  | cyclic before after a b c old new first second previous ih =>
      have same : cellArea box old = cellArea box new :=
        (cellArea_cycle box first).trans (cellArea_cycle box second).symm
      exact (cellArea_replace box before after [new] old same).symm.trans ih
  | flip before between after left right newLeft newRight step previous ih =>
      have pair : cellArea box left + cellArea box right = cellArea box newLeft + cellArea box newRight := by
        rw [cellArea_cycle box step.first, cellArea_cycle box step.second, cellArea_cycle box step.newFirst,
          cellArea_cycle box step.newSecond]
        exact cellArea_diagonal_flip box step.crossing
      exact (cellArea_replace_pair box before between after left right newLeft newRight pair).symm.trans ih

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
