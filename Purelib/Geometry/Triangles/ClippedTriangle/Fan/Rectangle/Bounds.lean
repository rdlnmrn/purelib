module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Provenance
public import Purelib.Geometry.Triangles.Containment
import Purelib.Geometry.Triangles.BoxArea
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Support and area bounds for a rectangular clip

The box bounds and the original triangle use the actual selected
occurrences of the four cuts.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open ClippedTriangle

/-- A selected cut bounds every final occurrence after the later cuts. -/
private theorem continuation_in_selected_cut
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangles : List CoordinateTriangle) (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool)
    (member : (axis, cut, side) ∈ steps) :
    ∀ triangle ∈ continueCuts steps triangles,
      AffineCut.InHalf side (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle := by
  induction steps generalizing triangles with
  | nil => nomatch member
  | cons step rest ih =>
      cases member with
      | head =>
          exact continueCuts_preserve_half rest _ side (ClippedTriangle.lineStart axis cut)
            (ClippedTriangle.lineEnd axis cut) (selectedTriangles_current_half side (cutAll axis cut triangles))
      | tail _ member =>
          rcases step with ⟨earlierAxis, earlierCut, earlierSide⟩
          exact ih _ member

/-- Four original selected half-planes give the original box bounds on one point. -/
private theorem box_contains_of_readings (box : Box) (point : Canonical)
    (xl : 0 ≤ AffineCut.reading false (ClippedTriangle.lineStart .x box.xLower)
      (ClippedTriangle.lineEnd .x box.xLower) point)
    (xu : 0 ≤ AffineCut.reading true (ClippedTriangle.lineStart .x box.xUpper)
      (ClippedTriangle.lineEnd .x box.xUpper) point)
    (yl : 0 ≤ AffineCut.reading false (ClippedTriangle.lineStart .y box.yLower)
      (ClippedTriangle.lineEnd .y box.yLower) point)
    (yu : 0 ≤ AffineCut.reading true (ClippedTriangle.lineStart .y box.yUpper)
      (ClippedTriangle.lineEnd .y box.yUpper) point) : box.Contains point := by
  have xReverse := AffineCut.reading_opposite true (ClippedTriangle.lineStart .x box.xLower)
    (ClippedTriangle.lineEnd .x box.xLower) point
  have yReverse := AffineCut.reading_opposite true (ClippedTriangle.lineStart .y box.yLower)
    (ClippedTriangle.lineEnd .y box.yLower) point
  change AffineCut.reading false _ _ _ = -AffineCut.reading true _ _ _ at xReverse yReverse
  rw [xReverse, ClippedTriangle.reading_axis] at xl
  rw [yReverse, ClippedTriangle.reading_axis] at yl
  rw [ClippedTriangle.reading_axis] at xu yu
  have xEq : -(box.xLower - point.re) = point.re - box.xLower := by ring1
  have yEq : -(box.yLower - point.im) = point.im - box.yLower := by ring1
  rw [xEq] at xl
  rw [yEq] at yl
  exact ⟨Arithmetic.le_of_sub_nonneg_direct xl, Arithmetic.le_of_sub_nonneg_direct xu,
    Arithmetic.le_of_sub_nonneg_direct yl, Arithmetic.le_of_sub_nonneg_direct yu⟩

/-- Every final fan occurrence has all three vertices in the original closed box.

Each bound follows from the corresponding original cut, preserved through the
later actual cuts and their retained fan occurrences.
-/
theorem boxCuts_vertices_contained (box : Box) (original : CoordinateTriangle)
    (triangle : CoordinateTriangle) (member : triangle ∈ continueCuts (boxCuts box) [original]) :
    box.Contains triangle.first ∧ box.Contains triangle.second ∧ box.Contains triangle.third := by
  have xl := continuation_in_selected_cut (boxCuts box) [original] .x box.xLower false
    (List.Mem.head _) triangle member
  have xu := continuation_in_selected_cut (boxCuts box) [original] .x box.xUpper true
    (List.Mem.tail _ (List.Mem.head _)) triangle member
  have yl := continuation_in_selected_cut (boxCuts box) [original] .y box.yLower false
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) triangle member
  have yu := continuation_in_selected_cut (boxCuts box) [original] .y box.yUpper true
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) triangle member
  exact ⟨box_contains_of_readings box triangle.first xl.1 xu.1 yl.1 yu.1,
    box_contains_of_readings box triangle.second xl.2.1 xu.2.1 yl.2.1 yu.2.1,
    box_contains_of_readings box triangle.third xl.2.2 xu.2.2 yl.2.2 yu.2.2⟩

/-- Four cuts of a single original face produce at most 256 selected occurrences. -/
private theorem boxCuts_length (box : Box) (face : CoordinateTriangle) :
    (continueCuts (boxCuts box) [face]).length ≤ 256 := by
  let first := selectedTriangles false (cutAll .x box.xLower [face])
  let second := selectedTriangles true (cutAll .x box.xUpper first)
  let third := selectedTriangles false (cutAll .y box.yLower second)
  have h1 := selectedTriangles_length false (cutAll .x box.xLower [face])
  have h2 := selectedTriangles_length true (cutAll .x box.xUpper first)
  have h3 := selectedTriangles_length false (cutAll .y box.yLower second)
  have h4 := selectedTriangles_length true (cutAll .y box.yUpper third)
  change first.length ≤ 4 * 1 at h1
  change second.length ≤ 4 * first.length at h2
  change third.length ≤ 4 * second.length at h3
  change (continueCuts (boxCuts box) [face]).length ≤ 4 * third.length at h4
  omega0

/-- The signed area of an ordered fan is bounded by its number of occurrences. -/
private theorem fan_abs_le (triangles : List CoordinateTriangle) (bound : Rational)
    (each : ∀ triangle ∈ triangles,
      Fraction.abs (coordinateTriangleArea triangle.first triangle.second triangle.third) ≤ bound) :
    Fraction.abs (CoordinateFan.areaSum triangles) ≤ (triangles.length : Rational) * bound := by
  induction triangles with
  | nil =>
      change Fraction.abs (0 : Rational) ≤ (0 : Rational) * bound
      rw [Bounds.Abs.abs_of_nonnegative (by decide)]
      exact le_of_eq (by ring1)
  | cons head tail ih =>
      change Fraction.abs (coordinateTriangleArea head.first head.second head.third +
        CoordinateFan.areaSum tail) ≤ ((tail.length + 1 : Nat) : Rational) * bound
      have rest := ih (fun t mem => each t (List.mem_cons_of_mem head mem))
      have step := (Bounds.Abs.abs_add_le_direct _ _).trans
        (Arithmetic.add_le_add_direct (each head List.mem_cons_self) rest)
      apply step.trans_eq
      rw [Fraction.Cast.natCast_add_direct, Nat.cast_one]
      ring1

/-- A closed rectangle and original closed triangle with no common point have zero signed clip area.

An actual retained descendant would supply its first corner in both original sets.
This also covers collapsed boxes and degenerate original triangles.
-/
theorem cellArea_zero_of_disjoint_closed (box : Box) (original : CoordinateTriangle)
    (disjoint : ∀ point : Canonical, box.Contains point →
      ¬ LiesOnTriangle (toPoint point) (toPoint original.first) (toPoint original.second) (toPoint original.third)) :
    cellArea box original = 0 := by
  change CoordinateFan.areaSum (continueCuts [] (continueCuts (boxCuts box) [original])) = 0
  apply continueCuts_zero_area
  intro triangle member
  have boxCorners := boxCuts_vertices_contained box original triangle member
  have sourceCorners := continueCuts_original_corners (boxCuts box) original triangle member
  exact (disjoint triangle.first boxCorners.1 sourceCorners.1).elim

/-- The absolute signed clip area is at most 256 times the content of the original box.

Each actual selected fan occurrence has vertices in the same closed box and
has absolute area at most its content. Each of the original four cuts emits
at most four fan occurrences per input, including degenerate occurrences.
-/
theorem cellArea_abs_le_boxContent (box : Box) (original : CoordinateTriangle) :
    Fraction.abs (cellArea box original) ≤ 256 * Box.Content.boxContent box := by
  have pieces := fan_abs_le (continueCuts (boxCuts box) [original]) (Box.Content.boxContent box)
    (fun triangle member =>
      let inside := boxCuts_vertices_contained box original triangle member
      BoxArea.abs_coordinateTriangleArea_le box triangle.first triangle.second triangle.third
        inside.1 inside.2.1 inside.2.2)
  have count := Fraction.Cast.Order.natCast_le_direct (boxCuts_length box original)
  exact pieces.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct count (Box.Content.boxContent_nonneg box))

end Purelib.Geometry.Triangles.ClippedTriangle.Fan
