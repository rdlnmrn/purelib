module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.EdgeSubdivision
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Orientation of continued axis cuts

The diagonal comparison below retains the actual continuation on each fan
triangle, including endpoint coincidences.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Triangles
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- The two triangulations of a triangle truncated at two edges agree through any suffix.

Both cut points are retained as bounded affine points of their original edges.
The common diagonal point exists even when vertices or endpoints coincide.
-/
theorem continuationReading_truncated_flip
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (a b c : Canonical) (u v : Rational)
    (uLower : 0 ≤ u) (uUpper : u ≤ 1) (vLower : 0 ≤ v) (vUpper : v ≤ 1) :
    let p := Affine.line a (b - a) u
    let q := Affine.line a (c - a) v
    continuationReading steps ⟨p, b, c⟩ + continuationReading steps ⟨p, c, q⟩ =
      continuationReading steps ⟨p, b, q⟩ + continuationReading steps ⟨b, c, q⟩ := by
  let p := Affine.line a (b - a) u
  let q := Affine.line a (c - a) v
  have reverseLower : 0 ≤ 1 - u := Arithmetic.sub_nonneg_direct uUpper
  have reverseUpper : 1 - u ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct uLower 1).trans_eq (by ring1)
  obtain ⟨x, y, xLower, xUpper, yLower, yUpper, intersection⟩ :=
    truncatedTriangle_diagonal_point b a c v (1 - u) vLower vUpper reverseLower reverseUpper
  have pReverse : Affine.line b (a - b) (1 - u) = p := by
    rw [Affine.line_reverse]
    have double : 1 - (1 - u) = u := by ring1
    rw [double]
  change Affine.line q (b - q) x = Affine.line c (Affine.line b (a - b) (1 - u) - c) y at intersection
  rw [pReverse] at intersection
  have common : Affine.line p (c - p) (1 - y) = Affine.line b (q - b) (1 - x) := by
    exact (Affine.line_reverse p c y).symm.trans
      (intersection.symm.trans (Affine.line_reverse b q x))
  exact continuationReading_diagonal_flip_of_subdivision steps
    (continuationReading_subdivide steps) p b c q (1 - y) (1 - x)
    (Arithmetic.sub_nonneg_direct yUpper)
    ((Arithmetic.sub_le_sub_left_direct yLower 1).trans_eq (by ring1))
    (Arithmetic.sub_nonneg_direct xUpper)
    ((Arithmetic.sub_le_sub_left_direct xLower 1).trans_eq (by ring1)) common

/-- A negative apex reverses its independently constructed selected fans.

The two other vertices are on the nonnegative side, at least one strictly.
The suffix reversal hypothesis applies to the actual fan occurrences.
-/
private theorem continuationReading_reverse_first_negative
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (reverse : ∀ a b c : Canonical,
      continuationReading steps ⟨a, c, b⟩ = -continuationReading steps ⟨a, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical)
    (outside : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a < 0)
    (insideB : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b)
    (insideC : 0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c)
    (strict : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b ∨
      0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, c, b⟩ =
      -continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let u := AffineCut.fraction (AffineCut.reading false first last a) (AffineCut.reading false first last b)
  let v := AffineCut.fraction (AffineCut.reading false first last a) (AffineCut.reading false first last c)
  let p := Affine.line a (b - a) u
  let q := Affine.line a (c - a) v
  have readingFalse (point : Canonical) : AffineCut.reading false first last point =
      -AffineCut.level first last point := by
    have h := AffineCut.reading_opposite true first last point
    change AffineCut.reading false first last point = -AffineCut.reading true first last point at h
    rw [ClippedTriangle.reading_axis] at h
    cases axis with
    | x => rw [ClippedTriangle.level_x]; exact h
    | y => rw [ClippedTriangle.level_y]; exact h
  have aReading : 0 < AffineCut.reading false first last a := by
    rw [readingFalse]
    have h := Arithmetic.neg_lt_neg_direct outside
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have bReading : AffineCut.reading false first last b ≤ 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct insideB
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have cReading : AffineCut.reading false first last c ≤ 0 := by
    rw [readingFalse]
    have h := Arithmetic.neg_le_neg_direct insideC
    have z : -(0 : Rational) = 0 := by ring1
    rw [z] at h
    exact h
  have ub := AffineCut.fraction_bounds aReading bReading
  have vb := AffineCut.fraction_bounds aReading cReading
  have flip := continuationReading_truncated_flip steps a b c u v ub.1.le ub.2 vb.1.le vb.2
  have swapped : 0 < AffineCut.level first last c ∨ 0 < AffineCut.level first last b := strict.elim Or.inr Or.inl
  cases side with
  | true =>
      have forward := continuationReading_first_negative steps axis cut a b c outside insideB insideC strict
      have backward := continuationReading_first_negative steps axis cut a c b outside insideC insideB swapped
      change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
        continuationReading steps ⟨p, b, c⟩ + continuationReading steps ⟨p, c, q⟩ at forward
      change continuationReading ((axis, cut, true) :: steps) ⟨a, c, b⟩ =
        continuationReading steps ⟨q, c, b⟩ + continuationReading steps ⟨q, b, p⟩ at backward
      rw [backward, forward, reverse q b c, reverse q p b]
      have r1 := continuationReading_rotate_one steps ⟨b, c, q⟩
      have r2 := continuationReading_rotate_one steps ⟨p, b, q⟩
      change continuationReading steps ⟨c, q, b⟩ = _ at r1
      have r1' := (continuationReading_rotate_one steps ⟨c, q, b⟩).trans r1
      have r2' := (continuationReading_rotate_one steps ⟨b, q, p⟩).trans r2
      change continuationReading steps ⟨q, b, c⟩ = _ at r1'
      change continuationReading steps ⟨q, p, b⟩ = _ at r2'
      rw [r1', r2']
      rw [flip]
      ring1
  | false =>
      have forward := continuationReading_first_negative_small steps axis cut a b c outside insideB insideC strict
      have backward := continuationReading_first_negative_small steps axis cut a c b outside insideC insideB swapped
      change continuationReading ((axis, cut, false) :: steps) ⟨a, b, c⟩ =
        continuationReading steps ⟨a, p, q⟩ at forward
      change continuationReading ((axis, cut, false) :: steps) ⟨a, c, b⟩ =
        continuationReading steps ⟨a, q, p⟩ at backward
      rw [backward, forward]
      exact reverse a p q

/-- The two actual selected halves sum to the suffix reading of their original triangle. -/
private theorem continuationReading_halves
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (triangle : CoordinateTriangle) :
    continuationReading steps triangle =
      continuationReading ((axis, cut, true) :: steps) triangle +
        continuationReading ((axis, cut, false) :: steps) triangle := by
  have zero := continuationDefect_of_edgeSubdivision steps axis cut true (cutAll axis cut [triangle])
    (continuationReading_subdivide steps)
  change continuationReading steps triangle - continuationReading ((axis, cut, true) :: steps) triangle -
    continuationReading ((axis, cut, false) :: steps) triangle = 0 at zero
  calc
    _ = (continuationReading steps triangle - continuationReading ((axis, cut, true) :: steps) triangle -
      continuationReading ((axis, cut, false) :: steps) triangle) +
      continuationReading ((axis, cut, true) :: steps) triangle +
      continuationReading ((axis, cut, false) :: steps) triangle := by ring1
    _ = _ := by rw [zero]; ring1

/-- A positive apex reverses both independently constructed selected fans.

The other vertices lie strictly across the cut. The suffix hypothesis is used
on the original retained intersections, and conservation supplies the opposite side.
-/
private theorem continuationReading_reverse_first_positive
    (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (reverse : ∀ a b c : Canonical,
      continuationReading steps ⟨a, c, b⟩ = -continuationReading steps ⟨a, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (a b c : Canonical)
    (inside : 0 < AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) a)
    (outsideB : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) b < 0)
    (outsideC : AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) c < 0) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, c, b⟩ =
      -continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let p := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint first last true
    (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b))
  let q := ClippedTriangle.toCanonical (ClippedTriangle.crossingPoint first last true
    (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c))
  have forward := continuationReading_first_positive steps axis cut a b c inside outsideB outsideC
  have backward := continuationReading_first_positive steps axis cut a c b inside outsideC outsideB
  change continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ =
    continuationReading steps ⟨a, p, q⟩ at forward
  change continuationReading ((axis, cut, true) :: steps) ⟨a, c, b⟩ =
    continuationReading steps ⟨a, q, p⟩ at backward
  have positive : continuationReading ((axis, cut, true) :: steps) ⟨a, c, b⟩ =
      -continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ := by
    rw [backward, forward]
    exact reverse a p q
  cases side with
  | true => exact positive
  | false =>
      have firstHalf := continuationReading_halves steps axis cut ⟨a, b, c⟩
      have secondHalf := continuationReading_halves steps axis cut ⟨a, c, b⟩
      rw [reverse a b c, positive] at secondHalf
      rw [firstHalf] at secondHalf
      calc
        continuationReading ((axis, cut, false) :: steps) ⟨a, c, b⟩ =
            ((-continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ +
                continuationReading ((axis, cut, false) :: steps) ⟨a, c, b⟩) -
              -(continuationReading ((axis, cut, true) :: steps) ⟨a, b, c⟩ +
                continuationReading ((axis, cut, false) :: steps) ⟨a, b, c⟩)) -
              continuationReading ((axis, cut, false) :: steps) ⟨a, b, c⟩ := by ring1
        _ = _ := by rw [secondHalf]; ring1

/-- A reversal based at the second vertex transports to the original start. -/
private theorem reverse_rotate_second (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (a b c : Canonical)
    (h : continuationReading steps ⟨b, a, c⟩ = -continuationReading steps ⟨b, c, a⟩) :
    continuationReading steps ⟨a, c, b⟩ = -continuationReading steps ⟨a, b, c⟩ := by
  have f := continuationReading_rotate_one steps ⟨a, b, c⟩
  have r := continuationReading_rotate_one steps ⟨a, c, b⟩
  have r2 := continuationReading_rotate_one steps ⟨c, b, a⟩
  change continuationReading steps ⟨b, c, a⟩ = _ at f
  change continuationReading steps ⟨c, b, a⟩ = _ at r
  change continuationReading steps ⟨b, a, c⟩ = _ at r2
  rw [← r, ← r2, h, f]

/-- A reversal based at the third vertex transports to the original start. -/
private theorem reverse_rotate_third (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (a b c : Canonical)
    (h : continuationReading steps ⟨c, b, a⟩ = -continuationReading steps ⟨c, a, b⟩) :
    continuationReading steps ⟨a, c, b⟩ = -continuationReading steps ⟨a, b, c⟩ := by
  have f := continuationReading_rotate_one steps ⟨a, b, c⟩
  have f2 := continuationReading_rotate_one steps ⟨b, c, a⟩
  have r := continuationReading_rotate_one steps ⟨a, c, b⟩
  change continuationReading steps ⟨b, c, a⟩ = _ at f
  change continuationReading steps ⟨c, a, b⟩ = _ at f2
  change continuationReading steps ⟨c, b, a⟩ = _ at r
  rw [← r, h, f2, f]

/-- In a mixed triple, the two other readings include a strictly positive one. -/
private theorem mixed_positive (x y z : Rational) (xLower : x ≤ 0)
    (mixed : ¬ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0)) : 0 < y ∨ 0 < z := by
  by_cases positive : 0 < y
  · exact Or.inl positive
  · have yLower := Arithmetic.le_of_not_gt_direct positive
    have notZ : ¬ z ≤ 0 := fun zLower => mixed ⟨xLower, yLower, zLower⟩
    exact Or.inr (Arithmetic.lt_of_not_ge_direct notZ)

/-- Reversal survives a cut that contains or excludes the entire original triangle. -/
private theorem reverse_one_sided (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (reverse : ∀ a b c : Canonical,
      continuationReading steps ⟨a, c, b⟩ = -continuationReading steps ⟨a, b, c⟩)
    (axis : ClippedTriangle.Axis) (cut : Rational) (side flag : Bool) (a b c : Canonical)
    (inside : AffineCut.InHalf flag (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨a, b, c⟩) :
    continuationReading ((axis, cut, side) :: steps) ⟨a, c, b⟩ =
      -continuationReading ((axis, cut, side) :: steps) ⟨a, b, c⟩ := by
  have reversed : AffineCut.InHalf flag (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨a, c, b⟩ := ⟨inside.1, inside.2.2, inside.2.1⟩
  by_cases same : side = flag
  · subst side
    have contained (triangle : CoordinateTriangle)
        (bounds : AffineCut.InHalf flag (ClippedTriangle.lineStart axis cut)
          (ClippedTriangle.lineEnd axis cut) triangle) :
        continuationReading ((axis, cut, flag) :: steps) triangle = continuationReading steps triangle := by
      apply continueCuts_inside
      intro item member
      cases member with
      | head => exact bounds
      | tail _ impossible => nomatch impossible
    rw [contained _ inside, contained _ reversed]
    exact reverse a b c
  · have opposite : (!side) = flag := by
      cases side <;> cases flag
      · exact (same rfl).elim
      · rfl
      · rfl
      · exact (same rfl).elim
    have excluded (triangle : CoordinateTriangle)
        (bounds : AffineCut.InHalf flag (ClippedTriangle.lineStart axis cut)
          (ClippedTriangle.lineEnd axis cut) triangle) :
        continuationReading ((axis, cut, side) :: steps) triangle = 0 := by
      apply continueCuts_opposite_zero
      intro item member
      cases member with
      | head => rw [opposite]; exact bounds
      | tail _ impossible => nomatch impossible
    rw [excluded _ inside, excluded _ reversed]
    ring1

/-- Actual ordered cuts reverse the signed continuation of any triangle.

Every cut is independently constructed from its input. The suffix is retained
for all fan occurrences, including boundary and degenerate triangles.
-/
theorem continuationReading_reverse (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (a b c : Canonical) :
    continuationReading steps ⟨a, c, b⟩ = -continuationReading steps ⟨a, b, c⟩ := by
  induction steps generalizing a b c with
  | nil =>
      change coordinateTriangleArea a c b + 0 = -(coordinateTriangleArea a b c + 0)
      dsimp only [coordinateTriangleArea]
      simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
      ring1
  | cons step rest ih =>
      rcases step with ⟨axis, cut, side⟩
      let first := ClippedTriangle.lineStart axis cut
      let last := ClippedTriangle.lineEnd axis cut
      have readingTrue (point : Canonical) : AffineCut.reading true first last point =
          AffineCut.level first last point := by
        rw [ClippedTriangle.reading_axis]
        cases axis with
        | x => exact (ClippedTriangle.level_x cut point).symm
        | y => exact (ClippedTriangle.level_y cut point).symm
      have negativeBound (point : Canonical) (h : AffineCut.level first last point ≤ 0) :
          0 ≤ AffineCut.reading false first last point := by
        have reverse := AffineCut.reading_opposite true first last point
        change AffineCut.reading false first last point = -AffineCut.reading true first last point at reverse
        rw [reverse, readingTrue]
        have sign := Arithmetic.neg_le_neg_direct h
        have zero : -(0 : Rational) = 0 := by ring1
        rw [zero] at sign
        exact sign
      by_cases upper : 0 ≤ AffineCut.level first last a ∧ 0 ≤ AffineCut.level first last b ∧
          0 ≤ AffineCut.level first last c
      · apply reverse_one_sided rest ih axis cut side true a b c
        exact ⟨(readingTrue a).symm ▸ upper.1, (readingTrue b).symm ▸ upper.2.1,
          (readingTrue c).symm ▸ upper.2.2⟩
      · by_cases lower : AffineCut.level first last a ≤ 0 ∧ AffineCut.level first last b ≤ 0 ∧
            AffineCut.level first last c ≤ 0
        · exact reverse_one_sided rest ih axis cut side false a b c
            ⟨negativeBound a lower.1, negativeBound b lower.2.1, negativeBound c lower.2.2⟩
        · by_cases ha : 0 ≤ AffineCut.level first last a
          · by_cases hb : 0 ≤ AffineCut.level first last b
            · have hc : AffineCut.level first last c < 0 :=
                Arithmetic.lt_of_not_ge_direct (fun h => upper ⟨ha, hb, h⟩)
              have strict := mixed_positive _ _ _ hc.le (fun h => lower ⟨h.2.1, h.2.2, h.1⟩)
              apply reverse_rotate_third
              exact continuationReading_reverse_first_negative rest ih axis cut side c a b hc ha hb strict
            · have hb' := Arithmetic.lt_of_not_ge_direct hb
              by_cases hc : 0 ≤ AffineCut.level first last c
              · have strict := mixed_positive _ _ _ hb'.le (fun h => lower ⟨h.2.2, h.1, h.2.1⟩)
                apply reverse_rotate_second
                exact continuationReading_reverse_first_negative rest ih axis cut side b c a hb' hc ha strict
              · have hc' := Arithmetic.lt_of_not_ge_direct hc
                have ha' : 0 < AffineCut.level first last a :=
                  Arithmetic.lt_of_not_ge_direct (fun h => lower ⟨h, hb'.le, hc'.le⟩)
                exact continuationReading_reverse_first_positive rest ih axis cut side a b c ha' hb' hc'
          · have ha' := Arithmetic.lt_of_not_ge_direct ha
            by_cases hb : 0 ≤ AffineCut.level first last b
            · by_cases hc : 0 ≤ AffineCut.level first last c
              · have strict := mixed_positive _ _ _ ha'.le lower
                exact continuationReading_reverse_first_negative rest ih axis cut side a b c ha' hb hc strict
              · have hc' := Arithmetic.lt_of_not_ge_direct hc
                have hb' : 0 < AffineCut.level first last b :=
                  Arithmetic.lt_of_not_ge_direct (fun h => lower ⟨ha'.le, h, hc'.le⟩)
                apply reverse_rotate_second
                exact continuationReading_reverse_first_positive rest ih axis cut side b c a hb' hc' ha'
            · have hb' := Arithmetic.lt_of_not_ge_direct hb
              have hc' : 0 < AffineCut.level first last c :=
                Arithmetic.lt_of_not_ge_direct (fun h => lower ⟨ha'.le, hb'.le, h⟩)
              apply reverse_rotate_third
              exact continuationReading_reverse_first_positive rest ih axis cut side c a b hc' ha' hb'

/-- Reversing the original triangle negates its actual clipped area.

Both orientations run the same ordered cuts independently, including repeated
vertices and points on the box boundary.
-/
theorem cellArea_reverse (box : Box) (a b c : Canonical) :
    cellArea box ⟨a, c, b⟩ = -cellArea box ⟨a, b, c⟩ :=
  continuationReading_reverse (boxCuts box) a b c

end Purelib.Geometry.Triangles.ClippedTriangle.Fan

end
