module

public import Purelib.Geometry.Triangles.AffineCut
-- The coordinate and area identities reduce these original executable bodies.
import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Geometry.Polygons.SignedArea.Operations
import Purelib.Tactic.Ring
import Purelib.Data.List.Filter
import Purelib.Data.List.Map

/-! # Axis cuts of original oriented triangles

The finite cutter reuses the original affine cut classification and the cached
segment intersections. Each result retains the input occurrences and includes
boundary occurrences in both closed half-planes.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Plane.Point
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Rat.Fraction.Order

/-- The coordinate perpendicular to an axis-aligned cut. -/
inductive Axis where
  /-- A vertical cut at a fixed first coordinate. -/
  | x
  /-- A horizontal cut at a fixed second coordinate. -/
  | y

/-- The first point on the oriented line whose positive side is the lower half. -/
@[expose] def lineStart (axis : Axis) (cut : Rational) : Canonical :=
  match axis with
  | .x => ⟨cut, 0⟩
  | .y => ⟨1, cut⟩

/-- The second point on the oriented line whose positive side is the lower half. -/
@[expose] def lineEnd (axis : Axis) (cut : Rational) : Canonical :=
  match axis with
  | .x => ⟨cut, 1⟩
  | .y => ⟨0, cut⟩

/-- The oriented vertical cut reads the cut coordinate minus the first coordinate. -/
theorem level_x (cut : Rational) (point : Canonical) :
    AffineCut.level (lineStart .x cut) (lineEnd .x cut) point = cut - point.re := by
  dsimp only [AffineCut.level, lineStart, lineEnd]
  ring1

/-- The oriented horizontal cut reads the cut coordinate minus the second coordinate. -/
theorem level_y (cut : Rational) (point : Canonical) :
    AffineCut.level (lineStart .y cut) (lineEnd .y cut) point = cut - point.im := by
  dsimp only [AffineCut.level, lineStart, lineEnd]
  ring1

/-- The positive reading of an axis cut is its bound minus the corresponding coordinate. -/
theorem reading_axis (axis : Axis) (cut : Rational) (point : Canonical) :
    AffineCut.reading true (lineStart axis cut) (lineEnd axis cut) point =
      cut - (match axis with | .x => point.re | .y => point.im) := by
  cases axis with
  | x => exact level_x cut point
  | y => exact level_y cut point

/-- Read the selected original cyclic apex and side of a crossing classification. -/
@[expose] def classificationChoice {first last : Canonical} {t : CoordinateTriangle}
    (branch : AffineCut.Classification first last t) : Option (Fin 3 × Bool) :=
  match branch with
  | .inr (.inr apex) => some (apex.1, apex.2.val)
  | _ => none

/-- Compute the crossing choice of the original triangle. -/
@[expose] def crossingChoice (first last : Canonical) (t : CoordinateTriangle) : Option (Fin 3 × Bool) :=
  classificationChoice (AffineCut.classify first last t)

/-- The cyclic apex selected by the three original nonnegative-sign tests. -/
@[expose] def signChoice (first last : Canonical) (t : CoordinateTriangle) : Fin 3 × Bool :=
  if 0 ≤ AffineCut.level first last t.first then
    if 0 ≤ AffineCut.level first last t.second then (2, false)
    else if 0 ≤ AffineCut.level first last t.third then (1, false) else (0, true)
  else if 0 ≤ AffineCut.level first last t.second then
    if 0 ≤ AffineCut.level first last t.third then (0, false) else (1, true)
  else (2, true)

/-- In a genuine crossing, the stored apex is determined by the original sign tests.

Both closed-half tests fail, so the triangle has occurrences on both strict
sides. Zero readings remain nonnegative in the selector's inclusive convention.
-/
theorem crossingChoice_of_crossing (first last : Canonical) (t : CoordinateTriangle)
    (notUpper : ¬ (0 ≤ AffineCut.level first last t.first ∧
      0 ≤ AffineCut.level first last t.second ∧ 0 ≤ AffineCut.level first last t.third))
    (notLower : ¬ (AffineCut.level first last t.first ≤ 0 ∧
      AffineCut.level first last t.second ≤ 0 ∧ AffineCut.level first last t.third ≤ 0)) :
    crossingChoice first last t = some (signChoice first last t) := by
  have notLine : ¬ AffineCut.OnLine first last t := fun line =>
    notUpper ⟨line.1.symm.le, line.2.1.symm.le, line.2.2.symm.le⟩
  unfold crossingChoice AffineCut.classify
  rw [dite_eq_right notLine, dite_eq_right notUpper, dite_eq_right notLower]
  dsimp [classificationChoice]
  unfold AffineCut.findApex signChoice
  by_cases ha : 0 ≤ AffineCut.level first last t.first
  · rw [dite_eq_left ha, ite_eq_left ha]
    by_cases hb : 0 ≤ AffineCut.level first last t.second
    · rw [dite_eq_left hb, ite_eq_left hb]
    · rw [dite_eq_right hb, ite_eq_right hb]
      by_cases hc : 0 ≤ AffineCut.level first last t.third
      · rw [dite_eq_left hc, ite_eq_left hc]
      · rw [dite_eq_right hc, ite_eq_right hc]
  · rw [dite_eq_right ha, ite_eq_right ha]
    by_cases hb : 0 ≤ AffineCut.level first last t.second
    · rw [dite_eq_left hb, ite_eq_left hb]
      by_cases hc : 0 ≤ AffineCut.level first last t.third
      · rw [dite_eq_left hc, ite_eq_left hc]
      · rw [dite_eq_right hc, ite_eq_right hc]
    · rw [dite_eq_right hb, ite_eq_right hb]

/-- In a crossing, reversal selects the same apex and side with opposite remaining occurrences.

The finite sign cases use the actual inclusive nonnegative test, so a vertex
on the cut is covered together with strict crossings.
-/
theorem signChoice_reverse (first last : Canonical) (t : CoordinateTriangle)
    (notUpper : ¬ (0 ≤ AffineCut.level first last t.first ∧
      0 ≤ AffineCut.level first last t.second ∧ 0 ≤ AffineCut.level first last t.third))
    (notLower : ¬ (AffineCut.level first last t.first ≤ 0 ∧
      AffineCut.level first last t.second ≤ 0 ∧ AffineCut.level first last t.third ≤ 0)) :
    let u : CoordinateTriangle := ⟨t.first, t.third, t.second⟩
    let forward := signChoice first last t
    let backward := signChoice first last u
    forward.2 = backward.2 ∧
      (AffineCut.rotate t forward.1).first = (AffineCut.rotate u backward.1).first ∧
      (AffineCut.rotate t forward.1).second = (AffineCut.rotate u backward.1).third ∧
      (AffineCut.rotate t forward.1).third = (AffineCut.rotate u backward.1).second := by
  by_cases ha : 0 ≤ AffineCut.level first last t.first
  · by_cases hb : 0 ≤ AffineCut.level first last t.second
    · by_cases hc : 0 ≤ AffineCut.level first last t.third
      · exact (notUpper ⟨ha, hb, hc⟩).elim
      · simp only [-eq_self, -iff_self, signChoice, ite_eq_left ha, ite_eq_left hb, ite_eq_right hc]
        exact ⟨rfl, rfl, rfl, rfl⟩
    · by_cases hc : 0 ≤ AffineCut.level first last t.third
      · simp only [-eq_self, -iff_self, signChoice, ite_eq_left ha, ite_eq_right hb, ite_eq_left hc]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [-eq_self, -iff_self, signChoice, ite_eq_left ha, ite_eq_right hb, ite_eq_right hc]
        exact ⟨rfl, rfl, rfl, rfl⟩
  · by_cases hb : 0 ≤ AffineCut.level first last t.second
    · by_cases hc : 0 ≤ AffineCut.level first last t.third
      · simp only [-eq_self, -iff_self, signChoice, ite_eq_right ha, ite_eq_left hb, ite_eq_left hc]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [-eq_self, -iff_self, signChoice, ite_eq_right ha, ite_eq_left hb, ite_eq_right hc]
        exact ⟨rfl, rfl, rfl, rfl⟩
    · by_cases hc : 0 ≤ AffineCut.level first last t.third
      · simp only [-eq_self, -iff_self, signChoice, ite_eq_right ha, ite_eq_right hb, ite_eq_left hc]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · exact (notLower ⟨(Arithmetic.lt_of_not_ge_direct ha).le,
          (Arithmetic.lt_of_not_ge_direct hb).le, (Arithmetic.lt_of_not_ge_direct hc).le⟩).elim

/-- A negative first vertex opposite nonnegative vertices selects that first apex.

At least one opposite vertex must be strictly positive. The other may lie on
the cut, in which case its intersection is the original endpoint.
-/
theorem crossingChoice_first_negative (first last : Canonical) (t : CoordinateTriangle)
    (firstNegative : AffineCut.level first last t.first < 0)
    (secondNonnegative : 0 ≤ AffineCut.level first last t.second)
    (thirdNonnegative : 0 ≤ AffineCut.level first last t.third)
    (opposite : 0 < AffineCut.level first last t.second ∨ 0 < AffineCut.level first last t.third) :
    crossingChoice first last t = some (0, false) := by
  have notLine : ¬ AffineCut.OnLine first last t := fun onLine => firstNegative.ne onLine.1
  have notUpper : ¬ (0 ≤ AffineCut.level first last t.first ∧
      0 ≤ AffineCut.level first last t.second ∧ 0 ≤ AffineCut.level first last t.third) :=
    fun upper => firstNegative.2 upper.1
  have notLower : ¬ (AffineCut.level first last t.first ≤ 0 ∧
      AffineCut.level first last t.second ≤ 0 ∧ AffineCut.level first last t.third ≤ 0) :=
    fun lower => opposite.elim (fun h => h.2 lower.2.1) (fun h => h.2 lower.2.2)
  unfold crossingChoice AffineCut.classify
  rw [dite_eq_right notLine, dite_eq_right notUpper, dite_eq_right notLower]
  dsimp [classificationChoice]
  unfold AffineCut.findApex
  rw [dite_eq_right firstNegative.2, dite_eq_left secondNonnegative, dite_eq_left thirdNonnegative]

/-- Read the crossing choice from the stored cut classification without reclassifying. -/
@[expose] def cachedChoice {first last : Canonical} {t : CoordinateTriangle}
    (cache : AffineCut.Cut first last t) : Option (Fin 3 × Bool) :=
  classificationChoice cache.classification

/-- The stored crossing choice is the actual classification of the original triangle. -/
theorem cachedChoice_eq {first last : Canonical} {t : CoordinateTriangle}
    (cache : AffineCut.Cut first last t) : cachedChoice cache = crossingChoice first last t := by
  rcases cache with ⟨original, originalEq, branch, branchEq, work⟩
  cases originalEq
  exact congrArg classificationChoice branchEq

/-- Retain a Cartesian point as the same rational coordinate pair. -/
@[expose] def toCanonical (point : Point Rational) : Canonical := ⟨point.x, point.y⟩

/-- Read the same rational coordinate pair as a Cartesian point. -/
@[expose] def toPoint (point : Canonical) : Point Rational := ⟨point.re, point.im⟩

/-- Retain three original Cartesian vertices in cyclic order. -/
@[expose] def triangle (a b c : Point Rational) : CoordinateTriangle :=
  ⟨toCanonical a, toCanonical b, toCanonical c⟩

/-- The original coordinate occurrences of a triangle in their given order. -/
@[expose] def vertices (t : CoordinateTriangle) : List Canonical := [t.first, t.second, t.third]

/-- The shoelace weight of three retained coordinate pairs is their oriented triangle area. -/
theorem triangle_weight (a b c : Canonical) :
    Basic.polygonSignedArea [toPoint a, toPoint b, toPoint c] = coordinateTriangleArea a b c := by
  dsimp only [Basic.polygonSignedArea, Basic.polygonDoubleSignedArea,
    Basic.polygonDoubleSignedAreaAux, Determinant.positionDeterminant, toPoint,
    coordinateTriangleArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The shoelace weight of a quadrilateral is the sum of its two ordered fan triangles. -/
theorem quadrilateral_weight (a b c d : Canonical) :
    Basic.polygonSignedArea [toPoint a, toPoint b, toPoint c, toPoint d] =
      coordinateTriangleArea a b c + coordinateTriangleArea a c d := by
  dsimp only [Basic.polygonSignedArea, Basic.polygonDoubleSignedArea,
    Basic.polygonDoubleSignedAreaAux, Determinant.positionDeterminant, toPoint,
    coordinateTriangleArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Boundary occurrences, including repeated vertices, on the actual cut line. -/
@[expose] def boundary (first last : Canonical) (t : CoordinateTriangle) : List Canonical :=
  (vertices t).filter (fun point => decide (AffineCut.level first last point = 0))

/-- Three points on an axis cut have zero oriented coordinate area. -/
theorem onLine_area_zero (axis : Axis) (cut : Rational) (t : CoordinateTriangle)
    (onLine : AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut) t) :
    coordinateTriangleArea t.first t.second t.third = 0 := by
  have coordinate_eq {a b : Rational} (h : a - b = 0) : b = a := by
    calc
      b = a - (a - b) := by ring1
      _ = a := by rw [h]; ring1
  cases axis with
  | x =>
      have ha := coordinate_eq ((level_x cut t.first).symm.trans onLine.1)
      have hb := coordinate_eq ((level_x cut t.second).symm.trans onLine.2.1)
      have hc := coordinate_eq ((level_x cut t.third).symm.trans onLine.2.2)
      dsimp only [coordinateTriangleArea]
      rw [ha, hb, hc]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
  | y =>
      have ha := coordinate_eq ((level_y cut t.first).symm.trans onLine.1)
      have hb := coordinate_eq ((level_y cut t.second).symm.trans onLine.2.1)
      have hc := coordinate_eq ((level_y cut t.third).symm.trans onLine.2.2)
      dsimp only [coordinateTriangleArea]
      rw [ha, hb, hc]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The retained boundary-only polygon of an axis cut has zero signed weight.

The list retains every on-line original occurrence, including repetitions and
all three vertices when the complete triangle lies on the cut.
-/
theorem boundary_weight_zero (axis : Axis) (cut : Rational) (t : CoordinateTriangle) :
    Basic.polygonSignedArea ((boundary (lineStart axis cut) (lineEnd axis cut) t).map toPoint) = 0 := by
  have allZero := onLine_area_zero axis cut t
  cases ha : decide (AffineCut.level (lineStart axis cut) (lineEnd axis cut) t.first = 0) <;>
    cases hb : decide (AffineCut.level (lineStart axis cut) (lineEnd axis cut) t.second = 0) <;>
    cases hc : decide (AffineCut.level (lineStart axis cut) (lineEnd axis cut) t.third = 0)
  all_goals
    change Basic.polygonSignedArea
      (([t.first, t.second, t.third].filter
        (fun point => decide (AffineCut.level (lineStart axis cut) (lineEnd axis cut) point = 0))).map
          toPoint) = 0
    rw [Purelib.Data.List.Filter.filter_cons, ha]
    rw [Purelib.Data.List.Filter.filter_cons, hb]
    rw [Purelib.Data.List.Filter.filter_cons, hc]
    simp only [-eq_self, -iff_self, ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide +kernel : (false : Bool) ≠ true), List.filter_nil,
      List.map_cons, List.map_nil]
  all_goals
    first
    | rw [triangle_weight]
      exact allZero ⟨of_decide_eq_true ha, of_decide_eq_true hb, of_decide_eq_true hc⟩
    | dsimp only [Basic.polygonSignedArea, Basic.polygonDoubleSignedArea,
        Basic.polygonDoubleSignedAreaAux, Determinant.positionDeterminant, toPoint]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- Every retained boundary occurrence lies on the original cutting line. -/
theorem boundary_level {first last point : Canonical} {t : CoordinateTriangle}
    (member : point ∈ boundary first last t) : AffineCut.level first last point = 0 :=
  of_decide_eq_true (Purelib.Data.List.Filter.mem_filter.mp member).2

/-- A point on the line belongs to either of its two closed half-planes. -/
theorem line_in_half (positive : Bool) {first last point : Canonical}
    (onLine : AffineCut.level first last point = 0) :
    0 ≤ AffineCut.reading positive first last point := by
  cases positive with
  | true =>
      change 0 ≤ AffineCut.level first last point
      exact Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) onLine)
        (Fraction.Order.Basic.le_refl 0)
  | false =>
      change 0 ≤ -AffineCut.level first last point
      have zero : -(0 : Rational) = 0 := by ring1
      have equal := (congrArg (fun value : Rational => -value) onLine).trans zero
      exact Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) equal)
        (Fraction.Order.Basic.le_refl 0)

/-- Every retained boundary occurrence is in either closed half-plane. -/
theorem boundary_in_half (positive : Bool) (first last : Canonical) (t : CoordinateTriangle) :
    ∀ point ∈ boundary first last t, 0 ≤ AffineCut.reading positive first last point := by
  intro point member
  exact line_in_half positive (boundary_level member)

/-- A listed original triangle inherits the half-plane bounds of all three occurrences. -/
theorem vertices_in_half (positive : Bool) (first last : Canonical) (t : CoordinateTriangle)
    (inside : AffineCut.InHalf positive first last t) :
    ∀ point ∈ vertices t, 0 ≤ AffineCut.reading positive first last point := by
  intro point member
  rcases Membership.mem_cons.mp member with same | member
  · cases same
    exact inside.1
  · rcases Membership.mem_cons.mp member with same | member
    · cases same
      exact inside.2.1
    · rcases Membership.mem_cons.mp member with same | member
      · cases same
        exact inside.2.2
      · exact (List.not_mem_nil member).elim

/-- The two crossing polygons lie in their respective closed half-planes.

The small polygon uses the apex side; the four-vertex polygon uses the
opposite side and the same retained two intersection occurrences.
-/
theorem crossing_halves {first last : Canonical} {t : CoordinateTriangle}
    {apex : AffineCut.Apex first last t} (cache : AffineCut.CrossingCache first last t apex) :
    (∀ point ∈ [cache.original.first, cache.points.1, cache.points.2],
      0 ≤ AffineCut.reading apex.2.val first last point) ∧
    (∀ point ∈ [cache.points.1, cache.original.second, cache.original.third, cache.points.2],
      0 ≤ AffineCut.reading (!apex.2.val) first last point) := by
  have halves := cache.children_halves
  rw [cache.children_eq] at halves
  change AffineCut.InHalf apex.2.val first last
      ⟨cache.original.first, cache.points.1, cache.points.2⟩ ∧
    AffineCut.InHalf (!apex.2.val) first last
      ⟨cache.points.1, cache.original.second, cache.original.third⟩ ∧
    AffineCut.InHalf (!apex.2.val) first last
      ⟨cache.points.1, cache.original.third, cache.points.2⟩ at halves
  constructor
  · exact vertices_in_half _ _ _ _ halves.1
  · intro point member
    rcases Membership.mem_cons.mp member with same | member
    · cases same
      exact halves.2.1.1
    · rcases Membership.mem_cons.mp member with same | member
      · cases same
        exact halves.2.1.2.1
      · rcases Membership.mem_cons.mp member with same | member
        · cases same
          exact halves.2.1.2.2
        · rcases Membership.mem_cons.mp member with same | member
          · cases same
            exact halves.2.2.2.2
          · exact (List.not_mem_nil member).elim

/-- The two actual crossing polygons have the original oriented triangle's total weight.

Both lists use the same retained intersection points and cyclic occurrence as
the existing crossing cache. Endpoint coincidences are included.
-/
theorem crossing_weight {first last : Canonical} {t : CoordinateTriangle}
    {apex : AffineCut.Apex first last t} (cache : AffineCut.CrossingCache first last t apex) :
    Basic.polygonSignedArea
        [toPoint cache.original.first, toPoint cache.points.1, toPoint cache.points.2] +
      Basic.polygonSignedArea
        [toPoint cache.points.1, toPoint cache.original.second,
          toPoint cache.original.third, toPoint cache.points.2] =
      coordinateTriangleArea t.first t.second t.third := by
  rw [triangle_weight, quadrilateral_weight]
  have total := cache.area_sum
  rw [cache.children_eq] at total
  change coordinateTriangleArea cache.original.first cache.points.1 cache.points.2 +
      coordinateTriangleArea cache.points.1 cache.original.second cache.original.third +
      coordinateTriangleArea cache.points.1 cache.original.third cache.points.2 = _ at total
  calc
    _ = (coordinateTriangleArea cache.original.first cache.points.1 cache.points.2 +
      coordinateTriangleArea cache.points.1 cache.original.second cache.original.third) +
      coordinateTriangleArea cache.points.1 cache.original.third cache.points.2 := by ring1
    _ = _ := total

/-- Reversing the two opposite occurrences of a crossing negates both polygon weights.

The two caches retain the same apex and the opposite endpoints in reverse order.
Their independently computed cut points agree by uniqueness on each original
segment, including endpoint intersections.
-/
theorem crossing_reverse_weight {first last : Canonical} {t u : CoordinateTriangle}
    {apex : AffineCut.Apex first last t} {otherApex : AffineCut.Apex first last u}
    (cache : AffineCut.CrossingCache first last t apex)
    (other : AffineCut.CrossingCache first last u otherApex)
    (sameApex : cache.original.first = other.original.first)
    (secondThird : cache.original.second = other.original.third)
    (thirdSecond : cache.original.third = other.original.second) :
    Basic.polygonSignedArea
        [toPoint other.original.first, toPoint other.points.1, toPoint other.points.2] =
      -Basic.polygonSignedArea
        [toPoint cache.original.first, toPoint cache.points.1, toPoint cache.points.2] ∧
    Basic.polygonSignedArea
        [toPoint other.points.1, toPoint other.original.second,
          toPoint other.original.third, toPoint other.points.2] =
      -Basic.polygonSignedArea
        [toPoint cache.points.1, toPoint cache.original.second,
          toPoint cache.original.third, toPoint cache.points.2] := by
  have firstPoint : cache.points.1 = other.points.2 :=
    cache.point_same other 0 1 ⟨sameApex, secondThird⟩
  have secondPoint : cache.points.2 = other.points.1 :=
    cache.point_same other 1 0 ⟨sameApex, thirdSecond⟩
  rw [← sameApex, ← secondThird, ← thirdSecond, ← firstPoint, ← secondPoint]
  constructor
  · rw [triangle_weight, triangle_weight]
    dsimp only [coordinateTriangleArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rw [quadrilateral_weight, quadrilateral_weight]
    dsimp only [coordinateTriangleArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Both actual crossing fractions have strictly positive denominators.

The strict apex and weakly opposite endpoints come from the same retained
crossing classification. No division is performed in an uncut branch.
-/
theorem crossing_denominators_positive {first last : Canonical} {t : CoordinateTriangle}
    {apex : AffineCut.Apex first last t} (cache : AffineCut.CrossingCache first last t apex) :
    0 < AffineCut.reading apex.2.val first last cache.original.first -
        AffineCut.reading apex.2.val first last cache.original.second ∧
      0 < AffineCut.reading apex.2.val first last cache.original.first -
        AffineCut.reading apex.2.val first last cache.original.third :=
  ⟨Arithmetic.sub_pos_direct (cache.readings.2.1.trans_lt cache.readings.1),
    Arithmetic.sub_pos_direct (cache.readings.2.2.trans_lt cache.readings.1)⟩

/-- Read both ordered closed-half polygons from the retained original cut work.

A strict crossing uses the same cached two segment intersections as the affine
triangle cut. One-sided and on-line cases preserve original boundary occurrences.
The first polygon is on the positive side of the oriented cut line.
-/
@[expose] def polygonsFromWork (first last : Canonical) (t : CoordinateTriangle)
    (branch : AffineCut.Classification first last t) :
    AffineCut.Classification.Work first last t branch → List Canonical × List Canonical :=
  match branch with
  | .inl _ => fun _ => (vertices t, vertices t)
  | .inr (.inl side) => fun _ =>
      if side.val then (vertices t, boundary first last t)
      else (boundary first last t, vertices t)
  | .inr (.inr apex) => fun work =>
      let cache := work.val
      let small := [cache.original.first, cache.points.1, cache.points.2]
      let large := [cache.points.1, cache.original.second, cache.original.third, cache.points.2]
      if apex.2.val then (small, large) else (large, small)

/-- Each polygon retains at most four vertex occurrences from one cut.

Boundary filtering may retain repeated vertices, and crossing polygons retain
the actual cached intersections. Neither case requires a nondegeneracy premise.
-/
theorem polygonsFromWork_length (first last : Canonical) (t : CoordinateTriangle)
    (branch : AffineCut.Classification first last t)
    (work : AffineCut.Classification.Work first last t branch) :
    (polygonsFromWork first last t branch work).1.length ≤ 4 ∧
      (polygonsFromWork first last t branch work).2.length ≤ 4 := by
  have three : 3 ≤ 4 := by decide
  have four : 4 ≤ 4 := Nat.le_refl 4
  have boundaryBound : (boundary first last t).length ≤ 4 := by
    have h := Filter.length_filter_le (fun point => decide (AffineCut.level first last point = 0))
      (vertices t)
    exact Nat.le_trans h three
  cases branch with
  | inl line => exact ⟨three, three⟩
  | inr branch =>
    cases branch with
    | inl side =>
      rcases side with ⟨flag, certificate⟩
      cases flag with
      | false => exact ⟨boundaryBound, three⟩
      | true => exact ⟨three, boundaryBound⟩
    | inr apex =>
      rcases apex with ⟨turn, flag, readings⟩
      cases flag with
      | false => exact ⟨four, three⟩
      | true => exact ⟨three, four⟩

/-- Both produced lists lie in the corresponding closed half-planes of the cut.

Boundary occurrences are admitted on both sides. In a crossing the proof
uses the same cached intersections and child-half certificates as the lists.
-/
theorem polygonsFromWork_halves (first last : Canonical) (t : CoordinateTriangle)
    (branch : AffineCut.Classification first last t)
    (work : AffineCut.Classification.Work first last t branch) :
    let pair := polygonsFromWork first last t branch work
    (∀ point ∈ pair.1, 0 ≤ AffineCut.reading true first last point) ∧
      (∀ point ∈ pair.2, 0 ≤ AffineCut.reading false first last point) := by
  cases branch with
  | inl line =>
      change (∀ point ∈ vertices t, 0 ≤ AffineCut.reading true first last point) ∧
        (∀ point ∈ vertices t, 0 ≤ AffineCut.reading false first last point)
      have inside (positive : Bool) : AffineCut.InHalf positive first last t :=
        ⟨line_in_half positive line.property.1, line_in_half positive line.property.2.1,
          line_in_half positive line.property.2.2⟩
      exact ⟨vertices_in_half true first last t (inside true),
        vertices_in_half false first last t (inside false)⟩
  | inr branch =>
    cases branch with
    | inl side =>
      rcases side with ⟨positive, inside, notLine⟩
      cases positive with
      | false =>
          change (∀ point ∈ boundary first last t, 0 ≤ AffineCut.reading true first last point) ∧
            (∀ point ∈ vertices t, 0 ≤ AffineCut.reading false first last point)
          exact ⟨boundary_in_half true first last t, vertices_in_half false first last t inside⟩
      | true =>
          change (∀ point ∈ vertices t, 0 ≤ AffineCut.reading true first last point) ∧
            (∀ point ∈ boundary first last t, 0 ≤ AffineCut.reading false first last point)
          exact ⟨vertices_in_half true first last t inside, boundary_in_half false first last t⟩
    | inr apex =>
      rcases apex with ⟨turn, positive, readings⟩
      cases positive with
      | false =>
          have halves := crossing_halves work.val
          change (∀ point ∈ [work.val.points.1, work.val.original.second, work.val.original.third,
              work.val.points.2], 0 ≤ AffineCut.reading true first last point) ∧
            (∀ point ∈ [work.val.original.first, work.val.points.1, work.val.points.2],
              0 ≤ AffineCut.reading false first last point)
          exact ⟨halves.2, halves.1⟩
      | true =>
          have halves := crossing_halves work.val
          change (∀ point ∈ [work.val.original.first, work.val.points.1, work.val.points.2],
              0 ≤ AffineCut.reading true first last point) ∧
            (∀ point ∈ [work.val.points.1, work.val.original.second, work.val.original.third,
              work.val.points.2], 0 ≤ AffineCut.reading false first last point)
          exact halves

/-- Every classifier branch splits the original oriented triangle weight exactly.

The crossing branch uses the retained intersections; a one-sided branch keeps
its on-cut original occurrences, whose polygon has zero signed weight. An
all-on-cut triangle has zero weight on both sides.
-/
theorem polygonsFromWork_weight (axis : Axis) (cut : Rational) (t : CoordinateTriangle)
    (branch : AffineCut.Classification (lineStart axis cut) (lineEnd axis cut) t)
    (work : AffineCut.Classification.Work (lineStart axis cut) (lineEnd axis cut) t branch) :
    let pair := polygonsFromWork (lineStart axis cut) (lineEnd axis cut) t branch work
    Basic.polygonSignedArea (pair.1.map toPoint) +
      Basic.polygonSignedArea (pair.2.map toPoint) = coordinateTriangleArea t.first t.second t.third := by
  cases branch with
  | inl line =>
      change Basic.polygonSignedArea [toPoint t.first, toPoint t.second, toPoint t.third] +
        Basic.polygonSignedArea [toPoint t.first, toPoint t.second, toPoint t.third] = _
      rw [triangle_weight, onLine_area_zero axis cut t line.property]
      ring1
  | inr branch =>
    cases branch with
    | inl side =>
      cases flag : side.val with
      | false =>
          simp only [-eq_self, -iff_self, polygonsFromWork, flag,
            ite_eq_right (by decide +kernel : (false : Bool) ≠ true), vertices,
            List.map_cons, List.map_nil]
          rw [boundary_weight_zero axis cut t, triangle_weight]
          ring1
      | true =>
          simp only [-eq_self, -iff_self, polygonsFromWork, flag,
            ite_eq_left (show (true : Bool) = true from rfl), vertices, List.map_cons, List.map_nil]
          rw [boundary_weight_zero axis cut t, triangle_weight]
          ring1
    | inr apex =>
      cases flag : apex.2.val with
      | false =>
          simp only [-eq_self, -iff_self, polygonsFromWork, flag,
            ite_eq_right (by decide +kernel : (false : Bool) ≠ true), List.map_cons, List.map_nil]
          have total := crossing_weight work.val
          calc
            _ = Basic.polygonSignedArea
                  [toPoint work.val.original.first, toPoint work.val.points.1, toPoint work.val.points.2] +
                Basic.polygonSignedArea [toPoint work.val.points.1, toPoint work.val.original.second,
                  toPoint work.val.original.third, toPoint work.val.points.2] := by ring1
            _ = _ := total
      | true =>
          simp only [-eq_self, -iff_self, polygonsFromWork, flag,
            ite_eq_left (show (true : Bool) = true from rfl), List.map_cons, List.map_nil]
          exact crossing_weight work.val

/-- Corresponding reversed crossing work negates each closed-half polygon's weight.

The hypotheses identify the retained apex and reverse the original endpoint
occurrences; the two work values supply their own independently computed cuts.
The side flag identifies which polygon is read in each half-plane.
-/
theorem crossing_polygons_reverse_weight {first last : Canonical} {t u : CoordinateTriangle}
    {apex : AffineCut.Apex first last t} {otherApex : AffineCut.Apex first last u}
    (work : AffineCut.Classification.Work first last t (.inr (.inr apex)))
    (other : AffineCut.Classification.Work first last u (.inr (.inr otherApex)))
    (sameSide : apex.2.val = otherApex.2.val)
    (sameApex : work.val.original.first = other.val.original.first)
    (secondThird : work.val.original.second = other.val.original.third)
    (thirdSecond : work.val.original.third = other.val.original.second) :
    let forward := polygonsFromWork first last t (.inr (.inr apex)) work
    let backward := polygonsFromWork first last u (.inr (.inr otherApex)) other
    Basic.polygonSignedArea (backward.1.map toPoint) =
        -Basic.polygonSignedArea (forward.1.map toPoint) ∧
      Basic.polygonSignedArea (backward.2.map toPoint) =
        -Basic.polygonSignedArea (forward.2.map toPoint) := by
  have reversed := crossing_reverse_weight work.val other.val sameApex secondThird thirdSecond
  cases side : apex.2.val with
  | false =>
      have otherSide : otherApex.2.val = false := sameSide.symm.trans side
      simp only [-eq_self, -iff_self, polygonsFromWork, side, otherSide,
        ite_eq_right (by decide +kernel : (false : Bool) ≠ true), List.map_cons, List.map_nil]
      exact ⟨reversed.2, reversed.1⟩
  | true =>
      have otherSide : otherApex.2.val = true := sameSide.symm.trans side
      simp only [-eq_self, -iff_self, polygonsFromWork, side, otherSide,
        ite_eq_left (show (true : Bool) = true from rfl), List.map_cons, List.map_nil]
      exact reversed

/-- Read the two ordered polygons from one retained affine-cut cache. -/
@[expose] def polygons {first last : Canonical} {t : CoordinateTriangle}
    (cache : AffineCut.Cut first last t) : List (Point Rational) × List (Point Rational) :=
  let pair := polygonsFromWork first last cache.original cache.classification cache.work
  (pair.1.map toPoint, pair.2.map toPoint)

/-- Both Cartesian polygons preserve the four-occurrence bound of the cached cut. -/
theorem polygons_length {first last : Canonical} {t : CoordinateTriangle}
    (cache : AffineCut.Cut first last t) :
    (polygons cache).1.length ≤ 4 ∧ (polygons cache).2.length ≤ 4 := by
  have h := polygonsFromWork_length first last cache.original cache.classification cache.work
  constructor
  · change ((polygonsFromWork first last cache.original cache.classification cache.work).1.map toPoint).length ≤ 4
    rw [Map.length_map]
    exact h.1
  · change ((polygonsFromWork first last cache.original cache.classification cache.work).2.map toPoint).length ≤ 4
    rw [Map.length_map]
    exact h.2

/-- Two retained cuts with corresponding reversed apex occurrences have opposite side weights.

The choices and original cyclic occurrences belong to the independently
computed caches. The proof compares their actual cached segment intersections.
-/
theorem polygons_chosen_reverse_weight {first last : Canonical} {t u : CoordinateTriangle}
    (forward : AffineCut.Cut first last t) (backward : AffineCut.Cut first last u)
    (turn otherTurn : Fin 3) (positive : Bool)
    (forwardChoice : cachedChoice forward = some (turn, positive))
    (backwardChoice : cachedChoice backward = some (otherTurn, positive))
    (sameApex : (AffineCut.rotate t turn).first = (AffineCut.rotate u otherTurn).first)
    (secondThird : (AffineCut.rotate t turn).second = (AffineCut.rotate u otherTurn).third)
    (thirdSecond : (AffineCut.rotate t turn).third = (AffineCut.rotate u otherTurn).second) :
    Basic.polygonSignedArea (polygons backward).1 = -Basic.polygonSignedArea (polygons forward).1 ∧
      Basic.polygonSignedArea (polygons backward).2 = -Basic.polygonSignedArea (polygons forward).2 := by
  rcases forward with ⟨original, originalEq, branch, branchEq, work⟩
  cases originalEq
  rcases backward with ⟨otherOriginal, otherOriginalEq, otherBranch, otherBranchEq, otherWork⟩
  cases otherOriginalEq
  change classificationChoice branch = some (turn, positive) at forwardChoice
  change classificationChoice otherBranch = some (otherTurn, positive) at backwardChoice
  cases branch with
  | inl line => cases forwardChoice
  | inr rest =>
    cases rest with
    | inl side => cases forwardChoice
    | inr apex =>
      cases otherBranch with
      | inl line => cases backwardChoice
      | inr otherRest =>
        cases otherRest with
        | inl side => cases backwardChoice
        | inr otherApex =>
          have leftSelection : (apex.1, apex.2.val) = (turn, positive) := Option.some.inj forwardChoice
          have rightSelection : (otherApex.1, otherApex.2.val) = (otherTurn, positive) :=
            Option.some.inj backwardChoice
          have leftOriginal : work.val.original = AffineCut.rotate t turn :=
            work.val.original_eq.trans (congrArg (AffineCut.rotate t) (congrArg Prod.fst leftSelection))
          have rightOriginal : otherWork.val.original = AffineCut.rotate u otherTurn :=
            otherWork.val.original_eq.trans
              (congrArg (AffineCut.rotate u) (congrArg Prod.fst rightSelection))
          have equalSide : apex.2.val = otherApex.2.val :=
            (congrArg Prod.snd leftSelection).trans (congrArg Prod.snd rightSelection).symm
          have firstEqual : work.val.original.first = otherWork.val.original.first :=
            (congrArg CoordinateTriangle.first leftOriginal).trans
              (sameApex.trans (congrArg CoordinateTriangle.first rightOriginal).symm)
          have secondEqual : work.val.original.second = otherWork.val.original.third :=
            (congrArg CoordinateTriangle.second leftOriginal).trans
              (secondThird.trans (congrArg CoordinateTriangle.third rightOriginal).symm)
          have thirdEqual : work.val.original.third = otherWork.val.original.second :=
            (congrArg CoordinateTriangle.third leftOriginal).trans
              (thirdSecond.trans (congrArg CoordinateTriangle.second rightOriginal).symm)
          change Basic.polygonSignedArea
              ((polygonsFromWork first last u (.inr (.inr otherApex)) otherWork).1.map toPoint) =
              -Basic.polygonSignedArea
                ((polygonsFromWork first last t (.inr (.inr apex)) work).1.map toPoint) ∧
            Basic.polygonSignedArea
              ((polygonsFromWork first last u (.inr (.inr otherApex)) otherWork).2.map toPoint) =
              -Basic.polygonSignedArea
                ((polygonsFromWork first last t (.inr (.inr apex)) work).2.map toPoint)
          exact crossing_polygons_reverse_weight work otherWork equalSide firstEqual secondEqual thirdEqual

/-- The actual rational intersection of an oriented segment with the selected cut line. -/
@[expose] def crossingPoint (first last : Canonical) (positive : Bool)
    (start finish : Point Rational) : Point Rational :=
  let a := toCanonical start
  let b := toCanonical finish
  toPoint (Affine.line a (b - a)
    (AffineCut.fraction (AffineCut.reading positive first last a)
      (AffineCut.reading positive first last b)))

/-- A first-vertex crossing reads the two actual segment intersections in order.

The first vertex is strictly on the upper side; the other two are in the
closed lower side, and at least one is strictly lower. Endpoint intersections
are retained when an opposite vertex lies on the cut.
-/
theorem polygons_first_negative (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (cache : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (firstNegative : AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical a) < 0)
    (secondNonnegative : 0 ≤ AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical b))
    (thirdNonnegative : 0 ≤ AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical c))
    (opposite : 0 < AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical b) ∨
      0 < AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical c)) :
    let p := crossingPoint (lineStart axis cut) (lineEnd axis cut) false a b
    let q := crossingPoint (lineStart axis cut) (lineEnd axis cut) false a c
    polygons cache = ([p, b, c, q], [a, p, q]) := by
  have choice := (cachedChoice_eq cache).trans
    (crossingChoice_first_negative _ _ (triangle a b c) firstNegative secondNonnegative
      thirdNonnegative opposite)
  rcases cache with ⟨original, originalEq, branch, branchEq, work⟩
  cases originalEq
  change classificationChoice branch = some (0, false) at choice
  cases branch with
  | inl line => cases choice
  | inr rest =>
    cases rest with
    | inl side => cases choice
    | inr apex =>
      have selection : (apex.1, apex.2.val) = (0, false) := Option.some.inj choice
      have turn : apex.1 = 0 := congrArg Prod.fst selection
      have side : apex.2.val = false := congrArg Prod.snd selection
      have original : work.val.original = triangle a b c :=
        work.val.original_eq.trans ((congrArg (AffineCut.rotate (triangle a b c)) turn).trans
          (AffineCut.rotate_zero _))
      change ((polygonsFromWork _ _ (triangle a b c) (.inr (.inr apex)) work).1.map toPoint,
        (polygonsFromWork _ _ (triangle a b c) (.inr (.inr apex)) work).2.map toPoint) = _
      simp only [-eq_self, -iff_self, polygonsFromWork, side,
        ite_eq_right (by decide +kernel : (false : Bool) ≠ true), List.map_cons, List.map_nil]
      rw [work.val.points_eq, work.val.fractions_eq, original, side]
      rfl

/-- Reversing a first-negative crossing negates each independently computed polygon weight.

Both cuts select the same strict apex and use the same two original segments
in opposite order. The weak opposite-side conditions include endpoint cuts.
-/
theorem polygons_first_negative_reverse_weight (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (forward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (backward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a c b))
    (firstNegative : AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical a) < 0)
    (secondNonnegative : 0 ≤ AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical b))
    (thirdNonnegative : 0 ≤ AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical c))
    (opposite : 0 < AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical b) ∨
      0 < AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical c)) :
    Basic.polygonSignedArea (polygons backward).1 = -Basic.polygonSignedArea (polygons forward).1 ∧
      Basic.polygonSignedArea (polygons backward).2 = -Basic.polygonSignedArea (polygons forward).2 := by
  have reversedOpposite : 0 < AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical c) ∨
      0 < AffineCut.level (lineStart axis cut) (lineEnd axis cut) (toCanonical b) :=
    opposite.elim Or.inr Or.inl
  rw [polygons_first_negative axis cut a b c forward firstNegative secondNonnegative
        thirdNonnegative opposite,
      polygons_first_negative axis cut a c b backward firstNegative thirdNonnegative
        secondNonnegative reversedOpposite]
  let p := crossingPoint (lineStart axis cut) (lineEnd axis cut) false a b
  let q := crossingPoint (lineStart axis cut) (lineEnd axis cut) false a c
  constructor
  · change Basic.polygonSignedArea [toPoint (toCanonical q), toPoint (toCanonical c),
      toPoint (toCanonical b), toPoint (toCanonical p)] =
      -Basic.polygonSignedArea [toPoint (toCanonical p), toPoint (toCanonical b),
        toPoint (toCanonical c), toPoint (toCanonical q)]
    rw [quadrilateral_weight, quadrilateral_weight]
    dsimp only [coordinateTriangleArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change Basic.polygonSignedArea [toPoint (toCanonical a), toPoint (toCanonical q),
      toPoint (toCanonical p)] = -Basic.polygonSignedArea
        [toPoint (toCanonical a), toPoint (toCanonical p), toPoint (toCanonical q)]
    rw [triangle_weight, triangle_weight]
    dsimp only [coordinateTriangleArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Each point in the two Cartesian output lists belongs to its corresponding closed line half. -/
theorem polygons_halves {first last : Canonical} {t : CoordinateTriangle}
    (cache : AffineCut.Cut first last t) :
    (∀ point ∈ (polygons cache).1, 0 ≤ AffineCut.reading true first last (toCanonical point)) ∧
      (∀ point ∈ (polygons cache).2, 0 ≤ AffineCut.reading false first last (toCanonical point)) := by
  have halves := polygonsFromWork_halves first last cache.original cache.classification cache.work
  constructor
  · intro point member
    change point ∈ (polygonsFromWork first last cache.original cache.classification cache.work).1.map
      toPoint at member
    obtain ⟨original, present, equal⟩ := Purelib.Data.List.Map.mem_map.mp member
    cases equal
    exact halves.1 original present
  · intro point member
    change point ∈ (polygonsFromWork first last cache.original cache.classification cache.work).2.map
      toPoint at member
    obtain ⟨original, present, equal⟩ := Purelib.Data.List.Map.mem_map.mp member
    cases equal
    exact halves.2 original present

/-- Read the coordinate perpendicular to a given axis-aligned cut. -/
@[expose] def cutCoordinate (axis : Axis) (point : Point Rational) : Rational :=
  match axis with
  | .x => point.x
  | .y => point.y

/-- Every output vertex is on the appropriate inclusive side of the original axis cut. -/
theorem polygons_axis_halves (axis : Axis) (cut : Rational) (t : CoordinateTriangle)
    (cache : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) t) :
    (∀ point ∈ (polygons cache).1, cutCoordinate axis point ≤ cut) ∧
      (∀ point ∈ (polygons cache).2, cut ≤ cutCoordinate axis point) := by
  have halves := polygons_halves cache
  cases axis with
  | x =>
      constructor
      · intro point member
        have inside := halves.1 point member
        change 0 ≤ AffineCut.level (lineStart .x cut) (lineEnd .x cut) (toCanonical point) at inside
        rw [level_x] at inside
        change 0 ≤ cut - point.x at inside
        exact Arithmetic.le_of_sub_nonneg_direct inside
      · intro point member
        have inside := halves.2 point member
        change 0 ≤ -AffineCut.level (lineStart .x cut) (lineEnd .x cut) (toCanonical point) at inside
        rw [level_x] at inside
        change 0 ≤ -(cut - point.x) at inside
        have neg : -(cut - point.x) = point.x - cut := by ring1
        rw [neg] at inside
        exact Arithmetic.le_of_sub_nonneg_direct inside
  | y =>
      constructor
      · intro point member
        have inside := halves.1 point member
        change 0 ≤ AffineCut.level (lineStart .y cut) (lineEnd .y cut) (toCanonical point) at inside
        rw [level_y] at inside
        change 0 ≤ cut - point.y at inside
        exact Arithmetic.le_of_sub_nonneg_direct inside
      · intro point member
        have inside := halves.2 point member
        change 0 ≤ -AffineCut.level (lineStart .y cut) (lineEnd .y cut) (toCanonical point) at inside
        rw [level_y] at inside
        change 0 ≤ -(cut - point.y) at inside
        have neg : -(cut - point.y) = point.y - cut := by ring1
        rw [neg] at inside
        exact Arithmetic.le_of_sub_nonneg_direct inside

/-- The two polygons read from one axis-cut cache have the original signed weight. -/
theorem polygons_weight (axis : Axis) (cut : Rational) (t : CoordinateTriangle)
    (cache : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) t) :
    Basic.polygonSignedArea (polygons cache).1 + Basic.polygonSignedArea (polygons cache).2 =
      coordinateTriangleArea t.first t.second t.third := by
  have total := polygonsFromWork_weight axis cut cache.original cache.classification cache.work
  change Basic.polygonSignedArea (polygons cache).1 + Basic.polygonSignedArea (polygons cache).2 =
    coordinateTriangleArea cache.original.first cache.original.second cache.original.third at total
  rw [cache.original_eq] at total
  exact total

/-- Reversing either returned ordered polygon negates its signed shoelace weight. -/
theorem polygons_reverse_weight {first last : Canonical} {t : CoordinateTriangle}
    (cache : AffineCut.Cut first last t) :
    Basic.polygonSignedArea (polygons cache).1.reverse = -Basic.polygonSignedArea (polygons cache).1 ∧
      Basic.polygonSignedArea (polygons cache).2.reverse = -Basic.polygonSignedArea (polygons cache).2 :=
  ⟨Operations.exercise_9_7 _, Operations.exercise_9_7 _⟩

/-- The total weight of an independently cut triangle changes sign under input reversal.

Both cuts are built from their own original ordered inputs; this claim concerns
only the total weight and does not identify their individual polygon lists.
-/
theorem reversed_input_total (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (forward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (backward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a c b)) :
    Basic.polygonSignedArea (polygons backward).1 + Basic.polygonSignedArea (polygons backward).2 =
      -(Basic.polygonSignedArea (polygons forward).1 + Basic.polygonSignedArea (polygons forward).2) := by
  rw [polygons_weight axis cut (triangle a c b) backward,
    polygons_weight axis cut (triangle a b c) forward]
  dsimp only [triangle, coordinateTriangleArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Compute the total axis cut, retaining the original vertices and actual branch work. -/
@[expose] def build (axis : Axis) (cut : Rational) (a b c : Point Rational) :
    AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c) :=
  AffineCut.build (lineStart axis cut) (lineEnd axis cut) (triangle a b c)

/-- A triangle on the cutting line appears in original order on both sides.

The branch and work are read from the supplied cut; the classification
certificate rules out a one-sided or crossing branch for this input.
-/
theorem polygons_on_line (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (cache : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (onLine : AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut) (triangle a b c)) :
    polygons cache = ([a, b, c], [a, b, c]) := by
  have classified : AffineCut.classify (lineStart axis cut) (lineEnd axis cut) (triangle a b c) =
      .inl ⟨(), onLine⟩ := by
    unfold AffineCut.classify
    exact dite_eq_left onLine
  rcases cache with ⟨original, originalEq, branch, branchEq, work⟩
  cases originalEq
  cases branch with
  | inl line =>
      change ([toPoint (toCanonical a), toPoint (toCanonical b), toPoint (toCanonical c)],
        [toPoint (toCanonical a), toPoint (toCanonical b), toPoint (toCanonical c)]) = _
      cases a; cases b; cases c; rfl
  | inr rest =>
      have impossible := branchEq.trans classified
      cases impossible

/-- If exactly the first two occurrences lie on the line, boundary readback keeps both in order. -/
theorem boundary_first_two (first last a b c : Canonical)
    (firstOn : AffineCut.level first last a = 0) (secondOn : AffineCut.level first last b = 0)
    (thirdOff : AffineCut.level first last c ≠ 0) :
    (boundary first last ⟨a, b, c⟩).map toPoint = [toPoint a, toPoint b] := by
  change (([a, b, c].filter (fun point => decide (AffineCut.level first last point = 0))).map toPoint) = _
  rw [Filter.filter_cons_of_pos (predicate := fun point => decide (AffineCut.level first last point = 0))
    (head := a) (decide_eq_true firstOn)]
  rw [Filter.filter_cons_of_pos (predicate := fun point => decide (AffineCut.level first last point = 0))
    (head := b) (decide_eq_true secondOn)]
  rw [Filter.filter_cons_of_neg (predicate := fun point => decide (AffineCut.level first last point = 0))
    (head := c) (fun h => thirdOff (of_decide_eq_true h))]
  rfl

/-- An original point below the axis cut lies in its positive affine half-plane. -/
theorem coordinate_in_lower (axis : Axis) (cut : Rational) (point : Point Rational)
    (inside : cutCoordinate axis point ≤ cut) :
    0 ≤ AffineCut.reading true (lineStart axis cut) (lineEnd axis cut) (toCanonical point) := by
  cases axis with
  | x =>
      change 0 ≤ AffineCut.level (lineStart .x cut) (lineEnd .x cut) (toCanonical point)
      rw [level_x]
      exact Arithmetic.sub_nonneg_direct inside
  | y =>
      change 0 ≤ AffineCut.level (lineStart .y cut) (lineEnd .y cut) (toCanonical point)
      rw [level_y]
      exact Arithmetic.sub_nonneg_direct inside

/-- A nontrivial triangle in the lower axis half retains its boundary on the opposite side. -/
theorem polygons_lower (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (cache : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (inside : AffineCut.InHalf true (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (offLine : ¬ AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut) (triangle a b c)) :
    polygons cache = ([a, b, c], (boundary (lineStart axis cut) (lineEnd axis cut) (triangle a b c)).map toPoint) := by
  have classified : AffineCut.classify (lineStart axis cut) (lineEnd axis cut) (triangle a b c) =
      .inr (.inl ⟨true, inside, offLine⟩) := by
    unfold AffineCut.classify
    rw [dite_eq_right offLine]
    change 0 ≤ AffineCut.level (lineStart axis cut) (lineEnd axis cut) (triangle a b c).first ∧
      0 ≤ AffineCut.level (lineStart axis cut) (lineEnd axis cut) (triangle a b c).second ∧
        0 ≤ AffineCut.level (lineStart axis cut) (lineEnd axis cut) (triangle a b c).third at inside
    rw [dite_eq_left inside]
  rcases cache with ⟨original, originalEq, branch, branchEq, work⟩
  cases originalEq
  cases branch with
  | inl line =>
      have impossible := branchEq.trans classified
      cases impossible
  | inr rest =>
    cases rest with
    | inr apex =>
        have impossible := branchEq.trans classified
        cases impossible
    | inl side =>
        rcases side with ⟨positive, evidence⟩
        cases positive with
        | false =>
            have impossible := branchEq.trans classified
            cases impossible
        | true =>
            change ([toPoint (toCanonical a), toPoint (toCanonical b), toPoint (toCanonical c)], _) = _
            cases a; cases b; cases c; rfl

/-- A lower-half triangle and its reversed input have opposite weights on each side.

The original and reversed cuts each retain their own classification and work.
The opposite side contains only boundary occurrences and has zero weight.
-/
theorem polygons_lower_reverse_weight (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (forward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (backward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a c b))
    (inside : AffineCut.InHalf true (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (offLine : ¬ AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut) (triangle a b c)) :
    Basic.polygonSignedArea (polygons backward).1 = -Basic.polygonSignedArea (polygons forward).1 ∧
      Basic.polygonSignedArea (polygons backward).2 = -Basic.polygonSignedArea (polygons forward).2 := by
  have reversedInside : AffineCut.InHalf true (lineStart axis cut) (lineEnd axis cut)
      (triangle a c b) := ⟨inside.1, inside.2.2, inside.2.1⟩
  have reversedOff : ¬ AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut)
      (triangle a c b) := fun h => offLine ⟨h.1, h.2.2, h.2.1⟩
  rw [polygons_lower axis cut a b c forward inside offLine,
    polygons_lower axis cut a c b backward reversedInside reversedOff]
  constructor
  · change Basic.polygonSignedArea [toPoint (toCanonical a), toPoint (toCanonical c),
      toPoint (toCanonical b)] = -Basic.polygonSignedArea
        [toPoint (toCanonical a), toPoint (toCanonical b), toPoint (toCanonical c)]
    rw [triangle_weight, triangle_weight]
    dsimp only [coordinateTriangleArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change Basic.polygonSignedArea ((boundary (lineStart axis cut) (lineEnd axis cut)
      (triangle a c b)).map toPoint) = -Basic.polygonSignedArea
        ((boundary (lineStart axis cut) (lineEnd axis cut) (triangle a b c)).map toPoint)
    rw [boundary_weight_zero axis cut (triangle a c b), boundary_weight_zero axis cut (triangle a b c)]
    ring1

/-- A nontrivial triangle in the upper axis half retains its boundary on the opposite side. -/
theorem polygons_upper (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (cache : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (inside : AffineCut.InHalf false (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (offLine : ¬ AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut) (triangle a b c)) :
    polygons cache = ((boundary (lineStart axis cut) (lineEnd axis cut) (triangle a b c)).map toPoint,
      [a, b, c]) := by
  let first := lineStart axis cut
  let last := lineEnd axis cut
  let t := triangle a b c
  have nonpositive {value : Rational} (h : 0 ≤ -value) : value ≤ 0 := by
    have same : -value = 0 - value := by ring1
    rw [same] at h
    exact Arithmetic.le_of_sub_nonneg_direct h
  have lower : AffineCut.level first last t.first ≤ 0 ∧
      AffineCut.level first last t.second ≤ 0 ∧ AffineCut.level first last t.third ≤ 0 :=
    ⟨nonpositive inside.1, nonpositive inside.2.1, nonpositive inside.2.2⟩
  have notUpper : ¬ (0 ≤ AffineCut.level first last t.first ∧
      0 ≤ AffineCut.level first last t.second ∧ 0 ≤ AffineCut.level first last t.third) := by
    intro upper
    apply offLine
    exact ⟨Fraction.Order.Basic.le_antisymm _ _ lower.1 upper.1,
      Fraction.Order.Basic.le_antisymm _ _ lower.2.1 upper.2.1,
      Fraction.Order.Basic.le_antisymm _ _ lower.2.2 upper.2.2⟩
  have classified : AffineCut.classify first last t =
      .inr (.inl ⟨false, inside, offLine⟩) := by
    unfold AffineCut.classify
    rw [dite_eq_right offLine, dite_eq_right notUpper, dite_eq_left lower]
  rcases cache with ⟨original, originalEq, branch, branchEq, work⟩
  cases originalEq
  cases branch with
  | inl line =>
      have impossible := branchEq.trans classified
      cases impossible
  | inr rest =>
    cases rest with
    | inr apex =>
        have impossible := branchEq.trans classified
        cases impossible
    | inl side =>
        rcases side with ⟨positive, evidence⟩
        cases positive with
        | true =>
            have impossible := branchEq.trans classified
            cases impossible
        | false =>
            change (_, [toPoint (toCanonical a), toPoint (toCanonical b), toPoint (toCanonical c)]) = _
            cases a; cases b; cases c; rfl

/-- An upper-half triangle and its reversed input have opposite weights on each side. -/
theorem polygons_upper_reverse_weight (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (forward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (backward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a c b))
    (inside : AffineCut.InHalf false (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (offLine : ¬ AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut) (triangle a b c)) :
    Basic.polygonSignedArea (polygons backward).1 = -Basic.polygonSignedArea (polygons forward).1 ∧
      Basic.polygonSignedArea (polygons backward).2 = -Basic.polygonSignedArea (polygons forward).2 := by
  have reversedInside : AffineCut.InHalf false (lineStart axis cut) (lineEnd axis cut)
      (triangle a c b) := ⟨inside.1, inside.2.2, inside.2.1⟩
  have reversedOff : ¬ AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut)
      (triangle a c b) := fun h => offLine ⟨h.1, h.2.2, h.2.1⟩
  rw [polygons_upper axis cut a b c forward inside offLine,
    polygons_upper axis cut a c b backward reversedInside reversedOff]
  constructor
  · change Basic.polygonSignedArea ((boundary (lineStart axis cut) (lineEnd axis cut)
      (triangle a c b)).map toPoint) = -Basic.polygonSignedArea
        ((boundary (lineStart axis cut) (lineEnd axis cut) (triangle a b c)).map toPoint)
    rw [boundary_weight_zero axis cut (triangle a c b), boundary_weight_zero axis cut (triangle a b c)]
    ring1
  · change Basic.polygonSignedArea [toPoint (toCanonical a), toPoint (toCanonical c),
      toPoint (toCanonical b)] = -Basic.polygonSignedArea
        [toPoint (toCanonical a), toPoint (toCanonical b), toPoint (toCanonical c)]
    rw [triangle_weight, triangle_weight]
    dsimp only [coordinateTriangleArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- An on-line triangle and its reversed input have opposite weights on both retained copies. -/
theorem polygons_on_line_reverse_weight (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (forward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (backward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a c b))
    (onLine : AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut) (triangle a b c)) :
    Basic.polygonSignedArea (polygons backward).1 = -Basic.polygonSignedArea (polygons forward).1 ∧
      Basic.polygonSignedArea (polygons backward).2 = -Basic.polygonSignedArea (polygons forward).2 := by
  have reversedLine : AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut) (triangle a c b) :=
    ⟨onLine.1, onLine.2.2, onLine.2.1⟩
  rw [polygons_on_line axis cut a b c forward onLine,
    polygons_on_line axis cut a c b backward reversedLine]
  have reverse : Basic.polygonSignedArea [a, c, b] = -Basic.polygonSignedArea [a, b, c] := by
    change Basic.polygonSignedArea [toPoint (toCanonical a), toPoint (toCanonical c),
      toPoint (toCanonical b)] = -Basic.polygonSignedArea
        [toPoint (toCanonical a), toPoint (toCanonical b), toPoint (toCanonical c)]
    rw [triangle_weight, triangle_weight]
    dsimp only [coordinateTriangleArea]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact ⟨reverse, reverse⟩

/-- A triangle in either closed half has per-side signed reversal, including on-line cases. -/
theorem polygons_one_sided_reverse_weight (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (forward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (backward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a c b))
    (side : Bool)
    (inside : AffineCut.InHalf side (lineStart axis cut) (lineEnd axis cut) (triangle a b c)) :
    Basic.polygonSignedArea (polygons backward).1 = -Basic.polygonSignedArea (polygons forward).1 ∧
      Basic.polygonSignedArea (polygons backward).2 = -Basic.polygonSignedArea (polygons forward).2 := by
  if onLine : AffineCut.OnLine (lineStart axis cut) (lineEnd axis cut) (triangle a b c) then
    exact polygons_on_line_reverse_weight axis cut a b c forward backward onLine
  else
    cases side with
    | false => exact polygons_upper_reverse_weight axis cut a b c forward backward inside onLine
    | true => exact polygons_lower_reverse_weight axis cut a b c forward backward inside onLine

/-- Independently cutting a triangle and its reversal negates each side's signed weight.

Each cut retains its own original vertices and computed intersection cache.
The finite classifier handles both closed half-planes, line occurrences and
genuine crossings, including repeated vertices and endpoint intersections.
-/
theorem polygons_input_reverse_weight (axis : Axis) (cut : Rational) (a b c : Point Rational)
    (forward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a b c))
    (backward : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) (triangle a c b)) :
    Basic.polygonSignedArea (polygons backward).1 = -Basic.polygonSignedArea (polygons forward).1 ∧
      Basic.polygonSignedArea (polygons backward).2 = -Basic.polygonSignedArea (polygons forward).2 := by
  let first := lineStart axis cut
  let last := lineEnd axis cut
  let t := triangle a b c
  let u := triangle a c b
  by_cases upper : 0 ≤ AffineCut.level first last t.first ∧
      0 ≤ AffineCut.level first last t.second ∧ 0 ≤ AffineCut.level first last t.third
  · exact polygons_one_sided_reverse_weight axis cut a b c forward backward true upper
  · by_cases lower : AffineCut.level first last t.first ≤ 0 ∧
        AffineCut.level first last t.second ≤ 0 ∧ AffineCut.level first last t.third ≤ 0
    · have nonnegativeNeg {value : Rational} (h : value ≤ 0) : 0 ≤ -value := by
        have zero : -(0 : Rational) = 0 := by ring1
        exact Eq.mp (congrArg (fun bound : Rational => bound ≤ -value) zero)
          (Arithmetic.neg_le_neg_direct h)
      have inside : AffineCut.InHalf false first last t :=
        ⟨nonnegativeNeg lower.1, nonnegativeNeg lower.2.1, nonnegativeNeg lower.2.2⟩
      exact polygons_one_sided_reverse_weight axis cut a b c forward backward false inside
    · have reverseUpper : ¬ (0 ≤ AffineCut.level first last u.first ∧
          0 ≤ AffineCut.level first last u.second ∧ 0 ≤ AffineCut.level first last u.third) :=
        fun h => upper ⟨h.1, h.2.2, h.2.1⟩
      have reverseLower : ¬ (AffineCut.level first last u.first ≤ 0 ∧
          AffineCut.level first last u.second ≤ 0 ∧ AffineCut.level first last u.third ≤ 0) :=
        fun h => lower ⟨h.1, h.2.2, h.2.1⟩
      have forwardChoice : cachedChoice forward = some (signChoice first last t) :=
        (cachedChoice_eq forward).trans (crossingChoice_of_crossing first last t upper lower)
      have backwardChoice : cachedChoice backward = some (signChoice first last u) :=
        (cachedChoice_eq backward).trans (crossingChoice_of_crossing first last u reverseUpper reverseLower)
      have reversed := signChoice_reverse first last t upper lower
      change (signChoice first last t).2 = (signChoice first last u).2 ∧
        (AffineCut.rotate t (signChoice first last t).1).first =
          (AffineCut.rotate u (signChoice first last u).1).first ∧
        (AffineCut.rotate t (signChoice first last t).1).second =
          (AffineCut.rotate u (signChoice first last u).1).third ∧
        (AffineCut.rotate t (signChoice first last t).1).third =
          (AffineCut.rotate u (signChoice first last u).1).second at reversed
      have otherChoice : cachedChoice backward =
          some ((signChoice first last u).1, (signChoice first last t).2) := by
        rw [reversed.1]
        exact backwardChoice
      exact polygons_chosen_reverse_weight forward backward
        (signChoice first last t).1 (signChoice first last u).1 (signChoice first last t).2
        forwardChoice otherChoice reversed.2.1 reversed.2.2.1 reversed.2.2.2

end Purelib.Geometry.Triangles.ClippedTriangle
