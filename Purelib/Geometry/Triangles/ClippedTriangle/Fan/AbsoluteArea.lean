module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Continuation
-- The retained child factory reduces to its three original ordered occurrences.
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.List.Filter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Absolute area of retained cut children

The factors below use the actual intersection fractions retained by a crossing
cache. They apply to either orientation and retain endpoint coincidences.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- The three cached child occurrences have exactly the original absolute area in total.

Each child has a nonnegative factor of the original oriented area; consequently
this equality remains valid for either input orientation and when a cut reaches
an endpoint. The factors and child occurrences are those of the supplied cache.
-/
theorem crossing_children_absolute {first last : Canonical} {t : CoordinateTriangle}
    {apex : AffineCut.Apex first last t} (cache : AffineCut.CrossingCache first last t apex) :
    Fraction.abs (coordinateTriangleArea cache.children.1.first
        cache.children.1.second cache.children.1.third) +
      Fraction.abs (coordinateTriangleArea cache.children.2.1.first
        cache.children.2.1.second cache.children.2.1.third) +
      Fraction.abs (coordinateTriangleArea cache.children.2.2.first
        cache.children.2.2.second cache.children.2.2.third) =
        Fraction.abs (coordinateTriangleArea t.first t.second t.third) := by
  have factor1 : 0 ≤ cache.fractions.1 * cache.fractions.2 :=
    Fraction.Order.Arithmetic.mul_nonneg_direct cache.bounds.1.1.le cache.bounds.2.1.le
  have factor2 : 0 ≤ 1 - cache.fractions.1 :=
    Fraction.Order.Arithmetic.sub_nonneg_direct cache.bounds.1.2
  have factor3 : 0 ≤ cache.fractions.1 * (1 - cache.fractions.2) :=
    Fraction.Order.Arithmetic.mul_nonneg_direct cache.bounds.1.1.le
      (Fraction.Order.Arithmetic.sub_nonneg_direct cache.bounds.2.2)
  rw [cache.areas.1, cache.areas.2.1, cache.areas.2.2,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative factor1,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative factor2,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative factor3,
    cache.original_area]
  ring1

/-- Sum the absolute coordinate areas of the supplied ordered triangle occurrences. -/
@[expose] def absoluteAreaSum : List CoordinateTriangle → Rational
  | [] => 0
  | t :: rest => Fraction.abs (coordinateTriangleArea t.first t.second t.third) + absoluteAreaSum rest

/-- Sum absolute areas of the actual first-occurrence coordinate fan of a polygon. -/
@[expose] def fanAbsoluteArea (polygon : List (Point Rational)) : Rational :=
  absoluteAreaSum (CoordinateFan.triangles (fanCenter polygon) polygon)

private theorem area_first_repeat (a b : Canonical) : coordinateTriangleArea a a b = 0 := by
  dsimp only [coordinateTriangleArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

private theorem area_last_repeat (a b : Canonical) : coordinateTriangleArea a b a = 0 := by
  dsimp only [coordinateTriangleArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- A three-vertex fan has exactly the absolute area of its ordered triangle. -/
theorem fanAbsoluteArea_three (a b c : Point Rational) :
    fanAbsoluteArea [a, b, c] = Fraction.abs (coordinateTriangleArea
      (ClippedTriangle.toCanonical a) (ClippedTriangle.toCanonical b) (ClippedTriangle.toCanonical c)) := by
  change Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
      (ClippedTriangle.toCanonical a) (ClippedTriangle.toCanonical b)) +
    (Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
      (ClippedTriangle.toCanonical b) (ClippedTriangle.toCanonical c)) +
    (Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
      (ClippedTriangle.toCanonical c) (ClippedTriangle.toCanonical a)) + 0)) = _
  rw [area_first_repeat, area_last_repeat, Bounds.Abs.abs_of_nonnegative
    (Fraction.Order.Basic.le_refl 0)]
  ring1

/-- A four-vertex fan has the absolute areas of its two ordered diagonal children. -/
theorem fanAbsoluteArea_four (a b c d : Point Rational) :
    fanAbsoluteArea [a, b, c, d] =
      Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
        (ClippedTriangle.toCanonical b) (ClippedTriangle.toCanonical c)) +
      Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
        (ClippedTriangle.toCanonical c) (ClippedTriangle.toCanonical d)) := by
  change Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
      (ClippedTriangle.toCanonical a) (ClippedTriangle.toCanonical b)) +
    (Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
      (ClippedTriangle.toCanonical b) (ClippedTriangle.toCanonical c)) +
    (Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
      (ClippedTriangle.toCanonical c) (ClippedTriangle.toCanonical d)) +
    (Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
      (ClippedTriangle.toCanonical d) (ClippedTriangle.toCanonical a)) + 0))) = _
  rw [area_first_repeat, area_last_repeat, Bounds.Abs.abs_of_nonnegative
    (Fraction.Order.Basic.le_refl 0)]
  ring1

/-- Empty, singleton and two-vertex first-occurrence fans have zero absolute area. -/
theorem fanAbsoluteArea_short (a b : Point Rational) :
    fanAbsoluteArea [] = 0 ∧ fanAbsoluteArea [a] = 0 ∧ fanAbsoluteArea [a, b] = 0 := by
  have zero : Fraction.abs 0 = 0 := Bounds.Abs.abs_of_nonnegative (Fraction.Order.Basic.le_refl 0)
  constructor
  · rfl
  constructor
  · change Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
        (ClippedTriangle.toCanonical a) (ClippedTriangle.toCanonical a)) + 0 = 0
    rw [area_first_repeat, zero]
    ring1
  · change Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
        (ClippedTriangle.toCanonical a) (ClippedTriangle.toCanonical b)) +
      (Fraction.abs (coordinateTriangleArea (ClippedTriangle.toCanonical a)
        (ClippedTriangle.toCanonical b) (ClippedTriangle.toCanonical a)) + 0) = 0
    rw [area_first_repeat, area_last_repeat, zero]
    ring1

/-- A filtered three-vertex fan has zero area when its complete retained triangle does. -/
private theorem filtered_fan_absolute_zero (keep : Canonical → Bool) (a b c : Canonical)
    (vanishes : keep a = true → keep b = true → keep c = true → coordinateTriangleArea a b c = 0) :
    fanAbsoluteArea (([a, b, c].filter keep).map ClippedTriangle.toPoint) = 0 := by
  cases ha : keep a <;> cases hb : keep b <;> cases hc : keep c
  all_goals
    rw [Purelib.Data.List.Filter.filter_cons, ha]
    rw [Purelib.Data.List.Filter.filter_cons, hb]
    rw [Purelib.Data.List.Filter.filter_cons, hc]
    simp only [-eq_self, -iff_self, ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide +kernel : (false : Bool) ≠ true), List.filter_nil, List.map_cons, List.map_nil]
  · exact (fanAbsoluteArea_short (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)).1
  · exact (fanAbsoluteArea_short (ClippedTriangle.toPoint c) (ClippedTriangle.toPoint a)).2.1
  · exact (fanAbsoluteArea_short (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint a)).2.1
  · exact (fanAbsoluteArea_short (ClippedTriangle.toPoint b) (ClippedTriangle.toPoint c)).2.2
  · exact (fanAbsoluteArea_short (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)).2.1
  · exact (fanAbsoluteArea_short (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint c)).2.2
  · exact (fanAbsoluteArea_short (ClippedTriangle.toPoint a) (ClippedTriangle.toPoint b)).2.2
  · rw [fanAbsoluteArea_three]
    change Fraction.abs (coordinateTriangleArea a b c) = 0
    rw [vanishes ha hb hc]
    exact Bounds.Abs.abs_of_nonnegative (Fraction.Order.Basic.le_refl 0)

/-- Every retained boundary-only polygon has zero absolute first-vertex fan area.

The original filtered occurrences are kept, including coincident and on-line
vertices. If every original vertex is retained, the whole triangle lies on the cut.
-/
theorem boundary_fan_absolute_zero (axis : ClippedTriangle.Axis) (cut : Rational)
    (t : CoordinateTriangle) :
    fanAbsoluteArea ((ClippedTriangle.boundary (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) t).map ClippedTriangle.toPoint) = 0 := by
  let keep (point : Canonical) := decide (AffineCut.level (ClippedTriangle.lineStart axis cut)
    (ClippedTriangle.lineEnd axis cut) point = 0)
  change fanAbsoluteArea (([t.first, t.second, t.third].filter keep).map ClippedTriangle.toPoint) = 0
  exact filtered_fan_absolute_zero keep t.first t.second t.third (fun first second third =>
    ClippedTriangle.onLine_area_zero axis cut t
      ⟨of_decide_eq_true first, of_decide_eq_true second, of_decide_eq_true third⟩)

/-- The actual two crossing polygons' first-vertex fans preserve total absolute area.

The three and four vertex lists use the same retained intersection points and
cyclic original as the crossing cache. Degenerate endpoint occurrences remain.
-/
theorem crossing_fans_absolute {first last : Canonical} {t : CoordinateTriangle}
    {apex : AffineCut.Apex first last t} (cache : AffineCut.CrossingCache first last t apex) :
    fanAbsoluteArea [ClippedTriangle.toPoint cache.original.first,
        ClippedTriangle.toPoint cache.points.1, ClippedTriangle.toPoint cache.points.2] +
      fanAbsoluteArea [ClippedTriangle.toPoint cache.points.1,
        ClippedTriangle.toPoint cache.original.second, ClippedTriangle.toPoint cache.original.third,
        ClippedTriangle.toPoint cache.points.2] =
      Fraction.abs (coordinateTriangleArea t.first t.second t.third) := by
  rw [fanAbsoluteArea_three, fanAbsoluteArea_four]
  have total := crossing_children_absolute cache
  rw [cache.children_eq] at total
  change Fraction.abs (coordinateTriangleArea cache.original.first cache.points.1 cache.points.2) +
      Fraction.abs (coordinateTriangleArea cache.points.1 cache.original.second cache.original.third) +
        Fraction.abs (coordinateTriangleArea cache.points.1 cache.original.third cache.points.2) = _ at total
  change Fraction.abs (coordinateTriangleArea cache.original.first cache.points.1 cache.points.2) +
      (Fraction.abs (coordinateTriangleArea cache.points.1 cache.original.second cache.original.third) +
        Fraction.abs (coordinateTriangleArea cache.points.1 cache.original.third cache.points.2)) = _
  calc
    _ = (Fraction.abs (coordinateTriangleArea cache.original.first cache.points.1 cache.points.2) +
        Fraction.abs (coordinateTriangleArea cache.points.1 cache.original.second cache.original.third)) +
        Fraction.abs (coordinateTriangleArea cache.points.1 cache.original.third cache.points.2) := by ring1
    _ = _ := total

/-- The actual crossing polygons retain both signed weight and absolute fan area.

The signed equality uses the original polygon weight theorem and its cached
child area sum; the absolute equality additionally uses their nonnegative factors.
-/
theorem crossing_signed_and_fan_absolute {first last : Canonical} {t : CoordinateTriangle}
    {apex : AffineCut.Apex first last t} (cache : AffineCut.CrossingCache first last t apex) :
    let small := [ClippedTriangle.toPoint cache.original.first,
      ClippedTriangle.toPoint cache.points.1, ClippedTriangle.toPoint cache.points.2]
    let large := [ClippedTriangle.toPoint cache.points.1, ClippedTriangle.toPoint cache.original.second,
      ClippedTriangle.toPoint cache.original.third, ClippedTriangle.toPoint cache.points.2]
    Basic.polygonSignedArea small +
        Basic.polygonSignedArea large =
          coordinateTriangleArea t.first t.second t.third ∧
      fanAbsoluteArea small + fanAbsoluteArea large =
        Fraction.abs (coordinateTriangleArea t.first t.second t.third) :=
  ⟨ClippedTriangle.crossing_weight cache, crossing_fans_absolute cache⟩

/-- Every classification branch preserves the original triangle's absolute fan area.

The crossing branch uses the original retained fractions and child occurrences.
The other branches keep the boundary fan, whose every occurrence has zero area.
-/
theorem polygonsFromWork_fan_absolute (axis : ClippedTriangle.Axis) (cut : Rational)
    (t : CoordinateTriangle)
    (branch : AffineCut.Classification (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) t)
    (work : AffineCut.Classification.Work (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) t branch) :
    let pair := ClippedTriangle.polygonsFromWork (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) t branch work
    fanAbsoluteArea (pair.1.map ClippedTriangle.toPoint) +
      fanAbsoluteArea (pair.2.map ClippedTriangle.toPoint) =
        Fraction.abs (coordinateTriangleArea t.first t.second t.third) := by
  have zero : Fraction.abs 0 = 0 := Bounds.Abs.abs_of_nonnegative (Fraction.Order.Basic.le_refl 0)
  cases branch with
  | inl line =>
      change fanAbsoluteArea [ClippedTriangle.toPoint t.first, ClippedTriangle.toPoint t.second,
        ClippedTriangle.toPoint t.third] + fanAbsoluteArea [ClippedTriangle.toPoint t.first,
          ClippedTriangle.toPoint t.second, ClippedTriangle.toPoint t.third] = _
      rw [fanAbsoluteArea_three]
      change Fraction.abs (coordinateTriangleArea t.first t.second t.third) +
        Fraction.abs (coordinateTriangleArea t.first t.second t.third) = _
      rw [ClippedTriangle.onLine_area_zero axis cut t line.property, zero]
      ring1
  | inr branch =>
    cases branch with
    | inl side =>
      cases flag : side.val with
      | false =>
          simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
            ite_eq_right (by decide +kernel : (false : Bool) ≠ true), ClippedTriangle.vertices,
            List.map_cons, List.map_nil]
          rw [boundary_fan_absolute_zero axis cut t, fanAbsoluteArea_three]
          change 0 + Fraction.abs (coordinateTriangleArea t.first t.second t.third) = _
          ring1
      | true =>
          simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
            ite_eq_left (show (true : Bool) = true from rfl), ClippedTriangle.vertices,
            List.map_cons, List.map_nil]
          rw [boundary_fan_absolute_zero axis cut t, fanAbsoluteArea_three]
          change Fraction.abs (coordinateTriangleArea t.first t.second t.third) + 0 = _
          ring1
    | inr apex =>
      cases flag : apex.2.val with
      | false =>
          simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
            ite_eq_right (by decide +kernel : (false : Bool) ≠ true), List.map_cons, List.map_nil]
          have total := (crossing_signed_and_fan_absolute work.val).2
          calc
            _ = fanAbsoluteArea [ClippedTriangle.toPoint work.val.original.first,
                ClippedTriangle.toPoint work.val.points.1, ClippedTriangle.toPoint work.val.points.2] +
              fanAbsoluteArea [ClippedTriangle.toPoint work.val.points.1,
                ClippedTriangle.toPoint work.val.original.second, ClippedTriangle.toPoint work.val.original.third,
                ClippedTriangle.toPoint work.val.points.2] := by ring1
            _ = _ := total
      | true =>
          simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
            ite_eq_left (show (true : Bool) = true from rfl), List.map_cons, List.map_nil]
          exact (crossing_signed_and_fan_absolute work.val).2

/-- Both actual output fans of an original axis cut have exactly its absolute area in total.

This reads the supplied cut's retained polygons and counts every first-vertex
fan occurrence, including repeated and on-line vertices. It applies to either
input orientation and does not assert grid agreement or physical integration.
-/
theorem polygons_fan_absolute (axis : ClippedTriangle.Axis) (cut : Rational)
    (t : CoordinateTriangle) (cache : AffineCut.Cut (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) t) :
    fanAbsoluteArea (ClippedTriangle.polygons cache).1 +
      fanAbsoluteArea (ClippedTriangle.polygons cache).2 =
        Fraction.abs (coordinateTriangleArea t.first t.second t.third) := by
  have total := polygonsFromWork_fan_absolute axis cut cache.original cache.classification cache.work
  change fanAbsoluteArea (ClippedTriangle.polygons cache).1 +
    fanAbsoluteArea (ClippedTriangle.polygons cache).2 =
      Fraction.abs (coordinateTriangleArea cache.original.first cache.original.second cache.original.third) at total
  rw [cache.original_eq] at total
  exact total

/-- The two actual cut polygons retain their signed weight and their absolute fan area.

Both equalities read the same supplied cut; absolute conservation additionally
uses the factors for its actual crossing children rather than signed cancellation.
-/
theorem polygons_signed_and_fan_absolute (axis : ClippedTriangle.Axis) (cut : Rational)
    (t : CoordinateTriangle) (cache : AffineCut.Cut (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) t) :
    Basic.polygonSignedArea (ClippedTriangle.polygons cache).1 +
        Basic.polygonSignedArea (ClippedTriangle.polygons cache).2 =
          coordinateTriangleArea t.first t.second t.third ∧
      fanAbsoluteArea (ClippedTriangle.polygons cache).1 + fanAbsoluteArea (ClippedTriangle.polygons cache).2 =
        Fraction.abs (coordinateTriangleArea t.first t.second t.third) :=
  ⟨ClippedTriangle.polygons_weight axis cut t cache, polygons_fan_absolute axis cut t cache⟩

/-- Selected and discarded fans of the same original cut have the original absolute area in total. -/
theorem selected_discarded_fan_absolute (axis : ClippedTriangle.Axis) (cut : Rational)
    (t : CoordinateTriangle) (cache : AffineCut.Cut (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) t) (side : Bool) :
    fanAbsoluteArea (selected side (ClippedTriangle.polygons cache)) +
      fanAbsoluteArea (discarded side (ClippedTriangle.polygons cache)) =
        Fraction.abs (coordinateTriangleArea t.first t.second t.third) := by
  cases side with
  | false =>
      change fanAbsoluteArea (ClippedTriangle.polygons cache).2 +
        fanAbsoluteArea (ClippedTriangle.polygons cache).1 = _
      have total := (polygons_signed_and_fan_absolute axis cut t cache).2
      calc
        _ = fanAbsoluteArea (ClippedTriangle.polygons cache).1 +
          fanAbsoluteArea (ClippedTriangle.polygons cache).2 := by ring1
        _ = _ := total
  | true => exact (polygons_signed_and_fan_absolute axis cut t cache).2

/-- Concatenating retained triangle occurrences adds their exact absolute areas. -/
theorem absoluteAreaSum_append (first last : List CoordinateTriangle) :
    absoluteAreaSum (first ++ last) = absoluteAreaSum first + absoluteAreaSum last := by
  induction first with
  | nil => change absoluteAreaSum last = 0 + absoluteAreaSum last; ring1
  | cons t rest ih =>
      change Fraction.abs (coordinateTriangleArea t.first t.second t.third) +
        absoluteAreaSum (rest ++ last) =
        (Fraction.abs (coordinateTriangleArea t.first t.second t.third) + absoluteAreaSum rest) +
          absoluteAreaSum last
      rw [ih]
      ring1

/-- Both fans from every retained cut conserve the absolute area of its ordered inputs.

Each selected and opposite fan is read from the same supplied cut cache; repeated
and degenerate occurrences are counted individually.
-/
theorem cut_fans_absolute {axis cut triangles} (side : Bool) (work : Cuts axis cut triangles) :
    absoluteAreaSum (selectedTriangles side work) +
      absoluteAreaSum (selectedTriangles (!side) work) = absoluteAreaSum triangles := by
  induction work with
  | nil => change (0 : Rational) + 0 = 0; ring1
  | @cons t cache rest tail ih =>
      change absoluteAreaSum (CoordinateFan.triangles (fanCenter (selected side (ClippedTriangle.polygons cache)))
          (selected side (ClippedTriangle.polygons cache)) ++ selectedTriangles side tail) +
        absoluteAreaSum (CoordinateFan.triangles (fanCenter (selected (!side) (ClippedTriangle.polygons cache)))
          (selected (!side) (ClippedTriangle.polygons cache)) ++ selectedTriangles (!side) tail) = _
      rw [absoluteAreaSum_append, absoluteAreaSum_append]
      have opposite : selected (!side) (ClippedTriangle.polygons cache) =
          discarded side (ClippedTriangle.polygons cache) := by cases side <;> rfl
      rw [opposite]
      change (fanAbsoluteArea (selected side (ClippedTriangle.polygons cache)) +
        absoluteAreaSum (selectedTriangles side tail)) +
        (fanAbsoluteArea (discarded side (ClippedTriangle.polygons cache)) +
          absoluteAreaSum (selectedTriangles (!side) tail)) = _
      calc
        _ = (fanAbsoluteArea (selected side (ClippedTriangle.polygons cache)) +
            fanAbsoluteArea (discarded side (ClippedTriangle.polygons cache))) +
            (absoluteAreaSum (selectedTriangles side tail) +
              absoluteAreaSum (selectedTriangles (!side) tail)) := by ring1
        _ = _ := by rw [selected_discarded_fan_absolute axis cut t cache side, ih]; rfl

/-- The absolute signed area of a triangle list is bounded by its occurrence mass. -/
theorem areaSum_abs_le (triangles : List CoordinateTriangle) :
    Fraction.abs (CoordinateFan.areaSum triangles) ≤ absoluteAreaSum triangles := by
  induction triangles with
  | nil => exact Fraction.Order.Basic.le_refl _
  | cons t rest ih =>
      change Fraction.abs (coordinateTriangleArea t.first t.second t.third + CoordinateFan.areaSum rest) ≤
        Fraction.abs (coordinateTriangleArea t.first t.second t.third) + absoluteAreaSum rest
      exact Fraction.Order.Basic.le_trans _ _ _ (Bounds.Abs.abs_add_le_direct _ _)
        (Fraction.Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) ih)

/-- The discarded polygons are the opposite selected side of the same cut caches. -/
theorem discarded_eq_opposite {axis cut triangles} (side : Bool) (work : Cuts axis cut triangles) :
    discardedPolygons side work = selectedPolygons (!side) work := by
  induction work with
  | nil => rfl
  | cons triangle cache tail ih =>
      cases side with
      | false =>
          change (ClippedTriangle.polygons cache).1 :: discardedPolygons false tail =
            (ClippedTriangle.polygons cache).1 :: selectedPolygons true tail
          rw [ih, Bool.not_false]
      | true =>
          change (ClippedTriangle.polygons cache).2 :: discardedPolygons true tail =
            (ClippedTriangle.polygons cache).2 :: selectedPolygons false tail
          rw [ih, Bool.not_true]

/-- Both actual fan outputs of a retained cut conserve its input signed weight.

The opposite fans use the same cut caches and retain the discarded polygon
occurrences in their original order, so they can be cut again as explicit data.
-/
theorem cut_fans_weight {axis cut triangles} (side : Bool) (work : Cuts axis cut triangles) :
    CoordinateFan.areaSum (selectedTriangles side work) +
      CoordinateFan.areaSum (selectedTriangles (!side) work) = CoordinateFan.areaSum triangles := by
  rw [selected_weight (!side) work, ← discarded_eq_opposite side work]
  exact cut_weight side work

/-- The actual absolute area discarded by the cuts pays for the signed area lost to those cuts.

Each step uses the selected and opposite triangles from the same
original cut. The absolute loss telescopes even for mixed orientations.
-/
theorem abs_area_sub_continueCuts_le (steps : List (Axis × Rational × Bool)) (faces : List CoordinateTriangle) :
    Fraction.abs (CoordinateFan.areaSum faces - CoordinateFan.areaSum (continueCuts steps faces)) ≤
      absoluteAreaSum faces - absoluteAreaSum (continueCuts steps faces) := by
  induction steps generalizing faces with
  | nil =>
    change Fraction.abs (CoordinateFan.areaSum faces - CoordinateFan.areaSum faces) ≤
      absoluteAreaSum faces - absoluteAreaSum faces
    rw [show CoordinateFan.areaSum faces - CoordinateFan.areaSum faces = 0 by ring1,
      show absoluteAreaSum faces - absoluteAreaSum faces = 0 by ring1]
    decide +kernel
  | cons step rest ih =>
    obtain ⟨axis, cut, side⟩ := step
    let work := cutAll axis cut faces
    let selected := selectedTriangles side work
    let other := selectedTriangles (!side) work
    let kept := continueCuts rest selected
    have signed : CoordinateFan.areaSum selected + CoordinateFan.areaSum other = CoordinateFan.areaSum faces :=
      cut_fans_weight side work
    have mass : absoluteAreaSum selected + absoluteAreaSum other = absoluteAreaSum faces :=
      cut_fans_absolute side work
    change Fraction.abs (CoordinateFan.areaSum faces - CoordinateFan.areaSum kept) ≤
      absoluteAreaSum faces - absoluteAreaSum kept
    rw [← signed, ← mass]
    rw [show CoordinateFan.areaSum selected + CoordinateFan.areaSum other - CoordinateFan.areaSum kept =
      CoordinateFan.areaSum other + (CoordinateFan.areaSum selected - CoordinateFan.areaSum kept) by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans
      ((Arithmetic.add_le_add_direct (areaSum_abs_le other) (ih selected)).trans_eq (by ring1))

/-- The absolute triangle mass can only decrease under continued half-plane selection. -/
theorem continueCuts_mass_le (steps : List (Axis × Rational × Bool)) (faces : List CoordinateTriangle) :
    absoluteAreaSum (continueCuts steps faces) ≤ absoluteAreaSum faces :=
  Arithmetic.le_of_sub_nonneg_direct
    ((Arithmetic.abs_nonneg_direct _).trans (abs_area_sub_continueCuts_le steps faces))

/-- Either unit sign times a rational is bounded by its original absolute value. -/
private theorem signed_le_abs (factor value : Rational) (unit : factor = 1 ∨ factor = -1) :
    factor * value ≤ Fraction.abs value := by
  rcases unit with rfl | rfl
  · exact (show (1 : Rational) * value = value by ring1).trans_le (Basic.le_max_left value (-value))
  · exact (show (-1 : Rational) * value = -value by ring1).trans_le (Basic.le_max_right value (-value))

/-- A selected fan retains any single orientation of the original triangle word. -/
private theorem selected_absolute_of_orientation {axis cut faces} (side : Bool) (work : Cuts axis cut faces)
    (factor : Rational) (unit : factor = 1 ∨ factor = -1)
    (aligned : absoluteAreaSum faces = factor * CoordinateFan.areaSum faces) :
    absoluteAreaSum (selectedTriangles side work) = factor * CoordinateFan.areaSum (selectedTriangles side work) := by
  let selected := selectedTriangles side work
  let opposite := selectedTriangles (!side) work
  have selectedLower := (signed_le_abs factor (CoordinateFan.areaSum selected) unit).trans (areaSum_abs_le selected)
  have oppositeLower := (signed_le_abs factor (CoordinateFan.areaSum opposite) unit).trans (areaSum_abs_le opposite)
  have conserved : absoluteAreaSum selected + absoluteAreaSum opposite =
      factor * CoordinateFan.areaSum selected + factor * CoordinateFan.areaSum opposite := by
    calc
      _ = absoluteAreaSum faces := cut_fans_absolute side work
      _ = factor * CoordinateFan.areaSum faces := aligned
      _ = factor * (CoordinateFan.areaSum selected + CoordinateFan.areaSum opposite) :=
        congrArg (factor * ·) (cut_fans_weight side work).symm
      _ = _ := by ring1
  refine Basic.le_antisymm _ _ ?_ selectedLower
  apply Arithmetic.le_of_add_le_add_right_direct (c := factor * CoordinateFan.areaSum opposite)
  exact (Arithmetic.add_le_add_direct (Basic.le_refl _) oppositeLower).trans_eq conserved

/-- Continued clipping preserves the signed representation of the actual retained absolute mass.

Every selected fan retains the original unit orientation. The absolute area
is folded over the actual continuation pieces. -/
theorem absoluteAreaSum_continueCuts_of_orientation (steps : List (Axis × Rational × Bool))
    (faces : List CoordinateTriangle) (factor : Rational) (unit : factor = 1 ∨ factor = -1)
    (aligned : absoluteAreaSum faces = factor * CoordinateFan.areaSum faces) :
    absoluteAreaSum (continueCuts steps faces) = factor * CoordinateFan.areaSum (continueCuts steps faces) := by
  induction steps generalizing faces with
  | nil => exact aligned
  | cons step rest ih =>
    rcases step with ⟨axis, cut, side⟩
    exact ih _ (selected_absolute_of_orientation side (cutAll axis cut faces) factor unit aligned)

/-- Continued clipping preserves the original fan orientation when its absolute area has one sign.

The same actual selected pieces retain the supplied unit sign. Repeated and
boundary-only outputs contribute their original zero areas.
-/
theorem continueCuts_absolute_of_orientation (steps : List (Axis × Rational × Bool))
    (faces : List CoordinateTriangle) (factor : Rational) (unit : factor = 1 ∨ factor = -1)
    (aligned : absoluteAreaSum faces = factor * CoordinateFan.areaSum faces) :
    Fraction.abs (CoordinateFan.areaSum (continueCuts steps faces)) =
      factor * CoordinateFan.areaSum (continueCuts steps faces) := by
  have retained := absoluteAreaSum_continueCuts_of_orientation steps faces factor unit aligned
  refine Basic.le_antisymm _ _ ?_ (signed_le_abs factor _ unit)
  exact (areaSum_abs_le _).trans_eq retained

end Purelib.Geometry.Triangles.ClippedTriangle.Fan

end
