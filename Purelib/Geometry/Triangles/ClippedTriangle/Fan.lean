module

meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Geometry.Triangles.ClippedTriangle
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Triangles.SignedArea

/-! # Axis cuts of ordered triangle fans

Each original occurrence retains its affine cut cache. The ordered
selected fans consume those same polygons and preserve the signed reading.
-/

@[expose] public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open ClippedTriangle
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List

/-- A convex combination of two nonnegative rational readings is nonnegative. -/
private theorem interpolate_nonnegative {a b time : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    0 ≤ a + time * (b - a) := by
  have remaining := Arithmetic.sub_nonneg_direct timeUpper
  have sum := Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct remaining ha)
    (Arithmetic.mul_nonneg_direct timeLower hb)
  have zero : (0 : Rational) + 0 = 0 := by ring1
  rw [zero] at sum
  have equal : a + time * (b - a) = (1 - time) * a + time * b := by ring1
  rw [equal]
  exact sum

/-- An actual segment between two points in a closed half-plane stays in that half-plane. -/
private theorem segment_in_half (positive : Bool) (first last start finish : Canonical) (time : Rational)
    (startInside : 0 ≤ AffineCut.reading positive first last start)
    (finishInside : 0 ≤ AffineCut.reading positive first last finish)
    (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    0 ≤ AffineCut.reading positive first last
      (Purelib.Geometry.Rational.Affine.line start (finish - start) time) := by
  rw [AffineCut.reading_affine]
  exact interpolate_nonnegative startInside finishInside timeLower timeUpper

/-- A cyclic reordering retains every prior half-plane bound on the triangle. -/
private theorem rotate_in_half (positive : Bool) (beforeFirst beforeLast : Canonical)
    (t : CoordinateTriangle) (turn : Fin 3)
    (inside : AffineCut.InHalf positive beforeFirst beforeLast t) :
    AffineCut.InHalf positive beforeFirst beforeLast (AffineCut.rotate t turn) := by
  have firstCorner : 0 ≤ AffineCut.reading positive beforeFirst beforeLast (AffineCut.corner t 0) := by
    rw [AffineCut.corner_zero]
    exact inside.1
  have secondCorner : 0 ≤ AffineCut.reading positive beforeFirst beforeLast (AffineCut.corner t 1) := by
    rw [AffineCut.corner_one]
    exact inside.2.1
  have thirdCorner : 0 ≤ AffineCut.reading positive beforeFirst beforeLast (AffineCut.corner t 2) := by
    rw [AffineCut.corner_two]
    exact inside.2.2
  have corners : ∀ i : Fin 3, 0 ≤ AffineCut.reading positive beforeFirst beforeLast
      (AffineCut.corner t i) :=
    Fin.cases firstCorner (Fin.cases secondCorner (Fin.cases thirdCorner (fun impossible => nomatch impossible)))
  have rotated (i : Fin 3) : 0 ≤ AffineCut.reading positive beforeFirst beforeLast
      (AffineCut.corner (AffineCut.rotate t turn) i) := by
    rw [AffineCut.rotate_corners]
    exact corners _
  have h0 := rotated 0
  have h1 := rotated 1
  have h2 := rotated 2
  rw [AffineCut.corner_zero] at h0
  rw [AffineCut.corner_one] at h1
  rw [AffineCut.corner_two] at h2
  exact ⟨h0, h1, h2⟩

/-- Both cached crossing points preserve every half-plane containing the original triangle.

The points use the actual retained fractions and cyclic original corners, including
fractions equal to one and repeated corner occurrences.
-/
private theorem crossing_preserves_half {first last : Canonical} {t : CoordinateTriangle}
    {apex : AffineCut.Apex first last t} (cache : AffineCut.CrossingCache first last t apex)
    (positive : Bool) (beforeFirst beforeLast : Canonical)
    (inside : AffineCut.InHalf positive beforeFirst beforeLast t) :
    0 ≤ AffineCut.reading positive beforeFirst beforeLast cache.points.1 ∧
      0 ≤ AffineCut.reading positive beforeFirst beforeLast cache.points.2 := by
  have rotated := rotate_in_half positive beforeFirst beforeLast t apex.1 inside
  rw [← cache.original_eq] at rotated
  rw [cache.points_eq]
  exact ⟨segment_in_half positive beforeFirst beforeLast _ _ _ rotated.1 rotated.2.1
      cache.bounds.1.1.le cache.bounds.1.2,
    segment_in_half positive beforeFirst beforeLast _ _ _ rotated.1 rotated.2.2
      cache.bounds.2.1.le cache.bounds.2.2⟩

/-- Both ordered crossing lists inherit a half-plane containing the input triangle. -/
private theorem crossing_lists_preserve_half {first last : Canonical} {t : CoordinateTriangle}
    {apex : AffineCut.Apex first last t} (cache : AffineCut.CrossingCache first last t apex)
    (positive : Bool) (beforeFirst beforeLast : Canonical)
    (inside : AffineCut.InHalf positive beforeFirst beforeLast t) :
    (∀ point ∈ [cache.original.first, cache.points.1, cache.points.2],
      0 ≤ AffineCut.reading positive beforeFirst beforeLast point) ∧
    (∀ point ∈ [cache.points.1, cache.original.second, cache.original.third, cache.points.2],
      0 ≤ AffineCut.reading positive beforeFirst beforeLast point) := by
  have rotated := rotate_in_half positive beforeFirst beforeLast t apex.1 inside
  rw [← cache.original_eq] at rotated
  have points := crossing_preserves_half cache positive beforeFirst beforeLast inside
  constructor
  · exact vertices_in_half positive beforeFirst beforeLast
      ⟨cache.original.first, cache.points.1, cache.points.2⟩ ⟨rotated.1, points.1, points.2⟩
  · intro point member
    rcases Membership.mem_cons.mp member with same | member
    · cases same; exact points.1
    · rcases Membership.mem_cons.mp member with same | member
      · cases same; exact rotated.2.1
      · rcases Membership.mem_cons.mp member with same | member
        · cases same; exact rotated.2.2
        · rcases Membership.mem_cons.mp member with same | member
          · cases same; exact points.2
          · exact (List.not_mem_nil member).elim

/-- Both lists from each cut branch retain any earlier half-plane containing the input triangle. -/
private theorem polygonsFromWork_preserves_half (first last : Canonical) (t : CoordinateTriangle)
    (branch : AffineCut.Classification first last t)
    (work : AffineCut.Classification.Work first last t branch)
    (positive : Bool) (beforeFirst beforeLast : Canonical)
    (inside : AffineCut.InHalf positive beforeFirst beforeLast t) :
    let pair := polygonsFromWork first last t branch work
    (∀ point ∈ pair.1, 0 ≤ AffineCut.reading positive beforeFirst beforeLast point) ∧
      (∀ point ∈ pair.2, 0 ≤ AffineCut.reading positive beforeFirst beforeLast point) := by
  have original := vertices_in_half positive beforeFirst beforeLast t inside
  have boundaryInside : ∀ point ∈ boundary first last t,
      0 ≤ AffineCut.reading positive beforeFirst beforeLast point := by
    intro point member
    exact original point (Filter.mem_filter.mp member).1
  cases branch with
  | inl line =>
      exact ⟨original, original⟩
  | inr branch =>
    cases branch with
    | inl side =>
      rcases side with ⟨flag, certificate⟩
      cases flag with
      | false => exact ⟨boundaryInside, original⟩
      | true => exact ⟨original, boundaryInside⟩
    | inr apex =>
      rcases apex with ⟨turn, flag, readings⟩
      cases flag with
      | false =>
          have lists := crossing_lists_preserve_half work.val positive beforeFirst beforeLast inside
          change (∀ point ∈ [work.val.points.1, work.val.original.second, work.val.original.third,
              work.val.points.2], 0 ≤ AffineCut.reading positive beforeFirst beforeLast point) ∧
            (∀ point ∈ [work.val.original.first, work.val.points.1, work.val.points.2],
              0 ≤ AffineCut.reading positive beforeFirst beforeLast point)
          exact ⟨lists.2, lists.1⟩
      | true =>
          have lists := crossing_lists_preserve_half work.val positive beforeFirst beforeLast inside
          change (∀ point ∈ [work.val.original.first, work.val.points.1, work.val.points.2],
              0 ≤ AffineCut.reading positive beforeFirst beforeLast point) ∧
            (∀ point ∈ [work.val.points.1, work.val.original.second, work.val.original.third,
              work.val.points.2], 0 ≤ AffineCut.reading positive beforeFirst beforeLast point)
          exact lists

/-- The two actual Cartesian polygons preserve every previous closed half-plane. -/
theorem polygons_preserve_half {first last : Canonical} {t : CoordinateTriangle}
    (cache : AffineCut.Cut first last t) (positive : Bool) (beforeFirst beforeLast : Canonical)
    (inside : AffineCut.InHalf positive beforeFirst beforeLast t) :
    (∀ point ∈ (polygons cache).1,
      0 ≤ AffineCut.reading positive beforeFirst beforeLast (toCanonical point)) ∧
    (∀ point ∈ (polygons cache).2,
      0 ≤ AffineCut.reading positive beforeFirst beforeLast (toCanonical point)) := by
  have originalInside : AffineCut.InHalf positive beforeFirst beforeLast cache.original := by
    rw [cache.original_eq]
    exact inside
  have halves := polygonsFromWork_preserves_half first last cache.original cache.classification cache.work
    positive beforeFirst beforeLast originalInside
  constructor
  · intro point member
    change point ∈ (polygonsFromWork first last cache.original cache.classification cache.work).1.map
      toPoint at member
    obtain ⟨original, present, equal⟩ := Map.mem_map.mp member
    cases equal
    exact halves.1 original present
  · intro point member
    change point ∈ (polygonsFromWork first last cache.original cache.classification cache.work).2.map
      toPoint at member
    obtain ⟨original, present, equal⟩ := Map.mem_map.mp member
    cases equal
    exact halves.2 original present

set_option genInjectivity false in
/-- The retained cut work for each ordered occurrence of an input triangle. -/
inductive Cuts (axis : Axis) (cut : Rational) : List CoordinateTriangle → Type where
  /-- No triangle occurrences remain. -/
  | nil : Cuts axis cut []
  /-- Retain the actual cut cache and the remaining occurrences. -/
  | cons (t : CoordinateTriangle) (cache : AffineCut.Cut (lineStart axis cut) (lineEnd axis cut) t)
      {rest : List CoordinateTriangle} (tail : Cuts axis cut rest) : Cuts axis cut (t :: rest)

constructive_injectivity Cuts

/-- Cut every input occurrence once, retaining all classifications and intersections. -/
def cutAll (axis : Axis) (cut : Rational) : (ts : List CoordinateTriangle) → Cuts axis cut ts
  | [] => .nil
  | t :: rest => .cons t (ClippedTriangle.build axis cut (toPoint t.first) (toPoint t.second) (toPoint t.third))
      (cutAll axis cut rest)

/-- Select the lower side when `lowerSide` is true, otherwise the upper side. -/
def selected (lowerSide : Bool) (pair : List (Point Rational) × List (Point Rational)) :
    List (Point Rational) := if lowerSide then pair.1 else pair.2

/-- Retain the opposite side, including boundary occurrences. -/
def discarded (lowerSide : Bool) (pair : List (Point Rational) × List (Point Rational)) :
    List (Point Rational) := if lowerSide then pair.2 else pair.1

/-- Sum the signed weights of an ordered list of polygons. -/
def polygonSum : List (List (Point Rational)) → Rational
  | [] => 0
  | p :: rest => Basic.polygonSignedArea p + polygonSum rest

/-- Read all selected polygons in the order of their original triangle occurrences. -/
def selectedPolygons {axis cut ts} (lowerSide : Bool) : Cuts axis cut ts → List (List (Point Rational))
  | .nil => []
  | .cons _ cache tail => selected lowerSide (polygons cache) :: selectedPolygons lowerSide tail

/-- Read all discarded polygons in the order of their original triangle occurrences. -/
def discardedPolygons {axis cut ts} (lowerSide : Bool) : Cuts axis cut ts → List (List (Point Rational))
  | .nil => []
  | .cons _ cache tail => discarded lowerSide (polygons cache) :: discardedPolygons lowerSide tail

/-- Select the first retained polygon occurrence as the fan center.

The empty polygon has no triangles, so its arbitrary fallback is never emitted.
-/
def fanCenter : List (Point Rational) → Point Rational
  | [] => ⟨0, 0⟩
  | first :: _ => first

/-- Every triangle in a fan traversal inherits a half-plane containing its retained points. -/
private theorem fanAux_in_half (positive : Bool) (firstLine lastLine : Canonical)
    (center first current : Point Rational) (rest : List (Point Rational))
    (centerInside : 0 ≤ AffineCut.reading positive firstLine lastLine (toCanonical center))
    (firstInside : 0 ≤ AffineCut.reading positive firstLine lastLine (toCanonical first))
    (currentInside : 0 ≤ AffineCut.reading positive firstLine lastLine (toCanonical current))
    (restInside : ∀ point ∈ rest, 0 ≤ AffineCut.reading positive firstLine lastLine (toCanonical point)) :
    ∀ triangle ∈ CoordinateFan.trianglesAux center first current rest,
      AffineCut.InHalf positive firstLine lastLine triangle := by
  induction rest generalizing current with
  | nil =>
      intro triangle member
      change triangle ∈ [CoordinateFan.triangle center current first] at member
      have equal := Membership.mem_singleton.mp member
      cases equal
      exact ⟨centerInside, currentInside, firstInside⟩
  | cons next rest ih =>
      have nextInside := restInside next (List.Mem.head rest)
      have tailInside : ∀ point ∈ rest,
          0 ≤ AffineCut.reading positive firstLine lastLine (toCanonical point) := by
        intro point member
        exact restInside point (List.Mem.tail next member)
      intro triangle member
      change triangle ∈ CoordinateFan.triangle center current next ::
        CoordinateFan.trianglesAux center first next rest at member
      cases member with
      | head => exact ⟨centerInside, currentInside, nextInside⟩
      | tail _ member => exact ih next nextInside tailInside triangle member

/-- The first-vertex fan of a polygon stays in any half-plane containing its vertices. -/
private theorem fan_in_half (positive : Bool) (firstLine lastLine : Canonical)
    (polygon : List (Point Rational))
    (inside : ∀ point ∈ polygon, 0 ≤ AffineCut.reading positive firstLine lastLine (toCanonical point)) :
    ∀ triangle ∈ CoordinateFan.triangles (fanCenter polygon) polygon,
      AffineCut.InHalf positive firstLine lastLine triangle := by
  cases polygon with
  | nil =>
      intro triangle member
      exact (List.not_mem_nil member).elim
  | cons first rest =>
      have firstInside := inside first (List.Mem.head rest)
      have restInside : ∀ point ∈ rest,
          0 ≤ AffineCut.reading positive firstLine lastLine (toCanonical point) := by
        intro point member
        exact inside point (List.Mem.tail first member)
      exact fanAux_in_half positive firstLine lastLine first first first rest
        firstInside firstInside firstInside restInside

/-- Triangulate every selected polygon about its first occurrence, in order. -/
def selectedTriangles {axis cut ts} (lowerSide : Bool) : Cuts axis cut ts → List CoordinateTriangle
  | .nil => []
  | .cons _ cache tail =>
      CoordinateFan.triangles (fanCenter (selected lowerSide (polygons cache)))
        (selected lowerSide (polygons cache)) ++ selectedTriangles lowerSide tail

/-- A cyclic traversal emits one triangle per supplied polygon occurrence. -/
private theorem fanAux_length (center first current : Point Rational) (rest : List (Point Rational)) :
    (CoordinateFan.trianglesAux center first current rest).length = rest.length + 1 := by
  induction rest generalizing current with
  | nil => rfl
  | cons next rest ih =>
      change (CoordinateFan.trianglesAux center first next rest).length + 1 = (rest.length + 1) + 1
      rw [ih]

/-- A fan retains the exact number of polygon occurrences, including degenerate edges. -/
theorem fan_length (center : Point Rational) (polygon : List (Point Rational)) :
    (CoordinateFan.triangles center polygon).length = polygon.length := by
  cases polygon with
  | nil => rfl
  | cons first rest => exact fanAux_length center first first rest

/-- A selected fan from one original cut contains at most four triangle occurrences. -/
theorem selectedFan_length {first last : Canonical} {t : CoordinateTriangle}
    (side : Bool) (cache : AffineCut.Cut first last t) :
    (CoordinateFan.triangles (fanCenter (selected side (polygons cache)))
      (selected side (polygons cache))).length ≤ 4 := by
  rw [fan_length]
  cases side with
  | false => exact (polygons_length cache).2
  | true => exact (polygons_length cache).1

/-- Cutting an ordered list emits at most four fan triangles per input occurrence.

The estimate applies to either half-plane and counts repeated and zero-area
triangles with their original multiplicity.
-/
theorem selectedTriangles_length {axis cut ts} (side : Bool) (work : Cuts axis cut ts) :
    (selectedTriangles side work).length ≤ 4 * ts.length := by
  induction work with
  | nil => exact Nat.le_refl 0
  | @cons t cache rest tail ih =>
      change (CoordinateFan.triangles (fanCenter (selected side (polygons cache)))
        (selected side (polygons cache)) ++ selectedTriangles side tail).length ≤ 4 * (rest.length + 1)
      rw [Append.length_append]
      have h := selectedFan_length side cache
      omega0

/-- Selected fans preserve any earlier half-plane satisfied by every input triangle. -/
theorem selectedTriangles_preserve_half {axis cut ts} (side : Bool) (work : Cuts axis cut ts)
    (positive : Bool) (first last : Canonical)
    (inside : ∀ triangle ∈ ts, AffineCut.InHalf positive first last triangle) :
    ∀ triangle ∈ selectedTriangles side work, AffineCut.InHalf positive first last triangle := by
  induction work with
  | nil =>
      intro triangle member
      exact (List.not_mem_nil member).elim
  | @cons t cache rest tail ih =>
      have firstInside := inside t (List.Mem.head rest)
      have tailInside : ∀ triangle ∈ rest, AffineCut.InHalf positive first last triangle := by
        intro triangle member
        exact inside triangle (List.Mem.tail t member)
      have halves := polygons_preserve_half cache positive first last firstInside
      have polygonInside : ∀ point ∈ selected side (polygons cache),
          0 ≤ AffineCut.reading positive first last (toCanonical point) := by
        cases side with
        | false => exact halves.2
        | true => exact halves.1
      intro triangle member
      change triangle ∈ CoordinateFan.triangles (fanCenter (selected side (polygons cache)))
        (selected side (polygons cache)) ++ selectedTriangles side tail at member
      rcases Membership.mem_append.mp member with member | member
      · exact fan_in_half positive first last _ polygonInside triangle member
      · exact ih tailInside triangle member

/-- Every selected fan triangle lies in the current cut's chosen closed half-plane. -/
theorem selectedTriangles_current_half {axis cut ts} (side : Bool) (work : Cuts axis cut ts) :
    ∀ triangle ∈ selectedTriangles side work,
      AffineCut.InHalf side (lineStart axis cut) (lineEnd axis cut) triangle := by
  induction work with
  | nil =>
      intro triangle member
      exact (List.not_mem_nil member).elim
  | @cons t cache rest tail ih =>
      have halves := polygons_halves cache
      have polygonInside : ∀ point ∈ selected side (polygons cache),
          0 ≤ AffineCut.reading side (lineStart axis cut) (lineEnd axis cut) (toCanonical point) := by
        cases side with
        | false => exact halves.2
        | true => exact halves.1
      intro triangle member
      change triangle ∈ CoordinateFan.triangles (fanCenter (selected side (polygons cache)))
        (selected side (polygons cache)) ++ selectedTriangles side tail at member
      rcases Membership.mem_append.mp member with member | member
      · exact fan_in_half side _ _ _ polygonInside triangle member
      · exact ih triangle member

/-- Each selected polygon retains every earlier half-plane of its input triangles. -/
theorem selectedPolygons_preserve_half {axis cut ts} (side : Bool) (work : Cuts axis cut ts)
    (positive : Bool) (first last : Canonical)
    (inside : ∀ triangle ∈ ts, AffineCut.InHalf positive first last triangle) :
    ∀ polygon ∈ selectedPolygons side work, ∀ point ∈ polygon,
      0 ≤ AffineCut.reading positive first last (toCanonical point) := by
  induction work with
  | nil =>
      intro polygon member
      exact (List.not_mem_nil member).elim
  | @cons t cache rest tail ih =>
      have firstInside := inside t (List.Mem.head rest)
      have tailInside : ∀ triangle ∈ rest, AffineCut.InHalf positive first last triangle := by
        intro triangle member
        exact inside triangle (List.Mem.tail t member)
      intro polygon member
      change polygon ∈ selected side (polygons cache) :: selectedPolygons side tail at member
      cases member with
      | head =>
          have halves := polygons_preserve_half cache positive first last firstInside
          cases side with
          | false => exact halves.2
          | true => exact halves.1
      | tail _ member => exact ih tailInside polygon member

/-- Each selected polygon lies in the current cut's chosen closed half-plane. -/
theorem selectedPolygons_current_half {axis cut ts} (side : Bool) (work : Cuts axis cut ts) :
    ∀ polygon ∈ selectedPolygons side work, ∀ point ∈ polygon,
      0 ≤ AffineCut.reading side (lineStart axis cut) (lineEnd axis cut) (toCanonical point) := by
  induction work with
  | nil =>
      intro polygon member
      exact (List.not_mem_nil member).elim
  | @cons t cache rest tail ih =>
      intro polygon member
      change polygon ∈ selected side (polygons cache) :: selectedPolygons side tail at member
      cases member with
      | head =>
          have halves := polygons_halves cache
          cases side with
          | false => exact halves.2
          | true => exact halves.1
      | tail _ member => exact ih polygon member

/-- Every selected polygon occurrence satisfies the current original axis inequality. -/
theorem selectedPolygons_axis {axis cut ts} (side : Bool) (work : Cuts axis cut ts) :
    ∀ polygon ∈ selectedPolygons side work, ∀ point ∈ polygon,
      if side then cutCoordinate axis point ≤ cut else cut ≤ cutCoordinate axis point := by
  induction work with
  | nil =>
      intro polygon member
      exact (List.not_mem_nil member).elim
  | @cons t cache rest tail ih =>
      intro polygon member
      change polygon ∈ selected side (polygons cache) :: selectedPolygons side tail at member
      cases member with
      | head =>
          have halves := polygons_axis_halves axis cut t cache
          cases side with
          | false => exact halves.2
          | true => exact halves.1
      | tail _ member => exact ih polygon member

/-- The coordinate fan area fold is additive over ordered concatenation. -/
theorem areaSum_append (xs ys : List CoordinateTriangle) :
    CoordinateFan.areaSum (xs ++ ys) = CoordinateFan.areaSum xs + CoordinateFan.areaSum ys := by
  induction xs with
  | nil => change CoordinateFan.areaSum ys = 0 + CoordinateFan.areaSum ys; ring1
  | cons t rest ih =>
      change coordinateTriangleArea t.first t.second t.third + CoordinateFan.areaSum (rest ++ ys) = _
      rw [ih]
      change _ = (coordinateTriangleArea t.first t.second t.third + CoordinateFan.areaSum rest) + _
      ring1

/-- The selected fans have exactly the signed weights of their retained polygons. -/
theorem selected_weight {axis cut ts} (side : Bool) (work : Cuts axis cut ts) :
    CoordinateFan.areaSum (selectedTriangles side work) = polygonSum (selectedPolygons side work) := by
  induction work with
  | nil => rfl
  | @cons t cache rest tail ih =>
      change CoordinateFan.areaSum (CoordinateFan.triangles (fanCenter (selected side (polygons cache)))
          (selected side (polygons cache)) ++
          selectedTriangles side tail) =
        Basic.polygonSignedArea (selected side (polygons cache)) + polygonSum (selectedPolygons side tail)
      rw [areaSum_append, CoordinateFan.signed_area, ih]

/-- A stage conserves signed weight between its selected fan and discarded polygons. -/
theorem cut_weight {axis cut ts} (side : Bool) (work : Cuts axis cut ts) :
    CoordinateFan.areaSum (selectedTriangles side work) +
      polygonSum (discardedPolygons side work) = CoordinateFan.areaSum ts := by
  induction work with
  | nil => change (0 : Rational) + 0 = 0; ring1
  | @cons t cache rest tail ih =>
      change CoordinateFan.areaSum (CoordinateFan.triangles (fanCenter (selected side (polygons cache)))
          (selected side (polygons cache)) ++
          selectedTriangles side tail) +
        (Basic.polygonSignedArea (discarded side (polygons cache)) +
          polygonSum (discardedPolygons side tail)) =
        coordinateTriangleArea t.first t.second t.third + CoordinateFan.areaSum rest
      rw [areaSum_append, CoordinateFan.signed_area]
      have h := polygons_weight axis cut t cache
      have split : Basic.polygonSignedArea (selected side (polygons cache)) +
          Basic.polygonSignedArea (discarded side (polygons cache)) =
            coordinateTriangleArea t.first t.second t.third := by
        cases side with
        | false =>
            change Basic.polygonSignedArea (polygons cache).2 +
              Basic.polygonSignedArea (polygons cache).1 = _
            calc
              _ = Basic.polygonSignedArea (polygons cache).1 +
                    Basic.polygonSignedArea (polygons cache).2 := by ring1
              _ = _ := h
        | true => exact h
      calc
        _ = (Basic.polygonSignedArea (selected side (polygons cache)) +
              Basic.polygonSignedArea (discarded side (polygons cache))) +
            (CoordinateFan.areaSum (selectedTriangles side tail) +
              polygonSum (discardedPolygons side tail)) := by ring1
        _ = _ := by rw [split, ih]

end Purelib.Geometry.Triangles.ClippedTriangle.Fan

end
