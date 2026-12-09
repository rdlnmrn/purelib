module
import Purelib.Data.List.Map

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan
-- The original affine-cut child factory must reduce to identify its retained fan triangles.
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Triangles.SignedArea

/-! # Ordered continuations of axis cuts

A continuation executes each actual cut on the fan occurrences produced by the
previous one. Its distribution over occurrence lists reduces a contextual
valuation question to the original individual triangle cut caches.
-/

@[expose] public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Plane (Point)
open Purelib.Data.List
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A cyclic start change selects the same strict crossing apex and side. -/
private theorem signChoice_rotate (first last : Canonical) (triangle : CoordinateTriangle)
    (notUpper : ¬ (0 ≤ AffineCut.level first last triangle.first ∧
      0 ≤ AffineCut.level first last triangle.second ∧ 0 ≤ AffineCut.level first last triangle.third))
    (notLower : ¬ (AffineCut.level first last triangle.first ≤ 0 ∧
      AffineCut.level first last triangle.second ≤ 0 ∧ AffineCut.level first last triangle.third ≤ 0)) :
    let rotated : CoordinateTriangle := ⟨triangle.second, triangle.third, triangle.first⟩
    let originalChoice := ClippedTriangle.signChoice first last triangle
    let rotatedChoice := ClippedTriangle.signChoice first last rotated
    originalChoice.2 = rotatedChoice.2 ∧
      AffineCut.rotate triangle originalChoice.1 = AffineCut.rotate rotated rotatedChoice.1 := by
  by_cases ha : 0 ≤ AffineCut.level first last triangle.first
  · by_cases hb : 0 ≤ AffineCut.level first last triangle.second
    · by_cases hc : 0 ≤ AffineCut.level first last triangle.third
      · exact (notUpper ⟨ha, hb, hc⟩).elim
      · simp only [-eq_self, -iff_self, ClippedTriangle.signChoice, ite_eq_left ha, ite_eq_left hb, ite_eq_right hc]
        exact ⟨rfl, rfl⟩
    · by_cases hc : 0 ≤ AffineCut.level first last triangle.third
      · simp only [-eq_self, -iff_self, ClippedTriangle.signChoice, ite_eq_left ha, ite_eq_right hb, ite_eq_left hc]
        exact ⟨rfl, rfl⟩
      · simp only [-eq_self, -iff_self, ClippedTriangle.signChoice, ite_eq_left ha, ite_eq_right hb, ite_eq_right hc]
        exact ⟨rfl, rfl⟩
  · by_cases hb : 0 ≤ AffineCut.level first last triangle.second
    · by_cases hc : 0 ≤ AffineCut.level first last triangle.third
      · simp only [-eq_self, -iff_self, ClippedTriangle.signChoice, ite_eq_right ha, ite_eq_left hb, ite_eq_left hc]
        exact ⟨rfl, rfl⟩
      · simp only [-eq_self, -iff_self, ClippedTriangle.signChoice, ite_eq_right ha, ite_eq_left hb, ite_eq_right hc]
        exact ⟨rfl, rfl⟩
    · by_cases hc : 0 ≤ AffineCut.level first last triangle.third
      · simp only [-eq_self, -iff_self, ClippedTriangle.signChoice, ite_eq_right ha, ite_eq_right hb, ite_eq_left hc]
        exact ⟨rfl, rfl⟩
      · exact (notLower ⟨(Arithmetic.lt_of_not_ge_direct ha).le,
          (Arithmetic.lt_of_not_ge_direct hb).le, (Arithmetic.lt_of_not_ge_direct hc).le⟩).elim

/-- Cyclic rotations of a crossing retain the same two original polygons. -/
private theorem polygons_rotate_crossing (axis : ClippedTriangle.Axis) (cut : Rational)
    (triangle : CoordinateTriangle)
    (forward : AffineCut.Cut (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle)
    (backward : AffineCut.Cut (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      ⟨triangle.second, triangle.third, triangle.first⟩)
    (notUpper : ¬ (0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
          triangle.first ∧
      0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle.second ∧
      0 ≤ AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle.third))
    (notLower : ¬ (AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
          triangle.first ≤ 0 ∧
      AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle.second ≤ 0 ∧
      AffineCut.level (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle.third ≤ 0)) :
    ClippedTriangle.polygons forward = ClippedTriangle.polygons backward := by
  let first := ClippedTriangle.lineStart axis cut
  let last := ClippedTriangle.lineEnd axis cut
  let rotated : CoordinateTriangle := ⟨triangle.second, triangle.third, triangle.first⟩
  have rotatedUpper : ¬ (0 ≤ AffineCut.level first last rotated.first ∧
      0 ≤ AffineCut.level first last rotated.second ∧ 0 ≤ AffineCut.level first last rotated.third) :=
    fun h => notUpper ⟨h.2.2, h.1, h.2.1⟩
  have rotatedLower : ¬ (AffineCut.level first last rotated.first ≤ 0 ∧
      AffineCut.level first last rotated.second ≤ 0 ∧ AffineCut.level first last rotated.third ≤ 0) :=
    fun h => notLower ⟨h.2.2, h.1, h.2.1⟩
  have selected := signChoice_rotate first last triangle notUpper notLower
  have forwardChoice := (ClippedTriangle.cachedChoice_eq forward).trans
    (ClippedTriangle.crossingChoice_of_crossing first last triangle notUpper notLower)
  have backwardChoice := (ClippedTriangle.cachedChoice_eq backward).trans
    (ClippedTriangle.crossingChoice_of_crossing first last rotated rotatedUpper rotatedLower)
  rcases forward with ⟨original, originalEq, branch, branchEq, work⟩
  cases originalEq
  rcases backward with ⟨otherOriginal, otherOriginalEq, otherBranch, otherBranchEq, otherWork⟩
  cases otherOriginalEq
  change ClippedTriangle.classificationChoice branch =
    some (ClippedTriangle.signChoice first last triangle) at forwardChoice
  change ClippedTriangle.classificationChoice otherBranch =
    some (ClippedTriangle.signChoice first last rotated) at backwardChoice
  cases branch with
  | inl line => cases forwardChoice
  | inr branch =>
    cases branch with
    | inl half => cases forwardChoice
    | inr apex =>
      cases otherBranch with
      | inl line => cases backwardChoice
      | inr otherBranch =>
        cases otherBranch with
        | inl half => cases backwardChoice
        | inr otherApex =>
          have leftSelection : (apex.1, apex.2.val) = ClippedTriangle.signChoice first last triangle :=
            Option.some.inj forwardChoice
          have rightSelection : (otherApex.1, otherApex.2.val) = ClippedTriangle.signChoice first last rotated :=
            Option.some.inj backwardChoice
          have originalEqual : work.val.original = otherWork.val.original :=
            (work.val.original_eq.trans (congrArg (AffineCut.rotate triangle) (congrArg Prod.fst leftSelection))).trans
              (selected.2.trans ((otherWork.val.original_eq.trans
                (congrArg (AffineCut.rotate rotated) (congrArg Prod.fst rightSelection))).symm))
          have sideEqual : apex.2.val = otherApex.2.val :=
            (congrArg Prod.snd leftSelection).trans (selected.1.trans (congrArg Prod.snd rightSelection).symm)
          have fractionsEqual : work.val.fractions = otherWork.val.fractions := by
            rw [work.val.fractions_eq, otherWork.val.fractions_eq, originalEqual, sideEqual]
          have pointsEqual : work.val.points = otherWork.val.points := by
            rw [work.val.points_eq, otherWork.val.points_eq, originalEqual, fractionsEqual]
          change ((ClippedTriangle.polygonsFromWork first last triangle (.inr (.inr apex)) work).1.map
              ClippedTriangle.toPoint,
            (ClippedTriangle.polygonsFromWork first last triangle (.inr (.inr apex)) work).2.map
              ClippedTriangle.toPoint) =
            ((ClippedTriangle.polygonsFromWork first last rotated (.inr (.inr otherApex)) otherWork).1.map
              ClippedTriangle.toPoint,
            (ClippedTriangle.polygonsFromWork first last rotated (.inr (.inr otherApex)) otherWork).2.map
              ClippedTriangle.toPoint)
          cases flag : apex.2.val with
          | false =>
              have otherFlag : otherApex.2.val = false := sideEqual.symm.trans flag
              simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag, otherFlag,
                ite_eq_right (by decide +kernel : (false : Bool) ≠ true), List.map_cons, List.map_nil]
              rw [originalEqual, pointsEqual]
          | true =>
              have otherFlag : otherApex.2.val = true := sideEqual.symm.trans flag
              simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag, otherFlag,
                ite_eq_left (show (true : Bool) = true from rfl), List.map_cons, List.map_nil]
              rw [originalEqual, pointsEqual]

/-- A triangle with its first two vertices equal has zero signed area. -/
private theorem repeated_first_area (first last : Canonical) :
    coordinateTriangleArea first first last = 0 := by
  dsimp only [coordinateTriangleArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- A triangle with its first and last vertices equal has zero signed area. -/
private theorem repeated_last_area (first middle : Canonical) :
    coordinateTriangleArea first middle first = 0 := by
  dsimp only [coordinateTriangleArea]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- A first-vertex triangle fan has zero-area occurrences when its triangle does. -/
private theorem fan_three_zero (first second third : Canonical)
    (zero : coordinateTriangleArea first second third = 0) :
    ∀ triangle ∈ CoordinateFan.triangles (ClippedTriangle.toPoint first)
        [ClippedTriangle.toPoint first, ClippedTriangle.toPoint second, ClippedTriangle.toPoint third],
      coordinateTriangleArea triangle.first triangle.second triangle.third = 0 := by
  intro triangle member
  change triangle ∈ [CoordinateFan.triangle (ClippedTriangle.toPoint first) (ClippedTriangle.toPoint first)
      (ClippedTriangle.toPoint second),
    CoordinateFan.triangle (ClippedTriangle.toPoint first) (ClippedTriangle.toPoint second)
      (ClippedTriangle.toPoint third),
    CoordinateFan.triangle (ClippedTriangle.toPoint first) (ClippedTriangle.toPoint third)
      (ClippedTriangle.toPoint first)] at member
  cases member with
  | head => exact repeated_first_area first second
  | tail _ member =>
    cases member with
    | head => exact zero
    | tail _ member =>
      cases member with
      | head => exact repeated_last_area first third
      | tail _ member => exact (List.not_mem_nil member).elim

/-- A first-vertex quadrilateral fan has zero-area occurrences when both child triangles do. -/
private theorem fan_four_zero (first second third fourth : Canonical)
    (firstZero : coordinateTriangleArea first second third = 0)
    (secondZero : coordinateTriangleArea first third fourth = 0) :
    ∀ triangle ∈ CoordinateFan.triangles (ClippedTriangle.toPoint first)
        [ClippedTriangle.toPoint first, ClippedTriangle.toPoint second,
          ClippedTriangle.toPoint third, ClippedTriangle.toPoint fourth],
      coordinateTriangleArea triangle.first triangle.second triangle.third = 0 := by
  intro triangle member
  change triangle ∈ [CoordinateFan.triangle (ClippedTriangle.toPoint first) (ClippedTriangle.toPoint first)
      (ClippedTriangle.toPoint second),
    CoordinateFan.triangle (ClippedTriangle.toPoint first) (ClippedTriangle.toPoint second)
      (ClippedTriangle.toPoint third),
    CoordinateFan.triangle (ClippedTriangle.toPoint first) (ClippedTriangle.toPoint third)
      (ClippedTriangle.toPoint fourth),
    CoordinateFan.triangle (ClippedTriangle.toPoint first) (ClippedTriangle.toPoint fourth)
      (ClippedTriangle.toPoint first)] at member
  cases member with
  | head => exact repeated_first_area first second
  | tail _ member =>
    cases member with
    | head => exact firstZero
    | tail _ member =>
      cases member with
      | head => exact secondZero
      | tail _ member =>
        cases member with
        | head => exact repeated_last_area first fourth
        | tail _ member => exact (List.not_mem_nil member).elim

/-- A fan traversal on an axis line consists entirely of zero-area triangles. -/
private theorem fanAux_line_zero (axis : ClippedTriangle.Axis) (cut : Rational)
    (center first current : Point Rational) (rest : List (Point Rational))
    (centerLine : AffineCut.level (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) (ClippedTriangle.toCanonical center) = 0)
    (firstLine : AffineCut.level (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) (ClippedTriangle.toCanonical first) = 0)
    (currentLine : AffineCut.level (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) (ClippedTriangle.toCanonical current) = 0)
    (restLine : ∀ point ∈ rest, AffineCut.level (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) (ClippedTriangle.toCanonical point) = 0) :
    ∀ triangle ∈ CoordinateFan.trianglesAux center first current rest,
      coordinateTriangleArea triangle.first triangle.second triangle.third = 0 := by
  induction rest generalizing current with
  | nil =>
      intro triangle member
      change triangle ∈ [CoordinateFan.triangle center current first] at member
      have equal := Membership.mem_singleton.mp member
      cases equal
      exact ClippedTriangle.onLine_area_zero axis cut _ ⟨centerLine, currentLine, firstLine⟩
  | cons next rest ih =>
      have nextLine := restLine next (List.Mem.head rest)
      have tailLine : ∀ point ∈ rest, AffineCut.level (ClippedTriangle.lineStart axis cut)
          (ClippedTriangle.lineEnd axis cut) (ClippedTriangle.toCanonical point) = 0 := by
        intro point member
        exact restLine point (List.Mem.tail next member)
      intro triangle member
      change triangle ∈ CoordinateFan.triangle center current next ::
        CoordinateFan.trianglesAux center first next rest at member
      cases member with
      | head => exact ClippedTriangle.onLine_area_zero axis cut _ ⟨centerLine, currentLine, nextLine⟩
      | tail _ member => exact ih next nextLine tailLine triangle member

/-- A first-vertex fan of an axis-line polygon has only zero-area occurrences. -/
private theorem fan_line_zero (axis : ClippedTriangle.Axis) (cut : Rational)
    (polygon : List (Point Rational))
    (onLine : ∀ point ∈ polygon, AffineCut.level (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) (ClippedTriangle.toCanonical point) = 0) :
    ∀ triangle ∈ CoordinateFan.triangles (fanCenter polygon) polygon,
      coordinateTriangleArea triangle.first triangle.second triangle.third = 0 := by
  cases polygon with
  | nil =>
      intro triangle member
      exact (List.not_mem_nil member).elim
  | cons first rest =>
      have firstLine := onLine first (List.Mem.head rest)
      have restLine : ∀ point ∈ rest, AffineCut.level (ClippedTriangle.lineStart axis cut)
          (ClippedTriangle.lineEnd axis cut) (ClippedTriangle.toCanonical point) = 0 := by
        intro point member
        exact onLine point (List.Mem.tail first member)
      exact fanAux_line_zero axis cut first first first rest firstLine firstLine firstLine restLine

/-- A retained boundary-only polygon has only zero-area first-vertex fan triangles. -/
private theorem fan_boundary_zero (axis : ClippedTriangle.Axis) (cut : Rational)
    (triangle : CoordinateTriangle) :
    ∀ child ∈ CoordinateFan.triangles
        (fanCenter ((ClippedTriangle.boundary (ClippedTriangle.lineStart axis cut)
          (ClippedTriangle.lineEnd axis cut) triangle).map ClippedTriangle.toPoint))
        ((ClippedTriangle.boundary (ClippedTriangle.lineStart axis cut)
          (ClippedTriangle.lineEnd axis cut) triangle).map ClippedTriangle.toPoint),
      coordinateTriangleArea child.first child.second child.third = 0 := by
  apply fan_line_zero
  intro point member
  obtain ⟨original, present, equal⟩ := Map.mem_map.mp member
  cases equal
  exact ClippedTriangle.boundary_level present

/-- Every occurrence in either retained crossing fan has zero area when the input does.

Both fans use the same original crossing cache and the exact first-vertex
triangulation. Endpoint crossings and repeated original vertices are retained.
-/
theorem crossing_fans_zero {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cache : AffineCut.CrossingCache first last triangle apex)
    (zero : coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    (∀ child ∈ CoordinateFan.triangles (ClippedTriangle.toPoint cache.original.first)
        [ClippedTriangle.toPoint cache.original.first, ClippedTriangle.toPoint cache.points.1,
          ClippedTriangle.toPoint cache.points.2],
      coordinateTriangleArea child.first child.second child.third = 0) ∧
    (∀ child ∈ CoordinateFan.triangles (ClippedTriangle.toPoint cache.points.1)
        [ClippedTriangle.toPoint cache.points.1, ClippedTriangle.toPoint cache.original.second,
          ClippedTriangle.toPoint cache.original.third, ClippedTriangle.toPoint cache.points.2],
      coordinateTriangleArea child.first child.second child.third = 0) := by
  have originalZero := cache.original_area.trans zero
  have children := cache.areas
  rw [cache.children_eq] at children
  change coordinateTriangleArea cache.original.first cache.points.1 cache.points.2 = _ ∧
    coordinateTriangleArea cache.points.1 cache.original.second cache.original.third = _ ∧
    coordinateTriangleArea cache.points.1 cache.original.third cache.points.2 = _ at children
  rw [originalZero] at children
  have small : coordinateTriangleArea cache.original.first cache.points.1 cache.points.2 = 0 := by
    rw [children.1]
    ring1
  have largeFirst : coordinateTriangleArea cache.points.1 cache.original.second cache.original.third = 0 := by
    rw [children.2.1]
    ring1
  have largeSecond : coordinateTriangleArea cache.points.1 cache.original.third cache.points.2 = 0 := by
    rw [children.2.2]
    ring1
  exact ⟨fan_three_zero _ _ _ small, fan_four_zero _ _ _ _ largeFirst largeSecond⟩

/-- Every selected fan from a zero-area triangle has zero-area occurrences.

The classification and work are the original retained cut data. A crossing
uses both original cached intersection points; one-sided cases retain the
boundary polygon, including repeated and on-line points.
-/
private theorem polygonsFromWork_fans_zero (axis : ClippedTriangle.Axis) (cut : Rational)
    (triangle : CoordinateTriangle)
    (branch : AffineCut.Classification (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) triangle)
    (work : AffineCut.Classification.Work (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) triangle branch)
    (zero : coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    let pair := ClippedTriangle.polygonsFromWork (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) triangle branch work
    (∀ child ∈ CoordinateFan.triangles (fanCenter (pair.1.map ClippedTriangle.toPoint))
      (pair.1.map ClippedTriangle.toPoint), coordinateTriangleArea child.first child.second child.third = 0) ∧
    (∀ child ∈ CoordinateFan.triangles (fanCenter (pair.2.map ClippedTriangle.toPoint))
      (pair.2.map ClippedTriangle.toPoint), coordinateTriangleArea child.first child.second child.third = 0) := by
  cases branch with
  | inl line =>
      change (∀ child ∈ CoordinateFan.triangles (ClippedTriangle.toPoint triangle.first)
          [ClippedTriangle.toPoint triangle.first, ClippedTriangle.toPoint triangle.second,
            ClippedTriangle.toPoint triangle.third],
          coordinateTriangleArea child.first child.second child.third = 0) ∧ _
      exact ⟨fan_three_zero _ _ _ zero, fan_three_zero _ _ _ zero⟩
  | inr branch =>
    cases branch with
    | inl side =>
      cases flag : side.val with
      | false =>
          constructor <;> intro child member
          · simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
              ite_eq_right (by decide +kernel : (false : Bool) ≠ true), ClippedTriangle.vertices] at member
            exact fan_boundary_zero axis cut triangle child member
          · simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
              ite_eq_right (by decide +kernel : (false : Bool) ≠ true), ClippedTriangle.vertices,
              List.map_cons, List.map_nil, fanCenter] at member
            exact fan_three_zero _ _ _ zero child member
      | true =>
          constructor <;> intro child member
          · simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
              ite_eq_left (show (true : Bool) = true from rfl), ClippedTriangle.vertices,
              List.map_cons, List.map_nil, fanCenter] at member
            exact fan_three_zero _ _ _ zero child member
          · simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
              ite_eq_left (show (true : Bool) = true from rfl), ClippedTriangle.vertices] at member
            exact fan_boundary_zero axis cut triangle child member
    | inr apex =>
      have both := crossing_fans_zero work.val zero
      cases flag : apex.2.val with
      | false =>
          constructor <;> intro child member
          · simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
              ite_eq_right (by decide +kernel : (false : Bool) ≠ true), List.map_cons, List.map_nil,
                fanCenter] at member
            exact both.2 child member
          · simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
              ite_eq_right (by decide +kernel : (false : Bool) ≠ true), List.map_cons, List.map_nil,
                fanCenter] at member
            exact both.1 child member
      | true =>
          constructor <;> intro child member
          · simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
              ite_eq_left (show (true : Bool) = true from rfl), List.map_cons, List.map_nil, fanCenter] at member
            exact both.1 child member
          · simp only [-eq_self, -iff_self, ClippedTriangle.polygonsFromWork, flag,
              ite_eq_left (show (true : Bool) = true from rfl), List.map_cons, List.map_nil, fanCenter] at member
            exact both.2 child member

/-- A retained cut sends every zero-area input occurrence to zero-area selected fans.

This uses the supplied classification and original cached intersections for
each occurrence and retains every generated triangle, including duplicates.
-/
theorem selectedTriangles_zero {axis cut triangles} (side : Bool) (work : Cuts axis cut triangles)
    (zero : ∀ triangle ∈ triangles, coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    ∀ child ∈ selectedTriangles side work, coordinateTriangleArea child.first child.second child.third = 0 := by
  induction work with
  | nil =>
      intro child member
      exact (List.not_mem_nil member).elim
  | @cons triangle cache rest tail ih =>
      have originalZero :
          coordinateTriangleArea cache.original.first cache.original.second cache.original.third = 0 := by
        rw [cache.original_eq]
        exact zero triangle (List.Mem.head rest)
      have both := polygonsFromWork_fans_zero axis cut cache.original cache.classification cache.work originalZero
      change (∀ child ∈ CoordinateFan.triangles (fanCenter (ClippedTriangle.polygons cache).1)
          (ClippedTriangle.polygons cache).1, coordinateTriangleArea child.first child.second child.third = 0) ∧
        (∀ child ∈ CoordinateFan.triangles (fanCenter (ClippedTriangle.polygons cache).2)
          (ClippedTriangle.polygons cache).2, coordinateTriangleArea child.first child.second child.third = 0) at both
      have tailZero : ∀ triangle ∈ rest,
          coordinateTriangleArea triangle.first triangle.second triangle.third = 0 := by
        intro triangle member
        exact zero triangle (List.Mem.tail _ member)
      intro child member
      change child ∈ CoordinateFan.triangles (fanCenter (selected side (ClippedTriangle.polygons cache)))
        (selected side (ClippedTriangle.polygons cache)) ++ selectedTriangles side tail at member
      cases Membership.mem_append.mp member with
      | inl member =>
          cases side with
          | false => exact both.2 child member
          | true => exact both.1 child member
      | inr member => exact ih tailZero child member

/-- Execute ordered axis, boundary and selected-side cuts on the supplied occurrences.

Each stage constructs the original `cutAll` caches and uses their selected
first-vertex polygon fans as the exact input to the next stage.
-/
def continueCuts : List (ClippedTriangle.Axis × Rational × Bool) →
    List CoordinateTriangle → List CoordinateTriangle
  | [], triangles => triangles
  | (axis, cut, side) :: rest, triangles =>
      continueCuts rest (selectedTriangles side (cutAll axis cut triangles))

/-- Any finite actual cut continuation preserves zero area occurrence by occurrence. -/
theorem continueCuts_zero (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangles : List CoordinateTriangle)
    (zero : ∀ triangle ∈ triangles, coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    ∀ triangle ∈ continueCuts steps triangles,
      coordinateTriangleArea triangle.first triangle.second triangle.third = 0 := by
  induction steps generalizing triangles with
  | nil => exact zero
  | cons step rest ih =>
      rcases step with ⟨axis, cut, side⟩
      change ∀ triangle ∈ continueCuts rest (selectedTriangles side (cutAll axis cut triangles)), _
      exact ih _ (selectedTriangles_zero side (cutAll axis cut triangles) zero)

/-- An actual cut preserves concatenation of the input occurrence lists. -/
theorem cutAll_selected_append (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool)
    (first second : List CoordinateTriangle) :
    selectedTriangles side (cutAll axis cut (first ++ second)) =
      selectedTriangles side (cutAll axis cut first) ++ selectedTriangles side (cutAll axis cut second) := by
  induction first with
  | nil => rfl
  | cons triangle rest ih =>
      change _ ++ selectedTriangles side (cutAll axis cut (rest ++ second)) =
        (_ ++ selectedTriangles side (cutAll axis cut rest)) ++ _
      rw [ih, List.append_assoc]

/-- Every finite actual cut continuation preserves ordered concatenation. -/
theorem continueCuts_append (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (first second : List CoordinateTriangle) :
    continueCuts steps (first ++ second) = continueCuts steps first ++ continueCuts steps second := by
  induction steps generalizing first second with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨axis, cut, side⟩
      change continueCuts rest (selectedTriangles side (cutAll axis cut (first ++ second))) = _
      rw [cutAll_selected_append, ih]
      rfl

/-- The signed reading after an actual continuation is additive over input occurrences. -/
theorem continueCuts_area_append (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (first second : List CoordinateTriangle) :
    CoordinateFan.areaSum (continueCuts steps (first ++ second)) =
      CoordinateFan.areaSum (continueCuts steps first) + CoordinateFan.areaSum (continueCuts steps second) := by
  rw [continueCuts_append, areaSum_append]

/-- An empty occurrence list remains empty through every cut continuation. -/
theorem continueCuts_nil (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    continueCuts steps [] = [] := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨axis, cut, side⟩
      change continueCuts rest [] = []
      exact ih

/-- Every actual continuation preserves any half-plane shared by all its inputs. -/
theorem continueCuts_preserve_half (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangles : List CoordinateTriangle) (positive : Bool) (first last : Canonical)
    (inside : ∀ triangle ∈ triangles, AffineCut.InHalf positive first last triangle) :
    ∀ triangle ∈ continueCuts steps triangles, AffineCut.InHalf positive first last triangle := by
  induction steps generalizing triangles with
  | nil => exact inside
  | cons step rest ih =>
      rcases step with ⟨axis, cut, side⟩
      change ∀ triangle ∈ continueCuts rest (selectedTriangles side (cutAll axis cut triangles)), _
      apply ih
      exact selectedTriangles_preserve_half side (cutAll axis cut triangles) positive first last inside

/-- Both closed half-planes force a point onto their common line. -/
private theorem level_eq_zero (first last point : Canonical)
    (positive : 0 ≤ AffineCut.reading true first last point)
    (negative : 0 ≤ AffineCut.reading false first last point) :
    AffineCut.level first last point = 0 := by
  have negative : 0 ≤ -AffineCut.reading true first last point := by
    rw [← AffineCut.reading_opposite true first last point]
    exact negative
  have upper := Arithmetic.neg_le_neg_direct negative
  have reversed : -(-AffineCut.reading true first last point) = AffineCut.reading true first last point := by ring1
  have negZero : -(0 : Rational) = 0 := by ring1
  rw [reversed, negZero] at upper
  exact AffineCut.reading_zero (Basic.le_antisymm _ _ upper positive)

/-- Running concatenated cut sequences uses the first sequence's actual output. -/
theorem continueCuts_steps_append (first last : List (ClippedTriangle.Axis × Rational × Bool))
    (triangles : List CoordinateTriangle) :
    continueCuts (first ++ last) triangles = continueCuts last (continueCuts first triangles) := by
  induction first generalizing triangles with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨axis, cut, side⟩
      exact ih (selectedTriangles side (cutAll axis cut triangles))

/-- Any continuation keeps triangles on an original line, occurrence by occurrence.

Both half-plane certificates are transported through each original cut and
its actual fans, so repeated and degenerate triangles are retained as supplied.
-/
theorem continueCuts_preserve_line (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangles : List CoordinateTriangle) (first last : Canonical)
    (onLine : ∀ triangle ∈ triangles, AffineCut.OnLine first last triangle) :
    ∀ triangle ∈ continueCuts steps triangles, AffineCut.OnLine first last triangle := by
  have halves (positive : Bool) :
      ∀ triangle ∈ triangles, AffineCut.InHalf positive first last triangle := by
    intro triangle member
    have line := onLine triangle member
    exact ⟨ClippedTriangle.line_in_half positive line.1,
      ClippedTriangle.line_in_half positive line.2.1, ClippedTriangle.line_in_half positive line.2.2⟩
  have positive := continueCuts_preserve_half steps triangles true first last (halves true)
  have negative := continueCuts_preserve_half steps triangles false first last (halves false)
  intro triangle member
  have p := positive triangle member
  have n := negative triangle member
  exact ⟨level_eq_zero first last triangle.first p.1 n.1,
    level_eq_zero first last triangle.second p.2.1 n.2.1,
    level_eq_zero first last triangle.third p.2.2 n.2.2⟩

/-- Both fans of supplied cut caches retain any line containing all their inputs. -/
theorem selectedTriangles_preserve_line {axis cut triangles} (side : Bool) (work : Cuts axis cut triangles)
    (first last : Canonical)
    (onLine : ∀ triangle ∈ triangles, AffineCut.OnLine first last triangle) :
    ∀ triangle ∈ selectedTriangles side work, AffineCut.OnLine first last triangle := by
  have halves (positive : Bool) :
      ∀ triangle ∈ triangles, AffineCut.InHalf positive first last triangle := by
    intro triangle member
    have line := onLine triangle member
    exact ⟨ClippedTriangle.line_in_half positive line.1,
      ClippedTriangle.line_in_half positive line.2.1, ClippedTriangle.line_in_half positive line.2.2⟩
  have positive := selectedTriangles_preserve_half side work true first last (halves true)
  have negative := selectedTriangles_preserve_half side work false first last (halves false)
  intro triangle member
  have p := positive triangle member
  have n := negative triangle member
  exact ⟨level_eq_zero first last triangle.first p.1 n.1,
    level_eq_zero first last triangle.second p.2.1 n.2.1,
    level_eq_zero first last triangle.third p.2.2 n.2.2⟩

/-- Every ordered list of triangles on one axis line has zero signed area. -/
theorem areaSum_onLine_zero (axis : ClippedTriangle.Axis) (cut : Rational)
    (triangles : List CoordinateTriangle)
    (onLine : ∀ triangle ∈ triangles,
      AffineCut.OnLine (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle) :
    CoordinateFan.areaSum triangles = 0 := by
  induction triangles with
  | nil => rfl
  | cons triangle rest ih =>
      have first := onLine triangle (List.Mem.head rest)
      have tail : ∀ triangle ∈ rest,
          AffineCut.OnLine (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle := by
        intro triangle member
        exact onLine triangle (List.Mem.tail _ member)
      change coordinateTriangleArea triangle.first triangle.second triangle.third + CoordinateFan.areaSum rest = 0
      rw [ClippedTriangle.onLine_area_zero axis cut triangle first, ih tail]
      rfl

/-- Later actual cuts cannot give signed area to occurrences on an original axis line. -/
theorem continueCuts_onLine_zero (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (triangles : List CoordinateTriangle)
    (onLine : ∀ triangle ∈ triangles,
      AffineCut.OnLine (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle) :
    CoordinateFan.areaSum (continueCuts steps triangles) = 0 :=
  areaSum_onLine_zero axis cut _
    (continueCuts_preserve_line steps triangles (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) onLine)

/-- A triangle in both opposite half-planes lies on their common line. -/
private theorem opposite_halves_onLine (side : Bool) (first last : Canonical)
    (triangle : CoordinateTriangle) (kept : AffineCut.InHalf side first last triangle)
    (opposite : AffineCut.InHalf (!side) first last triangle) :
    AffineCut.OnLine first last triangle := by
  cases side with
  | false =>
      exact ⟨level_eq_zero first last triangle.first opposite.1 kept.1,
        level_eq_zero first last triangle.second opposite.2.1 kept.2.1,
        level_eq_zero first last triangle.third opposite.2.2 kept.2.2⟩
  | true =>
      exact ⟨level_eq_zero first last triangle.first kept.1 opposite.1,
        level_eq_zero first last triangle.second kept.2.1 opposite.2.1,
        level_eq_zero first last triangle.third kept.2.2 opposite.2.2⟩

/-- A cut opposite an input half-plane contributes only its shared boundary later.

This conclusion is derived from both actual half-plane certificates and the
retained fan occurrences. It does not assume exterior area vanishing.
-/
theorem continueCuts_opposite_zero (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (triangles : List CoordinateTriangle)
    (inside : ∀ triangle ∈ triangles,
      AffineCut.InHalf (!side) (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle) :
    CoordinateFan.areaSum (continueCuts ((axis, cut, side) :: steps) triangles) = 0 := by
  let work := cutAll axis cut triangles
  have current := selectedTriangles_current_half side work
  have preserved := selectedTriangles_preserve_half side work (!side)
    (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) inside
  have onLine : ∀ triangle ∈ selectedTriangles side work,
      AffineCut.OnLine (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle := by
    intro triangle member
    exact opposite_halves_onLine side _ _ triangle (current triangle member) (preserved triangle member)
  change CoordinateFan.areaSum (continueCuts steps (selectedTriangles side work)) = 0
  exact continueCuts_onLine_zero steps axis cut _ onLine

/-- A later nested selection meets the earlier discarded fans only on its boundary.

The half-plane inclusion applies to the actual line readings. Both cut caches
and every generated fan occurrence remain those of the original operations.
-/
theorem nestedDiscard_onLine (axis : ClippedTriangle.Axis) (first last : Rational) (side : Bool)
    (triangles : List CoordinateTriangle)
    (included : ∀ point : Canonical,
      0 ≤ AffineCut.reading side (ClippedTriangle.lineStart axis last) (ClippedTriangle.lineEnd axis last) point →
        0 ≤ AffineCut.reading side (ClippedTriangle.lineStart axis first) (ClippedTriangle.lineEnd axis first) point) :
    ∀ triangle ∈ selectedTriangles side
        (cutAll axis last (selectedTriangles (!side) (cutAll axis first triangles))),
      AffineCut.OnLine (ClippedTriangle.lineStart axis first) (ClippedTriangle.lineEnd axis first) triangle := by
  let discarded := selectedTriangles (!side) (cutAll axis first triangles)
  let later := cutAll axis last discarded
  have inOpposite : ∀ triangle ∈ discarded,
      AffineCut.InHalf (!side) (ClippedTriangle.lineStart axis first) (ClippedTriangle.lineEnd axis first) triangle :=
    selectedTriangles_current_half (!side) (cutAll axis first triangles)
  have preserve := selectedTriangles_preserve_half side later (!side)
    (ClippedTriangle.lineStart axis first) (ClippedTriangle.lineEnd axis first) inOpposite
  have current := selectedTriangles_current_half side later
  intro triangle member
  have currentHalf := current triangle member
  have earlierHalf : AffineCut.InHalf side (ClippedTriangle.lineStart axis first)
      (ClippedTriangle.lineEnd axis first) triangle :=
    ⟨included triangle.first currentHalf.1, included triangle.second currentHalf.2.1,
      included triangle.third currentHalf.2.2⟩
  exact opposite_halves_onLine side _ _ triangle earlierHalf (preserve triangle member)

/-- An ordered later selection gives zero continued area to the earlier discarded fans.

The half-plane inclusion is supplied for the actual boundaries. The proof
retains all boundary occurrences and allows every finite later cut sequence.
-/
theorem nestedDiscard_zero (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (first last : Rational) (side : Bool)
    (triangles : List CoordinateTriangle)
    (included : ∀ point : Canonical,
      0 ≤ AffineCut.reading side (ClippedTriangle.lineStart axis last) (ClippedTriangle.lineEnd axis last) point →
        0 ≤ AffineCut.reading side (ClippedTriangle.lineStart axis first) (ClippedTriangle.lineEnd axis first) point) :
    CoordinateFan.areaSum (continueCuts ((axis, last, side) :: steps)
      (selectedTriangles (!side) (cutAll axis first triangles))) = 0 := by
  change CoordinateFan.areaSum (continueCuts steps (selectedTriangles side
    (cutAll axis last (selectedTriangles (!side) (cutAll axis first triangles))))) = 0
  exact continueCuts_onLine_zero steps axis first _ (nestedDiscard_onLine axis first last side triangles included)

/-- A later lower or upper axis half-plane is contained in an earlier one.

For the lower side the later boundary is at most the earlier boundary; for
the upper side the order is reversed. The same closed boundary is allowed.
-/
theorem ordered_half_inclusion (axis : ClippedTriangle.Axis) (first last : Rational)
    (side : Bool) (ordered : if side then last ≤ first else first ≤ last)
    (point : Canonical)
    (inside : 0 ≤ AffineCut.reading side (ClippedTriangle.lineStart axis last)
      (ClippedTriangle.lineEnd axis last) point) :
    0 ≤ AffineCut.reading side (ClippedTriangle.lineStart axis first)
      (ClippedTriangle.lineEnd axis first) point := by
  cases side with
  | true =>
      rw [ClippedTriangle.reading_axis] at inside ⊢
      exact inside.trans (Arithmetic.sub_le_sub_right_direct ordered _)
  | false =>
      have later := AffineCut.reading_opposite true (ClippedTriangle.lineStart axis last)
        (ClippedTriangle.lineEnd axis last) point
      have earlier := AffineCut.reading_opposite true (ClippedTriangle.lineStart axis first)
        (ClippedTriangle.lineEnd axis first) point
      change AffineCut.reading false _ _ _ = -AffineCut.reading true _ _ _ at later earlier
      rw [ClippedTriangle.reading_axis] at later earlier
      rw [later] at inside
      rw [earlier]
      apply inside.trans
      apply Arithmetic.neg_le_neg_direct
      exact Arithmetic.sub_le_sub_right_direct ordered _

/-- Ordered same-axis cuts leave only boundary area from the earlier discarded side.

The supplied tail runs on the actual selected fans, including their original
crossing caches and all repeated or boundary occurrences.
-/
theorem ordered_nestedDiscard_zero (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (first last : Rational) (side : Bool)
    (triangles : List CoordinateTriangle)
    (ordered : if side then last ≤ first else first ≤ last) :
    CoordinateFan.areaSum (continueCuts ((axis, last, side) :: steps)
      (selectedTriangles (!side) (cutAll axis first triangles))) = 0 :=
  nestedDiscard_zero steps axis first last side triangles
    (ordered_half_inclusion axis first last side ordered)

/-- A retained head cache contributes its own fan before the retained tail fans. -/
theorem selectedTriangles_cons {axis cut triangle rest}
    (side : Bool)
    (cache : AffineCut.Cut (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) triangle)
    (tail : Cuts axis cut rest) :
    selectedTriangles side (.cons triangle cache tail) =
      selectedTriangles side (.cons triangle cache .nil) ++ selectedTriangles side tail := by
  change _ ++ selectedTriangles side tail = (_ ++ []) ++ selectedTriangles side tail
  rw [List.append_nil]

/-- The signed defect of splitting before a specified actual cut continuation.

The two fans are obtained from the same supplied original cut caches. A zero
defect is the contextual valuation claim; no such vanishing is assumed here.
-/
def continuationDefect (steps : List (ClippedTriangle.Axis × Rational × Bool))
    {axis cut triangles} (side : Bool) (work : Cuts axis cut triangles) : Rational :=
  CoordinateFan.areaSum (continueCuts steps triangles) -
    CoordinateFan.areaSum (continueCuts steps (selectedTriangles side work)) -
    CoordinateFan.areaSum (continueCuts steps (selectedTriangles (!side) work))

/-- Independently retained cuts of reversed triangles have opposite selected fan readings.

Each side uses its own original classifier and crossing cache. Boundary,
repeated and endpoint occurrences remain in the original first-vertex fans.
-/
theorem selectedTriangles_reverse_weight (axis : ClippedTriangle.Axis) (cut : Rational)
    (a b c : Point Rational)
    (forward : AffineCut.Cut (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (ClippedTriangle.triangle a b c))
    (backward : AffineCut.Cut (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut)
      (ClippedTriangle.triangle a c b)) (side : Bool) :
    CoordinateFan.areaSum (selectedTriangles side (.cons (ClippedTriangle.triangle a c b) backward .nil)) =
      -CoordinateFan.areaSum (selectedTriangles side (.cons (ClippedTriangle.triangle a b c) forward .nil)) := by
  have reversed := ClippedTriangle.polygons_input_reverse_weight axis cut a b c forward backward
  rw [selected_weight, selected_weight]
  change Basic.polygonSignedArea (selected side (ClippedTriangle.polygons backward)) + 0 =
    -(Basic.polygonSignedArea (selected side (ClippedTriangle.polygons forward)) + 0)
  cases side with
  | false =>
      change Basic.polygonSignedArea (ClippedTriangle.polygons backward).2 + 0 =
        -(Basic.polygonSignedArea (ClippedTriangle.polygons forward).2 + 0)
      rw [reversed.2]
      ring1
  | true =>
      change Basic.polygonSignedArea (ClippedTriangle.polygons backward).1 + 0 =
        -(Basic.polygonSignedArea (ClippedTriangle.polygons forward).1 + 0)
      rw [reversed.1]
      ring1

/-- One actual axis cut preserves cancellation of a reversed triangle pair.

Both occurrences are cut independently with their own retained intersections.
This identity is only for the resulting first cut; no later cut is assumed to
preserve a scalar equality of signed readings.
-/
theorem continueCuts_reverse_pair_one (axis : ClippedTriangle.Axis) (cut : Rational)
    (a b c : Point Rational) (side : Bool) :
    CoordinateFan.areaSum (continueCuts [(axis, cut, side)]
      [ClippedTriangle.triangle a b c, ClippedTriangle.triangle a c b]) = 0 := by
  have reversed := selectedTriangles_reverse_weight axis cut a b c
    (ClippedTriangle.build axis cut a b c) (ClippedTriangle.build axis cut a c b) side
  change CoordinateFan.areaSum (continueCuts [(axis, cut, side)] [ClippedTriangle.triangle a c b]) =
    -CoordinateFan.areaSum (continueCuts [(axis, cut, side)] [ClippedTriangle.triangle a b c]) at reversed
  change CoordinateFan.areaSum (continueCuts [(axis, cut, side)]
    ([ClippedTriangle.triangle a b c] ++ [ClippedTriangle.triangle a c b])) = 0
  rw [continueCuts_area_append, reversed]
  ring1

/-- The empty retained cut has zero contextual defect. -/
theorem continuationDefect_nil (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) :
    continuationDefect steps side (Cuts.nil : Cuts axis cut []) = 0 := by
  unfold continuationDefect
  change CoordinateFan.areaSum (continueCuts steps []) -
    CoordinateFan.areaSum (continueCuts steps []) -
    CoordinateFan.areaSum (continueCuts steps []) = 0
  rw [continueCuts_nil]
  rfl

/-- Contextual defects add over the original retained triangle occurrences.

The first summand uses exactly the supplied head cache, and the second uses
the unchanged retained tail. No triangulations are identified or discarded.
-/
theorem continuationDefect_cons (steps : List (ClippedTriangle.Axis × Rational × Bool))
    {axis cut triangle rest} (side : Bool)
    (cache : AffineCut.Cut (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) triangle)
    (tail : Cuts axis cut rest) :
    continuationDefect steps side (.cons triangle cache tail) =
      continuationDefect steps side (.cons triangle cache .nil) + continuationDefect steps side tail := by
  unfold continuationDefect
  rw [selectedTriangles_cons side cache tail, selectedTriangles_cons (!side) cache tail,
    continueCuts_area_append, continueCuts_area_append]
  have input : triangle :: rest = [triangle] ++ rest := rfl
  rw [input, continueCuts_area_append]
  ring1

/-- Without later cuts, each actual retained split has zero signed defect.

This is the original one-cut conservation law, including both sides and all
retained boundary occurrences. It does not establish vanishing after later cuts.
-/
theorem continuationDefect_empty (axis : ClippedTriangle.Axis) (cut : Rational)
    {triangles} (side : Bool) (work : Cuts axis cut triangles) :
    continuationDefect [] side work = 0 := by
  induction work with
  | nil => exact continuationDefect_nil [] axis cut side
  | @cons triangle cache rest tail ih =>
      rw [continuationDefect_cons, ih]
      have single : continuationDefect [] side (.cons triangle cache .nil) = 0 := by
        unfold continuationDefect
        change coordinateTriangleArea triangle.first triangle.second triangle.third + 0 -
          CoordinateFan.areaSum (selectedTriangles side (.cons triangle cache .nil)) -
          CoordinateFan.areaSum (selectedTriangles (!side) (.cons triangle cache .nil)) = 0
        rw [selected_weight, selected_weight]
        cases side with
        | false =>
            change coordinateTriangleArea triangle.first triangle.second triangle.third + 0 -
              (Basic.polygonSignedArea (ClippedTriangle.polygons cache).2 + 0) -
              (Basic.polygonSignedArea (ClippedTriangle.polygons cache).1 + 0) = 0
            rw [← ClippedTriangle.polygons_weight axis cut triangle cache]
            ring1
        | true =>
            change coordinateTriangleArea triangle.first triangle.second triangle.third + 0 -
              (Basic.polygonSignedArea (ClippedTriangle.polygons cache).1 + 0) -
              (Basic.polygonSignedArea (ClippedTriangle.polygons cache).2 + 0) = 0
            rw [← ClippedTriangle.polygons_weight axis cut triangle cache]
            ring1
      rw [single]
      rfl

/-- A list of zero-area occurrences has zero total signed area. -/
private theorem areaSum_zero (triangles : List CoordinateTriangle)
    (zero : ∀ triangle ∈ triangles, coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    CoordinateFan.areaSum triangles = 0 := by
  induction triangles with
  | nil => rfl
  | cons triangle rest ih =>
      have tailZero : ∀ triangle ∈ rest,
          coordinateTriangleArea triangle.first triangle.second triangle.third = 0 := by
        intro triangle member
        exact zero triangle (List.Mem.tail _ member)
      change coordinateTriangleArea triangle.first triangle.second triangle.third + CoordinateFan.areaSum rest = 0
      rw [zero triangle (List.Mem.head rest), ih tailZero]
      rfl

/-- Zero-area occurrences contribute zero after any actual finite cut sequence. -/
theorem continueCuts_zero_area (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangles : List CoordinateTriangle)
    (zero : ∀ triangle ∈ triangles, coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    CoordinateFan.areaSum (continueCuts steps triangles) = 0 :=
  areaSum_zero _ (continueCuts_zero steps triangles zero)

/-- A whole triangle fan has the same continued signed reading as its original occurrence.

The first and last fan triangles retain repeated original vertices. Their zero
area survives the actual continuation, without equating the produced fan lists.
-/
theorem continueCuts_whole_fan (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (first second third : Canonical) :
    CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles (ClippedTriangle.toPoint first)
        [ClippedTriangle.toPoint first, ClippedTriangle.toPoint second, ClippedTriangle.toPoint third])) =
      CoordinateFan.areaSum (continueCuts steps
        [CoordinateFan.triangle (ClippedTriangle.toPoint first)
          (ClippedTriangle.toPoint second) (ClippedTriangle.toPoint third)]) := by
  let firstFan := CoordinateFan.triangle (ClippedTriangle.toPoint first)
    (ClippedTriangle.toPoint first) (ClippedTriangle.toPoint second)
  let middleFan := CoordinateFan.triangle (ClippedTriangle.toPoint first)
    (ClippedTriangle.toPoint second) (ClippedTriangle.toPoint third)
  let lastFan := CoordinateFan.triangle (ClippedTriangle.toPoint first)
    (ClippedTriangle.toPoint third) (ClippedTriangle.toPoint first)
  change CoordinateFan.areaSum (continueCuts steps ([firstFan] ++ ([middleFan] ++ [lastFan]))) =
    CoordinateFan.areaSum (continueCuts steps [middleFan])
  rw [continueCuts_area_append, continueCuts_area_append]
  have firstZero : CoordinateFan.areaSum (continueCuts steps [firstFan]) = 0 := by
    apply continueCuts_zero_area
    intro triangle member
    have equal := Membership.mem_singleton.mp member
    cases equal
    exact repeated_first_area first second
  have lastZero : CoordinateFan.areaSum (continueCuts steps [lastFan]) = 0 := by
    apply continueCuts_zero_area
    intro triangle member
    have equal := Membership.mem_singleton.mp member
    cases equal
    exact repeated_last_area first third
  rw [firstZero, lastZero]
  ring1

/-- A quadrilateral fan's continued signed reading is the sum of its two diagonal children.

The retained fan's first and closing repeated-vertex triangles have zero area
through the actual continuation, even when vertices or cut boundaries coincide.
-/
theorem continueCuts_quadrilateral_fan (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (first second third fourth : Canonical) :
    CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles (ClippedTriangle.toPoint first)
        [ClippedTriangle.toPoint first, ClippedTriangle.toPoint second,
          ClippedTriangle.toPoint third, ClippedTriangle.toPoint fourth])) =
      CoordinateFan.areaSum (continueCuts steps
        [CoordinateFan.triangle (ClippedTriangle.toPoint first)
          (ClippedTriangle.toPoint second) (ClippedTriangle.toPoint third),
         CoordinateFan.triangle (ClippedTriangle.toPoint first)
          (ClippedTriangle.toPoint third) (ClippedTriangle.toPoint fourth)]) := by
  let firstFan := CoordinateFan.triangle (ClippedTriangle.toPoint first)
    (ClippedTriangle.toPoint first) (ClippedTriangle.toPoint second)
  let middleFirst := CoordinateFan.triangle (ClippedTriangle.toPoint first)
    (ClippedTriangle.toPoint second) (ClippedTriangle.toPoint third)
  let middleLast := CoordinateFan.triangle (ClippedTriangle.toPoint first)
    (ClippedTriangle.toPoint third) (ClippedTriangle.toPoint fourth)
  let lastFan := CoordinateFan.triangle (ClippedTriangle.toPoint first)
    (ClippedTriangle.toPoint fourth) (ClippedTriangle.toPoint first)
  change CoordinateFan.areaSum (continueCuts steps
    ([firstFan] ++ ([middleFirst, middleLast] ++ [lastFan]))) =
      CoordinateFan.areaSum (continueCuts steps [middleFirst, middleLast])
  rw [continueCuts_area_append, continueCuts_area_append]
  have firstZero : CoordinateFan.areaSum (continueCuts steps [firstFan]) = 0 := by
    apply continueCuts_zero_area
    intro triangle member
    have equal := Membership.mem_singleton.mp member
    cases equal
    exact repeated_first_area first second
  have lastZero : CoordinateFan.areaSum (continueCuts steps [lastFan]) = 0 := by
    apply continueCuts_zero_area
    intro triangle member
    have equal := Membership.mem_singleton.mp member
    cases equal
    exact repeated_last_area first fourth
  rw [firstZero, lastZero]
  ring1

/-- Both retained crossing fans continue with the same signed reading as their three cached children.

The small and large polygons use the original `CrossingCache` points and fan
centers. The children are the same cached child factory values, in order, and
no equality of their later generated triangle lists is asserted.
-/
theorem crossing_fans_continue (steps : List (ClippedTriangle.Axis × Rational × Bool))
    {first last : Canonical} {triangle : CoordinateTriangle} {apex : AffineCut.Apex first last triangle}
    (cache : AffineCut.CrossingCache first last triangle apex) :
    CoordinateFan.areaSum (continueCuts steps
      (CoordinateFan.triangles (ClippedTriangle.toPoint cache.original.first)
        [ClippedTriangle.toPoint cache.original.first, ClippedTriangle.toPoint cache.points.1,
          ClippedTriangle.toPoint cache.points.2])) +
      CoordinateFan.areaSum (continueCuts steps
        (CoordinateFan.triangles (ClippedTriangle.toPoint cache.points.1)
          [ClippedTriangle.toPoint cache.points.1, ClippedTriangle.toPoint cache.original.second,
            ClippedTriangle.toPoint cache.original.third, ClippedTriangle.toPoint cache.points.2])) =
      CoordinateFan.areaSum (continueCuts steps [cache.children.1, cache.children.2.1, cache.children.2.2]) := by
  rw [continueCuts_whole_fan, continueCuts_quadrilateral_fan, cache.children_eq]
  change CoordinateFan.areaSum (continueCuts steps [_]) +
      CoordinateFan.areaSum (continueCuts steps [_, _]) =
    CoordinateFan.areaSum (continueCuts steps ([_] ++ [_, _]))
  rw [continueCuts_area_append]
  rfl

/-- The signed reading of one triangle after the actual ordered continuation. -/
def continuationReading (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangle : CoordinateTriangle) : Rational :=
  CoordinateFan.areaSum (continueCuts steps [triangle])

/-- Without later cuts, cyclic rotation preserves the reading of one triangle. -/
theorem continuationReading_rotate_empty (triangle : CoordinateTriangle) (turn : Fin 3) :
    continuationReading [] (AffineCut.rotate triangle turn) = continuationReading [] triangle := by
  change coordinateTriangleArea (AffineCut.rotate triangle turn).first (AffineCut.rotate triangle turn).second
    (AffineCut.rotate triangle turn).third + 0 =
      coordinateTriangleArea triangle.first triangle.second triangle.third + 0
  rw [AffineCut.rotate_area]

/-- Without later cuts, splitting an edge at an affine point preserves its signed reading. -/
theorem continuationReading_subdivide_empty (a b c : Canonical) (time : Rational) :
    continuationReading [] ⟨a, b, c⟩ =
      continuationReading [] ⟨a, Affine.line a (b - a) time, c⟩ +
        continuationReading [] ⟨Affine.line a (b - a) time, b, c⟩ := by
  change coordinateTriangleArea a b c + 0 =
    (coordinateTriangleArea a (Affine.line a (b - a) time) c + 0) +
      (coordinateTriangleArea (Affine.line a (b - a) time) b c + 0)
  dsimp only [coordinateTriangleArea, Affine.line, Gaussian.Basic.add_re,
    Gaussian.Basic.add_im, Gaussian.Basic.mul_re,
    Gaussian.Basic.mul_im, Gaussian.Basic.sub_re,
    Gaussian.Basic.sub_im, Gaussian.Cast.ofCoordinate_re,
    Gaussian.Cast.ofCoordinate_im]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Two continued edge subdivisions and cyclic rotation imply the cached crossing reading.

The hypotheses concern the same actual continuation for every displayed
triangle. Both subdivisions use the retained cache fractions, including unit
fractions; the second traverses its original edge in reverse. This theorem
reduces the crossing case to these two general laws without asserting them.
-/
theorem crossing_children_of_subdivision (steps : List (ClippedTriangle.Axis × Rational × Bool))
    {first last : Canonical} {triangle : CoordinateTriangle} {apex : AffineCut.Apex first last triangle}
    (cache : AffineCut.CrossingCache first last triangle apex)
    (rotate : ∀ (value : CoordinateTriangle) (turn : Fin 3),
      continuationReading steps (AffineCut.rotate value turn) = continuationReading steps value)
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩) :
    continuationReading steps triangle =
      CoordinateFan.areaSum (continueCuts steps [cache.children.1, cache.children.2.1, cache.children.2.2]) := by
  let a := cache.original.first
  let b := cache.original.second
  let c := cache.original.third
  let p := cache.points.1
  let q := cache.points.2
  have firstPoint : p = Affine.line a (b - a) cache.fractions.1 := congrArg Prod.fst cache.points_eq
  have lastPoint : q = Affine.line c (a - c) (1 - cache.fractions.2) := by
    have point := congrArg Prod.snd cache.points_eq
    change q = Affine.line a (c - a) cache.fractions.2 at point
    rw [Affine.line_reverse]
    have double : 1 - (1 - cache.fractions.2) = cache.fractions.2 := by ring1
    rw [double]
    exact point
  have lastLower : 0 ≤ 1 - cache.fractions.2 := Arithmetic.sub_nonneg_direct cache.bounds.2.2
  have lastUpper : 1 - cache.fractions.2 ≤ 1 := by
    exact (Arithmetic.sub_le_sub_left_direct cache.bounds.2.1.le 1).trans_eq (by ring1)
  have firstSplit := subdivide a b c cache.fractions.1 cache.bounds.1.1.le cache.bounds.1.2
  rw [← firstPoint] at firstSplit
  have lastSplit := subdivide c a p (1 - cache.fractions.2) lastLower lastUpper
  rw [← lastPoint] at lastSplit
  have originalRotate : continuationReading steps cache.original = continuationReading steps triangle := by
    rw [cache.original_eq]
    exact rotate triangle apex.1
  have middleRotate := rotate (⟨a, p, c⟩ : CoordinateTriangle) 2
  change continuationReading steps ⟨c, a, p⟩ = continuationReading steps ⟨a, p, c⟩ at middleRotate
  have lastRotate := rotate (⟨c, q, p⟩ : CoordinateTriangle) 2
  change continuationReading steps ⟨p, c, q⟩ = continuationReading steps ⟨c, q, p⟩ at lastRotate
  have firstRotate := rotate (⟨q, a, p⟩ : CoordinateTriangle) 1
  change continuationReading steps ⟨a, p, q⟩ = continuationReading steps ⟨q, a, p⟩ at firstRotate
  have children : continuationReading steps ⟨a, p, q⟩ + continuationReading steps ⟨p, b, c⟩ +
      continuationReading steps ⟨p, c, q⟩ =
        CoordinateFan.areaSum (continueCuts steps [cache.children.1, cache.children.2.1, cache.children.2.2]) := by
    rw [cache.children_eq]
    change CoordinateFan.areaSum (continueCuts steps [⟨a, p, q⟩]) +
        CoordinateFan.areaSum (continueCuts steps [⟨p, b, c⟩]) +
        CoordinateFan.areaSum (continueCuts steps [⟨p, c, q⟩]) =
      CoordinateFan.areaSum (continueCuts steps ([⟨a, p, q⟩] ++ ([⟨p, b, c⟩] ++ [⟨p, c, q⟩])))
    rw [continueCuts_area_append, continueCuts_area_append]
    ring1
  calc
    continuationReading steps triangle = continuationReading steps cache.original := originalRotate.symm
    _ = continuationReading steps ⟨a, p, c⟩ + continuationReading steps ⟨p, b, c⟩ := firstSplit
    _ = (continuationReading steps ⟨c, q, p⟩ + continuationReading steps ⟨q, a, p⟩) +
        continuationReading steps ⟨p, b, c⟩ := by rw [← middleRotate, lastSplit]
    _ = continuationReading steps ⟨a, p, q⟩ + continuationReading steps ⟨p, b, c⟩ +
        continuationReading steps ⟨p, c, q⟩ := by rw [← firstRotate, ← lastRotate]; ring1
    _ = _ := children

/-- The continued defect of an original crossing is its original-minus-cached-children reading.

The crossing classification and its retained work build the same original
`Cut`; both selected first-vertex fans are reduced only in signed reading, after
all supplied later cuts. The three actual cached child occurrences are kept.
-/
theorem crossing_defect_children (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (triangle : CoordinateTriangle)
    (apex : AffineCut.Apex (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle)
    (branchEq : (Sum.inr (Sum.inr apex) : AffineCut.Classification
      (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle) =
        AffineCut.classify (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle)
    (work : AffineCut.Classification.Work (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) triangle (.inr (.inr apex))) (side : Bool) :
    let cache : AffineCut.Cut (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle :=
      ⟨triangle, rfl, .inr (.inr apex), branchEq, work⟩
    continuationDefect steps side (.cons triangle cache .nil) =
      CoordinateFan.areaSum (continueCuts steps [triangle]) -
        CoordinateFan.areaSum (continueCuts steps [work.val.children.1, work.val.children.2.1,
          work.val.children.2.2]) := by
  let cache : AffineCut.Cut (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle :=
    ⟨triangle, rfl, .inr (.inr apex), branchEq, work⟩
  change continuationDefect steps side (.cons triangle cache .nil) = _
  unfold continuationDefect
  change CoordinateFan.areaSum (continueCuts steps [triangle]) -
      CoordinateFan.areaSum (continueCuts steps
        (CoordinateFan.triangles (fanCenter (selected side (ClippedTriangle.polygons cache)))
          (selected side (ClippedTriangle.polygons cache)) ++ [])) -
      CoordinateFan.areaSum (continueCuts steps
        (CoordinateFan.triangles (fanCenter (selected (!side) (ClippedTriangle.polygons cache)))
          (selected (!side) (ClippedTriangle.polygons cache)) ++ [])) = _
  rw [List.append_nil, List.append_nil]
  have both := crossing_fans_continue steps work.val
  cases side <;> cases flag : apex.2.val
  all_goals
    first | rw [Bool.not_false] | rw [Bool.not_true]
    simp only [-eq_self, -iff_self, cache, ClippedTriangle.polygons,
      ClippedTriangle.polygonsFromWork, flag, selected, List.map_cons, List.map_nil, fanCenter,
      ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide +kernel : (false : Bool) ≠ true)]
    rw [← both]
    ring1

/-- The cyclic and edge-subdivision laws discharge an actual stored crossing defect.

The original classification and its crossing work are unpacked from the
supplied cut, and the two subdivisions consume that work's cached fractions.
-/
private theorem crossing_defect_of_subdivision (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (triangle : CoordinateTriangle)
    (cache : AffineCut.Cut (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle)
    (side : Bool) (crossing : ClippedTriangle.cachedChoice cache ≠ none)
    (rotate : ∀ (value : CoordinateTriangle) (turn : Fin 3),
      continuationReading steps (AffineCut.rotate value turn) = continuationReading steps value)
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩) :
    continuationDefect steps side (.cons triangle cache .nil) = 0 := by
  rcases cache with ⟨original, originalEq, branch, branchEq, work⟩
  cases originalEq
  change ClippedTriangle.classificationChoice branch ≠ none at crossing
  cases branch with
  | inl line => exact (crossing rfl).elim
  | inr branch =>
    cases branch with
    | inl half => exact (crossing rfl).elim
    | inr apex =>
        have defect := crossing_defect_children steps axis cut triangle apex branchEq work side
        have children := crossing_children_of_subdivision steps work.val rotate subdivide
        rw [defect]
        change continuationReading steps triangle -
          CoordinateFan.areaSum (continueCuts steps [work.val.children.1, work.val.children.2.1,
            work.val.children.2.2]) = 0
        rw [children]
        ring1

/-- A zero-area original split has zero defect under every actual continuation.

This covers degenerate triangles on arbitrary lines, repeated vertices and both
orientations, retaining each supplied cache and all generated fan occurrences.
-/
theorem continuationDefect_zero (steps : List (ClippedTriangle.Axis × Rational × Bool))
    {axis cut triangles} (side : Bool) (work : Cuts axis cut triangles)
    (zero : ∀ triangle ∈ triangles, coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    continuationDefect steps side work = 0 := by
  unfold continuationDefect
  rw [continueCuts_zero_area steps triangles zero,
    continueCuts_zero_area steps _ (selectedTriangles_zero side work zero),
    continueCuts_zero_area steps _ (selectedTriangles_zero (!side) work zero)]
  ring1

/-- An original split on its own line has zero defect under every continuation.

This covers every retained on-line occurrence, including repeated points and
both selected sides, using the supplied cut caches and actual later cuts.
-/
theorem continuationDefect_onLine (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) {triangles} (side : Bool) (work : Cuts axis cut triangles)
    (onLine : ∀ triangle ∈ triangles,
      AffineCut.OnLine (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle) :
    continuationDefect steps side work = 0 := by
  have selected := selectedTriangles_preserve_line side work (ClippedTriangle.lineStart axis cut)
    (ClippedTriangle.lineEnd axis cut) onLine
  have discarded := selectedTriangles_preserve_line (!side) work (ClippedTriangle.lineStart axis cut)
    (ClippedTriangle.lineEnd axis cut) onLine
  unfold continuationDefect
  rw [continueCuts_onLine_zero steps axis cut triangles onLine,
    continueCuts_onLine_zero steps axis cut _ selected,
    continueCuts_onLine_zero steps axis cut _ discarded]
  ring1

/-- A split of triangles already inside one closed half has zero continued defect.

The retained whole-side fan differs from each original triangle only by two
repeated-vertex occurrences. The opposite retained polygon lies on the cut.
Both contributions retain their original cut caches and every later cut.
-/
theorem continuationDefect_inHalf (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) {triangles} (side : Bool) (work : Cuts axis cut triangles)
    (inside : ∀ triangle ∈ triangles,
      AffineCut.InHalf side (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle) :
    continuationDefect steps side work = 0 := by
  induction work with
  | nil => exact continuationDefect_nil steps axis cut side
  | @cons triangle cache rest tail ih =>
      have headInside := inside triangle (List.Mem.head rest)
      have tailInside : ∀ triangle ∈ rest,
          AffineCut.InHalf side (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle := by
        intro triangle member
        exact inside triangle (List.Mem.tail _ member)
      rw [continuationDefect_cons, ih tailInside]
      have single : continuationDefect steps side (.cons triangle cache .nil) = 0 := by
        by_cases onLine : AffineCut.OnLine (ClippedTriangle.lineStart axis cut)
            (ClippedTriangle.lineEnd axis cut) triangle
        · apply continuationDefect_onLine
          intro item member
          have equal := Membership.mem_singleton.mp member
          cases equal
          exact onLine
        · have boundaryZero := continueCuts_zero_area steps _ (fan_boundary_zero axis cut triangle)
          cases side with
          | true =>
              have polygons := ClippedTriangle.polygons_lower axis cut
                (ClippedTriangle.toPoint triangle.first) (ClippedTriangle.toPoint triangle.second)
                (ClippedTriangle.toPoint triangle.third) cache headInside onLine
              change ClippedTriangle.polygons cache =
                ([ClippedTriangle.toPoint triangle.first, ClippedTriangle.toPoint triangle.second,
                    ClippedTriangle.toPoint triangle.third],
                  (ClippedTriangle.boundary (ClippedTriangle.lineStart axis cut)
                    (ClippedTriangle.lineEnd axis cut) triangle).map ClippedTriangle.toPoint) at polygons
              unfold continuationDefect
              change CoordinateFan.areaSum (continueCuts steps [triangle]) -
                CoordinateFan.areaSum (continueCuts steps
                  (CoordinateFan.triangles (fanCenter (selected true (ClippedTriangle.polygons cache)))
                    (selected true (ClippedTriangle.polygons cache)) ++ [])) -
                CoordinateFan.areaSum (continueCuts steps
                  (CoordinateFan.triangles (fanCenter (selected false (ClippedTriangle.polygons cache)))
                    (selected false (ClippedTriangle.polygons cache)) ++ [])) = 0
              rw [List.append_nil, List.append_nil, polygons]
              change CoordinateFan.areaSum (continueCuts steps [triangle]) -
                CoordinateFan.areaSum (continueCuts steps (CoordinateFan.triangles
                  (ClippedTriangle.toPoint triangle.first) [ClippedTriangle.toPoint triangle.first,
                    ClippedTriangle.toPoint triangle.second, ClippedTriangle.toPoint triangle.third])) - _ = 0
              rw [continueCuts_whole_fan]
              change CoordinateFan.areaSum (continueCuts steps [triangle]) -
                CoordinateFan.areaSum (continueCuts steps [triangle]) -
                CoordinateFan.areaSum (continueCuts steps (CoordinateFan.triangles
                  (fanCenter ((ClippedTriangle.boundary (ClippedTriangle.lineStart axis cut)
                    (ClippedTriangle.lineEnd axis cut) triangle).map ClippedTriangle.toPoint))
                  ((ClippedTriangle.boundary (ClippedTriangle.lineStart axis cut)
                    (ClippedTriangle.lineEnd axis cut) triangle).map ClippedTriangle.toPoint))) = 0
              rw [boundaryZero]
              ring1
          | false =>
              have polygons := ClippedTriangle.polygons_upper axis cut
                (ClippedTriangle.toPoint triangle.first) (ClippedTriangle.toPoint triangle.second)
                (ClippedTriangle.toPoint triangle.third) cache headInside onLine
              change ClippedTriangle.polygons cache =
                ((ClippedTriangle.boundary (ClippedTriangle.lineStart axis cut)
                    (ClippedTriangle.lineEnd axis cut) triangle).map ClippedTriangle.toPoint,
                  [ClippedTriangle.toPoint triangle.first, ClippedTriangle.toPoint triangle.second,
                    ClippedTriangle.toPoint triangle.third]) at polygons
              unfold continuationDefect
              change CoordinateFan.areaSum (continueCuts steps [triangle]) -
                CoordinateFan.areaSum (continueCuts steps
                  (CoordinateFan.triangles (fanCenter (selected false (ClippedTriangle.polygons cache)))
                    (selected false (ClippedTriangle.polygons cache)) ++ [])) -
                CoordinateFan.areaSum (continueCuts steps
                  (CoordinateFan.triangles (fanCenter (selected true (ClippedTriangle.polygons cache)))
                    (selected true (ClippedTriangle.polygons cache)) ++ [])) = 0
              rw [List.append_nil, List.append_nil, polygons]
              change CoordinateFan.areaSum (continueCuts steps [triangle]) -
                CoordinateFan.areaSum (continueCuts steps (CoordinateFan.triangles
                  (ClippedTriangle.toPoint triangle.first) [ClippedTriangle.toPoint triangle.first,
                    ClippedTriangle.toPoint triangle.second, ClippedTriangle.toPoint triangle.third])) - _ = 0
              rw [continueCuts_whole_fan]
              change CoordinateFan.areaSum (continueCuts steps [triangle]) -
                CoordinateFan.areaSum (continueCuts steps [triangle]) -
                CoordinateFan.areaSum (continueCuts steps (CoordinateFan.triangles
                  (fanCenter ((ClippedTriangle.boundary (ClippedTriangle.lineStart axis cut)
                    (ClippedTriangle.lineEnd axis cut) triangle).map ClippedTriangle.toPoint))
                  ((ClippedTriangle.boundary (ClippedTriangle.lineStart axis cut)
                    (ClippedTriangle.lineEnd axis cut) triangle).map ClippedTriangle.toPoint))) = 0
              rw [boundaryZero]
              ring1
      rw [single]
      rfl

/-- A cut containing every input occurrence is redundant for every later signed reading.

The cut still constructs its original caches and both selected fans. Its
opposite fans lie on the cut line, and every later actual cut keeps their
signed contribution zero, including boundary and repeated occurrences.
-/
theorem continueCuts_inside (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (triangles : List CoordinateTriangle)
    (inside : ∀ triangle ∈ triangles,
      AffineCut.InHalf side (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle) :
    CoordinateFan.areaSum (continueCuts ((axis, cut, side) :: steps) triangles) =
      CoordinateFan.areaSum (continueCuts steps triangles) := by
  let work := cutAll axis cut triangles
  have chosen := selectedTriangles_preserve_half (!side) work side
    (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) inside
  have opposite := selectedTriangles_current_half (!side) work
  have onLine : ∀ triangle ∈ selectedTriangles (!side) work,
      AffineCut.OnLine (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle := by
    intro triangle member
    exact opposite_halves_onLine side _ _ triangle (chosen triangle member) (opposite triangle member)
  have boundaryZero := continueCuts_onLine_zero steps axis cut _ onLine
  have defect := continuationDefect_inHalf steps axis cut side work inside
  unfold continuationDefect at defect
  rw [boundaryZero] at defect
  change CoordinateFan.areaSum (continueCuts steps (selectedTriangles side work)) =
    CoordinateFan.areaSum (continueCuts steps triangles)
  calc
    CoordinateFan.areaSum (continueCuts steps (selectedTriangles side work)) =
        (CoordinateFan.areaSum (continueCuts steps triangles) -
          CoordinateFan.areaSum (continueCuts steps (selectedTriangles side work)) - 0) +
            CoordinateFan.areaSum (continueCuts steps (selectedTriangles side work)) := by
      rw [defect]
      ring1
    _ = CoordinateFan.areaSum (continueCuts steps triangles) := by ring1

/-- A split has zero continued defect when every later cut contains its original inputs.

Every later half-plane is certified on the original occurrences. The original
cut caches transport those certificates to both fans, so the argument retains
all actual later cuts, including boundaries and degenerate triangles.
-/
theorem continuationDefect_contained (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) {triangles} (side : Bool) (work : Cuts axis cut triangles)
    (inside : ∀ step ∈ steps, ∀ triangle ∈ triangles,
      AffineCut.InHalf step.2.2 (ClippedTriangle.lineStart step.1 step.2.1)
        (ClippedTriangle.lineEnd step.1 step.2.1) triangle) :
    continuationDefect steps side work = 0 := by
  induction steps with
  | nil => exact continuationDefect_empty axis cut side work
  | cons step rest ih =>
      rcases step with ⟨laterAxis, laterCut, laterSide⟩
      have current : ∀ triangle ∈ triangles,
          AffineCut.InHalf laterSide (ClippedTriangle.lineStart laterAxis laterCut)
            (ClippedTriangle.lineEnd laterAxis laterCut) triangle :=
        inside (laterAxis, laterCut, laterSide) (List.Mem.head rest)
      have tail : ∀ step ∈ rest, ∀ triangle ∈ triangles,
          AffineCut.InHalf step.2.2 (ClippedTriangle.lineStart step.1 step.2.1)
            (ClippedTriangle.lineEnd step.1 step.2.1) triangle := by
        intro step member
        exact inside step (List.Mem.tail _ member)
      have kept := selectedTriangles_preserve_half side work laterSide
        (ClippedTriangle.lineStart laterAxis laterCut) (ClippedTriangle.lineEnd laterAxis laterCut) current
      have discarded := selectedTriangles_preserve_half (!side) work laterSide
        (ClippedTriangle.lineStart laterAxis laterCut) (ClippedTriangle.lineEnd laterAxis laterCut) current
      unfold continuationDefect
      rw [continueCuts_inside rest laterAxis laterCut laterSide triangles current,
        continueCuts_inside rest laterAxis laterCut laterSide _ kept,
        continueCuts_inside rest laterAxis laterCut laterSide _ discarded]
      exact ih tail

/-- A closed-half certificate holds for the sole retained triangle occurrence. -/
private theorem singleton_in_half (side : Bool) (first last : Canonical) (triangle : CoordinateTriangle)
    (inside : AffineCut.InHalf side first last triangle) :
    ∀ value ∈ [triangle], AffineCut.InHalf side first last value := by
  intro value member
  have equal := Membership.mem_singleton.mp member
  cases equal
  exact inside

/-- Cyclic inputs have the same next reading when the current selected half contains them. -/
private theorem rotateOne_inside (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (triangle : CoordinateTriangle)
    (inside : AffineCut.InHalf side (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) triangle)
    (later : continuationReading steps ⟨triangle.second, triangle.third, triangle.first⟩ =
      continuationReading steps triangle) :
    continuationReading ((axis, cut, side) :: steps) ⟨triangle.second, triangle.third, triangle.first⟩ =
      continuationReading ((axis, cut, side) :: steps) triangle := by
  have rotatedInside : AffineCut.InHalf side (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨triangle.second, triangle.third, triangle.first⟩ :=
    ⟨inside.2.1, inside.2.2, inside.1⟩
  change CoordinateFan.areaSum (continueCuts ((axis, cut, side) :: steps)
      [⟨triangle.second, triangle.third, triangle.first⟩]) =
    CoordinateFan.areaSum (continueCuts ((axis, cut, side) :: steps) [triangle])
  rw [continueCuts_inside steps axis cut side _ (singleton_in_half side _ _ _ rotatedInside),
    continueCuts_inside steps axis cut side _ (singleton_in_half side _ _ _ inside)]
  exact later

/-- Cyclic inputs have zero next reading when the opposite half contains them. -/
private theorem rotateOne_opposite (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) (side : Bool) (triangle : CoordinateTriangle)
    (inside : AffineCut.InHalf (!side) (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) triangle) :
    continuationReading ((axis, cut, side) :: steps) ⟨triangle.second, triangle.third, triangle.first⟩ =
      continuationReading ((axis, cut, side) :: steps) triangle := by
  have rotatedInside : AffineCut.InHalf (!side) (ClippedTriangle.lineStart axis cut)
      (ClippedTriangle.lineEnd axis cut) ⟨triangle.second, triangle.third, triangle.first⟩ :=
    ⟨inside.2.1, inside.2.2, inside.1⟩
  change CoordinateFan.areaSum (continueCuts ((axis, cut, side) :: steps)
      [⟨triangle.second, triangle.third, triangle.first⟩]) =
    CoordinateFan.areaSum (continueCuts ((axis, cut, side) :: steps) [triangle])
  rw [continueCuts_opposite_zero steps axis cut side _ (singleton_in_half (!side) _ _ _ rotatedInside),
    continueCuts_opposite_zero steps axis cut side _ (singleton_in_half (!side) _ _ _ inside)]

/-- Every actual finite continuation preserves cyclic rotation of one triangle.

The crossing branch compares the independently retained classifier choices,
intersections and selected polygons. One-sided branches use the proved
containing or opposite-boundary laws, including on-line and repeated vertices.
-/
theorem continuationReading_rotate_one (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangle : CoordinateTriangle) :
    continuationReading steps ⟨triangle.second, triangle.third, triangle.first⟩ =
      continuationReading steps triangle := by
  induction steps generalizing triangle with
  | nil => exact continuationReading_rotate_empty triangle 1
  | cons step rest ih =>
      rcases step with ⟨axis, cut, side⟩
      let first := ClippedTriangle.lineStart axis cut
      let last := ClippedTriangle.lineEnd axis cut
      by_cases upper : 0 ≤ AffineCut.level first last triangle.first ∧
          0 ≤ AffineCut.level first last triangle.second ∧ 0 ≤ AffineCut.level first last triangle.third
      · cases side with
        | false => exact rotateOne_opposite rest axis cut false triangle upper
        | true => exact rotateOne_inside rest axis cut true triangle upper (ih triangle)
      · by_cases lower : AffineCut.level first last triangle.first ≤ 0 ∧
            AffineCut.level first last triangle.second ≤ 0 ∧ AffineCut.level first last triangle.third ≤ 0
        · have nonnegativeNeg {value : Rational} (h : value ≤ 0) : 0 ≤ -value := by
            have zero : -(0 : Rational) = 0 := by ring1
            exact Eq.mp (congrArg (fun bound : Rational => bound ≤ -value) zero) (Arithmetic.neg_le_neg_direct h)
          have lowerInside : AffineCut.InHalf false first last triangle :=
            ⟨nonnegativeNeg lower.1, nonnegativeNeg lower.2.1, nonnegativeNeg lower.2.2⟩
          cases side with
          | false => exact rotateOne_inside rest axis cut false triangle lowerInside (ih triangle)
          | true => exact rotateOne_opposite rest axis cut true triangle lowerInside
        · let forward : AffineCut.Cut first last triangle := ClippedTriangle.build axis cut
            (ClippedTriangle.toPoint triangle.first) (ClippedTriangle.toPoint triangle.second)
            (ClippedTriangle.toPoint triangle.third)
          let backward : AffineCut.Cut first last ⟨triangle.second, triangle.third, triangle.first⟩ :=
            ClippedTriangle.build axis cut (ClippedTriangle.toPoint triangle.second)
              (ClippedTriangle.toPoint triangle.third) (ClippedTriangle.toPoint triangle.first)
          have polygons := polygons_rotate_crossing axis cut triangle forward backward upper lower
          change CoordinateFan.areaSum (continueCuts rest
              (CoordinateFan.triangles (fanCenter (selected side (ClippedTriangle.polygons backward)))
                (selected side (ClippedTriangle.polygons backward)) ++ [])) =
            CoordinateFan.areaSum (continueCuts rest
              (CoordinateFan.triangles (fanCenter (selected side (ClippedTriangle.polygons forward)))
                (selected side (ClippedTriangle.polygons forward)) ++ []))
          rw [polygons]

/-- Every cyclic start gives the same signed reading through the actual continuation. -/
theorem continuationReading_rotate (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (triangle : CoordinateTriangle) : ∀ turn,
    continuationReading steps (AffineCut.rotate triangle turn) = continuationReading steps triangle :=
  Fin.cases (by rfl)
    (Fin.cases (continuationReading_rotate_one steps triangle)
      (Fin.cases
        (by
          change continuationReading steps ⟨triangle.third, triangle.first, triangle.second⟩ = _
          exact (continuationReading_rotate_one steps ⟨triangle.second, triangle.third, triangle.first⟩).trans
            (continuationReading_rotate_one steps triangle))
        (fun impossible => nomatch impossible)))

/-- Exchanging the selected and discarded sides leaves the signed split defect unchanged. -/
theorem continuationDefect_swap (steps : List (ClippedTriangle.Axis × Rational × Bool))
    {axis cut triangles} (side : Bool) (work : Cuts axis cut triangles) :
    continuationDefect steps side work = continuationDefect steps (!side) work := by
  cases side with
  | false =>
      change CoordinateFan.areaSum (continueCuts steps triangles) -
          CoordinateFan.areaSum (continueCuts steps (selectedTriangles false work)) -
          CoordinateFan.areaSum (continueCuts steps (selectedTriangles true work)) =
        CoordinateFan.areaSum (continueCuts steps triangles) -
          CoordinateFan.areaSum (continueCuts steps (selectedTriangles true work)) -
          CoordinateFan.areaSum (continueCuts steps (selectedTriangles false work))
      ring1
  | true =>
      change CoordinateFan.areaSum (continueCuts steps triangles) -
          CoordinateFan.areaSum (continueCuts steps (selectedTriangles true work)) -
          CoordinateFan.areaSum (continueCuts steps (selectedTriangles false work)) =
        CoordinateFan.areaSum (continueCuts steps triangles) -
          CoordinateFan.areaSum (continueCuts steps (selectedTriangles false work)) -
          CoordinateFan.areaSum (continueCuts steps (selectedTriangles true work))
      ring1

/-- The contextual crossing obligations of the actual retained cut caches.

Each implication refers to the cache already stored at that list occurrence.
Zero-area and non-crossing branches add no claim; the tail retains its own unchanged caches.
-/
def crossingDefects (steps : List (ClippedTriangle.Axis × Rational × Bool))
    {axis cut triangles} (side : Bool) : Cuts axis cut triangles → Prop
  | .nil => True
  | .cons triangle cache tail =>
      (coordinateTriangleArea triangle.first triangle.second triangle.third ≠ 0 →
        ClippedTriangle.cachedChoice cache ≠ none →
          continuationDefect steps side (.cons triangle cache .nil) = 0) ∧ crossingDefects steps side tail

/-- A list of retained cuts has zero defect if each of its crossing caches does.

On-line and one-sided classifications are discharged by their original
certificates. Only the supplied actual crossing caches remain as obligations;
no reclassification, fan-list identity or initial-area substitution is used.
-/
theorem continuationDefect_of_crossings (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) {triangles} (side : Bool) (work : Cuts axis cut triangles)
    (crossing : crossingDefects steps side work) :
    continuationDefect steps side work = 0 := by
  induction work with
  | nil => exact continuationDefect_nil steps axis cut side
  | @cons triangle cache rest tail ih =>
      change (coordinateTriangleArea triangle.first triangle.second triangle.third ≠ 0 →
          ClippedTriangle.cachedChoice cache ≠ none →
            continuationDefect steps side (.cons triangle cache .nil) = 0) ∧
        crossingDefects steps side tail at crossing
      rw [continuationDefect_cons, ih crossing.2]
      have headZero : continuationDefect steps side (.cons triangle cache .nil) = 0 := by
        by_cases areaZero : coordinateTriangleArea triangle.first triangle.second triangle.third = 0
        · apply continuationDefect_zero
          intro item member
          have equal := Membership.mem_singleton.mp member
          cases equal
          exact areaZero
        · have areaNonzero := areaZero
          cases branch : cache.classification with
          | inl line =>
              have onLine := line.property
              rw [cache.original_eq] at onLine
              apply continuationDefect_onLine
              intro item member
              have equal := Membership.mem_singleton.mp member
              cases equal
              exact onLine
          | inr branchValue =>
            cases branchValue with
            | inl half =>
                have inside : AffineCut.InHalf half.val (ClippedTriangle.lineStart axis cut)
                    (ClippedTriangle.lineEnd axis cut) triangle :=
                  Eq.mp (congrArg (fun item : CoordinateTriangle => AffineCut.InHalf half.val
                    (ClippedTriangle.lineStart axis cut) (ClippedTriangle.lineEnd axis cut) item)
                      cache.original_eq) half.property.1
                have singleInside : ∀ item ∈ [triangle],
                    AffineCut.InHalf half.val (ClippedTriangle.lineStart axis cut)
                      (ClippedTriangle.lineEnd axis cut) item := by
                  intro item member
                  have equal := Membership.mem_singleton.mp member
                  cases equal
                  exact inside
                have zero := continuationDefect_inHalf steps axis cut half.val (.cons triangle cache .nil) singleInside
                cases flag : half.val <;> rw [flag] at zero <;> cases side
                all_goals first | exact zero | rw [continuationDefect_swap]; exact zero
            | inr apex =>
                apply crossing.1 areaNonzero
                change ClippedTriangle.classificationChoice cache.classification ≠ none
                rw [branch]
                intro impossible
                cases impossible
      rw [headZero]
      rfl

/-- Cyclic and edge-subdivision laws imply contextual conservation for all retained cuts.

Both laws concern actual later cuts. The original classifiers discharge the
one-sided, on-line and degenerate cases; crossing cases use their exact cached
fractions and children. Neither law is assumed to follow from starting area.
-/
theorem continuationDefect_of_subdivision (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) {triangles} (side : Bool) (work : Cuts axis cut triangles)
    (rotate : ∀ (value : CoordinateTriangle) (turn : Fin 3),
      continuationReading steps (AffineCut.rotate value turn) = continuationReading steps value)
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩) :
    continuationDefect steps side work = 0 := by
  apply continuationDefect_of_crossings steps axis cut side work
  induction work with
  | nil => exact True.intro
  | @cons triangle cache rest tail ih =>
      change (coordinateTriangleArea triangle.first triangle.second triangle.third ≠ 0 →
          ClippedTriangle.cachedChoice cache ≠ none →
            continuationDefect steps side (.cons triangle cache .nil) = 0) ∧
        crossingDefects steps side tail
      exact ⟨fun _ crossing => crossing_defect_of_subdivision steps axis cut triangle cache side crossing
        rotate subdivide, ih⟩

/-- The continued edge-subdivision law alone implies conservation for the retained cuts.

Cyclic rotation is proved for the actual continuation. The remaining
hypothesis is the affine edge law for that same continuation and its unit
parameters; the original crossing caches supply the two actual parameters.
-/
theorem continuationDefect_of_edgeSubdivision (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (cut : Rational) {triangles} (side : Bool) (work : Cuts axis cut triangles)
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading steps ⟨a, b, c⟩ =
        continuationReading steps ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading steps ⟨Affine.line a (b - a) time, b, c⟩) :
    continuationDefect steps side work = 0 :=
  continuationDefect_of_subdivision steps axis cut side work (continuationReading_rotate steps) subdivide

/-- The difference between two nested selections and the later selection alone.

Both sides use actual `cutAll` caches and first-vertex fans. The supplied
continuation is the same after the later selection in both executions.
-/
def nestedDefect (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (first last : Rational) (side : Bool)
    (triangles : List CoordinateTriangle) : Rational :=
  CoordinateFan.areaSum (continueCuts ((axis, first, side) :: (axis, last, side) :: steps) triangles) -
    CoordinateFan.areaSum (continueCuts ((axis, last, side) :: steps) triangles)

/-- Nested-cut defects distribute over the original ordered input occurrences. -/
theorem nestedDefect_append (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (first last : Rational) (side : Bool)
    (left right : List CoordinateTriangle) :
    nestedDefect steps axis first last side (left ++ right) =
      nestedDefect steps axis first last side left + nestedDefect steps axis first last side right := by
  unfold nestedDefect
  rw [continueCuts_area_append, continueCuts_area_append]
  ring1

/-- The nested-cut defect is the split defect plus the continued discarded fans.

The discarded fans use the same original first-cut caches as the selected fans.
Vanishing of either term is a separate geometric claim, including for ordered
boundaries; this identity neither asserts it nor compares generated fan lists.
-/
theorem nestedDefect_decomposition (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (first last : Rational) (side : Bool)
    (triangles : List CoordinateTriangle) :
    nestedDefect steps axis first last side triangles =
      -continuationDefect ((axis, last, side) :: steps) side (cutAll axis first triangles) -
        CoordinateFan.areaSum (continueCuts ((axis, last, side) :: steps)
          (selectedTriangles (!side) (cutAll axis first triangles))) := by
  unfold nestedDefect continuationDefect
  rw [show continueCuts ((axis, first, side) :: (axis, last, side) :: steps) triangles =
    continueCuts ((axis, last, side) :: steps) (selectedTriangles side (cutAll axis first triangles)) from rfl]
  ring1

/-- For nested half-planes, the only remaining nested-cut defect is the split defect.

The two cuts and all later selections are actual retained computations. This
reduces the comparison without asserting contextual split conservation.
-/
theorem nestedDefect_eq_neg_split (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (first last : Rational) (side : Bool)
    (triangles : List CoordinateTriangle)
    (included : ∀ point : Canonical,
      0 ≤ AffineCut.reading side (ClippedTriangle.lineStart axis last) (ClippedTriangle.lineEnd axis last) point →
        0 ≤ AffineCut.reading side (ClippedTriangle.lineStart axis first) (ClippedTriangle.lineEnd axis first) point) :
    nestedDefect steps axis first last side triangles =
      -continuationDefect ((axis, last, side) :: steps) side (cutAll axis first triangles) := by
  rw [nestedDefect_decomposition, nestedDiscard_zero steps axis first last side triangles included]
  ring1

/-- Ordered nested cuts agree whenever their original crossing obligations hold.

The hypothesis concerns precisely the retained first-cut crossing caches and
the actual later cut sequence. It is not implied by their initial signed area.
-/
theorem nestedDefect_of_crossings (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (axis : ClippedTriangle.Axis) (first last : Rational) (side : Bool)
    (triangles : List CoordinateTriangle)
    (ordered : if side then last ≤ first else first ≤ last)
    (crossing : crossingDefects ((axis, last, side) :: steps) side (cutAll axis first triangles)) :
    nestedDefect steps axis first last side triangles = 0 := by
  rw [nestedDefect_eq_neg_split steps axis first last side triangles
    (ordered_half_inclusion axis first last side ordered)]
  rw [continuationDefect_of_crossings _ axis first side _ crossing]
  ring1

end Purelib.Geometry.Triangles.ClippedTriangle.Fan

end
