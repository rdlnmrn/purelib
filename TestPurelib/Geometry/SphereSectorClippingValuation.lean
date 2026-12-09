module

import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Continuation
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import use of actual successive cuts on retained fan occurrences. -/

namespace TestPurelib.Geometry.SphereSectorClippingValuation

open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The two translated input triangles used to test a later actual cut. -/
private def leftTriangle : CoordinateTriangle :=
  ClippedTriangle.triangle ⟨-1, 0⟩ ⟨0, 0⟩ ⟨-1, 1⟩

/-- The translated triangle has the same oriented area but lies on the other side. -/
private def rightTriangle : CoordinateTriangle :=
  ClippedTriangle.triangle ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩

/-- Equal initial signed areas need not agree after an actual axis cut. -/
example : CoordinateFan.areaSum [leftTriangle] = CoordinateFan.areaSum [rightTriangle] ∧
    CoordinateFan.areaSum (continueCuts [(.x, 0, true)] [leftTriangle]) ≠
      CoordinateFan.areaSum (continueCuts [(.x, 0, true)] [rightTriangle]) := by
  have leftInside : AffineCut.InHalf true (ClippedTriangle.lineStart .x 0)
      (ClippedTriangle.lineEnd .x 0) leftTriangle := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [ClippedTriangle.reading_axis] <;> decide +kernel
  have leftOff : ¬ AffineCut.OnLine (ClippedTriangle.lineStart .x 0)
      (ClippedTriangle.lineEnd .x 0) leftTriangle := by
    intro h
    have first := h.1
    rw [ClippedTriangle.level_x] at first
    have nonzero : (0 : Rational) - (-1) ≠ 0 := by decide +kernel
    exact nonzero first
  have rightInside : AffineCut.InHalf false (ClippedTriangle.lineStart .x 0)
      (ClippedTriangle.lineEnd .x 0) rightTriangle := by
    have reading (point : Canonical) :
        AffineCut.reading false (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) point =
          -(0 - point.re) := by
      have opposite := AffineCut.reading_opposite true (ClippedTriangle.lineStart .x 0)
        (ClippedTriangle.lineEnd .x 0) point
      change AffineCut.reading false _ _ _ = -AffineCut.reading true _ _ _ at opposite
      rw [opposite, ClippedTriangle.reading_axis]
    refine ⟨?_, ?_, ?_⟩ <;> rw [reading] <;> decide +kernel
  have rightOff : ¬ AffineCut.OnLine (ClippedTriangle.lineStart .x 0)
      (ClippedTriangle.lineEnd .x 0) rightTriangle := by
    intro h
    have first := h.1
    rw [ClippedTriangle.level_x] at first
    have nonzero : (0 : Rational) - 1 ≠ 0 := by decide +kernel
    exact nonzero first
  have leftPolygon := ClippedTriangle.polygons_lower .x 0 ⟨-1, 0⟩ ⟨0, 0⟩ ⟨-1, 1⟩
    (ClippedTriangle.build .x 0 ⟨-1, 0⟩ ⟨0, 0⟩ ⟨-1, 1⟩) leftInside leftOff
  have rightPolygon := ClippedTriangle.polygons_upper .x 0 ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩
    (ClippedTriangle.build .x 0 ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩) rightInside rightOff
  have leftReading := selected_weight true (cutAll .x 0 [leftTriangle])
  have rightReading := selected_weight true (cutAll .x 0 [rightTriangle])
  change CoordinateFan.areaSum (continueCuts [(.x, 0, true)] [leftTriangle]) =
    Basic.polygonSignedArea (selected true (ClippedTriangle.polygons
      (ClippedTriangle.build .x 0 ⟨-1, 0⟩ ⟨0, 0⟩ ⟨-1, 1⟩))) + 0 at leftReading
  change CoordinateFan.areaSum (continueCuts [(.x, 0, true)] [rightTriangle]) =
    Basic.polygonSignedArea (selected true (ClippedTriangle.polygons
      (ClippedTriangle.build .x 0 ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 1⟩))) + 0 at rightReading
  rw [leftPolygon] at leftReading
  rw [rightPolygon] at rightReading
  change CoordinateFan.areaSum (continueCuts [(.x, 0, true)] [leftTriangle]) =
    Basic.polygonSignedArea [⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩] + 0 at leftReading
  change CoordinateFan.areaSum (continueCuts [(.x, 0, true)] [rightTriangle]) =
    Basic.polygonSignedArea ((ClippedTriangle.boundary (ClippedTriangle.lineStart .x 0)
      (ClippedTriangle.lineEnd .x 0) rightTriangle).map ClippedTriangle.toPoint) + 0 at rightReading
  rw [ClippedTriangle.boundary_weight_zero] at rightReading
  have triangleWeight := ClippedTriangle.triangle_weight (⟨-1, 0⟩ : Canonical) ⟨0, 0⟩ ⟨-1, 1⟩
  change Basic.polygonSignedArea [⟨-1, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩] = _ at triangleWeight
  rw [triangleWeight] at leftReading
  constructor
  · decide +kernel
  · rw [leftReading, rightReading]
    decide +kernel

/-- An ordinary client retains both zero-area fans from the same crossing cache. -/
example {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cache : AffineCut.CrossingCache first last triangle apex)
    (zero : coordinateTriangleArea triangle.first triangle.second triangle.third = 0) :
    (∀ child ∈ CoordinateFan.triangles (ClippedTriangle.toPoint cache.original.first)
        [ClippedTriangle.toPoint cache.original.first, ClippedTriangle.toPoint cache.points.1,
          ClippedTriangle.toPoint cache.points.2],
      coordinateTriangleArea child.first child.second child.third = 0) ∧
    (∀ child ∈ CoordinateFan.triangles (ClippedTriangle.toPoint cache.points.1)
        [ClippedTriangle.toPoint cache.points.1, ClippedTriangle.toPoint cache.original.second,
          ClippedTriangle.toPoint cache.original.third, ClippedTriangle.toPoint cache.points.2],
      coordinateTriangleArea child.first child.second child.third = 0) :=
  crossing_fans_zero cache zero

/-- The cached crossing follows from the empty-continuation edge and rotation laws. -/
example {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cache : AffineCut.CrossingCache first last triangle apex) :
    continuationReading [] triangle =
      CoordinateFan.areaSum (continueCuts [] [cache.children.1, cache.children.2.1, cache.children.2.2]) :=
  crossing_children_of_subdivision [] cache continuationReading_rotate_empty
    (fun a b c time _ _ => continuationReading_subdivide_empty a b c time)

/-- Real later cuts read both original crossing fans through the same cached children. -/
example {first last : Canonical} {triangle : CoordinateTriangle}
    {apex : AffineCut.Apex first last triangle} (cache : AffineCut.CrossingCache first last triangle apex) :
    CoordinateFan.areaSum (continueCuts [(.x, 0, true), (.y, 1, false)]
      (CoordinateFan.triangles (ClippedTriangle.toPoint cache.original.first)
        [ClippedTriangle.toPoint cache.original.first, ClippedTriangle.toPoint cache.points.1,
          ClippedTriangle.toPoint cache.points.2])) +
      CoordinateFan.areaSum (continueCuts [(.x, 0, true), (.y, 1, false)]
        (CoordinateFan.triangles (ClippedTriangle.toPoint cache.points.1)
          [ClippedTriangle.toPoint cache.points.1, ClippedTriangle.toPoint cache.original.second,
            ClippedTriangle.toPoint cache.original.third, ClippedTriangle.toPoint cache.points.2])) =
      CoordinateFan.areaSum (continueCuts [(.x, 0, true), (.y, 1, false)]
        [cache.children.1, cache.children.2.1, cache.children.2.2]) :=
  crossing_fans_continue _ cache

/-- Two actual cuts preserve the signed sum over two ordered input batches. -/
example (first second : List CoordinateTriangle) (x y : Rational) :
    CoordinateFan.areaSum
        (continueCuts [(.x, x, true), (.y, y, false)] (first ++ second)) =
      CoordinateFan.areaSum (continueCuts [(.x, x, true), (.y, y, false)] first) +
        CoordinateFan.areaSum (continueCuts [(.x, x, true), (.y, y, false)] second) :=
  continueCuts_area_append _ first second

/-- Crossing and repeated-vertex inputs remain separate occurrences through two real cuts. -/
example :
    let crossing := CoordinateFan.triangle ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩
    let repeated := CoordinateFan.triangle ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 1⟩
    CoordinateFan.areaSum (continueCuts [(.x, 0, true), (.y, 1, false)] [crossing, repeated]) =
      CoordinateFan.areaSum (continueCuts [(.x, 0, true), (.y, 1, false)] [crossing]) +
        CoordinateFan.areaSum (continueCuts [(.x, 0, true), (.y, 1, false)] [repeated]) := by
  exact continueCuts_area_append _ [_] [_]

/-- The actual crossing cache and repeated tail retain their separate contextual defects. -/
example :
    let triangle := ClippedTriangle.triangle ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩
    let cache := ClippedTriangle.build .x 0 ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩
    let repeated := CoordinateFan.triangle ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 1⟩
    let tail := cutAll .x 0 [repeated]
    continuationDefect [(.y, 1, false)] true (.cons triangle cache tail) =
      continuationDefect [(.y, 1, false)] true (.cons triangle cache .nil) +
        continuationDefect [(.y, 1, false)] true tail := by
  exact continuationDefect_cons _ true _ _

/-- Both real split sides conserve signed area before any later cut. -/
example :
    let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩
    let work := cutAll .x 0 [triangle]
    continuationDefect [] true work = 0 ∧ continuationDefect [] false work = 0 := by
  exact ⟨continuationDefect_empty _ _ true _, continuationDefect_empty _ _ false _⟩

/-- The ordered cut comparison retains the actual discarded crossing fans. -/
example :
    let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨2, 0⟩ ⟨0, 2⟩
    let triangles := [triangle]
    nestedDefect [(.y, 1, false)] .x 1 0 true triangles =
      -continuationDefect [(.x, 0, true), (.y, 1, false)] true (cutAll .x 1 triangles) -
        CoordinateFan.areaSum (continueCuts [(.x, 0, true), (.y, 1, false)]
          (selectedTriangles false (cutAll .x 1 triangles))) := by
  exact nestedDefect_decomposition _ _ _ _ _ _

/-- Independently cut reversed crossings cancel on either closed side. -/
example (side : Bool) :
    CoordinateFan.areaSum (continueCuts [(.x, 0, side)]
      [ClippedTriangle.triangle ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩,
        ClippedTriangle.triangle ⟨-1, 0⟩ ⟨0, 2⟩ ⟨1, 0⟩]) = 0 :=
  continueCuts_reverse_pair_one .x 0 ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩ side

/-- A real crossing and two later cuts retain the reading under every cyclic start. -/
example (turn : Fin 3) :
    let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩
    continuationReading [(.x, 0, true), (.y, 1, false)] (AffineCut.rotate triangle turn) =
      continuationReading [(.x, 0, true), (.y, 1, false)] triangle :=
  continuationReading_rotate _ _ turn

/-- A real two-cut continuation reduces a crossing defect to edge subdivision. -/
example (x y : Rational)
    (subdivide : ∀ (a b c : Canonical) (time : Rational), 0 ≤ time → time ≤ 1 →
      continuationReading [(.x, x, true), (.y, y, false)] ⟨a, b, c⟩ =
        continuationReading [(.x, x, true), (.y, y, false)] ⟨a, Affine.line a (b - a) time, c⟩ +
          continuationReading [(.x, x, true), (.y, y, false)] ⟨Affine.line a (b - a) time, b, c⟩) :
    let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩
    continuationDefect [(.x, x, true), (.y, y, false)] true (cutAll .x 0 [triangle]) = 0 :=
  continuationDefect_of_edgeSubdivision _ .x 0 true _ subdivide

/-- An ordered real crossing reduces to its retained cache's continued defect. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool))
    (crossing :
      let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨2, 0⟩ ⟨0, 2⟩
      crossingDefects ((.x, 0, true) :: steps) true (cutAll .x 1 [triangle])) :
    let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨2, 0⟩ ⟨0, 2⟩
    nestedDefect steps .x 1 0 true [triangle] = 0 := by
  apply nestedDefect_of_crossings steps .x 1 0 true
  · decide +kernel
  · exact crossing

/-- A repeated triangle on a real cut line stays zero after arbitrary later cuts. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    let triangle := CoordinateFan.triangle ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 1⟩
    CoordinateFan.areaSum (continueCuts steps [triangle]) = 0 := by
  apply continueCuts_onLine_zero steps .x 0
  intro triangle member
  have equal : triangle = CoordinateFan.triangle ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 1⟩ :=
    List.mem_singleton.mp member
  cases equal
  constructor
  · rw [ClippedTriangle.level_x]
    decide +kernel
  constructor
  · rw [ClippedTriangle.level_x]
    decide +kernel
  · rw [ClippedTriangle.level_x]
    decide +kernel

/-- Recutting a real crossing's opposite side on the same line leaves only zero-area boundary. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) (side : Bool) :
    let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩
    CoordinateFan.areaSum (continueCuts ((.x, 0, side) :: steps)
      (selectedTriangles (!side) (cutAll .x 0 [triangle]))) = 0 := by
  exact nestedDiscard_zero steps .x 0 0 side [_] (fun _ inside => inside)

/-- Ordered distinct boundaries eliminate the earlier discarded crossing fans. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨2, 0⟩ ⟨0, 2⟩
    CoordinateFan.areaSum (continueCuts ((.x, 0, true) :: steps)
      (selectedTriangles false (cutAll .x 1 [triangle]))) = 0 := by
  apply ordered_nestedDiscard_zero
  decide +kernel

/-- The reverse boundary order works for the opposite selection. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨2, 0⟩ ⟨0, 2⟩
    CoordinateFan.areaSum (continueCuts ((.x, 1, false) :: steps)
      (selectedTriangles true (cutAll .x 0 [triangle]))) = 0 := by
  apply ordered_nestedDiscard_zero
  decide +kernel

/-- Repeating the original crossing line leaves only the contextual split defect. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) (side : Bool) :
    let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩
    nestedDefect steps .x 0 0 side [triangle] =
      -continuationDefect ((.x, 0, side) :: steps) side (cutAll .x 0 [triangle]) := by
  exact nestedDefect_eq_neg_split steps .x 0 0 side [_] (fun _ inside => inside)

/-- One-sided nondegenerate triangles preserve their split reading under later cuts. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) :
    let lower := CoordinateFan.triangle ⟨-2, -1⟩ ⟨-1, 0⟩ ⟨0, 2⟩
    let upper := CoordinateFan.triangle ⟨1, 0⟩ ⟨2, 0⟩ ⟨0, 1⟩
    continuationDefect steps true (cutAll .x 0 [lower]) = 0 ∧
      continuationDefect steps false (cutAll .x 0 [upper]) = 0 := by
  constructor
  · apply continuationDefect_inHalf
    intro triangle member
    have equal := List.mem_singleton.mp member
    cases equal
    refine ⟨?_, ?_, ?_⟩ <;> rw [ClippedTriangle.reading_axis] <;> decide +kernel
  · apply continuationDefect_inHalf
    intro triangle member
    have equal := List.mem_singleton.mp member
    cases equal
    have reading (point : Canonical) :
        AffineCut.reading false (ClippedTriangle.lineStart .x 0) (ClippedTriangle.lineEnd .x 0) point =
          -(0 - point.re) := by
      have opposite := AffineCut.reading_opposite true (ClippedTriangle.lineStart .x 0)
        (ClippedTriangle.lineEnd .x 0) point
      change AffineCut.reading false _ _ _ = -AffineCut.reading true _ _ _ at opposite
      rw [opposite, ClippedTriangle.reading_axis]
    refine ⟨?_, ?_, ?_⟩ <;> rw [reading] <;> decide +kernel

/-- A containing real cut is redundant before two arbitrary later axis cuts. -/
example (x y : Rational) :
    let triangle := CoordinateFan.triangle ⟨-2, -1⟩ ⟨-1, 0⟩ ⟨0, 2⟩
    CoordinateFan.areaSum (continueCuts [(.x, 0, true), (.x, x, false), (.y, y, true)] [triangle]) =
      CoordinateFan.areaSum (continueCuts [(.x, x, false), (.y, y, true)] [triangle]) := by
  apply continueCuts_inside
  intro triangle member
  have equal := List.mem_singleton.mp member
  cases equal
  refine ⟨?_, ?_, ?_⟩ <;> rw [ClippedTriangle.reading_axis] <;> decide +kernel

/-- An actual crossing split stays conservative under a later containing cut. -/
example (side : Bool) :
    let triangle := CoordinateFan.triangle ⟨-1, 0⟩ ⟨1, 0⟩ ⟨0, 2⟩
    continuationDefect [(.x, 2, true)] side (cutAll .x 0 [triangle]) = 0 := by
  apply continuationDefect_contained
  intro step member
  have equalStep := List.mem_singleton.mp member
  cases equalStep
  intro triangle member
  have equalTriangle := List.mem_singleton.mp member
  cases equalTriangle
  refine ⟨?_, ?_, ?_⟩ <;> rw [ClippedTriangle.reading_axis] <;> decide +kernel

/-- A diagonal degenerate crossing has zero defect after arbitrary actual cuts. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) (side : Bool) :
    let triangle := CoordinateFan.triangle ⟨-1, -1⟩ ⟨1, 1⟩ ⟨2, 2⟩
    continuationDefect steps side (cutAll .x 0 [triangle]) = 0 := by
  apply continuationDefect_zero
  intro triangle member
  have equal : triangle = CoordinateFan.triangle ⟨-1, -1⟩ ⟨1, 1⟩ ⟨2, 2⟩ :=
    List.mem_singleton.mp member
  cases equal
  decide +kernel

/-- A repeated triangle on the actual split line has zero contextual defect on either side. -/
example (steps : List (ClippedTriangle.Axis × Rational × Bool)) (side : Bool) :
    let triangle := CoordinateFan.triangle ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 1⟩
    continuationDefect steps side (cutAll .x 0 [triangle]) = 0 := by
  apply continuationDefect_onLine steps .x 0 side
  intro triangle member
  have equal : triangle = CoordinateFan.triangle ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 1⟩ :=
    List.mem_singleton.mp member
  cases equal
  constructor
  · rw [ClippedTriangle.level_x]
    decide +kernel
  constructor
  · rw [ClippedTriangle.level_x]
    decide +kernel
  · rw [ClippedTriangle.level_x]
    decide +kernel

end TestPurelib.Geometry.SphereSectorClippingValuation
