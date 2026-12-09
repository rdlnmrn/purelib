module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle
public import Purelib.Data.Rat.Interval.Partition
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.EdgeSubdivision
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Area marginals of exact rational grid cuts -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List.Rat.Linear (sum_congr)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Read both original closed selections of a rational interval. -/
@[expose] def intervalCuts (axis : Axis) (interval : Interval) : List (Axis × Rational × Bool) :=
  [(axis, interval.start, false), (axis, interval.finish, true)]

/-- The two actual axis selections of an interval read the difference of its endpoint half-plane areas. -/
private theorem strip_weight (suffix : List (Axis × Rational × Bool)) (axis : Axis)
    (first last : Rational) (ordered : first ≤ last) (triangles : List CoordinateTriangle) :
    CoordinateFan.areaSum (continueCuts (intervalCuts axis ⟨first, last⟩ ++ suffix) triangles) =
      CoordinateFan.areaSum (continueCuts ((axis, last, true) :: suffix) triangles) -
      CoordinateFan.areaSum (continueCuts ((axis, first, true) :: suffix) triangles) := by
  let work := cutAll axis first triangles
  let lower := selectedTriangles true work
  have inside : ∀ triangle ∈ lower, AffineCut.InHalf true (lineStart axis last) (lineEnd axis last) triangle := by
    intro triangle member
    have prior := selectedTriangles_current_half true work triangle member
    exact ⟨ordered_half_inclusion axis last first true ordered _ prior.1,
      ordered_half_inclusion axis last first true ordered _ prior.2.1,
      ordered_half_inclusion axis last first true ordered _ prior.2.2⟩
  have redundant := continueCuts_inside suffix axis last true lower inside
  change CoordinateFan.areaSum (continueCuts ((axis, last, true) :: suffix) lower) =
    CoordinateFan.areaSum (continueCuts ((axis, first, true) :: suffix) triangles) at redundant
  have split := continuationDefect_of_edgeSubdivision ((axis, last, true) :: suffix) axis first true work
    (continuationReading_subdivide _)
  change CoordinateFan.areaSum (continueCuts ((axis, last, true) :: suffix) triangles) -
    CoordinateFan.areaSum (continueCuts ((axis, last, true) :: suffix) lower) -
      CoordinateFan.areaSum (continueCuts (intervalCuts axis ⟨first, last⟩ ++ suffix) triangles) = 0 at split
  rw [redundant] at split
  calc
    _ = (CoordinateFan.areaSum (continueCuts ((axis, last, true) :: suffix) triangles) -
        CoordinateFan.areaSum (continueCuts ((axis, first, true) :: suffix) triangles)) -
        (CoordinateFan.areaSum (continueCuts ((axis, last, true) :: suffix) triangles) -
          CoordinateFan.areaSum (continueCuts ((axis, first, true) :: suffix) triangles) -
          CoordinateFan.areaSum (continueCuts (intervalCuts axis ⟨first, last⟩ ++ suffix) triangles)) := by ring1
    _ = _ := by rw [split]; ring1

/-- Adjacent intervals telescope the signed weights of their actual clipped fan occurrences. -/
private theorem chain_weight (suffix : List (Axis × Rational × Bool)) (axis : Axis)
    (triangles : List CoordinateTriangle) {first last : Rational}
    {intervals : List Interval} (chain : Interval.Chain first last intervals)
    (ordered : ∀ interval ∈ intervals, interval.start ≤ interval.finish) :
    (intervals.map fun interval =>
      CoordinateFan.areaSum (continueCuts (intervalCuts axis interval ++ suffix) triangles)).sum =
      CoordinateFan.areaSum (continueCuts ((axis, last, true) :: suffix) triangles) -
      CoordinateFan.areaSum (continueCuts ((axis, first, true) :: suffix) triangles) := by
  induction chain with
  | nil point =>
    change (0 : Rational) = _ - _
    ring1
  | @cons first middle last tail chain ih =>
    change CoordinateFan.areaSum (continueCuts (intervalCuts axis ⟨first, middle⟩ ++ suffix) triangles) +
      (tail.map fun interval =>
        CoordinateFan.areaSum (continueCuts (intervalCuts axis interval ++ suffix) triangles)).sum = _
    rw [strip_weight suffix axis first middle (ordered _ (.head tail)),
      ih (fun i hi => ordered i (.tail _ hi))]
    ring1

/-- Ordered axis clips covering every input vertex conserve the original signed area. -/
private theorem chain_of_cover_weight (axis : Axis)
    (triangles : List CoordinateTriangle) {first last : Rational}
    {intervals : List Interval} (chain : Interval.Chain first last intervals)
    (ordered : ∀ interval ∈ intervals, interval.start ≤ interval.finish)
    (lower : ∀ triangle ∈ triangles, AffineCut.InHalf false (lineStart axis first) (lineEnd axis first) triangle)
    (upper : ∀ triangle ∈ triangles, AffineCut.InHalf true (lineStart axis last) (lineEnd axis last) triangle) :
    (intervals.map fun interval => CoordinateFan.areaSum (continueCuts (intervalCuts axis interval) triangles)).sum =
      CoordinateFan.areaSum triangles := by
  have telescope := chain_weight [] axis triangles chain ordered
  change (intervals.map fun interval =>
    CoordinateFan.areaSum (continueCuts (intervalCuts axis interval) triangles)).sum = _ at telescope
  rw [telescope, continueCuts_inside [] axis last true triangles upper,
    continueCuts_opposite_zero [] axis first true triangles lower]
  change CoordinateFan.areaSum triangles - 0 = _
  ring1

/-- Read the enclosing closed box as the selected perpendicular half-planes. -/
private theorem point_halves (box : Box) (point : Canonical) (inside : box.Contains point) (axis : Axis) :
    let lower := match axis with | .x => box.xLower | .y => box.yLower
    let upper := match axis with | .x => box.xUpper | .y => box.yUpper
    0 ≤ AffineCut.reading false (lineStart axis lower) (lineEnd axis lower) point ∧
      0 ≤ AffineCut.reading true (lineStart axis upper) (lineEnd axis upper) point := by
  let coordinate := match axis with | .x => point.re | .y => point.im
  have lower_bound (cut : Rational) (bound : cut ≤ coordinate) :
      0 ≤ AffineCut.reading false (lineStart axis cut) (lineEnd axis cut) point := by
    rw [show AffineCut.reading false (lineStart axis cut) (lineEnd axis cut) point =
      -AffineCut.reading true (lineStart axis cut) (lineEnd axis cut) point from AffineCut.reading_opposite true _ _ _,
      ClippedTriangle.reading_axis]
    change 0 ≤ -(cut - coordinate)
    rw [show -(cut - coordinate) = coordinate - cut by ring1]
    exact Arithmetic.sub_nonneg_direct bound
  have upper_bound (cut : Rational) (bound : coordinate ≤ cut) :
      0 ≤ AffineCut.reading true (lineStart axis cut) (lineEnd axis cut) point := by
    rw [ClippedTriangle.reading_axis]
    change 0 ≤ cut - coordinate
    exact Arithmetic.sub_nonneg_direct bound
  cases axis
  · exact ⟨lower_bound box.xLower inside.1, upper_bound box.xUpper inside.2.1⟩
  · exact ⟨lower_bound box.yLower inside.2.2.1, upper_bound box.yUpper inside.2.2.2⟩

/-- Read both original perpendicular half-plane bounds for a list of triangles in a box. -/
private theorem covered_halves (box : Box) (triangles : List CoordinateTriangle)
    (inside : ∀ triangle ∈ triangles, box.Contains triangle.first ∧
      box.Contains triangle.second ∧ box.Contains triangle.third) (axis : Axis) :
    let lower := match axis with | .x => box.xLower | .y => box.yLower
    let upper := match axis with | .x => box.xUpper | .y => box.yUpper
    (∀ triangle ∈ triangles, AffineCut.InHalf false (lineStart axis lower) (lineEnd axis lower) triangle) ∧
      (∀ triangle ∈ triangles, AffineCut.InHalf true (lineStart axis upper) (lineEnd axis upper) triangle) := by
  constructor <;> intro triangle member
  · have h := inside triangle member
    exact ⟨(point_halves box _ h.1 axis).1, (point_halves box _ h.2.1 axis).1, (point_halves box _ h.2.2 axis).1⟩
  · have h := inside triangle member
    exact ⟨(point_halves box _ h.1 axis).2, (point_halves box _ h.2.1 axis).2, (point_halves box _ h.2.2 axis).2⟩

/-- The signed rectangle grid reads exactly the original fan clipped to the parent.

The telescoping identity retains the later axis cuts through the
first axis comparison. Source vertices may lie outside the parent.
-/
theorem grid_clipped_weight (box : Box) (triangles : List CoordinateTriangle) {columns rows : List Interval}
    (xChain : Interval.Chain box.xLower box.xUpper columns) (yChain : Interval.Chain box.yLower box.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish) :
    (columns.map fun column => (rows.map fun row =>
      CoordinateFan.areaSum (continueCuts (intervalCuts .x column ++ intervalCuts .y row) triangles)).sum).sum =
      CoordinateFan.areaSum (continueCuts (boxCuts box) triangles) := by
  let horizontal : Interval := ⟨box.xLower, box.xUpper⟩
  let vertical : Interval := ⟨box.yLower, box.yUpper⟩
  calc
    _ = (columns.map fun column =>
        CoordinateFan.areaSum (continueCuts (intervalCuts .x column ++ intervalCuts .y vertical) triangles)).sum := by
      apply sum_congr
      intro column _
      let selected := continueCuts (intervalCuts .x column) triangles
      have telescope := chain_weight [] .y selected yChain yOrdered
      have parent := strip_weight [] .y box.yLower box.yUpper box.y_valid selected
      change (rows.map fun row =>
        CoordinateFan.areaSum (continueCuts (intervalCuts .y row) selected)).sum = _ at telescope
      change CoordinateFan.areaSum (continueCuts (intervalCuts .y vertical) selected) = _ at parent
      calc
        _ = (rows.map fun row => CoordinateFan.areaSum (continueCuts (intervalCuts .y row) selected)).sum := by
          apply sum_congr
          intro row _
          exact congrArg CoordinateFan.areaSum (continueCuts_steps_append (intervalCuts .x column) _ triangles)
        _ = CoordinateFan.areaSum (continueCuts (intervalCuts .y vertical) selected) :=
          telescope.trans parent.symm
        _ = _ := congrArg CoordinateFan.areaSum
          (continueCuts_steps_append (intervalCuts .x column) (intervalCuts .y vertical) triangles).symm
    _ = CoordinateFan.areaSum (continueCuts (intervalCuts .x horizontal ++ intervalCuts .y vertical) triangles) :=
      (chain_weight (intervalCuts .y vertical) .x triangles xChain xOrdered).trans
        (strip_weight (intervalCuts .y vertical) .x box.xLower box.xUpper box.x_valid triangles).symm
    _ = _ := rfl

/-- The actual four axis cuts of a grid cell read the independent clipping of that whole box. -/
theorem intervalCuts_cellArea (horizontal vertical : Interval)
    (xOrdered : horizontal.start ≤ horizontal.finish) (yOrdered : vertical.start ≤ vertical.finish)
    (triangle : CoordinateTriangle) :
    CoordinateFan.areaSum (continueCuts (intervalCuts .x horizontal ++ intervalCuts .y vertical) [triangle]) =
      cellArea ⟨horizontal.start, horizontal.finish, vertical.start, vertical.finish, xOrdered, yOrdered⟩ triangle :=
  (rfl)

/-- The signed areas of the actual clipped grid occurrences add to the original signed triangle area.

The two weakly ordered interval chains cover the original vertices. Each
grid entry starts from the same original triangle and applies its actual
four cuts. Coincident adjacent endpoints and degenerate pieces are retained.
-/
theorem triangle_grid_weight (box : Box) (triangle : CoordinateTriangle)
    (first : box.Contains triangle.first) (second : box.Contains triangle.second)
    (third : box.Contains triangle.third) {columns rows : List Interval}
    (xChain : Interval.Chain box.xLower box.xUpper columns)
    (yChain : Interval.Chain box.yLower box.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish) :
    (columns.map fun column => (rows.map fun row =>
      CoordinateFan.areaSum (continueCuts (intervalCuts .x column ++ intervalCuts .y row) [triangle])).sum).sum =
      coordinateTriangleArea triangle.first triangle.second triangle.third := by
  have inside : ∀ face ∈ [triangle], box.Contains face.first ∧ box.Contains face.second ∧ box.Contains face.third := by
    intro face member
    cases member with
    | head => exact ⟨first, second, third⟩
    | tail _ absent => cases absent
  have xBounds := covered_halves box [triangle] inside .x
  have yBounds := covered_halves box [triangle] inside .y
  calc
    _ = (columns.map fun column =>
        CoordinateFan.areaSum (continueCuts (intervalCuts .x column) [triangle])).sum := by
      apply sum_congr
      intro column _
      let selected := continueCuts (intervalCuts .x column) [triangle]
      have yLower := continueCuts_preserve_half (intervalCuts .x column) [triangle] false
        (lineStart .y box.yLower) (lineEnd .y box.yLower) yBounds.1
      have yUpper := continueCuts_preserve_half (intervalCuts .x column) [triangle] true
        (lineStart .y box.yUpper) (lineEnd .y box.yUpper) yBounds.2
      calc
        _ = (rows.map fun row => CoordinateFan.areaSum (continueCuts (intervalCuts .y row) selected)).sum := by
          apply sum_congr
          intro row _
          exact congrArg CoordinateFan.areaSum (continueCuts_steps_append (intervalCuts .x column) _ [triangle])
        _ = _ := chain_of_cover_weight .y selected yChain yOrdered yLower yUpper
    _ = CoordinateFan.areaSum [triangle] :=
      chain_of_cover_weight .x [triangle] xChain xOrdered xBounds.1 xBounds.2
    _ = _ := by
      change coordinateTriangleArea triangle.first triangle.second triangle.third + 0 = _
      ring1

end Purelib.Geometry.Triangles.ClippedTriangle.Fan
