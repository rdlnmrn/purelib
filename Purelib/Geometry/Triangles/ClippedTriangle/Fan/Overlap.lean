module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Grid
public import Purelib.Data.Vector.DependentMatrix
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Source-weighted overlaps of triangle fans and rational grid cells

Each entry belongs to one original source occurrence and one original target
occurrence. It retains the complete ordered clipped fan and its signed area.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (sum_add sum_congr sum_zero)
open Purelib.Data.Vector (DependentMatrix)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Algebra.FiniteSum.Rational.Squares
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The ordered four-cut words of the actual Cartesian interval occurrences. -/
@[expose] def gridCutWords (columns rows : List Interval) : List (List (Axis × Rational × Bool)) :=
  columns.flatMap fun column => rows.map fun row => intervalCuts .x column ++ intervalCuts .y row

/-- Summing the actual four-cut words preserves the grid's original column and row order. -/
private theorem gridCutWords_sum (columns rows : List Interval)
    (value : List (Axis × Rational × Bool) → Rational) :
    ((gridCutWords columns rows).map value).sum =
      (columns.map fun column =>
        (rows.map fun row => value (intervalCuts .x column ++ intervalCuts .y row)).sum).sum := by
  induction columns with
  | nil => rfl
  | cons column rest ih =>
    change (((rows.map fun row => intervalCuts .x column ++ intervalCuts .y row) ++
      gridCutWords rest rows).map value).sum =
      (rows.map fun row => value (intervalCuts .x column ++ intervalCuts .y row)).sum + _
    rewrite [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, Map.map_map, ih]
    rfl

/-- Permuting original cut-word occurrences preserves the sum of any signed reading. -/
private theorem cutWords_sum_perm (value : List (Axis × Rational × Bool) → Rational)
    {before after : List (List (Axis × Rational × Bool))} (words : List.Perm before after) :
    (before.map value).sum = (after.map value).sum := by
  induction words with
  | nil => rfl
  | cons head tail retained => exact congrArg (value head + ·) retained
  | swap first second tail =>
      change value second + (value first + _) = value first + (value second + _)
      ring1
  | trans first second left right => exact left.trans right

/-- The exact grid sum reads the same original fan clipped to the parent rectangle.

The vertices of the original fan may lie outside the parent. The
target entries still apply their own four cuts to that original fan.
-/
theorem overlap_clipped_area_of_perm {Target : Type} (targets : List Target) (targetBox : Target → Box)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : List.Perm (targets.map (fun target => boxCuts (targetBox target))) (gridCutWords columns rows))
    (faces : List CoordinateTriangle) :
    (targets.map fun target => CoordinateFan.areaSum (continueCuts (boxCuts (targetBox target)) faces)).sum =
      CoordinateFan.areaSum (continueCuts (boxCuts parent) faces) := by
  let value := fun steps => CoordinateFan.areaSum (continueCuts steps faces)
  calc
    _ = ((targets.map (fun target => boxCuts (targetBox target))).map value).sum := by
      rewrite [Map.map_map]
      rfl
    _ = ((gridCutWords columns rows).map value).sum := cutWords_sum_perm value words
    _ = _ := (gridCutWords_sum columns rows value).trans
      (grid_clipped_weight parent faces xChain yChain xOrdered yOrdered)

/-- The actual target boxes partition the signed area of every covered original fan.

A permutation retains every target cut word and its multiplicity. Every input
triangle, including degenerate and repeated occurrences, retains its sign.
-/
theorem overlap_area_of_perm {Target : Type} (targets : List Target) (targetBox : Target → Box)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : List.Perm (targets.map (fun target => boxCuts (targetBox target))) (gridCutWords columns rows))
    (faces : List CoordinateTriangle)
    (covered : ∀ face ∈ faces,
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third) :
    (targets.map fun target => CoordinateFan.areaSum
      (continueCuts (boxCuts (targetBox target)) faces)).sum = CoordinateFan.areaSum faces := by
  have single (triangle : CoordinateTriangle) (first : parent.Contains triangle.first)
      (second : parent.Contains triangle.second) (third : parent.Contains triangle.third) :
      (targets.map fun target => CoordinateFan.areaSum (continueCuts (boxCuts (targetBox target)) [triangle])).sum =
        coordinateTriangleArea triangle.first triangle.second triangle.third := by
    let value := fun steps => CoordinateFan.areaSum (continueCuts steps [triangle])
    calc
      _ = ((targets.map (fun target => boxCuts (targetBox target))).map value).sum := by
        rewrite [Map.map_map]
        rfl
      _ = ((gridCutWords columns rows).map value).sum :=
        cutWords_sum_perm value words
      _ = _ := (gridCutWords_sum columns rows value).trans
        (triangle_grid_weight parent triangle first second third xChain yChain xOrdered yOrdered)
  induction faces with
  | nil =>
    apply (sum_congr _ _ targets ?_).trans (sum_zero targets)
    intro target _
    rw [continueCuts_nil]
    rfl
  | cons face rest ih =>
    let head := fun target => CoordinateFan.areaSum (continueCuts (boxCuts (targetBox target)) [face])
    let tail := fun target => CoordinateFan.areaSum (continueCuts (boxCuts (targetBox target)) rest)
    have separated : ∀ target ∈ targets,
        CoordinateFan.areaSum (continueCuts (boxCuts (targetBox target)) (face :: rest)) =
          head target + tail target := by
      intro target _
      exact continueCuts_area_append (boxCuts (targetBox target)) [face] rest
    have bounds := covered face (.head rest)
    exact (sum_congr _ _ _ separated).trans ((sum_add head tail targets).trans
      (congrArg₂ (· + ·) (single face bounds.1 bounds.2.1 bounds.2.2)
        (ih (fun triangle member => covered triangle (.tail face member)))))

/-- The actual target boxes partition the signed area of every covered original fan.

The target order is certified by its list of actual cut words. Every input
triangle, including degenerate and repeated occurrences, retains its sign.
-/
theorem overlap_area {Target : Type} (targets : List Target) (targetBox : Target → Box)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : targets.map (fun target => boxCuts (targetBox target)) = gridCutWords columns rows)
    (faces : List CoordinateTriangle)
    (covered : ∀ face ∈ faces,
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third) :
    (targets.map fun target => CoordinateFan.areaSum
      (continueCuts (boxCuts (targetBox target)) faces)).sum = CoordinateFan.areaSum faces :=
  overlap_area_of_perm targets targetBox parent xChain yChain xOrdered yOrdered
    (words ▸ Permutation.refl _) faces covered

/-- One original rectangle clip and its retained signed area of the same exact output list. -/
abbrev OverlapEntry (faces : List CoordinateTriangle) (target : Box) :=
  (pieces : {value : List CoordinateTriangle // value = continueCuts (boxCuts target) faces}) ×
    {value : Rational // value = CoordinateFan.areaSum pieces.val}

/-- A stored exact matrix indexed by the two original occurrence lists and their owner projections. -/
abbrev Overlaps {Source Target : Type} (sources : List Source) (targets : List Target)
    (sourceFaces : Source → List CoordinateTriangle) (targetBox : Target → Box) :=
  DependentMatrix fun i : Fin sources.length => fun j : Fin targets.length =>
    OverlapEntry (sourceFaces (sources[i.val]'i.isLt)) (targetBox (targets[j.val]'j.isLt))

namespace Overlaps

variable {Source Target : Type} {sources : List Source} {targets : List Target}
  {sourceFaces : Source → List CoordinateTriangle} {targetBox : Target → Box}

/-- Materialize each actual rectangle clip once at its original pair of bounded occurrence indices. -/
def build (sources : List Source) (targets : List Target)
    (sourceFaces : Source → List CoordinateTriangle) (targetBox : Target → Box) :
    Overlaps sources targets sourceFaces targetBox :=
  DependentMatrix.ofFn fun i j =>
    let pieces := continueCuts (boxCuts (targetBox (targets[j.val]'j.isLt))) (sourceFaces (sources[i.val]'i.isLt))
    ⟨⟨pieces, rfl⟩, ⟨CoordinateFan.areaSum pieces, rfl⟩⟩

/-- The signed weight reads the cached signed area of the stored original overlap entry. -/
def weight (overlaps : Overlaps sources targets sourceFaces targetBox)
    (i : Fin sources.length) (j : Fin targets.length) : Rational :=
  (DependentMatrix.get overlaps i j).2.val

/-- Each indexed signed weight reads the actual rectangle clipping of its original source fan. -/
theorem weight_original (overlaps : Overlaps sources targets sourceFaces targetBox)
    (i : Fin sources.length) (j : Fin targets.length) :
    overlaps.weight i j = CoordinateFan.areaSum
      (continueCuts (boxCuts (targetBox (targets[j.val]'j.isLt))) (sourceFaces (sources[i.val]'i.isLt))) := by
  let entry := DependentMatrix.get overlaps i j
  exact entry.2.property.trans (congrArg CoordinateFan.areaSum entry.1.property)

/-- A single-source entry reads the original triangle's independent rectangle clipping. -/
theorem weight_singleton (overlaps : Overlaps sources targets sourceFaces targetBox)
    (i : Fin sources.length) (j : Fin targets.length) (triangle : CoordinateTriangle)
    (original : sourceFaces (sources[i.val]'i.isLt) = [triangle]) :
    overlaps.weight i j = cellArea (targetBox (targets[j.val]'j.isLt)) triangle :=
  (overlaps.weight_original i j).trans (congrArg
    (fun faces => CoordinateFan.areaSum (continueCuts (boxCuts (targetBox (targets[j.val]'j.isLt))) faces))
    original)

/-- The original target row of the stored overlap matrix sums to its source fan's original signed area. -/
theorem source_area_of_perm (overlaps : Overlaps sources targets sourceFaces targetBox)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : List.Perm (targets.map (fun target => boxCuts (targetBox target))) (gridCutWords columns rows))
    (i : Fin sources.length)
    (covered : ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third) :
    sumFin (overlaps.weight i) = CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) := by
  let read := fun target => CoordinateFan.areaSum
    (continueCuts (boxCuts (targetBox target)) (sourceFaces (sources[i.val]'i.isLt)))
  calc
    _ = sumFin (fun j : Fin targets.length => read (targets[j.val]'j.isLt)) :=
      sumFin_congr (overlaps.weight_original i)
    _ = _ := (coordinateSum_map_eq_sumFin targets read).symm.trans
      ((coordinateSum_eq_sum _).trans
        (overlap_area_of_perm targets targetBox parent xChain yChain xOrdered yOrdered words _ covered))

/-- The original target row of the stored overlap matrix sums to its source fan's original signed area. -/
theorem source_area (overlaps : Overlaps sources targets sourceFaces targetBox)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : targets.map (fun target => boxCuts (targetBox target)) = gridCutWords columns rows)
    (i : Fin sources.length)
    (covered : ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third) :
    sumFin (overlaps.weight i) = CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) :=
  overlaps.source_area_of_perm parent xChain yChain xOrdered yOrdered
    (words ▸ Permutation.refl _) i covered

/-- The stored overlaps recover the original signed-area-weighted readings at the retained source tags.

The supplied reading projects the retained source observation. Both bounded
occurrence lists remain those indexing the original stored clipping matrix.
-/
theorem source_reading_of_perm (overlaps : Overlaps sources targets sourceFaces targetBox)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : List.Perm (targets.map (fun target => boxCuts (targetBox target))) (gridCutWords columns rows))
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third)
    (reading : Source → Rational) :
    sumFin (fun i : Fin sources.length => sumFin (overlaps.weight i) * reading (sources[i.val]'i.isLt)) =
      sumFin (fun i : Fin sources.length =>
        CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) * reading (sources[i.val]'i.isLt)) :=
  sumFin_congr (fun i => congrArg (· * reading (sources[i.val]'i.isLt))
    (overlaps.source_area_of_perm parent xChain yChain xOrdered yOrdered words i (covered i)))

/-- The stored overlaps recover the original signed-area-weighted readings at the retained source tags.

The supplied reading projects the retained source observation. Both bounded
occurrence lists remain those indexing the original stored clipping matrix.
-/
theorem source_reading (overlaps : Overlaps sources targets sourceFaces targetBox)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : targets.map (fun target => boxCuts (targetBox target)) = gridCutWords columns rows)
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third)
    (reading : Source → Rational) :
    sumFin (fun i : Fin sources.length => sumFin (overlaps.weight i) * reading (sources[i.val]'i.isLt)) =
      sumFin (fun i : Fin sources.length =>
        CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) * reading (sources[i.val]'i.isLt)) :=
  overlaps.source_reading_of_perm parent xChain yChain xOrdered yOrdered
    (words ▸ Permutation.refl _) covered reading

end Overlaps

end Purelib.Geometry.Triangles.ClippedTriangle.Fan
