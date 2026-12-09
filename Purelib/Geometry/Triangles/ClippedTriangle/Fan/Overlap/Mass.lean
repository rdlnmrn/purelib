module

public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.AbsoluteArea
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Absolute mass of the original triangle overlaps

A covered source triangle retains its original orientation in every target
cell. Mixed source fans are bounded by the sum of their original absolute
triangle areas.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan

open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Vector (DependentMatrix)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List.Rat.Linear (sum_add sum_congr sum_le sum_mul_right sum_zero)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum_eq_sum coordinateSum_map_eq_sumFin)

/-- A single original triangle has a unit sign relating its signed and absolute areas. -/
private theorem triangle_orientation (triangle : CoordinateTriangle) :
    ∃ factor : Rational, (factor = 1 ∨ factor = -1) ∧
      absoluteAreaSum [triangle] = factor * CoordinateFan.areaSum [triangle] := by
  let area := coordinateTriangleArea triangle.first triangle.second triangle.third
  rcases Basic.le_total 0 area with positive | negative
  · refine ⟨1, Or.inl rfl, ?_⟩
    change Fraction.abs area + 0 = 1 * (area + 0)
    rw [Bounds.Abs.abs_of_nonnegative positive]
    ring1
  · refine ⟨-1, Or.inr rfl, ?_⟩
    change Fraction.abs area + 0 = (-1) * (area + 0)
    rw [Bounds.Abs.abs_of_nonpositive negative]
    ring1

/-- One original triangle has the same absolute mass as its actual clipped pieces. -/
private theorem absoluteAreaSum_cell (target : Box) (triangle : CoordinateTriangle) :
    absoluteAreaSum (continueCuts (boxCuts target) [triangle]) = Fraction.abs (cellArea target triangle) := by
  obtain ⟨factor, unit, aligned⟩ := triangle_orientation triangle
  exact (absoluteAreaSum_continueCuts_of_orientation (boxCuts target) [triangle] factor unit aligned).trans
    (continueCuts_absolute_of_orientation (boxCuts target) [triangle] factor unit aligned).symm

/-- Absolute masses add across original occurrences after the same clipping continuation. -/
theorem absoluteAreaSum_cells (target : Box) (faces : List CoordinateTriangle) :
    absoluteAreaSum (continueCuts (boxCuts target) faces) =
      (faces.map fun triangle => Fraction.abs (cellArea target triangle)).sum := by
  induction faces with
  | nil =>
    rw [continueCuts_nil]
    rfl
  | cons triangle rest ih =>
    change absoluteAreaSum (continueCuts (boxCuts target) ([triangle] ++ rest)) =
      Fraction.abs (cellArea target triangle) + (rest.map fun face => Fraction.abs (cellArea target face)).sum
    rw [continueCuts_append, absoluteAreaSum_append, absoluteAreaSum_cell, ih]

namespace OverlapEntry

/-- Fold the absolute areas of the actual clipped pieces retained by this entry. -/
def absoluteMass {faces : List CoordinateTriangle} {target : Box} (entry : OverlapEntry faces target) : Rational :=
  absoluteAreaSum entry.1.val

/-- The retained pieces have the sum of the absolute clipped weights of the original triangles.

The right side counts every original occurrence, with no cancellation
between distinct original faces of opposite orientation. -/
theorem absoluteMass_original {faces : List CoordinateTriangle} {target : Box}
    (entry : OverlapEntry faces target) :
    entry.absoluteMass = (faces.map fun triangle => Fraction.abs (cellArea target triangle)).sum := by
  unfold absoluteMass
  rw [entry.1.property]
  exact absoluteAreaSum_cells target faces

end OverlapEntry

/-- The exact sum of the absolute clipped occurrence masses is the root clipped mass.

Each original triangle keeps its orientation in every clip. The
identity adds absolute masses before combining distinct sources, so it
applies to overlapping or oppositely oriented original triangles.
-/
theorem overlap_clipped_absoluteMass_eq_of_perm {Target : Type} (targets : List Target) (targetBox : Target → Box)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : List.Perm (targets.map (fun target => boxCuts (targetBox target))) (gridCutWords columns rows))
    (faces : List CoordinateTriangle) :
    (targets.map fun target => absoluteAreaSum (continueCuts (boxCuts (targetBox target)) faces)).sum =
      absoluteAreaSum (continueCuts (boxCuts parent) faces) := by
  have single (triangle : CoordinateTriangle) :
      (targets.map fun target => absoluteAreaSum (continueCuts (boxCuts (targetBox target)) [triangle])).sum =
        absoluteAreaSum (continueCuts (boxCuts parent) [triangle]) := by
    let read := fun target => CoordinateFan.areaSum (continueCuts (boxCuts (targetBox target)) [triangle])
    obtain ⟨factor, unit, aligned⟩ := triangle_orientation triangle
    calc
      _ = (targets.map fun target => read target * factor).sum := by
        apply sum_congr
        intro target _
        exact (absoluteAreaSum_continueCuts_of_orientation
          (boxCuts (targetBox target)) [triangle] factor unit aligned).trans (by
            change factor * read target = read target * factor
            ring1)
      _ = (targets.map read).sum * factor := sum_mul_right read factor targets
      _ = CoordinateFan.areaSum (continueCuts (boxCuts parent) [triangle]) * factor :=
        congrArg (· * factor)
          (overlap_clipped_area_of_perm targets targetBox parent xChain yChain xOrdered yOrdered words _)
      _ = _ := (show _ = factor * CoordinateFan.areaSum (continueCuts (boxCuts parent) [triangle]) by ring1).trans
        (absoluteAreaSum_continueCuts_of_orientation (boxCuts parent) [triangle] factor unit aligned).symm
  induction faces with
  | nil =>
    rw [continueCuts_nil]
    apply (sum_congr _ _ targets ?_).trans (sum_zero targets)
    intro target _
    rw [continueCuts_nil]
    rfl
  | cons face rest ih =>
    let head := fun target => absoluteAreaSum (continueCuts (boxCuts (targetBox target)) [face])
    let tail := fun target => absoluteAreaSum (continueCuts (boxCuts (targetBox target)) rest)
    have add (box : Box) : absoluteAreaSum (continueCuts (boxCuts box) (face :: rest)) =
        absoluteAreaSum (continueCuts (boxCuts box) [face]) + absoluteAreaSum (continueCuts (boxCuts box) rest) := by
      change absoluteAreaSum (continueCuts (boxCuts box) ([face] ++ rest)) = _
      rw [continueCuts_append, absoluteAreaSum_append]
    calc
      _ = (targets.map fun target => head target + tail target).sum :=
        sum_congr _ _ targets (fun target _ => add (targetBox target))
      _ = (targets.map head).sum + (targets.map tail).sum := sum_add _ _ _
      _ = _ := (congrArg₂ (· + ·) (single face) ih).trans (add parent).symm

/-- The absolute clipped grid mass is bounded by the original absolute triangle mass.

The vertices can lie outside the parent grid. The same signed cuts
determine both the retained parent area and each retained target area.
-/
theorem overlap_clipped_mass_le_of_perm {Target : Type} (targets : List Target) (targetBox : Target → Box)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : List.Perm (targets.map (fun target => boxCuts (targetBox target))) (gridCutWords columns rows))
    (faces : List CoordinateTriangle) :
    (targets.map fun target => Fraction.abs (CoordinateFan.areaSum
      (continueCuts (boxCuts (targetBox target)) faces))).sum ≤ absoluteAreaSum faces := by
  calc
    _ ≤ (targets.map fun target => absoluteAreaSum (continueCuts (boxCuts (targetBox target)) faces)).sum :=
      sum_le _ _ targets (fun target _ => areaSum_abs_le (continueCuts (boxCuts (targetBox target)) faces))
    _ = _ := overlap_clipped_absoluteMass_eq_of_perm targets targetBox parent
      xChain yChain xOrdered yOrdered words faces
    _ ≤ _ := continueCuts_mass_le (boxCuts parent) faces

/-- The signed area of the actual covered cuts has at most the original absolute triangle mass.

The target occurrences permute to a grid covering every source vertex. Mixed signed
triangles and repeated or degenerate occurrences remain in the source list.
-/
theorem overlap_mass_le_of_perm {Target : Type} (targets : List Target) (targetBox : Target → Box)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : List.Perm (targets.map (fun target => boxCuts (targetBox target))) (gridCutWords columns rows))
    (faces : List CoordinateTriangle)
    (_covered : ∀ face ∈ faces,
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third) :
    (targets.map fun target => Fraction.abs (CoordinateFan.areaSum
      (continueCuts (boxCuts (targetBox target)) faces))).sum ≤ absoluteAreaSum faces :=
  overlap_clipped_mass_le_of_perm targets targetBox parent xChain yChain xOrdered yOrdered words faces

/-- The signed area of the actual covered cuts has at most the original absolute triangle mass.

The original ordered target grid covers every source vertex. Mixed signed
triangles and repeated or degenerate occurrences remain in the source list.
-/
theorem overlap_mass_le {Target : Type} (targets : List Target) (targetBox : Target → Box)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : targets.map (fun target => boxCuts (targetBox target)) = gridCutWords columns rows)
    (faces : List CoordinateTriangle)
    (covered : ∀ face ∈ faces,
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third) :
    (targets.map fun target => Fraction.abs (CoordinateFan.areaSum
      (continueCuts (boxCuts (targetBox target)) faces))).sum ≤ absoluteAreaSum faces :=
  overlap_mass_le_of_perm targets targetBox parent xChain yChain xOrdered yOrdered
    (words ▸ Permutation.refl _) faces covered

namespace Overlaps

variable {Source Target : Type} {sources : List Source} {targets : List Target}
  {sourceFaces : Source → List CoordinateTriangle} {targetBox : Target → Box}

/-- Read the absolute area of the cached pieces at the original pair of overlap indices. -/
def absoluteMass (overlaps : Overlaps sources targets sourceFaces targetBox)
    (i : Fin sources.length) (j : Fin targets.length) : Rational :=
  OverlapEntry.absoluteMass (DependentMatrix.get overlaps i j)

/-- The indexed cached mass agrees with the original per-triangle absolute clipped areas. -/
theorem absoluteMass_original (overlaps : Overlaps sources targets sourceFaces targetBox)
    (i : Fin sources.length) (j : Fin targets.length) :
    overlaps.absoluteMass i j = ((sourceFaces (sources[i.val]'i.isLt)).map fun triangle =>
      Fraction.abs (cellArea (targetBox (targets[j.val]'j.isLt)) triangle)).sum :=
  OverlapEntry.absoluteMass_original (DependentMatrix.get overlaps i j)

/-- The same stored overlap matrix has at most the original source fans' absolute area. -/
theorem source_mass_le_of_perm (overlaps : Overlaps sources targets sourceFaces targetBox)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : List.Perm (targets.map (fun target => boxCuts (targetBox target))) (gridCutWords columns rows))
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third) :
    sumFin (fun i : Fin sources.length => sumFin (fun j : Fin targets.length =>
      Fraction.abs (overlaps.weight i j))) ≤
      sumFin (fun i : Fin sources.length => absoluteAreaSum (sourceFaces (sources[i.val]'i.isLt))) := by
  apply sumFin_le
  intro i
  let read := fun target => Fraction.abs
    (CoordinateFan.areaSum (continueCuts (boxCuts (targetBox target)) (sourceFaces (sources[i.val]'i.isLt))))
  calc
    _ = sumFin (fun j : Fin targets.length => read (targets[j.val]'j.isLt)) :=
      sumFin_congr (fun j => congrArg Fraction.abs (overlaps.weight_original i j))
    _ = (targets.map read).sum := (coordinateSum_map_eq_sumFin targets read).symm.trans (coordinateSum_eq_sum _)
    _ ≤ _ := overlap_mass_le_of_perm targets targetBox parent xChain yChain xOrdered yOrdered words _ (covered i)

/-- The same stored overlap matrix has at most the original source fans' absolute area. -/
theorem source_mass_le (overlaps : Overlaps sources targets sourceFaces targetBox)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : targets.map (fun target => boxCuts (targetBox target)) = gridCutWords columns rows)
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third) :
    sumFin (fun i : Fin sources.length => sumFin (fun j : Fin targets.length =>
      Fraction.abs (overlaps.weight i j))) ≤
      sumFin (fun i : Fin sources.length => absoluteAreaSum (sourceFaces (sources[i.val]'i.isLt))) :=
  overlaps.source_mass_le_of_perm parent xChain yChain xOrdered yOrdered
    (words ▸ Permutation.refl _) covered

end Overlaps

end Purelib.Geometry.Triangles.ClippedTriangle.Fan
