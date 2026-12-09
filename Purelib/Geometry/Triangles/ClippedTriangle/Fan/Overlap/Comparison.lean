module

public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Interval.Partition
public import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.AbsoluteArea
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Mass
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Quantitative comparison of signed triangle overlaps

Both independent tag words retain their own indices. The signed comparison
uses the actual shared overlap entries, with absolute mass paying its energy.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlaps

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_sub sumFin_succ sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Algebra.FiniteSum.Rational.Squares

/-- A signed matrix sum is paid by its actual absolute mass and squared entries. -/
private theorem signed_sum_sq_le {rows columns : Nat} (weights values : Fin rows → Fin columns → Rational) :
    (sumFin (fun i => sumFin (fun j => weights i j * values i j))) ^ 2 ≤
      sumFin (fun i => sumFin (fun j => Fraction.abs (weights i j))) *
        sumFin (fun i => sumFin (fun j => Fraction.abs (weights i j) * (values i j) ^ 2)) := by
  let groups := fun i : Fin rows => List.ofFn fun j : Fin columns => (i, j)
  let entries := (List.ofFn groups).flatten
  let mass := fun pair : Fin rows × Fin columns => Fraction.abs (weights pair.1 pair.2)
  let oriented := fun pair : Fin rows × Fin columns =>
    if 0 ≤ weights pair.1 pair.2 then values pair.1 pair.2 else -values pair.1 pair.2
  have fold (value : Fin rows × Fin columns → Rational) :
      coordinateSum (entries.map value) = sumFin (fun i => sumFin (fun j => value (i, j))) :=
    (coordinateSum_map_flatten_ofFn groups value).trans
      (sumFin_congr (fun i => coordinateSum_map_ofFn (fun j : Fin columns => (i, j)) value))
  have signed (pair : Fin rows × Fin columns) :
      mass pair * oriented pair = weights pair.1 pair.2 * values pair.1 pair.2 := by
    dsimp only [mass, oriented]
    split
    · next nonnegative => rw [Bounds.Abs.abs_of_nonnegative nonnegative]
    · next notNonnegative =>
      have nonpositive := (Basic.le_total (weights pair.1 pair.2) 0).elim id
        (fun positive => (notNonnegative positive).elim)
      rewrite [Bounds.Abs.abs_of_nonpositive nonpositive]
      ring1
  have squared (pair : Fin rows × Fin columns) :
      mass pair * oriented pair ^ 2 = mass pair * values pair.1 pair.2 ^ 2 := by
    dsimp only [oriented]
    split <;> ring1
  have paid := coordinateSum_weighted_sq_le entries mass oriented
    (fun pair _ => Arithmetic.abs_nonneg_direct (weights pair.1 pair.2))
  have center := (congrArg coordinateSum (Map.map_congr_left (fun pair _ => signed pair))).trans
    (fold (fun pair => weights pair.1 pair.2 * values pair.1 pair.2))
  have energy := (congrArg coordinateSum (Map.map_congr_left (fun pair _ => squared pair))).trans
    (fold (fun pair => Fraction.abs (weights pair.1 pair.2) * values pair.1 pair.2 ^ 2))
  exact (congrArg (· ^ 2) center.symm).trans_le
    (paid.trans_eq (congrArg₂ (· * ·) (fold mass) energy))

/-- A finite sum of nonnegative rational entries uses the original bounded index order. -/
private theorem sum_nonnegative {size : Nat} {values : Fin size → Rational}
    (nonnegative : ∀ index, 0 ≤ values index) : 0 ≤ sumFin values :=
  (sumFin_zero (n := size) (K := Rational)).symm.trans_le (sumFin_le nonnegative)

variable {Source Target : Type} {sources : List Source} {targets : List Target}
  {sourceFaces : Source → List CoordinateTriangle} {targetBox : Target → Box}

/-- Compare the original source tags with the target tags weighted by the saved clipping columns. -/
private theorem source_clippedTarget_sq_le (overlaps : Overlaps sources targets sourceFaces targetBox)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : List.Perm (targets.map (fun target => boxCuts (targetBox target))) (gridCutWords columns rows))
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third)
    (sourceReading : Source → Rational) (targetReading : Target → Rational) :
    (sumFin (fun i : Fin sources.length =>
        CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) * sourceReading (sources[i.val]'i.isLt)) -
      sumFin (fun j : Fin targets.length =>
        sumFin (fun i : Fin sources.length => overlaps.weight i j) * targetReading (targets[j.val]'j.isLt))) ^ 2 ≤
      sumFin (fun i : Fin sources.length => absoluteAreaSum (sourceFaces (sources[i.val]'i.isLt))) *
        sumFin (fun i : Fin sources.length => sumFin (fun j : Fin targets.length => Fraction.abs (overlaps.weight i j) *
          (sourceReading (sources[i.val]'i.isLt) - targetReading (targets[j.val]'j.isLt)) ^ 2)) := by
  let first := fun i : Fin sources.length => sourceReading (sources[i.val]'i.isLt)
  let last := fun j : Fin targets.length => targetReading (targets[j.val]'j.isLt)
  let delta := fun i j => first i - last j
  have source := overlaps.source_reading_of_perm parent xChain yChain xOrdered yOrdered words covered sourceReading
  have residual := weighted_difference_eq overlaps.weight first last
  have norm := signed_sum_sq_le overlaps.weight delta
  have mass := overlaps.source_mass_le_of_perm parent xChain yChain xOrdered yOrdered words covered
  have energyPositive : 0 ≤ sumFin (fun i : Fin sources.length => sumFin (fun j : Fin targets.length =>
      Fraction.abs (overlaps.weight i j) * delta i j ^ 2)) :=
    sum_nonnegative (fun i => sum_nonnegative (fun j => Arithmetic.mul_nonneg_direct
      (Arithmetic.abs_nonneg_direct _) (Arithmetic.sq_nonneg_direct _)))
  exact (congrArg₂ (fun first last : Rational => (first - last) ^ 2) source.symm rfl).trans_le
    ((congrArg (· ^ 2) residual).trans_le
      (norm.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct mass energyPositive)))

/-- The original source and target readings differ by at most the actual geometric overlap energy.

Source conservation and absolute mass follow from the covered original
triangles. The target input must prove signed occupancy at every original
target index. Both readings use their own retained tag data, and the square
energy charges the magnitude of the same stored signed overlap entries.
-/
theorem source_target_sq_le (overlaps : Overlaps sources targets sourceFaces targetBox)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : targets.map (fun target => boxCuts (targetBox target)) = gridCutWords columns rows)
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third)
    (targetArea : Target → Rational)
    (targetMarginal : ∀ j : Fin targets.length,
      sumFin (fun i : Fin sources.length => overlaps.weight i j) = targetArea (targets[j.val]'j.isLt))
    (sourceReading : Source → Rational) (targetReading : Target → Rational) :
    (sumFin (fun i : Fin sources.length =>
        CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) * sourceReading (sources[i.val]'i.isLt)) -
      sumFin (fun j : Fin targets.length =>
        targetArea (targets[j.val]'j.isLt) * targetReading (targets[j.val]'j.isLt))) ^ 2 ≤
      sumFin (fun i : Fin sources.length => absoluteAreaSum (sourceFaces (sources[i.val]'i.isLt))) *
        sumFin (fun i : Fin sources.length => sumFin (fun j : Fin targets.length => Fraction.abs (overlaps.weight i j) *
          (sourceReading (sources[i.val]'i.isLt) - targetReading (targets[j.val]'j.isLt)) ^ 2)) := by
  have target := sumFin_congr
    (fun j => congrArg (· * targetReading (targets[j.val]'j.isLt)) (targetMarginal j))
  rewrite [← target]
  exact source_clippedTarget_sq_le overlaps parent xChain yChain xOrdered yOrdered
    (words ▸ Permutation.refl _) covered
    sourceReading targetReading

/-- A signed sum's absolute value is at most the sum of its original entry magnitudes. -/
private theorem sumFin_abs_le {count : Nat} (values : Fin count → Rational) :
    Fraction.abs (sumFin values) ≤ sumFin (fun index => Fraction.abs (values index)) := by
  induction count with
  | zero =>
    change Fraction.abs (0 : Rational) ≤ 0
    decide
  | succ count previous =>
    rewrite [sumFin_succ, sumFin_succ]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (previous (fun index => values index.succ)))

/-- Pay a clipping column with separately checked errors at its original source occurrences.

The other contributions retain the same original source indices and their
exact sum is the independent target area. The allowances can be zero
for all source occurrences with a known exact or empty intersection.
-/
theorem column_error_le (overlaps : Overlaps sources targets sourceFaces targetBox)
    (j : Fin targets.length) (targetArea : Rational)
    (contributions errors : Fin sources.length → Rational)
    (conserved : sumFin contributions = targetArea)
    (paid : ∀ i, Fraction.abs (overlaps.weight i j - contributions i) ≤ errors i) :
    Fraction.abs (sumFin (fun i => overlaps.weight i j) - targetArea) ≤ sumFin errors := by
  rewrite [← conserved, ← sumFin_sub]
  exact (sumFin_abs_le _).trans (sumFin_le paid)

/-- The original independently weighted target tags are compared with their saved clipping columns.

The per-column area errors pay the difference with the actual target
readings. The same two original finite index sets determine every summand.
-/
private theorem targetError_sq_le (overlaps : Overlaps sources targets sourceFaces targetBox)
    (targetArea targetReading : Target → Rational) (areaError : Fin targets.length → Rational)
    (paid : ∀ j : Fin targets.length,
      Fraction.abs (sumFin (fun i : Fin sources.length => overlaps.weight i j) -
        targetArea (targets[j.val]'j.isLt)) ≤ areaError j) :
    (sumFin (fun j : Fin targets.length =>
        sumFin (fun i : Fin sources.length => overlaps.weight i j) * targetReading (targets[j.val]'j.isLt)) -
      sumFin (fun j : Fin targets.length =>
        targetArea (targets[j.val]'j.isLt) * targetReading (targets[j.val]'j.isLt))) ^ 2 ≤
      sumFin areaError * sumFin (fun j : Fin targets.length =>
        areaError j * targetReading (targets[j.val]'j.isLt) ^ 2) := by
  let reading := fun j : Fin targets.length => targetReading (targets[j.val]'j.isLt)
  let signedError := fun j : Fin targets.length =>
    sumFin (fun i : Fin sources.length => overlaps.weight i j) - targetArea (targets[j.val]'j.isLt)
  have weighted := signed_sum_sq_le (rows := 1) (fun _ j => signedError j) (fun _ j => reading j)
  have singleton (entries : Fin 1 → Rational) : sumFin entries = entries 0 := by
    rewrite [sumFin_succ]
    change entries 0 + 0 = entries 0
    ring1
  rewrite [singleton, singleton, singleton] at weighted
  have combined : (sumFin (fun j : Fin targets.length =>
      sumFin (fun i : Fin sources.length => overlaps.weight i j) * reading j) -
      sumFin (fun j : Fin targets.length => targetArea (targets[j.val]'j.isLt) * reading j)) =
      sumFin (fun j => signedError j * reading j) := by
    rewrite [← sumFin_sub]
    exact sumFin_congr (fun j => by dsimp only [signedError]; ring1)
  rewrite [combined]
  refine weighted.trans (Arithmetic.mul_le_mul_direct (sumFin_le paid) ?_ ?_ ?_)
  · exact sumFin_le (fun j => Arithmetic.mul_le_mul_of_nonneg_right_direct (paid j)
      (Arithmetic.sq_nonneg_direct (reading j)))
  · exact sum_nonnegative (fun j => Arithmetic.mul_nonneg_direct
      (Arithmetic.abs_nonneg_direct (signedError j)) (Arithmetic.sq_nonneg_direct (reading j)))
  · exact sum_nonnegative (fun j => (Arithmetic.abs_nonneg_direct (signedError j)).trans (paid j))

/-- Compare the two independent tagged readings when the original clipping columns have bounded area errors.

The first term is the geometric energy of the saved overlaps using the
actual source and target readings. Each additional error belongs to the same
independently weighted target tag that it pays.
-/
theorem source_target_sq_le_of_marginal_error (overlaps : Overlaps sources targets sourceFaces targetBox)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : List.Perm (targets.map (fun target => boxCuts (targetBox target))) (gridCutWords columns rows))
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third)
    (targetArea : Target → Rational) (sourceReading : Source → Rational) (targetReading : Target → Rational)
    (areaError : Fin targets.length → Rational)
    (paid : ∀ j : Fin targets.length,
      Fraction.abs (sumFin (fun i : Fin sources.length => overlaps.weight i j) -
        targetArea (targets[j.val]'j.isLt)) ≤ areaError j) :
    (sumFin (fun i : Fin sources.length =>
        CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) * sourceReading (sources[i.val]'i.isLt)) -
      sumFin (fun j : Fin targets.length =>
        targetArea (targets[j.val]'j.isLt) * targetReading (targets[j.val]'j.isLt))) ^ 2 ≤
      2 * (sumFin (fun i : Fin sources.length => absoluteAreaSum (sourceFaces (sources[i.val]'i.isLt))) *
        sumFin (fun i : Fin sources.length => sumFin (fun j : Fin targets.length => Fraction.abs (overlaps.weight i j) *
          (sourceReading (sources[i.val]'i.isLt) - targetReading (targets[j.val]'j.isLt)) ^ 2)) +
        sumFin areaError * sumFin (fun j : Fin targets.length =>
          areaError j * targetReading (targets[j.val]'j.isLt) ^ 2)) := by
  let source := sumFin (fun i : Fin sources.length =>
    CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) * sourceReading (sources[i.val]'i.isLt))
  let clipped := sumFin (fun j : Fin targets.length =>
    sumFin (fun i : Fin sources.length => overlaps.weight i j) * targetReading (targets[j.val]'j.isLt))
  let target := sumFin (fun j : Fin targets.length =>
    targetArea (targets[j.val]'j.isLt) * targetReading (targets[j.val]'j.isLt))
  have sourceBound := source_clippedTarget_sq_le overlaps parent xChain yChain xOrdered yOrdered words covered
    sourceReading targetReading
  have targetBound := targetError_sq_le overlaps targetArea targetReading areaError paid
  calc
    (source - target) ^ 2 = ((source - clipped) + (clipped - target)) ^ 2 := by ring1
    _ ≤ 2 * ((source - clipped) ^ 2 + (clipped - target) ^ 2) := Bounds.Square.add_sq_le_two _ _
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct sourceBound targetBound) (by decide)

end Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlaps
