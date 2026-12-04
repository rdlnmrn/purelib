module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetComparison
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Cover
import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Partition
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Prepared
import Purelib.Tactic.Ring

/-! # Conserve original projected clips along a mixed-depth checked inverse cover -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open GaussMap (chartEquation chartPartition chartPoint)
open GaussMap.Census.Named (TargetCover)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (cells child)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
  (boxCuts continueCuts overlap_clipped_area_of_perm prepared_cutWords_perm)
open Purelib.Integration.Partition (Interval)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureReading prepared spatialDepth extraDepth quarter} {cornerDepth vertexDepth : Nat}

namespace ProjectedRow

variable (row : ProjectedRow original cornerDepth)

/-- Read the actual root-selected original triangles with their retained signed coefficient. -/
private def clippedTerm (box : Box) : Rational := (row.clipRoot box).2.val * row.coefficient

/-- The actual clip reads the selected signed area of the unchanged original triangle list. -/
private theorem clippedTerm_eq (box : Box) :
    row.clippedTerm box = CoordinateFan.areaSum (continueCuts (boxCuts box) row.fan) * row.coefficient := by
  let clip := row.clipRoot box
  exact congrArg (· * row.coefficient) (clip.2.property.trans (congrArg CoordinateFan.areaSum clip.1.property))

/-- The four actual child clips conserve the same original row and its existing signed coefficient. -/
private theorem clippedTerm_quadrants (box : Box) :
    row.clippedTerm box = row.clippedTerm (child box false false) + row.clippedTerm (child box true false) +
      row.clippedTerm (child box false true) + row.clippedTerm (child box true true) := by
  let area := fun part => CoordinateFan.areaSum (continueCuts (boxCuts part) row.fan)
  let horizontal : Bounds := ⟨box.xLower, box.xUpper, box.x_valid⟩
  let vertical : Bounds := ⟨box.yLower, box.yUpper, box.y_valid⟩
  have split := overlap_clipped_area_of_perm (cells 1 box) id box
    (Interval.dyadic_chain horizontal 1) (Interval.dyadic_chain vertical 1)
    (Interval.dyadic_ordered horizontal 1) (Interval.dyadic_ordered vertical 1)
    (prepared_cutWords_perm box 1) row.fan
  change ((cells 1 box).map area).sum = area box at split
  change area (child box false false) + (area (child box true false) +
    (area (child box false true) + (area (child box true true) + 0))) = area box at split
  rw [row.clippedTerm_eq box, row.clippedTerm_eq (child box false false),
    row.clippedTerm_eq (child box true false), row.clippedTerm_eq (child box false true),
    row.clippedTerm_eq (child box true true)]
  change area box * row.coefficient = _
  rw [← split]
  ring1

/-- Read the original weighted projected clips on one class of the same checked inverse cover.

The selected cover uses the cyclic chart of this exact original source
row and the same original partition and refined vertex samples. Each
original target rectangle is cut independently with its checked inverse
entry, or its actual absence, determining the selected class.
-/
public def coverClipTerm (samples : AtlasVertices original vertexDepth) {box : Box}
    (cover : TargetCover (chartEquation row.axis equation) (chartPartition row.axis input.partition).partition
      original.mesh.orders (fun vertex => chartPoint row.axis (samples.val vertex)) box)
    (accepted : Bool) : Rational :=
  cover.sum fun part entry => if entry.isSome = accepted then row.clippedTerm part else 0

/-- Accepted and omitted target clips together read the complete existing original signed root clip. -/
public theorem coverClipTerm_add_omitted (samples : AtlasVertices original vertexDepth) {box : Box}
    (cover : TargetCover (chartEquation row.axis equation) (chartPartition row.axis input.partition).partition
      original.mesh.orders (fun vertex => chartPoint row.axis (samples.val vertex)) box) :
    row.coverClipTerm samples cover true + row.coverClipTerm samples cover false =
      (row.clipRoot box).2.val * row.coefficient := by
  unfold coverClipTerm
  apply cover.sum_add_eq _ _ row.clippedTerm _ row.clippedTerm_quadrants
  intro part entry
  cases entry with
  | none => exact Purelib.Data.Rat.Fraction.Field.zero_add _
  | some saved => exact _root_.add_zero _

end ProjectedRow

namespace AtlasClipping

/-- The signed source reading at one original ambient leaf on a single retained target rectangle.

Only retained original rows on this chart and original ambient leaf
contribute. Every corresponding original fan is clipped directly against
this rectangle, with the original coefficient and full-turn period.
-/
public def fullTurnClippedLeaf (rows : List (ProjectedRow original cornerDepth)) (box : Box)
    (axis : Fin 3) (leaf : Fin input.partition.leaves.length) : Rational :=
  (sumFin fun i : Fin rows.length =>
    let row := rows.get i
    if leaf = row.ambientLeaf then
      if axis = row.axis then row.clippedTerm box else 0
    else 0) / quarter.fullTurnDenominator

/-- A legacy target occurrence gives exactly the same signed original ambient-leaf term. -/
public theorem fullTurnLeafAtom_eq_clippedLeaf {rows : List (ProjectedRow original cornerDepth)}
    {target : Box} {depth : Nat} (bank : AtlasClipping rows target depth) (axis : Fin 3)
    (index : Fin (cells (depth + 1) target).length) (leaf : Fin input.partition.leaves.length) :
    bank.fullTurnLeafAtom axis index leaf =
      fullTurnClippedLeaf rows ((cells (depth + 1) target).get index) axis leaf := by
  let box := (cells (depth + 1) target).get index
  rw [bank.fullTurnLeafAtom_eq, bank.leafAtom_eq_fold, bank.foldLeaf_eq]
  unfold fullTurnClippedLeaf
  apply congrArg (· / quarter.fullTurnDenominator)
  apply sumFin_congr
  intro i
  by_cases sameLeaf : leaf = (rows.get i).ambientLeaf
  · rw [ite_eq_left sameLeaf, ite_eq_left sameLeaf]
    by_cases sameAxis : axis = (rows.get i).axis
    · rw [ite_eq_left sameAxis, ite_eq_left sameAxis, (rows.get i).clippedTerm_eq box,
        bank.weight_original i index]
    · rw [ite_eq_right sameAxis, ite_eq_right sameAxis]
  · rw [ite_eq_right sameLeaf, ite_eq_right sameLeaf]

end AtlasClipping

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
