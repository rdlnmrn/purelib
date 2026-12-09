module
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Density

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PartitionComparison
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.QuarterRotation
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.Signed
public import Purelib.Integration.Box.Cell

import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Source bounds on original physical sector squares

The bounds use the retained circle cache and the original signed sector source.
They concern the original positive-coordinate squares, before any independent
physical change-of-variables or mapped-region integration comparison.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Box.Cell (BoxIntegrationCell boxIntegralBound boxIntegralBound_width boxIntegrationCells)
open Purelib.Integration.Box.Common (Entry entries)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)

/-- The actual masked signed source lies in the global signed-density range. -/
theorem signedReading_range (quarter : Quadrant) (point : Canonical) :
    -4 ≤ signedReading quarter point ∧ signedReading quarter point ≤ 0 := by
  let rotated := Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)
  change -4 ≤ (if decide (Contains quarter rotated) then -density.eval (Point.environment rotated) else 0) ∧
    (if decide (Contains quarter rotated) then -density.eval (Point.environment rotated) else 0) ≤ 0
  cases selected : decide (Contains quarter rotated) with
  | false =>
      change (-4 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 0
      exact ⟨by decide, le_rfl⟩
  | true =>
      change -4 ≤ -density.eval (Point.environment rotated) ∧
        -density.eval (Point.environment rotated) ≤ 0
      exact negative_density_magnitude rotated

/-- The original signed reference readings selected by a physical boundary cover have a content bound.

Rotate each original leaf into the cover's coordinates to test overlap. The
result counts its original weight and source value once even if several
boxes meet the leaf. The mesh's fineness pays enlargement of that same cover.
-/
theorem signedReading_boundaryContribution {quarter : Quadrant} {mesh : Mesh Box.unit}
    (observation : Mesh.Observation mesh (signedReading quarter)) (cover : List Box)
    {extra : Rational} (positive : 0 < extra) (fine : mesh.Fine (Mesh.coverMargin cover extra ^ 2)) :
    let samples := observation.samples.filter fun sample =>
      Mesh.meetsCover (Box.QuarterRotation.rotate quarter sample.box) cover
    let bound := ((cover.map Box.Content.boxContent).sum + extra) * 4;
    -bound ≤ (samples.map Mesh.Sample.weighted).sum ∧ (samples.map Mesh.Sample.weighted).sum ≤ bound := by
  let localCover := cover.map (Box.QuarterRotation.unrotate quarter)
  let test (leaf : Box) := Mesh.meetsCover (Box.QuarterRotation.rotate quarter leaf) cover
  have sameMargin : Mesh.coverMargin localCover extra = Mesh.coverMargin cover extra :=
    Mesh.rotatedCover_margin (Box.QuarterRotation.inverse quarter) cover extra
  have localFine : mesh.Fine (Mesh.coverMargin localCover extra ^ 2) := by
    rewrite [sameMargin]
    exact fine
  have bounded := observation.testSamples_weighted_cover_bounds_of_root test localCover
    (Mesh.coverMargin_positive localCover positive).le (by decide : (0 : Rational) ≤ 4) localFine
    (fun leaf selected => (Mesh.meetsCover_unrotate quarter leaf cover).trans selected)
    (fun point _ =>
      let range := signedReading_range quarter point
      ⟨range.1, range.2.trans (by decide)⟩)
  have content : (localCover.map Box.Content.boxContent).sum = (cover.map Box.Content.boxContent).sum :=
    Mesh.rotatedCover_content (Box.QuarterRotation.inverse quarter) cover
  have enlarged := Mesh.coverMargin_enlarged_content_le localCover positive
  rewrite [content] at enlarged
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct enlarged (by decide : (0 : Rational) ≤ 4)
  exact ⟨(Arithmetic.neg_le_neg_direct paid).trans bounded.1, bounded.2.trans paid⟩

/-- A single rational point in an original square can be retained as a tag of that square.

All other squares retain their original lower corners, and the supplied reading
and its circle cache remain unchanged. -/
@[expose] def Reading.tagAt {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (index : Grid.Index (2 ^ depth)) (point : Point Rational) (inside : Grid.Contains index point) :
    Tagged quarter depth where
  reading := reading
  tag := fun other => if other = index then point else corner other
  inside := by
    intro other
    by_cases equal : other = index
    · subst other
      rw [ite_eq_left rfl]
      exact inside
    · simp only [ite_eq_right equal]
      exact corner_contains reading.grid.positive other

/-- Any rational point in an original square pays its actual signed-source difference
from that square's original cached contribution. -/
theorem Reading.signedReading_paid {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (index : Grid.Index (2 ^ depth)) (point : Canonical)
    (inside : Grid.Contains index (⟨point.re, point.im⟩ : Point Rational)) :
    -reading.childPayment index ≤
        (Cell.build quarter index).contribution - signedReading quarter point ∧
      (Cell.build quarter index).contribution - signedReading quarter point ≤ reading.childPayment index := by
  let tagged := reading.tagAt index ⟨point.re, point.im⟩ inside
  have same : tagged.contribution index = signedReading quarter point := by
    change (if decide (Contains quarter (Quadrant.rotate quarter
      (if index = index then (⟨point.re, point.im⟩ : Point Rational) else corner index))) then
      -density.eval (Point.environment (Quadrant.rotate quarter
        (if index = index then (⟨point.re, point.im⟩ : Point Rational) else corner index))) else 0) = _
    rw [ite_eq_left rfl]
    rfl
  have paid := tagged.contribution_paid index
  rw [same] at paid
  exact paid

/-- The original square as a closed rational box, with its original endpoints. -/
@[expose] def Reading.squareBox {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (index : Grid.Index (2 ^ depth)) : Box :=
  ⟨Grid.lower index.1, Grid.upper index.1, Grid.lower index.2, Grid.upper index.2,
    (corner_contains reading.grid.positive index).2.1, (corner_contains reading.grid.positive index).2.2.2⟩

/-- The box and the original square have identical rational point membership. -/
theorem Reading.squareBox_contains {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (index : Grid.Index (2 ^ depth)) (point : Canonical) :
    (reading.squareBox index).Contains point ↔
      Grid.Contains index (⟨point.re, point.im⟩ : Point Rational) := Iff.rfl

/-- The exact content of an original square box is its original grid area. -/
theorem Reading.squareBox_content {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (index : Grid.Index (2 ^ depth)) :
    Box.Content.boxContent (reading.squareBox index) = Grid.area (2 ^ depth) := by
  change (Grid.upper index.1 - Grid.lower index.1) *
    (Grid.upper index.2 - Grid.lower index.2) = Grid.area (2 ^ depth)
  rw [Grid.width index.1, Grid.width index.2]
  rfl

/-- Every retained cell's contribution is the one computed at its original index. -/
theorem Cell.contribution_eq_build {quarter : Quadrant} {n : Nat} (cell : Cell quarter n) :
    cell.contribution = (Cell.build quarter cell.index).contribution := by
  unfold Cell.contribution
  rw [cell.included_eq, cell.signedDensity_eq, cell.point_eq]
  rfl

/-- The nonnegative linear mesh radius used away from the retained circle cache. -/
@[expose] def Reading.meshRadius {quarter : Quadrant} {depth : Nat} (_reading : Reading quarter depth) : Rational :=
  2000 * (1 / ((2 ^ depth : Nat) : Rational))

/-- The original linear mesh radius is nonnegative. -/
theorem Reading.meshRadius_nonneg {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    0 ≤ reading.meshRadius := by
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  exact Arithmetic.mul_nonneg_direct coefficient
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct reading.grid.positive)).le

/-- The original cell's source enclosure, using the retained circle decision and contribution.

Circle squares use the global signed range; all other squares use the exact
cached original contribution and the original grid's linear mesh radius. -/
@[expose] def Reading.boxCell {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (cell : Cell quarter (2 ^ depth)) : BoxIntegrationCell := by
  letI : Decidable (cell.index ∈ reading.grid.circleCells) :=
    Purelib.Data.List.Membership.decideEq cell.index reading.grid.circleCells
  by_cases circle : cell.index ∈ reading.grid.circleCells
  · exact ⟨reading.squareBox cell.index, -4, 0, by decide⟩
  · have radius := reading.meshRadius_nonneg
    have negative := Arithmetic.neg_le_neg_direct radius
    have negZero : -(0 : Rational) = 0 := by ring1
    rw [negZero] at negative
    have bound := Arithmetic.add_le_add_direct negative radius
    have left : -reading.meshRadius + 0 = -reading.meshRadius := by ring1
    have right : (0 : Rational) + reading.meshRadius = reading.meshRadius := by ring1
    rw [left, right] at bound
    have translated := Arithmetic.add_le_add_right_direct bound cell.contribution
    have first : -reading.meshRadius + cell.contribution = cell.contribution - reading.meshRadius := by ring1
    have last : reading.meshRadius + cell.contribution = cell.contribution + reading.meshRadius := by ring1
    rw [first, last] at translated
    exact ⟨reading.squareBox cell.index, cell.contribution - reading.meshRadius,
      cell.contribution + reading.meshRadius, translated⟩

/-- Each original square enclosure contains the actual masked source at every rational point in that square. -/
theorem Reading.boxCell_source {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (cell : Cell quarter (2 ^ depth)) (point : Canonical)
    (inside : (reading.squareBox cell.index).Contains point) :
    (reading.boxCell cell).lower ≤ signedReading quarter point ∧
      signedReading quarter point ≤ (reading.boxCell cell).upper := by
  let _ : Decidable (cell.index ∈ reading.grid.circleCells) :=
    Purelib.Data.List.Membership.decideEq cell.index reading.grid.circleCells
  by_cases circle : cell.index ∈ reading.grid.circleCells
  · unfold Reading.boxCell
    rw [dite_eq_left circle]
    exact signedReading_range quarter point
  · have paid := reading.signedReading_paid cell.index point
      ((reading.squareBox_contains cell.index point).mp inside)
    rw [← cell.contribution_eq_build] at paid
    have payment : reading.childPayment cell.index = reading.meshRadius := by
      unfold Reading.childPayment Reading.meshRadius
      rw [ite_eq_right circle]
    rw [payment] at paid
    unfold Reading.boxCell
    rw [dite_eq_right circle]
    constructor
    · have translated := Arithmetic.add_le_add_right_direct paid.2
        (signedReading quarter point - reading.meshRadius)
      have first : cell.contribution - signedReading quarter point +
          (signedReading quarter point - reading.meshRadius) = cell.contribution - reading.meshRadius := by ring1
      have last : reading.meshRadius + (signedReading quarter point - reading.meshRadius) =
          signedReading quarter point := by ring1
      rw [first, last] at translated
      exact translated
    · have translated := Arithmetic.add_le_add_right_direct paid.1
        (signedReading quarter point + reading.meshRadius)
      have first : -reading.meshRadius + (signedReading quarter point + reading.meshRadius) =
          signedReading quarter point := by ring1
      have last : cell.contribution - signedReading quarter point +
          (signedReading quarter point + reading.meshRadius) = cell.contribution + reading.meshRadius := by ring1
      rw [first, last] at translated
      exact translated

/-- Source ranges from two original squares overlap at each common child.

The child retains both indexed grid owners. Its lower corner belongs to both
closed parent squares, including when the child has zero content; each source
bound uses the cache of its own original reading.
-/
theorem Reading.commonCell_ranges {quarter : Quadrant} {leftDepth rightDepth : Nat}
    (left : Reading quarter leftDepth) (right : Reading quarter rightDepth)
    (entry : Entry (Grid.productPartition (2 ^ leftDepth)) (Grid.productPartition (2 ^ rightDepth))) :
    let leftCell := Cell.build quarter (Grid.leftIndex left.grid.positive entry)
    let rightCell := Cell.build quarter (Grid.rightIndex right.grid.positive entry)
    (left.boxCell leftCell).lower ≤ (right.boxCell rightCell).upper ∧
      (right.boxCell rightCell).lower ≤ (left.boxCell leftCell).upper := by
  let point : Canonical := ⟨entry.box.xLower, entry.box.yLower⟩
  have inside : entry.box.Contains point := ⟨le_rfl, entry.box.x_valid, le_rfl, entry.box.y_valid⟩
  have leftParent := entry.refines_left.contains inside
  have rightParent := entry.refines_right.contains inside
  have leftParents := Grid.left_parents left.grid.positive entry
  have rightParents := Grid.right_parents right.grid.positive entry
  change entry.horizontal.val.leftOwner.parent.start ≤ point.re ∧
    point.re ≤ entry.horizontal.val.leftOwner.parent.finish ∧
    entry.vertical.val.leftOwner.parent.start ≤ point.im ∧
    point.im ≤ entry.vertical.val.leftOwner.parent.finish at leftParent
  change entry.horizontal.val.rightOwner.parent.start ≤ point.re ∧
    point.re ≤ entry.horizontal.val.rightOwner.parent.finish ∧
    entry.vertical.val.rightOwner.parent.start ≤ point.im ∧
    point.im ≤ entry.vertical.val.rightOwner.parent.finish at rightParent
  rw [leftParents.1, leftParents.2] at leftParent
  rw [rightParents.1, rightParents.2] at rightParent
  have leftSource := left.boxCell_source (Cell.build quarter (Grid.leftIndex left.grid.positive entry)) point
    ((left.squareBox_contains _ point).mpr leftParent)
  have rightSource := right.boxCell_source (Cell.build quarter (Grid.rightIndex right.grid.positive entry)) point
    ((right.squareBox_contains _ point).mpr rightParent)
  exact ⟨leftSource.1.trans rightSource.2, rightSource.1.trans leftSource.2⟩

/-- A source cell retains the box of the exact original square occurrence. -/
theorem Reading.boxCell_box {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (cell : Cell quarter (2 ^ depth)) : (reading.boxCell cell).box = reading.squareBox cell.index := by
  let _ : Decidable (cell.index ∈ reading.grid.circleCells) :=
    Purelib.Data.List.Membership.decideEq cell.index reading.grid.circleCells
  unfold Reading.boxCell
  split <;> rfl

/-- The original cached contribution belongs to its own source-cell enclosure. -/
theorem Reading.boxCell_contribution {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (cell : Cell quarter (2 ^ depth)) :
    (reading.boxCell cell).lower ≤ cell.contribution ∧ cell.contribution ≤ (reading.boxCell cell).upper := by
  let point : Canonical := ⟨(corner cell.index).x, (corner cell.index).y⟩
  have inside : (reading.squareBox cell.index).Contains point :=
    (reading.squareBox_contains cell.index point).mpr (corner_contains reading.grid.positive cell.index)
  have source := reading.boxCell_source cell point inside
  have value : signedReading quarter point = cell.contribution := by
    rw [cell.contribution_eq_build]
    rfl
  rw [value] at source
  exact source

/-- Convert the supplied reading's ordered original cell cache to source-valid box cells. -/
@[expose] def Reading.boxCells {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    List BoxIntegrationCell := reading.cells.map reading.boxCell

/-- The finite enclosure formed from the supplied reading's original ordered square cells. -/
@[expose] def Reading.boxBound {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    Interval := boxIntegralBound reading.boxCells

/-- The lower enclosure endpoint is the ordered sum of the original square bounds. -/
private theorem Reading.boxBound_lower_eq {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.boxBound.lower = ((Grid.squares (2 ^ depth)).map (fun index =>
      Grid.area (2 ^ depth) * (reading.boxCell (Cell.build quarter index)).lower)).sum := by
  have fold : ∀ indices : List (Grid.Index (2 ^ depth)),
      Purelib.Integration.lowerIntegral (boxIntegrationCells ((indices.map (Cell.build quarter)).map reading.boxCell)) =
        (indices.map (fun index => Grid.area (2 ^ depth) *
          (reading.boxCell (Cell.build quarter index)).lower)).sum := by
    intro indices
    induction indices with
    | nil => rfl
    | cons index tail ih =>
        change Box.Content.boxContent (reading.boxCell (Cell.build quarter index)).box *
            (reading.boxCell (Cell.build quarter index)).lower +
          Purelib.Integration.lowerIntegral
            (boxIntegrationCells ((tail.map (Cell.build quarter)).map reading.boxCell)) = _
        rw [reading.boxCell_box, reading.squareBox_content, ih]
        rfl
  change Purelib.Integration.lowerIntegral (boxIntegrationCells (reading.cells.map reading.boxCell)) = _
  rw [reading.cells_eq, reading.grid.cells_eq]
  exact fold _

/-- The upper enclosure endpoint is the ordered sum of the original square bounds. -/
private theorem Reading.boxBound_upper_eq {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.boxBound.upper = ((Grid.squares (2 ^ depth)).map (fun index =>
      Grid.area (2 ^ depth) * (reading.boxCell (Cell.build quarter index)).upper)).sum := by
  have fold : ∀ indices : List (Grid.Index (2 ^ depth)),
      Purelib.Integration.upperIntegral (boxIntegrationCells ((indices.map (Cell.build quarter)).map reading.boxCell)) =
        (indices.map (fun index => Grid.area (2 ^ depth) *
          (reading.boxCell (Cell.build quarter index)).upper)).sum := by
    intro indices
    induction indices with
    | nil => rfl
    | cons index tail ih =>
        change Box.Content.boxContent (reading.boxCell (Cell.build quarter index)).box *
            (reading.boxCell (Cell.build quarter index)).upper +
          Purelib.Integration.upperIntegral
            (boxIntegrationCells ((tail.map (Cell.build quarter)).map reading.boxCell)) = _
        rw [reading.boxCell_box, reading.squareBox_content, ih]
        rfl
  change Purelib.Integration.upperIntegral (boxIntegrationCells (reading.cells.map reading.boxCell)) = _
  rw [reading.cells_eq, reading.grid.cells_eq]
  exact fold _

/-- The lower endpoint of one original enclosure is below the other's upper endpoint.

The original square sums are regrouped over the same ordered common children.
Each child's nonnegative content pays the two source-valid parent ranges.
-/
theorem Reading.boxBound_lower_le_upper {quarter : Quadrant} {leftDepth rightDepth : Nat}
    (left : Reading quarter leftDepth) (right : Reading quarter rightDepth) :
    left.boxBound.lower ≤ right.boxBound.upper := by
  let tagged : Tagged quarter rightDepth := ⟨right, corner, corner_contains right.grid.positive⟩
  let lower (entry : Entry (Grid.productPartition (2 ^ leftDepth))
      (Grid.productPartition (2 ^ rightDepth))) : Rational :=
    Box.Content.boxContent entry.box *
      (left.boxCell (Cell.build quarter (Grid.leftIndex left.grid.positive entry))).lower
  let upper (entry : Entry (Grid.productPartition (2 ^ leftDepth))
      (Grid.productPartition (2 ^ rightDepth))) : Rational :=
    Box.Content.boxContent entry.box *
      (right.boxCell (Cell.build quarter (Grid.rightIndex right.grid.positive entry))).upper
  have compare : ∀ children : List (Entry (Grid.productPartition (2 ^ leftDepth))
      (Grid.productPartition (2 ^ rightDepth))), (children.map lower).sum ≤ (children.map upper).sum := by
    intro children
    induction children with
    | nil => exact le_rfl
    | cons head tail ih =>
        change lower head + (tail.map lower).sum ≤ upper head + (tail.map upper).sum
        exact Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (left.commonCell_ranges right head).1
            (Box.Content.boxContent_nonneg head.box)) ih
  have leftSplit := leftGridEntries_index_weighted (parentDepth := leftDepth) tagged
    (fun index => (left.boxCell (Cell.build quarter index)).lower)
  have rightSplit := rightGridEntries_index_weighted (parentDepth := leftDepth) tagged
    (fun index => (right.boxCell (Cell.build quarter index)).upper)
  change ((entries (Grid.productPartition (2 ^ leftDepth)) (Grid.productPartition (2 ^ rightDepth))).map lower).sum = _
    at leftSplit
  change ((entries (Grid.productPartition (2 ^ leftDepth)) (Grid.productPartition (2 ^ rightDepth))).map upper).sum = _
    at rightSplit
  rw [left.boxBound_lower_eq, right.boxBound_upper_eq, ← leftSplit, ← rightSplit]
  exact compare _

/-- Independently retained physical-grid enclosures of the same quadrant overlap.

Both inequalities use the original finite source cells and their common
Cartesian children, without identifying either reading or assuming an integral.
-/
theorem Reading.boxBounds_overlap {quarter : Quadrant} {leftDepth rightDepth : Nat}
    (left : Reading quarter leftDepth) (right : Reading quarter rightDepth) :
    left.boxBound.lower ≤ right.boxBound.upper ∧ right.boxBound.lower ≤ left.boxBound.upper :=
  ⟨left.boxBound_lower_le_upper right, right.boxBound_lower_le_upper left⟩

/-- Finite weighted bounds preserve the original ordered contribution fold. -/
private theorem Reading.boxCells_fold_bounds {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (cells : List (Cell quarter (2 ^ depth))) :
    Purelib.Integration.lowerIntegral
        (boxIntegrationCells (cells.map reading.boxCell)) ≤
      cells.foldr (fun cell total => cell.contribution + total) 0 * Grid.area (2 ^ depth) ∧
    cells.foldr (fun cell total => cell.contribution + total) 0 * Grid.area (2 ^ depth) ≤
      Purelib.Integration.upperIntegral
        (boxIntegrationCells (cells.map reading.boxCell)) := by
  have area : (0 : Rational) ≤ Grid.area (2 ^ depth) := by
    have mesh : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
      (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct reading.grid.positive)).le
    exact Arithmetic.mul_nonneg_direct mesh mesh
  induction cells with
  | nil =>
      change (0 : Rational) ≤ 0 * Grid.area (2 ^ depth) ∧
        0 * Grid.area (2 ^ depth) ≤ 0
      have zero : (0 : Rational) * Grid.area (2 ^ depth) = 0 := by ring1
      rw [zero]
      exact ⟨le_rfl, le_rfl⟩
  | cons cell tail ih =>
      have box := reading.boxCell_box cell
      have content : Box.Content.boxContent (reading.boxCell cell).box = Grid.area (2 ^ depth) := by
        rw [box, reading.squareBox_content]
      have bounds := reading.boxCell_contribution cell
      have low := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.1 area
      have high := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2 area
      change Box.Content.boxContent (reading.boxCell cell).box * (reading.boxCell cell).lower +
          Purelib.Integration.lowerIntegral
            (boxIntegrationCells (tail.map reading.boxCell)) ≤ _ ∧
        _ ≤ Box.Content.boxContent (reading.boxCell cell).box * (reading.boxCell cell).upper +
          Purelib.Integration.upperIntegral
            (boxIntegrationCells (tail.map reading.boxCell))
      rw [content]
      constructor
      · have step := Arithmetic.add_le_add_direct low ih.1
        have identity : Grid.area (2 ^ depth) * cell.contribution +
            tail.foldr (fun candidate total => candidate.contribution + total) 0 * Grid.area (2 ^ depth) =
            (cell.contribution + tail.foldr (fun candidate total => candidate.contribution + total) 0) *
              Grid.area (2 ^ depth) := by ring1
        exact step.trans_eq identity
      · have step := Arithmetic.add_le_add_direct high ih.2
        have identity : (cell.contribution + tail.foldr (fun candidate total => candidate.contribution + total) 0) *
              Grid.area (2 ^ depth) = Grid.area (2 ^ depth) * cell.contribution +
            tail.foldr (fun candidate total => candidate.contribution + total) 0 * Grid.area (2 ^ depth) := by ring1
        exact identity.le.trans step

/-- The same original reading value lies in the enclosure of its original ordered cells. -/
theorem Reading.value_mem_boxBound {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.boxBound.Contains reading.value := by
  have bounds := reading.boxCells_fold_bounds reading.cells
  rw [← reading.value_eq] at bounds
  exact bounds

/-- A cell's oscillation is paid by its original circle payment and one mesh radius. -/
theorem Reading.boxCell_oscillation_le {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (cell : Cell quarter (2 ^ depth)) :
    (reading.boxCell cell).upper - (reading.boxCell cell).lower ≤
      reading.childPayment cell.index + reading.meshRadius := by
  let _ : Decidable (cell.index ∈ reading.grid.circleCells) :=
    Purelib.Data.List.Membership.decideEq cell.index reading.grid.circleCells
  by_cases circle : cell.index ∈ reading.grid.circleCells
  · unfold Reading.boxCell Reading.childPayment
    rw [dite_eq_left circle, ite_eq_left circle]
    have bound := Arithmetic.add_le_add_direct (show (4 : Rational) ≤ 4 from le_rfl) reading.meshRadius_nonneg
    have first : (4 : Rational) + 0 = 0 - (-4) := by ring1
    exact first.symm.le.trans bound
  · unfold Reading.boxCell Reading.childPayment
    rw [dite_eq_right circle, ite_eq_right circle]
    change cell.contribution + reading.meshRadius - (cell.contribution - reading.meshRadius) ≤
      2000 * (1 / ((2 ^ depth : Nat) : Rational)) + reading.meshRadius
    have equal : cell.contribution + reading.meshRadius - (cell.contribution - reading.meshRadius) =
        2000 * (1 / ((2 ^ depth : Nat) : Rational)) + reading.meshRadius := by
      unfold Reading.meshRadius
      ring1
    exact equal.le

/-- Sum the original indexed cells' oscillations using their retained payments. -/
private theorem Reading.boxCells_oscillation_le {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (indices : List (Grid.Index (2 ^ depth))) :
    Purelib.Integration.integralOscillation
        (boxIntegrationCells
          ((indices.map (Cell.build quarter)).map reading.boxCell)) ≤
      (coordinateSum (indices.map reading.childPayment) +
        (indices.length : Rational) * reading.meshRadius) * Grid.area (2 ^ depth) := by
  have mesh : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct reading.grid.positive)).le
  have area : (0 : Rational) ≤ Grid.area (2 ^ depth) := Arithmetic.mul_nonneg_direct mesh mesh
  induction indices with
  | nil =>
      change (0 : Rational) ≤ (0 + 0 * reading.meshRadius) * Grid.area (2 ^ depth)
      have zero : (0 + 0 * reading.meshRadius) * Grid.area (2 ^ depth) = 0 := by ring1
      rw [zero]
  | cons index tail ih =>
      let cell := Cell.build quarter index
      have content : Box.Content.boxContent (reading.boxCell cell).box = Grid.area (2 ^ depth) := by
        rw [reading.boxCell_box, reading.squareBox_content]
      have bound := reading.boxCell_oscillation_le cell
      have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct bound area
      change Box.Content.boxContent (reading.boxCell cell).box *
          ((reading.boxCell cell).upper - (reading.boxCell cell).lower) +
        Purelib.Integration.integralOscillation
          (boxIntegrationCells
            ((tail.map (Cell.build quarter)).map reading.boxCell)) ≤ _
      rw [content]
      have step := Arithmetic.add_le_add_direct weighted ih
      have castSucc (count : Nat) : ((count + 1 : Nat) : Rational) = (count : Rational) + 1 := by
        rw [Fraction.Cast.natCast_add_direct]
        rfl
      change _ ≤ (reading.childPayment index + coordinateSum (tail.map reading.childPayment) +
        ((tail.length + 1 : Nat) : Rational) * reading.meshRadius) * Grid.area (2 ^ depth)
      rw [castSucc]
      have equal : Grid.area (2 ^ depth) * (reading.childPayment index + reading.meshRadius) +
          (coordinateSum (tail.map reading.childPayment) + (tail.length : Rational) * reading.meshRadius) *
            Grid.area (2 ^ depth) =
          (reading.childPayment index + coordinateSum (tail.map reading.childPayment) +
            ((tail.length : Rational) + 1) * reading.meshRadius) * Grid.area (2 ^ depth) := by ring1
      exact step.trans_eq equal

/-- The actual enclosure width is paid by the original mesh and circle area. -/
theorem Reading.boxBound_width_area_le {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.boxBound.width ≤ 4000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * reading.grid.circleArea := by
  have bound := reading.boxCells_oscillation_le (Grid.squares (2 ^ depth))
  rw [Grid.squares_length] at bound
  have source : reading.cells = (Grid.squares (2 ^ depth)).map (Cell.build quarter) := by
    rw [reading.cells_eq, reading.grid.cells_eq]
  change (boxIntegralBound reading.boxCells).width ≤ _
  rw [boxIntegralBound_width]
  unfold Reading.boxCells
  rw [source]
  have payment := reading.childPayment_area_le
  have mass := grid_area_total reading.grid.positive
  have equal : (coordinateSum ((Grid.squares (2 ^ depth)).map reading.childPayment) +
      (((2 ^ depth * 2 ^ depth : Nat) : Rational) * reading.meshRadius)) * Grid.area (2 ^ depth) =
      coordinateSum ((Grid.squares (2 ^ depth)).map reading.childPayment) * Grid.area (2 ^ depth) +
        (((2 ^ depth * 2 ^ depth : Nat) : Rational) * Grid.area (2 ^ depth)) * reading.meshRadius := by ring1
  rw [equal, mass] at bound
  have total := Arithmetic.add_le_add_direct payment (show reading.meshRadius ≤ reading.meshRadius from le_rfl)
  have final : (2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * reading.grid.circleArea) +
      reading.meshRadius = 4000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * reading.grid.circleArea := by
    unfold Reading.meshRadius
    ring1
  have one : (1 : Rational) * reading.meshRadius = reading.meshRadius := by ring1
  rw [one] at bound
  exact bound.trans (total.trans_eq final)

/-- The original circle-area estimate gives a decreasing dyadic width bound. -/
theorem Reading.boxBound_width_le {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.boxBound.width ≤ 4016 / ((2 ^ depth : Nat) : Rational) := by
  have circle := Arithmetic.mul_le_mul_of_nonneg_left_direct reading.grid.circleArea_le
    (show (0 : Rational) ≤ 4 by decide)
  have sum := Arithmetic.add_le_add_direct
    (show 4000 * (1 / ((2 ^ depth : Nat) : Rational)) ≤
      4000 * (1 / ((2 ^ depth : Nat) : Rational)) from le_rfl) circle
  have equal : 4000 * (1 / ((2 ^ depth : Nat) : Rational)) +
      4 * (4 / ((2 ^ depth : Nat) : Rational)) = 4016 / ((2 ^ depth : Nat) : Rational) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact reading.boxBound_width_area_le.trans (sum.trans_eq equal)

/-- The dyadic width coefficient is strictly positive. -/
theorem enclosureCoefficient_pos : (0 : Rational) < 4016 := by
  rw [show (4016 : Rational) = Fraction.Cast.fromInt 4016 from Fraction.Cast.natCast_eq_fromInt 4016]
  decide

/-- A finite dyadic depth at or beyond a floor, chosen to pay half a positive width request. -/
@[expose] def enclosureDepth (request : Rational) (positive : 0 < request) (floor : Nat) : Nat :=
  let half := request / 2
  let threshold := Fraction.Cast.fromInt 4016 / half
  let coefficientPositive : 0 < Fraction.Cast.fromInt 4016 := by decide +kernel
  let thresholdPositive : 0 < threshold := Field.div_pos_direct coefficientPositive
    (Field.div_pos_direct positive (by decide))
  floor + (Dyadic.PowerCeiling.powerCeiling threshold thresholdPositive).exponent

/-- The selected depth retains the caller's chronological floor. -/
theorem enclosureDepth_floor (request : Rational) (positive : 0 < request) (floor : Nat) :
    floor ≤ enclosureDepth request positive floor := Nat.le_add_right _ _

/-- Every original reading at or beyond the selected depth has width strictly below the positive request. -/
theorem enclosureDepth_width_of_le {quarter : Quadrant} (request : Rational) (positive : 0 < request)
    (floor : Nat) {depth : Nat} (after : enclosureDepth request positive floor ≤ depth)
    (reading : Reading quarter depth) : reading.boxBound.width < request := by
  let half := request / 2
  have halfPositive : (0 : Rational) < half := Field.div_pos_direct positive (by decide)
  let threshold := Fraction.Cast.fromInt 4016 / half
  have coefficientPositive : 0 < Fraction.Cast.fromInt 4016 := by decide +kernel
  have thresholdPositive : (0 : Rational) < threshold := Field.div_pos_direct coefficientPositive halfPositive
  let ceiling := Dyadic.PowerCeiling.powerCeiling threshold thresholdPositive
  have depthOrder : ceiling.exponent ≤ depth := (Nat.le_add_left _ _).trans after
  have castPower : Dyadic.Basic.power ceiling.exponent = ((2 ^ ceiling.exponent : Nat) : Rational) := by
    change (2 : Rational) ^ ceiling.exponent = ((2 ^ ceiling.exponent : Nat) : Rational)
    exact (Purelib.Algebra.NatCast.pow 2 ceiling.exponent).symm
  have thresholdLe : threshold ≤ ((2 ^ ceiling.exponent : Nat) : Rational) := by
    have bound := ceiling.holds
    rw [castPower] at bound
    exact bound
  have powerOrder : ((2 ^ ceiling.exponent : Nat) : Rational) ≤ ((2 ^ depth : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.pow_le_pow_right (by decide) depthOrder)
  have depthPositive : (0 : Rational) < ((2 ^ depth : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_pos_direct (Nat.pow_pos (by decide))
  have pay (coefficient : Rational) (bounded : coefficient / half ≤ ((2 ^ depth : Nat) : Rational)) :
      coefficient / ((2 ^ depth : Nat) : Rational) ≤ half :=
    (Field.div_le_iff_pos depthPositive).mpr
      (((Field.div_le_iff_pos halfPositive).mp bounded).trans_eq (Fraction.Field.mul_comm _ _))
  have paid := pay (Fraction.Cast.fromInt 4016) (thresholdLe.trans powerOrder)
  have coefficient : (4016 : Rational) = Fraction.Cast.fromInt 4016 :=
    (Nat.cast_ofNat (R := Rational) (n := 4016)).symm.trans (Fraction.Cast.natCast_eq_fromInt 4016)
  have payment := congrArg (fun scale : Rational => scale / ((2 ^ depth : Nat) : Rational)) coefficient
  exact ((reading.boxBound_width_le.trans_eq payment).trans paid).trans_lt (Field.half_lt_self positive)

/-- Every original reading at the selected depth has width strictly below the positive request. -/
theorem enclosureDepth_width {quarter : Quadrant} (request : Rational) (positive : 0 < request) (floor : Nat)
    (reading : Reading quarter (enclosureDepth request positive floor)) : reading.boxBound.width < request :=
  enclosureDepth_width_of_le request positive floor (Nat.le_refl _) reading

set_option genInjectivity false in
/-- A finite source enclosure at a paid depth, retaining its original grid reading. -/
structure RequestedEnclosure (quarter : Quadrant) (request : Rational) (floor : Nat) where
  /-- The retained chronological grid depth. -/ depth : Nat
  /-- The exact original reading and all its caches. -/ reading : Reading quarter depth
  /-- Any supplied original reading is retained, even when another depth is needed. -/
  supplied : Option ((depth : Nat) × Reading quarter depth)
  /-- The retained depth meets the requested floor. -/ floor_le : floor ≤ depth
  /-- The actual box enclosure meets the positive width request. -/ width_lt : reading.boxBound.width < request

/-- The exact depth and reading retained by a requested enclosure. -/
@[expose] def RequestedEnclosure.saved {quarter : Quadrant} {request : Rational} {floor : Nat}
    (prepared : RequestedEnclosure quarter request floor) : (depth : Nat) × Reading quarter depth :=
  ⟨prepared.depth, prepared.reading⟩

/-- Build a new original reading at the finite depth selected for a width request. -/
@[expose] def freshRequestedEnclosure (quarter : Quadrant) (request : Rational) (positive : 0 < request)
    (floor : Nat) (supplied : Option ((depth : Nat) × Reading quarter depth)) :
    RequestedEnclosure quarter request floor :=
  let depth := enclosureDepth request positive floor
  let reading := Reading.build quarter depth
  ⟨depth, reading, supplied, enclosureDepth_floor request positive floor,
    enclosureDepth_width request positive floor reading⟩

/-- Construct a finite enclosure, reusing a supplied reading whenever it already pays the request and floor. -/
@[expose] def requestedEnclosure (quarter : Quadrant) (request : Rational) (positive : 0 < request)
    (floor : Nat) (supplied : Option ((depth : Nat) × Reading quarter depth)) :
    RequestedEnclosure quarter request floor :=
  match supplied with
  | none => freshRequestedEnclosure quarter request positive floor none
  | some ⟨depth, reading⟩ =>
      if valid : floor ≤ depth ∧ reading.boxBound.width < request then
        ⟨depth, reading, some ⟨depth, reading⟩, valid.1, valid.2⟩
      else freshRequestedEnclosure quarter request positive floor (some ⟨depth, reading⟩)

/-- The supplied reading is retained even if the request requires a different grid depth. -/
theorem requestedEnclosure_supplied (quarter : Quadrant) (request : Rational) (positive : 0 < request)
    (floor : Nat) (supplied : Option ((depth : Nat) × Reading quarter depth)) :
    (requestedEnclosure quarter request positive floor supplied).supplied = supplied := by
  cases supplied with
  | none => rfl
  | some original =>
      cases original with
      | mk depth reading =>
          unfold requestedEnclosure
          dsimp only
          split <;> rfl

/-- A supplied reading which already meets both conditions is retained exactly. -/
theorem requestedEnclosure_saved {quarter : Quadrant} {request : Rational} (positive : 0 < request)
    {floor depth : Nat} (reading : Reading quarter depth) (floorLe : floor ≤ depth)
    (width : reading.boxBound.width < request) :
    (requestedEnclosure quarter request positive floor (some ⟨depth, reading⟩)).saved = ⟨depth, reading⟩ := by
  unfold requestedEnclosure
  dsimp only
  rw [dite_eq_left ⟨floorLe, width⟩]
  rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
