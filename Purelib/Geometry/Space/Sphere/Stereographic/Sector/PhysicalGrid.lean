module

meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Grid.Refinement
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Density
public import Purelib.Data.List.Membership
public import Purelib.Data.Rat.Dyadic.PowerCeiling

import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.Map
import Purelib.Data.List.Filter
import Purelib.Data.Nat.Multiplication
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring
import Mathlib.Data.Nat.Cast.Defs

/-!
# Original physical sector grid readings

Each reading evaluates the original signed stereographic density at the rotated
lower corner of every original square. The closed sector test includes circle
and axis points. The independently computed reading does not identify a polygon
or curved-image area.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Nat.Multiplication (twoPow twoPow_eq)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational.Grid
open Purelib.Algebra
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

/-- The original positive-coordinate lower corner of an indexed square. -/
@[expose] def corner {n : Nat} (index : Grid.Index n) : Point Rational :=
  ⟨Grid.lower index.1, Grid.lower index.2⟩

/-- The original lower corner after the requested quarter rotation. -/
@[expose] def sample {n : Nat} (quarter : Quadrant) (index : Grid.Index n) : Point Rational :=
  Quadrant.rotate quarter (corner index)

set_option genInjectivity false in
/-- One independently evaluated square occurrence and its exact sector decision. -/
structure Cell (quarter : Quadrant) (n : Nat) where
  /-- The original grid index. -/
  index : Grid.Index n
  /-- The rotated rational lower corner. -/
  point : Point Rational
  /-- The point is the lower corner of the same original square. -/
  point_eq : point = sample quarter index
  /-- The original closed sector membership decision. -/
  included : Bool
  /-- The decision is made at the retained point. -/
  included_eq : included = decide (Contains quarter point)
  /-- The signed density evaluated at the retained point. -/
  signedDensity : Rational
  /-- The retained value is the negative original stereographic density. -/
  signedDensity_eq : signedDensity = -density.eval (Point.environment point)

constructive_injectivity Cell

/-- Evaluate one original square once, retaining its point, decision and signed density. -/
@[expose] def Cell.build {n : Nat} (quarter : Quadrant) (index : Grid.Index n) : Cell quarter n :=
  let point := sample quarter index
  let included := decide (Contains quarter point)
  let signedDensity := -density.eval (Point.environment point)
  ⟨index, point, rfl, included, rfl, signedDensity, rfl⟩

/-- The signed value selected by a cached original sector decision. -/
@[expose] def Cell.contribution {n : Nat} {quarter : Quadrant} (cell : Cell quarter n) : Rational :=
  if cell.included then cell.signedDensity else 0

set_option genInjectivity false in
/-- An original dyadic grid reading and its separate retained boundary payments.

The ordered sample list consumes the same original grid cache as the circle
and axis lists. The reading uses each cached decision and signed value once.
-/
structure Reading (quarter : Quadrant) (depth : Nat) where
  /-- Original grid and separately retained circle and axis lists. -/
  grid : Grid.BoundaryGrid (2 ^ depth)
  /-- Ordered samples of the original grid indices. -/
  cells : List (Cell quarter (2 ^ depth))
  /-- Each sample is computed from its corresponding retained original index. -/
  cells_eq : cells = grid.cells.map (Cell.build quarter)
  /-- The independent signed density sum with original square area. -/
  value : Rational
  /-- The reading consumes exactly the retained sample cache. -/
  value_eq : value = cells.foldr (fun cell total => cell.contribution + total) 0 * Grid.area (2 ^ depth)

constructive_injectivity Reading

/-- Build the original dyadic reading at the supplied chronological depth. -/
@[expose] def Reading.build (quarter : Quadrant) (depth : Nat) : Reading quarter depth := by
  let side := twoPow depth
  have side_eq : side = 2 ^ depth := twoPow_eq depth
  have positive : 0 < side := side_eq.symm ▸ Nat.pow_pos (by decide)
  let grid := Grid.BoundaryGrid.build side positive
  let cells := grid.cells.map (Cell.build quarter)
  let value := cells.foldr (fun cell total => cell.contribution + total) 0 * Grid.area side
  let atDepth (width : Nat) (same : width = 2 ^ depth)
      (original : Grid.BoundaryGrid width) (samples : List (Cell quarter width))
      (samples_eq : samples = original.cells.map (Cell.build quarter))
      (total : Rational)
      (total_eq : total = samples.foldr (fun cell sum => cell.contribution + sum) 0 * Grid.area width) :
      Reading quarter depth := by
    subst width
    exact ⟨original, samples, samples_eq, total, total_eq⟩
  exact atDepth side side_eq grid cells rfl value rfl

/-- Circle and axis cells retain separate explicit area payments at the same depth. -/
theorem Reading.boundary_payments {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    reading.grid.circleArea ≤ (4 : Rational) / ((2 ^ depth : Nat) : Rational) ∧
      reading.grid.axisArea ≤ (2 : Rational) / ((2 ^ depth : Nat) : Rational) :=
  ⟨reading.grid.circleArea_le, reading.grid.axisArea_le⟩

/-- The original lower corner belongs to its original closed grid square. -/
theorem corner_contains {n : Nat} (positive : 0 < n) (index : Grid.Index n) :
    Grid.Contains index (corner index) := by
  have mesh : (0 : Rational) ≤ 1 / (n : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct positive)).le
  have first : Grid.lower index.1 ≤ Grid.upper index.1 :=
    Arithmetic.le_of_sub_nonneg_direct ((Grid.width index.1).symm ▸ mesh)
  have second : Grid.lower index.2 ≤ Grid.upper index.2 :=
    Arithmetic.le_of_sub_nonneg_direct ((Grid.width index.2).symm ▸ mesh)
  exact ⟨le_rfl, first, le_rfl, second⟩

/-- A rotated sample belongs to the same original closed quadrant square. -/
theorem sample_contains {n : Nat} (positive : 0 < n) (quarter : Quadrant) (index : Grid.Index n) :
    Grid.QuadrantContains quarter index (sample quarter index) := by
  change Grid.Contains index (Quadrant.unrotate quarter (Quadrant.rotate quarter (corner index)))
  rewrite [Quadrant.unrotate_rotate]
  exact corner_contains positive index

/-- Inside an original quadrant square, sector membership is exactly disk membership. -/
theorem sector_iff_disk {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (index : Grid.Index n) (point : Point Rational) (inside : Grid.QuadrantContains quarter index point) :
    Contains quarter point ↔ InDisk point :=
  ⟨fun sector => sector.1, fun disk => Grid.sector_of_square positive quarter index point inside disk⟩

/-- Opposite sector decisions in one original square are paid by its retained circle candidate.

Both points belong to the same rotated closed square. Sector disagreement then
forces an actual disk/non-disk pair in that square.
-/
theorem circle_of_sector_disagreement {n : Nat} (grid : Grid.BoundaryGrid n) (quarter : Quadrant)
    (index : Grid.Index n) (first last : Point Rational)
    (firstSquare : Grid.QuadrantContains quarter index first)
    (lastSquare : Grid.QuadrantContains quarter index last)
    (firstSector : Contains quarter first) (lastOutside : ¬ Contains quarter last) :
    index ∈ grid.circleCells :=
  grid.quadrant_mixed_mem quarter index first last firstSquare lastSquare firstSector.1
    (fun disk => lastOutside ((sector_iff_disk grid.positive quarter index last lastSquare).mpr disk))

/-- Every retained signed density value has the original global magnitude payment. -/
theorem Cell.signedDensity_range {n : Nat} {quarter : Quadrant} (cell : Cell quarter n) :
    -4 ≤ cell.signedDensity ∧ cell.signedDensity ≤ 0 := by
  rewrite [cell.signedDensity_eq]
  exact negative_density_magnitude cell.point

/-- The sector-selected contribution retains the original signed density range. -/
theorem Cell.contribution_range {n : Nat} {quarter : Quadrant} (cell : Cell quarter n) :
    -4 ≤ cell.contribution ∧ cell.contribution ≤ 0 := by
  cases decision : cell.included with
  | false =>
      have value : cell.contribution = 0 := by
        unfold Cell.contribution
        rewrite [decision]
        rfl
      rewrite [value]
      exact ⟨by decide, le_rfl⟩
  | true =>
      have value : cell.contribution = cell.signedDensity := by
        unfold Cell.contribution
        rewrite [decision]
        rfl
      rewrite [value]
      exact cell.signedDensity_range

/-- Two selected square values differ by at most the original density magnitude.

This bound also covers a boundary square where the two sector decisions differ;
it uses each cell's retained decision and signed value.
-/
theorem Cell.contribution_difference {n m : Nat} {firstQuarter lastQuarter : Quadrant}
    (first : Cell firstQuarter n) (last : Cell lastQuarter m) :
    -4 ≤ first.contribution - last.contribution ∧ first.contribution - last.contribution ≤ 4 := by
  have lower := Arithmetic.sub_le_sub_direct first.contribution_range.1 last.contribution_range.2
  have upper := Arithmetic.sub_le_sub_direct first.contribution_range.2 last.contribution_range.1
  constructor
  · calc
      (-4 : Rational) = -4 - 0 := by ring1
      _ ≤ first.contribution - last.contribution := lower
  · calc
      first.contribution - last.contribution ≤ 0 - (-4) := upper
      _ = 4 := by ring1

/-- The signed density oscillation on an actual original quadrant square has a mesh payment.

Both supplied points lie in the same positive-coordinate closed square before
rotation. The estimate applies to their actual rotated density values.
-/
theorem signed_density_square {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (index : Grid.Index n) (first last : Canonical)
    (firstInside : Grid.Contains index (⟨first.re, first.im⟩ : Point Rational))
    (lastInside : Grid.Contains index (⟨last.re, last.im⟩ : Point Rational)) :
    (-density.eval (Point.environment (Quadrant.rotate quarter (⟨first.re, first.im⟩ : Point Rational))) -
      -density.eval (Point.environment (Quadrant.rotate quarter (⟨last.re, last.im⟩ : Point Rational)))) ^ 2 ≤
      1351680 * (2 * (1 / (n : Rational)) ^ 2) := by
  let box : Box := ⟨Grid.lower index.1, Grid.upper index.1, Grid.lower index.2, Grid.upper index.2,
    (corner_contains positive index).2.1, (corner_contains positive index).2.2.2⟩
  have xLower : -1 ≤ box.xLower :=
    (show (-1 : Rational) ≤ 0 from by decide).trans (Unit.node_bounds positive index.1.castSucc).1
  have xUpper : box.xUpper ≤ 1 := (Unit.node_bounds positive index.1.succ).2
  have yLower : -1 ≤ box.yLower :=
    (show (-1 : Rational) ≤ 0 from by decide).trans (Unit.node_bounds positive index.2.castSucc).1
  have yUpper : box.yUpper ≤ 1 := (Unit.node_bounds positive index.2.succ).2
  have widthX : box.widthX = 1 / (n : Rational) := Grid.width index.1
  have widthY : box.widthY = 1 / (n : Rational) := Grid.width index.2
  have firstBox : box.Contains first := firstInside
  have lastBox : box.Contains last := lastInside
  have variation := density_quadrant_grid quarter box n xLower xUpper yLower yUpper widthX widthY
    first last firstBox lastBox
  have same :
      (-density.eval (Point.environment (Quadrant.rotate quarter (⟨first.re, first.im⟩ : Point Rational))) -
        -density.eval (Point.environment (Quadrant.rotate quarter (⟨last.re, last.im⟩ : Point Rational)))) ^ 2 =
      (density.eval (Point.environment (Quadrant.rotate quarter (⟨first.re, first.im⟩ : Point Rational))) -
        density.eval (Point.environment (Quadrant.rotate quarter (⟨last.re, last.im⟩ : Point Rational)))) ^ 2 := by
    ring1
  rewrite [same]
  exact variation

/-- An included cached point belongs to its actual original closed sector. -/
theorem Cell.sector_of_included {n : Nat} {quarter : Quadrant} (cell : Cell quarter n)
    (included : cell.included = true) : Contains quarter cell.point := by
  apply of_decide_eq_true
  exact cell.included_eq.symm.trans included

/-- A child's original lower corner lies in its original parent square. -/
theorem child_corner_contains {n : Nat} (positive : 0 < n) (index : Grid.Index n)
    (horizontal vertical : Fin 2) :
    Grid.Contains index (corner (Grid.child index horizontal vertical)) :=
  Grid.child_contains index horizontal vertical _
    (corner_contains (Nat.mul_pos (by decide) positive) _)

/-- A child's rotated original sample lies in its original parent quadrant square. -/
theorem child_sample_contains {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (index : Grid.Index n) (horizontal vertical : Fin 2) :
    Grid.QuadrantContains quarter index (sample quarter (Grid.child index horizontal vertical)) := by
  change Grid.Contains index (Quadrant.unrotate quarter
    (Quadrant.rotate quarter (corner (Grid.child index horizontal vertical))))
  rewrite [Quadrant.unrotate_rotate]
  exact child_corner_contains positive index horizontal vertical

/-- The original parent and child samples satisfy the signed density mesh estimate.

The child is the actual indexed dyadic child and both samples belong to the
same closed original parent square before rotation.
-/
theorem child_signed_density_square {n : Nat} (positive : 0 < n) (quarter : Quadrant)
    (index : Grid.Index n) (horizontal vertical : Fin 2) :
    ((Cell.build quarter index).signedDensity -
      (Cell.build quarter (Grid.child index horizontal vertical)).signedDensity) ^ 2 ≤
      1351680 * (2 * (1 / (n : Rational)) ^ 2) := by
  let first : Canonical := ⟨(corner index).x, (corner index).y⟩
  let last : Canonical := ⟨(corner (Grid.child index horizontal vertical)).x,
    (corner (Grid.child index horizontal vertical)).y⟩
  exact signed_density_square positive quarter index first last
    (corner_contains positive index) (child_corner_contains positive index horizontal vertical)

/-- An excluded cell's retained sample lies outside its original closed sector. -/
private theorem Cell.sample_outside {n : Nat} {quarter : Quadrant} (cell : Cell quarter n)
    (excluded : cell.included = false) : ¬ Contains quarter (sample quarter cell.index) := by
  intro sector
  have atPoint : Contains quarter cell.point := cell.point_eq.symm ▸ sector
  have decision : decide (Contains quarter cell.point) = true := decide_eq_true atPoint
  cases excluded.symm.trans (cell.included_eq.trans decision)

/-- Opposite parent and child decisions charge the retained parent circle list. -/
theorem child_disagreement_circle {n : Nat} (grid : Grid.BoundaryGrid n) (quarter : Quadrant)
    (index : Grid.Index n) (horizontal vertical : Fin 2)
    (parentInside : (Cell.build quarter index).included = true)
    (childOutside : (Cell.build quarter (Grid.child index horizontal vertical)).included = false) :
    index ∈ grid.circleCells := by
  let child := Grid.child index horizontal vertical
  have first : Contains quarter (sample quarter index) := (Cell.build quarter index).sector_of_included parentInside
  have last : ¬ Contains quarter (sample quarter child) :=
    (Cell.build quarter child).sample_outside childOutside
  exact circle_of_sector_disagreement grid quarter index (sample quarter index) (sample quarter child)
    (sample_contains grid.positive quarter index)
    (child_sample_contains grid.positive quarter index horizontal vertical) first last

/-- The reverse parent and child sector disagreement is also a retained circle candidate. -/
theorem child_disagreement_circle_reverse {n : Nat} (grid : Grid.BoundaryGrid n) (quarter : Quadrant)
    (index : Grid.Index n) (horizontal vertical : Fin 2)
    (parentOutside : (Cell.build quarter index).included = false)
    (childInside : (Cell.build quarter (Grid.child index horizontal vertical)).included = true) :
    index ∈ grid.circleCells := by
  let child := Grid.child index horizontal vertical
  have first : Contains quarter (sample quarter child) := (Cell.build quarter child).sector_of_included childInside
  have last : ¬ Contains quarter (sample quarter index) :=
    (Cell.build quarter index).sample_outside parentOutside
  exact circle_of_sector_disagreement grid quarter index (sample quarter child) (sample quarter index)
    (child_sample_contains grid.positive quarter index horizontal vertical)
    (sample_contains grid.positive quarter index) first last

/-- The retained reading is the ordered sum of its original indexed contributions.

The equality uses the reading's own sample and index caches and its original
square area; it does not identify the value with any other geometric reading.
-/
theorem Reading.value_eq_indexed_sum {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) :
    reading.value = coordinateSum ((Grid.squares (2 ^ depth)).map
      (fun index => (Cell.build quarter index).contribution)) * Grid.area (2 ^ depth) := by
  have fold (cells : List (Cell quarter (2 ^ depth))) :
      cells.foldr (fun cell total => cell.contribution + total) 0 =
        coordinateSum (cells.map Cell.contribution) := by
    induction cells with
    | nil => rfl
    | cons cell cells ih =>
        change cell.contribution + _ = cell.contribution + _
        exact congrArg (cell.contribution + ·) ih
  rewrite [reading.value_eq, fold, reading.cells_eq, reading.grid.cells_eq,
    Purelib.Data.List.Map.map_map]
  rfl

/-- Regard an original dyadic child index at the next chronological depth. -/
@[expose] def nextIndex (depth : Nat) (index : Grid.Index (2 * 2 ^ depth)) :
    Grid.Index (2 ^ (depth + 1)) :=
  let same := (Nat.mul_comm 2 (2 ^ depth)).trans (Nat.pow_succ 2 depth).symm
  (Fin.cast same index.1, Fin.cast same index.2)

/-- Regroup the actual next reading by the four children of each original square.

The fine reading retains its own ordered grid and samples; only its sum is
reindexed, through the original child positions and the dyadic size equality.
-/
theorem Reading.value_eq_children {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter (depth + 1)) :
    reading.value = coordinateSum ((Grid.squares (2 ^ depth)).map (fun index =>
      sumFin (fun horizontal : Fin 2 => sumFin (fun vertical : Fin 2 =>
        (Cell.build quarter (nextIndex depth (Grid.child index horizontal vertical))).contribution)))) *
      Grid.area (2 ^ (depth + 1)) := by
  let same := (Nat.mul_comm 2 (2 ^ depth)).trans (Nat.pow_succ 2 depth).symm
  have cast_sum {n m : Nat} (equal : n = m) (read : Grid.Index m → Rational) :
      coordinateSum ((Grid.squares n).map (fun index =>
        read (Fin.cast equal index.1, Fin.cast equal index.2))) =
      coordinateSum ((Grid.squares m).map read) := by
    cases equal
    rfl
  have casted := cast_sum same (fun index => (Cell.build quarter index).contribution)
  change coordinateSum ((Grid.squares (2 * 2 ^ depth)).map (fun index =>
    (Cell.build quarter (nextIndex depth index)).contribution)) = _ at casted
  have grouped := Grid.squares_sum_grouped (fun index : Grid.Index (2 * 2 ^ depth) =>
    (Cell.build quarter (nextIndex depth index)).contribution)
  rewrite [reading.value_eq_indexed_sum, ← casted, grouped]
  rfl

/-- Away from the retained circle candidates, child and parent selected values have mesh oscillation.

Decision disagreement would put the original parent in the circle cache. If
both decisions are true, the actual signed densities use the closed-square
estimate; if both are false, both contributions vanish.
-/
theorem child_contribution_square_of_not_circle {n : Nat} (grid : Grid.BoundaryGrid n)
    (quarter : Quadrant) (index : Grid.Index n) (horizontal vertical : Fin 2)
    (outside : index ∉ grid.circleCells) :
    ((Cell.build quarter index).contribution -
      (Cell.build quarter (Grid.child index horizontal vertical)).contribution) ^ 2 ≤
      1351680 * (2 * (1 / (n : Rational)) ^ 2) := by
  cases parentDecision : (Cell.build quarter index).included with
  | false =>
      cases childDecision : (Cell.build quarter (Grid.child index horizontal vertical)).included with
      | false =>
          unfold Cell.contribution
          rewrite [parentDecision, childDecision]
          have mesh : (0 : Rational) ≤ (1 / (n : Rational)) ^ 2 := Arithmetic.sq_nonneg_direct _
          have coefficient : (0 : Rational) ≤ 1351680 := by
            rewrite [← densitySlope_value]
            exact densitySlope_nonnegative
          have bound := Arithmetic.mul_nonneg_direct coefficient
            (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide) mesh)
          have zero : ((0 : Rational) - 0) ^ 2 = 0 := by ring1
          change ((0 : Rational) - 0) ^ 2 ≤ _
          rewrite [zero]
          exact bound
      | true => exact False.elim (outside (child_disagreement_circle_reverse grid quarter index
          horizontal vertical parentDecision childDecision))
  | true =>
      cases childDecision : (Cell.build quarter (Grid.child index horizontal vertical)).included with
      | false => exact False.elim (outside (child_disagreement_circle grid quarter index
          horizontal vertical parentDecision childDecision))
      | true =>
          unfold Cell.contribution
          rewrite [parentDecision, childDecision]
          exact child_signed_density_square grid.positive quarter index horizontal vertical

/-- Away from the circle cache, the actual parent-child contribution difference has a linear mesh bound. -/
theorem child_contribution_bound_of_not_circle {n : Nat} (grid : Grid.BoundaryGrid n)
    (quarter : Quadrant) (index : Grid.Index n) (horizontal vertical : Fin 2)
    (outside : index ∉ grid.circleCells) :
    -(2000 * (1 / (n : Rational))) ≤
        (Cell.build quarter index).contribution -
          (Cell.build quarter (Grid.child index horizontal vertical)).contribution ∧
      (Cell.build quarter index).contribution -
          (Cell.build quarter (Grid.child index horizontal vertical)).contribution ≤
        2000 * (1 / (n : Rational)) := by
  have mesh : (0 : Rational) ≤ 1 / (n : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct grid.positive)).le
  have coefficient : (0 : Rational) ≤ 2000 := by
    rewrite [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from
      Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have constants : (1351680 : Rational) * 2 ≤ 2000 ^ 2 := by
    rewrite [show (1351680 : Rational) = Fraction.Cast.fromInt 1351680 from
      Fraction.Cast.natCast_eq_fromInt 1351680,
      show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have squares := Arithmetic.mul_le_mul_of_nonneg_right_direct constants
    (Arithmetic.sq_nonneg_direct (1 / (n : Rational)))
  have lower : (1351680 : Rational) * (2 * (1 / (n : Rational)) ^ 2) =
      (1351680 * 2) * (1 / (n : Rational)) ^ 2 := by ring1
  have upper : (2000 : Rational) ^ 2 * (1 / (n : Rational)) ^ 2 =
      (2000 * (1 / (n : Rational))) ^ 2 := by ring1
  have paid := (child_contribution_square_of_not_circle grid quarter index horizontal vertical outside).trans
    (lower.le.trans (squares.trans_eq upper))
  have radius := Arithmetic.mul_nonneg_direct coefficient mesh
  exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct radius paid, Arithmetic.le_of_sq_le_sq_direct radius paid⟩

/-- Transporting an index along an equality of grid sizes preserves its original contribution. -/
theorem Cell.contribution_cast {n m : Nat} (same : n = m) (quarter : Quadrant) (index : Grid.Index n) :
    (Cell.build quarter (Fin.cast same index.1, Fin.cast same index.2)).contribution =
      (Cell.build quarter index).contribution := by
  cases same
  rfl

/-- A next-depth child reads the same original contribution as its untransported child index. -/
theorem nextIndex_contribution (depth : Nat) (quarter : Quadrant) (index : Grid.Index (2 * 2 ^ depth)) :
    (Cell.build quarter (nextIndex depth index)).contribution = (Cell.build quarter index).contribution :=
  Cell.contribution_cast _ quarter index

/-- The next-depth reading's actual child contribution has the parent mesh bound off the circle cache. -/
theorem Reading.child_contribution_bound {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (index : Grid.Index (2 ^ depth)) (horizontal vertical : Fin 2)
    (outside : index ∉ reading.grid.circleCells) :
    -(2000 * (1 / ((2 ^ depth : Nat) : Rational))) ≤
        (Cell.build quarter index).contribution -
          (Cell.build quarter (nextIndex depth (Grid.child index horizontal vertical))).contribution ∧
      (Cell.build quarter index).contribution -
          (Cell.build quarter (nextIndex depth (Grid.child index horizontal vertical))).contribution ≤
        2000 * (1 / ((2 ^ depth : Nat) : Rational)) := by
  rewrite [nextIndex_contribution]
  exact child_contribution_bound_of_not_circle reading.grid quarter index horizontal vertical outside

/-- Four next-depth original squares have the area of one original parent square. -/
theorem area_next (depth : Nat) : Grid.area (2 ^ depth) = 4 * Grid.area (2 ^ (depth + 1)) := by
  have casted : ((2 ^ (depth + 1) : Nat) : Rational) =
      (2 : Rational) * ((2 ^ depth : Nat) : Rational) := by
    rewrite [Nat.pow_succ, Nat.mul_comm, Fraction.Cast.natCast_mul_direct]
    rfl
  have half : (4 : Rational) * (2 : Rational)⁻¹ * (2 : Rational)⁻¹ = 1 := by decide
  unfold Grid.area
  rewrite [casted]
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  symm
  calc
    _ = (4 * (2 : Rational)⁻¹ * (2 : Rational)⁻¹) *
        (((2 ^ depth : Nat) : Rational)⁻¹ * ((2 ^ depth : Nat) : Rational)⁻¹) := by ring1
    _ = _ := by rewrite [half]; ring1

/-- The difference of adjacent retained readings is the weighted sum of their actual child differences.

Each parent occurs once in the original ordered grid and each of its four
entries uses the next reading's original child index. No geometric coverage
or relation to another area reading is used.
-/
theorem Reading.adjacent_difference {quarter : Quadrant} {depth : Nat}
    (first : Reading quarter depth) (last : Reading quarter (depth + 1)) :
    first.value - last.value =
      coordinateSum ((Grid.squares (2 ^ depth)).map (fun index =>
        sumFin (fun horizontal : Fin 2 => sumFin (fun vertical : Fin 2 =>
          (Cell.build quarter index).contribution -
            (Cell.build quarter (nextIndex depth (Grid.child index horizontal vertical))).contribution)))) *
        Grid.area (2 ^ (depth + 1)) := by
  let coarse := fun index : Grid.Index (2 ^ depth) => (Cell.build quarter index).contribution
  let fine := fun (index : Grid.Index (2 ^ depth)) (horizontal vertical : Fin 2) =>
    (Cell.build quarter (nextIndex depth (Grid.child index horizontal vertical))).contribution
  let group := fun index => sumFin (fun horizontal : Fin 2 => sumFin (fine index horizontal))
  let difference := fun index => sumFin (fun horizontal : Fin 2 =>
    sumFin (fun vertical : Fin 2 => coarse index - fine index horizontal vertical))
  have point (index : Grid.Index (2 ^ depth)) : difference index = 4 * coarse index - group index := by
    change sumFin (fun horizontal : Fin 2 => sumFin (fun vertical : Fin 2 =>
      coarse index - fine index horizontal vertical)) = _
    have inner (horizontal : Fin 2) :
        sumFin (fun vertical : Fin 2 => coarse index - fine index horizontal vertical) =
          2 * coarse index - sumFin (fine index horizontal) := by
      rewrite [FiniteSum.Fin.sumFin_sub,
        FiniteSum.Fin.Rational.sumFin_two_constant]
      rfl
    rewrite [FiniteSum.Fin.sumFin_congr inner,
      FiniteSum.Fin.sumFin_sub,
      FiniteSum.Fin.Rational.sumFin_two_constant]
    change 2 * (2 * coarse index) - group index = _
    ring1
  have fold (indices : List (Grid.Index (2 ^ depth))) :
      coordinateSum (indices.map difference) =
        4 * coordinateSum (indices.map coarse) - coordinateSum (indices.map group) := by
    induction indices with
    | nil => change (0 : Rational) = 4 * 0 - 0; ring1
    | cons index indices ih =>
        change difference index + coordinateSum (indices.map difference) =
          4 * (coarse index + coordinateSum (indices.map coarse)) -
            (group index + coordinateSum (indices.map group))
        rewrite [point, ih]
        ring1
  rewrite [first.value_eq_indexed_sum, last.value_eq_children, area_next depth]
  change coordinateSum ((Grid.squares (2 ^ depth)).map coarse) * (4 * Grid.area (2 ^ (depth + 1))) -
      coordinateSum ((Grid.squares (2 ^ depth)).map group) * Grid.area (2 ^ (depth + 1)) =
    coordinateSum ((Grid.squares (2 ^ depth)).map difference) * Grid.area (2 ^ (depth + 1))
  rewrite [fold]
  ring1

/-- The parent-square payment uses its retained circle cache or its interior mesh allowance. -/
@[expose] def Reading.childPayment {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (index : Grid.Index (2 ^ depth)) : Rational :=
  letI : Decidable (index ∈ reading.grid.circleCells) :=
    Purelib.Data.List.Membership.decideEq index reading.grid.circleCells
  if index ∈ reading.grid.circleCells then 4 else 2000 * (1 / ((2 ^ depth : Nat) : Rational))

/-- Each actual next-depth child difference is bounded by its retained parent-square payment. -/
theorem Reading.child_difference_paid {quarter : Quadrant} {depth : Nat}
    (reading : Reading quarter depth) (index : Grid.Index (2 ^ depth)) (horizontal vertical : Fin 2) :
    -reading.childPayment index ≤
        (Cell.build quarter index).contribution -
          (Cell.build quarter (nextIndex depth (Grid.child index horizontal vertical))).contribution ∧
      (Cell.build quarter index).contribution -
          (Cell.build quarter (nextIndex depth (Grid.child index horizontal vertical))).contribution ≤
        reading.childPayment index := by
  let _ : Decidable (index ∈ reading.grid.circleCells) :=
    Purelib.Data.List.Membership.decideEq index reading.grid.circleCells
  by_cases circle : index ∈ reading.grid.circleCells
  · unfold Reading.childPayment
    rewrite [ite_eq_left circle]
    exact (Cell.build quarter index).contribution_difference
      (Cell.build quarter (nextIndex depth (Grid.child index horizontal vertical)))
  · unfold Reading.childPayment
    rewrite [ite_eq_right circle]
    exact reading.child_contribution_bound index horizontal vertical circle

/-- The difference of adjacent original readings is bounded by their actual summed child payments.

The sum runs over the original parent grid. Circle parents pay the global
signed-density range; all other parents pay the density oscillation at that
mesh. The area factor is the exact original next-depth square area.
-/
theorem Reading.adjacent_paid {quarter : Quadrant} {depth : Nat}
    (first : Reading quarter depth) (last : Reading quarter (depth + 1)) :
    -(coordinateSum ((Grid.squares (2 ^ depth)).map (fun index => 4 * first.childPayment index)) *
        Grid.area (2 ^ (depth + 1))) ≤ first.value - last.value ∧
      first.value - last.value ≤
        coordinateSum ((Grid.squares (2 ^ depth)).map (fun index => 4 * first.childPayment index)) *
          Grid.area (2 ^ (depth + 1)) := by
  let delta := fun (index : Grid.Index (2 ^ depth)) (horizontal vertical : Fin 2) =>
    (Cell.build quarter index).contribution -
      (Cell.build quarter (nextIndex depth (Grid.child index horizontal vertical))).contribution
  let group := fun index => sumFin (fun horizontal : Fin 2 => sumFin (delta index horizontal))
  let payment := fun index => 4 * first.childPayment index
  have point (index : Grid.Index (2 ^ depth)) : -payment index ≤ group index ∧ group index ≤ payment index := by
    have up (horizontal : Fin 2) :
        sumFin (delta index horizontal) ≤ 2 * first.childPayment index := by
      have bound := FiniteSum.Rational.Order.IndexedBudget.sumFin_le
        (fun vertical : Fin 2 => (first.child_difference_paid index horizontal vertical).2)
      rewrite [FiniteSum.Fin.Rational.sumFin_two_constant] at bound
      exact bound
    have down (horizontal : Fin 2) :
        2 * -first.childPayment index ≤ sumFin (delta index horizontal) := by
      have bound := FiniteSum.Rational.Order.IndexedBudget.sumFin_le
        (fun vertical : Fin 2 => (first.child_difference_paid index horizontal vertical).1)
      rewrite [FiniteSum.Fin.Rational.sumFin_two_constant] at bound
      exact bound
    have upTotal := FiniteSum.Rational.Order.IndexedBudget.sumFin_le up
    have downTotal := FiniteSum.Rational.Order.IndexedBudget.sumFin_le down
    rewrite [FiniteSum.Fin.Rational.sumFin_two_constant] at upTotal downTotal
    constructor
    · have equal : -(4 * first.childPayment index) = 2 * (2 * -first.childPayment index) := by ring1
      exact equal.trans_le downTotal
    · have equal : 2 * (2 * first.childPayment index) = 4 * first.childPayment index := by ring1
      exact upTotal.trans_eq equal
  have bounds (indices : List (Grid.Index (2 ^ depth))) :
      -coordinateSum (indices.map payment) ≤ coordinateSum (indices.map group) ∧
        coordinateSum (indices.map group) ≤ coordinateSum (indices.map payment) := by
    induction indices with
    | nil =>
        change -(0 : Rational) ≤ 0 ∧ 0 ≤ 0
        have zero : -(0 : Rational) = 0 := by ring1
        rewrite [zero]
        exact ⟨le_rfl, le_rfl⟩
    | cons index indices ih =>
        change -(payment index + coordinateSum (indices.map payment)) ≤
            group index + coordinateSum (indices.map group) ∧
          group index + coordinateSum (indices.map group) ≤ payment index + coordinateSum (indices.map payment)
        constructor
        · have equal : -(payment index + coordinateSum (indices.map payment)) =
              -payment index + -coordinateSum (indices.map payment) := by ring1
          exact equal.trans_le (Arithmetic.add_le_add_direct (point index).1 ih.1)
        · exact Arithmetic.add_le_add_direct (point index).2 ih.2
  have mesh : (0 : Rational) ≤ 1 / ((2 ^ (depth + 1) : Nat) : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct (Nat.pow_pos (by decide)))).le
  have area : (0 : Rational) ≤ Grid.area (2 ^ (depth + 1)) := Arithmetic.mul_nonneg_direct mesh mesh
  have bound := bounds (Grid.squares (2 ^ depth))
  have lower := Arithmetic.mul_le_mul_of_nonneg_right_direct bound.1 area
  have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct bound.2 area
  have negative : -coordinateSum ((Grid.squares (2 ^ depth)).map payment) * Grid.area (2 ^ (depth + 1)) =
      -(coordinateSum ((Grid.squares (2 ^ depth)).map payment) * Grid.area (2 ^ (depth + 1))) := by ring1
  rewrite [first.adjacent_difference last, ← negative]
  exact ⟨lower, upper⟩

/-- An occurrence sum pays the mesh on all entries and four on each selected entry. -/
private theorem selected_sum_le {α : Type} (items : List α) (selected : α → Bool)
    (mesh : Rational) (nonnegative : 0 ≤ mesh) :
    coordinateSum (items.map (fun item => if selected item then 4 else mesh)) ≤
      (items.length : Rational) * mesh + ((items.filter selected).length : Rational) * 4 := by
  have castSucc (count : Nat) : ((count + 1 : Nat) : Rational) = (count : Rational) + 1 := by
    rewrite [Fraction.Cast.natCast_add_direct]
    rfl
  induction items with
  | nil =>
      change (0 : Rational) ≤ 0 * mesh + 0 * 4
      have zero : (0 : Rational) * mesh + 0 * 4 = 0 := by ring1
      rewrite [zero]
      exact le_rfl
  | cons item items ih =>
      cases decision : selected item with
      | false =>
          change (if selected item then 4 else mesh) +
            coordinateSum (items.map (fun item => if selected item then 4 else mesh)) ≤ _
          rewrite [decision, Purelib.Data.List.Filter.filter_cons, decision]
          change mesh + coordinateSum (items.map (fun item => if selected item then 4 else mesh)) ≤
            ((items.length + 1 : Nat) : Rational) * mesh + ((items.filter selected).length : Rational) * 4
          rewrite [castSucc]
          have step := Arithmetic.add_le_add_direct (show mesh ≤ mesh from le_rfl) ih
          have equal : mesh + ((items.length : Rational) * mesh + ((items.filter selected).length : Rational) * 4) =
              ((items.length : Rational) + 1) * mesh + ((items.filter selected).length : Rational) * 4 := by ring1
          exact step.trans_eq equal
      | true =>
          change (if selected item then 4 else mesh) +
            coordinateSum (items.map (fun item => if selected item then 4 else mesh)) ≤ _
          rewrite [decision, Purelib.Data.List.Filter.filter_cons, decision]
          change 4 + coordinateSum (items.map (fun item => if selected item then 4 else mesh)) ≤
            ((items.length + 1 : Nat) : Rational) * mesh +
              (((items.filter selected).length + 1 : Nat) : Rational) * 4
          rewrite [castSucc, castSucc]
          have head : (4 : Rational) ≤ mesh + 4 := by
            have first := Arithmetic.add_le_add_direct nonnegative (show (4 : Rational) ≤ 4 from le_rfl)
            have zero : (0 : Rational) + 4 = 4 := by ring1
            exact zero.symm.trans_le first
          have step := Arithmetic.add_le_add_direct head ih
          have equal : mesh + 4 + ((items.length : Rational) * mesh +
              ((items.filter selected).length : Rational) * 4) =
              ((items.length : Rational) + 1) * mesh +
                (((items.filter selected).length : Rational) + 1) * 4 := by ring1
          exact step.trans_eq equal

/-- The cached parent payments are bounded by the original grid count and retained circle count. -/
theorem Reading.childPayment_sum_le {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    coordinateSum ((Grid.squares (2 ^ depth)).map reading.childPayment) ≤
      (((2 ^ depth * 2 ^ depth : Nat) : Rational) * (2000 * (1 / ((2 ^ depth : Nat) : Rational)))) +
        (reading.grid.circleCells.length : Rational) * 4 := by
  let coefficient := Fraction.Cast.fromInt 2000
  let mesh : Rational := coefficient * (1 / ((2 ^ depth : Nat) : Rational))
  have meshOriginal : 2000 * (1 / ((2 ^ depth : Nat) : Rational)) = mesh :=
    congrArg (fun value : Rational => value * (1 / ((2 ^ depth : Nat) : Rational)))
      ((Nat.cast_ofNat (R := Rational) (n := 2000)).symm.trans (Fraction.Cast.natCast_eq_fromInt 2000))
  let selected := fun index : Grid.Index (2 ^ depth) => decide (Grid.Crossing index)
  have meshNonnegative : 0 ≤ mesh := by
    have coefficientNonnegative : 0 ≤ Fraction.Cast.fromInt 2000 := by decide +kernel
    exact Arithmetic.mul_nonneg_direct coefficientNonnegative
      (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct reading.grid.positive)).le
  have circle : reading.grid.circleCells = Grid.crossings (2 ^ depth) := by
    rewrite [reading.grid.circleCells_eq, reading.grid.cells_eq]
    rfl
  have selectedPayment (index : Grid.Index (2 ^ depth)) :
      reading.childPayment index = if selected index then 4 else mesh := by
    have member : index ∈ reading.grid.circleCells ↔ Grid.Crossing index := by
      rewrite [circle]
      exact Grid.mem_crossings index
    by_cases crossed : Grid.Crossing index
    · unfold Reading.childPayment
      rewrite [ite_eq_left (member.mpr crossed)]
      change (4 : Rational) = if decide (Grid.Crossing index) then 4 else mesh
      rewrite [decide_eq_true crossed]
      rfl
    · unfold Reading.childPayment
      rewrite [ite_eq_right (fun inside => crossed (member.mp inside)), meshOriginal]
      change mesh = if decide (Grid.Crossing index) then 4 else mesh
      rewrite [decide_eq_false crossed]
      rfl
  have mapped : (Grid.squares (2 ^ depth)).map reading.childPayment =
      (Grid.squares (2 ^ depth)).map (fun index => if selected index then 4 else mesh) :=
    Purelib.Data.List.Map.map_congr_left (fun index _ => selectedPayment index)
  have bound := selected_sum_le (Grid.squares (2 ^ depth)) selected mesh meshNonnegative
  rewrite [Grid.squares_length] at bound
  change coordinateSum ((Grid.squares (2 ^ depth)).map (fun index => if selected index then 4 else mesh)) ≤
    (((2 ^ depth * 2 ^ depth : Nat) : Rational) * mesh) + ((Grid.crossings (2 ^ depth)).length : Rational) * 4
      at bound
  rewrite [← mapped, ← circle] at bound
  rewrite [meshOriginal]
  exact bound

/-- The original complete square grid has unit total area. -/
theorem grid_area_total {n : Nat} (positive : 0 < n) :
    (((n * n : Nat) : Rational) * Grid.area n) = 1 := by
  have cancel := Fraction.Field.mul_inv_cancel (n : Rational)
    (Fraction.Cast.Order.natCast_pos_direct positive).ne'
  rewrite [Fraction.Cast.natCast_mul_direct]
  unfold Grid.area
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = ((n : Rational) * (n : Rational)⁻¹) * ((n : Rational) * (n : Rational)⁻¹) := by ring1
    _ = 1 := by rewrite [cancel]; ring1

/-- The original square-area weighted payments are controlled by mesh and retained circle area. -/
theorem Reading.childPayment_area_le {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    coordinateSum ((Grid.squares (2 ^ depth)).map reading.childPayment) * Grid.area (2 ^ depth) ≤
      2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * reading.grid.circleArea := by
  have mesh : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct reading.grid.positive)).le
  have area : (0 : Rational) ≤ Grid.area (2 ^ depth) := Arithmetic.mul_nonneg_direct mesh mesh
  have bound := Arithmetic.mul_le_mul_of_nonneg_right_direct reading.childPayment_sum_le area
  have mass := grid_area_total reading.grid.positive
  calc
    _ ≤ (((((2 ^ depth * 2 ^ depth : Nat) : Rational) *
      (2000 * (1 / ((2 ^ depth : Nat) : Rational)))) +
      (reading.grid.circleCells.length : Rational) * 4) * Grid.area (2 ^ depth)) := bound
    _ = (((2 ^ depth * 2 ^ depth : Nat) : Rational) * Grid.area (2 ^ depth)) *
        (2000 * (1 / ((2 ^ depth : Nat) : Rational))) +
          4 * ((reading.grid.circleCells.length : Rational) * Grid.area (2 ^ depth)) := by ring1
    _ = _ := by rewrite [mass, ← reading.grid.circleArea_eq]; ring1

/-- Adjacent independent readings differ by at most the explicit original mesh and circle payments. -/
theorem Reading.adjacent_area_bound {quarter : Quadrant} {depth : Nat}
    (first : Reading quarter depth) (last : Reading quarter (depth + 1)) :
    -(2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * first.grid.circleArea) ≤
        first.value - last.value ∧
      first.value - last.value ≤ 2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * first.grid.circleArea := by
  have scale (indices : List (Grid.Index (2 ^ depth))) :
      coordinateSum (indices.map (fun index => 4 * first.childPayment index)) =
        4 * coordinateSum (indices.map first.childPayment) := by
    induction indices with
    | nil => change (0 : Rational) = 4 * 0; ring1
    | cons index indices ih =>
        change 4 * first.childPayment index + coordinateSum
            (indices.map (fun index => 4 * first.childPayment index)) =
          4 * (first.childPayment index + coordinateSum (indices.map first.childPayment))
        rewrite [ih]
        ring1
  have radius : coordinateSum ((Grid.squares (2 ^ depth)).map (fun index => 4 * first.childPayment index)) *
      Grid.area (2 ^ (depth + 1)) =
    coordinateSum ((Grid.squares (2 ^ depth)).map first.childPayment) * Grid.area (2 ^ depth) := by
    rewrite [scale, area_next depth]
    ring1
  have bound := first.adjacent_paid last
  rewrite [radius] at bound
  have payment := first.childPayment_area_le
  exact ⟨(Arithmetic.neg_le_neg_direct payment).trans bound.1, bound.2.trans payment⟩

/-- Adjacent readings admit separate retained circle and axis area allowances.

The closed-square sector test already makes the axis allowance unnecessary for
the sharper circle estimate; it is retained here as a separate nonnegative
payment for clients that track both original boundary caches.
-/
theorem Reading.adjacent_boundary_bound {quarter : Quadrant} {depth : Nat}
    (first : Reading quarter depth) (last : Reading quarter (depth + 1)) :
    -(2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * first.grid.circleArea +
        4 * first.grid.axisArea) ≤ first.value - last.value ∧
      first.value - last.value ≤ 2000 * (1 / ((2 ^ depth : Nat) : Rational)) +
        4 * first.grid.circleArea + 4 * first.grid.axisArea := by
  have mesh : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct first.grid.positive)).le
  have area : (0 : Rational) ≤ Grid.area (2 ^ depth) := Arithmetic.mul_nonneg_direct mesh mesh
  have count : (0 : Rational) ≤ (first.grid.axisCells.length : Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have axis : (0 : Rational) ≤ first.grid.axisArea := by
    rewrite [first.grid.axisArea_eq]
    exact Arithmetic.mul_nonneg_direct count area
  have extra := Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 4 by decide) axis
  have widened := Arithmetic.add_le_add_direct
    (show 2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * first.grid.circleArea ≤
      2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * first.grid.circleArea from le_rfl) extra
  have zero : 2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * first.grid.circleArea + 0 =
      2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * first.grid.circleArea := by ring1
  rewrite [zero] at widened
  have bound := first.adjacent_area_bound last
  exact ⟨(Arithmetic.neg_le_neg_direct widened).trans bound.1, bound.2.trans widened⟩

/-- Adjacent original readings have an explicit decreasing reciprocal-mesh comparison. -/
theorem Reading.adjacent_bound {quarter : Quadrant} {depth : Nat}
    (first : Reading quarter depth) (last : Reading quarter (depth + 1)) :
    -(2016 / ((2 ^ depth : Nat) : Rational)) ≤ first.value - last.value ∧
      first.value - last.value ≤ 2016 / ((2 ^ depth : Nat) : Rational) := by
  have circle := Arithmetic.mul_le_mul_of_nonneg_left_direct first.grid.circleArea_le
    (show (0 : Rational) ≤ 4 by decide)
  have sum := Arithmetic.add_le_add_direct
    (show 2000 * (1 / ((2 ^ depth : Nat) : Rational)) ≤
      2000 * (1 / ((2 ^ depth : Nat) : Rational)) from le_rfl) circle
  have equal : 2000 * (1 / ((2 ^ depth : Nat) : Rational)) +
      4 * (4 / ((2 ^ depth : Nat) : Rational)) = 2016 / ((2 ^ depth : Nat) : Rational) := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have paid := sum.trans_eq equal
  have bound := first.adjacent_area_bound last
  exact ⟨(Arithmetic.neg_le_neg_direct paid).trans bound.1, bound.2.trans paid⟩

set_option genInjectivity false in
/-- Two independently evaluated original readings at a paid positive rational scale.

The chronological depth, both complete reading caches, exact reciprocal
payment and its comparison with the requested scale are retained. The bound
concerns the adjacent readings only.
-/
structure Observation (quarter : Quadrant) (request : Rational) where
  /-- Chronological depth of the earlier original grid. -/
  depth : Nat
  /-- The earlier independently evaluated original grid. -/
  first : Reading quarter depth
  /-- The independently evaluated next-depth original grid. -/
  last : Reading quarter (depth + 1)
  /-- Exact reciprocal-mesh payment for this observation. -/
  payment : Rational
  /-- The payment is computed from the same chronological depth. -/
  payment_eq : payment = 2016 / ((2 ^ depth : Nat) : Rational)
  /-- The computed payment meets the supplied requested scale. -/
  payment_le : payment ≤ request
  /-- The retained readings have the stated two-sided payment. -/
  difference_paid : -payment ≤ first.value - last.value ∧ first.value - last.value ≤ payment

constructive_injectivity Observation

/-- Build the independent original readings at a computed dyadic depth meeting a positive request.

A finite power-ceiling scan determines the depth. Both readings are built from
their own original grid indices and retain their separate boundary caches.
-/
@[expose] def Observation.build (quarter : Quadrant) (request : Rational) (positive : 0 < request) :
    Observation quarter request := by
  let coefficient := Fraction.Cast.fromInt 2016
  have coefficientPositive : 0 < Fraction.Cast.fromInt 2016 := by decide +kernel
  let threshold := coefficient / request
  have thresholdPositive : 0 < threshold := Field.div_pos_direct coefficientPositive positive
  let ceiling := Dyadic.PowerCeiling.powerCeiling threshold thresholdPositive
  let depth := ceiling.exponent
  have castPower : Dyadic.Basic.power depth = ((2 ^ depth : Nat) : Rational) := by
    change (2 : Rational) ^ depth = ((2 ^ depth : Nat) : Rational)
    exact (NatCast.pow 2 depth).symm
  have thresholdLe : threshold ≤ ((2 ^ depth : Nat) : Rational) := by
    have bound := ceiling.holds
    rewrite [castPower] at bound
    exact bound
  have depthPositive : (0 : Rational) < ((2 ^ depth : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_pos_direct (Nat.pow_pos (by decide))
  have crossed : coefficient ≤ ((2 ^ depth : Nat) : Rational) * request :=
    (Field.div_le_iff_pos positive).mp thresholdLe
  have paymentLe : coefficient / ((2 ^ depth : Nat) : Rational) ≤ request := by
    apply (Field.div_le_iff_pos depthPositive).mpr
    have equal : request * ((2 ^ depth : Nat) : Rational) = ((2 ^ depth : Nat) : Rational) * request := by ring1
    exact crossed.trans_eq equal.symm
  let first := Reading.build quarter depth
  let last := Reading.build quarter (depth + 1)
  let payment := coefficient / ((2 ^ depth : Nat) : Rational)
  have paymentOriginal : payment = 2016 / ((2 ^ depth : Nat) : Rational) :=
    congrArg (fun value : Rational => value / ((2 ^ depth : Nat) : Rational))
      ((Fraction.Cast.natCast_eq_fromInt 2016).symm.trans (Nat.cast_ofNat (R := Rational) (n := 2016)))
  have retained := first.adjacent_bound last
  exact ⟨depth, first, last, payment, paymentOriginal, paymentLe,
    Eq.mp (congrArg (fun scale : Rational => -scale ≤ first.value - last.value ∧
      first.value - last.value ≤ scale) paymentOriginal.symm) retained⟩

/-- The retained adjacent original readings meet the observation's requested scale. -/
theorem Observation.difference_within_request {quarter : Quadrant} {request : Rational}
    (observation : Observation quarter request) :
    -request ≤ observation.first.value - observation.last.value ∧
      observation.first.value - observation.last.value ≤ request :=
  ⟨(Arithmetic.neg_le_neg_direct observation.payment_le).trans observation.difference_paid.1,
    observation.difference_paid.2.trans observation.payment_le⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
