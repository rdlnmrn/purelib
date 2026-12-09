module

public import Purelib.Polynomial.Geometry.Grid.CellBoundary
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Tactic.Ring

/-!
# Dyadic subdivision of retained oriented edge values

The same horizontal and vertical value functions supply every actual
subedge. Shared child sides have opposite signs, so summing the computed
leaf perimeters leaves exactly the subdivided parent exterior.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.CellBoundary.EdgeValues

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Geometry.Grid

/-- Sum retained horizontal readings over the original interval's ordered dyadic subedges. -/
@[expose] def horizontalSubdivision (values : EdgeValues) : Nat →
    Fraction.Rational → Fraction.Rational → Fraction.Rational → Gaussian.Basic.Canonical
  | 0, lower, upper, height => values.horizontal lower upper height
  | depth + 1, lower, upper, height =>
      values.horizontalSubdivision depth lower (PreparedBoxPartitions.midpoint lower upper) height +
        values.horizontalSubdivision depth (PreparedBoxPartitions.midpoint lower upper) upper height

/-- Sum retained vertical readings over the original interval's ordered dyadic subedges. -/
@[expose] def verticalSubdivision (values : EdgeValues) : Nat →
    Fraction.Rational → Fraction.Rational → Fraction.Rational → Gaussian.Basic.Canonical
  | 0, horizontal, lower, upper => values.vertical horizontal lower upper
  | depth + 1, horizontal, lower, upper =>
      values.verticalSubdivision depth horizontal lower (PreparedBoxPartitions.midpoint lower upper) +
        values.verticalSubdivision depth horizontal (PreparedBoxPartitions.midpoint lower upper) upper

/-- Retain the same positive-direction edge values after a displayed finite dyadic subdivision. -/
@[expose] def refine (values : EdgeValues) (depth : Nat) : EdgeValues :=
  ⟨values.horizontalSubdivision depth, values.verticalSubdivision depth⟩

/-- Add the four retained oriented readings around the same original rectangle. -/
@[expose] def rectangle (values : EdgeValues) (box : Box) : Gaussian.Basic.Canonical :=
  values.horizontal box.xLower box.xUpper box.yLower + values.vertical box.xUpper box.yLower box.yUpper -
    values.horizontal box.xLower box.xUpper box.yUpper - values.vertical box.xLower box.yLower box.yUpper

/-- A retained original grid cell uses the same four rectangle readings with their original signs. -/
theorem cellBoundary_eq_rectangle {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (values : EdgeValues) (cell : ClearGrid.Cell polynomial ambient) :
    values.cellBoundary cell = values.rectangle cell.box := rfl

/-- Four actual child perimeters cancel their shared sides and retain the next subdivided parent exterior. -/
theorem rectangle_children (values : EdgeValues) (depth : Nat) (box : Box) :
    (values.refine depth).rectangle (PreparedBoxPartitions.child box false false) +
      (values.refine depth).rectangle (PreparedBoxPartitions.child box true false) +
      (values.refine depth).rectangle (PreparedBoxPartitions.child box false true) +
      (values.refine depth).rectangle (PreparedBoxPartitions.child box true true) =
        (values.refine (depth + 1)).rectangle box := by
  dsimp only [rectangle, refine, horizontalSubdivision, verticalSubdivision,
    PreparedBoxPartitions.child, PreparedBoxPartitions.halfLower, PreparedBoxPartitions.halfUpper]
  repeat rewrite [ite_eq_right (by decide : (false : Bool) ≠ true)]
  repeat rewrite [ite_eq_left (rfl : (true : Bool) = true)]
  ring0

/-- The complete computed leaf perimeters sum to the same original rectangle's subdivided exterior.

The equality holds for arbitrary retained edge values. Every internal
half-side appears with opposite signs on its two original child owners;
the same four-child recursion preserves all exterior subedge occurrences.
-/
theorem sum_rectangles_cells (values : EdgeValues) (depth : Nat) (box : Box) :
    CellBoundary.sumValues values.rectangle (PreparedBoxPartitions.cells depth box) =
      (values.refine depth).rectangle box := by
  induction depth generalizing box with
  | zero => exact Gaussian.Basic.add_zero _
  | succ depth ih =>
      rewrite [PreparedBoxPartitions.cells, CellBoundary.sumValues_append, CellBoundary.sumValues_append,
        CellBoundary.sumValues_append, ih, ih, ih, ih]
      exact values.rectangle_children depth box

/-- The ordered horizontal coordinate word sums the same retained dyadic side readings. -/
theorem sum_horizontal (value : PreparedBoxBoundary.Edge → Gaussian.Basic.Canonical) (depth : Nat)
    (lower upper height : Fraction.Rational) :
    CellBoundary.sumValues value (PreparedBoxBoundary.horizontalEdges depth lower upper height) =
      (⟨fun lower upper height => value (⟨lower, height⟩, ⟨upper, height⟩),
        fun horizontal lower upper =>
          value (⟨horizontal, lower⟩, ⟨horizontal, upper⟩)⟩ : EdgeValues).horizontalSubdivision
          depth lower upper height := by
  induction depth generalizing lower upper with
  | zero => exact Gaussian.Basic.add_zero _
  | succ depth ih =>
      rewrite [PreparedBoxBoundary.horizontalEdges, CellBoundary.sumValues_append, ih, ih]
      rfl

/-- The ordered vertical coordinate word sums the same retained dyadic side readings. -/
theorem sum_vertical (value : PreparedBoxBoundary.Edge → Gaussian.Basic.Canonical) (depth : Nat)
    (horizontal lower upper : Fraction.Rational) :
    CellBoundary.sumValues value (PreparedBoxBoundary.verticalEdges depth horizontal lower upper) =
      (⟨fun lower upper height => value (⟨lower, height⟩, ⟨upper, height⟩),
        fun horizontal lower upper =>
          value (⟨horizontal, lower⟩, ⟨horizontal, upper⟩)⟩ : EdgeValues).verticalSubdivision
          depth horizontal lower upper := by
  induction depth generalizing lower upper with
  | zero => exact Gaussian.Basic.add_zero _
  | succ depth ih =>
      rewrite [PreparedBoxBoundary.verticalEdges, CellBoundary.sumValues_append, ih, ih]
      rfl

/-- The complete ordered coordinate exterior reads the same four signed subdivided rectangle sides. -/
theorem sum_boundary (value : PreparedBoxBoundary.Edge → Gaussian.Basic.Canonical) (depth : Nat) (box : Box)
    (opposite : ∀ edge, value edge.swap = -value edge) :
    CellBoundary.sumValues value (PreparedBoxBoundary.boundaryEdges depth box) =
      ((⟨fun lower upper height => value (⟨lower, height⟩, ⟨upper, height⟩),
        fun horizontal lower upper =>
          value (⟨horizontal, lower⟩, ⟨horizontal, upper⟩)⟩ : EdgeValues).refine depth).rectangle
            box := by
  have reversed (edges : List PreparedBoxBoundary.Edge) :
      CellBoundary.sumValues value (PreparedBoxBoundary.reverseEdges edges) =
        -CellBoundary.sumValues value edges := by
    unfold PreparedBoxBoundary.reverseEdges
    rewrite [CellBoundary.sumValues_map, CellBoundary.sumValues_reverse]
    exact (CellBoundary.sumValues_congr _ _ _ (fun edge _ => opposite edge)).trans
      (CellBoundary.sumValues_neg value edges)
  unfold PreparedBoxBoundary.boundaryEdges
  rewrite [CellBoundary.sumValues_append, CellBoundary.sumValues_append, CellBoundary.sumValues_append,
    reversed, reversed, sum_horizontal, sum_vertical, sum_horizontal, sum_vertical]
  dsimp only [rectangle, refine]
  ring0

end Purelib.Polynomial.Geometry.Grid.CellBoundary.EdgeValues
