module
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Content
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.Frame
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Map
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Tactic.Ring

open Purelib

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Geometry.Rational.Box

open Purelib.Geometry.Rectangle.Partition

open Purelib.Polynomial.Geometry.Grid

open Purelib.Polynomial.Geometry.Grid.ClearGrid
open _root_.Purelib.Polynomial.Geometry.Grid renaming ClearGrid -> Grid

open Purelib.Polynomial.Geometry.Grid.FramedClearGrid

public section

/-!
# Exact observed area under rectangular subdivision

Clamped coordinate increments measure the part of a rectangle lying in an
observation box. Their finite telescoping identity preserves that area under
any retained rectangular partition. On a classified piece the value is its
whole area or zero, including pieces which share an observation boundary.
-/

namespace Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap

open _root_.Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (sumCells sumCells_append)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)

/-- Clamp a rational coordinate to two ordered interval endpoints. -/
@[expose] def clamp (lower upper point : Fraction.Rational) : Fraction.Rational :=
  if point ≤ lower then lower else if upper ≤ point then upper else point

/-- A coordinate below the interval clamps to the lower endpoint. -/
private theorem clamp_below {lower upper point : Fraction.Rational} (below : point ≤ lower) :
    clamp lower upper point = lower := by rw
      [clamp, ite_eq_left below]

/-- A coordinate above an ordered interval clamps to the upper endpoint. -/
private theorem clamp_above {lower upper point : Fraction.Rational} (ordered : lower ≤ upper) (above : upper ≤ point) :
    clamp lower upper point = upper := by
  unfold clamp
  split
  · rename_i below
    exact le_antisymm ordered (above.trans below)
  · rfl

/-- A coordinate inside the closed interval is unchanged by clamping. -/
private theorem clamp_inside {lower upper point : Fraction.Rational} (first : lower ≤ point) (last : point ≤ upper) :
    clamp lower upper point = point := by
  unfold clamp
  split
  · rename_i below
    exact le_antisymm first below
  · split
    · rename_i above
      exact le_antisymm above last
    · rfl

/-- Finite overlap area, computed without constructing an intersection box. -/
@[expose] def content (observed piece : Rational.Box) : Fraction.Rational :=
  (clamp observed.xLower observed.xUpper piece.xUpper -
    clamp observed.xLower observed.xUpper piece.xLower) *
    (clamp observed.yLower observed.yUpper piece.yUpper -
      clamp observed.yLower observed.yUpper piece.yLower)

/-- A piece contained in the observation box contributes its full area. -/
theorem content_refines {observed piece : Rational.Box} (inside : piece.Refines observed) :
    content observed piece = Content.boxContent piece := by
  unfold content
  rw [clamp_inside (inside.1.trans piece.x_valid) inside.2.1,
    clamp_inside inside.1 (piece.x_valid.trans inside.2.1),
    clamp_inside (inside.2.2.1.trans piece.y_valid) inside.2.2.2,
    clamp_inside inside.2.2.1 (piece.y_valid.trans inside.2.2.2)]
  rfl

/-- A piece containing the observation box contributes the observation box's full area. -/
theorem content_contains {observed piece : Rational.Box} (inside : observed.Refines piece) :
    content observed piece = Content.boxContent observed := by
  unfold content
  rw [clamp_above observed.x_valid inside.2.1,
    clamp_below inside.1,
    clamp_above observed.y_valid inside.2.2.2,
      clamp_below inside.2.2.1]
  rfl

/-- Interior-separated boxes have zero overlap content. -/
theorem content_separated {observed piece : Rational.Box} (outside : piece.InteriorSeparated observed) :
    content observed piece = 0 := by
  unfold content
  rcases outside with left | right | below | above
  · rw [clamp_below left,
      clamp_below (piece.x_valid.trans left), sub_self, zero_mul]
  · rw [clamp_above observed.x_valid (right.trans piece.x_valid),
      clamp_above observed.x_valid right,
      sub_self, zero_mul]
  · rw [clamp_below below,
      clamp_below (piece.y_valid.trans below), sub_self, mul_zero]
  · rw [clamp_above observed.y_valid (above.trans piece.y_valid),
      clamp_above observed.y_valid above,
      sub_self, mul_zero]

/-- Telescoping uses the actual retained walk, for either scalar cut axes or original grid-line axes. The coordinate
function need not be affine. -/
theorem axis_sum_walk {Alpha : Type} {key : Alpha → Fraction.Rational}
    (value : Fraction.Rational → Fraction.Rational) {intervals : List (ClearGrid.Interval key)} :
    {first last : Fraction.Rational} → (walk : AxisWalks.IncreasingWalk intervals first last) →
      Squares.coordinateSum (walk.edges.map fun interval => value (key interval.upper) - value (key interval.lower)) =
        value last - value first
  | _, _, .nil _ => by change (0 : Fraction.Rational) = _ - _; ring1
  | _, _, .cons interval _ tail => by
      change value (key interval.upper) - value (key interval.lower) + _ = _
      rw [axis_sum_walk value tail]
      ring1

/-- The overlap sum in one column factors into its clamped width and the clamped vertical increments. -/
private theorem row_sum (observed : Rational.Box) (horizontal : PreparedAxisPartitions.Interval)
    (vertical : List PreparedAxisPartitions.Interval) :
    PreparedBoxPartitions.sumCells (content observed)
      (vertical.map (PreparedRectangleCuts.intervalBox horizontal)) =
      (clamp observed.xLower observed.xUpper horizontal.upper -
        clamp observed.xLower observed.xUpper horizontal.lower) *
        Squares.coordinateSum (vertical.map fun interval =>
          clamp observed.yLower observed.yUpper interval.upper -
            clamp observed.yLower observed.yUpper interval.lower)
            := by
  induction vertical with
  | nil => change (0 : Fraction.Rational) = _ * 0; ring1
  | cons first rest ih =>
      change content observed (PreparedRectangleCuts.intervalBox
        horizontal first) + _ = _
      rw [ih]
      dsimp only [-eq_self, -iff_self, content,
        PreparedRectangleCuts.intervalBox]
      change (_ - _) * (_ - _) + (_ - _) * _ = (_ - _) * ((_ - _) + _)
      ring1

/-- The Cartesian overlap sum factors into the product of the two clamped axis sums. -/
private theorem rectangles_sum (observed : Rational.Box) (horizontal vertical : List
  PreparedAxisPartitions.Interval) :
    PreparedBoxPartitions.sumCells (content observed)
      (PreparedRectangleCuts.rectangles horizontal vertical) =
      Squares.coordinateSum (horizontal.map fun interval =>
        clamp observed.xLower observed.xUpper interval.upper -
          clamp observed.xLower observed.xUpper interval.lower) *
      Squares.coordinateSum (vertical.map fun interval =>
        clamp observed.yLower observed.yUpper interval.upper -
          clamp observed.yLower observed.yUpper interval.lower) :=
          by
  induction horizontal with
  | nil => change (0 : Fraction.Rational) = 0 * _; ring1
  | cons first rest ih =>
      change PreparedBoxPartitions.sumCells (content observed)
        ((vertical.map (PreparedRectangleCuts.intervalBox first)) ++ PreparedRectangleCuts.rectangles rest vertical) = _
      rw [PreparedBoxPartitions.sumCells_append, row_sum, ih]
      change (_ - _) * _ + _ * _ = ((_ - _) + _) * _
      ring1

/-- A retained rectangular partition preserves overlap content with the observation box. -/
theorem partition_sum (observed : Rational.Box) {box : Rational.Box} {points : List
  Data.Gaussian.Basic.Canonical}
    (partition : CutPartition box points) :
    PreparedBoxPartitions.sumCells (content observed)
      partition.boxes = content observed box := by
  rw [partition.boxes_eq, rectangles_sum, ←
    partition.x.walk_edges, ← partition.y.walk_edges]
  exact congrArg₂ (fun x y : Fraction.Rational => x * y)
    (axis_sum_walk
      (clamp observed.xLower observed.xUpper) partition.x.walk)
    (axis_sum_walk
      (clamp observed.yLower observed.yUpper) partition.y.walk)

open _root_.Purelib.Polynomial.Geometry.Grid renaming ClearGrid -> Grid
open _root_.Purelib.Polynomial.Geometry.Grid.ClearGrid (Interval Cell VerticalLine HorizontalLine)

variable {polynomial : Purelib.Polynomial.Geometry.ClearPath.GaussianPolynomial} {ambient :
  Rational.Box}

/-- The original grid's column overlap sum factors through its retained coordinate increments. -/
private theorem grid_row_sum (observed : Rational.Box)
    (horizontal : ClearGrid.Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient)))
    (vertical : List (ClearGrid.Interval (HorizontalLine.coordinate (polynomial := polynomial) (ambient := ambient)))) :
    Squares.coordinateSum ((vertical.map fun y => (⟨horizontal, y⟩ : ClearGrid.Cell polynomial ambient)).map fun cell =>
      content observed cell.box) =
      (clamp observed.xLower observed.xUpper
        horizontal.upper.coordinate - clamp observed.xLower
        observed.xUpper horizontal.lower.coordinate) *
      Squares.coordinateSum (vertical.map fun interval => clamp
        observed.yLower observed.yUpper interval.upper.coordinate -
        clamp observed.yLower observed.yUpper
          interval.lower.coordinate) := by
  induction vertical with
  | nil => change (0 : Fraction.Rational) = _ * 0; ring1
  | cons first rest ih =>
      change content observed (Cell.box ⟨horizontal, first⟩) + _ =
        _
      rw [ih]
      dsimp only [-eq_self, -iff_self, content, Cell.box]
      change (_ - _) * (_ - _) + (_ - _) * _ = (_ - _) * ((_ - _) + _)
      ring1

/-- The rational coordinate sum is additive over concatenation. -/
private theorem coordinateSum_append (left right : List Fraction.Rational) :
    Squares.coordinateSum (left ++ right) = Squares.coordinateSum left + Squares.coordinateSum right := by
  induction left with
  | nil => change Squares.coordinateSum right = 0 + Squares.coordinateSum right; ring1
  | cons head tail ih =>
    change head + Squares.coordinateSum (tail ++ right) = _; rw [ih]; change _ = (head + Squares.coordinateSum tail) +
      _; ring1

/-- The original grid overlap sum factors into its two retained axis increment sums. -/
private theorem grid_columns_sum (observed : Rational.Box)
    (horizontal : List (ClearGrid.Interval (VerticalLine.coordinate (polynomial := polynomial) (ambient := ambient))))
    (vertical : List (ClearGrid.Interval (HorizontalLine.coordinate (polynomial := polynomial) (ambient := ambient)))) :
    Squares.coordinateSum ((horizontal.flatMap fun x => vertical.map fun y => (⟨x, y⟩ : ClearGrid.Cell polynomial
      ambient)).map
      fun cell => content observed cell.box) =
      Squares.coordinateSum (horizontal.map fun interval => clamp
        observed.xLower observed.xUpper interval.upper.coordinate -
        clamp observed.xLower observed.xUpper
          interval.lower.coordinate) *
      Squares.coordinateSum (vertical.map fun interval => clamp
        observed.yLower observed.yUpper interval.upper.coordinate -
        clamp observed.yLower observed.yUpper
          interval.lower.coordinate) := by
  induction horizontal with
  | nil => change (0 : Fraction.Rational) = 0 * _; ring1
  | cons first rest ih =>
      rw [Purelib.Data.List.Flatten.flatMap_cons, Purelib.Data.List.Map.map_append,
        coordinateSum_append,
        grid_row_sum, ih]
      change (_ - _) * _ + _ * _ = ((_ - _) + _) * _
      ring1

/-- The same overlap measure telescopes across the original full grid, before its branch faces are removed. -/
theorem grid_sum (observed : Rational.Box) {grid : Polynomial.Geometry.Grid.ClearGrid polynomial ambient}
    (frame : Polynomial.Geometry.Grid.FramedClearGrid.AmbientFrame grid) :
    Squares.coordinateSum (grid.cells.map fun cell => content
      observed cell.box) = content observed ambient := by
  rw [Grid.cells, grid_columns_sum, ← frame.axes.x_edges, ←
    frame.axes.y_edges]
  exact congrArg₂ (fun x y : Fraction.Rational => x * y)
    (axis_sum_walk
      (clamp observed.xLower observed.xUpper) frame.axes.x)
    (axis_sum_walk
      (clamp observed.yLower observed.yUpper) frame.axes.y)

section CoordinateOverlap

open Purelib.Data.Rat.Fraction.Order

/-- Ordered coordinate clamping preserves the order of actual interval endpoints. -/
private theorem clamp_mono (lower upper first last : Fraction.Rational) (ordered : lower ≤ upper)
    (forward : first ≤ last) : clamp lower upper first ≤ clamp lower upper last := by
  by_cases before : last ≤ lower
  · rewrite [@clamp_below lower upper first (forward.trans before), @clamp_below lower upper last before]
    exact Basic.le_refl lower
  · have afterLower : lower ≤ last := (Basic.le_total lower last).elim id (fun reverse => (before reverse).elim)
    by_cases after : upper ≤ first
    · rewrite [@clamp_above lower upper first ordered after,
        @clamp_above lower upper last ordered (after.trans forward)]
      exact Basic.le_refl upper
    · have beforeUpper : first ≤ upper := (Basic.le_total first upper).elim id (fun reverse => (after reverse).elim)
      by_cases firstBelow : first ≤ lower
      · rewrite [@clamp_below lower upper first firstBelow]
        by_cases lastAbove : upper ≤ last
        · rewrite [@clamp_above lower upper last ordered lastAbove]
          exact ordered
        · have lastInside : last ≤ upper :=
            (Basic.le_total last upper).elim id (fun reverse => (lastAbove reverse).elim)
          rewrite [@clamp_inside lower upper last afterLower lastInside]
          exact afterLower
      · have firstInside : lower ≤ first :=
          (Basic.le_total lower first).elim id (fun reverse => (firstBelow reverse).elim)
        rewrite [@clamp_inside lower upper first firstInside beforeUpper]
        by_cases lastAbove : upper ≤ last
        · rewrite [@clamp_above lower upper last ordered lastAbove]
          exact beforeUpper
        · have lastInside : last ≤ upper :=
            (Basic.le_total last upper).elim id (fun reverse => (lastAbove reverse).elim)
          rewrite [@clamp_inside lower upper last afterLower lastInside]
          exact forward

/-- The actual clamped width of two ordered intervals is symmetric in their original endpoints. -/
private theorem clamp_width_comm (a b c d : Fraction.Rational) (ab : a ≤ b) (cd : c ≤ d) :
    clamp a b d - clamp a b c = clamp c d b - clamp c d a := by
  by_cases disjoint : d ≤ a
  · rewrite [@clamp_below a b d disjoint, @clamp_below a b c (cd.trans disjoint),
      @clamp_above c d b cd (disjoint.trans ab), @clamp_above c d a cd disjoint]
    ring1
  · have ad : a ≤ d := (Basic.le_total a d).elim id (fun reverse => (disjoint reverse).elim)
    by_cases otherDisjoint : b ≤ c
    · rewrite [@clamp_above a b d ab (otherDisjoint.trans cd), @clamp_above a b c ab otherDisjoint,
        @clamp_below c d b otherDisjoint, @clamp_below c d a (ab.trans otherDisjoint)]
      ring1
    · have cb : c ≤ b := (Basic.le_total c b).elim id (fun reverse => (otherDisjoint reverse).elim)
      by_cases starts : c ≤ a
      · by_cases finishes : d ≤ b
        · rewrite [@clamp_inside a b d ad finishes, @clamp_below a b c starts,
            @clamp_above c d b cd finishes, @clamp_inside c d a starts ad]
          rfl
        · have bd : b ≤ d := (Basic.le_total b d).elim id (fun reverse => (finishes reverse).elim)
          rewrite [@clamp_above a b d ab bd, @clamp_below a b c starts,
            @clamp_inside c d b cb bd, @clamp_inside c d a starts ad]
          rfl
      · have ac : a ≤ c := (Basic.le_total a c).elim id (fun reverse => (starts reverse).elim)
        by_cases finishes : d ≤ b
        · rewrite [@clamp_inside a b d ad finishes, @clamp_inside a b c ac cb,
            @clamp_above c d b cd finishes, @clamp_below c d a ac]
          rfl
        · have bd : b ≤ d := (Basic.le_total b d).elim id (fun reverse => (finishes reverse).elim)
          rewrite [@clamp_above a b d ab bd, @clamp_inside a b c ac cb,
            @clamp_inside c d b cb bd, @clamp_below c d a ac]
          rfl

/-- Actual overlap content is nonnegative for both original ordered boxes. -/
theorem content_nonnegative (observed piece : Rational.Box) : 0 ≤ content observed piece :=
  Arithmetic.mul_nonneg_direct
    (Arithmetic.sub_nonneg_direct (clamp_mono observed.xLower observed.xUpper piece.xLower piece.xUpper
      observed.x_valid piece.x_valid))
    (Arithmetic.sub_nonneg_direct (clamp_mono observed.yLower observed.yUpper piece.yLower piece.yUpper
      observed.y_valid piece.y_valid))

/-- Exchanging the original boxes preserves their exact clamped overlap content. -/
theorem content_comm (first last : Rational.Box) : content first last = content last first :=
  congrArg₂ (fun x y : Fraction.Rational => x * y)
    (clamp_width_comm first.xLower first.xUpper last.xLower last.xUpper first.x_valid last.x_valid)
    (clamp_width_comm first.yLower first.yUpper last.yLower last.yUpper first.y_valid last.y_valid)

/-- Positive actual overlap places the retained max-lower point inside both original boxes.

The point is supplied once with its actual coordinate readbacks. The four
cross-endpoint bounds follow from the original separated-box zero law and
the genuinely positive overlap; no intersection point or coverage premise
is supplied.
-/
theorem point_contains_of_positive (first last : Rational.Box) (point : PreparedBoxPartitions.Gaussian)
    (pointOriginal : point.re = max first.xLower last.xLower ∧ point.im = max first.yLower last.yLower)
    (positive : 0 < content first last) : first.Contains point ∧ last.Contains point := by
  have separatedImpossible (outside : last.InteriorSeparated first) : False := by
    have zero := content_separated outside
    have reverse : content first last ≤ 0 := by
      rewrite [zero]
      exact Basic.le_refl 0
    exact positive.2 reverse
  have firstX : first.xLower ≤ last.xUpper := (Basic.le_total first.xLower last.xUpper).elim id
    (fun reverse => (separatedImpossible (Or.inl reverse)).elim)
  have lastX : last.xLower ≤ first.xUpper := (Basic.le_total last.xLower first.xUpper).elim id
    (fun reverse => (separatedImpossible (Or.inr (Or.inl reverse))).elim)
  have firstY : first.yLower ≤ last.yUpper := (Basic.le_total first.yLower last.yUpper).elim id
    (fun reverse => (separatedImpossible (Or.inr (Or.inr (Or.inl reverse)))).elim)
  have lastY : last.yLower ≤ first.yUpper := (Basic.le_total last.yLower first.yUpper).elim id
    (fun reverse => (separatedImpossible (Or.inr (Or.inr (Or.inr reverse)))).elim)
  change (first.xLower ≤ point.re ∧ point.re ≤ first.xUpper ∧
    first.yLower ≤ point.im ∧ point.im ≤ first.yUpper) ∧
      (last.xLower ≤ point.re ∧ point.re ≤ last.xUpper ∧ last.yLower ≤ point.im ∧ point.im ≤ last.yUpper)
  rewrite [pointOriginal.1, pointOriginal.2]
  exact ⟨⟨Basic.le_max_left _ _, Basic.max_le first.x_valid lastX,
    Basic.le_max_left _ _, Basic.max_le first.y_valid lastY⟩,
    ⟨Basic.le_max_right _ _, Basic.max_le firstX last.x_valid,
      Basic.le_max_right _ _, Basic.max_le firstY last.y_valid⟩⟩

/-- The SAME original dyadic cell word telescopes its actual overlap content exactly.

The clamped coordinate functions use the original observation box. Every
original recursive cut and occurrence remains in its retained traversal
order; no independently sorted Cartesian partition is identified with it.
-/
theorem cells_overlap (observed : Rational.Box) (depth : Nat) (box : Rational.Box) :
    PreparedBoxPartitions.sumCells (content observed) (PreparedBoxPartitions.cells depth box) =
      content observed box := by
  let horizontal := clamp observed.xLower observed.xUpper
  let vertical := fun point => -clamp observed.yLower observed.yUpper point
  have actual := PreparedBoxPartitions.cells_coordinate_content depth box horizontal vertical
  have scalar (small : Rational.Box) : content observed small =
      (horizontal small.xUpper - horizontal small.xLower) * (vertical small.yLower - vertical small.yUpper) := by
    dsimp only [content, horizontal, vertical]
    ring1
  exact (PreparedBoxPartitions.sumCells_congr _ _ _ (fun small _ => scalar small)).trans
    (actual.trans (scalar box).symm)

/-- Supplied aligned image occurrences retain the actual clamped endpoint-area readings. -/
private theorem aligned_overlap (observed : Rational.Box) (horizontal vertical : Fraction.Rational → Fraction.Rational)
    {source image : List Rational.Box}
    (aligned : List.Forall₂ (fun first last : Rational.Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yUpper ∧ last.yUpper = vertical first.yLower) source image) :
    PreparedBoxPartitions.sumCells (content observed) image = PreparedBoxPartitions.sumCells (fun small =>
      (clamp observed.xLower observed.xUpper (horizontal small.xUpper) -
        clamp observed.xLower observed.xUpper (horizontal small.xLower)) *
      (clamp observed.yLower observed.yUpper (vertical small.yLower) -
        clamp observed.yLower observed.yUpper (vertical small.yUpper))) source := by
  induction aligned with
  | nil => rfl
  | @cons first last source image original remaining inductionHypothesis =>
      change content observed last + PreparedBoxPartitions.sumCells (content observed) image = _ + _
      apply congrArg₂ (fun first last : Fraction.Rational => first + last) _ inductionHypothesis
      dsimp only [content]
      rewrite [original.1, original.2.1, original.2.2.1, original.2.2.2]
      rfl

/-- Actual aligned non-affine image cells preserve overlap weights in their original source occurrence order.

Both words and their true endpoint equations remain supplied. The original
source dyadic partition and clamped coordinate telescope derive the whole
weight law; no equality with a target dyadic word or point-Jacobian weight
is assumed.
-/
theorem mapped_cells_overlap (observed : Rational.Box) (depth : Nat) (box imageBox : Rational.Box)
    (horizontal vertical : Fraction.Rational → Fraction.Rational) (source image : List Rational.Box)
    (sourceOriginal : source = PreparedBoxPartitions.cells depth box)
    (aligned : List.Forall₂ (fun first last : Rational.Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yUpper ∧ last.yUpper = vertical first.yLower) source image)
    (rootOriginal : imageBox.xLower = horizontal box.xLower ∧ imageBox.xUpper = horizontal box.xUpper ∧
      imageBox.yLower = vertical box.yUpper ∧ imageBox.yUpper = vertical box.yLower) :
    PreparedBoxPartitions.sumCells (content observed) image = content observed imageBox := by
  have actual := aligned_overlap observed horizontal vertical aligned
  rewrite [sourceOriginal] at actual
  have telescope := PreparedBoxPartitions.cells_coordinate_content depth box
    (fun point => clamp observed.xLower observed.xUpper (horizontal point))
    (fun point => clamp observed.yLower observed.yUpper (vertical point))
  exact actual.trans (telescope.trans (by
    dsimp only [content]
    rewrite [rootOriginal.1, rootOriginal.2.1, rootOriginal.2.2.1, rootOriginal.2.2.2]
    rfl))

/-- Independent actual mapped-source and target frontiers have genuine row and column overlap weights.

The source images retain their actual endpoint word and true root-domain
containment. The target is its independent original dyadic frontier. Each
row and column sums to its own original box content; neither word, stage,
sample, source observation or output is substituted for the other.
-/
theorem mapped_frontier_weights (sourceDepth targetDepth : Nat) (box imageBox : Rational.Box)
    (horizontal vertical : Fraction.Rational → Fraction.Rational) (source image target : List Rational.Box)
    (sourceOriginal : source = PreparedBoxPartitions.cells sourceDepth box)
    (targetOriginal : target = PreparedBoxPartitions.cells targetDepth imageBox)
    (aligned : List.Forall₂ (fun first last : Rational.Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yUpper ∧ last.yUpper = vertical first.yLower) source image)
    (rootOriginal : imageBox.xLower = horizontal box.xLower ∧ imageBox.xUpper = horizontal box.xUpper ∧
      imageBox.yLower = vertical box.yUpper ∧ imageBox.yUpper = vertical box.yLower)
    (imageWithin : ∀ piece ∈ image, piece.Refines imageBox) :
    (∀ piece ∈ image, PreparedBoxPartitions.sumCells (content piece) target = Content.boxContent piece) ∧
      (∀ piece ∈ target, PreparedBoxPartitions.sumCells (fun observed => content observed piece) image =
        Content.boxContent piece) := by
  constructor
  · intro piece member
    rewrite [targetOriginal, cells_overlap]
    exact content_contains (imageWithin piece member)
  · intro piece member
    have within : piece.Refines imageBox := by
      rewrite [targetOriginal] at member
      exact PreparedBoxPartitions.cells_refine targetDepth imageBox member
    exact (PreparedBoxPartitions.sumCells_congr _ _ image
      (fun observed _ => content_comm observed piece)).trans
      ((mapped_cells_overlap piece sourceDepth box imageBox horizontal vertical source image sourceOriginal
        aligned rootOriginal).trans (content_contains within))

end CoordinateOverlap

end Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap
