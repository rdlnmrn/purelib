module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Polynomial.Multivariate.Rational.Integral.Subdivision
import Purelib.Polynomial.Multivariate.Rational.Integral.Bounds
import Purelib.Tactic.Ring

/-!
# Retained coordinate images of original physical partitions

The original recursive quadrant word telescopes after increasing horizontal
and decreasing vertical coordinate substitution. Supplied image boxes retain
that same word and their exact endpoint readbacks; their total true weights
are derived without identifying a sampled Jacobian with a cell secant.
-/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Box

/-- The endpoint areas of four actual mapped quadrants telescope in the original source order. -/
private theorem child_coordinate_content (box : Box) (horizontal vertical : Coordinate → Coordinate) :
    let value := fun small : Box =>
      (horizontal small.xUpper - horizontal small.xLower) * (vertical small.yLower - vertical small.yUpper)
    value (child box false false) + value (child box true false) +
      value (child box false true) + value (child box true true) = value box := by
  change
    (horizontal (midpoint box.xLower box.xUpper) - horizontal box.xLower) *
        (vertical box.yLower - vertical (midpoint box.yLower box.yUpper)) +
      (horizontal box.xUpper - horizontal (midpoint box.xLower box.xUpper)) *
        (vertical box.yLower - vertical (midpoint box.yLower box.yUpper)) +
      (horizontal (midpoint box.xLower box.xUpper) - horizontal box.xLower) *
        (vertical (midpoint box.yLower box.yUpper) - vertical box.yUpper) +
      (horizontal box.xUpper - horizontal (midpoint box.xLower box.xUpper)) *
        (vertical (midpoint box.yLower box.yUpper) - vertical box.yUpper) = _
  ring1

/-- Every actual original recursive partition preserves the mapped endpoint area exactly.

All coordinate images use the original endpoints and retained quadrant
order. This algebraic telescope is valid before any monotonicity claim;
true mapped boxes require the separate original coordinate-order evidence.
-/
theorem cells_coordinate_content (depth : Nat) (box : Box) (horizontal vertical : Coordinate → Coordinate) :
    sumCells (fun small => (horizontal small.xUpper - horizontal small.xLower) *
      (vertical small.yLower - vertical small.yUpper)) (cells depth box) =
      (horizontal box.xUpper - horizontal box.xLower) * (vertical box.yLower - vertical box.yUpper) := by
  induction depth generalizing box with
  | zero => change _ + 0 = _; ring1
  | succ depth inductionHypothesis =>
      dsimp only [cells]
      rewrite [sumCells_append, sumCells_append, sumCells_append,
        inductionHypothesis, inductionHypothesis, inductionHypothesis, inductionHypothesis]
      exact child_coordinate_content box horizontal vertical

/-- Ordered supplied image-box weights read the same original source endpoint-area occurrences. -/
private theorem aligned_coordinate_content (horizontal vertical : Coordinate → Coordinate)
    {source image : List Box}
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yUpper ∧ last.yUpper = vertical first.yLower) source image) :
    sumCells Content.boxContent image = sumCells (fun small =>
      (horizontal small.xUpper - horizontal small.xLower) *
        (vertical small.yLower - vertical small.yUpper)) source := by
  induction aligned with
  | nil => rfl
  | @cons first last source image original remaining inductionHypothesis =>
      change Content.boxContent last + sumCells Content.boxContent image = _ + _
      apply congrArg₂ (fun first last : Coordinate => first + last) _ inductionHypothesis
      dsimp only [Content.boxContent, widthX, widthY]
      rewrite [original.1, original.2.1, original.2.2.1, original.2.2.2]
      rfl

/-- Actual supplied image cells retain their exact total target weight from the same original finite partition.

The original source box word and the image-box word are both supplied caches.
Their genuine per-entry endpoint equations and the original recursive
partition derive the whole weight relation; no desired weight, Jacobian,
source-output or integral equality is accepted as an input.
-/
theorem mapped_cells_content (depth : Nat) (box imageBox : Box)
    (horizontal vertical : Coordinate → Coordinate) (source image : List Box)
    (sourceOriginal : source = cells depth box)
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yUpper ∧ last.yUpper = vertical first.yLower) source image)
    (rootOriginal : imageBox.xLower = horizontal box.xLower ∧ imageBox.xUpper = horizontal box.xUpper ∧
      imageBox.yLower = vertical box.yUpper ∧ imageBox.yUpper = vertical box.yLower) :
    sumCells Content.boxContent image = Content.boxContent imageBox := by
  have actual := aligned_coordinate_content horizontal vertical aligned
  rewrite [sourceOriginal, cells_coordinate_content] at actual
  exact actual.trans (by
    dsimp only [Content.boxContent, widthX, widthY]
    rewrite [rootOriginal.1, rootOriginal.2.1, rootOriginal.2.2.1, rootOriginal.2.2.2]
    rfl)

/-- Exact original target polynomial moments telescope across the same four actual source quadrants. -/
private theorem child_moment (box : Box) (polynomial : Sparse Coordinate 2) :
    Sparse.rectangleIntegral box polynomial =
      Sparse.rectangleIntegral (child box false false) polynomial +
      Sparse.rectangleIntegral (child box true false) polynomial +
      Sparse.rectangleIntegral (child box false true) polynomial +
      Sparse.rectangleIntegral (child box true true) polynomial := by
  let xInside := midpoint_between box.x_valid
  let yInside := midpoint_between box.y_valid
  have lowerLeft : child box false false =
      (box.verticalLeft (midpoint box.xLower box.xUpper) xInside).horizontalLower
        (midpoint box.yLower box.yUpper) yInside := ext rfl rfl rfl rfl
  have lowerRight : child box true false =
      (box.verticalRight (midpoint box.xLower box.xUpper) xInside).horizontalLower
        (midpoint box.yLower box.yUpper) yInside := ext rfl rfl rfl rfl
  have upperLeft : child box false true =
      (box.verticalLeft (midpoint box.xLower box.xUpper) xInside).horizontalUpper
        (midpoint box.yLower box.yUpper) yInside := ext rfl rfl rfl rfl
  have upperRight : child box true true =
      (box.verticalRight (midpoint box.xLower box.xUpper) xInside).horizontalUpper
        (midpoint box.yLower box.yUpper) yInside := ext rfl rfl rfl rfl
  rewrite [lowerLeft, lowerRight, upperLeft, upperRight]
  exact Sparse.rectangleIntegral_quarters box _ _ xInside yInside polynomial

/-- Exact original polynomial moments add over the actual recursive physical partition.

The actual whole polynomial and original quadrant word are unchanged. Each
step uses only the supplied midpoint cuts and original coefficient FTC; no
program-stage geometry or desired source sum is used as a premise.
-/
theorem cells_moment (depth : Nat) (box : Box) (polynomial : Sparse Coordinate 2) :
    sumCells (fun small => Sparse.rectangleIntegral small polynomial)
      (cells depth box) = Sparse.rectangleIntegral box polynomial := by
  induction depth generalizing box with
  | zero => change _ + 0 = _; ring1
  | succ depth inductionHypothesis =>
      dsimp only [cells]
      rewrite [sumCells_append, sumCells_append, sumCells_append,
        inductionHypothesis, inductionHypothesis, inductionHypothesis, inductionHypothesis]
      exact (child_moment box polynomial).symm

/-- Per-entry scalar differences retain the actual ordered original finite sum and its genuine total error budget. -/
theorem sumCells_difference_le (first last error : Box → Coordinate) (boxes : List Box)
    (paid : ∀ box, box ∈ boxes → first box - last box ≤ error box) :
    sumCells first boxes - sumCells last boxes ≤ sumCells error boxes := by
  induction boxes with
  | nil => change (0 : Coordinate) - 0 ≤ 0; exact (show (0 : Coordinate) - 0 = 0 by ring1).le
  | cons head tail inductionHypothesis =>
      have now := paid head List.mem_cons_self
      have remaining := inductionHypothesis (fun box member => paid box (List.mem_cons_of_mem head member))
      change (first head + sumCells first tail) - (last head + sumCells last tail) ≤ _
      exact (show (first head + sumCells first tail) - (last head + sumCells last tail) =
        (first head - last head) + (sumCells first tail - sumCells last tail) by ring1).trans_le
          (Arithmetic.add_le_add_direct now remaining)

/-- Whole-cell polynomial discrepancies control the same retained partition's signed moment sum.

The original polynomial is integrated by its coefficient FTC, and the
saved scalars and radii remain attached to their actual source cells.
The conclusion is derived from uniform polynomial bounds and the exact
partition, rather than an assumed integral or quadrature comparison.
-/
theorem cells_moment_readings_le (depth : Nat) (box : Box) (polynomial : Sparse Coordinate 2)
    (boxes : List Box) (original : boxes = cells depth box) (saved radius : Box → Coordinate)
    (nonnegative : ∀ small, small ∈ boxes → 0 ≤ radius small)
    (uniform : ∀ small, small ∈ boxes → ∀ abscissa ordinate : Coordinate,
      small.xLower ≤ abscissa → abscissa ≤ small.xUpper →
      small.yLower ≤ ordinate → ordinate ≤ small.yUpper →
      (polynomial.eval (fun component => if component.val = 0 then abscissa else ordinate) - saved small) ^ 2 ≤
        (radius small) ^ 2) :
    -(sumCells (fun small => 2 * Content.boxContent small * radius small) boxes) ≤
        Sparse.rectangleIntegral box polynomial -
          sumCells (fun small => saved small * Content.boxContent small) boxes ∧
      Sparse.rectangleIntegral box polynomial -
          sumCells (fun small => saved small * Content.boxContent small) boxes ≤
        sumCells (fun small => 2 * Content.boxContent small * radius small) boxes := by
  have localBounds (small : Box) (member : small ∈ boxes) :
      -(2 * Content.boxContent small * radius small) ≤
          Sparse.rectangleIntegral small polynomial - saved small * Content.boxContent small ∧
        Sparse.rectangleIntegral small polynomial - saved small * Content.boxContent small ≤
          2 * Content.boxContent small * radius small := by
    have estimate := Sparse.rectangleIntegral_sub_constant_sq_le small polynomial (saved small)
      ((radius small) ^ 2) (uniform small member)
    have paid : (Sparse.rectangleIntegral small polynomial - saved small * Content.boxContent small) ^ 2 ≤
        (2 * Content.boxContent small * radius small) ^ 2 :=
      estimate.trans_eq (by dsimp only [Content.boxContent, widthX, widthY]; ring1)
    have positive := Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Coordinate) ≤ 2) (Content.boxContent_nonneg small))
      (nonnegative small member)
    exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct positive paid,
      Arithmetic.le_of_sq_le_sq_direct positive paid⟩
  have upper := sumCells_difference_le (fun small => Sparse.rectangleIntegral small polynomial)
    (fun small => saved small * Content.boxContent small)
    (fun small => 2 * Content.boxContent small * radius small) boxes
    (fun small member => (localBounds small member).2)
  have lower := sumCells_difference_le (fun small => saved small * Content.boxContent small)
    (fun small => Sparse.rectangleIntegral small polynomial)
    (fun small => 2 * Content.boxContent small * radius small) boxes (by
      intro small member
      exact (show saved small * Content.boxContent small - Sparse.rectangleIntegral small polynomial =
        -(Sparse.rectangleIntegral small polynomial - saved small * Content.boxContent small) by ring1).trans_le
          ((Arithmetic.neg_le_neg_direct (localBounds small member).1).trans_eq (by ring1)))
  have moments : sumCells (fun small => Sparse.rectangleIntegral small polynomial) boxes =
      Sparse.rectangleIntegral box polynomial := original ▸ cells_moment depth box polynomial
  rewrite [moments] at upper lower
  exact ⟨(Arithmetic.neg_le_neg_direct lower).trans_eq (by ring1), upper⟩

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
