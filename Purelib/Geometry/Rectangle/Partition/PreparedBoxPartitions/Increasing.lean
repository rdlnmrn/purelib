module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Tactic.Ring

/-!
# Increasing coordinate images of recursive box partitions

The original quadrant word telescopes under arbitrary coordinate substitutions.
Ordered image boxes with increasing endpoint alignment therefore have exactly
the root image's content; no Jacobian or integral equality is assumed.
-/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

open Purelib.Geometry.Rational.Box

/-- Four actual quadrant endpoint contents telescope in the original order. -/
private theorem child_increasing_coordinate_content (box : Box)
    (horizontal vertical : Coordinate → Coordinate) :
    let value := fun small : Box =>
      (horizontal small.xUpper - horizontal small.xLower) * (vertical small.yUpper - vertical small.yLower)
    value (child box false false) + value (child box true false) +
      value (child box false true) + value (child box true true) = value box := by
  change
    (horizontal (midpoint box.xLower box.xUpper) - horizontal box.xLower) *
        (vertical (midpoint box.yLower box.yUpper) - vertical box.yLower) +
      (horizontal box.xUpper - horizontal (midpoint box.xLower box.xUpper)) *
        (vertical (midpoint box.yLower box.yUpper) - vertical box.yLower) +
      (horizontal (midpoint box.xLower box.xUpper) - horizontal box.xLower) *
        (vertical box.yUpper - vertical (midpoint box.yLower box.yUpper)) +
      (horizontal box.xUpper - horizontal (midpoint box.xLower box.xUpper)) *
        (vertical box.yUpper - vertical (midpoint box.yLower box.yUpper)) = _
  ring1

/-- Increasing-coordinate endpoint contents telescope over the original recursive cells.

The coordinate functions need no monotonicity for this algebraic identity;
ordered image boxes require their own endpoint and ordering evidence.
-/
theorem cells_increasing_coordinate_content (depth : Nat) (box : Box)
    (horizontal vertical : Coordinate → Coordinate) :
    sumCells (fun small => (horizontal small.xUpper - horizontal small.xLower) *
      (vertical small.yUpper - vertical small.yLower)) (cells depth box) =
      (horizontal box.xUpper - horizontal box.xLower) * (vertical box.yUpper - vertical box.yLower) := by
  induction depth generalizing box with
  | zero => change _ + 0 = _; ring1
  | succ depth inductionHypothesis =>
      dsimp only [cells]
      rewrite [sumCells_append, sumCells_append, sumCells_append,
        inductionHypothesis, inductionHypothesis, inductionHypothesis, inductionHypothesis]
      exact child_increasing_coordinate_content box horizontal vertical

/-- Ordered image weights agree with the corresponding increasing endpoint contents. -/
private theorem aligned_increasing_coordinate_content (horizontal vertical : Coordinate → Coordinate)
    {source image : List Box}
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper) source image) :
    sumCells Content.boxContent image = sumCells (fun small =>
      (horizontal small.xUpper - horizontal small.xLower) *
        (vertical small.yUpper - vertical small.yLower)) source := by
  induction aligned with
  | nil => rfl
  | @cons first last source image original remaining inductionHypothesis =>
      change Content.boxContent last + sumCells Content.boxContent image = _ + _
      apply congrArg₂ (fun first last : Coordinate => first + last) _ inductionHypothesis
      dsimp only [Content.boxContent, widthX, widthY]
      rewrite [original.1, original.2.1, original.2.2.1, original.2.2.2]
      rfl

/-- Supplied increasing-coordinate image cells have the content of their supplied image root.

The supplied source word is the original recursive partition, and the image
word retains its order and each exact endpoint. The root obeys the same endpoint
alignment; the total weight is derived from these data.
-/
theorem mapped_cells_increasing_content (depth : Nat) (box imageBox : Box)
    (horizontal vertical : Coordinate → Coordinate) (source image : List Box)
    (sourceOriginal : source = cells depth box)
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper) source image)
    (rootOriginal : imageBox.xLower = horizontal box.xLower ∧ imageBox.xUpper = horizontal box.xUpper ∧
      imageBox.yLower = vertical box.yLower ∧ imageBox.yUpper = vertical box.yUpper) :
    sumCells Content.boxContent image = Content.boxContent imageBox := by
  have actual := aligned_increasing_coordinate_content horizontal vertical aligned
  rewrite [sourceOriginal, cells_increasing_coordinate_content] at actual
  exact actual.trans (by
    dsimp only [Content.boxContent, widthX, widthY]
    rewrite [rootOriginal.1, rootOriginal.2.1, rootOriginal.2.2.1, rootOriginal.2.2.2]
    rfl)

end Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
