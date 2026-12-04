module

public import Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Increasing

/-!
# Increasing mapped partition overlaps

Clamped increasing coordinate images telescope over the original recursive
source word. Independent target cells then have exact overlap margins.
-/

public section

namespace Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions

/-- Aligned image occurrences read the clamped increasing endpoint increments. -/
private theorem aligned_increasing_overlap (observed : Box) (horizontal vertical : Rational → Rational)
    {source image : List Box}
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper) source image) :
    sumCells (content observed) image = sumCells (fun small =>
      (clamp observed.xLower observed.xUpper (horizontal small.xUpper) -
        clamp observed.xLower observed.xUpper (horizontal small.xLower)) *
      (clamp observed.yLower observed.yUpper (vertical small.yUpper) -
        clamp observed.yLower observed.yUpper (vertical small.yLower))) source := by
  induction aligned with
  | nil => rfl
  | @cons first last source image original remaining inductionHypothesis =>
      change content observed last + sumCells (content observed) image = _ + _
      apply congrArg₂ (fun first last : Rational => first + last) _ inductionHypothesis
      dsimp only [content]
      rewrite [original.1, original.2.1, original.2.2.1, original.2.2.2]
      rfl

/-- The original increasing image word has the overlap content of its image root.

The image endpoints and their order are retained per source occurrence. The
clamped coordinate telescope supplies the equality for any observation box.
-/
theorem mapped_cells_increasing_overlap (observed : Box) (depth : Nat) (box imageBox : Box)
    (horizontal vertical : Rational → Rational) (source image : List Box)
    (sourceOriginal : source = cells depth box)
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper) source image)
    (rootOriginal : imageBox.xLower = horizontal box.xLower ∧ imageBox.xUpper = horizontal box.xUpper ∧
      imageBox.yLower = vertical box.yLower ∧ imageBox.yUpper = vertical box.yUpper) :
    sumCells (content observed) image = content observed imageBox := by
  have actual := aligned_increasing_overlap observed horizontal vertical aligned
  rewrite [sourceOriginal] at actual
  have telescope := cells_increasing_coordinate_content depth box
    (fun point => clamp observed.xLower observed.xUpper (horizontal point))
    (fun point => clamp observed.yLower observed.yUpper (vertical point))
  exact actual.trans (telescope.trans (by
    dsimp only [content]
    rewrite [rootOriginal.1, rootOriginal.2.1, rootOriginal.2.2.1, rootOriginal.2.2.2]
    rfl))

/-- Monotone coordinate images of original source cells lie in the aligned image root.

Monotonicity is required only between endpoints inside the actual source root;
the supplied image word and endpoint equations retain its original ordering.
-/
theorem increasing_images_refine (depth : Nat) (box imageBox : Box)
    (horizontal vertical : Rational → Rational) (source image : List Box)
    (sourceOriginal : source = cells depth box)
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper) source image)
    (rootOriginal : imageBox.xLower = horizontal box.xLower ∧ imageBox.xUpper = horizontal box.xUpper ∧
      imageBox.yLower = vertical box.yLower ∧ imageBox.yUpper = vertical box.yUpper)
    (horizontalMono : ∀ a b, box.xLower ≤ a → a ≤ b → b ≤ box.xUpper → horizontal a ≤ horizontal b)
    (verticalMono : ∀ a b, box.yLower ≤ a → a ≤ b → b ≤ box.yUpper → vertical a ≤ vertical b) :
    ∀ piece ∈ image, piece.Refines imageBox := by
  have containing {firstWord lastWord : List Box}
      (pairs : List.Forall₂ (fun first last : Box =>
        last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
          last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper) firstWord lastWord) :
      (∀ piece ∈ firstWord, piece.Refines box) → ∀ piece ∈ lastWord, piece.Refines imageBox := by
    induction pairs with
    | nil => intro _ piece member; cases member
    | @cons first last source image original remaining inductionHypothesis =>
        intro sourceWithin
        have firstWithin := sourceWithin first List.mem_cons_self
        have tailWithin : ∀ piece ∈ source, piece.Refines box :=
          fun piece member => sourceWithin piece (List.mem_cons_of_mem first member)
        intro piece member
        cases member with
        | head =>
            change imageBox.xLower ≤ last.xLower ∧ last.xUpper ≤ imageBox.xUpper ∧
              imageBox.yLower ≤ last.yLower ∧ last.yUpper ≤ imageBox.yUpper
            rewrite [rootOriginal.1, rootOriginal.2.1, rootOriginal.2.2.1, rootOriginal.2.2.2,
              original.1, original.2.1, original.2.2.1, original.2.2.2]
            exact ⟨horizontalMono _ _ (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _) firstWithin.1
                (first.x_valid.trans firstWithin.2.1),
              horizontalMono _ _ (firstWithin.1.trans first.x_valid) firstWithin.2.1
                (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _),
              verticalMono _ _ (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _) firstWithin.2.2.1
                (first.y_valid.trans firstWithin.2.2.2),
              verticalMono _ _ (firstWithin.2.2.1.trans first.y_valid) firstWithin.2.2.2
                (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _)⟩
        | tail _ member => exact inductionHypothesis tailWithin piece member
  apply containing aligned
  intro piece member
  rewrite [sourceOriginal] at member
  exact cells_refine depth box member

/-- Independent source-image and target frontiers have their exact overlap margins.

Each word retains its own depth and original box. The row and column margins
are derived from clamped overlaps and containment, with no output comparison.
-/
theorem mapped_increasing_frontier_weights (sourceDepth targetDepth : Nat) (box imageBox : Box)
    (horizontal vertical : Rational → Rational) (source image target : List Box)
    (sourceOriginal : source = cells sourceDepth box)
    (targetOriginal : target = cells targetDepth imageBox)
    (aligned : List.Forall₂ (fun first last : Box =>
      last.xLower = horizontal first.xLower ∧ last.xUpper = horizontal first.xUpper ∧
        last.yLower = vertical first.yLower ∧ last.yUpper = vertical first.yUpper) source image)
    (rootOriginal : imageBox.xLower = horizontal box.xLower ∧ imageBox.xUpper = horizontal box.xUpper ∧
      imageBox.yLower = vertical box.yLower ∧ imageBox.yUpper = vertical box.yUpper)
    (imageWithin : ∀ piece ∈ image, piece.Refines imageBox) :
    (∀ piece ∈ image, sumCells (content piece) target = Content.boxContent piece) ∧
      (∀ piece ∈ target, sumCells (fun observed => content observed piece) image = Content.boxContent piece) := by
  constructor
  · intro piece member
    rewrite [targetOriginal, cells_overlap]
    exact content_contains (imageWithin piece member)
  · intro piece member
    have within : piece.Refines imageBox := by
      rewrite [targetOriginal] at member
      exact cells_refine targetDepth imageBox member
    exact (sumCells_congr _ _ image (fun observed _ => content_comm observed piece)).trans
      ((mapped_cells_increasing_overlap piece sourceDepth box imageBox horizontal vertical source image sourceOriginal
        aligned rootOriginal).trans (content_contains within))

end Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap
