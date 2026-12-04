module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
public import Purelib.Geometry.Rational.Box.QuarterRotation
import Purelib.Tactic.Ring

/-! # Quarter rotation of ordered boundary covers

The same rotation is applied to the original leaf and every occurrence in the
original cover. The resulting list retains order and multiplicity.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Quadrant)

/-- Rotating an original leaf and each original cover occurrence preserves selection. -/
theorem meetsCover_rotate (q : Quadrant) (leaf : Box) (cover : List Box) :
    meetsCover (Box.QuarterRotation.rotate q leaf) (cover.map (Box.QuarterRotation.rotate q)) =
      meetsCover leaf cover := by
  induction cover with
  | nil => rfl
  | cons head tail ih =>
      change (!(decide ((Box.QuarterRotation.rotate q leaf).Separated
        (Box.QuarterRotation.rotate q head))) ||
        meetsCover (Box.QuarterRotation.rotate q leaf) (tail.map (Box.QuarterRotation.rotate q))) =
        (!(decide (leaf.Separated head)) || meetsCover leaf tail)
      have same : (!(decide ((Box.QuarterRotation.rotate q leaf).Separated
          (Box.QuarterRotation.rotate q head)))) = !(decide (leaf.Separated head)) := by
        by_cases h : leaf.Separated head
        · have rotated : (Box.QuarterRotation.rotate q leaf).Separated
              (Box.QuarterRotation.rotate q head) := by
            by_cases hr : (Box.QuarterRotation.rotate q leaf).Separated
                (Box.QuarterRotation.rotate q head)
            · exact hr
            · exact False.elim ((Box.QuarterRotation.not_separated_iff q leaf head).mp hr h)
          rw [decide_eq_true rotated, decide_eq_true h]
        · have rotated := (Box.QuarterRotation.not_separated_iff q leaf head).mpr h
          rw [decide_eq_false rotated, decide_eq_false h]
      rw [same, ih]

/-- An original leaf meets the inverse-rotated cover exactly when its rotated image meets that cover.

The inverse map acts on each original occurrence, preserving order, repeated
boxes and closed contacts. The physical cover itself is not reconstructed.
-/
theorem meetsCover_unrotate (q : Quadrant) (leaf : Box) (cover : List Box) :
    meetsCover leaf (cover.map (Box.QuarterRotation.unrotate q)) =
      meetsCover (Box.QuarterRotation.rotate q leaf) cover := by
  have restore : ∀ boxes : List Box,
      (boxes.map (Box.QuarterRotation.unrotate q)).map (Box.QuarterRotation.rotate q) = boxes := by
    intro boxes
    induction boxes with
    | nil => rfl
    | cons head tail ih =>
        change Box.QuarterRotation.rotate q (Box.QuarterRotation.unrotate q head) ::
          (tail.map (Box.QuarterRotation.unrotate q)).map (Box.QuarterRotation.rotate q) = head :: tail
        rw [Box.QuarterRotation.rotate_unrotate, ih]
  have result := meetsCover_rotate q leaf (cover.map (Box.QuarterRotation.unrotate q))
  rw [restore cover] at result
  exact result.symm

/-- Rotating each original occurrence preserves the summed box contents. -/
theorem rotatedCover_content (q : Quadrant) (cover : List Box) :
    ((cover.map (Box.QuarterRotation.rotate q)).map Box.Content.boxContent).sum =
      (cover.map Box.Content.boxContent).sum := by
  induction cover with
  | nil => rfl
  | cons head tail ih =>
      change Box.Content.boxContent (Box.QuarterRotation.rotate q head) +
        ((tail.map (Box.QuarterRotation.rotate q)).map Box.Content.boxContent).sum =
        Box.Content.boxContent head + (tail.map Box.Content.boxContent).sum
      rw [Box.QuarterRotation.content, ih]

/-- Rotating each original occurrence preserves its total enlargement coefficient. -/
theorem rotatedCover_enlargementWeight (q : Quadrant) (cover : List Box) :
    coverEnlargementWeight (cover.map (Box.QuarterRotation.rotate q)) =
      coverEnlargementWeight cover := by
  induction cover with
  | nil => rfl
  | cons head tail ih =>
      change (2 * ((Box.QuarterRotation.rotate q head).widthX +
        (Box.QuarterRotation.rotate q head).widthY) + 4) +
        coverEnlargementWeight (tail.map (Box.QuarterRotation.rotate q)) =
        (2 * (head.widthX + head.widthY) + 4) + coverEnlargementWeight tail
      rw [ih, Box.QuarterRotation.widthX, Box.QuarterRotation.widthY]
      split <;> ring1

/-- The same extra-content request selects the same margin for the rotated cover. -/
theorem rotatedCover_margin (q : Quadrant) (cover : List Box) (extra : Rational) :
    coverMargin (cover.map (Box.QuarterRotation.rotate q)) extra = coverMargin cover extra := by
  unfold coverMargin
  rw [rotatedCover_enlargementWeight]

/-- The rotated original cover has the existing enlarged-content payment with the original request.

The positive request supplies the margin and its nonnegativity. This concerns
only box contents; it does not assert a native-side crossing or physical integral.
-/
theorem rotatedCover_enlarged_content_le (q : Quadrant) (cover : List Box)
    {extra : Rational} (positive : 0 < extra) :
    ((cover.map (Box.QuarterRotation.rotate q)).map fun candidate => Box.Content.boxContent
      (candidate.enlarge (coverMargin cover extra) (coverMargin_positive cover positive).le)).sum ≤
      (cover.map Box.Content.boxContent).sum + extra := by
  have payment := coverMargin_payment cover positive
  have bound := enlargedCover_content_le (cover.map (Box.QuarterRotation.rotate q))
    (coverMargin cover extra) (coverMargin_positive cover positive).le payment.1
  rw [rotatedCover_content, rotatedCover_enlargementWeight] at bound
  exact bound.trans (Arithmetic.add_le_add_direct (le_refl _) payment.2)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
