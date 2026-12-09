module
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Data.Rat

open Purelib.Geometry

/-!
# Coordinate certificates for separated boxes

Four ordered coordinate comparisons retain the first positive gap. Its
squared-distance certificate concerns the same original boxes and points.
-/

namespace Purelib.Geometry.Rational.Box

/-- Two readings in overlapping boxes differ by at most twice the sum of their squared diagonals.

The coordinatewise overlap point belongs to both original boxes, including when they meet at a single corner.
-/
public theorem normSq_sub_le_of_not_separated {left right : Box}
    (overlap : ¬ left.Separated right) {x y : Data.Gaussian.Basic.Canonical}
    (hx : left.Contains x) (hy : right.Contains y) :
    Basic.normSq (x - y) ≤ 2 * (left.diagonalSq + right.diagonalSq) := by
  have common := contains_overlapPoint_of_not_separated overlap
  exact (Data.Gaussian.Norm.Bounds.normSq_sub_le_via x (overlapPoint left right) y).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
      (left.normSq_sub_le_diagonalSq hx common.1) (right.normSq_sub_le_diagonalSq common.2 hy)) (by decide))

/-- Two overlapping boxes with squared diagonals below a quarter of the target compare all their points. -/
public theorem normSq_sub_lt_of_paid_overlap {left right : Box}
    (overlap : ¬ left.Separated right) {x y : Data.Gaussian.Basic.Canonical}
    (hx : left.Contains x) (hy : right.Contains y) {target : Fraction.Rational}
    (hl : left.diagonalSq < target / 4) (hr : right.diagonalSq < target / 4) :
    Basic.normSq (x - y) < target :=
  (normSq_sub_le_of_not_separated overlap hx hy).trans_lt
    ((Arithmetic.mul_lt_mul_of_pos_left_direct (by decide) (Arithmetic.add_lt_add_direct hl hr)).trans_eq (by
      rw [Data.Rat.Bounds.Quarter.two_quarters target, Fraction.Field.mul_comm]
      exact Data.Rat.Bounds.Quarter.half_mul_two target))

/-- A positive coordinate gap with a uniform squared-distance certificate.

The original two boxes index the gap and its lower bound. Every displayed
point in each box satisfies the same squared-gap comparison. -/
public structure SeparationCertificate (left right : Box) where
  /-- The displayed rational coordinate separation. -/ gap : Fraction.Rational
  /-- The retained separation gap is strictly positive. -/ positive : 0 < gap
  /-- Every pair of points in the two original boxes has squared distance at least the squared retained gap. -/ lower :
    ∀ {leftPoint rightPoint : Data.Gaussian.Basic.Canonical},
    left.Contains leftPoint → right.Contains rightPoint →
      gap ^ 2 ≤ Basic.normSq (leftPoint - rightPoint)

constructive_injectivity SeparationCertificate

/-- A nonnegative real-coordinate gap bounds squared Gaussian distance.

The supplied gap is bounded by the ordered real-coordinate difference of the
two points. Its square is therefore bounded by their complete squared distance. -/
private theorem forwardRealGapLower
    {gap : Fraction.Rational} (gapNonnegative : 0 ≤ gap)
    {leftPoint rightPoint : Data.Gaussian.Basic.Canonical}
    (gapLe : gap ≤ rightPoint.re - leftPoint.re) :
    gap ^ 2 ≤ Basic.normSq (leftPoint - rightPoint) := by
  have squares := Arithmetic.pow_le_pow_direct
    gapNonnegative gapLe 2
  calc
    gap ^ 2 ≤ (rightPoint.re - leftPoint.re) ^ 2 := squares
    _ = (leftPoint.re - rightPoint.re) ^ 2 := by ring1
    _ = (leftPoint.re - rightPoint.re) ^ 2 + 0 := by ring1
    _ ≤ Basic.normSq (leftPoint - rightPoint) :=
      add_le_add (le_refl _)
        (Arithmetic.sq_nonneg_direct
          (leftPoint.im - rightPoint.im))

/-- A nonnegative imaginary-coordinate gap bounds squared Gaussian distance.

The supplied gap is bounded by the ordered imaginary-coordinate difference of
the two points. Its square is bounded by their complete squared distance. -/
private theorem forwardImaginaryGapLower
    {gap : Fraction.Rational} (gapNonnegative : 0 ≤ gap)
    {leftPoint rightPoint : Data.Gaussian.Basic.Canonical}
    (gapLe : gap ≤ rightPoint.im - leftPoint.im) :
    gap ^ 2 ≤ Basic.normSq (leftPoint - rightPoint) := by
  have squares := Arithmetic.pow_le_pow_direct
    gapNonnegative gapLe 2
  calc
    gap ^ 2 ≤ (rightPoint.im - leftPoint.im) ^ 2 := squares
    _ = (leftPoint.im - rightPoint.im) ^ 2 := by ring1
    _ = 0 + (leftPoint.im - rightPoint.im) ^ 2 := by ring1
    _ ≤ Basic.normSq (leftPoint - rightPoint) :=
      add_le_add
        (Arithmetic.sq_nonneg_direct
          (leftPoint.re - rightPoint.re))
        (le_refl _)

/-- Return the first certified positive coordinate gap between two boxes.

The original ordered comparisons test left, right, below and above separation.
A successful branch retains its computed gap and uniform squared-distance
certificate; failure retains the original absent result. -/
@[expose] public def separationCertificate? (left right : Box) :
    Option (SeparationCertificate left right) := by
  if leftOf : left.xUpper < right.xLower then
    let gap := right.xLower - left.xUpper
    exact some
      { gap := gap
        positive := Arithmetic.sub_pos_direct leftOf
        lower := by
          intro leftPoint rightPoint leftInside rightInside
          have gapLe : gap ≤ rightPoint.re - leftPoint.re :=
            Arithmetic.sub_le_sub_direct rightInside.1 leftInside.2.1
          exact forwardRealGapLower
            (Arithmetic.sub_pos_direct leftOf).le gapLe }
  else if rightOf : right.xUpper < left.xLower then
    let gap := left.xLower - right.xUpper
    exact some
      { gap := gap
        positive := Arithmetic.sub_pos_direct rightOf
        lower := by
          intro leftPoint rightPoint leftInside rightInside
          have gapLe : gap ≤ leftPoint.re - rightPoint.re :=
            Arithmetic.sub_le_sub_direct leftInside.1 rightInside.2.1
          have reverse := forwardRealGapLower
            (Arithmetic.sub_pos_direct rightOf).le
            (leftPoint := rightPoint) (rightPoint := leftPoint) gapLe
          calc
            gap ^ 2 ≤ Basic.normSq (rightPoint - leftPoint) := reverse
            _ = Basic.normSq (leftPoint - rightPoint) := by
              simp only [Basic.normSq, Data.Gaussian.Basic.sub_re,
                Data.Gaussian.Basic.sub_im]
              ring1 }
  else if below : left.yUpper < right.yLower then
    let gap := right.yLower - left.yUpper
    exact some
      { gap := gap
        positive := Arithmetic.sub_pos_direct below
        lower := by
          intro leftPoint rightPoint leftInside rightInside
          have gapLe : gap ≤ rightPoint.im - leftPoint.im :=
            Arithmetic.sub_le_sub_direct rightInside.2.2.1 leftInside.2.2.2
          exact forwardImaginaryGapLower
            (Arithmetic.sub_pos_direct below).le gapLe }
  else if above : right.yUpper < left.yLower then
    let gap := left.yLower - right.yUpper
    exact some
      { gap := gap
        positive := Arithmetic.sub_pos_direct above
        lower := by
          intro leftPoint rightPoint leftInside rightInside
          have gapLe : gap ≤ leftPoint.im - rightPoint.im :=
            Arithmetic.sub_le_sub_direct leftInside.2.2.1 rightInside.2.2.2
          have reverse := forwardImaginaryGapLower
            (Arithmetic.sub_pos_direct above).le
            (leftPoint := rightPoint) (rightPoint := leftPoint) gapLe
          calc
            gap ^ 2 ≤ Basic.normSq (rightPoint - leftPoint) := reverse
            _ = Basic.normSq (leftPoint - rightPoint) := by
              simp only [Basic.normSq, Data.Gaussian.Basic.sub_re,
                Data.Gaussian.Basic.sub_im]
              ring1 }
  else
    exact none

/-- A coordinate-separation witness makes the finite gap search successful.

The original four comparisons test the same two boxes. If all four tests fail,
each alternative of the supplied separation witness is excluded directly. -/
public theorem separationCertificate?_ne_none
    {left right : Box} (separated : left.Separated right) :
    separationCertificate? left right ≠ none := by
  unfold separationCertificate?
  by_cases leftOf : left.xUpper < right.xLower
  · rewrite [dite_eq_left leftOf]
    exact Option.some_ne_none _
  · rewrite [dite_eq_right leftOf]
    by_cases rightOf : right.xUpper < left.xLower
    · rewrite [dite_eq_left rightOf]
      exact Option.some_ne_none _
    · rewrite [dite_eq_right rightOf]
      by_cases below : left.yUpper < right.yLower
      · rewrite [dite_eq_left below]
        exact Option.some_ne_none _
      · rewrite [dite_eq_right below]
        by_cases above : right.yUpper < left.yLower
        · rewrite [dite_eq_left above]
          exact Option.some_ne_none _
        · rcases separated with positive | positive | positive | positive
          · exact (leftOf positive).elim
          · exact (rightOf positive).elim
          · exact (below positive).elim
          · exact (above positive).elim

/-- Retain the computed separation certificate for two certified separated boxes.

The finite comparison procedure supplies the original gap and quantitative
witness. The separation proof only eliminates its impossible absent branch;
it selects no replacement gap or point. -/
@[expose] public def separationCertificate
    {left right : Box} (separated : left.Separated right) :
    SeparationCertificate left right :=
  match found : separationCertificate? left right with
  | some certificate => certificate
  | none => False.elim (separationCertificate?_ne_none separated found)

end Purelib.Geometry.Rational.Box
