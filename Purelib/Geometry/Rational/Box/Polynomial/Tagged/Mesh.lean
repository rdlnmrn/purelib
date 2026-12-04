module

meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Tactic.Ring

/-!
# Tagged rectangular cut meshes

A finite cut tree retains every child box and tag. Its signed reading sums
actual source values, while exact moment and content additivity propagate
local variation payments through the original cuts.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- A finite tree of genuine coordinate cuts with an original tag at every leaf. -/
inductive Mesh : Box → Type where
  /-- A single retained tagged box. -/
  | leaf {box : Box} (tag : Tagged box) : Mesh box
  /-- A vertical cut retains its two ordered child meshes. -/
  | vertical {box : Box} (cut : Rational) (inside : box.xLower ≤ cut ∧ cut ≤ box.xUpper)
      (left : Mesh (box.verticalLeft cut inside)) (right : Mesh (box.verticalRight cut inside)) : Mesh box
  /-- A horizontal cut retains its two ordered child meshes. -/
  | horizontal {box : Box} (cut : Rational) (inside : box.yLower ≤ cut ∧ cut ≤ box.yUpper)
      (lower : Mesh (box.horizontalLower cut inside)) (upper : Mesh (box.horizontalUpper cut inside)) : Mesh box

constructive_injectivity Mesh

namespace Mesh

/-- Sum the exact signed source readings at the original leaf tags in tree order. -/
@[expose] def reading {box : Box} (mesh : Mesh box) (source : Canonical → Rational) : Rational :=
  match mesh with
  | .leaf tag => tag.reading source
  | .vertical _ _ left right => left.reading source + right.reading source
  | .horizontal _ _ lower upper => lower.reading source + upper.reading source

/-- Equal in-box evaluations read the same original mesh, including its original boundary tags. -/
theorem reading_congr {box : Box} (mesh : Mesh box) (first last : Canonical → Rational)
    (same : ∀ tag, box.Contains tag → first tag = last tag) :
    mesh.reading first = mesh.reading last := by
  induction mesh with
  | leaf tag =>
    exact congrArg (· * Box.Content.boxContent _) (same tag.point tag.inside)
  | vertical cut inside left right leftIH rightIH =>
    exact congrArg₂ (· + ·)
      (leftIH fun tag member => same tag ((Box.verticalLeft_refines _ cut inside).contains member))
      (rightIH fun tag member => same tag ((Box.verticalRight_refines _ cut inside).contains member))
  | horizontal cut inside lower upper lowerIH upperIH =>
    exact congrArg₂ (· + ·)
      (lowerIH fun tag member => same tag ((Box.horizontalLower_refines _ cut inside).contains member))
      (upperIH fun tag member => same tag ((Box.horizontalUpper_refines _ cut inside).contains member))

/-- Pay a pointwise discrepancy with the original content weights of the same tagged mesh.

Each source uses the mesh's retained tags and signed values. Exact content
additivity propagates a uniform bound without changing the spatial mesh.
-/
theorem reading_sub_le {box : Box} (mesh : Mesh box) (first last : Canonical → Rational)
    {error : Rational} (close : ∀ tag, box.Contains tag → Fraction.abs (first tag - last tag) ≤ error) :
    Fraction.abs (mesh.reading first - mesh.reading last) ≤ Box.Content.boxContent box * error := by
  have combine (firstLeft firstRight lastLeft lastRight leftContent rightContent whole : Rational)
      (same : leftContent + rightContent = whole)
      (leftPaid : Fraction.abs (firstLeft - lastLeft) ≤ leftContent * error)
      (rightPaid : Fraction.abs (firstRight - lastRight) ≤ rightContent * error) :
      Fraction.abs ((firstLeft + firstRight) - (lastLeft + lastRight)) ≤ whole * error := by
    have split : (firstLeft + firstRight) - (lastLeft + lastRight) =
        (firstLeft - lastLeft) + (firstRight - lastRight) := by ring1
    rw [split]
    calc
      _ ≤ Fraction.abs (firstLeft - lastLeft) + Fraction.abs (firstRight - lastRight) :=
        Bounds.Abs.abs_add_le_direct _ _
      _ ≤ leftContent * error + rightContent * error := Arithmetic.add_le_add_direct leftPaid rightPaid
      _ = (leftContent + rightContent) * error := by ring1
      _ = _ := congrArg (· * error) same
  induction mesh with
  | @leaf box tag =>
    have split : tag.reading first - tag.reading last =
        (first tag.point - last tag.point) * Box.Content.boxContent box := by
      unfold Tagged.reading
      ring1
    change Fraction.abs (tag.reading first - tag.reading last) ≤ _
    rw [split, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative (Box.Content.boxContent_nonneg box)]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct (close tag.point tag.inside)
      (Box.Content.boxContent_nonneg box)).trans_eq (Fraction.Field.mul_comm _ _)
  | @vertical box cut inside left right leftIH rightIH =>
    exact combine _ _ _ _ _ _ _ (Box.Content.vertical_content_add box cut inside)
      (leftIH fun point found => close point ((box.verticalLeft_refines cut inside).contains found))
      (rightIH fun point found => close point ((box.verticalRight_refines cut inside).contains found))
  | @horizontal box cut inside lower upper lowerIH upperIH =>
    exact combine _ _ _ _ _ _ _ (Box.Content.horizontal_content_add box cut inside)
      (lowerIH fun point found => close point ((box.horizontalLower_refines cut inside).contains found))
      (upperIH fun point found => close point ((box.horizontalUpper_refines cut inside).contains found))

/-- The source has the stated genuine pointwise residual and local tag variation on every leaf. -/
@[expose] def Paid {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (polynomial : Sparse Rational 2) (residualBound variationBound : Rational) : Prop :=
  match mesh with
  | .leaf tag =>
      (∀ point : Canonical, box.Contains point →
        (source point - polynomial.eval
          (fun component => if component.val = 0 then point.re else point.im)) ^ 2 ≤ residualBound) ∧
      (∀ point : Canonical, box.Contains point → (source point - source tag.point) ^ 2 ≤ variationBound)
  | .vertical _ _ left right => left.Paid source polynomial residualBound variationBound ∧
      right.Paid source polynomial residualBound variationBound
  | .horizontal _ _ lower upper => lower.Paid source polynomial residualBound variationBound ∧
      upper.Paid source polynomial residualBound variationBound

/-- The original tagged sum and exact polynomial moment have a finite area-scaled signed error.

Every leaf uses its own tag and actual box. The displayed scalar payment
bounds the separate residual and variation allowances, and exact moment
and content additivity combine both branches without identifying readings.
-/
theorem moment_error_bounds {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (polynomial : Sparse Rational 2) (residualBound variationBound radius : Rational)
    (radiusNonnegative : 0 ≤ radius)
    (payment : 8 * (residualBound + variationBound) ≤ radius ^ 2)
    (paid : mesh.Paid source polynomial residualBound variationBound) :
    -(radius * Box.Content.boxContent box) ≤ Sparse.rectangleIntegral box polynomial - mesh.reading source ∧
      Sparse.rectangleIntegral box polynomial - mesh.reading source ≤ radius * Box.Content.boxContent box := by
  induction mesh with
  | @leaf leafBox tag =>
      have localBound := tag.moment_error_sq_le source polynomial residualBound variationBound paid.1 paid.2
      have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct payment
        (Arithmetic.sq_nonneg_direct (Box.Content.boxContent leafBox))
      have squareBound : (Sparse.rectangleIntegral leafBox polynomial - tag.reading source) ^ 2 ≤
          (radius * Box.Content.boxContent leafBox) ^ 2 := by
        calc
          _ ≤ _ := localBound
          _ ≤ _ := scaled
          _ = _ := by ring1
      exact Bounds.Square.signed_bounds_of_sq_le_sq
        (Arithmetic.mul_nonneg_direct radiusNonnegative (Box.Content.boxContent_nonneg _)) squareBound
  | @vertical box cut inside left right leftIH rightIH =>
      have first := leftIH paid.1
      have second := rightIH paid.2
      have lower := Arithmetic.add_le_add_direct first.1 second.1
      have upper := Arithmetic.add_le_add_direct first.2 second.2
      rewrite [Sparse.rectangleIntegral_vertical box cut inside polynomial]
      change -(radius * Box.Content.boxContent box) ≤
          (Sparse.rectangleIntegral _ polynomial + Sparse.rectangleIntegral _ polynomial) -
            (left.reading source + right.reading source) ∧
          (Sparse.rectangleIntegral _ polynomial + Sparse.rectangleIntegral _ polynomial) -
            (left.reading source + right.reading source) ≤ radius * Box.Content.boxContent box
      have area := Box.Content.vertical_content_add box cut inside
      constructor
      · calc
          _ = -(radius * Box.Content.boxContent _) + -(radius * Box.Content.boxContent _) := by rw [← area]; ring1
          _ ≤ _ := lower
          _ = _ := by ring1
      · calc
          _ = (Sparse.rectangleIntegral _ polynomial - left.reading source) +
              (Sparse.rectangleIntegral _ polynomial - right.reading source) := by ring1
          _ ≤ _ := upper
          _ = _ := by rw [← area]; ring1
  | @horizontal box cut inside lower upper lowerIH upperIH =>
      have first := lowerIH paid.1
      have second := upperIH paid.2
      have low := Arithmetic.add_le_add_direct first.1 second.1
      have high := Arithmetic.add_le_add_direct first.2 second.2
      rewrite [Sparse.rectangleIntegral_horizontal box cut inside polynomial]
      change -(radius * Box.Content.boxContent box) ≤
          (Sparse.rectangleIntegral _ polynomial + Sparse.rectangleIntegral _ polynomial) -
            (lower.reading source + upper.reading source) ∧
          (Sparse.rectangleIntegral _ polynomial + Sparse.rectangleIntegral _ polynomial) -
            (lower.reading source + upper.reading source) ≤ radius * Box.Content.boxContent box
      have area := Box.Content.horizontal_content_add box cut inside
      constructor
      · calc
          _ = -(radius * Box.Content.boxContent _) + -(radius * Box.Content.boxContent _) := by rw [← area]; ring1
          _ ≤ _ := low
          _ = _ := by ring1
      · calc
          _ = (Sparse.rectangleIntegral _ polynomial - lower.reading source) +
              (Sparse.rectangleIntegral _ polynomial - upper.reading source) := by ring1
          _ ≤ _ := high
          _ = _ := by rw [← area]; ring1

end Mesh
end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged

end
