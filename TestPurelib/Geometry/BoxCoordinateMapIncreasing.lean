module

import Purelib.Geometry.Rational.Box.CoordinateMap

/-! The actual increasing chart has a finite-cell secant distinct from its tag Jacobian. -/

namespace TestPurelib.Geometry.BoxCoordinateMapIncreasing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Polynomial.Multivariate (Sparse)

/-- The actual separated fractional chart with a positive ordinate. -/
private def chart : RationalMap :=
  ⟨⟨Sparse.add (Sparse.mul (Sparse.constant 1) (Sparse.atom 0)) (Sparse.constant 0),
      Sparse.add (Sparse.mul (Sparse.constant 1) (Sparse.atom 0)) (Sparse.constant 1)⟩,
    ⟨Sparse.add (Sparse.mul (Sparse.constant 1) (Sparse.atom 1)) (Sparse.constant 0),
      Sparse.constant 1⟩⟩

/-- The original closed unit square. -/
private def source : Box := ⟨0, 1, 0, 1, by decide, by decide⟩
/-- The lower source corner used for the Jacobian reading. -/
private def tag : Canonical := ⟨0, 0⟩
/-- The genuine derivative and determinant caches of the same chart. -/
private def expressions := RationalMap.Expressions.ofMap chart

/-- The endpoint image of the original unit square. -/
private def image : Box :=
  source.mapCoordinatesIncreasing (fun x => (chart.eval ⟨x, 0⟩).x)
    (fun y => (chart.eval ⟨0, y⟩).y) (by decide) (by decide)

/-- The original image has the actual positive ordinate endpoints. -/
example : image.yLower = 0 ∧ image.yUpper = 1 := by decide

/-- The exact image content uses the actual two endpoint denominators. -/
example : Content.boxContent image = Content.boxContent source * (1 / 2) := by
  have result := mapCoordinatesIncreasing_fractional_content (map := chart) 1 0 1 1 0 1
    rfl rfl rfl rfl source image (by decide) (by decide) rfl (by decide) (by decide)
  exact result.trans (by decide)

/-- The sampled signed Jacobian is one, unlike the finite endpoint secant one half. -/
example : expressions.determinant.eval (Point.environment ⟨tag.re, tag.im⟩) = 1 ∧
    (1 : Rational) / 2 ≠ expressions.determinant.eval (Point.environment ⟨tag.re, tag.im⟩) := by
  have actual := mapCoordinates_fractional_jacobian (map := chart) 1 0 1 1 0 (-1)
    rfl rfl (by
      have positive : -(-(1 : Rational)) = 1 := by decide
      rewrite [positive]
      rfl) rfl expressions ⟨tag.re, tag.im⟩ (by decide)
  have value : expressions.determinant.eval (Point.environment ⟨tag.re, tag.im⟩) = 1 :=
    actual.trans (by decide)
  exact ⟨value, by rewrite [value]; decide⟩

/-- The paid error compares the same actual image and the same expression cache. -/
example : -(Content.boxContent source * (2 * source.widthX)) ≤
      Content.boxContent image - Content.boxContent source *
        expressions.determinant.eval (Point.environment ⟨tag.re, tag.im⟩) ∧
    Content.boxContent image - Content.boxContent source *
        expressions.determinant.eval (Point.environment ⟨tag.re, tag.im⟩) ≤
      Content.boxContent source * (2 * source.widthX) := by
  have result := mapCoordinatesIncreasing_fractional_weight_error (map := chart) 1 0 1 1 0 1
    rfl rfl rfl rfl expressions source image (by decide) (by decide) rfl tag (by decide)
    1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact result

/-- A source cell with coincident horizontal endpoints. -/
private def verticalCell : Box := ⟨0, 0, 0, 1, by decide, by decide⟩
/-- The actual endpoint image of the zero-width cell. -/
private def verticalImage : Box :=
  verticalCell.mapCoordinatesIncreasing (fun x => (chart.eval ⟨x, 0⟩).x)
    (fun y => (chart.eval ⟨0, y⟩).y) (by decide) (by decide)

/-- A zero-width source still has its exact image content without width cancellation. -/
example : Content.boxContent verticalImage = Content.boxContent verticalCell * 1 := by
  have result := mapCoordinatesIncreasing_fractional_content (map := chart) 1 0 1 1 0 1
    rfl rfl rfl rfl verticalCell verticalImage (by decide) (by decide) rfl (by decide) (by decide)
  exact result.trans (by decide)

end TestPurelib.Geometry.BoxCoordinateMapIncreasing
