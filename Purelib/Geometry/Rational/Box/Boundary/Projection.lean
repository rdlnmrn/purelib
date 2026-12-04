module

public import Purelib.Geometry.Rational.Box.Outside
public import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Data.Gaussian.Norm.Coordinates
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Projecting an inside point to the side selected by an outside point -/

public section

namespace Purelib.Geometry.Rational.Box.OutsideSide

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm
open Purelib.Geometry.Rational.Box.Boundary (OnBoxBoundary)

variable {box : Box} {outside : Canonical}

/-- Keep the inside point's tangential coordinate and move its normal coordinate to the selected side. -/
@[expose] def projectInside (side : OutsideSide box outside) (inside : Canonical) : Canonical :=
  match side with
  | .left _ => ⟨box.xLower, inside.im⟩
  | .right _ => ⟨box.xUpper, inside.im⟩
  | .bottom _ => ⟨inside.re, box.yLower⟩
  | .top _ => ⟨inside.re, box.yUpper⟩

/-- The projection of a contained point lies on the selected side of its original closed box. -/
theorem projectInside_boundary (side : OutsideSide box outside) {point : Canonical}
    (inside : box.Contains point) : OnBoxBoundary box (side.projectInside point) := by
  cases side
  · exact ⟨⟨le_rfl, box.x_valid, inside.2.2.1, inside.2.2.2⟩, Or.inl rfl⟩
  · exact ⟨⟨box.x_valid, le_rfl, inside.2.2.1, inside.2.2.2⟩, Or.inr (Or.inl rfl)⟩
  · exact ⟨⟨inside.1, inside.2.1, le_rfl, box.y_valid⟩, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨⟨inside.1, inside.2.1, box.y_valid, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩

/-- The square of an inside point's coordinate distance to an intervening endpoint is paid by the full gap. -/
private theorem coordinate_gap_sq_le {first middle last : Rational} (lower : first ≤ middle) (upper : middle ≤ last) :
    (last - middle) ^ 2 ≤ (last - first) ^ 2 :=
  Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct upper)
    (Arithmetic.sub_le_sub_left_direct lower last) 2

/-- The displacement to the selected boundary is at most the distance to the actual excluded point.

The same selected separating side proves that its endpoint lies between
the two original normal coordinates. The projection keeps the other
coordinate exactly.
-/
theorem projectInside_distance_sq_le (side : OutsideSide box outside) {point : Canonical}
    (inside : box.Contains point) :
    Basic.normSq (point - side.projectInside point) ≤ Basic.normSq (point - outside) := by
  cases side with
  | left less =>
    calc
      _ = (point.re - box.xLower) ^ 2 := by
        change (point.re - box.xLower) ^ 2 + (point.im - point.im) ^ 2 = _
        ring1
      _ ≤ (point.re - outside.re) ^ 2 := coordinate_gap_sq_le less.le inside.1
      _ ≤ _ := Coordinates.re_sub_sq_le_basic_normSq point outside
  | right less =>
    have order := coordinate_gap_sq_le
      (Arithmetic.neg_le_neg_direct less.le) (Arithmetic.neg_le_neg_direct inside.2.1)
    calc
      _ = (-point.re - -box.xUpper) ^ 2 := by
        change (point.re - box.xUpper) ^ 2 + (point.im - point.im) ^ 2 = _
        ring1
      _ ≤ (-point.re - -outside.re) ^ 2 := order
      _ = (point.re - outside.re) ^ 2 := by ring1
      _ ≤ _ := Coordinates.re_sub_sq_le_basic_normSq point outside
  | bottom less =>
    calc
      _ = (point.im - box.yLower) ^ 2 := by
        change (point.re - point.re) ^ 2 + (point.im - box.yLower) ^ 2 = _
        ring1
      _ ≤ (point.im - outside.im) ^ 2 := coordinate_gap_sq_le less.le inside.2.2.1
      _ ≤ _ := Coordinates.im_sub_sq_le_basic_normSq point outside
  | top less =>
    have order := coordinate_gap_sq_le
      (Arithmetic.neg_le_neg_direct less.le) (Arithmetic.neg_le_neg_direct inside.2.2.2)
    calc
      _ = (-point.im - -box.yUpper) ^ 2 := by
        change (point.re - point.re) ^ 2 + (point.im - box.yUpper) ^ 2 = _
        ring1
      _ ≤ (-point.im - -outside.im) ^ 2 := order
      _ = (point.im - outside.im) ^ 2 := by ring1
      _ ≤ _ := Coordinates.im_sub_sq_le_basic_normSq point outside

end Purelib.Geometry.Rational.Box.OutsideSide
