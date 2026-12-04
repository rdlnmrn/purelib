module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Area
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite bounds for cap-map chord polygons

The comparison retains the original preparation, expression bank and endpoints.
It concerns the corner chord polygon, not the curved cap image.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.RationalFunctions.Curve.RationalCurve

variable {boundaries : Boundaries} {index : Quadrant}

/-- At coincident scale and time endpoints the actual discrepancy coefficient vanishes. -/
theorem rectangle_discrepancy_coefficient_diagonal (a c : Rational) :
    rectangleDiscrepancyCoefficient a a c c = 0 := by
  dsimp only [rectangleDiscrepancyCoefficient]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Clearing the original positive circle denominators exhibits both endpoint differences. -/
theorem rectangle_discrepancy_coefficient_widths (a b c d : Rational) :
    rectangleDiscrepancyCoefficient a b c d =
      (2 * c * ((b - a) * d * (c ^ 2 + 1) +
        2 * a * (d - c) * (1 - c * d))) /
        ((c ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1)) := by
  have hc := Purelib.RationalFunctions.Curve.Canonical.Circle.denominator_real_nonzero c
  have hd := Purelib.RationalFunctions.Curve.Canonical.Circle.denominator_real_nonzero d
  have hcCancel := Fraction.Field.mul_inv_cancel (c ^ 2 + 1) hc
  have hdCancel := Fraction.Field.mul_inv_cancel (d ^ 2 + 1) hd
  have denominatorNonzero := Fraction.Field.mul_ne_zero_direct
    (Fraction.Field.mul_ne_zero_direct hc hc) hd
  apply Fraction.Field.mul_right_cancel_of_ne denominatorNonzero
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ denominatorNonzero]
  dsimp only [rectangleDiscrepancyCoefficient]
  simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  calc
    _ = (2 * (a + b) * c * d * (c ^ 2 + 1)) *
          ((c ^ 2 + 1) * (c ^ 2 + 1)⁻¹) * ((d ^ 2 + 1) * (d ^ 2 + 1)⁻¹) -
        (a * (4 * c ^ 2) * (d ^ 2 + 1)) *
          ((c ^ 2 + 1) * (c ^ 2 + 1)⁻¹) * ((c ^ 2 + 1) * (c ^ 2 + 1)⁻¹) := by ring1
    _ = _ := by rewrite [hcCancel, hdCancel]; ring1

/-- The actual coefficient is bounded by four times the sum of the ordered rectangle widths.

Both parameter intervals lie in the closed unit interval. The estimate uses
the cleared original denominators, each at least one, and includes collapsed sides. -/
theorem rectangle_discrepancy_coefficient_le (a b c d : Rational)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    Fraction.abs (rectangleDiscrepancyCoefficient a b c d) ≤
      4 * ((b - a) + (d - c)) := by
  have ha1 : a ≤ 1 := hab.trans hb
  have hc1 : c ≤ 1 := hcd.trans hd
  have hd0 : 0 ≤ d := hc.trans hcd
  have ht : 0 ≤ b - a := Arithmetic.sub_nonneg_direct hab
  have hu : 0 ≤ d - c := Arithmetic.sub_nonneg_direct hcd
  have hcd0 : 0 ≤ c * d := Arithmetic.mul_nonneg_direct hc hd0
  have hcd1 : c * d ≤ 1 := by
    have h := Arithmetic.mul_le_mul_direct hc1 hd hd0 (by decide : (0 : Rational) ≤ 1)
    calc
      c * d ≤ 1 * 1 := h
      _ = 1 := by ring1
  have hx0 : 0 ≤ 1 - c * d := Arithmetic.sub_nonneg_direct hcd1
  have hx1 : 1 - c * d ≤ 1 := by
    have h := Arithmetic.sub_le_sub_left_direct hcd0 1
    calc
      1 - c * d ≤ 1 - 0 := h
      _ = 1 := by ring1
  have hcSq : c ^ 2 ≤ 1 := by
    have h := Arithmetic.pow_le_pow_direct hc hc1 2
    calc
      c ^ 2 ≤ (1 : Rational) ^ 2 := h
      _ = 1 := by ring1
  have hcDen1 : 1 ≤ c ^ 2 + 1 := by
    have h := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct c) (Fraction.Order.Basic.le_refl (1 : Rational))
    calc
      1 = 0 + 1 := by ring1
      _ ≤ c ^ 2 + 1 := h
  have hdDen1 : 1 ≤ d ^ 2 + 1 := by
    have h := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct d) (Fraction.Order.Basic.le_refl (1 : Rational))
    calc
      1 = 0 + 1 := by ring1
      _ ≤ d ^ 2 + 1 := h
  have hcDen2 : c ^ 2 + 1 ≤ 2 := by
    have h := Arithmetic.add_le_add_direct hcSq (Fraction.Order.Basic.le_refl (1 : Rational))
    calc
      c ^ 2 + 1 ≤ 1 + 1 := h
      _ = 2 := by ring1
  have denominator1 : 1 ≤ (c ^ 2 + 1) * (c ^ 2 + 1) * (d ^ 2 + 1) := by
    have h1 := Arithmetic.mul_le_mul_direct hcDen1 hcDen1 (by decide : (0 : Rational) ≤ 1)
      ((by decide : (0 : Rational) ≤ 1).trans hcDen1)
    have h2 := Arithmetic.mul_le_mul_direct h1 hdDen1 (by decide : (0 : Rational) ≤ 1)
      ((by decide : (0 : Rational) ≤ 1 * 1).trans h1)
    calc
      1 = 1 * 1 * 1 := by ring1
      _ ≤ _ := h2
  have firstBound : (b - a) * d * (c ^ 2 + 1) ≤ 2 * (b - a) := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hd ht
    have h2 := Arithmetic.mul_le_mul_direct h1 hcDen2
      ((by decide : (0 : Rational) ≤ 1).trans hcDen1)
      (Arithmetic.mul_nonneg_direct ht (by decide : (0 : Rational) ≤ 1))
    calc
      (b - a) * d * (c ^ 2 + 1) ≤ ((b - a) * 1) * 2 := h2
      _ = 2 * (b - a) := by ring1
  have secondBound : 2 * a * (d - c) * (1 - c * d) ≤ 2 * (d - c) := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct ha1 hu
    have h2 := Arithmetic.mul_le_mul_direct h1 hx1 hx0
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 1) hu)
    have h3 := Arithmetic.mul_le_mul_of_nonneg_left_direct h2 (by decide : (0 : Rational) ≤ 2)
    calc
      2 * a * (d - c) * (1 - c * d) = 2 * ((a * (d - c)) * (1 - c * d)) := by ring1
      _ ≤ 2 * ((1 * (d - c)) * 1) := h3
      _ = 2 * (d - c) := by ring1
  have first0 : 0 ≤ (b - a) * d * (c ^ 2 + 1) :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct ht hd0) ((by decide : (0 : Rational) ≤ 1).trans hcDen1)
  have second0 : 0 ≤ 2 * a * (d - c) * (1 - c * d) :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) ha) hu) hx0
  have sum0 : 0 ≤ (b - a) * d * (c ^ 2 + 1) + 2 * a * (d - c) * (1 - c * d) := by
    have h := Arithmetic.add_le_add_direct first0 second0
    calc
      0 = 0 + 0 := by ring1
      _ ≤ _ := h
  have sumBound := Arithmetic.add_le_add_direct firstBound secondBound
  have numerator0 : 0 ≤ 2 * c * ((b - a) * d * (c ^ 2 + 1) + 2 * a * (d - c) * (1 - c * d)) :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) hc) sum0
  have numeratorBound : 2 * c * ((b - a) * d * (c ^ 2 + 1) + 2 * a * (d - c) * (1 - c * d)) ≤
      4 * ((b - a) + (d - c)) := by
    have h1 := Arithmetic.mul_le_mul_direct hc1 sumBound sum0 (by decide : (0 : Rational) ≤ 1)
    have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 (by decide : (0 : Rational) ≤ 2)
    calc
      2 * c * ((b - a) * d * (c ^ 2 + 1) + 2 * a * (d - c) * (1 - c * d)) =
          2 * (c * ((b - a) * d * (c ^ 2 + 1) + 2 * a * (d - c) * (1 - c * d))) := by ring1
      _ ≤ 2 * (1 * (2 * (b - a) + 2 * (d - c))) := h2
      _ = 4 * ((b - a) + (d - c)) := by ring1
  rewrite [rectangle_discrepancy_coefficient_widths]
  have quotient0 := Fraction.Order.Field.div_nonneg_direct numerator0
    ((by decide : (0 : Rational) ≤ 1).trans denominator1)
  rewrite [Bounds.Abs.abs_of_nonnegative quotient0]
  exact (Fraction.Order.Field.divide_le_self numerator0 denominator1).trans numeratorBound

/-- A supplied bound on the original coefficient pays for the actual chord-polygon discrepancy.

The nonnegative content and coefficient bound retain the original endpoints and
expression bank, including zero-width sides. -/
theorem rectangle_area_discrepancy_le_of_coefficient_le
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (expressions : RationalMap.Expressions (ofPrepared prepared)) (a b c d bound : Rational)
    (coefficientBound : Fraction.abs (rectangleDiscrepancyCoefficient a b c d) ≤ bound) :
    Fraction.abs
      (Basic.polygonSignedArea (rectangleVertices prepared a b c d) -
        expressions.determinant.eval (Point.environment ⟨a, c⟩) * ((b - a) * (d - c))) ≤
      (Fraction.abs (b - a) * Fraction.abs (d - c)) * bound := by
  rewrite [rectangle_area_discrepancy_bound]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct coefficientBound
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.abs_nonneg_direct _)
      (Arithmetic.abs_nonneg_direct _))

/-- The original chord-polygon discrepancy is paid by rectangle content times the sum of its widths.

This finite bound applies to every ordered rectangle in the unit parameter box,
including collapsed sides. It makes no assertion about the curved cap image. -/
theorem rectangle_area_discrepancy_width_bound
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (expressions : RationalMap.Expressions (ofPrepared prepared)) (a b c d : Rational)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    Fraction.abs
      (Basic.polygonSignedArea (rectangleVertices prepared a b c d) -
        expressions.determinant.eval (Point.environment ⟨a, c⟩) * ((b - a) * (d - c))) ≤
      ((b - a) * (d - c)) * (4 * ((b - a) + (d - c))) := by
  have h := rectangle_area_discrepancy_le_of_coefficient_le prepared expressions a b c d
    (4 * ((b - a) + (d - c)))
    (rectangle_discrepancy_coefficient_le a b c d ha hab hb hc hcd hd)
  rewrite [Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct hab),
    Bounds.Abs.abs_of_nonnegative (Arithmetic.sub_nonneg_direct hcd)] at h
  exact h

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
