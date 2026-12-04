module

public import Purelib.Geometry.Plane.Point.Vector
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Sign.Products
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Quantitative coordinate pivots of original vectors

The larger actual coordinate square selects a rational half-plane. A genuine
squared displacement bound keeps nearby original vectors in that half-plane;
no normalized direction, selected root or path scan is constructed.
-/

public section

namespace Purelib.Geometry.Plane.Point.Vector.Pivot

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct two_halves)

/-- Read the selected actual coordinate of the original vector. -/
@[expose] def coordinate {K : Type*} (imaginary : Bool) (vector : Point K) : K :=
  if imaginary then vector.y else vector.x

/-- Select the larger original coordinate square, choosing the imaginary coordinate in a tie. -/
def axis (vector : Point Rational) : Bool :=
  if vector.x ^ 2 ≤ vector.y ^ 2 then true else false

/-- A vertical coordinate at least as large in square is the selected pivot. -/
theorem axis_eq_true_of_le (vector : Point Rational) (ordered : vector.x ^ 2 ≤ vector.y ^ 2) :
    axis vector = true := by
  unfold axis
  exact ite_eq_left ordered

/-- The actual vector's squared size is at most twice its selected coordinate square. -/
theorem normSq_le_twice_selected (vector : Point Rational) :
    vector.x ^ 2 + vector.y ^ 2 ≤ 2 * coordinate (axis vector) vector ^ 2 := by
  by_cases ordered : vector.x ^ 2 ≤ vector.y ^ 2
  · rewrite [axis, ite_eq_left ordered]
    change vector.x ^ 2 + vector.y ^ 2 ≤ 2 * vector.y ^ 2
    exact (Arithmetic.add_le_add_direct ordered (Basic.le_refl _)).trans_eq (by ring1)
  · rewrite [axis, ite_eq_right ordered]
    change vector.x ^ 2 + vector.y ^ 2 ≤ 2 * vector.x ^ 2
    have reverse := (Basic.le_total (vector.x ^ 2) (vector.y ^ 2)).resolve_left ordered
    exact (Arithmetic.add_le_add_direct (Basic.le_refl _) reverse).trans_eq (by ring1)

/-- Each actual coordinate displacement square is bounded by the same original full displacement square. -/
theorem coordinate_displacement_sq_le (imaginary : Bool) (center target : Point Rational) :
    (coordinate imaginary center - coordinate imaginary target) ^ 2 ≤
      (target.x - center.x) ^ 2 + (target.y - center.y) ^ 2 := by
  cases imaginary with
  | false =>
      exact (show (center.x - target.x) ^ 2 = (target.x - center.x) ^ 2 by ring1).trans_le
        (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _))
  | true =>
      exact (show (center.y - target.y) ^ 2 = (target.y - center.y) ^ 2 by ring1).trans_le
        (le_add_of_nonneg_left (Arithmetic.sq_nonneg_direct _))

/-- A true quarter-floor displacement keeps the selected original coordinate in the same strict half-plane.

The positive floor bounds the center's actual squared size. The target is
within one quarter of that floor in squared displacement, so its selected
coordinate has positive product with the same original center coordinate.
-/
theorem product_positive_of_displacement (center target : Point Rational) (lower : Rational)
    (positive : 0 < lower) (floor : lower ≤ center.x ^ 2 + center.y ^ 2)
    (near : (target.x - center.x) ^ 2 + (target.y - center.y) ^ 2 < lower / 4) :
    0 < coordinate (axis center) center * coordinate (axis center) target := by
  have quarter : lower / 4 ≤ lower / 2 := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (by decide : (1 / 4 : Rational) ≤ 1 / 2) positive.le
    exact (show lower / 4 = (1 / 4 : Rational) * lower by
      rewrite [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      ring1).trans_le
      (scaled.trans_eq (by
        rewrite [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        ring1))
  have twiceNear := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2)
    (near.trans_le quarter)
  have strict : 2 * ((target.x - center.x) ^ 2 + (target.y - center.y) ^ 2) < lower :=
    twiceNear.trans_eq ((show 2 * (lower / 2) = lower / 2 + lower / 2 by ring1).trans
      (two_halves lower))
  by_cases product : 0 < coordinate (axis center) center * coordinate (axis center) target
  · exact product
  · have separated := Bounds.Square.left_sq_le_sub_sq_of_mul_nonpos
      (Arithmetic.le_of_not_gt_direct product)
    have lowerDistance := separated.trans (coordinate_displacement_sq_le (axis center) center target)
    have doubled := Arithmetic.mul_le_mul_of_nonneg_left_direct lowerDistance
      (by decide : (0 : Rational) ≤ 2)
    exact (lt_irrefl _ ((doubled.trans_lt strict).trans_le
      (floor.trans (normSq_le_twice_selected center)))).elim

/-- A true quarter-floor displacement preserves a quarter of the original squared size.

The two coordinate square-sum bounds express the center as target plus
its actual displacement. The supplied finite floor and displacement
payment then give a lower bound for the same original target vector.
-/
theorem normSq_lower_of_displacement (center target : Point Rational) (lower : Rational)
    (floor : lower ≤ center.x ^ 2 + center.y ^ 2)
    (near : (target.x - center.x) ^ 2 + (target.y - center.y) ^ 2 ≤ lower / 4) :
    lower / 4 ≤ target.x ^ 2 + target.y ^ 2 := by
  have squares := Arithmetic.add_le_add_direct
    (Bounds.Square.add_sq_le_two (center.x - target.x) target.x)
    (Bounds.Square.add_sq_le_two (center.y - target.y) target.y)
  have centerBound : center.x ^ 2 + center.y ^ 2 ≤
      2 * ((target.x - center.x) ^ 2 + (target.y - center.y) ^ 2) +
        2 * (target.x ^ 2 + target.y ^ 2) :=
    (show _ = ((center.x - target.x) + target.x) ^ 2 +
      ((center.y - target.y) + target.y) ^ 2 by ring1).trans_le
      (squares.trans_eq (by ring1))
  have distanceBound := Arithmetic.mul_le_mul_of_nonneg_left_direct near (by decide : (0 : Rational) ≤ 2)
  have total := floor.trans (centerBound.trans
    (Arithmetic.add_le_add_direct distanceBound (Basic.le_refl _)))
  have translated := Arithmetic.add_le_add_right_direct total (-(2 * (lower / 4)))
  have halfIdentity : lower / 2 = lower + -(2 * (lower / 4)) := by
    change lower * (2 : Rational)⁻¹ = lower + -(2 * (lower * (4 : Rational)⁻¹))
    exact (congrArg (fun coefficient : Rational => lower * coefficient)
      (by decide : (2 : Rational)⁻¹ = 1 - 2 * (4 : Rational)⁻¹)).trans (by ring1)
  have halfBound : lower / 2 ≤ 2 * (target.x ^ 2 + target.y ^ 2) :=
    halfIdentity.trans_le (translated.trans_eq (by ring1))
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct halfBound (by decide : (0 : Rational) ≤ 1 / 2)
  have quarterIdentity : lower / 4 = (1 / 2 : Rational) * (lower / 2) := by
    change lower * (4 : Rational)⁻¹ = (1 / 2 : Rational) * (lower * (2 : Rational)⁻¹)
    exact (congrArg (fun coefficient : Rational => lower * coefficient)
      (by decide : (4 : Rational)⁻¹ = (1 / 2 : Rational) * (2 : Rational)⁻¹)).trans (by ring1)
  exact quarterIdentity.trans_le (paid.trans_eq
    ((show (1 / 2 : Rational) * (2 * (target.x ^ 2 + target.y ^ 2)) =
      ((1 / 2 : Rational) * 2) * (target.x ^ 2 + target.y ^ 2) by ring1).trans
        ((congrArg (fun coefficient : Rational => coefficient * (target.x ^ 2 + target.y ^ 2))
          (by decide : (1 / 2 : Rational) * 2 = 1)).trans (one_mul _))))

/-- Two original vectors in the same paid pivot neighborhood have a positive product of their selected coordinates. -/
theorem products_positive_of_displacements (center first last : Point Rational) (lower : Rational)
    (positive : 0 < lower) (floor : lower ≤ center.x ^ 2 + center.y ^ 2)
    (firstNear : (first.x - center.x) ^ 2 + (first.y - center.y) ^ 2 < lower / 4)
    (lastNear : (last.x - center.x) ^ 2 + (last.y - center.y) ^ 2 < lower / 4) :
    0 < coordinate (axis center) first * coordinate (axis center) last := by
  have firstProduct := product_positive_of_displacement center first lower positive floor firstNear
  have lastProduct := product_positive_of_displacement center last lower positive floor lastNear
  exact Sign.Products.product_pos_of_two_same
    (firstProduct.trans_eq (by ring1)) (lastProduct.trans_eq (by ring1))

end Purelib.Geometry.Plane.Point.Vector.Pivot
