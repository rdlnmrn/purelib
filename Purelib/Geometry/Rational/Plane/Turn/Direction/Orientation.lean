module

public import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Orientation under same-parameter direction composition

Left composition rescales the original determinant by the positive pair norm
and the two actual L1 normalization factors. This exact relation preserves
oriented sector signs on the original directed rays.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Direction

open Purelib.Algebra.Quadratic
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {parameter : Rational}

/-- The original determinant scale of left composition with one retained direction. -/
@[expose] def rotationScale (base left right : Direction parameter) : Rational :=
  (base.value * left.value).l1Norm⁻¹ * (base.value * right.value).l1Norm⁻¹ * base.value.norm

/-- The exact determinant scale of same-positive-parameter left composition is positive. -/
theorem rotationScale_pos (positive : 0 < parameter) (base left right : Direction parameter) :
    0 < rotationScale base left right := by
  have first := Pair.mul_ne_zero_of_pos_parameter positive _ _ base.nonzero left.nonzero
  have second := Pair.mul_ne_zero_of_pos_parameter positive _ _ base.nonzero right.nonzero
  exact Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (Field.inv_pos_direct (Pair.l1Norm_pos _ first))
      (Field.inv_pos_direct (Pair.l1Norm_pos _ second))) (Pair.norm_pos positive _ base.nonzero)

/-- Left composition multiplies the actual determinant by its retained positive normalization scale. -/
theorem cross_multiply_left (positive : 0 < parameter) (base left right : Direction parameter) :
    cross (multiply positive base left) (multiply positive base right) =
      rotationScale base left right * cross left right := by
  change
    ((base.value * left.value).l1Norm⁻¹ * (base.value * left.value).re) *
        ((base.value * right.value).l1Norm⁻¹ * (base.value * right.value).im) -
      ((base.value * left.value).l1Norm⁻¹ * (base.value * left.value).im) *
        ((base.value * right.value).l1Norm⁻¹ * (base.value * right.value).re) = _
  rewrite [Pair.mul_re, Pair.mul_im, Pair.mul_im, Pair.mul_re]
  unfold rotationScale cross Pair.norm
  ring1

/-- Left composition preserves and reflects positive oriented determinants. -/
theorem cross_multiply_pos_iff (positive : 0 < parameter) (base left right : Direction parameter) :
    0 < cross (multiply positive base left) (multiply positive base right) ↔ 0 < cross left right := by
  constructor
  · intro rotated
    rewrite [cross_multiply_left] at rotated
    exact Arithmetic.pos_of_mul_pos_right_direct rotated (rotationScale_pos positive base left right).le
  · intro original
    rewrite [cross_multiply_left]
    exact Arithmetic.mul_pos_direct (rotationScale_pos positive base left right) original

/-- Left composition preserves and reflects coincident or antipodal determinant zero. -/
theorem cross_multiply_zero_iff (positive : 0 < parameter) (base left right : Direction parameter) :
    cross (multiply positive base left) (multiply positive base right) = 0 ↔ cross left right = 0 := by
  constructor
  · intro rotated
    rewrite [cross_multiply_left] at rotated
    exact ExplicitField.eq_zero_of_mul_eq_zero_left
      (rotationScale_pos positive base left right).ne' rotated
  · intro original
    rewrite [cross_multiply_left, original, mul_zero]
    rfl

/-- Left multiplication by the same original normalized direction preserves the relative endpoint direction.

Both actual projected products retain the same supplied base, source and
target directions. Cancellation in their original positive parameter gives
the original conjugate-product displacement, including repeated and axis rays.
-/
theorem relative_multiply_left (positive : 0 < parameter) (base left right : Direction parameter) :
    multiply positive (multiply positive base left).conjugate (multiply positive base right) =
      multiply positive left.conjugate right := by
  apply multiply_left_cancel positive (multiply positive base left)
  calc
    _ = multiply positive base right := by
      rewrite [← multiply_assoc, multiply_conjugate, one_multiply]
      rfl
    _ = multiply positive (multiply positive base left) (multiply positive left.conjugate right) := by
      rewrite [multiply_assoc, ← multiply_assoc positive left left.conjugate right, multiply_conjugate, one_multiply]
      rfl

end Purelib.Geometry.Rational.Plane.Turn.Direction
