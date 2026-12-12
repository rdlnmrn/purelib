module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Affine determinant cancellation for two complex-valued increments -/

namespace Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.Determinant

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)

/-- The squared norm of three Gaussian summands is at most four times the sum of their squared norms. -/
private theorem three_bound (a b c : Canonical) :
    normSq (a + b + c) ≤ 4 * (normSq a + normSq b + normSq c) := by
  have first := Gaussian.Norm.Bounds.normSq_add_le_two (a + b) c
  simp only [Gaussian.Norm.Basic.normSq_eq_canonical] at first
  have pair := Gaussian.Norm.Bounds.normSq_add_le_two a b
  simp only [Gaussian.Norm.Basic.normSq_eq_canonical] at pair
  have second := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_right_direct pair (normSq c))
    (by decide : (0 : Rational) ≤ 2)
  have extra := Arithmetic.mul_nonneg_direct
    (by decide : (0 : Rational) ≤ 2) (normSq_nonneg c)
  exact (first.trans second).trans
    (Arithmetic.le_of_sub_nonneg_direct (by
      have equal : 4 * (normSq a + normSq b + normSq c) -
          2 * (2 * (normSq a + normSq b) + normSq c) = 2 * normSq c := by ring1
      rw [equal]
      exact extra))

/-- Multiply two separated squared-norm bounds while retaining their two independent coefficient factors. -/
private theorem product_bound {x y : Canonical} {s t a b : Rational}
    (first : normSq x ≤ s * a) (last : normSq y ≤ t * b) :
    normSq (x * y) ≤ s * t * (a * b) := by
  rw [normSq_mul]
  exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct first (normSq_nonneg
    y)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct last ((normSq_nonneg
      x).trans first))).trans_eq
    (by ring1)

/-- Bound the determinant of two approximate multiples of the same pair of increments.

The exact affine determinant cancels. All remaining terms contain an actual approximation error, giving sixteen times
the two mixed affine-error products and the error product. -/
public theorem bilinearDeterminant_bound (a b u v x y p q : Canonical) (s t A B E F : Rational)
    (au : normSq (a * u) ≤ s * A) (av : normSq (a * v) ≤ s * B)
    (bu : normSq (b * u) ≤ t * A) (bv : normSq (b * v) ≤ t * B)
    (xe : normSq (x - a * u) ≤ s * E) (yf : normSq (y - a * v) ≤ s * F)
    (pg : normSq (p - b * u) ≤ t * E) (qh : normSq (q - b * v) ≤ t * F) :
    normSq (x * q - y * p) ≤ s * t * (16 * (A * F + B * E + E * F)) := by
  let e := x - a * u
  let f := y - a * v
  let g := p - b * u
  let h := q - b * v
  have decomposition : x * q - y * p =
      ((a * u) * h + e * (b * v) + e * h) -
        ((a * v) * g + f * (b * u) + f * g) := by
    dsimp only [e, f, g, h]
    ring1
  have first := three_bound ((a * u) * h) (e * (b * v)) (e * h)
  have last := three_bound ((a * v) * g) (f * (b * u)) (f * g)
  have firstTerms := add_le_add (add_le_add (product_bound au qh) (product_bound xe bv)) (product_bound xe qh)
  have lastTerms := add_le_add (add_le_add (product_bound av pg) (product_bound yf bu)) (product_bound yf pg)
  have firstPaid := first.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct firstTerms
    (by decide : (0 : Rational) ≤ 4))
  have lastPaid := last.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct lastTerms
    (by decide : (0 : Rational) ≤ 4))
  rw [decomposition]
  have triangle := Gaussian.Norm.Bounds.normSq_sub_le_two
    ((a * u) * h + e * (b * v) + e * h)
    ((a * v) * g + f * (b * u) + f * g)
  simp only [Gaussian.Norm.Basic.normSq_eq_canonical] at triangle
  exact triangle.trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (add_le_add firstPaid lastPaid)
      (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1))

end Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.Determinant
