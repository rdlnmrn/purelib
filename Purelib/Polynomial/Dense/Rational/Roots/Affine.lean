module

public import Purelib.Polynomial.Dense.Rational.Roots.Crossing
public import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Algebra.Binomial.Parity
import Purelib.Data.Rat.Sign.Products
import Purelib.Tactic.Ring

/-! Exact local order and crossing orientation under rational affine substitution. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Roots.FactorAt

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Sign.Basic (sign sign_mul sign_of_pos sign_of_neg)
open Purelib.Data.Rat.Sign.Products (sign_power)
open Purelib.Polynomial.Dense.Basic
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Substitution.Affine (subst subst_eval)

variable {p : CoordinatePolynomial} {a b r : Rational} (f : FactorAt p (a + b * r))

/-- Pull a local factor back by an affine map, absorbing the slope power into the cofactor.

A constant map is admissible precisely at order zero. -/
@[expose] def affine (admissible : b ≠ 0 ∨ f.order = 0) : FactorAt (subst p a b) r where
  order := f.order
  cofactor := DensePolynomial.scale (b ^ f.order) (subst f.cofactor a b)
  factor t := by
    rw [subst_eval, DensePolynomial.eval_scale, subst_eval, f.factor,
      show a + b * t - (a + b * r) = b * (t - r) by ring1, Fraction.Field.mul_pow_direct]
    rw [← mul_assoc, mul_comm (f.cofactor.eval _) (b ^ f.order)]
  regular := by
    rw [DensePolynomial.eval_scale, subst_eval]
    apply Fraction.Field.mul_ne_zero_direct _ f.regular
    rcases admissible with slope | zero
    · exact Fraction.Field.pow_ne_zero_direct _ slope _
    · rw [zero, pow_zero]
      decide

/-- A certified pullback forces the slope to be nonzero or the original order to be zero. -/
theorem affine_admissible (h : FactorAt (subst p a b) r) : b ≠ 0 ∨ f.order = 0 := by
  by_cases zero : b = 0
  · apply Or.inr
    apply f.order_zero_iff.mpr
    apply h.constant_ne_zero
    intro t
    rw [subst_eval, zero, zero_mul, zero_mul]
  · exact .inl zero

/-- Affine substitution preserves order whenever the pullback admits a local factorization. -/
theorem order_affine (h : FactorAt (subst p a b) r) : h.order = f.order :=
  h.order_eq (f.affine (f.affine_admissible h))

/-- The outgoing sign of any affine pullback acquires the slope sign to the local order. -/
theorem rightSign_affine (h : FactorAt (subst p a b) r) :
    h.rightSign = sign b ^ f.order * f.rightSign := by
  rw [(h.signs_eq (f.affine (f.affine_admissible h))).2, rightSign_eq, rightSign_eq f]
  change sign ((DensePolynomial.scale _ (subst f.cofactor a b)).eval r) = _
  rw [DensePolynomial.eval_scale, subst_eval, sign_mul, sign_power]

/-- An increasing affine parameter preserves both one-sided signs. -/
theorem signs_affine_pos (pos : 0 < b) (h : FactorAt (subst p a b) r) :
    h.leftSign = f.leftSign ∧ h.rightSign = f.rightSign := by
  rw [h.leftSign_eq, f.rightSign_affine h, f.order_affine h, f.leftSign_eq,
    sign_of_pos pos, one_pow, one_mul]
  exact ⟨rfl, rfl⟩

/-- A decreasing affine parameter exchanges the two one-sided signs, including at tangencies. -/
theorem signs_affine_neg (neg : b < 0) (h : FactorAt (subst p a b) r) :
    h.leftSign = f.rightSign ∧ h.rightSign = f.leftSign := by
  rw [h.leftSign_eq, f.rightSign_affine h, f.order_affine h, f.leftSign_eq, sign_of_neg neg]
  have square : (-1 : Int) ^ f.order * (-1) ^ f.order = 1 := by
    rw [← pow_add, Purelib.Algebra.Binomial.Parity.neg_pow_even, one_pow]
  constructor
  · calc
      _ = ((-1 : Int) ^ f.order * (-1) ^ f.order) * f.rightSign := mul_right_comm ..
      _ = _ := by rw [square, one_mul]
  · exact mul_comm ..

/-- The signed jump transforms by the sign of the slope, including a zero jump for a constant pullback. -/
theorem jump_affine (h : FactorAt (subst p a b) r) : h.jump = sign b * f.jump := by
  rcases lt_trichotomy b 0 with neg | zero | pos
  · obtain ⟨left, right⟩ := f.signs_affine_neg neg h
    unfold jump
    rw [left, right, sign_of_neg neg]
    ring1
  · have order := f.affine_admissible h
    have orig := order.resolve_left (fun ne => ne zero)
    rw [h.jump_even (k := 0) ((f.order_affine h).trans orig),
      (congrArg sign zero).trans Purelib.Data.Rat.Sign.Basic.sign_zero, zero_mul]
  · obtain ⟨left, right⟩ := f.signs_affine_pos pos h
    unfold jump
    rw [left, right, sign_of_pos pos, one_mul]

end Purelib.Polynomial.Dense.Rational.Roots.FactorAt

end
