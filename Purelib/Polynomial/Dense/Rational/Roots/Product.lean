module

public import Purelib.Polynomial.Dense.Rational.Roots.Crossing
public import Purelib.Polynomial.Dense.Power
import Purelib.Algebra.Binomial.Parity
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! Products and natural powers of exact rational local factors and their signed crossings. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Roots.FactorAt

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Sign.Basic (sign sign_mul)
open Purelib.Polynomial.Dense.Basic
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Algebra.Binomial.Parity (neg_pow_even)

variable {p q : CoordinatePolynomial} {r : Rational} (f : FactorAt p r)

private theorem regroup {K : Type*} [CommMonoid K] (a b c d : K) :
    (a * b) * (c * d) = (a * c) * (b * d) :=
  (mul_assoc ..).trans ((congrArg (a * ·) (mul_left_comm b c d)).trans (mul_assoc ..).symm)

/-- Multiply local factorizations, adding the exact orders even when both factors vanish. -/
@[expose] def mul (g : FactorAt q r) : FactorAt (p * q) r where
  order := f.order + g.order
  cofactor := f.cofactor * g.cofactor
  factor t := by
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, f.factor, g.factor, pow_add]
    exact regroup ..
  regular := by
    rw [DensePolynomial.eval_mul]
    exact Fraction.Field.mul_ne_zero_direct f.regular g.regular

/-- The order of any extraction from a product is the sum of the two original orders. -/
theorem order_mul (g : FactorAt q r) (h : FactorAt (p * q) r) : h.order = f.order + g.order :=
  h.order_eq (f.mul g)

/-- Each side of a product carries the product of the signs on that side. -/
theorem signs_mul (g : FactorAt q r) (h : FactorAt (p * q) r) :
    h.leftSign = f.leftSign * g.leftSign ∧ h.rightSign = f.rightSign * g.rightSign := by
  have right : (f.mul g).rightSign = f.rightSign * g.rightSign := by
    rw [rightSign_eq, rightSign_eq f, rightSign_eq g]
    change sign ((f.cofactor * g.cofactor).eval r) = _
    rw [DensePolynomial.eval_mul, sign_mul]
  have same := h.signs_eq (f.mul g)
  rw [same.1, same.2, leftSign_eq, right, leftSign_eq f, leftSign_eq g]
  change _ * (-1 : Int) ^ (f.order + g.order) = _ ∧ _
  rw [pow_add]
  exact ⟨regroup .., rfl⟩

/-- Raise the cofactor to the same natural power and multiply the local order by the exponent. -/
@[expose] def power (n : Nat) : FactorAt (Power.power p n) r where
  order := f.order * n
  cofactor := Power.power f.cofactor n
  factor t := by rw [Power.eval_power, Power.eval_power, f.factor, Fraction.Field.mul_pow_direct, pow_mul]
  regular := by
    rw [Power.eval_power]
    exact Fraction.Field.pow_ne_zero_direct _ f.regular _

/-- The order of any extraction from a power is the original order times the exponent. -/
theorem order_power (n : Nat) (h : FactorAt (Power.power p n) r) : h.order = f.order * n :=
  h.order_eq (f.power n)

private theorem signs_power_zero (h : FactorAt (Power.power p 0) r) :
    h.leftSign = 1 ∧ h.rightSign = 1 := by
  have one : (Power.power p 0).eval r = 1 := (Power.eval_power ..).trans (pow_zero _)
  have sides := h.signs_of_regular (fun zero => (by decide : (1 : Rational) ≠ 0) (one.symm.trans zero))
  rw [one] at sides
  exact sides

/-- The signs of any natural power are the corresponding powers of the two original signs. -/
theorem signs_power (n : Nat) (h : FactorAt (Power.power p n) r) :
    h.leftSign = f.leftSign ^ n ∧ h.rightSign = f.rightSign ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact signs_power_zero h
  | succ n ih =>
    have sides := (f.power n).signs_mul f h
    obtain ⟨left, right⟩ := ih (f.power n)
    rw [left, right] at sides
    rw [pow_succ, pow_succ]
    exact sides

private theorem even_power_of_unit {s : Int} (unit : s = 1 ∨ s = -1) (k : Nat) : s ^ (k + k) = 1 := by
  rcases unit with pos | neg
  · rw [pos, one_pow]
  · rw [neg, neg_pow_even, one_pow]

/-- Both sides of every certified even power are positive, including the zeroth power of zero. -/
theorem signs_power_even (k : Nat) (h : FactorAt (Power.power p (k + k)) r) :
    h.leftSign = 1 ∧ h.rightSign = 1 := by
  cases zero : p.isZero with
  | false =>
    let base := factorAt p zero r
    obtain ⟨left, right⟩ := base.signs_power _ h
    exact ⟨left.trans (even_power_of_unit base.sign_cases.1 k), right.trans (even_power_of_unit base.sign_cases.2 k)⟩
  | true =>
    have value (t : Rational) : (Power.power p (k + k)).eval t = (0 : Rational) ^ (k + k) := by
      rw [Power.eval_power, DensePolynomial.eval_eq_zero_of_isZero zero]
    cases k with
    | zero => exact signs_power_zero h
    | succ k =>
      exact (h.constant_ne_zero value ((pow_succ (0 : Rational) _).trans (mul_zero _))).elim

/-- Every even power admitting a local factorization has zero signed jump. -/
theorem jump_power_even (k : Nat) (h : FactorAt (Power.power p (k + k)) r) : h.jump = 0 := by
  obtain ⟨left, right⟩ := signs_power_even k h
  rw [jump, left, right, sub_self]

private theorem odd_power_of_unit {s : Int} (unit : s = 1 ∨ s = -1) (k : Nat) :
    s ^ (k + k + 1) = s := by
  rw [pow_succ, even_power_of_unit unit k, one_mul]

/-- Every odd power preserves the original signed jump, including at a multiple root. -/
theorem jump_power_odd (k : Nat) (h : FactorAt (Power.power p (k + k + 1)) r) : h.jump = f.jump := by
  obtain ⟨left, right⟩ := f.signs_power _ h
  unfold jump
  rw [left, right, odd_power_of_unit f.sign_cases.1, odd_power_of_unit f.sign_cases.2]

/-- The product jump uses the outgoing sign of the second factor and the incoming sign of the first.

This also accounts for simultaneous crossings and for tangencies of either factor. -/
theorem jump_mul (g : FactorAt q r) (h : FactorAt (p * q) r) :
    h.jump = f.jump * g.rightSign + f.leftSign * g.jump := by
  have sides := f.signs_mul g h
  have twice : 2 * h.jump = 2 * (f.jump * g.rightSign + f.leftSign * g.jump) := by
    calc
      _ = f.rightSign * g.rightSign - f.leftSign * g.leftSign := by rw [h.two_mul_jump, sides.1, sides.2]
      _ = (f.rightSign - f.leftSign) * g.rightSign + f.leftSign * (g.rightSign - g.leftSign) := by ring1
      _ = _ := by rw [← f.two_mul_jump, ← g.two_mul_jump]; ring1
  omega0

/-- Symmetric form of the product jump using the incoming sign of the second factor and outgoing sign of the first. -/
theorem jump_mul_symm (g : FactorAt q r) (h : FactorAt (p * q) r) :
    h.jump = f.jump * g.leftSign + f.rightSign * g.jump := by
  have sides := f.signs_mul g h
  have twice : 2 * h.jump = 2 * (f.jump * g.leftSign + f.rightSign * g.jump) := by
    calc
      _ = f.rightSign * g.rightSign - f.leftSign * g.leftSign := by rw [h.two_mul_jump, sides.1, sides.2]
      _ = (f.rightSign - f.leftSign) * g.leftSign + f.rightSign * (g.rightSign - g.leftSign) := by ring1
      _ = _ := by rw [← f.two_mul_jump, ← g.two_mul_jump]; ring1
  omega0

/-- A locally nonzero polynomial multiplier scales the jump by the sign of its value at the point. -/
theorem jump_mul_regular (clear : q.eval r ≠ 0) (h : FactorAt (p * q) r) :
    h.jump = f.jump * sign (q.eval r) := by
  let g := ofRegular clear
  rw [f.jump_mul g h, (g.signs_of_regular clear).2, g.jump_of_regular clear,
    mul_zero, add_zero]

/-- A locally nonzero left polynomial multiplier scales the second factor's jump by the sign of its value. -/
theorem jump_regular_mul (g : FactorAt q r) (clear : p.eval r ≠ 0) (h : FactorAt (p * q) r) :
    h.jump = sign (p.eval r) * g.jump := by
  let left := ofRegular clear
  rw [left.jump_mul g h, (left.signs_of_regular clear).1, left.jump_of_regular clear,
    zero_mul, zero_add]

end Purelib.Polynomial.Dense.Rational.Roots.FactorAt

end
