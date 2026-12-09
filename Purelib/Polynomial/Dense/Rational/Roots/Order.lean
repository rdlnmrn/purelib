module

public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Rational.Nonzero.Search.Interval
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Polynomial.Dense.ZeroMultiplicity
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Tactic.Ring

/-! Exact removal of a rational linear factor to its full order. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Roots

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Substitution.Affine (subst subst_eval subst_isZero)

set_option genInjectivity false in
/-- The order at the given point and the residual polynomial in the original coordinate. -/
structure FactorAt (p : CoordinatePolynomial) (r : Rational) where
  /-- The exponent of the translated linear factor. -/
  order : Nat
  /-- The remaining polynomial in the original coordinate. -/
  cofactor : CoordinatePolynomial
  /-- The factor identity at every rational input. -/
  factor : ∀ t, p.eval t = cofactor.eval t * (t - r) ^ order
  /-- All occurrences of the factor have been removed. -/
  regular : cofactor.eval r ≠ 0

constructive_injectivity FactorAt

/-- Translate to zero, remove the whole trailing zero block, and translate its core back. -/
def factorAt (p : CoordinatePolynomial) (nz : p.isZero = false) (r : Rational) : FactorAt p r := by
  let shifted := subst p r 1
  have nonzero : shifted.isZero = false := (subst_isZero p r 1 (by decide)).trans nz
  refine ⟨shifted.zeroMultiplicity, subst shifted.zeroCore (-r) 1, ?_, ?_⟩
  · intro t
    have h := shifted.eval_zeroCore_mul_power (t - r)
    change (subst p r 1).eval (t - r) = _ at h
    rw [subst_eval, show r + 1 * (t - r) = t by ring1] at h
    rw [subst_eval, show -r + 1 * t = t - r by ring1]
    exact h
  · rw [subst_eval, show -r + 1 * r = 0 by ring1]
    exact shifted.zeroCore_eval_zero_nonzero nonzero

namespace FactorAt

open Purelib.Polynomial.Dense.Basic
open Purelib.Data.Rat.Fraction
open Substitution.Affine (subst_normalized)

variable {p : CoordinatePolynomial} {r : Rational} (f g : FactorAt p r)

/-- At a regular point the polynomial itself is the cofactor of order zero. -/
@[expose] def ofRegular (clear : p.eval r ≠ 0) : FactorAt p r where
  order := 0
  cofactor := p
  factor t := by rw [pow_zero, mul_one]
  regular := clear

/-- Carry a local factorization to another polynomial with the same rational evaluations. -/
@[expose] def ofEvalEq {q : CoordinatePolynomial} (same : ∀ t, q.eval t = p.eval t) : FactorAt q r :=
  ⟨f.order, f.cofactor, fun t => (same t).trans (f.factor t), f.regular⟩

/-- Scale a local factorization by any nonzero rational constant, preserving its order. -/
@[expose] def scale {c : Rational} (hc : c ≠ 0) : FactorAt (DensePolynomial.scale c p) r where
  order := f.order
  cofactor := DensePolynomial.scale c f.cofactor
  factor t := by rw [DensePolynomial.eval_scale, DensePolynomial.eval_scale, f.factor, mul_assoc]
  regular := by
    rw [DensePolynomial.eval_scale]
    exact Field.mul_ne_zero_direct hc f.regular

/-- Negate a local factorization, preserving its order and negating its cofactor. -/
@[expose] def neg : FactorAt (-p) r where
  order := f.order
  cofactor := -f.cofactor
  factor t := by rw [DensePolynomial.eval_neg, DensePolynomial.eval_neg, f.factor, neg_mul]
  regular := by
    rw [DensePolynomial.eval_neg]
    intro zero
    exact f.regular (by
      have := congrArg Neg.neg zero
      rw [neg_neg, neg_zero] at this
      exact this)

/-- A point is a root precisely when its extracted order is positive. -/
theorem order_pos_iff : 0 < f.order ↔ p.eval r = 0 := by
  have h := f.factor r
  rw [sub_self] at h
  cases eq : f.order with
  | zero =>
    rw [eq, pow_zero, mul_one] at h
    exact ⟨fun impossible => (Nat.not_lt_zero _ impossible).elim, fun root => (f.regular (h.symm.trans root)).elim⟩
  | succ k =>
    rw [eq, pow_succ, mul_zero, mul_zero] at h
    exact ⟨fun _ => h, fun _ => Nat.zero_lt_succ _⟩

/-- At a different parameter, removing the linear power preserves the zero test. -/
theorem cofactor_zero_iff {t : Rational} (distinct : t ≠ r) : f.cofactor.eval t = 0 ↔ p.eval t = 0 := by
  rw [f.factor]
  constructor
  · intro zero
    rw [zero, zero_mul]
  · intro zero
    have offset : t - r ≠ 0 := fun z => distinct (calc
      t = (t - r) + r := by ring1
      _ = r := by rw [z, zero_add])
    by_cases h : f.cofactor.eval t = 0
    · exact h
    · exact (Purelib.Data.Rat.Fraction.Field.mul_ne_zero_direct h
        (Purelib.Data.Rat.Fraction.Field.pow_ne_zero_direct _ offset _) zero).elim

/-- The local order is zero exactly at a regular value. -/
theorem order_zero_iff : f.order = 0 ↔ p.eval r ≠ 0 := by
  constructor
  · intro zero root
    exact (Nat.not_lt_of_ge zero.le) (f.order_pos_iff.mpr root)
  · intro regular
    exact Nat.eq_zero_of_not_pos (fun pos => regular (f.order_pos_iff.mp pos))

private theorem lt_add_one (x : Rational) : x < x + 1 := by
  have h := Order.Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) x
  rwa [add_zero] at h

include f in
/-- A constant value admitting a local factorization is nonzero.

A finite grid to the right of the parameter supplies a point with nonzero cofactor. -/
theorem constant_ne_zero {c : Rational} (value : ∀ t, p.eval t = c) : c ≠ 0 := by
  have witness := Nonzero.Search.Interval.interiorSearchValue_spec f.cofactor _ (lt_add_one r)
    (DensePolynomial.isZero_false_of_eval_ne f.regular) (Nat.le_refl _)
  exact fun zero => witness.1 ((f.cofactor_zero_iff witness.2.1.ne').mpr ((value _).trans zero))

include f in
/-- A polynomial admitting an exact local factorization is nonzero. -/
theorem nonzero : p.isZero = false := by
  cases z : p.isZero with
  | false => rfl
  | true => exact (f.constant_ne_zero (DensePolynomial.eval_eq_zero_of_isZero z) rfl).elim

/-- Translation turns the certified linear power into the exact trailing zero count. -/
private theorem translated_order : (subst p r 1).zeroMultiplicity = f.order := by
  let core := subst f.cofactor r 1
  have regular : core.eval 0 ≠ 0 := by
    change (subst f.cofactor r 1).eval 0 ≠ 0
    rw [subst_eval, mul_zero, add_zero]
    exact f.regular
  have identity : subst p r 1 = DensePolynomial.shift f.order core := by
    apply Extensionality.rational_normalized_eq_of_eval_eq (subst_normalized ..) (DensePolynomial.normalize_shift ..)
    intro t
    change (subst p r 1).eval t = (DensePolynomial.shift f.order (subst f.cofactor r 1)).eval t
    rw [subst_eval, DensePolynomial.eval_shift, subst_eval, f.factor, show r + 1 * t - r = t by ring1]
  rw [identity, DensePolynomial.zeroMultiplicity_shift _ (DensePolynomial.isZero_false_of_eval_ne regular),
    DensePolynomial.zeroMultiplicity_eq_zero_of_eval_zero_nonzero _ regular, Nat.zero_add]

/-- Every exact factorization at the same coordinate assigns the same order. -/
theorem order_eq : f.order = g.order := f.translated_order.symm.trans g.translated_order

/-- Exact local cofactors agree coefficient by coefficient after removing leading zero padding. -/
theorem cofactor_normalize_eq : f.cofactor.normalize = g.cofactor.normalize := by
  apply Extensionality.rational_normalized_eq_of_eval_eq_on_interval
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _) (lt_add_one r)
  intro t above _
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
  have factors := (f.factor t).symm.trans (g.factor t)
  rw [f.order_eq g] at factors
  exact Field.mul_right_cancel_of_ne
    (Field.pow_ne_zero_direct _ (fun zero => (Order.Arithmetic.sub_pos_direct above).ne' zero) _) factors

/-- Exact factorizations give the same cofactor value at every rational point, including the root. -/
theorem cofactor_eval_eq (t : Rational) : f.cofactor.eval t = g.cofactor.eval t := by
  have same := congrArg (fun q : CoordinatePolynomial => q.eval t) (f.cofactor_normalize_eq g)
  change f.cofactor.normalize.eval t = g.cofactor.normalize.eval t at same
  rwa [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize] at same

end FactorAt

end Purelib.Polynomial.Dense.Rational.Roots

end
