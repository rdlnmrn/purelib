module

public import Purelib.Polynomial.Dense.Rational.Roots.Crossing
public import Purelib.Polynomial.Dense.Power
public import Purelib.Polynomial.Dense.Rational.Linear.Translated
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Rational.Nonzero.Witness
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Stability and cancellation of local rational crossings under polynomial addition. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Roots.FactorAt

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Linear.Translated (affineVariable affineVariable_eval)
open Purelib.Data.Rat.Sign.Basic (sign sign_of_neg sign_of_pos)

variable {p q : CoordinatePolynomial} {r : Rational} (f : FactorAt p r) (g : FactorAt q r)

private theorem leading_of_lt (lt : f.order < g.order) :
    (f.cofactor + g.cofactor * Power.power (affineVariable r) (g.order - f.order)).eval r = f.cofactor.eval r := by
  rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, Power.eval_power, affineVariable_eval,
    sub_self, zero_pow (Nat.sub_ne_zero_of_lt lt), mul_zero, add_zero]

/-- Adding a higher-order perturbation retains the lower order and the leading cofactor value. -/
@[expose] def addOfLT (lt : f.order < g.order) : FactorAt (p + q) r where
  order := f.order
  cofactor := f.cofactor + g.cofactor * Power.power (affineVariable r) (g.order - f.order)
  factor t := by
    have split : g.order = (g.order - f.order) + f.order := (Nat.sub_add_cancel lt.le).symm
    rw [DensePolynomial.eval_add, DensePolynomial.eval_add, DensePolynomial.eval_mul, Power.eval_power,
      affineVariable_eval, f.factor, g.factor,
      show (t - r) ^ g.order = (t - r) ^ (g.order - f.order) * (t - r) ^ f.order from
        (congrArg (fun n => (t - r) ^ n) split).trans (pow_add ..), add_mul, mul_assoc]
  regular := by rw [f.leading_of_lt g lt]; exact f.regular

/-- A higher-order perturbation preserves the order, both local signs, and the signed jump. -/
theorem crossing_add_of_lt (lt : f.order < g.order) (h : FactorAt (p + q) r) :
    h.order = f.order ∧ h.leftSign = f.leftSign ∧ h.rightSign = f.rightSign ∧ h.jump = f.jump := by
  have order : h.order = f.order := h.order_eq (f.addOfLT g lt)
  have cofactor := (h.cofactor_eval_eq (f.addOfLT g lt) r).trans (f.leading_of_lt g lt)
  have right : h.rightSign = f.rightSign := by rw [h.rightSign_eq, f.rightSign_eq, cofactor]
  have left : h.leftSign = f.leftSign := by rw [h.leftSign_eq, f.leftSign_eq, order, right]
  exact ⟨order, left, right, by unfold jump; rw [left, right]⟩

/-- Symmetric perturbation law: when the left summand has strictly larger order, the right summand dominates. -/
theorem crossing_add_of_gt (gt : g.order < f.order) (h : FactorAt (p + q) r) :
    h.order = g.order ∧ h.leftSign = g.leftSign ∧ h.rightSign = g.rightSign ∧ h.jump = g.jump := by
  have swapEq : ∀ t, (q + p).eval t = (p + q).eval t := fun t => by
    rw [DensePolynomial.eval_add, DensePolynomial.eval_add, add_comm]
  let swapped : FactorAt (q + p) r := h.ofEvalEq swapEq
  obtain ⟨ord, left, right, jumpEq⟩ := g.crossing_add_of_lt f gt swapped
  obtain ⟨hL, hR⟩ := h.signs_ofEvalEq swapEq
  rw [hL] at left
  rw [hR] at right
  exact ⟨ord, left, right, by unfold jump; rw [left, right]⟩

private theorem eval_add_of_eq_order (same : f.order = g.order) (t : Rational) :
    (p + q).eval t = (f.cofactor + g.cofactor).eval t * (t - r) ^ f.order := by
  rw [DensePolynomial.eval_add, DensePolynomial.eval_add, f.factor, g.factor, same, add_mul]

/-- For equal orders, extract the exact additional order from the sum of the two cofactors.

The residual certificate retains every further cancellation in the original coordinate. -/
@[expose] def addOfEq (same : f.order = g.order) (residual : FactorAt (f.cofactor + g.cofactor) r) :
    FactorAt (p + q) r where
  order := residual.order + f.order
  cofactor := residual.cofactor
  regular := residual.regular
  factor t := by rw [f.eval_add_of_eq_order g same, residual.factor, pow_add, mul_assoc]

/-- Complete cancellation occurs exactly when the residual coefficient table normalizes to zero. -/
theorem isZero_add_of_eq_order (same : f.order = g.order) :
    (p + q).isZero = (f.cofactor + g.cofactor).isZero := by
  cases zero : (f.cofactor + g.cofactor).isZero with
  | false => exact (f.addOfEq g same (factorAt _ zero r)).nonzero
  | true =>
    apply Nonzero.Witness.isZero_of_all_zero
    intro t
    rw [f.eval_add_of_eq_order g same, DensePolynomial.eval_eq_zero_of_isZero zero, zero_mul]

/-- A nonzero sum of equal-order inputs gains order exactly when their leading cofactor values cancel. -/
theorem cancellation_iff (same : f.order = g.order) (h : FactorAt (p + q) r) :
    f.order ≤ h.order ∧ (f.order < h.order ↔ f.cofactor.eval r + g.cofactor.eval r = 0) := by
  have nz := (f.isZero_add_of_eq_order g same).symm.trans h.nonzero
  let residual := factorAt _ nz r
  have order : h.order = residual.order + f.order := h.order_eq (f.addOfEq g same residual)
  have root := residual.order_pos_iff
  rw [DensePolynomial.eval_add] at root
  exact ⟨by omega0, ⟨fun inc => root.mp (by omega0), fun z => by have := root.mpr z; omega0⟩⟩

/-- The smaller order bounds any nonzero sum. It increases exactly when the orders agree
and the two leading cofactor values cancel. -/
theorem order_add (h : FactorAt (p + q) r) :
    min f.order g.order ≤ h.order ∧ (min f.order g.order < h.order ↔
      f.order = g.order ∧ f.cofactor.eval r + g.cofactor.eval r = 0) := by
  rcases Nat.lt_trichotomy f.order g.order with lt | same | gt
  · rw [Nat.min_eq_left lt.le, (f.crossing_add_of_lt g lt h).1]
    exact ⟨Nat.le_refl _, ⟨fun x => (Nat.lt_irrefl _ x).elim, fun x => (lt.ne x.1).elim⟩⟩
  · obtain ⟨lower, cancel⟩ := f.cancellation_iff g same h
    rw [Nat.min_eq_left same.le]
    exact ⟨lower, ⟨fun higher => ⟨same, cancel.mp higher⟩, fun x => cancel.mpr x.2⟩⟩
  · rw [Nat.min_eq_right gt.le, (f.crossing_add_of_gt g gt h).1]
    exact ⟨Nat.le_refl _, ⟨fun x => (Nat.lt_irrefl _ x).elim, fun x => (gt.ne x.1.symm).elim⟩⟩

/-- At equal orders with noncancelling leading values, the sum has that order and the actual
sum of the leading cofactor values, even if one sign reverses. -/
theorem leading_add (same : f.order = g.order) (clear : f.cofactor.eval r + g.cofactor.eval r ≠ 0)
    (h : FactorAt (p + q) r) : h.order = f.order ∧ h.cofactor.eval r = f.cofactor.eval r + g.cofactor.eval r := by
  let residual := ofRegular (p := f.cofactor + g.cofactor) (r := r) (by rw [DensePolynomial.eval_add]; exact clear)
  let sum := f.addOfEq g same residual
  exact ⟨(h.order_eq sum).trans (Nat.zero_add _),
    (h.cofactor_eval_eq sum r).trans (DensePolynomial.eval_add ..)⟩

/-- Equal-order summands with noncancelling leading values determine both one-sided signs directly. -/
theorem crossing_add_of_eq (same : f.order = g.order) (clear : f.cofactor.eval r + g.cofactor.eval r ≠ 0)
    (h : FactorAt (p + q) r) :
    h.order = f.order ∧
      h.rightSign = sign (f.cofactor.eval r + g.cofactor.eval r) ∧
      h.leftSign = sign (f.cofactor.eval r + g.cofactor.eval r) * (-1 : Int) ^ f.order := by
  obtain ⟨ord, lead⟩ := f.leading_add g same clear h
  have right : h.rightSign = sign (f.cofactor.eval r + g.cofactor.eval r) := by
    rw [h.rightSign_eq, lead]
  exact ⟨ord, right, by rw [h.leftSign_eq, ord, right]⟩

private theorem same_sign_sum {x y : Rational} (hx : x ≠ 0) (hy : y ≠ 0) (same : sign x = sign y) :
    x + y ≠ 0 ∧ sign (x + y) = sign x := by
  rcases lt_trichotomy x 0 with xneg | xzero | xpos
  · have sx := sign_of_neg xneg
    have yneg : y < 0 := by
      rcases lt_trichotomy y 0 with h | h | h
      · exact h
      · exact (hy h).elim
      · have sy := sign_of_pos h
        rw [sx, sy] at same; cases same
    have sumNeg : x + y < 0 := by
      have h := Purelib.Data.Rat.Fraction.Order.Arithmetic.add_lt_add_direct xneg yneg
      rwa [add_zero] at h
    exact ⟨sumNeg.ne, (sign_of_neg sumNeg).trans sx.symm⟩
  · exact (hx xzero).elim
  · have sx := sign_of_pos xpos
    have ypos : 0 < y := by
      rcases lt_trichotomy y 0 with h | h | h
      · have sy := sign_of_neg h
        rw [sx, sy] at same; cases same
      · exact (hy h).elim
      · exact h
    have sumPos : 0 < x + y := by
      have h := Purelib.Data.Rat.Fraction.Order.Arithmetic.add_lt_add_direct xpos ypos
      rwa [add_zero] at h
    exact ⟨sumPos.ne', (sign_of_pos sumPos).trans sx.symm⟩

/-- Equal-order summands with matching right-hand signs never cancel and preserve order, signs, and jump. -/
@[expose] def addOfSameSign (same : f.order = g.order) (signs : f.rightSign = g.rightSign) :
    FactorAt (p + q) r :=
  f.addOfEq g same (ofRegular (by
    rw [DensePolynomial.eval_add]
    exact (same_sign_sum f.regular g.regular (by rwa [f.rightSign_eq, g.rightSign_eq] at signs)).1))

/-- Adding two equal-order terms of matching leading sign preserves order, both local signs, and jump. -/
theorem crossing_add_of_eq_same_sign (same : f.order = g.order) (signs : f.rightSign = g.rightSign)
    (h : FactorAt (p + q) r) :
    h.order = f.order ∧ h.leftSign = f.leftSign ∧ h.rightSign = f.rightSign ∧ h.jump = f.jump := by
  obtain ⟨clear, sameSign⟩ := same_sign_sum f.regular g.regular (by rwa [f.rightSign_eq, g.rightSign_eq] at signs)
  obtain ⟨ord, right, left⟩ := f.crossing_add_of_eq g same clear h
  rw [sameSign, ← f.rightSign_eq] at right left
  rw [← f.leftSign_eq] at left
  exact ⟨ord, left, right, by unfold jump; rw [left, right]⟩

private theorem eval_sub_eq_add_neg (p q : CoordinatePolynomial) (t : Rational) :
    (p + -q).eval t = (p - q).eval t := by
  rw [DensePolynomial.eval_add, DensePolynomial.eval_neg, DensePolynomial.eval_sub, sub_eq_add_neg]

/-- Subtraction order law: the smaller order bounds `p - q`, with strict increase iff equal orders and equal leading
cofactor values. -/
theorem order_sub (h : FactorAt (p - q) r) :
    min f.order g.order ≤ h.order ∧ (min f.order g.order < h.order ↔
      f.order = g.order ∧ f.cofactor.eval r = g.cofactor.eval r) := by
  let asAdd : FactorAt (p + -q) r := h.ofEvalEq (eval_sub_eq_add_neg p q)
  have res := f.order_add g.neg asAdd
  change min f.order g.order ≤ h.order ∧
    (min f.order g.order < h.order ↔ f.order = g.order ∧ f.cofactor.eval r + (-g.cofactor).eval r = 0) at res
  rw [DensePolynomial.eval_neg] at res
  refine ⟨res.1, res.2.trans (and_congr_right fun _ => ⟨fun z => ?_, fun eq => by rw [eq, add_neg_cancel]⟩)⟩
  calc
    f.cofactor.eval r = (f.cofactor.eval r + -g.cofactor.eval r) + g.cofactor.eval r := by ring1
    _ = g.cofactor.eval r := by rw [z, zero_add]

/-- Subtracting a strictly higher-order perturbation preserves order, both local signs, and jump. -/
theorem crossing_sub_of_lt (lt : f.order < g.order) (h : FactorAt (p - q) r) :
    h.order = f.order ∧ h.leftSign = f.leftSign ∧ h.rightSign = f.rightSign ∧ h.jump = f.jump := by
  let asAdd : FactorAt (p + -q) r := h.ofEvalEq (eval_sub_eq_add_neg p q)
  obtain ⟨ord, left, right, _⟩ := f.crossing_add_of_lt g.neg lt asAdd
  obtain ⟨hL, hR⟩ := h.signs_ofEvalEq (eval_sub_eq_add_neg p q)
  rw [hL] at left
  rw [hR] at right
  exact ⟨ord, left, right, by unfold jump; rw [left, right]⟩

/-- Subtracting a strictly lower-order polynomial negates its local signs and jump. -/
theorem crossing_sub_of_gt (gt : g.order < f.order) (h : FactorAt (p - q) r) :
    h.order = g.order ∧ h.leftSign = -g.leftSign ∧ h.rightSign = -g.rightSign ∧ h.jump = -g.jump := by
  let asAdd : FactorAt (p + -q) r := h.ofEvalEq (eval_sub_eq_add_neg p q)
  obtain ⟨ord, left, right, jumpEq⟩ := f.crossing_add_of_gt g.neg gt asAdd
  obtain ⟨hL, hR⟩ := h.signs_ofEvalEq (eval_sub_eq_add_neg p q)
  obtain ⟨ordN, leftN, rightN, jumpN⟩ := g.crossing_neg g.neg
  have jumpSame : asAdd.jump = h.jump := by unfold jump; rw [hL, hR]
  rw [hL] at left
  rw [hR] at right
  rw [jumpSame] at jumpEq
  exact ⟨ord.trans ordN, left.trans leftN, right.trans rightN, jumpEq.trans jumpN⟩

end Purelib.Polynomial.Dense.Rational.Roots.FactorAt

end
