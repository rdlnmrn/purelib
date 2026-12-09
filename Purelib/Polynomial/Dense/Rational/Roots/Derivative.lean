module

public import Purelib.Polynomial.Dense.Rational.Roots.Crossing
public import Purelib.Polynomial.Dense.Rational.Linear.Translated
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Data.Function.Iterate
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Polynomial.Dense.Power
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Sign.Basic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-! Exact order and leading sign of the formal derivative at a rational root. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Roots.FactorAt

open Purelib.Data.Function (iterateMap)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Basic
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Linear.Translated (affineVariable affineVariable_eval)
open Substitution.Affine (derivative_linear)
open Purelib.Data.Rat.Sign.Basic (sign sign_mul sign_of_pos)
open Purelib.Polynomial.Dense.Derivative (derivative derivative_normalize eval_derivative_mul)

variable {p : CoordinatePolynomial} {r : Rational} (f : FactorAt p r)

private theorem derivative_rearrange (d c v z m : Rational) :
    d * (z * v) + c * (m * z * 1) = (d * v + m * c) * z := by ring1

private theorem cofactor_at_root (m : Rational) :
    (derivative f.cofactor * affineVariable r + DensePolynomial.scale m f.cofactor).eval r = m * f.cofactor.eval r := by
  rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_scale, affineVariable_eval,
    sub_self, mul_zero, zero_add]

/-- Differentiate at a certified root, computing the predecessor order from its local factorization. -/
@[expose] def differentiate (root : p.eval r = 0) : FactorAt (derivative p) r where
  order := f.order - 1
  cofactor := derivative f.cofactor * affineVariable r + DensePolynomial.scale (f.order : Rational) f.cofactor
  factor t := by
    let k := f.order - 1
    have ord : f.order = k + 1 := (Nat.sub_add_cancel (f.order_pos_iff.mpr root)).symm
    have m : (f.order : Rational) = (k : Rational) + 1 := (congrArg (fun n : Nat => (n : Rational)) ord).trans
      (Nat.cast_succ k)
    let v := affineVariable r
    have identity : p.normalize = f.cofactor * Power.power v (k + 1) := by
      apply Extensionality.rational_normalized_eq_of_eval_eq
        (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_mul ..)
      intro x
      rw [DensePolynomial.eval_normalize, DensePolynomial.eval_mul, Power.eval_power, f.factor, ord,
        affineVariable_eval]
    rw [← derivative_normalize p, identity, eval_derivative_mul, Power.eval_power, Power.eval_derivative_power_succ,
      show (derivative v).eval t = 1 from derivative_linear (-r) 1 t, DensePolynomial.eval_add,
      DensePolynomial.eval_mul, DensePolynomial.eval_scale, affineVariable_eval, pow_succ, m]
    exact derivative_rearrange ..
  regular := by
    rw [f.cofactor_at_root]
    have pos := Fraction.Cast.Order.natCast_pos_direct (f.order_pos_iff.mpr root)
    exact Fraction.Field.mul_ne_zero_direct pos.ne' f.regular

/-- The derivative cofactor at the root is the original cofactor value times its multiplicity. -/
theorem cofactor_derivative (root : p.eval r = 0) (h : FactorAt (derivative p) r) :
    h.cofactor.eval r = (f.order : Rational) * f.cofactor.eval r :=
  (h.cofactor_eval_eq (f.differentiate root) r).trans (f.cofactor_at_root _)

/-- Fresh extraction on the formal derivative gives the predecessor order and preserves the right-hand sign. -/
theorem order_sign_derivative (root : p.eval r = 0) (h : FactorAt (derivative p) r) :
    h.order + 1 = f.order ∧ h.rightSign = f.rightSign := by
  have pos := f.order_pos_iff.mpr root
  have pred : h.order = f.order - 1 := h.order_eq (f.differentiate root)
  refine ⟨pred ▸ Nat.sub_add_cancel pos, ?_⟩
  rw [h.rightSign_eq, f.rightSign_eq, f.cofactor_derivative root h, sign_mul,
    sign_of_pos (Fraction.Cast.Order.natCast_pos_direct pos), one_mul]

/-- A simple root is exactly a zero where the formal derivative is nonzero. -/
theorem order_one_iff : f.order = 1 ↔ p.eval r = 0 ∧ (derivative p).eval r ≠ 0 := by
  constructor
  · intro one
    have root := f.order_pos_iff.mp (by omega0)
    have h := f.differentiate root
    have pred := (f.order_sign_derivative root h).1
    exact ⟨root, h.order_zero_iff.mp (by omega0)⟩
  · rintro ⟨root, slope⟩
    have h := f.differentiate root
    have pred := (f.order_sign_derivative root h).1
    rw [h.order_zero_iff.mpr slope] at pred
    exact pred.symm

/-- At a simple crossing the sign of the formal derivative gives the signed jump directly. -/
theorem jump_simple (root : p.eval r = 0) (slope : (derivative p).eval r ≠ 0) :
    f.jump = sign ((derivative p).eval r) := by
  let h := f.differentiate root
  rw [f.jump_odd (k := 0) (f.order_one_iff.mpr ⟨root, slope⟩), ← f.rightSign_eq,
    ← (f.order_sign_derivative root h).2, (h.signs_of_regular slope).2]

/-- Differentiating at a root flips the left-hand sign because parity drops by one. -/
theorem leftSign_derivative (root : p.eval r = 0) (h : FactorAt (derivative p) r) :
    h.leftSign = -f.leftSign := by
  obtain ⟨pred, right⟩ := f.order_sign_derivative root h
  rw [h.leftSign_eq, f.leftSign_eq, ← pred, pow_succ, right]
  ring1

/-- Differentiating an even-order root (tangency) yields an odd-order crossing whose jump equals the tangency sign. -/
theorem jump_derivative_of_even {k : Nat} (ord : f.order = k + k + 2) (h : FactorAt (derivative p) r) :
    h.jump = f.rightSign := by
  have root : p.eval r = 0 := f.order_pos_iff.mp (by omega0)
  obtain ⟨pred, right⟩ := f.order_sign_derivative root h
  rw [h.jump_odd (k := k) (by omega0), ← h.rightSign_eq, right]

/-- Differentiating an odd-order root yields an even-order point with zero jump. -/
theorem jump_derivative_of_odd {k : Nat} (ord : f.order = k + k + 1) (h : FactorAt (derivative p) r) :
    h.jump = 0 := by
  have root : p.eval r = 0 := f.order_pos_iff.mp (by omega0)
  obtain ⟨pred, _⟩ := f.order_sign_derivative root h
  exact h.jump_even (k := k) (by omega0)

private theorem iterateMap_succ_outer {α : Type*} (g : α → α) :
    ∀ (k : Nat) (x : α), iterateMap g (k + 1) x = g (iterateMap g k x)
  | 0, _ => rfl
  | k + 1, x => iterateMap_succ_outer g k (g x)

private def differentiateIterAux {p : CoordinatePolynomial} {r : Rational} (f : FactorAt p r) :
    (k : Nat) → k ≤ f.order → { h : FactorAt (iterateMap derivative k p) r // h.order + k = f.order }
  | 0, _ => ⟨f, Nat.add_zero _⟩
  | k + 1, hk =>
    let ⟨prev, prevOrd⟩ := differentiateIterAux f k (Nat.le_of_succ_le hk)
    let prevRoot : (iterateMap derivative k p).eval r = 0 := prev.order_pos_iff.mp (by omega0)
    let next := (prev.differentiate prevRoot).ofEvalEq fun t => by rw [iterateMap_succ_outer]
    ⟨next, by change prev.order - 1 + (k + 1) = f.order; omega0⟩

/-- Iterate formal differentiation `k ≤ f.order` times at `r`, lowering the order by `k` while preserving
the right-hand sign. -/
def differentiateIter {p : CoordinatePolynomial} {r : Rational} (f : FactorAt p r)
    (k : Nat) (hk : k ≤ f.order) : FactorAt (iterateMap derivative k p) r :=
  (differentiateIterAux f k hk).1

/-- Iterated formal differentiation `k ≤ f.order` times lowers order by `k` and preserves the right-hand sign. -/
theorem order_sign_iterateDerivative {p : CoordinatePolynomial} {r : Rational} (f : FactorAt p r) :
    ∀ (k : Nat), k ≤ f.order → (h : FactorAt (iterateMap derivative k p) r) →
      h.order + k = f.order ∧ h.rightSign = f.rightSign
  | 0, _, h => ⟨(h.order_eq f).trans (Nat.add_zero _), (h.signs_eq f).2⟩
  | k + 1, hk, h => by
    have hk' : k ≤ f.order := Nat.le_of_succ_le hk
    let prev := f.differentiateIter k hk'
    obtain ⟨prevOrd, prevSign⟩ := order_sign_iterateDerivative f k hk' prev
    have prevRoot : (iterateMap derivative k p).eval r = 0 := prev.order_pos_iff.mp (by omega0)
    have stepEq : ∀ t, (derivative (iterateMap derivative k p)).eval t = (iterateMap derivative (k + 1) p).eval t :=
      fun t => by rw [iterateMap_succ_outer]
    let h' : FactorAt (derivative (iterateMap derivative k p)) r := h.ofEvalEq stepEq
    obtain ⟨stepOrd, stepSign⟩ := prev.order_sign_derivative prevRoot h'
    have hOrd : h'.order = h.order := rfl
    have hSign : h'.rightSign = h.rightSign := (h.signs_ofEvalEq stepEq).2
    exact ⟨by omega0, hSign.symm.trans (stepSign.trans prevSign)⟩

/-- Exact Taylor characterization of multiplicity: `f.order = m` iff the first `m` derivatives vanish at `r`
and the `m`-th derivative does not. -/
theorem order_eq_iff_derivatives (m : Nat) :
    f.order = m ↔
      (∀ k, k < m → (iterateMap derivative k p).eval r = 0) ∧ (iterateMap derivative m p).eval r ≠ 0 := by
  constructor
  · intro eq
    subst m
    refine ⟨fun k hk => ?_, ?_⟩
    · let hk' := f.differentiateIter k hk.le
      obtain ⟨ord, _⟩ := f.order_sign_iterateDerivative k hk.le hk'
      exact hk'.order_pos_iff.mp (by omega0)
    · let hm := f.differentiateIter f.order (Nat.le_refl _)
      obtain ⟨ord, _⟩ := f.order_sign_iterateDerivative f.order (Nat.le_refl _) hm
      exact hm.order_zero_iff.mp (by omega0)
  · rintro ⟨zeros, nonzero⟩
    rcases Nat.lt_trichotomy f.order m with lt | eq | gt
    · let h := f.differentiateIter f.order (Nat.le_refl _)
      obtain ⟨ord, _⟩ := f.order_sign_iterateDerivative f.order (Nat.le_refl _) h
      exact (h.order_zero_iff.mp (by omega0) (zeros f.order lt)).elim
    · exact eq
    · let h := f.differentiateIter m gt.le
      obtain ⟨ord, _⟩ := f.order_sign_iterateDerivative m gt.le h
      exact (nonzero (h.order_pos_iff.mp (by omega0))).elim

/-- Higher-order generalization of `jump_simple`: at any odd-order root, the signed jump equals the sign
of the first nonvanishing derivative `derivative^[f.order] p` at `r`. -/
theorem jump_odd_derivative {k : Nat} (ord : f.order = k + k + 1) :
    f.jump = sign ((iterateMap derivative f.order p).eval r) := by
  let h := f.differentiateIter f.order (Nat.le_refl _)
  obtain ⟨hOrd, hSign⟩ := f.order_sign_iterateDerivative f.order (Nat.le_refl _) h
  have regular : (iterateMap derivative f.order p).eval r ≠ 0 := h.order_zero_iff.mp (by omega0)
  rw [f.jump_odd ord, ← f.rightSign_eq, ← hSign, (h.signs_of_regular regular).2]

end Purelib.Polynomial.Dense.Rational.Roots.FactorAt

end
