module

public import Purelib.Polynomial.Dense.Rational.Composition
public import Purelib.Polynomial.Dense.Rational.Roots.Product
import Purelib.Polynomial.Dense.Rational.Nonzero.Witness
import Purelib.Tactic.Ring

/-! Multiplicity, one-sided signs and signed jumps under rational polynomial reparametrization. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Roots.FactorAt

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Composition (eval_compose)

variable {p q : CoordinatePolynomial} {r : Rational}
    (f : FactorAt p (q.eval r)) (g : FactorAt (q - DensePolynomial.constant (q.eval r)) r)

private theorem outer_regular : (Composition.compose f.cofactor q).eval r ≠ 0 := by
  rw [eval_compose]
  exact f.regular

private theorem eval_composite_factor (t : Rational) :
    (Composition.compose p q).eval t =
      (Composition.compose f.cofactor q * Power.power (q - DensePolynomial.constant (q.eval r)) f.order).eval t := by
  rw [DensePolynomial.eval_mul, Power.eval_power, DensePolynomial.eval_sub, DensePolynomial.eval_constant,
    eval_compose, eval_compose, f.factor]

/-- Compose two local factorizations using the inner displacement from its value at the parameter.

The cofactor is the pulled-back outer cofactor times the inner displacement cofactor to the outer order. -/
@[expose] def compose : FactorAt (Composition.compose p q) r :=
  let outer := ofRegular (p := Composition.compose f.cofactor q) (r := r) (by exact f.outer_regular)
  (outer.mul (g.power f.order)).ofEvalEq (by exact f.eval_composite_factor)

/-- The exact order of a composition multiplies the outer order by the order of the inner displacement. -/
theorem order_compose (h : FactorAt (Composition.compose p q) r) : h.order = g.order * f.order :=
  (h.order_eq (f.compose g)).trans (Nat.zero_add _)

private theorem sign_select (s : Int) (unit : s = 1 ∨ s = -1) :
    f.rightSign * s ^ f.order = if s = 1 then f.rightSign else f.leftSign := by
  rcases unit with pos | neg
  · rw [pos, one_pow, mul_one, ite_eq_left rfl]
  · rw [neg, ite_eq_right (by decide), f.leftSign_eq]

/-- Each side of a composition reads the outer sign on the side approached by the inner displacement. -/
theorem signs_compose (h : FactorAt (Composition.compose p q) r) :
    h.leftSign = (if g.leftSign = 1 then f.rightSign else f.leftSign) ∧
      h.rightSign = (if g.rightSign = 1 then f.rightSign else f.leftSign) := by
  let outer := ofRegular f.outer_regular
  let powered := g.power f.order
  let product := h.ofEvalEq fun t => (f.eval_composite_factor t).symm
  have sides := outer.signs_mul powered product
  have regular := outer.signs_of_regular f.outer_regular
  rw [eval_compose, ← f.rightSign_eq] at regular
  obtain ⟨left, right⟩ := g.signs_power f.order powered
  have transport := h.signs_ofEvalEq fun t => (f.eval_composite_factor t).symm
  change product.leftSign = h.leftSign ∧ product.rightSign = h.rightSign at transport
  rw [transport.1, transport.2] at sides
  rw [regular.1, regular.2, left, right, f.sign_select _ g.sign_cases.1, f.sign_select _ g.sign_cases.2] at sides
  exact sides

/-- The signed jump of a polynomial composition is the product of the outer and displacement jumps. -/
theorem jump_compose (h : FactorAt (Composition.compose p q) r) : h.jump = f.jump * g.jump := by
  obtain ⟨left, right⟩ := f.signs_compose g h
  obtain ⟨before, after⟩ := g.sign_cases
  unfold jump
  rw [left, right]
  rcases before with a | a <;> rcases after with b | b <;> rw [a, b]
  · change _ - _ = _ * (0 - 0 : Int)
    ring1
  · change negativeInertia f.rightSign - negativeInertia f.leftSign = _ * (0 - 1 : Int)
    ring1
  · change negativeInertia f.leftSign - negativeInertia f.rightSign = _ * (1 - 0 : Int)
    ring1
  · change _ - _ = _ * (1 - 1 : Int)
    ring1

/-- A constant inner polynomial gives order zero, jump zero, and both signs equal to the outer value's sign. -/
theorem crossing_compose_constant (constant : ∀ t, q.eval t = q.eval r) (h : FactorAt (Composition.compose p q) r) :
    h.order = 0 ∧ h.jump = 0 ∧
      h.leftSign = Purelib.Data.Rat.Sign.Basic.sign (p.eval (q.eval r)) ∧
      h.rightSign = Purelib.Data.Rat.Sign.Basic.sign (p.eval (q.eval r)) := by
  have value (t : Rational) : (Composition.compose p q).eval t = p.eval (q.eval r) := by
    rw [eval_compose, constant t]
  have regular := fun z => h.constant_ne_zero value ((value r).symm.trans z)
  have sides := h.signs_of_regular regular
  rw [eval_compose] at sides
  exact ⟨h.order_zero_iff.mpr regular, h.jump_of_regular regular, sides.1, sides.2⟩

private theorem constant_of_zero_displacement (zero : (q - DensePolynomial.constant (q.eval r)).isZero = true)
    (t : Rational) : q.eval t = q.eval r := by
  have value := DensePolynomial.eval_eq_zero_of_isZero zero t
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_constant] at value
  calc
    _ = (q.eval t - q.eval r) + q.eval r := by ring1
    _ = _ := by rw [value, zero_add]

/-- A composition vanishes identically exactly for a zero outer polynomial or a constant inner
polynomial whose value is an outer root. All tests use finite rational coefficient tables. -/
theorem isZero_compose_iff (p q : CoordinatePolynomial) (r : Rational) :
    (Composition.compose p q).isZero = true ↔ p.isZero = true ∨
      (q - DensePolynomial.constant (q.eval r)).isZero = true ∧ p.eval (q.eval r) = 0 := by
  constructor
  · intro zero
    cases outer : p.isZero with
    | true => exact .inl rfl
    | false =>
      apply Or.inr
      have value := DensePolynomial.eval_eq_zero_of_isZero zero r
      rw [eval_compose] at value
      refine ⟨?_, value⟩
      cases inner : (q - DensePolynomial.constant (q.eval r)).isZero with
      | true => rfl
      | false =>
        let f := factorAt p outer (q.eval r)
        let g := factorAt _ inner r
        exact Bool.noConfusion ((f.compose g).nonzero.symm.trans zero)
  · intro vanished
    apply Nonzero.Witness.isZero_of_all_zero
    intro t
    rw [eval_compose]
    rcases vanished with outer | ⟨inner, root⟩
    · exact DensePolynomial.eval_eq_zero_of_isZero outer _
    · rw [constant_of_zero_displacement inner t, root]

/-- Any certified factorization of a composition automatically guarantees the outer polynomial is nonzero. -/
theorem isZero_outer_of_compose (h : FactorAt (Composition.compose p q) r) : p.isZero = false := by
  cases outer : p.isZero with
  | false => rfl
  | true => exact Bool.noConfusion (h.nonzero.symm.trans ((isZero_compose_iff p q r).mpr (.inl outer)))

/-- Compute both composition laws from the inner coefficients alone once the outer and composite
factors are given. A constant displacement contributes order and jump zero. -/
theorem order_jump_compose (h : FactorAt (Composition.compose p q) r) :
    (h.order, h.jump) =
      if nz : (q - DensePolynomial.constant (q.eval r)).isZero = false then
        let inner := factorAt _ nz r
        (inner.order * f.order, f.jump * inner.jump)
      else (0, 0) := by
  by_cases nz : (q - DensePolynomial.constant (q.eval r)).isZero = false
  · rw [dite_eq_left nz]
    let inner := factorAt _ nz r
    exact Prod.ext (f.order_compose inner h) (f.jump_compose inner h)
  · rw [dite_eq_right nz]
    have zero : (q - DensePolynomial.constant (q.eval r)).isZero = true := by
      cases z : (q - DensePolynomial.constant (q.eval r)).isZero with
      | false => exact (nz z).elim
      | true => rfl
    have flat := crossing_compose_constant (constant_of_zero_displacement zero) h
    exact Prod.ext flat.1 flat.2.1

end Purelib.Polynomial.Dense.Rational.Roots.FactorAt

end
