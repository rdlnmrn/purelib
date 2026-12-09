module

public import Purelib.Polynomial.Dense.Rational.Roots.Order
public import Purelib.Data.Rat.Sign.Basic
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Dense.Rational.Sign.Endpoint
import Purelib.Algebra.Binomial.Parity
import Purelib.Data.Rat.Sign.Products
import Purelib.Data.Rat.Bounds.Scale
import Purelib.Data.Nat.Division
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Tactic.QuotientFreeOmega

/-! Rational one-sided signs at a finite-order zero or a regular point. -/

public section

namespace Purelib.Polynomial.Dense.Rational.Roots.FactorAt

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Sign.Products (sign_power)
open Purelib.Data.Rat.Sign.Basic (sign sign_mul sign_of_neg sign_of_pos sign_eq_of_mul_pos sign_zero)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Sign.Endpoint (endpointStabilityRadiusSq endpointStabilityRadiusSq_pos)

variable {p : CoordinatePolynomial} {r : Rational} (f : FactorAt p r)

/-- Sign immediately to the right of the retained parameter. -/
def rightSign : Int := sign (f.cofactor.eval r)

/-- Sign immediately to the left of the retained parameter. -/
def leftSign : Int := sign (f.cofactor.eval r) * (-1 : Int) ^ f.order

/-- The right sign is the sign of the regular cofactor at the parameter. -/
theorem rightSign_eq : f.rightSign = sign (f.cofactor.eval r) := (rfl)

/-- Moving to the left multiplies the right sign by the parity of the order. -/
theorem leftSign_eq : f.leftSign = f.rightSign * (-1 : Int) ^ f.order := (rfl)

/-- Transport along equality of evaluations preserves both one-sided signs. -/
theorem signs_ofEvalEq {q : CoordinatePolynomial} (same : ∀ t, q.eval t = p.eval t) :
    (f.ofEvalEq same).leftSign = f.leftSign ∧ (f.ofEvalEq same).rightSign = f.rightSign :=
  ⟨rfl, rfl⟩

/-- All exact factorizations at the same point give the same two local signs. -/
theorem signs_eq (g : FactorAt p r) : f.leftSign = g.leftSign ∧ f.rightSign = g.rightSign := by
  unfold leftSign rightSign
  rw [f.cofactor_eval_eq g r, f.order_eq g]
  exact ⟨rfl, rfl⟩

/-- Negative inertia of a regular scalar with the indicated sign. -/
@[expose] def negativeInertia (s : Int) : Int := if s < 0 then 1 else 0

/-- Signed local scalar spectral flow in the increasing parameter direction. -/
@[expose] def jump : Int := negativeInertia f.leftSign - negativeInertia f.rightSign

private theorem sign_unit {x : Rational} (regular : x ≠ 0) : sign x = 1 ∨ sign x = -1 := by
  rcases lt_trichotomy x 0 with neg | zero | pos
  · exact .inr (sign_of_neg neg)
  · exact (regular zero).elim
  · exact .inl (sign_of_pos pos)

/-- Both local signs are units, even when the value at the parameter vanishes. -/
theorem sign_cases :
    (f.leftSign = 1 ∨ f.leftSign = -1) ∧ (f.rightSign = 1 ∨ f.rightSign = -1) := by
  have left : f.leftSign = sign (f.cofactor.eval r * (-1 : Rational) ^ f.order) := by
    rw [f.leftSign_eq, f.rightSign_eq, sign_mul, sign_power, show sign (-1 : Rational) = -1 by decide]
  rw [left, f.rightSign_eq]
  exact ⟨sign_unit (Fraction.Field.mul_ne_zero_direct f.regular
    (Fraction.Field.pow_ne_zero_direct _ (by decide) _)), sign_unit f.regular⟩

/-- Twice the signed jump is the outgoing sign minus the incoming sign. -/
theorem two_mul_jump : 2 * f.jump = f.rightSign - f.leftSign := by
  obtain ⟨left, right⟩ := f.sign_cases
  unfold jump
  rcases left with l | l <;> rcases right with s | s <;> rw [l, s] <;> decide

/-- Positive squared tolerance for evaluating both one-sided signs inside an ambient interval. -/
def radiusSq (ambient : Interval.Bounds) : Rational := endpointStabilityRadiusSq f.cofactor ambient r

/-- The cofactor supplies a strictly positive tolerance even at a multiple zero. -/
theorem radiusSq_pos (ambient : Interval.Bounds) : 0 < f.radiusSq ambient :=
  endpointStabilityRadiusSq_pos _ _ _

/-- Inside the computed tolerance only the sign of the displacement can change the cofactor sign. -/
theorem sign_at (ambient : Interval.Bounds) {t : Rational} (hr : ambient.Contains r) (ht : ambient.Contains t)
    (near : (t - r) ^ 2 < f.radiusSq ambient) :
    sign (p.eval t) = f.rightSign * sign (t - r) ^ f.order := by
  unfold radiusSq endpointStabilityRadiusSq at near
  rw [ite_eq_right f.regular] at near
  have bound := Purelib.Data.Rat.Bounds.Scale.coefficient_mul_lt_of_radius_lt_div_add_one
    (Bounds.Lipschitz.denseHornerSqBounds_nonneg f.cofactor ambient).2
    (Fraction.Order.Arithmetic.sq_nonneg_direct _) near
  have same := sign_eq_of_mul_pos (Purelib.Data.Rat.Sign.Products.mul_pos_of_sub_sq_lt_sq
    ((Bounds.Lipschitz.eval_sub_sq_le f.cofactor ambient ht hr).trans_lt bound))
  rw [f.factor, sign_mul, sign_power, same]
  rfl

/-- The computed left sign agrees with every sufficiently close point on the left. -/
theorem sign_before (ambient : Interval.Bounds) {t : Rational} (hr : ambient.Contains r) (ht : ambient.Contains t)
    (near : (t - r) ^ 2 < f.radiusSq ambient) (before : t < r) : sign (p.eval t) = f.leftSign := by
  rw [f.sign_at ambient hr ht near, sign_of_neg (Fraction.Order.Arithmetic.sub_neg_direct before)]
  rfl

/-- The computed right sign agrees with every sufficiently close point on the right. -/
theorem sign_after (ambient : Interval.Bounds) {t : Rational} (hr : ambient.Contains r) (ht : ambient.Contains t)
    (near : (t - r) ^ 2 < f.radiusSq ambient) (after : r < t) : sign (p.eval t) = f.rightSign := by
  rw [f.sign_at ambient hr ht near, sign_of_pos (Fraction.Order.Arithmetic.sub_pos_direct after), one_pow, mul_one]

/-- At an ordinary endpoint both one-sided signs are the sign of its value. -/
theorem signs_of_regular (clear : p.eval r ≠ 0) :
    f.leftSign = sign (p.eval r) ∧ f.rightSign = sign (p.eval r) := by
  have zero := f.order_zero_iff.mpr clear
  have h := f.factor r
  rw [zero, pow_zero, mul_one] at h
  unfold leftSign rightSign
  rw [zero, pow_zero, mul_one, h]
  exact ⟨rfl, rfl⟩

/-- A zero of even order contributes zero, irrespective of the sign of the cofactor. -/
theorem jump_even {k : Nat} (order : f.order = k + k) : f.jump = 0 := by
  have parity := Purelib.Algebra.Binomial.Parity.neg_pow_even (1 : Int) k
  rw [one_pow] at parity
  unfold jump leftSign rightSign
  rw [order, parity, mul_one, sub_self]

/-- At odd order the contribution equals the sign of the nonvanishing cofactor. -/
theorem jump_odd {k : Nat} (order : f.order = k + k + 1) : f.jump = sign (f.cofactor.eval r) := by
  have parity := Purelib.Algebra.Binomial.Parity.neg_pow_odd (1 : Int) k
  rw [one_pow] at parity
  unfold jump
  rw [f.leftSign_eq, order, parity, ← f.rightSign_eq]
  rcases f.sign_cases.2 with s | s <;> rw [s] <;> decide

/-- A regular point contributes zero signed flow. -/
theorem jump_of_regular (clear : p.eval r ≠ 0) : f.jump = 0 :=
  f.jump_even (k := 0) (f.order_zero_iff.mpr clear)

/-- A local crossing contributes zero flow precisely when its order is even. -/
theorem jump_eq_zero_iff : f.jump = 0 ↔ f.order % 2 = 0 := by
  have div := Purelib.Data.Nat.Division.mod_add_div f.order 2
  have lt : f.order % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases even : f.order % 2 = 0
  · rw [even] at div ⊢
    exact ⟨fun _ => rfl, fun _ => f.jump_even (k := f.order / 2) (by omega0)⟩
  · have odd : f.order % 2 = 1 := by omega0
    rw [odd] at div
    have j := f.jump_odd (k := f.order / 2) (by omega0)
    rw [← f.rightSign_eq] at j
    refine ⟨fun zero => ?_, fun h => (even h).elim⟩
    rcases f.sign_cases.2 with s | s <;> rw [s] at j <;> omega0

/-- Every local signed scalar jump lies in `{-1, 0, 1}`. -/
theorem jump_cases : f.jump = -1 ∨ f.jump = 0 ∨ f.jump = 1 := by
  obtain ⟨left, right⟩ := f.sign_cases
  unfold jump
  rcases left with l | l <;> rcases right with s | s <;> rw [l, s] <;> decide

/-- Scaling by a nonzero rational preserves order and multiplies both one-sided signs and the jump by `sign c`. -/
theorem crossing_scale {c : Rational} (hc : c ≠ 0) (h : FactorAt (DensePolynomial.scale c p) r) :
    h.order = f.order ∧ h.leftSign = sign c * f.leftSign ∧ h.rightSign = sign c * f.rightSign ∧
      h.jump = sign c * f.jump := by
  have ord : h.order = f.order := h.order_eq (f.scale hc)
  have same := h.signs_eq (f.scale hc)
  have right : h.rightSign = sign c * f.rightSign := by
    rw [same.2, rightSign_eq, rightSign_eq f]
    change sign ((DensePolynomial.scale c f.cofactor).eval r) = _
    rw [DensePolynomial.eval_scale, sign_mul]
  have left : h.leftSign = sign c * f.leftSign := by
    rw [h.leftSign_eq, ord, right, f.leftSign_eq, mul_assoc]
  have jumpEq : h.jump = sign c * f.jump := by
    have twice : 2 * h.jump = 2 * (sign c * f.jump) := by
      rw [h.two_mul_jump, right, left, ← mul_sub, ← f.two_mul_jump, mul_left_comm]
    omega0
  exact ⟨ord, left, right, jumpEq⟩

/-- Negating a polynomial preserves order and negates both one-sided signs and the signed jump. -/
theorem crossing_neg (h : FactorAt (-p) r) :
    h.order = f.order ∧ h.leftSign = -f.leftSign ∧ h.rightSign = -f.rightSign ∧ h.jump = -f.jump := by
  let scaled : FactorAt (DensePolynomial.scale (-1) p) r :=
    h.ofEvalEq fun t => by rw [DensePolynomial.eval_scale, DensePolynomial.eval_neg, neg_mul, one_mul]
  obtain ⟨ord, left, right, jumpEq⟩ := f.crossing_scale (c := -1) (by decide) scaled
  have s : sign (-1 : Rational) = -1 := by decide
  rw [s] at left right jumpEq
  change h.leftSign = -1 * f.leftSign at left
  change h.rightSign = -1 * f.rightSign at right
  change h.jump = -1 * f.jump at jumpEq
  exact ⟨ord, by omega0, by omega0, by omega0⟩

/-- Negative-inertia change from the value at the initial endpoint to its interior side. -/
@[expose] def initialJump : Int := negativeInertia (sign (p.eval r)) - negativeInertia f.rightSign

/-- Negative-inertia change from the interior side to the value at the terminal endpoint. -/
@[expose] def terminalJump : Int := negativeInertia f.leftSign - negativeInertia (sign (p.eval r))

/-- The two half-endpoint inertia drops always sum to the full local jump, at both regular and singular points. -/
theorem initialJump_add_terminalJump : f.initialJump + f.terminalJump = f.jump := by
  unfold initialJump terminalJump jump
  omega0

/-- At a root, the initial endpoint jump is the negated inward negative inertia. -/
theorem initialJump_of_root (root : p.eval r = 0) : f.initialJump = -negativeInertia f.rightSign := by
  unfold initialJump
  rw [root, sign_zero]
  change 0 - _ = _
  omega0

/-- At a root, the terminal endpoint jump is the incoming negative inertia. -/
theorem terminalJump_of_root (root : p.eval r = 0) : f.terminalJump = negativeInertia f.leftSign := by
  unfold terminalJump
  rw [root, sign_zero]
  change _ - 0 = _
  omega0

/-- A regular endpoint contributes zero in either position. -/
theorem endpoint_jumps_of_regular (clear : p.eval r ≠ 0) : f.initialJump = 0 ∧ f.terminalJump = 0 := by
  obtain ⟨before, after⟩ := f.signs_of_regular clear
  rw [initialJump, terminalJump, before, after, sub_self]
  exact ⟨rfl, rfl⟩

/-- A shared singular endpoint contributes once, using the incoming and outgoing scalar signs. -/
@[expose] def joinJump {q : CoordinatePolynomial} (outgoing : FactorAt q r) : Int :=
  negativeInertia f.leftSign - negativeInertia outgoing.rightSign

/-- The shared-endpoint contribution is the inertia drop between the actual two one-sided evaluations. -/
theorem joinJump_eq {q : CoordinatePolynomial} (outgoing : FactorAt q r) (a b : Interval.Bounds)
    {x y : Rational} (ra : a.Contains r) (xa : a.Contains x) (rb : b.Contains r) (yb : b.Contains y)
    (nx : (x - r) ^ 2 < f.radiusSq a) (ny : (y - r) ^ 2 < outgoing.radiusSq b)
    (before : x < r) (after : r < y) :
    f.joinJump outgoing = negativeInertia (sign (p.eval x)) - negativeInertia (sign (q.eval y)) := by
  rw [f.sign_before a ra xa nx before, outgoing.sign_after b rb yb ny after]
  rfl

end Purelib.Polynomial.Dense.Rational.Roots.FactorAt

end
