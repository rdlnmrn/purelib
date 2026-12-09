module

public import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic
import Purelib.RootIsolation.Sturm.Count.Localization
import Purelib.RootIsolation.Sturm.Count.Comparison
import Purelib.Tactic.QuotientFreeOmega

/-! Counting the distinct zeros of a monotone rational polynomial on a sign-changing interval. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Scalar

open Purelib.Algebra.Galois
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order.Arithmetic (neg_le_neg_direct)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.RootIsolation.Sturm.Count
open Purelib.RootIsolation.Sturm.Count.Basic (cellCount2)
open Sign.Basic (sign_of_neg sign_of_pos)

/-- An isolated algebraic zero of a polynomial bounded by its endpoint values on the cut
necessarily crosses upward (`jump = 1`). -/
theorem AlgebraicEvent.jump_of_nondecreasing {p : CoordinatePolynomial} (e : AlgebraicEvent p)
    (mono : ∀ x, e.cell.interval.Contains x →
      p.eval e.cell.interval.lower ≤ p.eval x ∧ p.eval x ≤ p.eval e.cell.interval.upper) : e.jump = 1 := by
  obtain ⟨r⟩ := e.inhabited
  have nz := DensePolynomial.isZero_false_of_eval_ne e.lowerClear
  have lower : p.eval e.cell.interval.lower < 0 := by
    rcases lt_or_gt_of_ne e.lowerClear with neg | pos
    · exact neg
    · have impossible := pos_at_root_of_floor e.cell nz r pos (fun t ht => (mono t ht).1)
      rw [show evalPolyRing r.embedding.ringMap p r.point = 0 from r.is_root] at impossible
      exact (r.order.not_pos_zero impossible).elim
  have upper : 0 < p.eval e.cell.interval.upper := by
    rcases lt_or_gt_of_ne e.upperClear with neg | pos
    · have impossible := neg_at_root_of_ceiling e.cell nz r neg (fun t ht => (mono t ht).2)
      rw [show evalPolyRing r.embedding.ringMap p r.point = 0 from r.is_root, neg_zero] at impossible
      exact (r.order.not_pos_zero impossible).elim
    · exact pos
  have twice := e.two_mul_jump
  rw [sign_of_neg lower, sign_of_pos upper] at twice
  omega0

/-- An isolated algebraic zero of a polynomial bounded above by its left endpoint and below by its right
endpoint on the cut necessarily crosses downward (`jump = -1`). -/
theorem AlgebraicEvent.jump_of_nonincreasing {p : CoordinatePolynomial} (e : AlgebraicEvent p)
    (anti : ∀ x, e.cell.interval.Contains x →
      p.eval e.cell.interval.upper ≤ p.eval x ∧ p.eval x ≤ p.eval e.cell.interval.lower) : e.jump = -1 := by
  obtain ⟨r⟩ := e.inhabited
  have nz := DensePolynomial.isZero_false_of_eval_ne e.lowerClear
  have lower : 0 < p.eval e.cell.interval.lower := by
    rcases lt_or_gt_of_ne e.lowerClear with neg | pos
    · have impossible := neg_at_root_of_ceiling e.cell nz r neg (fun t ht => (anti t ht).2)
      rw [show evalPolyRing r.embedding.ringMap p r.point = 0 from r.is_root, neg_zero] at impossible
      exact (r.order.not_pos_zero impossible).elim
    · exact pos
  have upper : p.eval e.cell.interval.upper < 0 := by
    rcases lt_or_gt_of_ne e.upperClear with neg | pos
    · exact neg
    · have impossible := pos_at_root_of_floor e.cell nz r pos (fun t ht => (anti t ht).1)
      rw [show evalPolyRing r.embedding.ringMap p r.point = 0 from r.is_root] at impossible
      exact (r.order.not_pos_zero impossible).elim
  have twice := e.two_mul_jump
  rw [sign_of_pos lower, sign_of_neg upper] at twice
  omega0

/-- A nondecreasing rational polynomial crossing from negative to positive has one distinct algebraic zero.
Constant stretches or higher root multiplicity require no separate hypotheses. -/
theorem count_two_of_nondecreasing {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : p.eval cell.interval.lower < 0) (hi : 0 < p.eval cell.interval.upper)
    (mono : ∀ x y, cell.interval.Contains x → cell.interval.Contains y → x ≤ y → p.eval x ≤ p.eval y) :
    cellCount2 p cell = 2 := by
  let a := algebraicInventory p cell lo.ne hi.ne'
  have unit (e : AlgebraicEvent p) (mem : e ∈ a.events) : e.jump = 1 := by
    have fits := a.refines e mem
    apply AlgebraicEvent.jump_of_nondecreasing
    intro x hx
    have inside := And.intro (fits.1.trans hx.1) (hx.2.trans fits.2)
    exact ⟨mono _ _ ⟨fits.1, e.cell.proper.le.trans fits.2⟩ inside hx.1,
      mono _ _ inside ⟨fits.1.trans e.cell.proper.le, fits.2⟩ hx.2⟩
  have sum (events : List (AlgebraicEvent p)) (ones : ∀ e ∈ events, e.jump = 1) :
      (events.map AlgebraicEvent.jump).sum = (events.length : Int) := by
    induction events with
    | nil => rfl
    | cons e es ih =>
      change e.jump + (es.map AlgebraicEvent.jump).sum = ((es.length + 1 : Nat) : Int)
      rw [ones e (.head _), ih (fun f m => ones f (.tail _ m))]
      omega0
  have flow := a.total
  rw [sum a.events unit, sign_of_neg lo, sign_of_pos hi] at flow
  change (a.events.length : Int) = 1 at flow
  rw [a.count, flow]
  rfl

/-- A nonincreasing rational polynomial crossing from positive to negative has one distinct algebraic zero. -/
theorem count_two_of_nonincreasing {p : CoordinatePolynomial} (cell : Interval.Proper.Cell)
    (lo : 0 < p.eval cell.interval.lower) (hi : p.eval cell.interval.upper < 0)
    (mono : ∀ x y, cell.interval.Contains x → cell.interval.Contains y → x ≤ y → p.eval y ≤ p.eval x) :
    cellCount2 p cell = 2 := by
  rw [count_neg cell lo.ne' hi.ne]
  apply count_two_of_nondecreasing
  · rw [DensePolynomial.eval_neg]
    simpa only [neg_zero] using Fraction.Order.Arithmetic.neg_lt_neg_direct lo
  · rw [DensePolynomial.eval_neg]
    simpa only [neg_zero] using Fraction.Order.Arithmetic.neg_lt_neg_direct hi
  · intro x y hx hy le
    rw [DensePolynomial.eval_neg, DensePolynomial.eval_neg]
    exact neg_le_neg_direct (mono _ _ hx hy le)

end Purelib.LinearAlgebra.SpectralFlow.Scalar

end
