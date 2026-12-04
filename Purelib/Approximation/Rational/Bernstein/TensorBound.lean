module
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! Finite rational bounds for a normalized rectangular weighted sample. -/

namespace Purelib.Approximation.Rational.Bernstein.TensorBound

open Purelib.Data.Rat
open Purelib.Algebra
open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational

/-- Two square bounds yield a fourfold bound on their squared difference. -/
private theorem difference_sq_le_four (a b M : Fraction.Rational)
    (ha : a ^ 2 ≤ M) (hb : b ^ 2 ≤ M) : (a - b) ^ 2 ≤ 4 * M := by
  have square := Order.Arithmetic.sq_nonneg_direct (a + b)
  have sum := Order.Arithmetic.add_le_add_direct ha hb
  have twice := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct sum (by decide : (0 : Fraction.Rational) ≤ 2)
  apply Order.Arithmetic.le_of_sub_nonneg_direct
  have gap : 0 ≤ 2 * (a ^ 2 + b ^ 2) - (a - b) ^ 2 := by
    exact square.trans_eq (by ring1)
  have gap2 := Order.Arithmetic.sub_nonneg_direct twice
  have both := Order.Arithmetic.add_le_add_direct gap gap2
  exact both.trans_eq (by ring1)

/-- A distant displacement pays for the full square bound. -/
private theorem pointwise (a b x y M delta epsilon : Fraction.Rational)
    (hm : 0 ≤ M) (hd : 0 < delta) (he : 0 ≤ epsilon)
    (ha : a ^ 2 ≤ M) (hb : b ^ 2 ≤ M)
    (near : x ^ 2 ≤ delta → y ^ 2 ≤ delta → (a - b) ^ 2 ≤ epsilon) :
    (a - b) ^ 2 ≤ epsilon + (4 * M / delta) * (x ^ 2 + y ^ 2) := by
  have nonnegC : 0 ≤ 4 * M / delta := Order.Field.div_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct (by decide) hm) hd.le
  have sx := Order.Arithmetic.sq_nonneg_direct x
  have sy := Order.Arithmetic.sq_nonneg_direct y
  have payment : 0 ≤ (4 * M / delta) * (x ^ 2 + y ^ 2) :=
    Order.Arithmetic.mul_nonneg_direct nonnegC (add_nonneg sx sy)
  by_cases hx : x ^ 2 ≤ delta
  · by_cases hy : y ^ 2 ≤ delta
    · exact (near hx hy).trans (by
        have t := Order.Arithmetic.add_le_add_direct (show epsilon ≤ epsilon from le_rfl) payment
        exact (show epsilon + 0 = epsilon by ring1).symm.le.trans t)
    · have large : delta ≤ x ^ 2 + y ^ 2 := by
        have ly : delta ≤ y ^ 2 := (Order.Arithmetic.lt_of_not_ge_direct hy).le
        have t := Order.Arithmetic.add_le_add_direct sx ly
        exact (show 0 + delta = delta by ring1).symm.le.trans t
      have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct large nonnegC
      have paid : 4 * M ≤ (4 * M / delta) * (x ^ 2 + y ^ 2) := by
        apply (show (4 * M / delta) * delta = 4 * M from Field.div_mul_cancel_of_ne _ _ hd.ne').symm.le.trans
        exact scaled
      have t := Order.Arithmetic.add_le_add_direct he paid
      exact (difference_sq_le_four a b M ha hb).trans ((show 0 + 4 * M = 4 * M by ring1).symm.le.trans t)
  · have large : delta ≤ x ^ 2 + y ^ 2 := by
      have lx : delta ≤ x ^ 2 := (Order.Arithmetic.lt_of_not_ge_direct hx).le
      have t := Order.Arithmetic.add_le_add_direct lx sy
      exact (show delta + 0 = delta by ring1).symm.le.trans t
    have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct large nonnegC
    have paid : 4 * M ≤ (4 * M / delta) * (x ^ 2 + y ^ 2) := by
      apply (show (4 * M / delta) * delta = 4 * M from Field.div_mul_cancel_of_ne _ _ hd.ne').symm.le.trans
      exact scaled
    have t := Order.Arithmetic.add_le_add_direct he paid
    exact (difference_sq_le_four a b M ha hb).trans ((show 0 + 4 * M = 4 * M by ring1).symm.le.trans t)

/-- A normalized rectangular rational sample has a finite variance tail bound.

The original ordered weights may vanish. The near-region hypothesis applies
only when both squared displacements are at most `delta`; the remaining mass
is paid by the two weighted second moments with the explicit factor `4*M/delta`. -/
public theorem weighted_tail {nx ny : Nat} (wx : Fin nx → Fraction.Rational)
    (wy : Fin ny → Fraction.Rational) (dx : Fin nx → Fraction.Rational)
    (dy : Fin ny → Fraction.Rational) (value : Fraction.Rational)
    (samples : Fin nx → Fin ny → Fraction.Rational) (M delta epsilon : Fraction.Rational)
    (wxNonneg : ∀ i, 0 ≤ wx i) (wyNonneg : ∀ j, 0 ≤ wy j)
    (wxMass : sumFin wx = 1) (wyMass : sumFin wy = 1)
    (MNonneg : 0 ≤ M) (deltaPos : 0 < delta) (epsilonNonneg : 0 ≤ epsilon)
    (valueBound : value ^ 2 ≤ M) (sampleBound : ∀ i j, samples i j ^ 2 ≤ M)
    (near : ∀ i j, dx i ^ 2 ≤ delta → dy j ^ 2 ≤ delta →
      (value - samples i j) ^ 2 ≤ epsilon) :
    (value - sumFin (fun i => sumFin (fun j => samples i j * (wx i * wy j)))) ^ 2 ≤
      epsilon + (4 * M / delta) *
        (sumFin (fun i => wx i * dx i ^ 2) + sumFin (fun j => wy j * dy j ^ 2)) := by
  let c := 4 * M / delta
  let row := fun i => sumFin (fun j => wy j * (value - samples i j))
  have rowEq (i : Fin nx) : row i = value - sumFin (fun j => wy j * samples i j) := by
    have expanded := sumFin_congr (fun j : Fin ny =>
      show wy j * (value - samples i j) = wy j * value - wy j * samples i j by ring1)
    exact expanded.trans (by rw [sumFin_sub, sumFin_mul_right, wyMass]; ring1)
  have center : sumFin (fun i => wx i * row i) =
      value - sumFin (fun i => sumFin (fun j => samples i j * (wx i * wy j))) := by
    have expanded := sumFin_congr (fun i : Fin nx =>
      show wx i * row i = wx i * value - sumFin (fun j => samples i j * (wx i * wy j)) by
        rw [rowEq]
        have terms := sumFin_congr (fun j : Fin ny =>
          show samples i j * (wx i * wy j) = wx i * (wy j * samples i j) by ring1)
        rw [terms, sumFin_mul_left]
        ring1)
    exact expanded.trans (by rw [sumFin_sub, sumFin_mul_right, wxMass]; ring1)
  have outer := Squares.weighted_sum_sq_le wx row wxNonneg
  rw [wxMass, one_mul] at outer
  have rowBound (i : Fin nx) : row i ^ 2 ≤
      sumFin (fun j => wy j * (value - samples i j) ^ 2) := by
    have inner := Squares.weighted_sum_sq_le wy (fun j => value - samples i j) wyNonneg
    rw [wyMass, one_mul] at inner
    exact inner
  have first := FiniteSum.Rational.Order.IndexedBudget.sumFin_le (fun i : Fin nx =>
    Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (rowBound i) (wxNonneg i))
  have innerBound (i : Fin nx) :
      sumFin (fun j => wy j * (value - samples i j) ^ 2) ≤
        epsilon + c * (dx i ^ 2 + sumFin (fun j => wy j * dy j ^ 2)) := by
    have bounded := FiniteSum.Rational.Order.IndexedBudget.sumFin_le (fun j : Fin ny =>
      Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
        (pointwise value (samples i j) (dx i) (dy j) M delta epsilon MNonneg deltaPos
          epsilonNonneg valueBound (sampleBound i j) (near i j)) (wyNonneg j))
    apply bounded.trans_eq
    have expanded := sumFin_congr (fun j : Fin ny =>
      show wy j * (epsilon + c * (dx i ^ 2 + dy j ^ 2)) =
        wy j * epsilon + (c * dx i ^ 2) * wy j + c * (wy j * dy j ^ 2) by ring1)
    exact expanded.trans (by
      rw [sumFin_add, sumFin_add, sumFin_mul_right, sumFin_mul_left, sumFin_mul_left, wyMass]
      ring1)
  have second := FiniteSum.Rational.Order.IndexedBudget.sumFin_le (fun i : Fin nx =>
    Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (innerBound i) (wxNonneg i))
  have finish : sumFin (fun i => wx i *
      (epsilon + c * (dx i ^ 2 + sumFin (fun j => wy j * dy j ^ 2)))) =
      epsilon + c * (sumFin (fun i => wx i * dx i ^ 2) +
        sumFin (fun j => wy j * dy j ^ 2)) := by
    have expanded := sumFin_congr (fun i : Fin nx =>
      show wx i * (epsilon + c * (dx i ^ 2 + sumFin (fun j => wy j * dy j ^ 2))) =
        wx i * epsilon + c * (wx i * dx i ^ 2) +
          (c * sumFin (fun j => wy j * dy j ^ 2)) * wx i by ring1)
    exact expanded.trans (by
      rw [sumFin_add, sumFin_add, sumFin_mul_right, sumFin_mul_left, sumFin_mul_left, wxMass]
      ring1)
  exact (congrArg (fun z : Fraction.Rational => z ^ 2) center).symm.le.trans
    (outer.trans (first.trans (second.trans_eq finish)))

end Purelib.Approximation.Rational.Bernstein.TensorBound
