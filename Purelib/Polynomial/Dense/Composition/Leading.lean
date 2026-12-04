module

public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Polynomial.Dense.Leading
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.Nat.Multiplication

/-!
# Leading terms of finite Horner substitution

A dense composition scans the original descending coefficient table. If the
inner polynomial has positive degree, each step after the first nonzero outer
coefficient strictly raises the degree, so its new constant cannot change the
leading term. The results refer directly to the original fold and tables.
-/

public section

namespace Purelib.Polynomial.Dense.Composition.Leading

open Purelib.Algebra.Field
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.List

variable {K : Type} [ExplicitField K] [DecidableEq K]

/-- One Horner step multiplies the leading terms and adds a lower constant.

The inner degree must be positive. A zero constant is handled through the
original normalization operation, since its singleton table is not normalized. -/
theorem step {accumulator inner : DensePolynomial K}
    {degree innerDegree : Nat} {coefficient innerCoefficient : K}
    (accumulatorLeading : Leading.LeadingTerm accumulator degree coefficient)
    (innerLeading : Leading.LeadingTerm inner innerDegree innerCoefficient)
    (innerPositive : 0 < innerDegree) (constant : K) :
    Leading.LeadingTerm (accumulator * inner + DensePolynomial.constant constant)
      (degree + innerDegree) (coefficient * innerCoefficient) := by
  have product := accumulatorLeading.mul innerLeading
  by_cases constantZero : constant = 0
  · subst constant
    rw [DensePolynomial.add_constant_zero, DensePolynomial.normalize_mul]
    exact product
  · have constantLeading := Leading.LeadingTerm.constant constantZero
    have below : Leading.DegreeBelow (DensePolynomial.constant constant) (degree + innerDegree) :=
      constantLeading.atMost.toBelowSucc.mono
        (innerPositive.trans_le (Nat.le_add_left innerDegree degree))
    exact product.addBelow below

/-- Scan a finite descending coefficient tail after an already nonzero accumulator.

The original list and multiplication/addition fold are retained. Each input
coefficient increases the accumulator degree by the inner degree and multiplies
its leading coefficient by the inner leading coefficient. -/
theorem foldl_shape {inner : DensePolynomial K} {innerDegree : Nat} {innerCoefficient : K}
    (innerLeading : Leading.LeadingTerm inner innerDegree innerCoefficient)
    (innerPositive : 0 < innerDegree) :
    ∀ (coefficients : List K) (accumulator : DensePolynomial K)
      (degree : Nat) (coefficient : K),
      Leading.LeadingTerm accumulator degree coefficient →
      Leading.LeadingTerm
        (coefficients.foldl
          (fun current value => current * inner + DensePolynomial.constant value) accumulator)
        (degree + coefficients.length * innerDegree)
        (coefficient * innerCoefficient ^ coefficients.length)
  | [], accumulator, degree, coefficient, current => by
      change Leading.LeadingTerm accumulator (degree + 0 * innerDegree)
        (coefficient * innerCoefficient ^ 0)
      apply Leading.LeadingTerm.of_equal rfl ?_ ?_ current
      · exact (congrArg (degree + ·) (Nat.zero_mul innerDegree)).trans (Nat.add_zero degree)
      · exact (congrArg (coefficient * ·) (pow_zero innerCoefficient)).trans (mul_one coefficient)
  | constant :: remaining, accumulator, degree, coefficient, current => by
      change Leading.LeadingTerm
        (remaining.foldl
          (fun current value => current * inner + DensePolynomial.constant value)
          (accumulator * inner + DensePolynomial.constant constant))
        (degree + (remaining.length + 1) * innerDegree)
        (coefficient * innerCoefficient ^ (remaining.length + 1))
      have next := step current innerLeading innerPositive constant
      have tail := foldl_shape innerLeading innerPositive remaining
        (accumulator * inner + DensePolynomial.constant constant)
        (degree + innerDegree) (coefficient * innerCoefficient) next
      apply Leading.LeadingTerm.of_equal rfl ?_ ?_ tail
      · calc
          degree + (remaining.length + 1) * innerDegree =
              degree + (remaining.length * innerDegree + 1 * innerDegree) :=
                congrArg (degree + ·)
                  (Purelib.Data.Nat.Multiplication.right_distrib remaining.length 1 innerDegree)
          _ = degree + (remaining.length * innerDegree + innerDegree) :=
                congrArg (fun value => degree + (remaining.length * innerDegree + value))
                  (Nat.one_mul innerDegree)
          _ = degree + (innerDegree + remaining.length * innerDegree) :=
                congrArg (degree + ·) (Nat.add_comm (remaining.length * innerDegree) innerDegree)
          _ = degree + innerDegree + remaining.length * innerDegree :=
                (Nat.add_assoc degree innerDegree (remaining.length * innerDegree)).symm
      · calc
          coefficient * innerCoefficient ^ (remaining.length + 1) =
              coefficient * (innerCoefficient ^ remaining.length * innerCoefficient) :=
                congrArg (coefficient * ·) (pow_succ innerCoefficient remaining.length)
          _ = coefficient * (innerCoefficient * innerCoefficient ^ remaining.length) :=
                congrArg (coefficient * ·)
                  (mul_comm (innerCoefficient ^ remaining.length) innerCoefficient)
          _ = (coefficient * innerCoefficient) * innerCoefficient ^ remaining.length :=
                (mul_assoc coefficient innerCoefficient (innerCoefficient ^ remaining.length)).symm

/-- Removing leading zero coefficients does not change a Horner fold begun at zero. -/
private theorem foldl_dropWhile (inner : DensePolynomial K) : ∀ coefficients : List K,
    (coefficients.dropWhile (fun value => decide (value = 0))).foldl
        (fun current value => current * inner + DensePolynomial.constant value) 0 =
      coefficients.foldl
        (fun current value => current * inner + DensePolynomial.constant value) 0
  | [] => rfl
  | coefficient :: remaining => by
      by_cases zero : coefficient = 0
      · subst coefficient
        rw [DropWhile.cons_of_true (fun value : K => decide (value = 0)) 0 remaining
          (decide_eq_true rfl), List.foldl_cons]
        have initial : (0 : DensePolynomial K) * inner + DensePolynomial.constant 0 = 0 := by
          rw [DensePolynomial.mul_eq_zero_of_isZero_left (p := (0 : DensePolynomial K)) rfl,
            DensePolynomial.add_constant_zero, DensePolynomial.normalize_zero]
        rw [initial]
        exact foldl_dropWhile inner remaining
      · rw [DropWhile.cons_of_false (fun value : K => decide (value = 0)) coefficient remaining
          (decide_eq_false zero)]

/-- The original dense Horner fold has the product degree and the expected leading coefficient.

The outer polynomial must be nonzero and the inner polynomial must have a
positive-degree leading certificate. Leading zeros in the outer table are
discarded only in the proof: the result concerns the original table's fold. -/
theorem composition_shape (outer inner : DensePolynomial K)
    (outerNonzero : outer.isZero = false)
    {innerDegree : Nat} {innerCoefficient : K}
    (innerLeading : Leading.LeadingTerm inner innerDegree innerCoefficient)
    (innerPositive : 0 < innerDegree) :
    Leading.LeadingTerm
      (outer.coeffs.foldl
        (fun current value => current * inner + DensePolynomial.constant value) 0)
      (outer.natDegree * innerDegree)
      (outer.leadingCoeff * innerCoefficient ^ outer.natDegree) := by
  cases coefficients : outer.normalize.coeffs with
  | nil =>
      have nonempty := outerNonzero
      change outer.normalize.coeffs.isEmpty = false at nonempty
      rw [coefficients] at nonempty
      exact Bool.noConfusion nonempty
  | cons leading remaining =>
      have leadingNonzero : leading ≠ 0 := by
        have nonzero := DensePolynomial.leadingCoeff_ne_zero outerNonzero
        change outer.normalize.coeffs.headD 0 ≠ 0 at nonzero
        rw [coefficients] at nonzero
        exact nonzero
      have headLeading : outer.leadingCoeff = leading := by
        change outer.normalize.coeffs.headD 0 = leading
        rw [coefficients]
        rfl
      have degreeIdentity : outer.natDegree = remaining.length := by
        change outer.normalize.coeffs.length - 1 = remaining.length
        rw [coefficients]
        rfl
      have initial : (0 : DensePolynomial K) * inner + DensePolynomial.constant leading =
          DensePolynomial.constant leading := by
        rw [DensePolynomial.mul_eq_zero_of_isZero_left (p := (0 : DensePolynomial K)) rfl,
          DensePolynomial.zero_add_normalize, DensePolynomial.normalize_constant_of_ne leadingNonzero]
      have shape := foldl_shape innerLeading innerPositive remaining
        (DensePolynomial.constant leading) 0 leading (Leading.LeadingTerm.constant leadingNonzero)
      apply Leading.LeadingTerm.of_equal ?_ ?_ ?_ shape
      · calc
          outer.coeffs.foldl
              (fun current value => current * inner + DensePolynomial.constant value) 0 =
              outer.normalize.coeffs.foldl
                (fun current value => current * inner + DensePolynomial.constant value) 0 :=
                  (foldl_dropWhile inner outer.coeffs).symm
          _ = remaining.foldl
              (fun current value => current * inner + DensePolynomial.constant value)
                (DensePolynomial.constant leading) := by
                  rw [coefficients, List.foldl_cons, initial]
      · rw [degreeIdentity, Nat.zero_add]
      · rw [headLeading, degreeIdentity]

end Purelib.Polynomial.Dense.Composition.Leading
