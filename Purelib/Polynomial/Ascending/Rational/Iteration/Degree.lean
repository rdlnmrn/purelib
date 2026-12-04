module

public import Purelib.Polynomial.Ascending.Rational.Iteration
public import Purelib.Polynomial.Dense.Rational.Ascending
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Arithmetic

/-!
# Degree of finite rational polynomial iterates

The leading term of each retained ascending iterate is read through its
normalized dense conversion. For a source of degree at least two, the return
polynomial has that same leading term and is therefore nonzero.
-/

public section

namespace Purelib.Polynomial.Ascending.Rational.Iteration.Degree

open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational

/-- The converted ascending indeterminate is the normalized degree-one monomial. -/
private theorem indeterminate_leading :
    Dense.Leading.LeadingTerm (Ascending.ofAscending Basic.indeterminate) 1 1 := by
  have constant := Dense.Leading.LeadingTerm.constant
    (K := Fraction.Rational) (show (1 : Fraction.Rational) ≠ 0 by decide +kernel)
  have shifted := constant.shift 1
  have converted : Ascending.ofAscending Basic.indeterminate =
      DensePolynomial.shift 1 (DensePolynomial.constant (1 : Fraction.Rational)) := by
    decide +kernel
  exact Dense.Leading.LeadingTerm.of_equal converted rfl rfl shifted

/-- A dense rational table of degree at least two is nonzero. -/
private theorem nonzero_of_two_le (polynomial : DensePolynomial Fraction.Rational)
    (degreeAtLeastTwo : 2 ≤ polynomial.natDegree) : polynomial.isZero = false := by
  cases zeroTest : polynomial.isZero with
  | false => rfl
  | true =>
      have countZero := DensePolynomial.degreeCount_eq_zero_of_isZero zeroTest
      have degreeZero : polynomial.natDegree = 0 := by
        change polynomial.degreeCount - 1 = 0
        exact congrArg (fun count : Nat => count - 1) countZero
      have impossible : 2 ≤ 0 := degreeZero ▸ degreeAtLeastTwo
      exact (Nat.not_succ_le_zero 1 impossible).elim

/-- The converted `n`th iterate retains a leading term of degree `degree(P)^n`.

The leading coefficient is read from that same converted iterate, rather
than reconstructed from a separate coefficient table. Its nonzeroness is
part of the leading-term certificate. -/
theorem iterate_leading (polynomial : Basic.CoefficientPolynomial)
    (degreeAtLeastTwo : 2 ≤ (Ascending.ofAscending polynomial).natDegree) :
    ∀ count : Nat,
      Dense.Leading.LeadingTerm (Ascending.ofAscending (iterate polynomial count))
        ((Ascending.ofAscending polynomial).natDegree ^ count)
        (Ascending.ofAscending (iterate polynomial count)).leadingCoeff
  | 0 => by
      change Dense.Leading.LeadingTerm (Ascending.ofAscending Basic.indeterminate)
        ((Ascending.ofAscending polynomial).natDegree ^ 0)
        (Ascending.ofAscending Basic.indeterminate).leadingCoeff
      exact Dense.Leading.LeadingTerm.of_equal rfl
        (Nat.pow_zero (Ascending.ofAscending polynomial).natDegree)
        indeterminate_leading.coefficient_eq indeterminate_leading
  | count + 1 => by
      have previous := iterate_leading polynomial degreeAtLeastTwo count
      have sourceNonzero := nonzero_of_two_le (Ascending.ofAscending polynomial) degreeAtLeastTwo
      have degreePositive : 0 < (Ascending.ofAscending polynomial).natDegree :=
        Nat.lt_of_lt_of_le (by decide +kernel) degreeAtLeastTwo
      have previousPositive : 0 < (Ascending.ofAscending polynomial).natDegree ^ count :=
        Nat.pow_pos degreePositive
      have composed := Ascending.composition_shape polynomial (iterate polynomial count)
        sourceNonzero previous previousPositive
      change Dense.Leading.LeadingTerm
        (Ascending.ofAscending (Composition.compose polynomial (iterate polynomial count)))
        ((Ascending.ofAscending polynomial).natDegree ^ (count + 1))
        (Ascending.ofAscending (Composition.compose polynomial (iterate polynomial count))).leadingCoeff
      exact Dense.Leading.LeadingTerm.of_equal rfl
        ((Nat.pow_succ (Ascending.ofAscending polynomial).natDegree count).trans
          (Nat.mul_comm ((Ascending.ofAscending polynomial).natDegree ^ count)
            (Ascending.ofAscending polynomial).natDegree))
        composed.coefficient_eq composed

/-- The dense return polynomial of the actual retained ascending iterate.

Both terms are converted from their original ascending owners. The resulting
normalized difference is the table whose zero test and roots are inspected. -/
@[expose] def returnPolynomial (polynomial : Basic.CoefficientPolynomial) (count : Nat) :
    DensePolynomial Fraction.Rational :=
  Ascending.ofAscending (iterate polynomial count) - Ascending.ofAscending Basic.indeterminate

/-- The return polynomial evaluates to the retained finite iterate minus its input. -/
theorem eval_returnPolynomial (polynomial : Basic.CoefficientPolynomial)
    (count : Nat) (point : Fraction.Rational) :
    (returnPolynomial polynomial count).eval point =
      Purelib.Data.Function.iterateMap (fun value => Evaluation.scalarEval value polynomial) count point - point := by
  have indeterminateEval : Evaluation.scalarEval point Basic.indeterminate = point := by
    have original := Iteration.scalarEval_iterate polynomial 0 point
    exact original
  rewrite [returnPolynomial, DensePolynomial.eval_sub,
    Ascending.eval_ofAscending, Ascending.eval_ofAscending,
    Iteration.scalarEval_iterate, indeterminateEval]
  rfl

/-- Every positive iterate of a degree-at-least-two polynomial has degree at least two. -/
private theorem two_le_power (degree period : Nat) (degreeAtLeastTwo : 2 ≤ degree)
    (periodPositive : 0 < period) : 2 ≤ degree ^ period := by
  have degreePositive : 0 < degree := Nat.lt_of_lt_of_le (by decide +kernel) degreeAtLeastTwo
  have monotone : degree ^ 1 ≤ degree ^ period :=
    Nat.pow_le_pow_right degreePositive periodPositive
  have powOne : degree ^ 1 = degree := by
    change 1 * degree = degree
    exact Nat.one_mul degree
  have originalBound : degree ≤ degree ^ period :=
    (Nat.le_of_eq powOne.symm).trans monotone
  exact degreeAtLeastTwo.trans originalBound

/-- A positive return polynomial retains the leading term of its actual iterate.

The indeterminate has degree one, strictly below the computed iterate degree.
The exact dense subtraction therefore preserves the iterate's nonzero head. -/
theorem returnPolynomial_leading (polynomial : Basic.CoefficientPolynomial)
    (degreeAtLeastTwo : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (period : Nat) (periodPositive : 0 < period) :
    Dense.Leading.LeadingTerm (returnPolynomial polynomial period)
      ((Ascending.ofAscending polynomial).natDegree ^ period)
      (Ascending.ofAscending (iterate polynomial period)).leadingCoeff := by
  have highDegree := two_le_power (Ascending.ofAscending polynomial).natDegree period
    degreeAtLeastTwo periodPositive
  have below : Dense.Leading.DegreeBelow (Ascending.ofAscending Basic.indeterminate)
      ((Ascending.ofAscending polynomial).natDegree ^ period) :=
    indeterminate_leading.atMost.toBelowSucc.mono highDegree
  exact (iterate_leading polynomial degreeAtLeastTwo period).subBelow below

/-- The actual return polynomial is nonzero for every positive requested period. -/
theorem returnPolynomial_nonzero (polynomial : Basic.CoefficientPolynomial)
    (degreeAtLeastTwo : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (period : Nat) (periodPositive : 0 < period) :
    (returnPolynomial polynomial period).isZero = false :=
  (returnPolynomial_leading polynomial degreeAtLeastTwo period periodPositive).nonzero

end Purelib.Polynomial.Ascending.Rational.Iteration.Degree
