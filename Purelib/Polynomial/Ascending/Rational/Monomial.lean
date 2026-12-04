module
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Ascending.Rational.Basic
public import Purelib.Polynomial.Ascending.Rational.Coefficientwise
import Purelib.Polynomial.Ascending.Rational.Convolution

import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Tactic.Ring

/-!
# Rational monomials and zero-prefix shifts

A monomial retains a singleton coefficient behind its displayed zero prefix.
Direct readback and bounded finite convolution identify its degree, scalar
value, shifts and products.
-/

public section
namespace Purelib.Polynomial.Ascending.Rational.Monomial

open Purelib.Algebra
open Purelib.Data.Nat
open Purelib.Data.Rat
open Purelib.Polynomial

/-- Construct a monomial from its displayed degree and rational value.

The retained singleton coefficient table is preceded by the exact number
of zero entries, preserving the nominal ascending polynomial representation. -/
@[expose] def monomial (degree : Nat) (coefficient : Fraction.Rational) : Basic.CoefficientPolynomial
  :=
  Basic.shift degree (Basic.constant coefficient)

/-- Read a shifted polynomial below or above its retained zero prefix.

A degree inside the prefix reads zero. At or beyond the prefix, bounded natural
subtraction identifies the unchanged original table and translated degree. -/
theorem coefficient_shift (count : Nat) (polynomial : Basic.CoefficientPolynomial)
    (degree : Nat) :
    Basic.coefficient (Basic.shift count polynomial) degree =
      if degree < count then 0 else Basic.coefficient polynomial (degree - count) := by
  by_cases below : degree < count
  · rw [ite_eq_left below]
    exact Basic.coefficientCoefficients_replicate_zero_append_below
      count polynomial.coefficients degree below
  · rw [ite_eq_right below]
    have order : count ≤ degree := Nat.le_of_not_gt below
    rw [show degree = count + (degree - count) by
      exact (Subtraction.add_sub_of_le order).symm]
    change Basic.coefficientCoefficients
        (List.replicate count 0 ++ polynomial.coefficients)
          (count + (degree - count)) =
      Basic.coefficientCoefficients polynomial.coefficients
        (count + (degree - count) - count)
    rw [Subtraction.add_sub_cancel_left]
    exact Basic.coefficientCoefficients_replicate_zero_append
      count polynomial.coefficients (degree - count)

/-- A monomial reads its retained value exactly at its displayed degree.

The zero prefix separates lower degrees, while the singleton table supplies
zero at every positive translated degree. No coefficient table is normalized. -/
@[simp] theorem coefficient_monomial (monomialDegree : Nat)
    (value : Fraction.Rational) (degree : Nat) :
    Basic.coefficient (monomial monomialDegree value) degree =
      if degree = monomialDegree then value else 0 := by
  rw [monomial, coefficient_shift]
  by_cases equal : degree = monomialDegree
  · subst degree
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_refl _)), Nat.sub_self,
      Coefficientwise.coefficient_constant, ite_eq_left rfl, ite_eq_left rfl]
  · by_cases below : degree < monomialDegree
    · rw [ite_eq_left below, ite_eq_right equal]
    · have above : monomialDegree < degree := Nat.lt_of_le_of_ne
          (Nat.le_of_not_gt below) (Ne.symm equal)
      have positive : 0 < degree - monomialDegree := by omega0
      rw [ite_eq_right below, ite_eq_right equal, Coefficientwise.coefficient_constant,
        ite_eq_right (Nat.ne_of_gt positive)]

/-- The product of two monomials has summed degree and multiplied coefficient.

The finite convolution has only the summand at the left monomial degree; all other coefficients vanish. -/
theorem coefficientwise_monomial_mul (leftDegree rightDegree : Nat)
    (left right : Fraction.Rational) :
    Coefficientwise.CoefficientwiseEqual
      (Basic.mul (monomial leftDegree left) (monomial rightDegree right))
      (monomial (leftDegree + rightDegree) (left * right)) := open Purelib.Algebra in by
  intro degree
  rw [Convolution.coefficient_mul, coefficient_monomial]
  by_cases total : degree = leftDegree + rightDegree
  · subst degree
    rw [ite_eq_left rfl]
    have pointwise : ∀ index, index < leftDegree + rightDegree + 1 →
        Basic.coefficient (monomial leftDegree left) index *
            Basic.coefficient (monomial rightDegree right)
              (leftDegree + rightDegree - index) =
          if index = leftDegree then left * right else 0 := by
      intro index order
      rw [coefficient_monomial, coefficient_monomial]
      by_cases atLeft : index = leftDegree
      · subst index
        rw [ite_eq_left rfl, ite_eq_left (Subtraction.add_sub_cancel_left leftDegree rightDegree),
          ite_eq_left rfl]
      · rw [ite_eq_right atLeft, ite_eq_right atLeft,
          Fraction.Field.zero_mul_direct]
    rw [FiniteSum.Prefix.coordinateSum_congr_lt _ pointwise,
      FiniteSum.Prefix.coordinateSum_single (left * right) leftDegree
        (leftDegree + rightDegree + 1)
          (Nat.lt_succ_of_le (Nat.le_add_right leftDegree rightDegree))]
  · rw [ite_eq_right total]
    have pointwise : ∀ index, index < degree + 1 →
        Basic.coefficient (monomial leftDegree left) index *
            Basic.coefficient (monomial rightDegree right) (degree - index) = 0 := by
      intro index order
      rw [coefficient_monomial, coefficient_monomial]
      by_cases atLeft : index = leftDegree
      · subst index
        have leftLe : leftDegree ≤ degree := Nat.le_of_lt_succ order
        have differentRemainder : degree - leftDegree ≠ rightDegree := by
          intro remainderEqual
          apply total
          calc
            degree = leftDegree + (degree - leftDegree) :=
              (Subtraction.add_sub_of_le leftLe).symm
            _ = leftDegree + rightDegree :=
              congrArg (leftDegree + ·) remainderEqual
        rw [ite_eq_left rfl, ite_eq_right differentRemainder,
          Fraction.Field.mul_zero_direct]
      · rw [ite_eq_right atLeft, Fraction.Field.zero_mul_direct]
    rw [FiniteSum.Prefix.coordinateSum_congr_lt _ pointwise]
    exact FiniteSum.Prefix.coordinateSum_all_zero (fun _ => (0 : Fraction.Rational))
      (fun _ => rfl) (degree + 1)

/-- Multiplication by a monomial shifts and scales every coefficient.

Degrees below the monomial degree vanish; remaining degrees use the complementary coefficient of the other factor. -/
theorem coefficient_monomial_mul (monomialDegree : Nat)
    (value : Fraction.Rational) (polynomial : Basic.CoefficientPolynomial) (degree : Nat) :
    Basic.coefficient (Basic.mul (monomial monomialDegree value) polynomial)
      degree =
      if degree < monomialDegree then 0
      else value * Basic.coefficient polynomial (degree - monomialDegree) := open Purelib.Algebra in
        by
  rw [Convolution.coefficient_mul]
  by_cases below : degree < monomialDegree
  · rw [ite_eq_left below]
    rw [FiniteSum.Prefix.coordinateSum_congr_lt (degree + 1) (by
      intro index inSum
      have different : index ≠ monomialDegree := by
        intro equal
        subst index
        exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt below)) inSum
      rw [coefficient_monomial, ite_eq_right different,
        Fraction.Field.zero_mul_direct])]
    exact FiniteSum.Prefix.coordinateSum_all_zero (fun _ => (0 : Fraction.Rational))
      (fun _ => rfl) (degree + 1)
  · rw [ite_eq_right below]
    have inSum : monomialDegree < degree + 1 :=
      Nat.lt_succ_of_le (Nat.le_of_not_gt below)
    have pointwise : ∀ index, index < degree + 1 →
        Basic.coefficient (monomial monomialDegree value) index *
            Basic.coefficient polynomial (degree - index) =
          if index = monomialDegree then
            value * Basic.coefficient polynomial (degree - monomialDegree)
          else 0 := by
      intro index indexBound
      rw [coefficient_monomial]
      by_cases equal : index = monomialDegree
      · subst index
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right equal,
          Fraction.Field.zero_mul_direct, ite_eq_right equal]
    rw [FiniteSum.Prefix.coordinateSum_congr_lt (degree + 1) pointwise]
    exact FiniteSum.Prefix.coordinateSum_single
      (value * Basic.coefficient polynomial (degree - monomialDegree))
      monomialDegree (degree + 1) inSum

/-- Equal rational values give coefficientwise equal monomials at the same degree. -/
theorem coefficientwise_monomial_value (degree : Nat)
    {left right : Fraction.Rational} (equal : left = right) :
    Coefficientwise.CoefficientwiseEqual (monomial degree left) (monomial degree right) := by
  rw [equal]
  exact Coefficientwise.coefficientwise_refl _

/-- A degree-zero monomial is coefficientwise equal to its constant polynomial. -/
theorem coefficientwise_monomial_zero (value : Fraction.Rational) :
    Coefficientwise.CoefficientwiseEqual (monomial 0 value) (Basic.constant value)
      := by
  intro degree
  rw [coefficient_monomial, Coefficientwise.coefficient_constant]

/-- Opposite coefficients at the same monomial degree add to zero coefficientwise. -/
theorem coefficientwise_monomial_cancel (degree : Nat)
    (value : Fraction.Rational) :
    Coefficientwise.CoefficientwiseEqual
      (Basic.add (monomial degree (-value)) (monomial degree value)) Basic.zero :=
        by
  intro outputDegree
  rw [Basic.coefficient_add, coefficient_monomial, coefficient_monomial,
    Coefficientwise.coefficient_zero]
  by_cases equal : outputDegree = degree
  · rw [ite_eq_left equal, ite_eq_left equal]
    ring1
  · rw [ite_eq_right equal, ite_eq_right equal]
    ring1

end Purelib.Polynomial.Ascending.Rational.Monomial
end
