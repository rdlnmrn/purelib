module

public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
public import Purelib.Polynomial.Dense.Coefficients
public import Purelib.Data.List.GetD
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.OperationalEquivalence
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Affine evaluation of short rational coefficient tables

The two lowest coefficients are read from the original normalized rational
table. When its coefficient count is at most two, its actual coherent Horner
evaluation is operationally equivalent to the corresponding affine operation.
-/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.RationalAffine

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

/-- Affine images carry the difference of two coherent inputs to the scaled difference. -/
private def affineDifference (slope intercept first second firstImage secondImage : CoherentNamed)
    (firstComparison : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul slope first) intercept).name firstImage.name)
    (secondComparison : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul slope second) intercept).name secondImage.name) :
    NamedEquivalent (CoherentNamed.add secondImage (CoherentNamed.neg firstImage)).name
      (CoherentNamed.mul slope (CoherentNamed.add second (CoherentNamed.neg first))).name := by
  have replaced := (Law.Arithmetic.addition_respects
    secondImage (CoherentNamed.add (CoherentNamed.mul slope second) intercept)
    (CoherentNamed.neg firstImage)
    (CoherentNamed.neg (CoherentNamed.add (CoherentNamed.mul slope first) intercept))
    secondComparison.symm
    (Law.Arithmetic.negation_respects firstImage
      (CoherentNamed.add (CoherentNamed.mul slope first) intercept) firstComparison.symm).equivalent).equivalent
  have algebra : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.add (CoherentNamed.mul slope second) intercept)
        (CoherentNamed.neg (CoherentNamed.add (CoherentNamed.mul slope first) intercept))).name
      (CoherentNamed.mul slope (CoherentNamed.add second (CoherentNamed.neg first))).name := by
    ccl_equiv
  exact replaced.trans algebra

/-- A rational affine three-cycle makes its first two coherent channels operationally equivalent. -/
def threeCycleEquivalent (slope : Fraction.Rational) (intercept : Gaussian.Basic.Canonical)
    (first second third : CoherentNamed)
    (firstStep : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul (Coherence.exact ⟨slope, 0⟩) first)
        (Coherence.exact intercept)).name second.name)
    (secondStep : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul (Coherence.exact ⟨slope, 0⟩) second)
        (Coherence.exact intercept)).name third.name)
    (thirdStep : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul (Coherence.exact ⟨slope, 0⟩) third)
        (Coherence.exact intercept)).name first.name) :
    NamedEquivalent second.name first.name := by
  let alpha : Gaussian.Basic.Canonical := ⟨slope, 0⟩
  let factor : Gaussian.Basic.Canonical := 1 + alpha + alpha * alpha
  let slopeName := Coherence.exact alpha
  let interceptName := Coherence.exact intercept
  let zeroName := Coherence.exact 0
  let factorName := Coherence.exact factor
  let firstDifference := CoherentNamed.add second (CoherentNamed.neg first)
  let secondDifference := CoherentNamed.add third (CoherentNamed.neg second)
  let thirdDifference := CoherentNamed.add first (CoherentNamed.neg third)
  have secondDifferenceEq : NamedEquivalent secondDifference.name
      (CoherentNamed.mul slopeName firstDifference).name :=
    affineDifference slopeName interceptName first second second third firstStep secondStep
  have thirdDifferenceEq : NamedEquivalent thirdDifference.name
      (CoherentNamed.mul slopeName secondDifference).name :=
    affineDifference slopeName interceptName second third third first secondStep thirdStep
  have thirdSquareEq : NamedEquivalent thirdDifference.name
      (CoherentNamed.mul slopeName (CoherentNamed.mul slopeName firstDifference)).name :=
    thirdDifferenceEq.trans
      (Law.Arithmetic.multiplication_respects slopeName slopeName secondDifference
        (CoherentNamed.mul slopeName firstDifference) (NamedEquivalent.refl _) secondDifferenceEq).equivalent
  let terms := CoherentNamed.add
    (CoherentNamed.add firstDifference (CoherentNamed.mul slopeName firstDifference))
    (CoherentNamed.mul slopeName (CoherentNamed.mul slopeName firstDifference))
  let telescoped := CoherentNamed.add (CoherentNamed.add firstDifference secondDifference) thirdDifference
  have termsEq : NamedEquivalent terms.name telescoped.name :=
    (Law.Arithmetic.addition_respects
      (CoherentNamed.add firstDifference (CoherentNamed.mul slopeName firstDifference))
      (CoherentNamed.add firstDifference secondDifference)
      (CoherentNamed.mul slopeName (CoherentNamed.mul slopeName firstDifference)) thirdDifference
      (Law.Arithmetic.addition_respects firstDifference firstDifference
        (CoherentNamed.mul slopeName firstDifference) secondDifference
        (NamedEquivalent.refl _) secondDifferenceEq.symm).equivalent
      thirdSquareEq.symm).equivalent
  have telescopedZero : NamedEquivalent telescoped.name zeroName.name := by
    dsimp only [telescoped, firstDifference, secondDifference, thirdDifference, zeroName]
    ccl_equiv
  let factorForm := CoherentNamed.add (CoherentNamed.add (Coherence.exact 1) slopeName)
    (CoherentNamed.mul slopeName slopeName)
  have distributed : NamedEquivalent (CoherentNamed.mul factorForm firstDifference).name terms.name := by
    dsimp only [factorForm, terms]
    ccl_equiv
  have factorFormEq : NamedEquivalent factorForm.name factorName.name := by
    have sumEq := Exact.Arithmetic.exact_add 1 alpha
    have squareEq := Exact.Arithmetic.exact_mul alpha alpha
    have both := (Law.Arithmetic.addition_respects
      (CoherentNamed.add (Coherence.exact 1) slopeName) (Coherence.exact (1 + alpha))
      (CoherentNamed.mul slopeName slopeName) (Coherence.exact (alpha * alpha))
      sumEq squareEq).equivalent
    exact both.trans (Exact.Arithmetic.exact_add (1 + alpha) (alpha * alpha))
  have factorRe : factor.re = 1 + slope + slope * slope := by
    change (1 + alpha + alpha * alpha).re = _
    rewrite [Gaussian.Basic.add_re, Gaussian.Basic.add_re,
      Gaussian.Basic.mul_re, Gaussian.Basic.one_re]
    change 1 + slope + (slope * slope - 0 * 0) = _
    ring1
  have factorNonzero : factor ≠ 0 := by
    intro zero
    have sumZero : 1 + slope + slope * slope = 0 :=
      factorRe.symm.trans (congrArg Gaussian.Basic.Canonical.re zero)
    have scaled : (2 * slope + 1) ^ 2 + (3 : Rat.Fraction.Rational) =
        4 * (1 + slope + slope * slope) := by
      ring1
    have pos : (0 : Rat.Fraction.Rational) < (2 * slope + 1) ^ 2 + 3 :=
      Rat.Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct
        (Rat.Fraction.Order.Arithmetic.sq_nonneg_direct (2 * slope + 1)) (by decide +kernel)
    have fourZero : (4 : Rat.Fraction.Rational) * (1 + slope + slope * slope) = 0 := by
      rw [sumZero]
      ring1
    rw [scaled, fourZero] at pos
    exact pos.2 (Rat.Fraction.Order.Basic.le_refl 0)
  have scaledToForm : NamedEquivalent (CoherentNamed.mul factorName firstDifference).name
      (CoherentNamed.mul factorForm firstDifference).name :=
    (Law.Arithmetic.multiplication_respects factorName factorForm firstDifference firstDifference
      factorFormEq.symm (NamedEquivalent.refl _)).equivalent
  have scaledZero : NamedEquivalent (CoherentNamed.mul factorName firstDifference).name zeroName.name :=
    scaledToForm.trans (distributed.trans (termsEq.trans telescopedZero))
  have sameScaled : NamedEquivalent (CoherentNamed.mul factorName firstDifference).name
      (CoherentNamed.mul factorName zeroName).name :=
    scaledZero.trans (Arithmetic.Mul.coherentMul_zero_right factorName).symm
  have zeroDifference := Division.Cancellation.coherentMul_cancel_left factorName firstDifference zeroName
    (Name.Apart.Exact.exactApart factor factorNonzero) sameScaled
  exact Coherent.Additive.equivalent_of_sub_zero second first zeroDifference

/-- Three operationally distinct coherent channels cannot form a rational affine three-cycle. -/
theorem threeCycleImpossible (slope : Fraction.Rational) (intercept : Gaussian.Basic.Canonical)
    (first second third : CoherentNamed)
    (firstStep : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul (Coherence.exact ⟨slope, 0⟩) first)
        (Coherence.exact intercept)).name second.name)
    (secondStep : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul (Coherence.exact ⟨slope, 0⟩) second)
        (Coherence.exact intercept)).name third.name)
    (thirdStep : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul (Coherence.exact ⟨slope, 0⟩) third)
        (Coherence.exact intercept)).name first.name)
    (different : ¬ Nonempty (NamedEquivalent second.name first.name)) : False :=
  different ⟨threeCycleEquivalent slope intercept first second third firstStep secondStep thirdStep⟩

/-- Read the degree-one coefficient of the original descending rational table.

The original table is reversed for its indexed readback; an absent coefficient
has the same zero default as the finite coefficient convention. -/
@[expose] def slope (polynomial : DensePolynomial Fraction.Rational) : Fraction.Rational :=
  Data.List.getD polynomial.coeffs.reverse 1 0

/-- Read the constant coefficient of the original descending rational table. -/
@[expose] def intercept (polynomial : DensePolynomial Fraction.Rational) : Fraction.Rational :=
  Dense.Coefficients.constantCoefficient polynomial.coeffs

/-- A normalized rational table with at most two slots evaluates as its affine reading.

The comparison starts at the actual coefficient-mapped Gaussian Horner
evaluation and keeps the same coherent input. Empty and singleton tables use
the zero default for absent coefficients. -/
def evaluate (polynomial : DensePolynomial Fraction.Rational)
    (normalized : polynomial.normalize = polynomial) (short : polynomial.degreeCount ≤ 2)
    (input : CoherentNamed) :
    NamedEquivalent
      (Horner.polynomialEval (Dense.Rational.Map.Gaussian.gaussianPolynomial polynomial) input).name
      (CoherentNamed.add
        (CoherentNamed.mul (Coherence.exact ⟨slope polynomial, 0⟩) input)
        (Coherence.exact ⟨intercept polynomial, 0⟩)).name := by
  cases polynomial with
  | mk coefficients =>
    have sameCoefficients := congrArg (fun value : DensePolynomial Fraction.Rational => value.coeffs) normalized
    change (DensePolynomial.normalize ⟨coefficients⟩).coeffs = coefficients at sameCoefficients
    change (DensePolynomial.normalize ⟨coefficients⟩).coeffs.length ≤ 2 at short
    have lengthBound : coefficients.length ≤ 2 :=
      (Nat.le_of_eq (congrArg List.length sameCoefficients).symm).trans short
    cases coefficients with
    | nil =>
      change NamedEquivalent (Coherence.exact 0).name
        (CoherentNamed.add (CoherentNamed.mul (Coherence.exact 0) input) (Coherence.exact 0)).name
      ccl_equiv
    | cons first remaining =>
      cases remaining with
      | nil =>
        change NamedEquivalent
          (CoherentNamed.add (CoherentNamed.mul (Coherence.exact 0) input)
            (Coherence.exact ⟨first, 0⟩)).name
          (CoherentNamed.add (CoherentNamed.mul (Coherence.exact 0) input)
            (Coherence.exact ⟨first, 0⟩)).name
        exact NamedEquivalent.refl _
      | cons second remaining =>
        cases remaining with
        | nil =>
          change NamedEquivalent
            (CoherentNamed.add
              (CoherentNamed.mul
                (CoherentNamed.add (CoherentNamed.mul (Coherence.exact 0) input)
                  (Coherence.exact ⟨first, 0⟩)) input)
              (Coherence.exact ⟨second, 0⟩)).name
            (CoherentNamed.add
              (CoherentNamed.mul (Coherence.exact ⟨first, 0⟩) input)
              (Coherence.exact ⟨second, 0⟩)).name
          ccl_equiv
        | cons third remaining =>
          have impossible : False := by
            change remaining.length + 3 ≤ 2 at lengthBound
            omega0
          exact impossible.elim

/-- A normalized rational polynomial with an operationally distinct three-cycle has degree at least two.

The cycle steps use the actual Gaussian coefficient mapping and coherent
Horner evaluation of the supplied table. An affine reading would contradict
the supplied distinction through the finite affine-cycle argument. -/
theorem two_le_degree_of_three_cycle (polynomial : DensePolynomial Fraction.Rational)
    (normalized : polynomial.normalize = polynomial) (first second third : CoherentNamed)
    (firstStep : NamedEquivalent
      (Horner.polynomialEval (Dense.Rational.Map.Gaussian.gaussianPolynomial polynomial) first).name second.name)
    (secondStep : NamedEquivalent
      (Horner.polynomialEval (Dense.Rational.Map.Gaussian.gaussianPolynomial polynomial) second).name third.name)
    (thirdStep : NamedEquivalent
      (Horner.polynomialEval (Dense.Rational.Map.Gaussian.gaussianPolynomial polynomial) third).name first.name)
    (different : ¬ Nonempty (NamedEquivalent second.name first.name)) :
    2 ≤ polynomial.natDegree := by
  by_cases small : polynomial.natDegree ≤ 1
  · have short : polynomial.degreeCount ≤ 2 := by
      cases zeroTest : polynomial.isZero with
      | true =>
        exact (Nat.le_of_eq (DensePolynomial.degreeCount_eq_zero_of_isZero zeroTest)).trans (Nat.zero_le 2)
      | false =>
        have same := DensePolynomial.natDegree_add_one_eq_degreeCount zeroTest
        exact (Nat.le_of_eq same.symm).trans (Nat.add_le_add_right small 1)
    have firstAffine := (evaluate polynomial normalized short first).symm.trans firstStep
    have secondAffine := (evaluate polynomial normalized short second).symm.trans secondStep
    have thirdAffine := (evaluate polynomial normalized short third).symm.trans thirdStep
    exact (threeCycleImpossible (slope polynomial) ⟨intercept polynomial, 0⟩
      first second third firstAffine secondAffine thirdAffine different).elim
  · exact Nat.lt_of_not_ge small

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.RationalAffine
