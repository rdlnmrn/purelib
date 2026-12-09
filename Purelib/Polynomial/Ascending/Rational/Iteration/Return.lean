module

public import Purelib.Polynomial.Ascending.Rational.Iteration.Degree
public import Purelib.Polynomial.Ascending.Rational.Iteration.Coherent
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.RationalAffine
public import Purelib.Approximation.Gaussian.Name.Coherent.Difference
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# The ascending return polynomial of a finite iterate

The retained ascending table for `P^[n] - X` converts to the same original
normalized dense return table. Its nonzero evidence is derived from the
original three-cycle, without a caller-supplied degree premise.
-/

public section
namespace Purelib.Polynomial.Ascending.Rational.Iteration

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- The ascending coefficient table for the original finite iterate minus the input. -/
@[expose] def returnAscending (polynomial : Basic.CoefficientPolynomial) (count : Nat) :
    Basic.CoefficientPolynomial :=
  Basic.add (iterate polynomial count) ⟨[0, -1]⟩

/-- The ascending return table evaluates to the same finite scalar iterate minus its input. -/
theorem scalarEval_returnAscending (polynomial : Basic.CoefficientPolynomial) (count : Nat)
    (point : Fraction.Rational) :
    Evaluation.scalarEval point (returnAscending polynomial count) =
      Purelib.Data.Function.iterateMap (fun value => Evaluation.scalarEval value polynomial) count point - point := by
  rewrite [returnAscending, Evaluation.scalarEval_add, scalarEval_iterate]
  change _ + (0 + point * (-1 + point * 0)) = _
  ring1

/-- Dense conversion of the original ascending return table is exactly the original dense return polynomial. -/
theorem ofAscending_returnAscending (polynomial : Basic.CoefficientPolynomial) (count : Nat) :
    Ascending.ofAscending (returnAscending polynomial count) = Degree.returnPolynomial polynomial count := by
  apply Extensionality.rational_normalized_eq_of_eval_eq
    (Ascending.ofAscending_normalized _) (DensePolynomial.normalize_sub _ _)
  intro point
  rewrite [Ascending.eval_ofAscending, scalarEval_returnAscending]
  exact (Degree.eval_returnPolynomial polynomial count point).symm

/-- The ascending table `[0,-1]` evaluates to the negative of its Gaussian argument. -/
private theorem gaussianEval_negativeInput (point : Gaussian.Basic.Canonical) :
    GaussianEvaluation.eval ⟨[0, -1]⟩ point = -point := by
  apply Gaussian.Basic.ext <;>
    simp only [GaussianEvaluation.eval, GaussianEvaluation.evalCoefficients,
      Gaussian.Scale.scale_re, Gaussian.Scale.scale_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
      Gaussian.Basic.one_re, Gaussian.Basic.one_im,
      Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1

/-- Coherent evaluation of the original return table agrees with the actual finite iterate minus its input.

Both sides consume the original input owner and the retained iterate table.
The finite Gaussian sample identity compares the actual Horner result to the
original coherent arithmetic difference; no completed real value is used.
-/
def returnAscending_agrees (polynomial : Basic.CoefficientPolynomial) (count : Nat) (input : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (gaussianTable (returnAscending polynomial count)) input).name
      (Name.Coherent.Difference.difference input
        (Purelib.Data.Function.iterateMap (Horner.polynomialEval (gaussianTable polynomial)) count input)).name := by
  let source := GeometricApproximation.ofNamed input.name
  let sourceEq := CoherentEvaluation.named_agrees input
  let iterTable := gaussianTable (iterate polynomial count)
  let iterChannel := Horner.polynomialEval iterTable input
  let iterSource := Evaluation.evaluate iterTable source
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (Evaluation.evaluate (gaussianTable (returnAscending polynomial count)) source).toApproximation
    (iterSource.add source.neg).toApproximation (fun index => by
      change (Evaluation.evaluate (gaussianTable (returnAscending polynomial count)) source).sample index =
        (iterSource.add source.neg).sample index
      rewrite [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
        Evaluation.evaluate_sample, Evaluation.evaluate_sample,
        Ascending.eval_gaussian_ofAscending, Ascending.eval_gaussian_ofAscending,
        returnAscending, GaussianEvaluation.eval_add, gaussianEval_negativeInput]
      rfl)
  have iterEq := CoherentEvaluation.evaluate_agrees iterTable input source sourceEq
  have negEq := CoherentEvaluation.neg_agrees input source sourceEq
  have sumEq := CoherentEvaluation.add_agrees iterChannel (CoherentNamed.neg input)
    iterSource source.neg iterEq negEq
  have differenceEq : NamedEquivalent
      (Horner.polynomialEval (gaussianTable (returnAscending polynomial count)) input).name
      (Name.Coherent.Difference.difference input iterChannel).name :=
    (CoherentEvaluation.evaluate_agrees _ input source sourceEq).trans (samples.toNamed.trans sumEq.symm)
  exact differenceEq.trans (Name.Coherent.Difference.respects input input iterChannel
    (Purelib.Data.Function.iterateMap (Horner.polynomialEval (gaussianTable polynomial)) count input)
    (NamedEquivalent.refl input.name) (coherent_agrees polynomial input count))

/-- The original distinct three-cycle forces the original ascending polynomial to have degree at least two. -/
theorem degree_of_three_cycle (polynomial : Basic.CoefficientPolynomial) (first second third : CoherentNamed)
    (firstStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) third).name first.name)
    (different : ¬ Nonempty (NamedEquivalent second.name first.name)) :
    2 ≤ (Ascending.ofAscending polynomial).natDegree :=
  Horner.RationalAffine.two_le_degree_of_three_cycle (Ascending.ofAscending polynomial)
    (Ascending.ofAscending_normalized polynomial) first second third firstStep secondStep thirdStep different

/-- Every positive return table of the original distinct three-cycle is nonzero. -/
theorem returnAscending_nonzero (polynomial : Basic.CoefficientPolynomial) (first second third : CoherentNamed)
    (firstStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) first).name second.name)
    (secondStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) second).name third.name)
    (thirdStep : NamedEquivalent (Horner.polynomialEval (gaussianTable polynomial) third).name first.name)
    (different : ¬ Nonempty (NamedEquivalent second.name first.name)) (count : Nat) (positive : 0 < count) :
    (Ascending.ofAscending (returnAscending polynomial count)).isZero = false := by
  rewrite [ofAscending_returnAscending]
  exact Degree.returnPolynomial_nonzero polynomial
    (degree_of_three_cycle polynomial first second third firstStep secondStep thirdStep different) count positive

end Purelib.Polynomial.Ascending.Rational.Iteration
end
