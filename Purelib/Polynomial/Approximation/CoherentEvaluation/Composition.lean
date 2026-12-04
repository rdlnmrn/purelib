module

public import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Approximation.Gaussian.Sequence.Equivalence

/-!
# Operational comparison for polynomial composition

The intermediate geometric evaluation uses the original input sampler. Its
same-index readback connects finite scalar composition to both actual coherent
Horner evaluations.
-/

public section

namespace Purelib.Polynomial.Approximation.CoherentEvaluation

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- Compare a finite composition table with successive actual coherent Horner evaluations.

The supplied equality is on all Gaussian rational points. The same original
input sampler supplies both polynomial sample programs and the intermediate
evaluation, with no completed input or replacement coherent channel.
-/
def composition_agrees (outer inner composed : CoefficientPolynomial) (input : CoherentNamed)
    (source : GeometricApproximation) (sourceEq : NamedEquivalent input.name source.toApproximation.toNamed)
    (identity : ∀ point : Canonical, composed.eval point = outer.eval (inner.eval point)) :
    NamedEquivalent (Horner.polynomialEval composed input).name
      (Horner.polynomialEval outer (Horner.polynomialEval inner input)).name := by
  let innerSource := Evaluation.evaluate inner source
  let innerAgreement := evaluate_agrees inner input source sourceEq
  let samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (Evaluation.evaluate composed source).toApproximation
    (Evaluation.evaluate outer innerSource).toApproximation (fun index => by
      change (Evaluation.evaluate composed source).sample index =
        (Evaluation.evaluate outer innerSource).sample index
      rewrite [Evaluation.evaluate_sample, Evaluation.evaluate_sample,
        Evaluation.evaluate_sample]
      exact identity (source.sample index))
  exact (evaluate_agrees composed input source sourceEq).trans
    (samples.toNamed.trans
      (evaluate_agrees outer (Horner.polynomialEval inner input) innerSource innerAgreement).symm)

end Purelib.Polynomial.Approximation.CoherentEvaluation

end
