module

public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Polynomial.Ascending.Rational.Iteration
public import Purelib.Polynomial.Dense.Rational.Ascending.Gaussian
import Purelib.Polynomial.Approximation.CoherentEvaluation.Composition
import Purelib.Approximation.Gaussian.Sequence.Equivalence

/-!
# Coherent evaluation of a retained finite polynomial iterate

The original ascending iterate table and successive applications of its
embedded source polynomial evaluate to operationally equivalent channels.
All comparisons use finite Gaussian-rational sample readbacks.
-/

public section

namespace Purelib.Polynomial.Ascending.Rational.Iteration

universe u

open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Embed the actual retained ascending table as a dense Gaussian polynomial. -/
abbrev gaussianTable (polynomial : Basic.CoefficientPolynomial) :=
  Dense.Rational.Map.Gaussian.gaussianPolynomial (Dense.Rational.Ascending.ofAscending polynomial)

/-- Applying a map after its finite iterate agrees with starting the iterate at its image. -/
private theorem iterate_apply {α : Type u} (map : α → α) (count : Nat) (input : α) :
    Data.Function.iterateMap map count (map input) = map (Data.Function.iterateMap map count input) := by
  induction count generalizing input with
  | zero => rfl
  | succ count ih =>
      change Data.Function.iterateMap map count (map (map input)) =
        map (Data.Function.iterateMap map count (map input))
      exact ih (map input)

/-- The retained zero-iterate table evaluates operationally to the original input channel. -/
private def zero_agrees (polynomial : Basic.CoefficientPolynomial) (input : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (gaussianTable (iterate polynomial 0)) input).name input.name := by
  let source := GeometricApproximation.ofNamed input.name
  let sourceEq := CoherentEvaluation.named_agrees input
  let samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (Evaluation.evaluate (gaussianTable (iterate polynomial 0)) source).toApproximation
    source.toApproximation (fun index => by
      change (Evaluation.evaluate (gaussianTable (iterate polynomial 0)) source).sample index =
        source.sample index
      rewrite [Evaluation.evaluate_sample, Dense.Rational.Ascending.eval_gaussian_ofAscending]
      exact gaussianEval_iterate polynomial 0 (source.sample index))
  exact (CoherentEvaluation.evaluate_agrees _ input source sourceEq).trans
    (samples.toNamed.trans sourceEq.symm)

/-- A successor table evaluates as the source polynomial applied to the previous table. -/
private def successor_agrees (polynomial : Basic.CoefficientPolynomial) (count : Nat)
    (input : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (gaussianTable (iterate polynomial (count + 1))) input).name
      (Horner.polynomialEval (gaussianTable polynomial)
        (Horner.polynomialEval (gaussianTable (iterate polynomial count)) input)).name := by
  let source := GeometricApproximation.ofNamed input.name
  apply CoherentEvaluation.composition_agrees (gaussianTable polynomial)
    (gaussianTable (iterate polynomial count)) (gaussianTable (iterate polynomial (count + 1)))
    input source (CoherentEvaluation.named_agrees input)
  intro point
  calc
    _ = GaussianEvaluation.eval (iterate polynomial (count + 1)) point :=
      Dense.Rational.Ascending.eval_gaussian_ofAscending _ point
    _ = GaussianEvaluation.eval polynomial (GaussianEvaluation.eval (iterate polynomial count) point) :=
      GaussianEvaluation.Composition.eval_compose polynomial (iterate polynomial count) point
    _ = _ := by
      have inner := Dense.Rational.Ascending.eval_gaussian_ofAscending (iterate polynomial count) point
      have outer := Dense.Rational.Ascending.eval_gaussian_ofAscending polynomial
        ((gaussianTable (iterate polynomial count)).eval point)
      exact (congrArg (GaussianEvaluation.eval polynomial) inner).symm.trans outer.symm

/-- The retained iterate's actual Horner channel agrees with the finite orbit of actual source evaluations.

Each successor keeps the original input, ascending coefficient tables and
coherent source evaluation. The result is an operational equivalence of the
two finite-request channels, for every finite count.
-/
def coherent_agrees (polynomial : Basic.CoefficientPolynomial) (input : CoherentNamed) :
    (count : Nat) → NamedEquivalent
      (Horner.polynomialEval (gaussianTable (iterate polynomial count)) input).name
      (Data.Function.iterateMap (Horner.polynomialEval (gaussianTable polynomial)) count input).name
  | 0 => zero_agrees polynomial input
  | count + 1 => by
      let map := Horner.polynomialEval (gaussianTable polynomial)
      have previous := coherent_agrees polynomial input count
      let zero := Coherence.exact 0
      have respects := Horner.horner_respects
        (Horner.polynomialEval (gaussianTable (iterate polynomial count)) input)
        (Data.Function.iterateMap map count input) zero zero previous (NamedEquivalent.refl _)
        (gaussianTable polynomial).coeffs
      have step : NamedEquivalent
          (map (Horner.polynomialEval (gaussianTable (iterate polynomial count)) input)).name
          (map (Data.Function.iterateMap map count input)).name := respects
      have agreement := (successor_agrees polynomial count input).trans step
      change NamedEquivalent (Horner.polynomialEval (gaussianTable (iterate polynomial (count + 1))) input).name
        (Data.Function.iterateMap map count (map input)).name
      rewrite [iterate_apply map count input]
      exact agreement

end Purelib.Polynomial.Ascending.Rational.Iteration

end
