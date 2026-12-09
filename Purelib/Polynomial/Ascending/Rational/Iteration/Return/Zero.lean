module

public import Purelib.Polynomial.Ascending.Rational.Iteration.Return.Table
public import Purelib.Polynomial.Ascending.Rational.Iteration.Return.Sign
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Operational return identities from a retained return table

Both directions between an operational zero of the retained Gaussian return
table and operational periodicity of the literal finite iterate consume that
same stored coefficient table without rebuilding the return polynomial.
-/

public section
namespace Purelib.Polynomial.Ascending.Rational.Iteration

open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- The ascending table `[0,-1]` evaluates to the negative of its Gaussian argument. -/
private theorem tableNegativeInput (point : Gaussian.Basic.Canonical) :
    GaussianEvaluation.eval ⟨[0, -1]⟩ point = -point := by
  apply Gaussian.Basic.ext <;>
    simp only [GaussianEvaluation.eval, GaussianEvaluation.evalCoefficients,
      Gaussian.Scale.scale_re, Gaussian.Scale.scale_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im,
      Gaussian.Basic.one_re, Gaussian.Basic.one_im,
      Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1

/-- Evaluating the retained Gaussian return table agrees with the literal finite iterate minus its input.

The evaluation on the left consumes `table.gaussian` directly. The exact
coefficient identity `table.original` is used only inside the sample-equality
proof, so later operational comparisons reuse the stored return table.
-/
def ReturnTable.agrees {polynomial : Basic.CoefficientPolynomial} {count : Nat}
    (table : ReturnTable polynomial count) (input : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval table.gaussian input).name
      (Difference.difference input (iterateChannel polynomial count input)).name := by
  let source := GeometricApproximation.ofNamed input.name
  let sourceEq := CoherentEvaluation.named_agrees input
  let iterTable := gaussianTable (iterate polynomial count)
  let iterChannel := Horner.polynomialEval iterTable input
  let iterSource := Evaluation.evaluate iterTable source
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (Evaluation.evaluate table.gaussian source).toApproximation
    (iterSource.add source.neg).toApproximation (fun index => by
      change (Evaluation.evaluate table.gaussian source).sample index =
        (iterSource.add source.neg).sample index
      rewrite [GeometricApproximation.add_sample, GeometricApproximation.neg_sample,
        Evaluation.evaluate_sample, Evaluation.evaluate_sample, table.original,
        Ascending.eval_gaussian_ofAscending, Ascending.eval_gaussian_ofAscending,
        returnAscending, GaussianEvaluation.eval_add, tableNegativeInput]
      rfl)
  have iterEq := CoherentEvaluation.evaluate_agrees iterTable input source sourceEq
  have negEq := CoherentEvaluation.neg_agrees input source sourceEq
  have sumEq := CoherentEvaluation.add_agrees iterChannel (CoherentNamed.neg input)
    iterSource source.neg iterEq negEq
  have differenceEq : NamedEquivalent
      (Horner.polynomialEval table.gaussian input).name
      (Difference.difference input iterChannel).name :=
    (CoherentEvaluation.evaluate_agrees table.gaussian input source sourceEq).trans
      (samples.toNamed.trans sumEq.symm)
  exact differenceEq.trans (Difference.respects input input iterChannel
    (iterateChannel polynomial count input)
    (NamedEquivalent.refl input.name) (coherent_agrees polynomial input count))

/-- An operational zero of the retained return table is operationally periodic under the literal finite iterate. -/
def ReturnTable.iterateEquivalentOfZero {polynomial : Basic.CoefficientPolynomial} {count : Nat}
    (table : ReturnTable polynomial count) (input : CoherentNamed)
    (zero : NamedEquivalent (Horner.polynomialEval table.gaussian input).name (Coherence.exact 0).name) :
    NamedEquivalent (iterateChannel polynomial count input).name input.name :=
  Coherent.Additive.equivalent_of_sub_zero (iterateChannel polynomial count input) input
    ((table.agrees input).symm.trans zero)

/-- An operationally periodic channel is an operational zero of the retained return table. -/
def ReturnTable.zeroOfIterateEquivalent {polynomial : Basic.CoefficientPolynomial} {count : Nat}
    (table : ReturnTable polynomial count) (input : CoherentNamed)
    (returns : NamedEquivalent (iterateChannel polynomial count input).name input.name) :
    NamedEquivalent (Horner.polynomialEval table.gaussian input).name (Coherence.exact 0).name := by
  have cancel : NamedEquivalent
      (Difference.difference input (iterateChannel polynomial count input)).name
      (Coherence.exact 0).name :=
    (Difference.respects input input (iterateChannel polynomial count input) input
      (NamedEquivalent.refl input.name) returns).trans (Arithmetic.Neg.coherentAdd_neg_right input)
  exact (table.agrees input).trans cancel

end Purelib.Polynomial.Ascending.Rational.Iteration
end
