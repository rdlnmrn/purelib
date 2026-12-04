module

public import Purelib.Approximation.Gaussian.Name.Coherent.RealProjection
public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
public import Purelib.Polynomial.Approximation.CoherentEvaluation
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Signed rational samples of a real polynomial channel

The original operational polynomial sign is transported to the evaluation of
the same endpoint's real-axis sampler. Its retained sequence state then gives
an explicit finite tail of rational samples with the corresponding strict sign.
-/

public section
namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealSamples

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation

/-- Evaluate the embedded rational polynomial on the endpoint's retained real-axis samples. -/
@[expose] def output (polynomial : Basic.CoordinatePolynomial) (endpoint : CoherentNamed) : CoherentNamed :=
  CoherentNamed.ofApproximation
    (Evaluation.evaluate (Map.Gaussian.gaussianPolynomial polynomial)
      (RealProjection.source endpoint)).toApproximation

/-- Original coherent polynomial evaluation agrees with the real-axis sample evaluation.

The original endpoint, supplied realness comparison and both evaluation
programs remain the operands of this finite operational comparison.
-/
def output_equivalent (polynomial : Basic.CoordinatePolynomial) (endpoint : CoherentNamed)
    (real : NamedEquivalent endpoint.name endpoint.conj.name) :
    NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) endpoint).name
      (output polynomial endpoint).name :=
  CoherentEvaluation.evaluate_agrees (Map.Gaussian.gaussianPolynomial polynomial) endpoint
    (RealProjection.source endpoint) (RealProjection.equivalent endpoint real)

/-- The paid transport of a negative original polynomial sign to its actual sampled output. -/
abbrev NegativeSelection (polynomial : Basic.CoordinatePolynomial) (endpoint : CoherentNamed)
    (real : NamedEquivalent endpoint.name endpoint.conj.name)
    (sign : RealOrder.Strict (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) endpoint)
      (Coherence.exact 0)) :=
  (aligned : RealOrder.Strict.Alignment
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) endpoint)
      (output polynomial endpoint) sign.firstState sign.gap sign.positive
      (output_equivalent polynomial endpoint real)) ×
    { result : RealOrder.Strict (output polynomial endpoint) (Coherence.exact 0) //
      result.firstState = aligned.targetRequest.reading.state ∧
      result.secondState = sign.secondState ∧ result.gap = sign.gap / 4 }

/-- Pay a negative sign comparison and retain its original endpoint, alignment and output state. -/
def selectNegative (polynomial : Basic.CoordinatePolynomial) (endpoint : CoherentNamed)
    (real : NamedEquivalent endpoint.name endpoint.conj.name)
    (sign : RealOrder.Strict (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) endpoint)
      (Coherence.exact 0)) : NegativeSelection polynomial endpoint real sign :=
  sign.replaceFirst (output_equivalent polynomial endpoint real)

/-- The paid transport of a positive original polynomial sign to its actual sampled output. -/
abbrev PositiveSelection (polynomial : Basic.CoordinatePolynomial) (endpoint : CoherentNamed)
    (real : NamedEquivalent endpoint.name endpoint.conj.name)
    (sign : RealOrder.Strict (Coherence.exact 0)
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) endpoint)) :=
  (aligned : RealOrder.Strict.Alignment
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) endpoint)
      (output polynomial endpoint) sign.secondState sign.gap sign.positive
      (output_equivalent polynomial endpoint real)) ×
    { result : RealOrder.Strict (Coherence.exact 0) (output polynomial endpoint) //
      result.firstState = sign.firstState ∧
      result.secondState = aligned.targetRequest.reading.state ∧ result.gap = sign.gap / 4 }

/-- Pay a positive sign comparison and retain its original endpoint, alignment and output state. -/
def selectPositive (polynomial : Basic.CoordinatePolynomial) (endpoint : CoherentNamed)
    (real : NamedEquivalent endpoint.name endpoint.conj.name)
    (sign : RealOrder.Strict (Coherence.exact 0)
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) endpoint)) :
    PositiveSelection polynomial endpoint real sign :=
  sign.replaceSecond (output_equivalent polynomial endpoint real)

/-- A real-axis output sample is the exact embedding of the rational polynomial at the same input sample. -/
theorem output_sample (polynomial : Basic.CoordinatePolynomial) (endpoint : CoherentNamed) (index : Nat) :
    (Evaluation.evaluate (Map.Gaussian.gaussianPolynomial polynomial)
      (RealProjection.source endpoint)).sample index =
      Cast.CoordinateTaylor.ofCoordinate (polynomial.eval ((RealProjection.source endpoint).sample index).re) := by
  rw [Evaluation.evaluate_sample]
  have point : (RealProjection.source endpoint).sample index =
      Cast.CoordinateTaylor.ofCoordinate ((RealProjection.source endpoint).sample index).re := by
    apply Basic.ext
    · rfl
    · exact RealProjection.source_sample_im endpoint index
  rw [point, Map.Gaussian.eval_gaussianPolynomial]
  rfl

/-- Every sampled value after a retained negative output state is strictly negative.

The conclusion reads the same rational endpoint sample and keeps the positive
gap from the actual transported order as its quantitative sign margin.
-/
theorem negative_sample (polynomial : Basic.CoordinatePolynomial) (endpoint : CoherentNamed)
    (sign : RealOrder.Strict (output polynomial endpoint) (Coherence.exact 0))
    (index : Nat) (after : (show Nat from sign.firstState) ≤ index) :
    polynomial.eval ((RealProjection.source endpoint).sample index).re ≤ -sign.gap := by
  have samplePossible : (output polynomial endpoint).name.process.Possible sign.firstState
      ((Evaluation.evaluate (Map.Gaussian.gaussianPolynomial polynomial)
        (RealProjection.source endpoint)).sample index) := by
    change ∃ later : Nat, (show Nat from sign.firstState) ≤ later ∧ _ = _
    exact ⟨index, after, rfl⟩
  have zeroPossible : (Coherence.exact (0 : Canonical)).name.process.Possible sign.secondState 0 := by
    change (0 : Canonical) = 0
    rfl
  have bound := sign.lower samplePossible zeroPossible
  rw [output_sample] at bound
  change sign.gap ≤ 0 - polynomial.eval ((RealProjection.source endpoint).sample index).re at bound
  have reversed := Fraction.Order.Arithmetic.neg_le_neg_direct bound
  calc
    polynomial.eval ((RealProjection.source endpoint).sample index).re =
        -(0 - polynomial.eval ((RealProjection.source endpoint).sample index).re) := by ring1
    _ ≤ -sign.gap := reversed

/-- Every sampled value after a retained positive output state is strictly positive.

The same retained real input sample and positive transported gap are read
without selecting or approximating a completed endpoint.
-/
theorem positive_sample (polynomial : Basic.CoordinatePolynomial) (endpoint : CoherentNamed)
    (sign : RealOrder.Strict (Coherence.exact 0) (output polynomial endpoint))
    (index : Nat) (after : (show Nat from sign.secondState) ≤ index) :
    sign.gap ≤ polynomial.eval ((RealProjection.source endpoint).sample index).re := by
  have samplePossible : (output polynomial endpoint).name.process.Possible sign.secondState
      ((Evaluation.evaluate (Map.Gaussian.gaussianPolynomial polynomial)
        (RealProjection.source endpoint)).sample index) := by
    change ∃ later : Nat, (show Nat from sign.secondState) ≤ later ∧ _ = _
    exact ⟨index, after, rfl⟩
  have zeroPossible : (Coherence.exact (0 : Canonical)).name.process.Possible sign.firstState 0 := by
    change (0 : Canonical) = 0
    rfl
  have bound := sign.lower zeroPossible samplePossible
  rw [output_sample] at bound
  change sign.gap ≤ polynomial.eval ((RealProjection.source endpoint).sample index).re - 0 at bound
  calc
    sign.gap ≤ polynomial.eval ((RealProjection.source endpoint).sample index).re - 0 := bound
    _ = polynomial.eval ((RealProjection.source endpoint).sample index).re := by ring1

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealSamples
