module

public import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Interval
import Purelib.Polynomial.Approximation.CoherentEvaluation
public import Purelib.Approximation.Gaussian.Name.RealInterval
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign
public import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealInterval
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Polynomial range transport from weak interval membership

The actual input's retained weak endpoint comparisons select a bounded
geometric source. Every evaluated source sample satisfies the supplied
rational range certificate, while a paid comparison retains the original
coherent Horner output.
-/

public section
namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealInterval.Transport

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation

/-- The actual polynomial evaluation samples over the selected original-input source. -/
def outputSource {bounds : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name}
    (selected : IntervalSampler.WeakSelection bounds input real) (polynomial : CoefficientPolynomial) :
    GeometricApproximation := Approximation.Evaluation.evaluate polynomial (IntervalSampler.weakSource selected)

/-- The original coherent Horner output agrees with the same selected sampled output. -/
def outputEquivalent {bounds : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name}
    (selected : IntervalSampler.WeakSelection bounds input real) (polynomial : CoefficientPolynomial) :
    NamedEquivalent (Horner.polynomialEval polynomial input).name
      (outputSource selected polynomial).toApproximation.toNamed :=
  CoherentEvaluation.evaluate_agrees polynomial input (IntervalSampler.weakSource selected)
    (IntervalSampler.weakEquivalent selected)

/-- A whole-interval rational certificate bounds the same selected sampled polynomial output.

The certificate applies to every rational point in the closed source interval.
The result keeps all output candidates in the closed target interval, including
images at either boundary. `outputEquivalent` separately relates this name to
the original coherent Horner evaluation.
-/
theorem outputContains {bounds : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name}
    (selected : IntervalSampler.WeakSelection bounds input real) (polynomial : CoefficientPolynomial)
    (target : Rat.Interval.Bounds)
    (range : ∀ x : Fraction.Rational, bounds.Contains x →
      (polynomial.eval (⟨x, 0⟩ : Canonical)).im = 0 ∧
        target.Contains (polynomial.eval (⟨x, 0⟩ : Canonical)).re) :
    Name.RealInterval.Contains target (outputSource selected polynomial).toApproximation.toNamed := by
  change Name.RealInterval.Contains target
    (Approximation.Evaluation.evaluate polynomial (IntervalSampler.weakSource selected)).toApproximation.toNamed
  apply Name.RealInterval.ofSamples
  intro index
  rewrite [Approximation.Evaluation.evaluate_sample]
  have possible : (IntervalSampler.weakSource selected).toApproximation.toNamed.process.Possible
      (IntervalSampler.weakSource selected).toApproximation.toNamed.state
      ((IntervalSampler.weakSource selected).sample index) := by
    change ∃ later : Nat, 0 ≤ later ∧ _ = _
    exact ⟨index, Nat.zero_le index, rfl⟩
  have inside := IntervalSampler.weakContains selected possible
  have asReal : (IntervalSampler.weakSource selected).sample index =
      (⟨((IntervalSampler.weakSource selected).sample index).re, 0⟩ : Canonical) := by
    apply Purelib.Data.Gaussian.Basic.ext
    · rfl
    · exact inside.1
  rewrite [asReal]
  exact range _ inside.2

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealInterval.Transport

namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealInterval.Algebraic

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Strict
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Rational

/-- The same evaluated source as a coherent sample channel. -/
@[expose] def sampled {source : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name}
    (selected : IntervalSampler.WeakSelection source input real) (polynomial : Basic.CoordinatePolynomial) :
    CoherentNamed :=
  CoherentNamed.ofApproximation
    (Transport.outputSource selected (Map.Gaussian.gaussianPolynomial polynomial)).toApproximation

/-- A pointwise rational range certificate for the original embedded polynomial. -/
abbrev Range (source target : Rat.Interval.Bounds) (polynomial : Basic.CoordinatePolynomial) :=
  ∀ point : Fraction.Rational, source.Contains point →
    ((Map.Gaussian.gaussianPolynomial polynomial).eval (⟨point, 0⟩ : Canonical)).im = 0 ∧
      target.Contains ((Map.Gaussian.gaussianPolynomial polynomial).eval (⟨point, 0⟩ : Canonical)).re

/-- The original Horner output and selected sampled output retain their paid comparison. -/
def sampledEquivalent {source : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name}
    (selected : IntervalSampler.WeakSelection source input real) (polynomial : Basic.CoordinatePolynomial) :
    NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).name
      (sampled selected polynomial).name :=
  Transport.outputEquivalent selected (Map.Gaussian.gaussianPolynomial polynomial)

/-- The same sampled output satisfies the supplied whole-interval range certificate. -/
theorem sampledContains {source : Rat.Interval.Bounds} {input : CoherentNamed}
    {real : NamedEquivalent input.name input.conj.name}
    (selected : IntervalSampler.WeakSelection source input real) (polynomial : Basic.CoordinatePolynomial)
    (target : Rat.Interval.Bounds) (range : Range source target polynomial) :
    Name.RealInterval.Contains target (sampled selected polynomial).name :=
  Transport.outputContains selected (Map.Gaussian.gaussianPolynomial polynomial) target range

set_option genInjectivity false in
/-- Exact construction equalities for an algebraic Horner real-interval transport result. -/
structure ResultLaws (source target : Rat.Interval.Bounds) (input : CoherentNamed) (owner : Sidecar input)
    (real : NamedEquivalent input.name input.conj.name) (polynomial : Basic.CoordinatePolynomial)
    (lower : IntervalSampler.LowerWeak source input) (upper : IntervalSampler.UpperWeak source input)
    (range : Range source target polynomial)
    (selection : IntervalSampler.WeakSelection source input real)
    (evaluation : Horner.AlgebraicInput.Result owner (Map.Gaussian.gaussianPolynomial polynomial))
    (outputReal : NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).name
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).conj.name)
    (comparison : NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).name
      (sampled selection polynomial).name)
    (outputBounds : Sidecar.RealInterval.Bounds target
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input) (sampled selection polynomial)
      evaluation.output outputReal comparison (sampledContains selection polynomial target range)) : Prop where
  /-- The selection is computed from the original weak endpoint comparisons. -/
  selection_eq : selection = IntervalSampler.selectWeak source input real lower upper
  /-- The cached evaluation is the original Horner sidecar construction. -/
  evaluation_eq : evaluation = Horner.AlgebraicInput.evaluate owner (Map.Gaussian.gaussianPolynomial polynomial)
  /-- Output realness comes from the same original input and polynomial. -/
  outputReal_eq : outputReal = Horner.AlgebraicInput.RealSign.outputReal polynomial input real
  /-- The comparison uses the original selected input source. -/
  comparison_eq : comparison = sampledEquivalent selection polynomial
  /-- The weak bounds are computed from the retained output owner and comparison. -/
  outputBounds_eq : outputBounds = Sidecar.RealInterval.bounds target
    (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input) (sampled selection polynomial)
    evaluation.output outputReal comparison (sampledContains selection polynomial target range)

set_option genInjectivity false in
/-- One original algebraic Horner output and its retained weak target-interval comparisons.

The selected input branch retains both supplied weak endpoint comparisons.
The algebraic Horner trace is computed once from the original input owner.
The output realness, comparison to the bounded sampled output and both actual
algebraic endpoint comparisons all concern that same original Horner channel.
-/
structure Result (source target : Rat.Interval.Bounds) (input : CoherentNamed) (owner : Sidecar input)
    (real : NamedEquivalent input.name input.conj.name) (polynomial : Basic.CoordinatePolynomial)
    (lower : IntervalSampler.LowerWeak source input) (upper : IntervalSampler.UpperWeak source input)
    (range : Range source target polynomial) where
  /-- The original endpoint or paid strict-interior input-source selection. -/
  selection : IntervalSampler.WeakSelection source input real
  /-- The complete Horner trace and original algebraic output owner. -/
  evaluation : Horner.AlgebraicInput.Result owner (Map.Gaussian.gaussianPolynomial polynomial)
  /-- The original Horner output is operationally real. -/
  outputReal : NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).name
    (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).conj.name
  /-- The actual original output agrees with the selected sampled output. -/
  comparison : NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).name
    (sampled selection polynomial).name
  /-- Both original algebraic output-endpoint comparisons and their weak readbacks. -/
  outputBounds : Sidecar.RealInterval.Bounds target
    (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input) (sampled selection polynomial)
    evaluation.output outputReal comparison (sampledContains selection polynomial target range)
  /-- Exact construction equalities for every cached transport component. -/
  laws : ResultLaws source target input owner real polynomial lower upper range
    selection evaluation outputReal comparison outputBounds

constructive_injectivity Result

namespace Result

/-- The selection is computed from the original weak endpoint comparisons. -/
theorem selection_eq {source target : Rat.Interval.Bounds} {input : CoherentNamed} {owner : Sidecar input}
    {real : NamedEquivalent input.name input.conj.name} {polynomial : Basic.CoordinatePolynomial}
    {lower : IntervalSampler.LowerWeak source input} {upper : IntervalSampler.UpperWeak source input}
    {range : Range source target polynomial}
    (result : Result source target input owner real polynomial lower upper range) :
    result.selection = IntervalSampler.selectWeak source input real lower upper :=
  result.laws.selection_eq

/-- The cached evaluation is the original Horner sidecar construction. -/
theorem evaluation_eq {source target : Rat.Interval.Bounds} {input : CoherentNamed} {owner : Sidecar input}
    {real : NamedEquivalent input.name input.conj.name} {polynomial : Basic.CoordinatePolynomial}
    {lower : IntervalSampler.LowerWeak source input} {upper : IntervalSampler.UpperWeak source input}
    {range : Range source target polynomial}
    (result : Result source target input owner real polynomial lower upper range) :
    result.evaluation = Horner.AlgebraicInput.evaluate owner (Map.Gaussian.gaussianPolynomial polynomial) :=
  result.laws.evaluation_eq

/-- Output realness comes from the same original input and polynomial. -/
theorem outputReal_eq {source target : Rat.Interval.Bounds} {input : CoherentNamed} {owner : Sidecar input}
    {real : NamedEquivalent input.name input.conj.name} {polynomial : Basic.CoordinatePolynomial}
    {lower : IntervalSampler.LowerWeak source input} {upper : IntervalSampler.UpperWeak source input}
    {range : Range source target polynomial}
    (result : Result source target input owner real polynomial lower upper range) :
    result.outputReal = Horner.AlgebraicInput.RealSign.outputReal polynomial input real :=
  result.laws.outputReal_eq

/-- The comparison uses the original selected input source. -/
theorem comparison_eq {source target : Rat.Interval.Bounds} {input : CoherentNamed} {owner : Sidecar input}
    {real : NamedEquivalent input.name input.conj.name} {polynomial : Basic.CoordinatePolynomial}
    {lower : IntervalSampler.LowerWeak source input} {upper : IntervalSampler.UpperWeak source input}
    {range : Range source target polynomial}
    (result : Result source target input owner real polynomial lower upper range) :
    result.comparison = sampledEquivalent result.selection polynomial :=
  result.laws.comparison_eq

/-- The weak bounds are computed from the retained output owner and comparison. -/
theorem outputBounds_eq {source target : Rat.Interval.Bounds} {input : CoherentNamed} {owner : Sidecar input}
    {real : NamedEquivalent input.name input.conj.name} {polynomial : Basic.CoordinatePolynomial}
    {lower : IntervalSampler.LowerWeak source input} {upper : IntervalSampler.UpperWeak source input}
    {range : Range source target polynomial}
    (result : Result source target input owner real polynomial lower upper range) :
    result.outputBounds = Sidecar.RealInterval.bounds target
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input)
      (sampled result.selection polynomial) result.evaluation.output result.outputReal result.comparison
      (sampledContains result.selection polynomial target range) :=
  result.laws.outputBounds_eq

end Result

/-- Transport a whole rational range certificate to the actual original algebraic Horner output.

No search-success premise is used. Endpoint equality remains its original
branch; strict membership retains its original paid sampler alignments. The
returned output bounds come from the actual cached Horner output owner.
-/
def build (source target : Rat.Interval.Bounds) (input : CoherentNamed) (owner : Sidecar input)
    (real : NamedEquivalent input.name input.conj.name) (polynomial : Basic.CoordinatePolynomial)
    (lower : IntervalSampler.LowerWeak source input) (upper : IntervalSampler.UpperWeak source input)
    (range : Range source target polynomial) : Result source target input owner real polynomial lower upper range := by
  let selection := IntervalSampler.selectWeak source input real lower upper
  let evaluation := Horner.AlgebraicInput.evaluate owner (Map.Gaussian.gaussianPolynomial polynomial)
  let outputReal := Horner.AlgebraicInput.RealSign.outputReal polynomial input real
  let comparison := sampledEquivalent selection polynomial
  let outputBounds := Sidecar.RealInterval.bounds target
    (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input) (sampled selection polynomial)
    evaluation.output outputReal comparison (sampledContains selection polynomial target range)
  exact {
    selection, evaluation, outputReal, comparison, outputBounds
    laws := {
      selection_eq := rfl
      evaluation_eq := rfl
      outputReal_eq := rfl
      comparison_eq := rfl
      outputBounds_eq := rfl
    }
  }

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealInterval.Algebraic

end
