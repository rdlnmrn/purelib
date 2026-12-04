module

public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.Sign
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.RealSamples
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Data.Gaussian.Cast
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Real signs of rational polynomials at algebraic channels

Real-axis sampling of the original real input proves realness of the actual
coherent Horner output. This excludes the retained nonreal obstruction and
reads the weak sign from the original evaluated-sidecar classification.
-/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)

/-- The actual rational-polynomial Horner output at an operationally real channel is real.

The input's paid real projection and the existing sample-evaluation comparison
retain both original channels. Every projected polynomial sample has zero
imaginary coordinate, so its original and conjugate samplers agree pointwise.
-/
def outputReal (polynomial : Basic.CoordinatePolynomial) (input : CoherentNamed)
    (real : NamedEquivalent input.name input.conj.name) :
    NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).name
      (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).conj.name := by
  let samples := Evaluation.evaluate (Map.Gaussian.gaussianPolynomial polynomial) (RealProjection.source input)
  have original := RealSamples.output_equivalent polynomial input real
  change NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).name
    samples.toApproximation.toNamed at original
  have conjugated := CoherentNamed.conj_geometric samples original
  have pointwise : ∀ index, samples.toApproximation.sample index = samples.conj.toApproximation.sample index := by
    intro index
    change samples.sample index = samples.conj.sample index
    rewrite [GeometricApproximation.conj_sample]
    change (Evaluation.evaluate (Map.Gaussian.gaussianPolynomial polynomial)
      (RealProjection.source input)).sample index = _
    rewrite [RealSamples.output_sample]
    apply Gaussian.Basic.ext
    · rfl
    · change (0 : Rational) = -0
      rewrite [neg_zero]
      rfl
  have sampleComparison := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    samples.toApproximation samples.conj.toApproximation pointwise
  exact original.trans (sampleComparison.toNamed.trans conjugated.symm)

/-- The retained nonreal branch is impossible for an operationally real rational-polynomial input. -/
def readWeak {input : CoherentNamed} {source : Sidecar input} (polynomial : Basic.CoordinatePolynomial)
    (real : NamedEquivalent input.name input.conj.name)
    (checked : Sign.Result source (Map.Gaussian.gaussianPolynomial polynomial)) :
    Sign.WeakSign (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input) :=
  match checked.classification with
  | .nonreal _ _ notReal => False.elim (notReal ⟨outputReal polynomial input real⟩)
  | .real _ _ _ _ result _ => result

set_option genInjectivity false in
/-- The original algebraic evaluation, proved output realness and its same cached weak sign.

The input sidecar, its operational realness comparison and the rational
coefficient table remain indices. The retained classification contains the
original Horner trace and exact comparison with zero.
-/
structure Result {input : CoherentNamed} (source : Sidecar input)
    (real : NamedEquivalent input.name input.conj.name) (polynomial : Basic.CoordinatePolynomial) where
  /-- The actual original evaluation and its cached sign-or-obstruction inspection. -/
  checked : Sign.Result source (Map.Gaussian.gaussianPolynomial polynomial)
  /-- The retained inspection is the original construction on the same input sidecar. -/
  checked_eq : checked = Sign.build source (Map.Gaussian.gaussianPolynomial polynomial)
  /-- The actual coherent output is real by the original input's realness. -/
  outputReal : NamedEquivalent (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).name
    (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input).conj.name
  /-- The realness comparison uses the same supplied input and polynomial. -/
  outputReal_eq : outputReal = RealSign.outputReal polynomial input real
  /-- The weak sign reads the same retained original classification. -/
  sign : Sign.WeakSign (Horner.polynomialEval (Map.Gaussian.gaussianPolynomial polynomial) input)
  /-- The returned sign is the actual classification with the impossible branch excluded. -/
  sign_eq : sign = readWeak polynomial real checked

constructive_injectivity Result

/-- Evaluate a real algebraic input and retain its actual rational-polynomial weak sign. -/
def build {input : CoherentNamed} (source : Sidecar input)
    (real : NamedEquivalent input.name input.conj.name) (polynomial : Basic.CoordinatePolynomial) :
    Result source real polynomial :=
  let checked := Sign.build source (Map.Gaussian.gaussianPolynomial polynomial)
  { checked := checked
    checked_eq := rfl
    outputReal := outputReal polynomial input real
    outputReal_eq := rfl
    sign := readWeak polynomial real checked
    sign_eq := rfl }

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign

end
