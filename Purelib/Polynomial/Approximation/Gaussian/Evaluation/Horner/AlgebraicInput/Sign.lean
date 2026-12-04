module

public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput
public import Purelib.Approximation.Gaussian.Provenance.Algebraic.Imaginary
public import Purelib.Approximation.Gaussian.Provenance.Algebraic.RealComparisonOrder
import Purelib.Approximation.Gaussian.Division.Obstruction.Zero
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Sign classification of an actual algebraic Horner evaluation

The same original input sidecar constructs the complete Horner trace. An
imaginary inspection either proves the resulting channel is nonreal or
supplies its realness for the actual comparison with exact zero.
-/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.Sign

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Approximation.Gaussian.Process.Imaginary (Separation)

/-- The exact zero channel used by every sign comparison. -/
@[expose] def zeroChannel : CoherentNamed := Coherence.exact (0 : Canonical)

/-- The original exact rational sidecar of the zero channel. -/
@[expose] def zeroSidecar : Sidecar zeroChannel := Sidecar.ofRational (RationalSidecar.exact 0)

/-- Exact zero agrees operationally with its original conjugate. -/
def zeroReal : NamedEquivalent zeroChannel.name zeroChannel.conj.name := by
  have same : Canonical.conj (0 : Canonical) = 0 := by decide +kernel
  have comparison := CoherentNamed.conj_exact (0 : Canonical)
  rewrite [same] at comparison
  exact comparison.symm

/-- Equality or a strict inequality to zero, retaining the actual input channel. -/
abbrev WeakSign (channel : CoherentNamed) :=
  (RealOrder.Strict channel zeroChannel ⊕ NamedEquivalent channel.name zeroChannel.name) ⊕
    RealOrder.Strict zeroChannel channel

/-- Read a weak sign from the same retained original-channel comparison with zero. -/
def weak {channel : CoherentNamed} {sidecar : Sidecar channel}
    {real : NamedEquivalent channel.name channel.conj.name}
    (compared : Sidecar.OrderResult sidecar zeroSidecar real zeroReal) : WeakSign channel :=
  match compared.order with
  | .inl equal => .inl (.inr equal)
  | .inr (.inl negative) => .inl (.inl negative)
  | .inr (.inr positive) => .inr positive

/-- A zero conjugate difference proves operational realness of the same original channel. -/
def realOfZero {channel : CoherentNamed}
    (zero : Equivalence.Zero.ZeroIdentity (Difference.difference channel.conj channel)) :
    NamedEquivalent channel.name channel.conj.name :=
  Difference.equivalent_of_difference_zero channel.conj channel zero

/-- Read the original paid imaginary separation from a retained prepared inspection branch. -/
def nonrealEvidence {channel : CoherentNamed} {sidecar : Sidecar channel}
    (inspection : Sidecar.ImaginaryInspection channel sidecar)
    (prepared : Division.Prepared (Difference.difference channel.conj channel))
    (selected : inspection.compared.decision = .prepared prepared) :
    (observed : Separation.ConjugateObservations channel prepared (Separation.conjugateGap prepared ^ 2)) ×
      { result : Separation channel // result = observed.separation (Separation.conjugateGap_positive prepared)
        (Separation.conjugateGap_paid prepared) } := by
  have evidence := inspection.evidence
  unfold Sidecar.ImaginaryEvidence at evidence
  rewrite [selected] at evidence
  exact evidence

set_option genInjectivity false in
/-- The actual evaluation is nonreal, or its same real channel has a cached weak sign.

The nonreal branch retains the original prepared imaginary difference and
refutes operational realness. The real branch retains the original comparison
with exact zero and the weak sign read from that same comparison.
-/
inductive Classification {input : CoherentNamed} {source : Sidecar input} {polynomial : CoefficientPolynomial}
    (evaluation : Result source polynomial)
    (inspection : Sidecar.ImaginaryInspection (Horner.polynomialEval polynomial input) evaluation.output) : Type 2 where
  /-- The original evaluated channel has a prepared nonzero conjugate difference. -/
  | nonreal (prepared : Division.Prepared (Difference.difference
      (Horner.polynomialEval polynomial input).conj (Horner.polynomialEval polynomial input)))
      (selected : inspection.compared.decision = .prepared prepared)
      (notReal : ¬ Nonempty (NamedEquivalent (Horner.polynomialEval polynomial input).name
        (Horner.polynomialEval polynomial input).conj.name)) : Classification evaluation inspection
  /-- The original real evaluation has a cached comparison and weak sign against exact zero. -/
  | real (zero : Equivalence.Zero.ZeroIdentity (Difference.difference
      (Horner.polynomialEval polynomial input).conj (Horner.polynomialEval polynomial input)))
      (selected : inspection.compared.decision = .excluded zero)
      (compared : Sidecar.OrderResult evaluation.output zeroSidecar (realOfZero zero) zeroReal)
      (compared_eq : compared = Sidecar.compareOrder evaluation.output zeroSidecar (realOfZero zero) zeroReal)
      (result : WeakSign (Horner.polynomialEval polynomial input))
      (result_eq : result = weak (sidecar := evaluation.output) (real := realOfZero zero) compared) :
      Classification evaluation inspection

constructive_injectivity Classification

/-- Classify the unchanged evaluation using its same retained imaginary inspection. -/
def classify {input : CoherentNamed} {source : Sidecar input} {polynomial : CoefficientPolynomial}
    (evaluation : Result source polynomial)
    (inspection : Sidecar.ImaginaryInspection (Horner.polynomialEval polynomial input) evaluation.output) :
    Classification evaluation inspection := by
  cases selected : inspection.compared.decision with
  | excluded zero =>
      let compared := Sidecar.compareOrder evaluation.output zeroSidecar (realOfZero zero) zeroReal
      exact .real zero selected compared rfl
        (weak (sidecar := evaluation.output) (real := realOfZero zero) compared) rfl
  | prepared prepared =>
      have notReal : ¬ Nonempty (NamedEquivalent (Horner.polynomialEval polynomial input).name
          (Horner.polynomialEval polynomial input).conj.name) := by
        intro equal
        cases equal with
        | intro real =>
            exact Division.Obstruction.Zero.ZeroIdentity.incompatible_prepared
              (Difference.difference_zero_of_equivalent (Horner.polynomialEval polynomial input).conj
                (Horner.polynomialEval polynomial input) real) prepared
      exact .nonreal prepared selected notReal

set_option genInjectivity false in
/-- The original Horner trace, actual imaginary inspection and cached sign classification. -/
structure Result {input : CoherentNamed} (source : Sidecar input) (polynomial : CoefficientPolynomial) where
  /-- The original input sidecar and actual finite Horner sidecar trace. -/
  evaluation : AlgebraicInput.Result source polynomial
  /-- The trace is the original Horner construction on those same inputs. -/
  evaluation_eq : evaluation = AlgebraicInput.evaluate source polynomial
  /-- The actual conjugate-difference inspection on that same evaluated sidecar. -/
  inspection : Sidecar.ImaginaryInspection (Horner.polynomialEval polynomial input) evaluation.output
  /-- The inspection is computed from the same retained evaluated sidecar. -/
  inspection_eq : inspection = Sidecar.inspectImaginary (Horner.polynomialEval polynomial input) evaluation.output
  /-- The exact real weak sign or proved nonreal obstruction. -/
  classification : Classification evaluation inspection
  /-- The classification uses the same retained inspection and evaluation. -/
  classification_eq : classification = classify evaluation inspection

constructive_injectivity Result

/-- Evaluate an original algebraic channel and classify the actual coherent Horner output. -/
def build {input : CoherentNamed} (source : Sidecar input) (polynomial : CoefficientPolynomial) :
    Result source polynomial :=
  let evaluation := AlgebraicInput.evaluate source polynomial
  let inspection := Sidecar.inspectImaginary (Horner.polynomialEval polynomial input) evaluation.output
  { evaluation := evaluation
    evaluation_eq := rfl
    inspection := inspection
    inspection_eq := rfl
    classification := classify evaluation inspection
    classification_eq := rfl }

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.Sign

end
