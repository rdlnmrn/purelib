module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.FactorCorrespondence
public import Purelib.RootIsolation.Multiplicity.Observation.CCL.LinearCorrespondence
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Evaluation

/-!
# The original exact observation of a selected linear factor

The original residual selection carries a same-factor root realization. A
linear selected factor retains an exact scalar reading, which identifies the
original exact side observation without constructing another numerical root.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial.FactorCorrespondence

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation

/-- A degree-one retained factor realization supplies its original exact scalar reading. -/
private def linearReading {entry : Positive.PositiveEntry}
    (factor : Purelib.RootIsolation.Residual.Multiplicity.Factor entry)
    (roots : CoherentRoot.Multiplicity.Realization factor)
    (index : Fin (CoherentRoot.Multiplicity.count factor)) (degree : entry.part.polynomial.natDegree = 1) :
    { reading : RationalSidecar (roots.channel index) // roots.scalar? index = some reading } := by
  cases factor with
  | linear factorDegree data inverse inverseEq =>
      cases roots with
      | linear value valueEq geometric geometricEq =>
          let reading : RationalSidecar value := ⟨data.point, by
            rewrite [valueEq]
            exact NamedEquivalent.refl _⟩
          exact ⟨reading, rfl⟩
  | higher factorDegree preparation =>
      have impossible : 2 ≤ 1 := degree ▸ factorDegree
      exact False.elim ((show ¬ 2 ≤ 1 by decide) impossible)

/-- Extract the actual selected factor's exact scalar reading when its degree is one. -/
def selectedLinearReading {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel)
    (selection : Polynomial.Approximation.Gaussian.Localization.Preparation.Selection
      (prepareSideResidual input residual)) (degree : selection.factorPolynomial.natDegree = 1) :
    RationalSidecar selection.channel := by
  let preparation := prepareSideResidual input residual
  let occurrence := selection.occurrence
  let factor := preparation.factors.factors.get occurrence.factorIndex
  let roots := preparation.roots.get occurrence.factorIndex
  let reading := linearReading factor roots occurrence.rootIndex degree
  have channelEq : selection.channel = (roots.channel occurrence.rootIndex) :=
    preparation.roots.channel_projections occurrence
  exact channelEq.symm ▸ reading.val

/-- The retained linear selection agrees with the original context's exact observation.

The context is computed from the same selection. The retained scalar reading
is shown to be a zero of that exact factor, then linear-root uniqueness links
it to the observation's original point and unit-index admission.
-/
def selectedLinear {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel)
    (selection : Polynomial.Approximation.Gaussian.Localization.Preparation.Selection
      (prepareSideResidual input residual))
    (observed : Dense.Gaussian.Roots.Certificate.ExactRoot
      (input.contexts.get (contextIndex input residual selection)).focus.part.polynomial)
    (degree : (input.contexts.get (contextIndex input residual selection)).focus.part.polynomial.natDegree = 1)
    (oppositeAtRoot : opposite.eval observed.point ≠ 0)
    (data : Observation.CCL.Basic.ObservationCCL (.exact observed degree oppositeAtRoot)) :
    NamedEquivalent channel.name (Observation.CCL.Admission.ofObservation
      (.exact observed degree oppositeAtRoot) data ()).channel.name := by
  have factorEq := context_polynomial input residual selection
  have selectedDegree : selection.factorPolynomial.natDegree = 1 := by
    rewrite [← factorEq]
    exact degree
  let reading := selectedLinearReading input residual selection selectedDegree
  let linearData := Dense.Gaussian.Roots.Linear.rootData selectedDegree
  have evaluatedZero : selection.factorPolynomial.eval reading.value = 0 := by
    have respects := Horner.horner_respects selection.channel (Coherence.exact reading.value)
      (Coherence.exact 0) (Coherence.exact 0) reading.equivalent (NamedEquivalent.refl _)
      selection.factorPolynomial.coeffs
    have zero := selection.residualCertificate.equation
    have atExact := respects.symm.trans zero
    have exactValue := Horner.polynomialEval_exact selection.factorPolynomial reading.value
    have constantZero := exactValue.symm.trans atExact
    exact constantZero.constant_samples_eq _ 0 (fun _ => rfl) (fun _ => rfl)
  have observedZero : selection.factorPolynomial.eval observed.point = 0 := by
    rewrite [← factorEq]
    exact observed.root
  have readingEq := linearData.point_eq_of_root reading.value evaluatedZero
  have observedEq := linearData.point_eq_of_root observed.point observedZero
  have pointsEqual : reading.value = observed.point := readingEq.trans observedEq.symm
  have selectedAgreement : NamedEquivalent selection.channel.name
      (Observation.CCL.Admission.ofObservation (.exact observed degree oppositeAtRoot) data ()).channel.name := by
    change NamedEquivalent selection.channel.name (Coherence.exact observed.point).name
    rewrite [← pointsEqual]
    exact reading.equivalent
  exact (selectedEquivalent input residual selection).trans selectedAgreement

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial.FactorCorrespondence

end
