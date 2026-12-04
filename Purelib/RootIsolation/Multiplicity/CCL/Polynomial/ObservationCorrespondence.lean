module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.HigherCorrespondence

/-!
# Original polynomial index of a retained observation site

The actual side equality transports the dependent index and attachment to
one original polynomial root index. Its admission has the exact same channel
as the original observation site, for both exact and higher observations.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.RootIsolation
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.HigherCorrespondence

/-- Lift an actual side observation site to its original polynomial root index.

The supplied side equality refers to the original result itself. The exact
attachment and the observation's own site index are transported together;
the returned original polynomial admission has the identical channel.
-/
def liftObservation {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    (input : PositiveSideInput result.rfap.input.reduction.numeratorReduced
      result.rfap.input.reduction.denominatorReduced)
    (family : PositiveSideInput.PositiveFamily input)
    (sideSame : result.rfap.numeratorSites = .positive input family)
    (factor : Fin input.contexts.length)
    (site : Observation.Index.ObservationIndex (family.observationAt factor)) :
    { index : RootIndex result //
      index = transportSideIndex result.rfap.numeratorSites (.positive input family) sideSame ⟨factor, site⟩ ∧
      (Admission.ofResult result index).channel =
        (Observation.CCL.Admission.ofObservation (family.observationAt factor)
          ((sideSame ▸ result.numeratorCCL) factor) site).channel } := by
  let originalSite : Side.Index.SideIndex (.positive input family) := ⟨factor, site⟩
  let index : RootIndex result :=
    transportSideIndex result.rfap.numeratorSites (.positive input family) sideSame originalSite
  have sameChannel := sideChannelTransport result.rfap.numeratorSites (.positive input family) sideSame
    result.numeratorCCL originalSite
  have actualChannel : (Admission.ofResult result index).channel =
      (Observation.CCL.Admission.ofObservation (family.observationAt factor)
        ((sideSame ▸ result.numeratorCCL) factor) site).channel := by
    exact sameChannel
  exact ⟨index, rfl, actualChannel⟩

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence

end
