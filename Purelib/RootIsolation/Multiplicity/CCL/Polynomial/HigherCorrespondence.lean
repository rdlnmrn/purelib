module

public import Purelib.RootIsolation.Multiplicity.Observation.CCL.Correspondence
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Admission
import Purelib.RootIsolation.Multiplicity.Side.Index

/-!
# Lifting a higher-observation match to a polynomial root index

The side and observation equalities identify actual components of one retained
result. Transport preserves the original attachment and the selected degree
index, and therefore the resulting polynomial admission has the same channel.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial.HigherCorrespondence

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex)

/-- Equal observations transport their original attachment, site index and admitted channel together. -/
theorem observationChannelTransport {source opposite : CoefficientPolynomial}
    {input : PositiveSideInput source opposite}
    {context : Context.Basic.PositiveContext input.entries}
    (left right : PositiveSideInput.FactorObservation input context) (same : left = right)
    (data : Observation.CCL.Basic.ObservationCCL left)
    (index : Observation.Index.ObservationIndex right) :
    (Observation.CCL.Admission.ofObservation left data (same.symm ▸ index)).channel =
      (Observation.CCL.Admission.ofObservation right (same ▸ data) index).channel := by
  cases same
  rfl

/-- Transport a site index to an equal original side, retaining its dependent owner. -/
@[expose] def transportSideIndex {source opposite : CoefficientPolynomial}
    (left right : Side.Basic.SideResult source opposite) (same : left = right)
    (index : Side.Index.SideIndex right) : Side.Index.SideIndex left := by
  cases same
  exact index

/-- Equal sides transport their original attachment, site index and admitted channel together. -/
theorem sideChannelTransport {source opposite : CoefficientPolynomial}
    (left right : Side.Basic.SideResult source opposite) (same : left = right)
    (data : Side.CCL.Basic.SideCCL left) (index : Side.Index.SideIndex right) :
    (Side.CCL.Admission.ofSide left data (transportSideIndex left right same index)).channel =
      (Side.CCL.Admission.ofSide right (same ▸ data) index).channel := by
  cases same
  rfl

/-- Lift a retained higher-factor match to the original polynomial root index.

The side equality identifies the actual reduced numerator side of `result`;
the observation equality identifies the actual factor observation. Both CCL
attachments and the selected degree index are transported along these exact
equalities. The returned index is an index of the original result, and the
operational comparison addresses its original admitted channel. This operation
does not establish that a root of the source belongs to the chosen factor.
-/
def liftHigher {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    (input : PositiveSideInput result.rfap.input.reduction.numeratorReduced
      result.rfap.input.reduction.denominatorReduced)
    (family : PositiveSideInput.PositiveFamily input)
    (sideSame : result.rfap.numeratorSites = .positive input family)
    (factor : Fin input.contexts.length)
    (boxes : FTA.Squarefree.BoxResult (input.contexts.get factor).focus.part.polynomial)
    (degree : 2 ≤ (input.contexts.get factor).focus.part.polynomial.natDegree)
    (observationSame : family.observationAt factor = .higher boxes degree)
    {track : Track.Basic.WindingOneTrack (input.contexts.get factor).focus.part.polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
        (input.contexts.get factor).focus.part.polynomial)}
    (root : CoherentRoot.CertifiedName track)
    (matched : Observation.CCL.Correspondence.HigherMatch input (input.contexts.get factor) boxes degree
      (observationSame ▸ ((sideSame ▸ result.numeratorCCL) factor)) root) :
    (index : { index : RootIndex result // index =
      transportSideIndex result.rfap.numeratorSites (.positive input family) sideSame
        (⟨factor, observationSame.symm ▸ matched.index⟩ :
          Side.Index.SideIndex (.positive input family)) }) ×
      NamedEquivalent root.value.name (Admission.ofResult result index.val).channel.name := by
  let sideData : Side.CCL.Basic.SideCCL (.positive input family) := sideSame ▸ result.numeratorCCL
  let site : Side.Index.SideIndex (.positive input family) :=
    ⟨factor, observationSame.symm ▸ matched.index⟩
  let index : RootIndex result :=
    transportSideIndex result.rfap.numeratorSites (.positive input family) sideSame site
  have observationChannel :
      (Observation.CCL.Admission.ofObservation (family.observationAt factor) (sideData factor)
        (observationSame.symm ▸ matched.index)).channel =
      (Observation.CCL.Admission.ofObservation (.higher boxes degree)
        (observationSame ▸ sideData factor) matched.index).channel :=
    observationChannelTransport _ _ observationSame _ _
  have sideChannel :
      (Side.CCL.Admission.ofSide result.rfap.numeratorSites result.numeratorCCL index).channel =
      (Observation.CCL.Admission.ofObservation (.higher boxes degree)
        (observationSame ▸ sideData factor) matched.index).channel := by
    calc
      _ = (Side.CCL.Admission.ofSide (.positive input family) sideData site).channel :=
        sideChannelTransport _ _ sideSame _ _
      _ = _ := observationChannel
  have agreement : NamedEquivalent root.value.name (Admission.ofResult result index).channel.name := by
    change NamedEquivalent root.value.name
      (Side.CCL.Admission.ofSide result.rfap.numeratorSites result.numeratorCCL index).channel.name
    rewrite [sideChannel]
    exact matched.equivalent
  exact ⟨⟨index, rfl⟩, agreement⟩

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial.HigherCorrespondence

end
