module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Admission
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.ObservationCorrespondence
import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.SelectedLinear
public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.SelectedHigher
import Purelib.RootIsolation.Multiplicity.Observation.CCL.Transport
import Purelib.RootIsolation.Multiplicity.Side.CCL.Transport

/-!
# Matching a residual selection to a built positive root bank

The original positive input, its built observation family and canonical CCL
attachment determine the matching bank index. Both the exact-linear and the
higher branches use the one retained selected factor and original root channel.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RootIsolation
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Basic (NonzeroResult)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Index.NonzeroResult (RootIndex)
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.FactorCorrespondence
open Purelib.RootIsolation.Multiplicity.CCL.Polynomial.HigherCorrespondence

/-- Match the actual selected factor to its original built observation and polynomial site. -/
private def matchObservation {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    (request : Option Rational)
    (input : PositiveSideInput result.rfap.input.reduction.numeratorReduced
      result.rfap.input.reduction.denominatorReduced)
    (sideSame : result.rfap.numeratorSites = .positive input (input.buildFamily request))
    (canonical : result.numeratorCCL = Side.CCL.Basic.sideCCL result.rfap.numeratorSites)
    {channel : CoherentNamed} (residual : Residual result.rfap.input.reduction.numeratorReduced channel)
    (selection : Polynomial.Approximation.Gaussian.Localization.Preparation.Selection
      (prepareSideResidual input residual))
    (observation : PositiveSideInput.FactorObservation input
      (input.contexts.get (contextIndex input residual selection)))
    (observationSame : (input.buildFamily request).observationAt (contextIndex input residual selection) =
      observation) :
    (index : RootIndex result) × NamedEquivalent channel.name (Admission.ofResult result index).channel.name := by
  let factor := contextIndex input residual selection
  let family := input.buildFamily request
  let sideData : Side.CCL.Basic.SideCCL (.positive input family) := sideSame ▸ result.numeratorCCL
  cases observation with
  | exact observed degree oppositeAtRoot =>
      let data := observationSame ▸ sideData factor
      let compared := selectedLinear input residual selection observed degree oppositeAtRoot data
      let site : Observation.Index.ObservationIndex (family.observationAt factor) := observationSame.symm ▸ ()
      let lifted := liftObservation result input family sideSame factor site
      have channelEq : (Admission.ofResult result lifted.val).channel =
          (Observation.CCL.Admission.ofObservation (.exact observed degree oppositeAtRoot) data ()).channel := by
        calc
          _ = (Observation.CCL.Admission.ofObservation (family.observationAt factor)
              (sideData factor) site).channel := lifted.property.2
          _ = _ := observationChannelTransport _ _ observationSame _ _
      refine ⟨lifted.val, ?_⟩
      rewrite [channelEq]
      exact compared
  | higher _ degree =>
      let squarefree : FTA.Squarefree.Input (input.contexts.get factor).focus.part.polynomial :=
        ⟨(input.contexts.get factor).focus.part.squarefree, degree⟩
      let builtBoxes := FTA.Squarefree.Build.BoxFTA.prove squarefree request
      have builtSame : family.observationAt factor = .higher builtBoxes degree :=
        Observation.CCL.Correspondence.builtFamily_higher input factor degree request
      have canonicalSide : sideData = Side.CCL.Basic.sideCCL (.positive input family) := by
        calc
          _ = sideSame ▸ Side.CCL.Basic.sideCCL result.rfap.numeratorSites :=
            congrArg (fun data : Side.CCL.Basic.SideCCL result.rfap.numeratorSites => sideSame ▸ data) canonical
          _ = _ := Side.CCL.Basic.sideCCL_transport _ _ sideSame
      have attached : (builtSame ▸ sideData factor) =
          Observation.CCL.Basic.observationCCL (.higher builtBoxes degree) := by
        have atFactor := congrArg (fun data : Side.CCL.Basic.SideCCL (.positive input family) => data factor)
          canonicalSide
        rewrite [atFactor]
        change (builtSame ▸ Observation.CCL.Basic.observationCCL (family.observationAt factor)) = _
        exact Observation.CCL.Basic.observationCCL_transport _ _ builtSame
      let selected := selectedHigher input residual selection degree
      let computed := Observation.CCL.Correspondence.builtHigher input (input.contexts.get factor)
        degree request selected.root
      have matched : Observation.CCL.Correspondence.HigherMatch input (input.contexts.get factor) builtBoxes degree
          (builtSame ▸ sideData factor) selected.root := by
        rewrite [attached]
        exact computed
      let lifted := liftHigher result input family sideSame factor builtBoxes degree builtSame selected.root matched
      exact ⟨lifted.1.val, selected.equivalent.trans lifted.2⟩

/-- Compute one selected residual factor and its matching original built positive-bank index.

The side equality and canonical attachment identify the actual result's
original constructed family. The exact or higher branch computes its match
from that same retained selection, without a supplied site or completeness
premise. The returned selection is the actual computed selection.
-/
def matchBuiltPositive {polynomial : CoefficientPolynomial} (result : NonzeroResult polynomial)
    (request : Option Rational)
    (input : PositiveSideInput result.rfap.input.reduction.numeratorReduced
      result.rfap.input.reduction.denominatorReduced)
    (sideSame : result.rfap.numeratorSites = .positive input (input.buildFamily request))
    (canonical : result.numeratorCCL = Side.CCL.Basic.sideCCL result.rfap.numeratorSites)
    {channel : CoherentNamed} (residual : Residual result.rfap.input.reduction.numeratorReduced channel) :
    (_selection : { value : Polynomial.Approximation.Gaussian.Localization.Preparation.Selection
      (prepareSideResidual input residual) // value = (prepareSideResidual input residual).select }) ×
      (index : RootIndex result) × NamedEquivalent channel.name (Admission.ofResult result index).channel.name := by
  let selection := (prepareSideResidual input residual).select
  let factor := contextIndex input residual selection
  let observation := (input.buildFamily request).observationAt factor
  let matched := matchObservation result request input sideSame canonical residual selection observation rfl
  exact ⟨⟨selection, rfl⟩, matched.1, matched.2⟩

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial.Correspondence

end
