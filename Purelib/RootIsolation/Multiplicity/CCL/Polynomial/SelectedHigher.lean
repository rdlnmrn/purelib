module

public import Purelib.RootIsolation.Multiplicity.CCL.Polynomial.FactorCorrespondence
public import Purelib.RootIsolation.Multiplicity.Observation.CCL.BuiltCorrespondence
import Purelib.Riemann.RootContinuation.CoherentRoot.Multiplicity

/-!
# The retained track of a selected higher factor

The actual selected factor realization owns its track and root certificate.
Their polynomial index is transported to the matching original side context
without replacing the track or its cached root program.
-/

public section

namespace Purelib.RootIsolation.Multiplicity.CCL.Polynomial.FactorCorrespondence

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Coprime.Side (PositiveSideInput)
open Purelib.Polynomial.Approximation.Gaussian (Residual)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation

set_option genInjectivity false in
/-- An original factor track and its cached root, linked to a supplied numerical channel. -/
structure TrackMatch (polynomial : CoefficientPolynomial) (channel : CoherentNamed) where
  /-- The retained winding-one track on the polynomial's large square box. -/
  track : Track.Basic.WindingOneTrack polynomial (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)
  /-- The cached coherent root certificate on that retained track. -/
  root : CoherentRoot.CertifiedName track
  /-- Operational equivalence linking the supplied channel to the retained root's coherent name. -/
  equivalent : NamedEquivalent channel.name root.value.name

/-- A higher retained factor realization exposes its actual selected original track and cached root. -/
private def higherRoot {entry : Positive.PositiveEntry}
    (factor : Purelib.RootIsolation.Residual.Multiplicity.Factor entry)
    (roots : CoherentRoot.Multiplicity.Realization factor)
    (index : Fin (CoherentRoot.Multiplicity.count factor)) (higher : 2 ≤ entry.part.polynomial.natDegree) :
    TrackMatch entry.part.polynomial (roots.channel index) := by
  cases factor with
  | linear degree data inverse inverseEq =>
      have impossible : 2 ≤ 1 := degree ▸ higher
      exact False.elim ((show ¬ 2 ≤ 1 by decide) impossible)
  | higher degree preparation =>
      cases roots with
      | higher family =>
          let track := preparation.boxes.isolation.tracks.get index
          let root := family.get index
          exact ⟨track, root, NamedEquivalent.refl _⟩

/-- Transport one exact retained track and root along a displayed polynomial equality. -/
private def transportTrack {first second : CoefficientPolynomial} {channel : CoherentNamed}
    (same : first = second) (matched : TrackMatch second channel) : TrackMatch first channel := by
  cases same
  exact matched

/-- Read the actual selected higher track at the corresponding original side factor.

The returned dependent track and root are the original selection's cached
ones, transported only across the proved factor equality. The numerical
comparison composes the retained selection link with its exact channel readback.
-/
def selectedHigher {source opposite : CoefficientPolynomial} {channel : CoherentNamed}
    (input : PositiveSideInput source opposite) (residual : Residual source channel)
    (selection : Polynomial.Approximation.Gaussian.Localization.Preparation.Selection
      (prepareSideResidual input residual))
    (degree : 2 ≤ (input.contexts.get (contextIndex input residual selection)).focus.part.polynomial.natDegree) :
    TrackMatch (input.contexts.get (contextIndex input residual selection)).focus.part.polynomial channel := by
  let preparation := prepareSideResidual input residual
  let occurrence := selection.occurrence
  let factor := preparation.factors.factors.get occurrence.factorIndex
  let roots := preparation.roots.get occurrence.factorIndex
  have factorEq := context_polynomial input residual selection
  have selectedDegree : 2 ≤ selection.factorPolynomial.natDegree := by
    rewrite [← factorEq]
    exact degree
  let selected := higherRoot factor roots occurrence.rootIndex selectedDegree
  have channelEq : selection.channel = roots.channel occurrence.rootIndex :=
    preparation.roots.channel_projections occurrence
  have compared : NamedEquivalent channel.name (roots.channel occurrence.rootIndex).name := by
    rewrite [← channelEq]
    exact selectedEquivalent input residual selection
  let linked : TrackMatch selection.factorPolynomial channel :=
    ⟨selected.track, selected.root, compared.trans selected.equivalent⟩
  exact transportTrack factorEq linked

end Purelib.RootIsolation.Multiplicity.CCL.Polynomial.FactorCorrespondence

end
