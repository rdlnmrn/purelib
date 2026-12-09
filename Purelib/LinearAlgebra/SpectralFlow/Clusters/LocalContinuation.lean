module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre.Readback
public import Purelib.RootIsolation.Multiplicity.Site.Winding
import Purelib.Polynomial.Clearance.Box.Dominance.Sum
import Purelib.Polynomial.Clearance.Box.Boundary.Operations
import Purelib.Polynomial.Winding.Box.Product
import Purelib.Polynomial.Dense.Gaussian.Extensionality

/-! Transport a protected original factor site to a nearby characteristic slice. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.RootIsolation
open Clearance.Box.Boundary.Basic (BoundaryClearance)

/-- Transport a source boundary clearance to a nearby characteristic specialization.

The strict inequality pays for the coefficient-derived variation on this exact
spectral box. Both parameter values lie in the displayed parameter box.
-/
def characteristicClearance_of_close {n : Nat} (piece : RawPiece n)
    (parameterBox spectralBox : Box) (proper : spectralBox.Proper) {target source : Canonical}
    (targetInside : parameterBox.Contains target) (sourceInside : parameterBox.Contains source)
    (clearance : BoundaryClearance (atParameter piece.entries source) spectralBox)
    (paid : Gaussian.Norm.Basic.normSq (target - source) * characteristicVariation piece parameterBox spectralBox <
      clearance.bound) : BoundaryClearance (atParameter piece.entries target) spectralBox := by
  let first := atParameter piece.entries target
  let second := atParameter piece.entries source
  have identity : second + (first - second) = first :=
    Gaussian.Extensionality.add_sub_left_eq_of_normalized second first (Basic.DensePolynomial.normalize_normalize _)
  have transported := Clearance.Box.Dominance.Sum.boundaryClearance_add_of_uniformBound
    second (first - second) spectralBox proper clearance
    (Gaussian.Norm.Basic.normSq (target - source) * characteristicVariation piece parameterBox spectralBox) paid (by
      intro z boundary
      rw [Basic.DensePolynomial.eval_sub, ← Gaussian.Norm.Basic.normSq_eq_canonical]
      exact characteristicVariation_bound piece parameterBox spectralBox targetInside sourceInside boundary.1)
  rw [identity] at transported
  exact transported

variable {n : Nat} {piece : RawPiece n} {source : Rational}
variable {opposite : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}

/-- The full original characteristic has clearance on the protected factor-site box.

The focused factor is retained to its complete original multiplicity, while
all other original factors are protected on the same computed box.
-/
def siteCharacteristicClearance
    (site : Multiplicity.Site.Basic.TrackSiteInput (atParameter piece.entries ⟨source, 0⟩) opposite) :
    BoundaryClearance (atParameter piece.entries ⟨source, 0⟩) site.state.box :=
  BoundaryClearance.ofProductIdentity site.representedFactorization
    (Clearance.Box.Boundary.Power.polynomialPower_boundaryClearance
      site.state.clearance site.context.focus.multiplicity) site.otherClearance

/-- The original characteristic winding around a protected site is its retained positive multiplicity. -/
theorem siteCharacteristicWinding
    (site : Multiplicity.Site.Basic.TrackSiteInput (atParameter piece.entries ⟨source, 0⟩) opposite) :
    Winding.Box.Basic.quadrupledBoxWinding (atParameter piece.entries ⟨source, 0⟩) site.state.box =
      4 * (site.context.focus.multiplicity : Int) := by
  have winding := Winding.Box.Product.quadrupledBoxWinding_of_productIdentity site.state.box site.state.proper
    site.representedFactorization
    (Clearance.Box.Boundary.Power.polynomialPower_boundaryClearance
      site.state.clearance site.context.focus.multiplicity) site.otherClearance
  have represented := Winding.Box.Product.quadrupledBoxWinding_mul_of_boundaryClearances
    _ _ site.state.box site.state.proper
    (Clearance.Box.Boundary.Power.polynomialPower_boundaryClearance
      site.state.clearance site.context.focus.multiplicity) site.otherClearance
  exact winding.trans (represented.symm.trans site.representedSourceWinding)

variable {target : Rational} (parameterBox : Box)
variable (sourceInside : parameterBox.Contains (⟨source, 0⟩ : Canonical))
variable (targetInside : parameterBox.Contains (⟨target, 0⟩ : Canonical))
variable (site : Multiplicity.Site.Basic.TrackSiteInput (atParameter piece.entries ⟨source, 0⟩) opposite)
variable {epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)

set_option genInjectivity false in
/-- A finite attempt to inspect a nearby spectrum on an original protected site.

A failed variation payment retains its precise inequality. A paid attempt
retains the computed target clearance, independently isolated target spectrum,
and the original scan attempt, which can itself remain unresolved.
-/
inductive SiteContinuationAttempt where
  /-- The actual coefficient variation did not fit the source clearance. -/
  | unpaid (failure : ¬ Gaussian.Norm.Basic.normSq ((⟨target, 0⟩ : Canonical) - ⟨source, 0⟩) *
      characteristicVariation piece parameterBox site.state.box < (siteCharacteristicClearance site).bound)
  /-- The target slice was isolated and scanned using the transported clearance. -/
  | paid (payment : Gaussian.Norm.Basic.normSq ((⟨target, 0⟩ : Canonical) - ⟨source, 0⟩) *
      characteristicVariation piece parameterBox site.state.box < (siteCharacteristicClearance site).bound)
      (targetClearance : BoundaryClearance (atParameter piece.entries ⟨target, 0⟩) site.state.box)
      (clearanceEq : targetClearance = characteristicClearance_of_close piece parameterBox site.state.box
        site.state.proper targetInside sourceInside (siteCharacteristicClearance site) payment)
      (spectrum : BoxSpectrum piece target) (spectrumEq : spectrum = BoxSpectrum.prepare piece target)
      (attempt : SliceCountAttempt spectrum site.state.box site.state.proper targetClearance positive budget)
      (attemptEq : attempt = prepareSliceCount spectrum site.state.box site.state.proper targetClearance
        positive budget)

/-- Compute a protected-site target attempt with an exact, decidable variation payment. -/
@[expose] def prepareSiteContinuation : SiteContinuationAttempt parameterBox sourceInside targetInside site
    positive budget := by
  if payment : Gaussian.Norm.Basic.normSq ((⟨target, 0⟩ : Canonical) - ⟨source, 0⟩) *
      characteristicVariation piece parameterBox site.state.box < (siteCharacteristicClearance site).bound then
    let clearance := characteristicClearance_of_close piece parameterBox site.state.box site.state.proper
      targetInside sourceInside (siteCharacteristicClearance site) payment
    let spectrum := BoxSpectrum.prepare piece target
    let attempt := prepareSliceCount spectrum site.state.box site.state.proper clearance positive budget
    exact .paid payment clearance rfl spectrum rfl attempt rfl
  else
    exact .unpaid payment

/-- Every resolved target scan has the source site's original positive multiplicity.

The equality follows from independent contour computations and the paid
coefficient variation; the target owners are those of its own spectrum.
-/
theorem siteTargetCount_eq_multiplicity
    (payment : Gaussian.Norm.Basic.normSq ((⟨target, 0⟩ : Canonical) - ⟨source, 0⟩) *
      characteristicVariation piece parameterBox site.state.box < (siteCharacteristicClearance site).bound)
    (spectrum : BoxSpectrum piece target)
    (attempt : SliceCountAttempt spectrum site.state.box site.state.proper
      (characteristicClearance_of_close piece parameterBox site.state.box site.state.proper targetInside sourceInside
        (siteCharacteristicClearance site) payment) positive budget)
    (count : Nat) (resolved : attempt.count = some count) : count = site.context.focus.multiplicity := by
  have targetWinding := SliceCountAttempt.winding spectrum site.state.box site.state.proper
    (characteristicClearance_of_close piece parameterBox site.state.box site.state.proper targetInside sourceInside
      (siteCharacteristicClearance site) payment) positive budget attempt count resolved
  have comparison := characteristicWinding_eq_of_close piece parameterBox site.state.box site.state.proper
    targetInside sourceInside (siteCharacteristicClearance site) payment
  have sourceWinding := siteCharacteristicWinding site
  exact nat_eq_of_four_mul_eq (targetWinding.symm.trans (comparison.trans sourceWinding))

/-- A resolved target contains an original target owner in the protected source box.

The returned fibre is the actual cached target scan, and the owner's late
samples lie strictly inside the same box. No rootwise correspondence is
claimed when several roots occupy the box.
-/
theorem siteTarget_owner
    (payment : Gaussian.Norm.Basic.normSq ((⟨target, 0⟩ : Canonical) - ⟨source, 0⟩) *
      characteristicVariation piece parameterBox site.state.box < (siteCharacteristicClearance site).bound)
    (spectrum : BoxSpectrum piece target)
    (attempt : SliceCountAttempt spectrum site.state.box site.state.proper
      (characteristicClearance_of_close piece parameterBox site.state.box site.state.proper targetInside sourceInside
        (siteCharacteristicClearance site) payment) positive budget)
    (count : Nat) (resolved : attempt.count = some count) :
    let fibre := SliceCountAttempt.fibre site.state.proper
      (characteristicClearance_of_close piece parameterBox site.state.box site.state.proper targetInside sourceInside
        (siteCharacteristicClearance site) payment) positive attempt
    fibre.insideWeight = site.context.focus.multiplicity ∧
      ∃ entry ∈ fibre.inside, ∃ stage, ∀ later, stage ≤ later →
        site.state.box.StrictContains
          ((resultOwnerApproximation spectrum.result spectrum.readbacks entry.1).sample later) := by
  let fibre := SliceCountAttempt.fibre site.state.proper
    (characteristicClearance_of_close piece parameterBox site.state.box site.state.proper targetInside sourceInside
      (siteCharacteristicClearance site) payment) positive attempt
  have weightEq : fibre.insideWeight = count := SliceCountAttempt.count_eq_insideWeight spectrum site.state.box budget
    site.state.proper _ positive attempt count resolved
  have countEq := siteTargetCount_eq_multiplicity parameterBox sourceInside targetInside site positive budget
    payment spectrum attempt count resolved
  have multiplicityEq : fibre.insideWeight = site.context.focus.multiplicity := weightEq.trans countEq
  have weightPositive : 0 < fibre.insideWeight := multiplicityEq ▸ site.context.focus.multiplicityPositive
  refine ⟨multiplicityEq, ?_⟩
  cases entries : fibre.inside with
  | nil =>
    have zero : fibre.insideWeight = 0 := by
      unfold OwnerFibre.insideWeight
      rw [entries]
      rfl
    exact False.elim ((Nat.ne_of_gt weightPositive) zero)
  | cons entry tail =>
    have member : entry ∈ fibre.inside := by rw [entries]; exact List.Mem.head _
    exact ⟨entry, List.Mem.head _, fibre.inside_samples entry member⟩

end Purelib.LinearAlgebra.SpectralFlow.Clusters
