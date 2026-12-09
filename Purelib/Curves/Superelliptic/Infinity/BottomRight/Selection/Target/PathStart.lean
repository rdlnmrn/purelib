module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.TargetPathStart.Parameter
import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Target.Affine
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive

/-!
# The signed bottom-right point at the start of the paid rim path

The selected root's actual original source supplies the comparison to
the whole start input. Both affine names retain the saved signed point
and the supplied path cache at clock zero.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Process.Apart.Possible (PossibleApart)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence (Anchored ComponentAnchorOrdinary)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Localization (ownerIndex)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates (Progressive)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace SourcePayments.Radial.BottomRightSelection

open OrbitFrameAnchor.PaidSample (rimStart)

variable {sheets : Nat} {input : CoprimeCurve sheets} {prepared : RootProducts input.toCurve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector input.toCurve.differentialDimension}
  {rows : input.toCurve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods input.toCurve} {higher : 1 < input.toCurve.polynomial.natDegree}
  {movementStart : Nat} {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {initial requested : Nat} {payments : SourcePayments saved initial requested}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {cache : Prepared.SourceOutputs.ToEnd lower} {index : Fin input.toCurve.rootDegree.value}
  {normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index} {samplerStart bankStart : Nat}
  {bankBox : Box}

/-- Compare the signed names with the start query through one original reference cache.

The reference cache uses the retained point, its stagewise containment and
its apartness. It supplies the same two signed comparisons and the original
start-input comparison.
-/
private def compareStartImages {curve : Curve sheets} {sheet : Fin sheets}
    {reference startPoint : GeometricApproximation}
    (referenceInside : ∀ stage, (curve.infinityInverseCoordinates sheet).box.Contains (reference.sample stage))
    {startInside : ∀ stage, (curve.infinityInverseCoordinates sheet).box.Contains (startPoint.sample stage)}
    (apart : PossibleApart (CoherentNamed.ofApproximation reference.toApproximation).name.process)
    (startCache : SourceInput curve sheet startPoint startInside)
    {baseName valueName : Named}
    (signed : (referenceCache : SourceInput curve sheet reference referenceInside) →
      NamedEquivalent baseName referenceCache.images.1.name ×
        NamedEquivalent valueName referenceCache.images.2.name)
    (parameters : Equivalent startPoint.toApproximation reference.toApproximation) :
    NamedEquivalent baseName startCache.images.1.name × NamedEquivalent valueName startCache.images.2.name :=
  let bank := curve.infinityInverseCoordinates sheet
  let referenceCache : SourceInput curve sheet reference referenceInside :=
    ⟨Progressive.ofInput bank reference referenceInside, apart⟩
  let signedImages := signed referenceCache
  let initialImages := SourceInput.respects referenceCache startCache parameters.symm
  ⟨signedImages.1.trans initialImages.1, signedImages.2.trans initialImages.2⟩

/-- The selected bottom-right reference program stays in its original inverse-coordinate bank. -/
private theorem targetReferenceInside
    (component : Fin prepared.components.components.length)
    (selection : BottomRightSelection payments (ComponentCoordinates.baseOwner prepared component)
      lower cache index normalization samplerStart bankStart)
    (middle : {value : Box // saved.payment.box.StrictInterior value ∧
      value.StrictInterior (Deck.Orbit.box prepared.components.loop.phase.phase.selected
        (ComponentCoordinates.baseOwner prepared component))}) (stage : Nat) :
    (input.toCurve.infinityInverseCoordinates (ComponentCoordinates.baseOwner prepared component)).box.Contains
      (selection.targetReference.sample stage) :=
  OrbitFrameAnchor.PaidSample.reference_inside
    (input := input) (prepared := prepared) (saved := saved)
    (sheet := ComponentCoordinates.baseOwner prepared component)
    (selection := anchorSelectionWitness payments (ComponentCoordinates.baseOwner prepared component)
      lower cache index normalization samplerStart bankStart selection)
    (middle := middle) stage

set_option cleanup.letToHave false in
/-- Both signed bottom-right affine names agree with the saved paid path query at its first clock.

The actual selected reference is queried in the same original bank, using
its already retained root program and apartness. The signed comparison
uses that reference, and the paid tail comparison identifies it with the
entire start input.
-/
public def toRimInput_start_images
    (component : Fin prepared.components.components.length)
    (selection : BottomRightSelection payments (ComponentCoordinates.baseOwner prepared component)
      lower cache index normalization samplerStart bankStart)
    {anchored : {value : Anchored input (ComponentCoordinates.baseOwner prepared component) //
      value.val.loop = prepared.components.loop}} {contactStart : Nat}
    (contact : ComponentAnchorOrdinary prepared.components anchored contactStart)
    (middle : {value : Box // saved.payment.box.StrictInterior value ∧
      value.StrictInterior (Deck.Orbit.box prepared.components.loop.phase.phase.selected
        (ComponentCoordinates.baseOwner prepared component))})
    (sample : RimStartSample (bankBox := bankBox) component selection (anchored := anchored) middle)
    {inside : ∀ stage, (input.toCurve.infinityInverseCoordinates
      (ComponentCoordinates.baseOwner prepared component)).box.Contains
        ((rimStart (input := input) (prepared := prepared) (saved := saved)
          (sheet := ComponentCoordinates.baseOwner prepared component) (middle := middle) contact sample).sample stage)}
    (startCache : SourceInput input.toCurve (ComponentCoordinates.baseOwner prepared component)
      (rimStart (input := input) (prepared := prepared) (saved := saved)
      (sheet := ComponentCoordinates.baseOwner prepared component) (middle := middle) contact sample) inside) :
    let entry := (selection.targetPayment component).values.endpoints.val.2
    NamedEquivalent entry.image.1.name startCache.images.1.name ×
      NamedEquivalent entry.image.2.name startCache.images.2.name := by
  let sheet := ComponentCoordinates.baseOwner prepared component
  let witness := anchorSelectionWitness payments sheet lower cache index normalization samplerStart bankStart selection
  let selected := ownerIndex witness.selected
  let reference := selection.targetReference
  let entry := (selection.targetPayment component).values.endpoints.val.2
  let startPoint := rimStart (input := input) (prepared := prepared) (saved := saved)
    (sheet := ComponentCoordinates.baseOwner prepared component) (middle := middle) contact sample
  let parameters := pathStartParameter (input := input) component selection contact middle sample
  exact compareStartImages (curve := input.toCurve) (sheet := sheet)
    (reference := reference) (startPoint := startPoint)
    (targetReferenceInside component selection middle) (startInside := inside)
    (witness.roots.val.apart selected) startCache
    (baseName := entry.image.1.name) (valueName := entry.image.2.name)
    (selection.target_images_equivalent component) parameters

end SourcePayments.Radial.BottomRightSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
