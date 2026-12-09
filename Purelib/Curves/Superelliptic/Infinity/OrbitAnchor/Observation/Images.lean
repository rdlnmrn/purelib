module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Observation.Path
public import Purelib.Curves.Superelliptic.Charts.Infinity.Map.SourceInput
import Purelib.Curves.Superelliptic.Charts.Infinity.Boundary.Collar.SourceInput
import Purelib.Approximation.Gaussian.Equivalence

/-! # Both original image names at the paid path's exact collar endpoints -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial
namespace OrbitFrameAnchor.PaidObservation

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent NamedEquivalent)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence (Anchored ComponentAnchorOrdinary)
open Purelib.Geometry.Rational

variable {sampler : GeometricApproximation} {paidIndex : Nat}
  {tail : {value : GeometricApproximation // value = sampler.tail paidIndex}}
  {sheets : Nat} {input : CoprimeCurve sheets} {sheet : Fin sheets}
  {components : Components input.toCurve} {bankBox : Box}
  {anchored : {value : Anchored input sheet // value.val.loop = components.loop}} {contactStart : Nat}

/-- Equal whole geometric input values give the comparison on their own retained streams. -/
private def sameInput {first second : GeometricApproximation} (same : first = second) :
    Equivalent first.toApproximation second.toApproximation := by
  cases same
  exact Equivalent.refl _

/-- Compare both actual path readings with the same retained collar connector at the exact join. -/
public def toRimInput_join_images (contact : ComponentAnchorOrdinary components anchored contactStart)
    (outerRadius : contact.2.1.geometry.outerRadius = (contact.1.val.radius + contact.1.val.bank.radius) / 2)
    (observation : PaidObservation sampler paidIndex tail
      (Deck.Orbit.box components.loop.phase.phase.selected sheet) bankBox anchored.val.val.point.re)
    {inside : ∀ stage, (input.toCurve.infinityInverseCoordinates sheet).box.Contains
      ((toRimInput contact observation (1 / 2)).sample stage)}
    (pathCache : SourceInput input.toCurve sheet (toRimInput contact observation (1 / 2)) inside)
    (collarCache : let selected := collarSelection observation contact.1.val contact.1.property.2.1
      contact.2.1.ExteriorRadialPreparation selected (outer_inside contact outerRadius observation) 0
        (by constructor <;> decide)) :
    NamedEquivalent pathCache.images.1.name collarCache.base.name ×
      NamedEquivalent pathCache.images.2.name collarCache.value.name := by
  simpa only [collarCache.sourceInput_images] using
    SourceInput.respects pathCache collarCache.sourceInput (sameInput (toRimInput_join contact observation))

/-- Compare both actual path readings with the supplied original outer-edge cache at its selected clock. -/
public def toRimInput_finish_images (contact : ComponentAnchorOrdinary components anchored contactStart)
    (observation : PaidObservation sampler paidIndex tail
      (Deck.Orbit.box components.loop.phase.phase.selected sheet) bankBox anchored.val.val.point.re)
    {inside : ∀ stage, (input.toCurve.infinityInverseCoordinates sheet).box.Contains
      ((toRimInput contact observation 1).sample stage)}
    (pathCache : SourceInput input.toCurve sheet (toRimInput contact observation 1) inside)
    (edgeCache : let selected := collarSelection observation contact.1.val contact.1.property.2.1
      contact.2.1.OuterEdgePreparation selected.1 selected.2.val.2
        ⟨selected.2.property.2.2.1, selected.2.property.2.2.2.1⟩) :
    NamedEquivalent pathCache.images.1.name edgeCache.base.name ×
      NamedEquivalent pathCache.images.2.name edgeCache.value.name := by
  simpa only [edgeCache.sourceInput_images] using
    SourceInput.respects pathCache edgeCache.sourceInput (sameInput (toRimInput_finish contact observation))

end OrbitFrameAnchor.PaidObservation
end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
