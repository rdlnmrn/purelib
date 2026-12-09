module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Observation
public import Purelib.Curves.Superelliptic.Charts.Infinity.CollarExterior.Radial
public import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam
import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam.Exterior
import Purelib.Geometry.Rational.Box.Refinement

/-!
# The retained paid orbit observation's connector to its original rim

The observation retains its saved clock, tail and cap-ray selection. The
original anchored contact supplies the same radius and its actual collar,
and the whole orbit box pays containment of the observed point.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial
namespace OrbitFrameAnchor.PaidObservation

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence (Anchored ComponentAnchorOrdinary)

variable {sheets : Nat} {curve : Curve sheets} {sheet : Fin sheets}
  {sampler : GeometricApproximation} {paidIndex : Nat}
  {tail : {value : GeometricApproximation // value = sampler.tail paidIndex}}
  {orbitBox bankBox : Box} {anchorRe : Rational}

/-- View the saved cap-ray selection at its same radius in the original boundary. -/
@[expose] public def collarSelection (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchorRe)
    (boundary : Infinity.Boundary curve sheet) (same : boundary.radius = anchorRe) :
    Box.Square.ExteriorSelection boundary.radius observation.1.val :=
  Eq.mpr (congrArg (fun radius => Box.Square.ExteriorSelection radius observation.1.val) same) observation.2.1

/-- The radius transport preserves the original side, radial factor and ordered side clock. -/
public theorem collarSelection_indices (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchorRe)
    (boundary : Infinity.Boundary curve sheet) (same : boundary.radius = anchorRe) :
    let selected := collarSelection observation boundary same
    selected.1 = observation.2.1.1 ∧ selected.2.val = observation.2.1.2.val := by
  subst anchorRe
  exact ⟨rfl, rfl⟩

variable {input : CoprimeCurve sheets} {components : Components input.toCurve}
  {anchored : {value : Anchored input sheet // value.val.loop = components.loop}} {contactStart : Nat}

/-- The same saved paid observation is inside the rim of its original prepared component contact. -/
public theorem outer_inside
    (contact : ComponentAnchorOrdinary components anchored contactStart)
    (outerRadius : contact.2.1.geometry.outerRadius = (contact.1.val.radius + contact.1.val.bank.radius) / 2)
    (observation : PaidObservation sampler paidIndex tail
      (Deck.Orbit.box components.loop.phase.phase.selected sheet) bankBox anchored.val.val.point.re) :
    contact.2.1.outerBoundary.box.Contains observation.1.val := by
  have strict := ComponentAnchorOrdinary.orbitBox_strictInterior_outer input sheet components contact outerRadius
  have inside := (observation.2.2.property 0).1.contains
  have refines := Box.Refinement.StrictInterior.refines strict
  exact refines.contains
    (Eq.mpr (congrArg (fun point => (Deck.Orbit.box components.loop.phase.phase.selected sheet).Contains point)
      observation.1.property.1) inside)

/-- Prepare the original collar's two affine outputs at the selected rim connector's supplied clock. -/
public def prepareRimRadial
    (contact : ComponentAnchorOrdinary components anchored contactStart)
    (outerRadius : contact.2.1.geometry.outerRadius = (contact.1.val.radius + contact.1.val.bank.radius) / 2)
    (observation : PaidObservation sampler paidIndex tail
      (Deck.Orbit.box components.loop.phase.phase.selected sheet) bankBox anchored.val.val.point.re)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    let selected := collarSelection observation contact.1.val contact.1.property.2.1
    contact.2.1.ExteriorRadialPreparation selected (outer_inside contact outerRadius observation) time unit := by
  let selected := collarSelection observation contact.1.val contact.1.property.2.1
  exact contact.2.1.prepareExteriorRadial selected (outer_inside contact outerRadius observation) time unit

/-- The selected connector starts at the original sampler's saved paid stage. -/
public theorem rimRadial_start
    (contact : ComponentAnchorOrdinary components anchored contactStart)
    (observation : PaidObservation sampler paidIndex tail
      (Deck.Orbit.box components.loop.phase.phase.selected sheet) bankBox anchored.val.val.point.re) :
    let selected := collarSelection observation contact.1.val contact.1.property.2.1
    contact.2.1.exteriorRadialInput selected 0 = GeometricApproximation.exact (tail.val.sample 0) ∧
      contact.2.1.exteriorRadialInput selected 0 = GeometricApproximation.exact (sampler.sample paidIndex) := by
  let selected := collarSelection observation contact.1.val contact.1.property.2.1
  have start := contact.2.1.exteriorRadialInput_start selected
  exact ⟨start.trans (congrArg GeometricApproximation.exact observation.1.property.1),
    start.trans (congrArg GeometricApproximation.exact observation.1.property.2)⟩

end OrbitFrameAnchor.PaidObservation
end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
