module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.PaidSample.Path
import Purelib.Curves.Superelliptic.Infinity.Parameters.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.RootIsolation.Power.Localization

/-!
# Original input at the start of the paid path

The first clock reads the entire retained tail. The selected reference
parameter stays in the same inverse bank at every stage.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial
namespace OrbitFrameAnchor.PaidSample

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence (Anchored ComponentAnchorOrdinary)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Localization (ownerIndex)

/-- Read the entire rim path at the first clock of the supplied paid sample. -/
@[expose] public def rimStart {sheets : Nat} {input : CoprimeCurve sheets}
  {prepared : RootProducts input.toCurve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector input.toCurve.differentialDimension}
  {rows : input.toCurve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods input.toCurve} {higher : 1 < input.toCurve.polynomial.natDegree}
  {movementStart requested : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {source : Fin saved.sources.positions.length}
  {target : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last}
  {sampler : GeometricApproximation} {selection : target.Selection sampler}
  {bankStart floorIndex : Nat} {bankBox : Box}
  {sheet : Fin sheets}
  {anchored : {value : Anchored input sheet // value.val.loop = prepared.components.loop}}
  {contactStart : Nat}
  {middle : {value : Box // saved.payment.box.StrictInterior value ∧
    value.StrictInterior (Deck.Orbit.box prepared.components.loop.phase.phase.selected sheet)}}
  (contact : ComponentAnchorOrdinary prepared.components anchored contactStart)
  (sample : PaidSample target sampler selection floorIndex bankStart
    (Deck.Orbit.box prepared.components.loop.phase.phase.selected sheet) bankBox middle anchored.val.val.point.re) :
    GeometricApproximation :=
  PaidObservation.toRimInput contact sample.2 0

/-- The same selected parameter root lies in the original inverse bank at every stage.

The actual endpoint bank pays the common parameter box. The retained
midpoint and orbit boxes transport that same root's samples to the
original inverse-coordinate source.
-/
public theorem reference_inside {sheets : Nat} {input : CoprimeCurve sheets} {prepared : RootProducts input.toCurve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector input.toCurve.differentialDimension}
  {rows : input.toCurve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods input.toCurve} {higher : 1 < input.toCurve.polynomial.natDegree}
  {movementStart requested : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {source : Fin saved.sources.positions.length}
  {target : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last}
  {sampler : GeometricApproximation} {selection : target.Selection sampler}
  {sheet : Fin sheets}
  {middle : {value : Box // saved.payment.box.StrictInterior value ∧
    value.StrictInterior (Deck.Orbit.box prepared.components.loop.phase.phase.selected sheet)}}
    (stage : Nat) :
    let roots := selection.roots.val
    let reference := roots.parameter (ownerIndex selection.selected)
    (input.toCurve.infinityInverseCoordinates sheet).box.Contains (reference.sample stage) := by
  have inCommon := selection.roots.val.sample_box (ownerIndex selection.selected) stage
  have inMiddle := (Box.Refinement.StrictInterior.refines middle.property.1).contains inCommon
  have inOrbit := (Box.Refinement.StrictInterior.refines middle.property.2).contains inMiddle
  exact Deck.Orbit.input_inside prepared.components.loop.phase.phase.selected sheet inOrbit

end OrbitFrameAnchor.PaidSample
end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
