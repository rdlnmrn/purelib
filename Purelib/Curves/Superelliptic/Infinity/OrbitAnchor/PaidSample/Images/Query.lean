module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.PaidSample.Path
public import Purelib.Curves.Superelliptic.Charts.Infinity.Map.SourceInput
import Purelib.Data.Gaussian.Norm.Basic

/-!
# Affine source queries of the original paid path

The retained sample-floor comparison and collar geometry pay each
query clock in the original inverse bank.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial
namespace OrbitFrameAnchor.PaidSample

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence (Anchored ComponentAnchorOrdinary)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

/-- Prepare a source query from the original stagewise bounds on its complete input. -/
private def sourceOfPaidBounds {sheets : Nat} (curve : Curve sheets) (sheet : Fin sheets)
    (point : GeometricApproximation) (lower : Rational)
    (bounds : ∀ stage, (curve.infinityInverseCoordinates sheet).box.Contains (point.sample stage) ∧
      0 < lower ∧ lower ≤ normSq (point.sample stage)) :
    SourceInput curve sheet point (fun stage => (bounds stage).1) :=
  SourceInput.ofBounds curve sheet point (fun stage => (bounds stage).1)
    lower (bounds 0).2.1 (fun stage => (bounds stage).2.2)

variable {sheets : Nat} {input : CoprimeCurve sheets} {prepared : RootProducts input.toCurve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector input.toCurve.differentialDimension}
  {rows : input.toCurve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods input.toCurve} {higher : 1 < input.toCurve.polynomial.natDegree}
  {movementStart requested : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {source : Fin saved.sources.positions.length}
  {target : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last}
  {sampler : GeometricApproximation} {selection : target.Selection sampler}
  {programStart rootStart bankStart floorIndex : Nat} {bankBox : Box}
  {sheet : Fin sheets}
  {anchored : {value : Anchored input sheet // value.val.loop = prepared.components.loop}}
  {contactStart : Nat}
  {middle : {value : Box // saved.payment.box.StrictInterior value ∧
    value.StrictInterior (Deck.Orbit.box prepared.components.loop.phase.phase.selected sheet)}}

set_option cleanup.letToHave false in
/-- Prepare one actual query of both affine outputs in the original bank at the supplied route clock.

The paid path supplies all the original chart containments and the
uniform positive floor for its own input. The query consumes the
supplied retained contact and does not select a strip or another bank.
-/
public def prepareRimInput
    (contact : ComponentAnchorOrdinary prepared.components anchored contactStart)
  (sample : PaidSample target sampler selection floorIndex bankStart
    (Deck.Orbit.box prepared.components.loop.phase.phase.selected sheet) bankBox middle anchored.val.val.point.re)
    (outerRadius : contact.2.1.geometry.outerRadius = (contact.1.val.radius + contact.1.val.bank.radius) / 2)
    (floor : ComponentPoint.CacheHeader.Selection.PaidSampleFloor target sampler selection programStart rootStart)
    (firstPaid : floor.val.leftIndex ≤ floorIndex)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    let incoming := PaidObservation.toRimInput contact sample.2 time
    let bounds := toRimInput_bounds sheet contact outerRadius floor firstPaid middle sample unit
    SourceInput input.toCurve sheet incoming (fun stage => (bounds stage).1) := by
  let incoming : GeometricApproximation := PaidObservation.toRimInput contact sample.2 time
  let lower : Rational := min (target.parameterFloor / 4) (contact.2.1.geometry.neck ^ 2)
  refine sourceOfPaidBounds input.toCurve sheet incoming lower ?_
  exact toRimInput_bounds sheet contact outerRadius floor firstPaid middle sample unit

end OrbitFrameAnchor.PaidSample
end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
