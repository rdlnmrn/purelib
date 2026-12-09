module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.PaidSample.Images.Start
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.RootIsolation.Power.Localization

/-!
# The original start parameter comparison

The first clock reads the retained tail and identifies its original
selected parameter in the same inverse bank.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial
namespace OrbitFrameAnchor.PaidSample

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence (Anchored ComponentAnchorOrdinary)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Localization (ownerIndex)

/-- The clock-zero query compares the complete original paid tail with its supplied reference program. -/
private def startInputEquivalent {sheets : Nat} {input : CoprimeCurve sheets} {sheet : Fin sheets}
    {components : Components input.toCurve}
    {anchored : {value : Anchored input sheet // value.val.loop = components.loop}} {contactStart : Nat}
    (contact : ComponentAnchorOrdinary components anchored contactStart)
    {sampler : GeometricApproximation} {paidIndex : Nat}
    {tail : {value : GeometricApproximation // value = sampler.tail paidIndex}} {orbitBox bankBox : Box}
    (observation : PaidObservation sampler paidIndex tail orbitBox bankBox anchored.val.val.point.re)
    (reference : GeometricApproximation)
    (selected : Equivalent sampler.toApproximation reference.toApproximation) :
    Equivalent (PaidObservation.toRimInput contact observation 0).toApproximation reference.toApproximation :=
  Eq.mpr (congrArg (fun value : GeometricApproximation =>
    Equivalent value.toApproximation reference.toApproximation)
    (PaidObservation.toRimInput_start contact observation))
    (observation.2.2.val.symm.trans selected)

/-- The initial path input agrees with the actual paid root selected in the original endpoint bank.

The original tail agreement and localization comparison are composed only
at the initial clock, whose input is the entire retained tail.
-/
public def toRimInput_start_parameter {sheets : Nat} {input : CoprimeCurve sheets}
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
    let roots := selection.roots.val
    let reference := roots.parameter (ownerIndex selection.selected)
    Equivalent (rimStart contact sample).toApproximation reference.toApproximation := by
  let reference := selection.roots.val.parameter (ownerIndex selection.selected)
  let selected := GeometricApproximation.equivalent_of_named sampler reference selection.equivalent
  exact startInputEquivalent contact sample.2 reference selected

end OrbitFrameAnchor.PaidSample
end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
