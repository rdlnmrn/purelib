module

public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Preparation
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.Observation
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Interior
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# The paid comparison and observed sample of the original orbit tail

The selected sampler pays its certified midpoint box at the original
sample floor. Its retained left index supplies the same tail, first
sample, exterior side and executable agreement.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

/-- The same paid box comparison, sampler tail and first observed sample of that tail. -/
@[expose] public def OrbitFrameAnchor.PaidSample {source : Fin saved.sources.positions.length}
    (target : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last)
    (sampler : GeometricApproximation) (selected : target.Selection sampler)
    (floorIndex bankStart : Nat) (orbitBox bankBox : Box)
    (middle : {value : Box // saved.payment.box.StrictInterior value ∧ value.StrictInterior orbitBox})
    (anchorRe : Rational) : Type _ :=
  (boxTail : OrbitFrameAnchor.SelectedBoxTail target sampler selected middle.val floorIndex bankStart) ×
  OrbitFrameAnchor.PaidObservation sampler boxTail.1.val.leftIndex boxTail.2 orbitBox bankBox anchorRe

set_option cleanup.letToHave false in
/-- Pay the retained midpoint box and observe its first sample at the original left index.

The paid comparison dominates the supplied sample floor. The tail and
its observation consume that comparison once, at the same original bounds.
-/
public def prepareOrbitFramePaidSample {source : Fin saved.sources.positions.length}
    (target : ComponentPoint.CacheHeader saved saved.payment source requested Subdivision.Endpoint.last)
    (sampler : GeometricApproximation) (selected : target.Selection sampler)
    (floorIndex bankStart : Nat) (orbitBox bankBox : Box)
    (middle : {value : Box // saved.payment.box.StrictInterior value ∧ value.StrictInterior orbitBox})
    (anchorRe floor : Rational) (positive : 0 < anchorRe)
    (bankInside : ∀ point, orbitBox.StrictContains point → bankBox.Contains point)
    (floorBound : ∀ stage, floorIndex ≤ stage → floor ≤ normSq (sampler.sample stage))
    (anchorSmall : 2 * anchorRe ^ 2 < floor) :
    OrbitFrameAnchor.PaidSample target sampler selected floorIndex bankStart orbitBox bankBox middle anchorRe := by
  refine (fun
    (boxTail : OrbitFrameAnchor.SelectedBoxTail target sampler selected middle.val floorIndex bankStart) => ?_)
    (prepareOrbitFrameBoxTail target sampler selected middle.val middle.property.1 floorIndex bankStart)
  let paidIndex : Nat := boxTail.1.val.leftIndex
  have paidFloor (stage : Nat) (later : paidIndex ≤ stage) : floor ≤ normSq (sampler.sample stage) :=
    floorBound stage (boxTail.1.val.left_ge.trans later)
  let sample := prepareOrbitFramePaidObservation sampler paidIndex boxTail.2 saved.payment.box orbitBox bankBox
    middle anchorRe floor positive boxTail.1.property bankInside paidFloor anchorSmall
  exact ⟨boxTail, sample⟩

end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
