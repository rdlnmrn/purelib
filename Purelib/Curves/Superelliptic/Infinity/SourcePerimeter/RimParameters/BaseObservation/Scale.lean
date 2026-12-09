module

import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.BaseObservation
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Rat.Geometric.QuarterRadius

/-! # Common inverse-power observation scales of original paid child programs -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_scale_mono)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentSampling (PaidVertices)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

set_option cleanup.letToHave false in
/-- Read one upper scale for the original cached native endpoints of the paid child.

Both rates come from the actual incoming paid word and its original
child indices. The maximum supplies a common observation request
without rebuilding either endpoint program.
-/
@[expose] public def childRimEndpointErrorScale
    (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (child : Fin intervals.length) : Rational :=
  let actual := atIncoming payments payments.incoming seed source
  let word := actual.values
  let additional := PaidVertices.depth saved.radius payments.branch word - spatialDepth
  let depthRead := atIncoming_spatialDepth payments seed source bounded
  let first := PaidVertices.leftEndpoint saved.radius payments.branch word intervals intervalsRead
    additional depthRead child
  let last := PaidVertices.rightEndpoint saved.radius payments.branch word intervals intervalsRead
    additional depthRead child
  max (2 * (first.boundaryBaseErrorScale + 1)) (2 * (last.boundaryBaseErrorScale + 1))

set_option cleanup.letToHave false in
/-- The same saved child programs obey their common scale at every original observation. -/
public theorem childRimParameters_base_error_le
    (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (child : Fin intervals.length) (stage : Nat) :
    let result := childRimParameters payments seed source bounded intervals intervalsRead child
    let lower := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
    let edge := intervals.get child
    let base := (saved.occurrences.get source).point
    let first := result.2.1.val.sample stage
    let last := result.2.2.val.sample stage
    let error := quarterRadius (childRimEndpointErrorScale
      payments seed source bounded intervals intervalsRead child) stage
    0 < lower ∧ lower ≤ normSq first ∧ lower ≤ normSq last ∧
      normSq ((first ^ curve.infinityBasePower)⁻¹ - base edge.left.parameter) ≤ error ∧
      normSq ((last ^ curve.infinityBasePower)⁻¹ - base edge.right.parameter) ≤ error := by
  intro result lower edge base first last error
  have paid := childRimParameters_base_errors payments seed source bounded intervals intervalsRead child stage
  exact ⟨paid.1, paid.2.1, paid.2.2.1,
    paid.2.2.2.1.trans (quarterRadius_scale_mono (Basic.le_max_left _ _) stage),
    paid.2.2.2.2.trans (quarterRadius_scale_mono (Basic.le_max_right _ _) stage)⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
