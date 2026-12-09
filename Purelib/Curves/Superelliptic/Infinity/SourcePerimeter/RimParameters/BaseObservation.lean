module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius

/-! # Base observations of the actual paid child endpoint programs -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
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
/-- The actual child programs obey their original inverse-power estimates at both exact directed clocks.

Each endpoint keeps its own error scale and original signed point. The
positive lower quadrance belongs to the same held frame and is shared by
both programs at every requested observation stage.
-/
public theorem childRimParameters_base_errors (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (child : Fin intervals.length) (stage : Nat) :
    let actual := atIncoming payments payments.incoming seed source
    let word := actual.values
    let additional := PaidVertices.depth saved.radius payments.branch word - spatialDepth
    let depthRead := atIncoming_spatialDepth payments seed source bounded
    let first := PaidVertices.leftEndpoint saved.radius payments.branch word intervals intervalsRead
      additional depthRead child
    let last := PaidVertices.rightEndpoint saved.radius payments.branch word intervals intervalsRead
      additional depthRead child
    let result := childRimParameters payments seed source bounded intervals intervalsRead child
    let lower := min 1 (saved.framed.bank.ambient.normSqBound⁻¹ / 4)
    let edge := intervals.get child
    let base := (saved.occurrences.get source).point
    let readFirst := result.2.1.val.sample stage
    let readLast := result.2.2.val.sample stage
    0 < lower ∧ lower ≤ normSq readFirst ∧ lower ≤ normSq readLast ∧
      normSq ((readFirst ^ curve.infinityBasePower)⁻¹ - base edge.left.parameter) ≤
        quarterRadius (2 * (first.boundaryBaseErrorScale + 1)) stage ∧
      normSq ((readLast ^ curve.infinityBasePower)⁻¹ - base edge.right.parameter) ≤
        quarterRadius (2 * (last.boundaryBaseErrorScale + 1)) stage := by
  intro actual word additional depthRead first last result lower edge base readFirst readLast
  have programs := childRimParameters_programs payments seed source bounded intervals intervalsRead child
  have firstRead : readFirst = first.boundaryParameter.sample stage :=
    congrArg (fun program : GeometricApproximation => program.sample stage) programs.1
  have lastRead : readLast = last.boundaryParameter.sample stage :=
    congrArg (fun program : GeometricApproximation => program.sample stage) programs.2
  have firstBase : first.point.val = base edge.left.parameter := first.point.property.1
  have lastBase : last.point.val = base edge.right.parameter := last.point.property.1
  have firstPaid := first.boundaryParameter_base_error stage
  have lastPaid := last.boundaryParameter_base_error stage
  let error (input point : Canonical) := normSq ((input ^ curve.infinityBasePower)⁻¹ - point)
  exact ⟨firstPaid.1, (congrArg normSq firstRead).trans_ge firstPaid.2.1,
    (congrArg normSq lastRead).trans_ge lastPaid.2.1,
    (congrArg₂ error firstRead firstBase.symm).trans_le firstPaid.2.2,
    (congrArg₂ error lastRead lastBase.symm).trans_le lastPaid.2.2⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
