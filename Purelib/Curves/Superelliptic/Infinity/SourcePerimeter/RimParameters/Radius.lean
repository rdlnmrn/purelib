module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named.Domain

/-! # Both original clock observations in the native paid reciprocal square -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentSampling (PaidVertices)
open ComponentPoint (ChartParameter)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

set_option cleanup.letToHave false in
/-- Both original child endpoint programs stay in the same paid reciprocal square at every stage. -/
public theorem childRimParameters_commonBox (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (child : Fin intervals.length) :
    let result := childRimParameters payments seed source bounded intervals intervalsRead child
    ∀ stage : Nat, saved.radius.payment.box.Contains (result.2.1.val.sample stage) ∧
      saved.radius.payment.box.Contains (result.2.2.val.sample stage) := by
  intro result stage
  let actual := atIncoming payments payments.incoming seed source
  let original := actual.values
  let additional := PaidVertices.depth saved.radius payments.branch original - spatialDepth
  let depthRead := atIncoming_spatialDepth payments seed source bounded
  let first := PaidVertices.leftEndpoint saved.radius payments.branch original intervals intervalsRead
    additional depthRead child
  let last := PaidVertices.rightEndpoint saved.radius payments.branch original intervals intervalsRead
    additional depthRead child
  have read := childRimParameters_programs payments seed source bounded intervals intervalsRead child
  let inside (program : GeometricApproximation) := saved.radius.payment.box.Contains (program.sample stage)
  exact ⟨(congrArg inside read.1).mpr (first.boundaryParameter_commonBox stage),
    (congrArg inside read.2).mpr (last.boundaryParameter_commonBox stage)⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
