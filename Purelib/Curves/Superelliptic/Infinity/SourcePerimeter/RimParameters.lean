module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.PaidDepth
public import Purelib.Curves.Superelliptic.Infinity.Orbit
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Differentials.Polynomial
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Native parameter programs at both clocks of a paid spatial child -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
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

/-- The actual endpoints of one retained interval and their programs in the same infinity chart. -/
@[expose] public def ChildRimParameters (retained : ReciprocalPreparation charts rows start)
    (component : Fin products.components.components.length) : Type :=
  Subdivision.ParameterEdge × ChartParameter retained component × ChartParameter retained component

/-- A scalar chart transport preserves both complete native parameter programs. -/
public theorem ChildRimParameters.programs_after_cast_eq
    {before after : Fin products.components.components.length} (same : before = after)
    (programs : ChildRimParameters retained before) :
    let moved := Eq.ndrec (motive := ChildRimParameters retained) programs same
    moved.2.1.val = programs.2.1.val ∧ moved.2.2.val = programs.2.2.val := by
  cases same
  exact ⟨rfl, rfl⟩

/-- Read the original parameter programs at the two clocks of the retained signed spatial child.

The original incoming action selects one stored signed coarse payment.
Its saved source and dyadic target word supply both endpoint programs.
The proof identifies their chart with the actual input seed's paid component.
-/
public def childRimParameters (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (child : Fin intervals.length) : ChildRimParameters retained (anchorPosition payments seed).1 := by
  let actual := atIncoming payments payments.incoming seed source
  let original := actual.values
  let additional := PaidVertices.depth saved.radius payments.branch original - spatialDepth
  let depthRead := atIncoming_spatialDepth payments seed source bounded
  let first := PaidVertices.leftEndpoint saved.radius payments.branch original intervals intervalsRead
    additional depthRead child
  let last := PaidVertices.rightEndpoint saved.radius payments.branch original intervals intervalsRead
    additional depthRead child
  have retainedChart := source_component payments seed source
  have firstChart := (PaidVertices.point_component saved.radius payments.branch original first).trans retainedChart
  have lastChart := (PaidVertices.point_component saved.radius payments.branch original last).trans retainedChart
  exact ⟨intervals.get child, (first.boundaryParameterIn firstChart).val, (last.boundaryParameterIn lastChart).val⟩

/-- Both chart-domain programs read the exact original points at the held child's two clocks. -/
public theorem childRimParameters_programs (payments : SourcePayments saved initial requested)
    (seed : Fin sheets) (source : Fin saved.sources.positions.length) {spatialDepth : Nat}
    (bounded : spatialDepth ≤ initial)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
    (child : Fin intervals.length) :
    let actual := atIncoming payments payments.incoming seed source
    let original := actual.values
    let additional := PaidVertices.depth saved.radius payments.branch original - spatialDepth
    let depthRead := atIncoming_spatialDepth payments seed source bounded
    let first := PaidVertices.leftEndpoint saved.radius payments.branch original intervals intervalsRead
      additional depthRead child
    let last := PaidVertices.rightEndpoint saved.radius payments.branch original intervals intervalsRead
      additional depthRead child
    let result := childRimParameters payments seed source bounded intervals intervalsRead child
    result.2.1.val = first.boundaryParameter ∧ result.2.2.val = last.boundaryParameter := by
  unfold childRimParameters
  exact ⟨(ComponentPoint.boundaryParameterIn _ _).property, (ComponentPoint.boundaryParameterIn _ _).property⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
