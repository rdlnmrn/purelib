module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord

/-! # Exact clock transports of the original boundary parameter -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- An exact clock transport retains the original native parameter program. -/
public theorem atParameter_boundaryParameter {endpoint : Subdivision.Endpoint} {other : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (same : endpoint.parameter = other.parameter) :
    (entry.atParameter same).boundaryParameter = entry.boundaryParameter := by
  cases endpoint with
  | mk parameter inside =>
    cases other with
    | mk otherParameter otherInside =>
      change parameter = otherParameter at same
      cases same
      rfl

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
